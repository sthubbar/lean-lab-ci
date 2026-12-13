/-
Kumchev and Liu 2007, P0088. Split of the leaf D25 of SPLIT_low_theta_termD_leaves.lean,
page 6 display 25, orthogonality of Dirichlet characters modulo q applied to e of a m over q.

The existing leaf Task768d.leaf_D25_character_expansion is replaced here by one smaller leaf, the
Gauss sum bound, and proved glue. The twin result twin_D25_character_expansion has exactly the statement of that
leaf and is proved from the leaf below. No existing file is edited.

Structure.
PROVED expansion. For a unit m of ZMod q, e of a m over q equals the sum over the characters chi
modulo q of coef chi times chi of m, with coef chi equal to 1 over phi q times the sum over the
units n of conj chi of n times e of a n over q. This is character orthogonality, from
DirichletCharacter.sum_char_inv_mul_char_eq of Mathlib.
LEAF leaf_D25_gauss_sum_bound, Class MEDIUM. The norm of the sum over units n of conj chi of n
times e of a n over q is at most sqrt q, for a coprime to q and every character chi modulo q,
primitive or not.
PROVED ramanujan_sum_proved. For a coprime to q the sum over units n of e of a n over q is mu of q,
so that the coefficient of the principal character is mu of q over phi of q. The proof inverts
the indicator of the units with the Moebius function and sums a geometric progression of roots of
unity over each subgroup of multiples of a divisor d of q, see inner_sum.
PROVED glue twin_D25_character_expansion. The primes m of the window that are coprime to q are
handled by the expansion, the characters vanish at the other primes and those primes, which divide
q, are at most q in number and contribute at most q to the norm, the extra term q of the statement.

Truth check of the leaf, the only open item in this file.
Gauss sum bound. Let chi modulo q be induced by the primitive character chi star modulo d, where d
divides q. For a coprime to q the sum equals chi of a times mu of q over d times chi star of q over d
times the Gauss sum tau of chi star, a classical identity, see Davenport, Multiplicative Number
Theory, Chapter 9, or Montgomery and Vaughan, Chapter 9 on Gauss sums. The norm of tau of chi star is
sqrt d, which is at most sqrt q, and the other factors have norm at most 1. For q equal to 1 the
sum has the single term 1 and the bound reads 1 at most 1. The hypothesis a coprime to q is
needed, since for a equal to 0 and the principal character the sum is phi of q. The bound is not
proved here because Mathlib has the primitive case of the Gauss sum norm only, not the reduction
from imprimitive characters.
Twin. For q equal to 1 the set of primes dividing q is empty and the argument is exact. The
character values chi of m vanish for m not coprime to q because m is then not a unit of ZMod q,
so no term is lost. The count of primes of the window dividing q is at most q because each such
prime lies in 1 to q. Each term has norm at most 1. The statement matches the existing leaf
word for word, including the principal character correction D of chi times 1 over log m.

No paper error is claimed. AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.KumchevLiu2007.SPLIT_low_theta_termD_leaves

namespace LeanLab.KumchevLiu2007.Task768m

open Real Complex MeasureTheory LeanLab.KumchevLiu2007 Task556a Task556d BlockSplit628
open scoped BigOperators Topology
attribute [local instance] Classical.propDecidable

/-- The coefficient of the character chi in the expansion of e of a m over q. -/
noncomputable def coef (q a : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) : ℂ :=
  (1 / (Nat.totient q : ℂ)) *
    ∑ n : (ZMod q)ˣ, starRingEnd ℂ (χ (n : ZMod q)) * ZMod.stdAddChar ((a : ZMod q) * (n : ZMod q))

theorem star_char_unit (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (n : (ZMod q)ˣ) :
    starRingEnd ℂ (χ (n : ZMod q)) = χ ((n⁻¹ : (ZMod q)ˣ) : ZMod q) := by
  have h := MulChar.star_apply' χ (n : ZMod q)
  have h2 : (χ⁻¹) (n : ZMod q) = χ ((n⁻¹ : (ZMod q)ˣ) : ZMod q) := by
    rw [MulChar.inv_apply, Ring.inverse_unit]
  simpa [h2] using h

theorem expansion (q a : ℕ) [NeZero q] (m : (ZMod q)ˣ) :
    ZMod.stdAddChar ((a : ZMod q) * (m : ZMod q)) =
      ∑ χ : DirichletCharacter ℂ q, coef q a χ * χ (m : ZMod q) := by
  have hφ : (Nat.totient q : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.totient_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne q))).ne'
  have key : ∀ n : (ZMod q)ˣ,
      ∑ χ : DirichletCharacter ℂ q, starRingEnd ℂ (χ (n : ZMod q)) *
          ZMod.stdAddChar ((a : ZMod q) * (n : ZMod q)) * χ (m : ZMod q) =
        if n = m then (Nat.totient q : ℂ) * ZMod.stdAddChar ((a : ZMod q) * (m : ZMod q)) else 0 := by
    intro n
    have h := DirichletCharacter.sum_char_inv_mul_char_eq ℂ (n := q) (a := (n : ZMod q))
      (Units.isUnit _) (m : ZMod q)
    have h2 : ∀ χ : DirichletCharacter ℂ q, starRingEnd ℂ (χ (n : ZMod q)) = χ ((n : ZMod q)⁻¹) := by
      intro χ
      rw [star_char_unit]
      congr 1
      rw [ZMod.inv_coe_unit]
    simp_rw [h2, mul_right_comm _ (ZMod.stdAddChar _) _]
    rw [← Finset.sum_mul, h]
    by_cases hnm : n = m
    · subst hnm; simp [mul_comm]
    · have : (n : ZMod q) ≠ (m : ZMod q) := fun h' => hnm (Units.ext h')
      simp [hnm, this]
  have hsum : ∑ n : (ZMod q)ˣ, (if n = m then (Nat.totient q : ℂ) *
      ZMod.stdAddChar ((a : ZMod q) * (m : ZMod q)) else 0) =
      (Nat.totient q : ℂ) * ZMod.stdAddChar ((a : ZMod q) * (m : ZMod q)) := by
    simp
  have e1 : ∑ χ : DirichletCharacter ℂ q, coef q a χ * χ (m : ZMod q) =
      (1 / (Nat.totient q : ℂ)) * ∑ n : (ZMod q)ˣ, ∑ χ : DirichletCharacter ℂ q,
        starRingEnd ℂ (χ (n : ZMod q)) *
          ZMod.stdAddChar ((a : ZMod q) * (n : ZMod q)) * χ (m : ZMod q) := by
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun χ _ => ?_)
    unfold coef
    rw [mul_assoc, Finset.sum_mul]
  rw [e1]
  simp_rw [key]
  rw [hsum]
  field_simp

/-- LEAF: P0088 page 6 display 25, the Gauss sum bound used for the coefficients. Class MEDIUM. -/
theorem leaf_D25_gauss_sum_bound (q a : ℕ) [NeZero q] (ha : Nat.Coprime a q)
    (χ : DirichletCharacter ℂ q) :
    ‖∑ n : (ZMod q)ˣ, starRingEnd ℂ (χ (n : ZMod q)) *
        ZMod.stdAddChar ((a : ZMod q) * (n : ZMod q))‖ ≤ Real.sqrt q := by
  sorry

/-! Ramanujan sum, proved. -/

theorem sum_units_eq_sum_isUnit (q : ℕ) [NeZero q] (f : ZMod q → ℂ) :
    ∑ n : (ZMod q)ˣ, f (n : ZMod q) = ∑ x : ZMod q, if IsUnit x then f x else 0 := by
  rw [← Finset.sum_filter]
  rw [← Finset.sum_image (f := f) (g := fun n : (ZMod q)ˣ => (n : ZMod q))
    (fun a _ b _ h => Units.ext h)]
  congr 1
  ext x
  simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter]
  constructor
  · rintro ⟨n, rfl⟩; exact n.isUnit
  · intro h; exact ⟨h.unit, rfl⟩

theorem indicator_unit_moebius (q : ℕ) [NeZero q] (x : ZMod q) :
    (if IsUnit x then (1 : ℂ) else 0) =
      ∑ d ∈ q.divisors, if d ∣ x.val then ((ArithmeticFunction.moebius d : ℤ) : ℂ) else 0 := by
  have h1 : (∑ d ∈ q.divisors, if d ∣ x.val then ((ArithmeticFunction.moebius d : ℤ) : ℂ) else 0) =
      ∑ d ∈ (Nat.gcd x.val q).divisors, ((ArithmeticFunction.moebius d : ℤ) : ℂ) := by
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext d
    simp only [Finset.mem_filter, Nat.mem_divisors, Nat.dvd_gcd_iff]
    constructor
    · rintro ⟨⟨hq, hq0⟩, hx⟩
      exact ⟨⟨hx, hq⟩, Nat.gcd_pos_of_pos_right _ (Nat.pos_of_ne_zero hq0) |>.ne'⟩
    · rintro ⟨⟨hx, hq⟩, _⟩
      exact ⟨⟨hq, NeZero.ne q⟩, hx⟩
  rw [h1]
  have h2 := congrArg (fun f : ArithmeticFunction ℤ => f (Nat.gcd x.val q))
    (ArithmeticFunction.moebius_mul_coe_zeta)
  simp only [ArithmeticFunction.coe_mul_zeta_apply, ArithmeticFunction.one_apply] at h2
  have h3 : (∑ d ∈ (Nat.gcd x.val q).divisors, ((ArithmeticFunction.moebius d : ℤ) : ℂ)) =
      ((if Nat.gcd x.val q = 1 then (1 : ℤ) else 0 : ℤ) : ℂ) := by
    rw [← h2]; push_cast; rfl
  rw [h3]
  have h4 : IsUnit x ↔ Nat.gcd x.val q = 1 := by
    have := ZMod.isUnit_iff_coprime x.val q
    rw [ZMod.natCast_zmod_val] at this
    exact this
  by_cases hu : IsUnit x
  · simp [hu, h4.1 hu]
  · have : ¬ Nat.gcd x.val q = 1 := fun h => hu (h4.2 h)
    simp [hu, this]

theorem sum_zmod_eq_sum_range (q : ℕ) [NeZero q] (F : ZMod q → ℂ) :
    ∑ x : ZMod q, F x = ∑ n ∈ Finset.range q, F (n : ZMod q) := by
  refine Finset.sum_nbij' (fun x => x.val) (fun n => (n : ZMod q)) ?_ ?_ ?_ ?_ ?_
  · intro x _; exact Finset.mem_range.2 (ZMod.val_lt x)
  · intro n _; exact Finset.mem_univ _
  · intro x _; simp
  · intro n hn; exact ZMod.val_cast_of_lt (Finset.mem_range.1 hn)
  · intro x _; simp

theorem inner_sum (q a d : ℕ) [NeZero q] (ha : Nat.Coprime a q) (hd : d ∣ q) :
    ∑ x : ZMod q, (if d ∣ x.val then ZMod.stdAddChar ((a : ZMod q) * x) else 0) =
      if d = q then 1 else 0 := by
  obtain ⟨M, hM⟩ := hd
  have hq0 : 0 < q := Nat.pos_of_ne_zero (NeZero.ne q)
  have hd0 : 0 < d := Nat.pos_of_ne_zero (fun h => by simp [h] at hM; exact NeZero.ne q hM)
  have hM0 : 0 < M := Nat.pos_of_ne_zero (fun h => by simp [h] at hM; exact NeZero.ne q hM)
  rw [sum_zmod_eq_sum_range]
  have h1 : ∀ n ∈ Finset.range q, (if d ∣ ((n : ZMod q)).val then
      ZMod.stdAddChar ((a : ZMod q) * (n : ZMod q)) else 0) =
      (if d ∣ n then ZMod.stdAddChar ((a : ZMod q) * (n : ZMod q)) else 0) := by
    intro n hn
    rw [ZMod.val_cast_of_lt (Finset.mem_range.1 hn)]
  rw [Finset.sum_congr rfl h1, ← Finset.sum_filter]
  have h2 : (Finset.range q).filter (fun n => d ∣ n) = (Finset.range M).image (fun k => d * k) := by
    ext n
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image]
    constructor
    · rintro ⟨hn, k, rfl⟩
      refine ⟨k, ?_, rfl⟩
      rw [hM] at hn
      exact lt_of_mul_lt_mul_left hn (Nat.zero_le _)
    · rintro ⟨k, hk, rfl⟩
      refine ⟨?_, dvd_mul_right _ _⟩
      rw [hM]
      exact Nat.mul_lt_mul_of_pos_left hk hd0
  rw [h2, Finset.sum_image (fun x _ y _ h => Nat.eq_of_mul_eq_mul_left hd0 h)]
  set r : ℂ := ZMod.stdAddChar ((a : ZMod q) * (d : ZMod q)) with hr
  have h3 : ∀ k : ℕ, ZMod.stdAddChar ((a : ZMod q) * ((d * k : ℕ) : ZMod q)) = r ^ k := by
    intro k
    rw [hr, ← AddChar.map_nsmul_eq_pow]
    congr 1
    push_cast
    simp only [nsmul_eq_mul]
    ring
  simp_rw [h3]
  have hrM : r ^ M = 1 := by
    rw [hr, ← AddChar.map_nsmul_eq_pow]
    have : M • ((a : ZMod q) * (d : ZMod q)) = 0 := by
      rw [nsmul_eq_mul]
      have hq : ((d * M : ℕ) : ZMod q) = 0 := by rw [← hM]; exact ZMod.natCast_self q
      push_cast at hq
      calc (M : ZMod q) * ((a : ZMod q) * (d : ZMod q)) = (a : ZMod q) * ((d : ZMod q) * (M : ZMod q)) := by ring
        _ = 0 := by rw [hq, mul_zero]
    rw [this]; simp
  have hdq : d = q ↔ M = 1 := by
    constructor
    · intro h; subst h; nlinarith
    · intro h; subst h; omega
  by_cases hr1 : r = 1
  · have h4 : (a : ZMod q) * (d : ZMod q) = 0 := by
      apply ZMod.injective_stdAddChar
      rw [AddChar.map_zero_eq_one]; exact hr1
    have h5 : q ∣ a * d := by
      rw [← ZMod.natCast_eq_zero_iff]; push_cast; exact h4
    have h6 : M ∣ a := by
      have : d * M ∣ d * a := by rw [← hM, mul_comm d a]; exact h5
      exact Nat.dvd_of_mul_dvd_mul_left hd0 this
    have hcop : Nat.Coprime M a := by
      have : Nat.Coprime a M := Nat.Coprime.coprime_dvd_right ⟨d, by rw [hM]; ring⟩ ha
      exact this.symm
    have hM1 : M = 1 := hcop.eq_one_of_dvd h6
    rw [if_pos (hdq.2 hM1), hr1]
    simp [hM1]
  · have h7 : ∑ k ∈ Finset.range M, r ^ k = 0 := by
      rw [geom_sum_eq hr1, hrM]; simp
    have hdq' : ¬ d = q := by
      intro h
      have hM1 := hdq.1 h
      apply hr1
      rw [hr]
      have : (a : ZMod q) * (d : ZMod q) = 0 := by
        rw [h]; simp
      rw [this]; simp
    rw [h7, if_neg hdq']

theorem ramanujan_sum_proved (q a : ℕ) [NeZero q] (ha : Nat.Coprime a q) :
    ∑ n : (ZMod q)ˣ, ZMod.stdAddChar ((a : ZMod q) * (n : ZMod q)) =
      ((ArithmeticFunction.moebius q : ℤ) : ℂ) := by
  rw [sum_units_eq_sum_isUnit q (fun x => ZMod.stdAddChar ((a : ZMod q) * x))]
  have e1 : ∀ x : ZMod q, (if IsUnit x then ZMod.stdAddChar ((a : ZMod q) * x) else 0) =
      ∑ d ∈ q.divisors, ((ArithmeticFunction.moebius d : ℤ) : ℂ) *
        (if d ∣ x.val then ZMod.stdAddChar ((a : ZMod q) * x) else 0) := by
    intro x
    have h0 : (if IsUnit x then ZMod.stdAddChar ((a : ZMod q) * x) else 0) =
        (if IsUnit x then (1 : ℂ) else 0) * ZMod.stdAddChar ((a : ZMod q) * x) := by
      split_ifs <;> simp
    rw [h0, indicator_unit_moebius q x, Finset.sum_mul]
    refine Finset.sum_congr rfl (fun d _ => ?_)
    split_ifs <;> simp
  simp_rw [e1]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum]
  have e2 : ∀ d ∈ q.divisors, ((ArithmeticFunction.moebius d : ℤ) : ℂ) *
      ∑ x : ZMod q, (if d ∣ x.val then ZMod.stdAddChar ((a : ZMod q) * x) else 0) =
      if d = q then ((ArithmeticFunction.moebius q : ℤ) : ℂ) else 0 := by
    intro d hd
    rw [inner_sum q a d ha (Nat.dvd_of_mem_divisors hd)]
    split_ifs with h
    · subst h; simp
    · simp
  rw [Finset.sum_congr rfl e2, Finset.sum_ite_eq']
  simp [NeZero.ne q]

theorem coef_norm_le (q a : ℕ) [NeZero q] (ha : Nat.Coprime a q) (χ : DirichletCharacter ℂ q) :
    ‖coef q a χ‖ ≤ Real.sqrt q / (Nat.totient q : ℝ) := by
  have hφ : (0 : ℝ) < (Nat.totient q : ℝ) := by
    exact_mod_cast Nat.totient_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne q))
  unfold coef
  rw [norm_mul, norm_div, norm_one, Complex.norm_natCast, one_div, inv_mul_eq_div]
  exact div_le_div_of_nonneg_right (leaf_D25_gauss_sum_bound q a ha χ) hφ.le

theorem coef_one (q a : ℕ) [NeZero q] (ha : Nat.Coprime a q) :
    coef q a 1 = ((ArithmeticFunction.moebius q : ℤ) : ℂ) / (Nat.totient q : ℂ) := by
  unfold coef
  have h1 : ∀ n : (ZMod q)ˣ, starRingEnd ℂ ((1 : DirichletCharacter ℂ q) (n : ZMod q)) = 1 := by
    intro n
    simp
  simp_rw [h1, one_mul]
  rw [ramanujan_sum_proved q a ha]
  ring

theorem fourier_split (q a : ℕ) [NeZero q] (β : ℝ) (m : ℕ) :
    fourier (m : ℤ) (((a : ℝ) / q + β : ℝ) : AddCircle (1 : ℝ)) =
      ZMod.stdAddChar ((a : ZMod q) * (m : ZMod q)) * fourier (m : ℤ) (β : AddCircle (1 : ℝ)) := by
  have h := ZMod.stdAddChar_coe (N := q) ((a * m : ℕ) : ℤ)
  have hq : (q : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne q
  push_cast at h
  rw [h, fourier_coe_apply, fourier_coe_apply, ← Complex.exp_add]
  congr 1
  push_cast
  field_simp

theorem norm_fourier_nat (m : ℕ) (β : ℝ) : ‖fourier (m : ℤ) (β : AddCircle (1 : ℝ))‖ = 1 := by
  rw [fourier_apply]
  simp

theorem norm_term_le (q a : ℕ) [NeZero q] (β : ℝ) (m : ℕ) :
    ‖ZMod.stdAddChar ((a : ZMod q) * (m : ZMod q)) * fourier (m : ℤ) (β : AddCircle (1 : ℝ))‖ ≤ 1 := by
  rw [norm_mul, norm_fourier_nat, ZMod.stdAddChar_apply]
  simp

/-- The character sum over the window, with the character on the prime indicator only. -/
theorem prime_char_sum_eq (q : ℕ) [NeZero q] (X Y β : ℝ) (χ : DirichletCharacter ℂ q) :
    ∑ m ∈ primeWindow X Y, (if m.Prime then χ m else 0) *
        fourier (m : ℤ) (β : AddCircle (1 : ℝ)) =
      ∑ m ∈ (primeWindow X Y).filter (fun m => m.Prime ∧ Nat.Coprime m q),
        χ (m : ZMod q) * fourier (m : ℤ) (β : AddCircle (1 : ℝ)) := by
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl (fun m _ => ?_)
  by_cases hp : m.Prime
  · by_cases hc : Nat.Coprime m q
    · simp [hp, hc]
    · have : ¬ IsUnit (m : ZMod q) := fun h => hc ((ZMod.isUnit_iff_coprime m q).1 h)
      simp [hp, hc, MulChar.map_nonunit χ this]
  · simp [hp]

theorem corr_sum_eq (q : ℕ) [NeZero q] (X Y β : ℝ) (χ : DirichletCharacter ℂ q) :
    ∑ m ∈ primeWindow X Y, (if χ = 1 then ((1 / Real.log (m : ℝ) : ℝ) : ℂ) else 0) *
        fourier (m : ℤ) (β : AddCircle (1 : ℝ)) = if χ = 1 then T1 X Y β else 0 := by
  by_cases h : χ = 1
  · simp [h, T1]
  · simp [h]

/-- PROVED twin of leaf_D25_character_expansion, same statement, from the smaller leaves. -/
theorem twin_D25_character_expansion :
    ∀ (X Y : ℝ) (q a : ℕ) [NeZero q], Nat.Coprime a q → ∀ β : ℝ,
      ‖primeSum X Y ((a : ℝ) / q + β) -
          ((ArithmeticFunction.moebius q : ℤ) : ℂ) / (Nat.totient q : ℂ) * T1 X Y β‖ ≤
        Real.sqrt q / (Nat.totient q : ℝ) *
          (∑ χ : DirichletCharacter ℂ q,
            ‖∑ m ∈ primeWindow X Y,
              ((if m.Prime then χ m else 0) -
                (if χ = 1 then ((1 / Real.log (m : ℝ) : ℝ) : ℂ) else 0)) *
              fourier (m : ℤ) (β : AddCircle (1 : ℝ))‖) + q := by
  intro X Y q a _ ha β
  set W := primeWindow X Y with hW
  set f : ℕ → ℂ := fun m => fourier (m : ℤ) (β : AddCircle (1 : ℝ)) with hf
  set B : DirichletCharacter ℂ q → ℂ := fun χ => ∑ m ∈ W,
    ((if m.Prime then χ m else 0) -
      (if χ = 1 then ((1 / Real.log (m : ℝ) : ℝ) : ℂ) else 0)) * f m with hB
  set P1 := W.filter (fun m => m.Prime ∧ Nat.Coprime m q) with hP1
  set P2 := W.filter (fun m => m.Prime ∧ ¬ Nat.Coprime m q) with hP2
  -- split the prime sum
  have hsplit : primeSum X Y ((a : ℝ) / q + β) =
      ∑ m ∈ P1, ZMod.stdAddChar ((a : ZMod q) * (m : ZMod q)) * f m +
      ∑ m ∈ P2, ZMod.stdAddChar ((a : ZMod q) * (m : ZMod q)) * f m := by
    unfold primeSum
    simp_rw [fourier_split q a β]
    rw [← Finset.sum_filter_add_sum_filter_not ((primeWindow X Y).filter Nat.Prime)
      (fun m => Nat.Coprime m q)]
    simp only [hP1, hP2, Finset.filter_filter, hW]
    rfl
  -- the coprime part
  have hS1 : ∑ m ∈ P1, ZMod.stdAddChar ((a : ZMod q) * (m : ZMod q)) * f m =
      ∑ χ : DirichletCharacter ℂ q, coef q a χ *
        ∑ m ∈ W, (if m.Prime then χ m else 0) * f m := by
    have hrw : ∀ χ : DirichletCharacter ℂ q, ∑ m ∈ W, (if m.Prime then χ m else 0) * f m =
        ∑ m ∈ P1, χ (m : ZMod q) * f m := fun χ => prime_char_sum_eq q X Y β χ
    simp_rw [hrw, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun m hm => ?_)
    have hc : Nat.Coprime m q := (Finset.mem_filter.1 hm).2.2
    have := expansion q a (ZMod.unitOfCoprime m hc)
    rw [ZMod.coe_unitOfCoprime] at this
    rw [this, Finset.sum_mul]
    refine Finset.sum_congr rfl (fun χ _ => ?_)
    ring
  -- the non coprime part
  have hS2 : ‖∑ m ∈ P2, ZMod.stdAddChar ((a : ZMod q) * (m : ZMod q)) * f m‖ ≤ (q : ℝ) := by
    refine (norm_sum_le _ _).trans ?_
    have h1 : ∑ m ∈ P2, ‖ZMod.stdAddChar ((a : ZMod q) * (m : ZMod q)) * f m‖ ≤
        ∑ m ∈ P2, (1 : ℝ) := Finset.sum_le_sum (fun m _ => norm_term_le q a β m)
    refine h1.trans ?_
    rw [Finset.sum_const, nsmul_eq_mul, mul_one]
    have hsub : P2 ⊆ Finset.Icc 1 q := by
      intro m hm
      have hm' := Finset.mem_filter.1 hm
      obtain ⟨hp, hc⟩ := hm'.2
      have hdvd : m ∣ q := by
        by_contra hnd
        exact hc ((Nat.Prime.coprime_iff_not_dvd hp).2 hnd)
      exact Finset.mem_Icc.2 ⟨hp.one_le, Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne q)) hdvd⟩
    have := Finset.card_le_card hsub
    simp only [Nat.card_Icc, add_tsub_cancel_right] at this
    exact_mod_cast this
  -- B in terms of the character sum
  have hBeq : ∀ χ : DirichletCharacter ℂ q, B χ =
      ∑ m ∈ W, (if m.Prime then χ m else 0) * f m - (if χ = 1 then T1 X Y β else 0) := by
    intro χ
    simp only [hB, sub_mul, Finset.sum_sub_distrib]
    rw [sub_right_inj]
    exact corr_sum_eq q X Y β χ
  have hmain : ∑ m ∈ P1, ZMod.stdAddChar ((a : ZMod q) * (m : ZMod q)) * f m -
      ((ArithmeticFunction.moebius q : ℤ) : ℂ) / (Nat.totient q : ℂ) * T1 X Y β =
      ∑ χ : DirichletCharacter ℂ q, coef q a χ * B χ := by
    rw [hS1]
    simp_rw [hBeq, mul_sub, Finset.sum_sub_distrib]
    congr 1
    simp_rw [mul_ite, mul_zero]
    rw [Finset.sum_ite_eq' Finset.univ (1 : DirichletCharacter ℂ q)
      (fun χ => coef q a χ * T1 X Y β)]
    simp [coef_one q a ha, div_mul_eq_mul_div]
  have hcoef : ‖∑ χ : DirichletCharacter ℂ q, coef q a χ * B χ‖ ≤
      Real.sqrt q / (Nat.totient q : ℝ) * ∑ χ : DirichletCharacter ℂ q, ‖B χ‖ := by
    refine (norm_sum_le _ _).trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum (fun χ _ => ?_)
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (coef_norm_le q a ha χ) (norm_nonneg _)
  have heq : primeSum X Y ((a : ℝ) / q + β) -
      ((ArithmeticFunction.moebius q : ℤ) : ℂ) / (Nat.totient q : ℂ) * T1 X Y β =
      ∑ χ : DirichletCharacter ℂ q, coef q a χ * B χ +
        ∑ m ∈ P2, ZMod.stdAddChar ((a : ZMod q) * (m : ZMod q)) * f m := by
    rw [hsplit, ← hmain]; ring
  rw [heq]
  exact (norm_add_le _ _).trans (add_le_add hcoef hS2)

end LeanLab.KumchevLiu2007.Task768m

#print axioms LeanLab.KumchevLiu2007.Task768m.expansion
#print axioms LeanLab.KumchevLiu2007.Task768m.inner_sum
#print axioms LeanLab.KumchevLiu2007.Task768m.ramanujan_sum_proved
#print axioms LeanLab.KumchevLiu2007.Task768m.coef_norm_le
#print axioms LeanLab.KumchevLiu2007.Task768m.coef_one
#print axioms LeanLab.KumchevLiu2007.Task768m.twin_D25_character_expansion
