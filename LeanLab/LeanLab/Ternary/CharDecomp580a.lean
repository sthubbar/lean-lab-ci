/-
Character decomposition helpers for Proposition 5.2 of Helfgott 1312.7748v2.
AI wrote the Lean code. Binary Goldbach is open.
-/
import LeanLab.PNTPort.LargeSieve.Multiplicative

namespace LeanLab.Ternary.Task580
open MeasureTheory

set_option maxHeartbeats 1000000

/-! ### Finite character decomposition helpers for Proposition 5.2 -/

lemma gaussSum_eq_sum_units {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) :
    gaussSum χ (ZMod.stdAddChar : AddChar (ZMod q) ℂ)
      = ∑ a ∈ Finset.univ.filter (fun a : ZMod q => IsUnit a),
          χ a * ZMod.stdAddChar a := by
  classical
  unfold gaussSum
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro a _
  by_cases ha : IsUnit a
  · simp [ha]
  · simp [ha, MulChar.map_nonunit χ ha]

theorem isUnit_of_gcd_eq_one {d : ℕ} [NeZero d] {c : ZMod d}
    (h : Nat.gcd c.val d = 1) : IsUnit c := by
  rw [show c = ((c.val : ℕ) : ZMod d) from (ZMod.natCast_zmod_val c).symm, ZMod.isUnit_iff_coprime]
  exact Nat.coprime_iff_gcd_eq_one.mpr h

/-- The gcd of a unit residue with the modulus is one. -/
theorem gcd_eq_one_of_isUnit {d : ℕ} [NeZero d] {c : ZMod d}
    (h : IsUnit c) : Nat.gcd c.val d = 1 := by
  have h2 : IsUnit ((c.val : ℕ) : ZMod d) := by rwa [ZMod.natCast_zmod_val]
  rw [ZMod.isUnit_iff_coprime] at h2
  exact Nat.coprime_iff_gcd_eq_one.mp h2

/-- The unit indicator on `ZMod d` as a Möbius sum over the divisors of the modulus. -/
theorem mobius_unit_indicator {d : ℕ} [NeZero d] (c : ZMod d) :
    (if IsUnit c then (1 : ℂ) else 0) =
      ∑ k ∈ d.divisors, if k ∣ c.val then (ArithmeticFunction.moebius k : ℂ) else 0 := by
  classical
  have hdne : d ≠ 0 := NeZero.ne d
  have hfil : d.divisors.filter (fun k => k ∣ c.val) = (Nat.gcd c.val d).divisors := by
    ext k
    simp only [Finset.mem_filter, Nat.mem_divisors]
    constructor
    · rintro ⟨⟨hkd, _⟩, hkc⟩
      exact ⟨Nat.dvd_gcd hkc hkd, (Nat.gcd_pos_of_pos_right c.val (Nat.pos_of_ne_zero hdne)).ne'⟩
    · rintro ⟨hkg, _⟩
      exact ⟨⟨hkg.trans (Nat.gcd_dvd_right c.val d), hdne⟩,
        hkg.trans (Nat.gcd_dvd_left c.val d)⟩
  have hcoe : ∀ k : ℕ, (ArithmeticFunction.moebius k : ℂ)
      = (ArithmeticFunction.moebius : ArithmeticFunction ℂ) k := fun k => rfl
  have hmu : (∑ k ∈ (Nat.gcd c.val d).divisors, (ArithmeticFunction.moebius k : ℂ)) =
      if Nat.gcd c.val d = 1 then 1 else 0 := by
    simp only [hcoe]
    rw [← ArithmeticFunction.coe_mul_zeta_apply (R := ℂ)
      (f := (ArithmeticFunction.moebius : ArithmeticFunction ℂ)) (x := Nat.gcd c.val d),
      ArithmeticFunction.coe_moebius_mul_coe_zeta]
    exact ArithmeticFunction.one_apply
  rw [← Finset.sum_filter, hfil, hmu]
  by_cases h : Nat.gcd c.val d = 1
  · rw [if_pos h, if_pos (isUnit_of_gcd_eq_one h)]
  · rw [if_neg h, if_neg (fun hc => h (gcd_eq_one_of_isUnit hc))]

/-- Fibers over a divisor sharing a prime with the conductor vanish. -/
theorem fiber_noncoprime_zero {r d : ℕ} [NeZero r] [NeZero d]
    (χ : DirichletCharacter ℂ r) {k : ℕ} (hk : ¬ Nat.Coprime k r) :
    (∑ c ∈ Finset.univ.filter (fun c : ZMod d => k ∣ c.val),
      χ ((c.val : ℕ) : ZMod r) * ZMod.stdAddChar c) = 0 := by
  classical
  refine Finset.sum_eq_zero (fun c hc => ?_)
  obtain ⟨_, hdiv⟩ := Finset.mem_filter.mp hc
  have hpos : 0 < Nat.gcd k r := Nat.gcd_pos_of_pos_right _ (Nat.pos_of_ne_zero (NeZero.ne r))
  have hne1 : Nat.gcd k r ≠ 1 := fun h => hk (Nat.coprime_iff_gcd_eq_one.mpr h)
  have hdvd : Nat.gcd k r ∣ Nat.gcd c.val r :=
    Nat.dvd_gcd ((Nat.gcd_dvd_left k r).trans hdiv) (Nat.gcd_dvd_right k r)
  have hnu : ¬ IsUnit ((c.val : ℕ) : ZMod r) := by
    intro hu
    rw [ZMod.isUnit_iff_coprime] at hu
    rw [Nat.coprime_iff_gcd_eq_one.mp hu] at hdvd
    have hle := Nat.le_of_dvd (by norm_num) hdvd
    omega
  rw [MulChar.map_nonunit _ hnu, zero_mul]

/-- Fibers over a divisor larger than the conductor, but coprime to it, vanish by a translation. -/
theorem fiber_shift_zero {r d : ℕ} [NeZero r] [NeZero d]
    (hrd : r ∣ d) (χ : DirichletCharacter ℂ r) {k : ℕ} (hkd : k ∣ d)
    (hcop : Nat.Coprime k r) (hgt : r < d / k) :
    (∑ c ∈ Finset.univ.filter (fun c : ZMod d => k ∣ c.val),
      χ ((c.val : ℕ) : ZMod r) * ZMod.stdAddChar c) = 0 := by
  classical
  set x : ZMod d := ((k * r : ℕ) : ZMod d) with hx
  have hdpos : 0 < d := Nat.pos_of_ne_zero (NeZero.ne d)
  have hkpos : 0 < k := Nat.pos_of_dvd_of_pos hkd hdpos
  have hrpos : 0 < r := Nat.pos_of_ne_zero (NeZero.ne r)
  have hkr : k * (d / k) = d := Nat.mul_div_cancel' hkd
  have hkrlt : k * r < d := by
    rw [← hkr]
    exact (Nat.mul_lt_mul_left hkpos).mpr hgt
  have hxval : x.val = k * r := by
    rw [hx, ZMod.val_natCast, Nat.mod_eq_of_lt hkrlt]
  have hxne : x ≠ 0 := by
    intro h
    have h0 : x.val = 0 := by rw [h]; exact ZMod.val_zero
    rw [hxval] at h0
    exact (Nat.mul_pos hkpos hrpos).ne' h0
  have hz : ZMod.stdAddChar x ≠ 1 := by
    intro h
    apply hxne
    refine ZMod.injective_stdAddChar ?_
    rw [h, AddChar.map_zero_eq_one]
  have hz1 : (1 : ℂ) - ZMod.stdAddChar x ≠ 0 := sub_ne_zero.mpr (Ne.symm hz)
  -- the translated index set is again a set of multiples of `k`
  have hmem : ∀ c : ZMod d, k ∣ c.val → k ∣ (c + x).val := by
    intro c hc
    obtain ⟨s, hs⟩ := hc
    rw [ZMod.val_add, hxval, hs, ← Nat.mul_add, ← hkr, Nat.mul_mod_mul_left]
    exact ⟨_, rfl⟩
  -- the character factor is unchanged by the translation
  have hcast : ∀ c : ZMod d, (((c + x).val : ℕ) : ZMod r) = ((c.val : ℕ) : ZMod r) := by
    intro c
    have h1 : (((c + x).val : ℕ) : ZMod r) = ZMod.castHom hrd (ZMod r) (c + x) := by
      rw [ZMod.castHom_apply, ZMod.cast_eq_val]
    have hx0 : ((k * r : ℕ) : ZMod r) = 0 := by
      rw [Nat.mul_comm]
      simp
    rw [h1, map_add, ZMod.castHom_apply, ZMod.castHom_apply, ZMod.cast_eq_val,
      ZMod.cast_eq_val, hxval, hx0, add_zero]
  -- the translation is a bijection of the index set
  have hinj : Set.InjOn (fun c : ZMod d => c + x)
      ↑(Finset.univ.filter (fun c : ZMod d => k ∣ c.val)) :=
    fun a _ b _ h => add_right_cancel h
  have hsub : Finset.image (fun c : ZMod d => c + x)
      (Finset.univ.filter (fun c : ZMod d => k ∣ c.val))
      ⊆ Finset.univ.filter (fun c : ZMod d => k ∣ c.val) := by
    intro c hc
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hc
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmem a (Finset.mem_filter.mp ha).2⟩
  have himg : Finset.image (fun c : ZMod d => c + x)
      (Finset.univ.filter (fun c : ZMod d => k ∣ c.val))
      = Finset.univ.filter (fun c : ZMod d => k ∣ c.val) :=
    Finset.eq_of_subset_of_card_le hsub (le_of_eq (Finset.card_image_of_injOn hinj).symm)
  -- consequently the sum is invariant under the translation
  have hA : (∑ c ∈ Finset.univ.filter (fun c : ZMod d => k ∣ c.val),
        χ (((c + x).val : ℕ) : ZMod r) * ZMod.stdAddChar (c + x))
      = ∑ c ∈ Finset.univ.filter (fun c : ZMod d => k ∣ c.val),
          χ ((c.val : ℕ) : ZMod r) * ZMod.stdAddChar c := by
    conv_rhs => rw [← himg]
    rw [Finset.sum_image hinj]
  have hB : ∀ c ∈ Finset.univ.filter (fun c : ZMod d => k ∣ c.val),
      χ (((c + x).val : ℕ) : ZMod r) * ZMod.stdAddChar (c + x)
        = (χ ((c.val : ℕ) : ZMod r) * ZMod.stdAddChar c) * ZMod.stdAddChar x := by
    intro c _
    rw [hcast c, AddChar.map_add_eq_mul]
    ring
  have hshift : (∑ c ∈ Finset.univ.filter (fun c : ZMod d => k ∣ c.val),
        χ ((c.val : ℕ) : ZMod r) * ZMod.stdAddChar c)
      = (∑ c ∈ Finset.univ.filter (fun c : ZMod d => k ∣ c.val),
          χ ((c.val : ℕ) : ZMod r) * ZMod.stdAddChar c) * ZMod.stdAddChar x := by
    calc (∑ c ∈ Finset.univ.filter (fun c : ZMod d => k ∣ c.val),
          χ ((c.val : ℕ) : ZMod r) * ZMod.stdAddChar c)
        = ∑ c ∈ Finset.univ.filter (fun c : ZMod d => k ∣ c.val),
            χ (((c + x).val : ℕ) : ZMod r) * ZMod.stdAddChar (c + x) := hA.symm
      _ = ∑ c ∈ Finset.univ.filter (fun c : ZMod d => k ∣ c.val),
            (χ ((c.val : ℕ) : ZMod r) * ZMod.stdAddChar c) * ZMod.stdAddChar x :=
          Finset.sum_congr rfl hB
      _ = (∑ c ∈ Finset.univ.filter (fun c : ZMod d => k ∣ c.val),
            χ ((c.val : ℕ) : ZMod r) * ZMod.stdAddChar c) * ZMod.stdAddChar x :=
          (Finset.sum_mul ..).symm
  have hzero : (∑ c ∈ Finset.univ.filter (fun c : ZMod d => k ∣ c.val),
      χ ((c.val : ℕ) : ZMod r) * ZMod.stdAddChar c) *
        ((1 : ℂ) - ZMod.stdAddChar x) = 0 := by
    rw [mul_sub, mul_one, ← hshift]
    ring
  exact (mul_eq_zero.mp hzero).resolve_right hz1

/-- Scaling the modulus by `k` rescales the standard additive character. -/
lemma stdAddChar_scale {r d k : ℕ} [NeZero r] [NeZero d] (hk : k * r = d) (j : ℕ) :
    ZMod.stdAddChar (((k * j : ℕ)) : ZMod d) = ZMod.stdAddChar ((j : ℕ) : ZMod r) := by
  have hdne : (d : ℂ) ≠ 0 := by exact_mod_cast (NeZero.ne d)
  have hrne : (r : ℂ) ≠ 0 := by exact_mod_cast (NeZero.ne r)
  have hkne : (k : ℂ) ≠ 0 := by
    rcases Nat.eq_zero_or_pos k with h | h
    · rw [h, Nat.zero_mul] at hk
      exact absurd hk.symm (NeZero.ne d)
    · exact_mod_cast h.ne'
  have e1 : (((k * j : ℕ)) : ZMod d) = ((↑(k * j) : ℤ) : ZMod d) := by push_cast; ring
  have e2 : (((j : ℕ)) : ZMod r) = ((↑j : ℤ) : ZMod r) := by push_cast; ring
  rw [e1, e2, ZMod.stdAddChar_coe, ZMod.stdAddChar_coe]
  congr 1
  have hdc : (d : ℂ) = (k : ℂ) * (r : ℂ) := by
    rw [← hk]
    push_cast
    ring
  rw [hdc]
  push_cast
  field_simp

/-- The surviving fiber is a primitive Gauss sum, up to one character value. -/
theorem fiber_main_term {r d : ℕ} [NeZero r] [NeZero d]
    (χ : DirichletCharacter ℂ r) {k : ℕ} (hk : k * r = d) :
    (∑ c ∈ Finset.univ.filter (fun c : ZMod d => k ∣ c.val),
      χ ((c.val : ℕ) : ZMod r) * ZMod.stdAddChar c)
      = χ ((k : ℕ) : ZMod r) * gaussSum χ (ZMod.stdAddChar : AddChar (ZMod r) ℂ) := by
  classical
  have hrpos : 0 < r := Nat.pos_of_ne_zero (NeZero.ne r)
  have hkpos : 0 < k := by
    rcases Nat.eq_zero_or_pos k with h | h
    · rw [h, Nat.zero_mul] at hk
      exact absurd hk.symm (NeZero.ne d)
    · exact h
  have hlt : ∀ s : ZMod r, k * s.val < d := by
    intro s
    rw [← hk]
    exact (Nat.mul_lt_mul_left hkpos).mpr (ZMod.val_lt s)
  have hval : ∀ s : ZMod r, (((k * s.val : ℕ) : ZMod d)).val = k * s.val := by
    intro s
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt (hlt s)]
  have hinj : Set.InjOn (fun s : ZMod r => ((k * s.val : ℕ) : ZMod d))
      ↑(Finset.univ : Finset (ZMod r)) := by
    intro a _ b _ h
    have h2 : k * a.val = k * b.val := by
      have hv := congrArg ZMod.val h
      simpa only [hval a, hval b] using hv
    exact ZMod.val_injective r (Nat.eq_of_mul_eq_mul_left hkpos h2)
  have himage : Finset.univ.filter (fun c : ZMod d => k ∣ c.val)
      = Finset.univ.image (fun s : ZMod r => ((k * s.val : ℕ) : ZMod d)) := by
    ext c
    constructor
    · intro hc
      rw [Finset.mem_filter] at hc
      obtain ⟨j, hj⟩ := hc.2
      have hjlt : j < r := by
        have hlt' : c.val < d := ZMod.val_lt c
        rw [hj, ← hk] at hlt'
        exact (Nat.mul_lt_mul_left hkpos).mp hlt'
      refine Finset.mem_image.mpr ⟨(j : ZMod r), Finset.mem_univ _, ?_⟩
      have hv : (j : ZMod r).val = j := by rw [ZMod.val_natCast, Nat.mod_eq_of_lt hjlt]
      show ((k * (j : ZMod r).val : ℕ) : ZMod d) = c
      rw [hv, ← hj, ZMod.natCast_zmod_val]
    · intro hc
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hc
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rw [hval j]
      exact ⟨j.val, rfl⟩
  rw [himage, Finset.sum_image hinj]
  unfold gaussSum
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun s _ => ?_)
  have hchi : χ ((k * s.val : ℕ) : ZMod r) = χ ((k : ℕ) : ZMod r) * χ s := by
    rw [show ((k * s.val : ℕ) : ZMod r)
        = ((k : ℕ) : ZMod r) * ((s.val : ℕ) : ZMod r) by push_cast; ring]
    rw [ZMod.natCast_zmod_val s, map_mul]
  have hstd : ZMod.stdAddChar (((k * s.val : ℕ) : ZMod d)) = ZMod.stdAddChar s := by
    rw [stdAddChar_scale hk s.val, ZMod.natCast_zmod_val]
  rw [hval s, hchi, hstd]
  ring

/-- Exact factorization of the lifted Gauss sum at frequency one. -/
theorem gaussSum_lift_eq {r d : ℕ} [NeZero r] [NeZero d]
    (hrd : r ∣ d) (χ : DirichletCharacter ℂ r) (hχ : χ.IsPrimitive) :
    gaussSum (DirichletCharacter.changeLevel hrd χ) (ZMod.stdAddChar : AddChar (ZMod d) ℂ)
      = (ArithmeticFunction.moebius (d / r) : ℂ) *
          (χ ((d / r : ℕ) : ZMod r) *
            gaussSum χ (ZMod.stdAddChar : AddChar (ZMod r) ℂ)) := by
  classical
  have hdpos : 0 < d := Nat.pos_of_ne_zero (NeZero.ne d)
  have hrpos : 0 < r := Nat.pos_of_ne_zero (NeZero.ne r)
  have hmain : gaussSum (DirichletCharacter.changeLevel hrd χ) (ZMod.stdAddChar)
      = ∑ c : ZMod d, (if IsUnit c then (1 : ℂ) else 0) *
          (χ ((c.val : ℕ) : ZMod r) * ZMod.stdAddChar c) := by
    unfold gaussSum
    refine Finset.sum_congr rfl (fun c _ => ?_)
    by_cases hc : IsUnit c
    · obtain ⟨u, rfl⟩ := hc
      rw [if_pos (show IsUnit (↑u : ZMod d) from ⟨u, rfl⟩), one_mul]
      have hcl : (DirichletCharacter.changeLevel hrd χ) (↑u : ZMod d)
          = χ (((↑u : ZMod d)).cast) :=
        DirichletCharacter.changeLevel_eq_cast_of_dvd χ hrd u
      rw [hcl, ZMod.cast_eq_val]
    · rw [if_neg hc, zero_mul, MulChar.map_nonunit _ hc, zero_mul]
  have hexp : (∑ c : ZMod d, (if IsUnit c then (1 : ℂ) else 0) *
        (χ ((c.val : ℕ) : ZMod r) * ZMod.stdAddChar c))
      = ∑ k ∈ d.divisors, (ArithmeticFunction.moebius k : ℂ) *
          ∑ c ∈ Finset.univ.filter (fun c : ZMod d => k ∣ c.val),
            (χ ((c.val : ℕ) : ZMod r) * ZMod.stdAddChar c) := by
    have h1 : ∀ c : ZMod d, (if IsUnit c then (1 : ℂ) else 0) *
        (χ ((c.val : ℕ) : ZMod r) * ZMod.stdAddChar c)
        = ∑ k ∈ d.divisors, if k ∣ c.val then
            (ArithmeticFunction.moebius k : ℂ) *
              (χ ((c.val : ℕ) : ZMod r) * ZMod.stdAddChar c) else 0 := by
      intro c
      rw [mobius_unit_indicator c, Finset.sum_mul]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      by_cases h : i ∣ c.val <;> simp [h]
    simp only [h1]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [Finset.mul_sum, ← Finset.sum_filter]
  have hcollapse : (∑ k ∈ d.divisors, (ArithmeticFunction.moebius k : ℂ) *
        ∑ c ∈ Finset.univ.filter (fun c : ZMod d => k ∣ c.val),
          (χ ((c.val : ℕ) : ZMod r) * ZMod.stdAddChar c))
      = (ArithmeticFunction.moebius (d / r) : ℂ) *
          (χ ((d / r : ℕ) : ZMod r) *
            gaussSum χ (ZMod.stdAddChar : AddChar (ZMod r) ℂ)) := by
    rw [Finset.sum_eq_single (d / r) ?_ ?_]
    · rw [fiber_main_term χ (k := d / r)
        (by rw [Nat.mul_comm]; exact Nat.mul_div_cancel' hrd)]
    · intro k hk hne
      have hkd : k ∣ d := (Nat.mem_divisors.mp hk).1
      by_cases hcop : Nat.Coprime k r
      · have hdkdvd : r ∣ d / k := by
          refine Nat.Coprime.dvd_of_dvd_mul_left hcop.symm ?_
          rw [Nat.mul_div_cancel' hkd]
          exact hrd
        have hdkpos : 0 < d / k :=
          Nat.div_pos (Nat.le_of_dvd hdpos hkd) (Nat.pos_of_dvd_of_pos hkd hdpos)
        have hle : r ≤ d / k := Nat.le_of_dvd hdkpos hdkdvd
        have hne2 : d / k ≠ r := by
          intro h
          apply hne
          have hkr : k * r = d := by rw [← h, Nat.mul_div_cancel' hkd]
          rw [← hkr, Nat.mul_comm k r, Nat.mul_div_right k hrpos]
        rw [fiber_shift_zero hrd χ hkd hcop (lt_of_le_of_ne hle (Ne.symm hne2))]
        ring
      · rw [fiber_noncoprime_zero χ hcop]
        ring
    · intro hnot
      exact absurd (Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd hrd, NeZero.ne d⟩) hnot
  rw [hmain, hexp, hcollapse]

/-- Norm squared of a lifted primitive Gauss sum: `d` when the level ratio is squarefree and
coprime to the conductor, and `0` otherwise. -/
theorem normSq_gaussSum_changeLevel_eq {r d : ℕ} [NeZero r] [NeZero d]
    (hrd : r ∣ d) (χ : DirichletCharacter ℂ r) (hχ : χ.IsPrimitive) :
    ‖gaussSum (DirichletCharacter.changeLevel hrd χ) (ZMod.stdAddChar : AddChar (ZMod d) ℂ)‖ ^ 2
      = if Squarefree (d / r) ∧ Nat.Coprime (d / r) r then (r : ℝ) else 0 := by
  classical
  set k := d / r with hkdef
  rw [gaussSum_lift_eq hrd χ hχ]
  have hmu : ‖(ArithmeticFunction.moebius k : ℂ)‖ ^ 2
      = if Squarefree k then (1 : ℝ) else 0 := by
    have h1 : ‖(ArithmeticFunction.moebius k : ℂ)‖ ^ 2
        = (((ArithmeticFunction.moebius k : ℤ) : ℝ) ^ 2) := by
      rw [Complex.norm_intCast, sq_abs]
    rw [h1, ← Int.cast_pow, ArithmeticFunction.moebius_sq]
    split_ifs <;> norm_num
  have hchi : ‖χ ((k : ℕ) : ZMod r)‖ ^ 2
      = if Nat.Coprime k r then (1 : ℝ) else 0 := by
    rw [LeanLab.PNTPort.LargeSieve.normSq_char]
    by_cases h : Nat.Coprime k r
    · rw [if_pos h, if_pos ((ZMod.isUnit_iff_coprime k r).2 h)]
    · rw [if_neg h, if_neg (fun h' => h ((ZMod.isUnit_iff_coprime k r).1 h'))]
  have hg : ‖gaussSum χ (ZMod.stdAddChar : AddChar (ZMod r) ℂ)‖ ^ 2 = (r : ℝ) :=
    LeanLab.PNTPort.LargeSieve.normSq_gaussSum_of_isPrimitive hχ
  rw [norm_mul, norm_mul, mul_pow, mul_pow, hmu, hchi, hg]
  by_cases hs : Squarefree k <;> by_cases hc : Nat.Coprime k r <;> simp [hs, hc]


/-- Sum over reduced residues `1 ≤ b ≤ q` identified with the units of `ZMod q`. -/
lemma sum_B_eq_sum_zmod_units (q : ℕ) [NeZero q] (hq : 1 ≤ q)
    {M : Type*} [AddCommMonoid M] (G : ZMod q → M) :
    ∑ b ∈ (Finset.Icc 1 q).filter (fun b => Nat.Coprime b q), G (b : ZMod q)
      = ∑ x : ZMod q, if IsUnit x then G x else 0 := by
  classical
  rw [LeanLab.PNTPort.LargeSieve.sum_zmod_eq_sum_range]
  have hR : ∑ c ∈ Finset.range q,
        (if IsUnit ((c : ℕ) : ZMod q) then G ((c : ℕ) : ZMod q) else 0)
      = ∑ c ∈ (Finset.range q).filter (fun c => Nat.Coprime c q), G (c : ZMod q) := by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro c _
    by_cases h : Nat.Coprime c q
    · rw [if_pos ((ZMod.isUnit_iff_coprime c q).2 h), if_pos h]
    · rw [if_neg (fun h' => h ((ZMod.isUnit_iff_coprime c q).1 h')), if_neg h]
  rw [hR]
  by_cases hq1 : q = 1
  · subst hq1
    have hL : (Finset.Icc (1 : ℕ) 1).filter (fun b => Nat.Coprime b 1) = {1} := by
      ext b; simp [Finset.mem_Icc, Nat.Coprime]
    have hR2 : (Finset.range (1 : ℕ)).filter (fun c => Nat.Coprime c 1) = {0} := by
      ext c; simp [Finset.mem_range, Nat.Coprime]
    rw [hL, hR2]
    simp
  · have hq2 : 2 ≤ q := by omega
    have hsets : (Finset.Icc 1 q).filter (fun b => Nat.Coprime b q)
        = (Finset.range q).filter (fun c => Nat.Coprime c q) := by
      ext c
      simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_range]
      constructor
      · rintro ⟨⟨h1, h2⟩, hc⟩
        refine ⟨?_, hc⟩
        have hne : c ≠ q := by
          intro hcq
          have hc' : Nat.Coprime c c := by simpa [hcq] using hc
          have h1 : c = 1 := by simpa [Nat.Coprime] using hc'
          omega
        omega
      · rintro ⟨hlt, hc⟩
        refine ⟨⟨?_, by omega⟩, hc⟩
        by_contra h0
        have hc0 : c = 0 := by omega
        subst hc0
        have : q = 1 := by simpa [Nat.Coprime] using hc
        omega
    rw [hsets]

lemma inv_apply_unit_eq {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {a : ZMod q} (ha : IsUnit a) : χ⁻¹ a = χ a⁻¹ := by
  rw [MulChar.inv_apply_eq_inv']
  have h : χ a * χ a⁻¹ = 1 := by
    rw [← map_mul, ZMod.mul_inv_of_unit a ha, map_one]
  exact inv_eq_of_mul_eq_one_right h

/-- Fourier expansion of the standard additive character in Dirichlet characters mod `q`. -/
lemma fourier_additive (q : ℕ) [NeZero q] {y : ZMod q} (hy : IsUnit y) :
    (ZMod.stdAddChar y : ℂ)
      = (1 / (Nat.totient q : ℂ)) *
          ∑ χ : DirichletCharacter ℂ q,
            χ y * gaussSum χ⁻¹ (ZMod.stdAddChar : AddChar (ZMod q) ℂ) := by
  classical
  have hphi : (Nat.totient q : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.totient_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne q))).ne'
  apply mul_right_cancel₀ hphi
  have hR : ((1 / (Nat.totient q : ℂ)) *
        ∑ χ : DirichletCharacter ℂ q,
          χ y * gaussSum χ⁻¹ (ZMod.stdAddChar : AddChar (ZMod q) ℂ))
        * (Nat.totient q : ℂ)
      = ∑ χ : DirichletCharacter ℂ q,
          χ y * gaussSum χ⁻¹ (ZMod.stdAddChar : AddChar (ZMod q) ℂ) := by
    field_simp [hphi]
  rw [hR]
  symm
  set U : Finset (ZMod q) := Finset.univ.filter (fun a : ZMod q => IsUnit a) with hU
  calc ∑ χ : DirichletCharacter ℂ q,
        χ y * gaussSum χ⁻¹ (ZMod.stdAddChar : AddChar (ZMod q) ℂ)
      = ∑ χ : DirichletCharacter ℂ q, ∑ a ∈ U,
          χ y * (χ⁻¹ a * ZMod.stdAddChar a) := by
        apply Finset.sum_congr rfl
        intro χ _
        rw [gaussSum_eq_sum_units]
        rw [Finset.mul_sum]
    _ = ∑ a ∈ U, ∑ χ : DirichletCharacter ℂ q,
          χ y * (χ⁻¹ a * ZMod.stdAddChar a) := Finset.sum_comm
    _ = ∑ a ∈ U, (∑ χ : DirichletCharacter ℂ q, χ y * χ⁻¹ a) * ZMod.stdAddChar a := by
        apply Finset.sum_congr rfl
        intro a _
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro χ _
        ring
    _ = ∑ a ∈ U, (if a = y then (Nat.totient q : ℂ) else 0) * ZMod.stdAddChar a := by
        apply Finset.sum_congr rfl
        intro a ha
        congr 1
        have haU : IsUnit a := (Finset.mem_filter.mp ha).2
        have hkey : ∀ χ : DirichletCharacter ℂ q, χ y * χ⁻¹ a = χ (y * a⁻¹) := by
          intro χ
          rw [inv_apply_unit_eq χ haU, ← map_mul]
        simp_rw [hkey]
        rw [DirichletCharacter.sum_characters_eq (R := ℂ) (n := q) (y * a⁻¹)]
        have hiff : y * a⁻¹ = 1 ↔ a = y := by
          constructor
          · intro h
            have h2 : (y * a⁻¹) * a = 1 * a := by rw [h]
            rw [mul_assoc, ZMod.inv_mul_of_unit a haU, mul_one, one_mul] at h2
            exact h2.symm
          · intro h
            rw [h]
            exact ZMod.mul_inv_of_unit y hy
        by_cases h : a = y
        · rw [if_pos (hiff.mpr h), if_pos h]
        · rw [if_neg (fun h' => h (hiff.mp h')), if_neg h]
    _ = (Nat.totient q : ℂ) * ZMod.stdAddChar y := by
        have hyU : y ∈ U := by simp [hU, hy]
        rw [Finset.sum_eq_single y]
        · simp
        · intro a _ hne
          rw [if_neg hne, zero_mul]
        · intro hnot
          exact absurd hyU hnot
    _ = (ZMod.stdAddChar y : ℂ) * (Nat.totient q : ℂ) := mul_comm _ _

/-- Multilinear expansion of the additive Fourier sum in Dirichlet characters. -/
lemma expSum_charExpansion (q : ℕ) [NeZero q] (A : Finset ℕ) (β : ℕ → ℂ)
    (hβ : ∀ n ∈ A, β n ≠ 0 → Nat.Coprime n q) {x : ZMod q} (hx : IsUnit x) :
    (∑ n ∈ A, β n * ZMod.stdAddChar ((n : ZMod q) * x))
      = (1 / (Nat.totient q : ℂ)) *
          ∑ χ : DirichletCharacter ℂ q,
            χ x * gaussSum χ⁻¹ (ZMod.stdAddChar : AddChar (ZMod q) ℂ) *
              (∑ n ∈ A, β n * χ (n : ZMod q)) := by
  classical
  set ψ : AddChar (ZMod q) ℂ := ZMod.stdAddChar with hψ
  have hstep : ∀ n ∈ A, β n * ψ ((n : ZMod q) * x)
      = (1 / (Nat.totient q : ℂ)) *
          ∑ χ : DirichletCharacter ℂ q,
            β n * (χ (n : ZMod q) * χ x * gaussSum χ⁻¹ ψ) := by
    intro n hn
    by_cases hbn : β n = 0
    · simp [hbn]
    · have hnU : IsUnit (n : ZMod q) :=
        (ZMod.isUnit_iff_coprime n q).2 (hβ n hn hbn)
      have hyU : IsUnit ((n : ZMod q) * x) := hnU.mul hx
      have hexp := fourier_additive q hyU
      have h1 : β n * (ψ ((n : ZMod q) * x))
          = β n * ((1 / (Nat.totient q : ℂ)) *
              ∑ χ : DirichletCharacter ℂ q, χ ((n : ZMod q) * x) * gaussSum χ⁻¹ ψ) := by
        rw [hexp]
      rw [h1, ← mul_assoc, mul_comm (β n) (1 / (Nat.totient q : ℂ)), mul_assoc,
        Finset.mul_sum]
      congr 1
      apply Finset.sum_congr rfl
      intro χ _
      rw [map_mul]
  rw [Finset.sum_congr rfl hstep]
  rw [← Finset.mul_sum]
  congr 1
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro χ _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro n _
  ring

/-- Orthogonality of characters as functions on the unit group of `ZMod q`. -/
lemma column_orthogonality (q : ℕ) [NeZero q]
    (χ χ' : DirichletCharacter ℂ q) :
    ∑ x ∈ Finset.univ.filter (fun x : ZMod q => IsUnit x),
        χ x * (starRingEnd ℂ) (χ' x)
      = if χ = χ' then (Nat.totient q : ℂ) else 0 := by
  classical
  set η : DirichletCharacter ℂ q := χ * χ'⁻¹ with hη
  have hterm : ∀ x ∈ Finset.univ.filter (fun x : ZMod q => IsUnit x),
      χ x * (starRingEnd ℂ) (χ' x) = η x := by
    intro x hx
    have hxU : IsUnit x := (Finset.mem_filter.mp hx).2
    rw [hη]
    change χ x * (starRingEnd ℂ) (χ' x) = χ x * χ'⁻¹ x
    congr 1
    rw [MulChar.inv_apply_eq_inv']
    have hnorm : ‖χ' x‖ = 1 := by
      rw [show x = (hxU.unit : ZMod q) from hxU.unit_spec.symm,
        DirichletCharacter.unit_norm_eq_one]
    exact (Complex.inv_eq_conj hnorm).symm
  have hsum : ∑ x ∈ Finset.univ.filter (fun x : ZMod q => IsUnit x), η x
      = ∑ x : ZMod q, η x := by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro x _
    by_cases hx : IsUnit x
    · simp [hx]
    · simp [hx, MulChar.map_nonunit η hx]
  rw [Finset.sum_congr rfl hterm, hsum]
  by_cases h : χ = χ'
  · subst h
    have hη1 : η = 1 := by
      rw [hη]
      simp
    rw [if_pos rfl, hη1, MulChar.sum_one_eq_card_units]
    simp [ZMod.card_units_eq_totient]
  · rw [if_neg h]
    have hηne : η ≠ 1 := by
      intro h1
      have hmul : χ * χ'⁻¹ = 1 := by simpa [hη] using h1
      apply h
      calc χ = χ * 1 := (mul_one χ).symm
        _ = χ * (χ'⁻¹ * χ') := by rw [inv_mul_cancel]
        _ = (χ * χ'⁻¹) * χ' := by rw [mul_assoc]
        _ = 1 * χ' := by rw [hmul]
        _ = χ' := one_mul χ'
    rw [MulChar.sum_eq_zero_of_ne_one hηne]


/-- Parseval expansion of the sum over reduced residues in terms of primitive character sums. -/
lemma sum_B_normSq_eq_chars (q : ℕ) [NeZero q] (hq : 1 ≤ q)
    (A : Finset ℕ) (β : ℕ → ℂ) (hβ : ∀ n ∈ A, β n ≠ 0 → Nat.Coprime n q) :
    ∑ b ∈ (Finset.Icc 1 q).filter (fun b => Nat.Coprime b q),
      ‖∑ n ∈ A, β n * ZMod.stdAddChar ((n : ZMod q) * (b : ZMod q))‖ ^ 2
    = (1 / (Nat.totient q : ℝ)) *
      ∑ χ : DirichletCharacter ℂ q,
        ‖gaussSum χ⁻¹ (ZMod.stdAddChar : AddChar (ZMod q) ℂ)‖ ^ 2 *
          ‖∑ n ∈ A, β n * χ (n : ZMod q)‖ ^ 2 := by
  classical
  set ψ : AddChar (ZMod q) ℂ := ZMod.stdAddChar with hψ
  set U : Finset (ZMod q) := Finset.univ.filter (fun x : ZMod q => IsUnit x) with hU
  set G : DirichletCharacter ℂ q → ℂ :=
    fun χ => gaussSum χ⁻¹ ψ with hG
  set V : DirichletCharacter ℂ q → ℂ :=
    fun χ => ∑ n ∈ A, β n * χ (n : ZMod q) with hV
  set S : ZMod q → ℂ :=
    fun x => ∑ n ∈ A, β n * ψ ((n : ZMod q) * x) with hSdef
  have hphiC : (Nat.totient q : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.totient_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne q))).ne'
  have hconvert : ∑ b ∈ (Finset.Icc 1 q).filter (fun b => Nat.Coprime b q),
        ‖∑ n ∈ A, β n * ZMod.stdAddChar ((n : ZMod q) * (b : ZMod q))‖ ^ 2
      = ∑ x ∈ U, ‖S x‖ ^ 2 := by
    rw [sum_B_eq_sum_zmod_units q hq
      (fun x : ZMod q => ‖∑ n ∈ A, β n * ZMod.stdAddChar ((n : ZMod q) * x)‖ ^ 2)]
    rw [← Finset.sum_filter]
  rw [hconvert]
  apply Complex.ofReal_injective
  have hSexp : ∀ x ∈ U, S x =
      (1 / (Nat.totient q : ℂ)) * ∑ χ : DirichletCharacter ℂ q, χ x * G χ * V χ := by
    intro x hx
    have hxU : IsUnit x := (Finset.mem_filter.mp hx).2
    have h := expSum_charExpansion q A β hβ hxU
    simpa [S, G, V, ψ] using h
  have hLcast : ((∑ x ∈ U, ‖S x‖ ^ 2 : ℝ) : ℂ)
      = ∑ x ∈ U, S x * (starRingEnd ℂ) (S x) := by
    rw [Complex.ofReal_sum]
    apply Finset.sum_congr rfl
    intro x _
    simpa using (Complex.mul_conj' (S x)).symm
  have hRcast : (((1 / (Nat.totient q : ℝ)) *
        ∑ χ : DirichletCharacter ℂ q,
          ‖G χ‖ ^ 2 * ‖V χ‖ ^ 2 : ℝ) : ℂ)
      = (1 / (Nat.totient q : ℂ)) *
        ∑ χ : DirichletCharacter ℂ q,
          (G χ * V χ) * (starRingEnd ℂ) (G χ * V χ) := by
    rw [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_one,
      Complex.ofReal_natCast, Complex.ofReal_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro χ _
    rw [Complex.ofReal_mul]
    have hGc : ((‖G χ‖ ^ 2 : ℝ) : ℂ) = G χ * (starRingEnd ℂ) (G χ) := by
      simpa using (Complex.mul_conj' (G χ)).symm
    have hVc : ((‖V χ‖ ^ 2 : ℝ) : ℂ) = V χ * (starRingEnd ℂ) (V χ) := by
      simpa using (Complex.mul_conj' (V χ)).symm
    rw [hGc, hVc, map_mul]
    ring
  rw [hLcast, hRcast]
  set c : ℂ := 1 / (Nat.totient q : ℂ) with hc
  have hconj_c : (starRingEnd ℂ) c = c := by
    rw [hc]
    simp [Complex.conj_ofReal]
  have hstep1 : ∑ x ∈ U, S x * (starRingEnd ℂ) (S x)
      = c ^ 2 * ∑ x ∈ U, ∑ χ : DirichletCharacter ℂ q, ∑ χ' : DirichletCharacter ℂ q,
          (χ x * (starRingEnd ℂ) (χ' x)) *
            ((G χ * V χ) * (starRingEnd ℂ) (G χ' * V χ')) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro x hx
    rw [hSexp x hx]
    simp only [map_mul, map_sum, hconj_c]
    rw [show c * (∑ χ, χ x * G χ * V χ) *
          (c * ∑ χ, (starRingEnd ℂ) (χ x) * (starRingEnd ℂ) (G χ) *
            (starRingEnd ℂ) (V χ)) =
        c ^ 2 * ((∑ χ, χ x * G χ * V χ) *
          (∑ χ, (starRingEnd ℂ) (χ x) * (starRingEnd ℂ) (G χ) *
            (starRingEnd ℂ) (V χ))) by ring]
    congr 1
    rw [Finset.sum_mul_sum]
    apply Finset.sum_congr rfl
    intro χ _
    apply Finset.sum_congr rfl
    intro χ' _
    ring
  rw [hstep1]
  have hstep2 : ∑ x ∈ U, ∑ χ : DirichletCharacter ℂ q, ∑ χ' : DirichletCharacter ℂ q,
        (χ x * (starRingEnd ℂ) (χ' x)) *
          ((G χ * V χ) * (starRingEnd ℂ) (G χ' * V χ'))
      = ∑ χ : DirichletCharacter ℂ q, ∑ χ' : DirichletCharacter ℂ q,
          (∑ x ∈ U, χ x * (starRingEnd ℂ) (χ' x)) *
            ((G χ * V χ) * (starRingEnd ℂ) (G χ' * V χ')) := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro χ _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro χ' _
    rw [Finset.sum_mul]
  rw [hstep2]
  have hstep3 : ∑ χ : DirichletCharacter ℂ q, ∑ χ' : DirichletCharacter ℂ q,
        (∑ x ∈ U, χ x * (starRingEnd ℂ) (χ' x)) *
          ((G χ * V χ) * (starRingEnd ℂ) (G χ' * V χ'))
      = (Nat.totient q : ℂ) *
          ∑ χ : DirichletCharacter ℂ q,
            (G χ * V χ) * (starRingEnd ℂ) (G χ * V χ) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro χ _
    rw [Finset.sum_eq_single χ]
    · rw [column_orthogonality q χ χ, if_pos rfl]
    · intro χ' _ hne
      rw [column_orthogonality q χ χ', if_neg (Ne.symm hne), zero_mul]
    · intro hnot
      exact absurd (Finset.mem_univ χ) hnot
  rw [hstep3]
  have hcphi : c ^ 2 * (Nat.totient q : ℂ) = c := by
    rw [hc]
    field_simp [hphiC]
  rw [← mul_assoc, hcphi]


/-- Group a sum over all Dirichlet characters mod `q` by conductor. -/
lemma sum_chars_by_conductor (q : ℕ) [NeZero q] {M : Type*} [AddCommMonoid M]
    (f : DirichletCharacter ℂ q → M) :
    ∑ χ : DirichletCharacter ℂ q, f χ =
      ∑ d ∈ q.divisors, if hd : d ∣ q then
        ∑ χd ∈ (Finset.univ : Finset (DirichletCharacter ℂ d)).filter
          (fun χd => χd.IsPrimitive),
          f (DirichletCharacter.changeLevel hd χd)
        else 0 := by
  classical
  have himage : ∀ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)),
      χ.conductor ∈ q.divisors := by
    intro χ _
    exact Nat.mem_divisors.mpr ⟨DirichletCharacter.conductor_dvd_level χ, NeZero.ne q⟩
  rw [← Finset.sum_fiberwise_of_maps_to himage f]
  apply Finset.sum_congr rfl
  intro d hdmem
  have hdq : d ∣ q := (Nat.mem_divisors.mp hdmem).1
  rw [dif_pos hdq]
  -- show fiber sum equals primitive-character sum
  symm
  refine Finset.sum_bij
    (fun χd _ => DirichletCharacter.changeLevel hdq χd) ?_ ?_ ?_ ?_
  · intro χd hχd
    rw [Finset.mem_filter] at hχd ⊢
    refine ⟨Finset.mem_univ _, ?_⟩
    rw [DirichletCharacter.conductor_changeLevel χd hdq]
    exact hχd.2
  · intro χd₁ _ χd₂ _ heq
    exact DirichletCharacter.changeLevel_injective hdq heq
  · intro χ hχ
    rw [Finset.mem_filter] at hχ
    have hcond : χ.conductor = d := hχ.2
    cases hcond
    refine ⟨χ.primitiveCharacter, ?_, ?_⟩
    · rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ _, χ.primitiveCharacter_isPrimitive⟩
    · exact DirichletCharacter.changeLevel_primitiveCharacter χ
  · intro χd _
    rfl

/-- Pointwise Bombieri–Selberg decomposition for a modulus coprime to the support. -/
lemma char_decomp_pointwise (q : ℕ) [NeZero q] (hq : 1 ≤ q)
    (A : Finset ℕ) (β : ℕ → ℂ) (hβ : ∀ n ∈ A, β n ≠ 0 → Nat.Coprime n q) :
    ∑ b ∈ (Finset.Icc 1 q).filter (fun b => Nat.Coprime b q),
      ‖∑ n ∈ A, β n * ZMod.stdAddChar ((n : ZMod q) * (b : ZMod q))‖ ^ 2
    = ∑ d ∈ q.divisors,
        if Squarefree (q / d) ∧ Nat.Coprime (q / d) d then
          (d : ℝ) / ((Nat.totient d : ℝ) * (Nat.totient (q / d) : ℝ)) *
            ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ d)).filter
              (fun χ => χ.IsPrimitive),
              ‖∑ n ∈ A, β n * χ (n : ZMod d)‖ ^ 2
        else 0 := by
  classical
  set ψq : AddChar (ZMod q) ℂ := ZMod.stdAddChar with hψq
  rw [sum_B_normSq_eq_chars q hq A β hβ]
  have hU : ∀ {d : ℕ} [NeZero d] (hd : d ∣ q) (χd : DirichletCharacter ℂ d),
      (∑ n ∈ A, β n * (DirichletCharacter.changeLevel hd χd) (n : ZMod q))
        = ∑ n ∈ A, β n * χd (n : ZMod d) := by
    intro d _ hd χd
    apply Finset.sum_congr rfl
    intro n hn
    by_cases hbn : β n = 0
    · simp [hbn]
    · have hcop : Nat.Coprime n q := hβ n hn hbn
      have hcl := DirichletCharacter.changeLevel_eq_cast_of_dvd' χd hd
        (a := (n : ℤ)) (Nat.isCoprime_iff_coprime.mpr hcop)
      congr 1
      simpa using hcl
  rw [sum_chars_by_conductor q (fun χ : DirichletCharacter ℂ q =>
    ‖gaussSum χ⁻¹ ψq‖ ^ 2 * ‖∑ n ∈ A, β n * χ (n : ZMod q)‖ ^ 2)]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro d hdmem
  have hdq : d ∣ q := (Nat.mem_divisors.mp hdmem).1
  have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hdq (Nat.pos_of_ne_zero (NeZero.ne q))
  haveI : NeZero d := ⟨hdpos.ne'⟩
  rw [dif_pos hdq]
  -- factor out 1/φ(q) and rewrite each summand
  rw [Finset.mul_sum]
  have hsummand : ∀ χd ∈ (Finset.univ : Finset (DirichletCharacter ℂ d)).filter
      (fun χd => χd.IsPrimitive),
      (1 / (Nat.totient q : ℝ)) *
        (‖gaussSum (DirichletCharacter.changeLevel hdq χd)⁻¹ ψq‖ ^ 2 *
          ‖∑ n ∈ A, β n * (DirichletCharacter.changeLevel hdq χd) (n : ZMod q)‖ ^ 2)
      = if Squarefree (q / d) ∧ Nat.Coprime (q / d) d then
          (1 / (Nat.totient q : ℝ)) * ((d : ℝ) *
            ‖∑ n ∈ A, β n * χd (n : ZMod d)‖ ^ 2)
        else 0 := by
    intro χd hχd
    have hprim : χd.IsPrimitive := (Finset.mem_filter.mp hχd).2
    have hprimInv : (χd⁻¹).IsPrimitive := by
      simpa only [DirichletCharacter.isPrimitive_def, DirichletCharacter.conductor_inv] using hprim
    have hinv : (DirichletCharacter.changeLevel hdq χd)⁻¹ =
        DirichletCharacter.changeLevel hdq (χd⁻¹) := by
      rw [← map_inv]
    rw [hU hdq χd]
    rw [hinv, normSq_gaussSum_changeLevel_eq hdq (χd⁻¹) hprimInv]
    split_ifs with hcond
    · ring
    · ring
  rw [Finset.sum_congr rfl hsummand]
  by_cases hcond : Squarefree (q / d) ∧ Nat.Coprime (q / d) d
  · have hsumcond : ∀ χd ∈ (Finset.univ : Finset (DirichletCharacter ℂ d)).filter
        (fun χd => χd.IsPrimitive),
        (if Squarefree (q / d) ∧ Nat.Coprime (q / d) d then
          (1 / (Nat.totient q : ℝ)) * ((d : ℝ) *
            ‖∑ n ∈ A, β n * χd (n : ZMod d)‖ ^ 2) else 0)
        = (1 / (Nat.totient q : ℝ)) * ((d : ℝ) *
            ‖∑ n ∈ A, β n * χd (n : ZMod d)‖ ^ 2) := by
      intro χd _
      rw [if_pos hcond]
    rw [Finset.sum_congr rfl hsumcond]
    rw [if_pos hcond, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro χd _
    -- simplify coefficient using φ(q)=φ(d)φ(q/d)
    have hcop : Nat.Coprime d (q / d) := hcond.2.symm
    have hmul : d * (q / d) = q := Nat.mul_div_cancel' hdq
    have hphi : (Nat.totient q : ℝ) = (Nat.totient d : ℝ) * (Nat.totient (q / d) : ℝ) := by
      nth_rewrite 1 [← hmul]
      rw [Nat.totient_mul hcop, Nat.cast_mul]
    have hphi0 : (Nat.totient (q / d) : ℝ) ≠ 0 := by
      have : 0 < q / d := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne q)) hdq) hdpos
      exact_mod_cast (Nat.totient_pos.mpr this).ne'
    have hd0 : (Nat.totient d : ℝ) ≠ 0 := by
      exact_mod_cast (Nat.totient_pos.mpr hdpos).ne'
    rw [hphi]
    field_simp [hd0, hphi0]
  · rw [if_neg hcond]
    apply Finset.sum_eq_zero
    intro χd _
    rw [if_neg hcond]



end LeanLab.Ternary.Task580
