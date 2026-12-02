/-
The nonprincipal character block of the local major arc integral at an integer
residual, cut into three steps: the number of nonprincipal characters of the
modulus, the pairs of characters whose product is principal, and the pairs of
characters whose product is not principal.

The block is the double sum of the ordered character pair contribution over the
nonprincipal characters of the modulus. Summing over the second character index
first, for a fixed nonprincipal character, splits that inner sum into the pairs
whose product is the principal character and the pairs whose product is not: the
first group carries the full reduced residue phase and the second is where the
character square saves a factor of the modulus. Counting the nonprincipal
characters then multiplies the one-index bound by at most the totient, which is
what removes the modulus from the final bound.
-/
import LeanLab.Linnik1951.Base491b
import LeanLab.Linnik1951.InducedGauss1129

namespace LeanLab.Linnik1951

open Finset MeasureTheory

/-! ### Sums over `ZMod q` and over `range q` -/

private lemma sum_range_eq_sum_zmod (q : ℕ) [NeZero q] (f : ZMod q → ℂ) :
    ∑ a ∈ Finset.range q, f (a : ZMod q) = ∑ a : ZMod q, f a := by
  have h := Finset.sum_bij (M := ℂ) (s := Finset.range q) (t := (Finset.univ : Finset (ZMod q)))
    (f := fun a : ℕ => f (a : ZMod q)) (g := f) (fun a _ => (a : ZMod q))
    (fun a _ => Finset.mem_univ _)
    (fun a ha b hb hab => by
      have hv := congrArg ZMod.val hab
      simpa [ZMod.val_natCast, Nat.mod_eq_of_lt (Finset.mem_range.mp ha),
        Nat.mod_eq_of_lt (Finset.mem_range.mp hb)] using hv)
    (fun b _ => ⟨b.val, Finset.mem_range.mpr (ZMod.val_lt b), ZMod.natCast_zmod_val b⟩)
    (fun a _ => rfl)
  simpa using h

private lemma stdAddChar_nat_eq (q : ℕ) [NeZero q] (a : ℕ) :
    ZMod.stdAddChar (a : ZMod q) =
      Complex.exp (((2 * Real.pi * ((a : ℝ) / q) : ℝ) : ℂ) * Complex.I) := by
  rw [← Int.cast_natCast (R := ZMod q) a, ZMod.stdAddChar_coe (a : ℤ)]
  congr 1
  push_cast
  ring

/-- The conjugate reduced residue Gauss sum is the conjugate of the Gauss sum of
the Dirichlet character against the standard additive character. -/
private lemma conjugateGauss491_eq_star_gaussSum (q : ℕ) [NeZero q]
    (χ : DirichletCharacter ℂ q) :
    conjugateGauss491 q χ = star (gaussSum χ (ZMod.stdAddChar (N := q))) := by
  classical
  set ee : ℕ → ℂ := fun a =>
    Complex.exp (((2 * Real.pi * ((a : ℝ) / q) : ℝ) : ℂ) * Complex.I) with hee
  have hterm : ∀ a ∈ Finset.range q,
      χ a * ee a = χ (a : ZMod q) * ZMod.stdAddChar (a : ZMod q) := by
    intro a ha
    by_cases hc : Nat.Coprime a q
    · have heq : ZMod.stdAddChar (a : ZMod q) = ee a := (stdAddChar_nat_eq q a).trans rfl
      rw [heq]
    · have hunit : ¬ IsUnit ((a : ℕ) : ZMod q) := by rwa [ZMod.isUnit_iff_coprime]
      rw [MulChar.map_nonunit _ hunit, zero_mul, zero_mul]
  have hsub : ∑ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q), χ a * ee a
      = ∑ a ∈ Finset.range q, χ a * ee a := by
    refine Finset.sum_subset (Finset.filter_subset _ _) ?_
    intro a ha hnot
    have hnc : ¬ Nat.Coprime a q := by
      intro hc; exact hnot (Finset.mem_filter.mpr ⟨ha, hc⟩)
    have hunit : ¬ IsUnit ((a : ℕ) : ZMod q) := by rwa [ZMod.isUnit_iff_coprime]
    rw [MulChar.map_nonunit _ hunit, zero_mul]
  unfold conjugateGauss491 gaussSum
  congr 1
  rw [hsub, Finset.sum_congr rfl hterm,
    sum_range_eq_sum_zmod q (fun x => χ x * ZMod.stdAddChar x)]

/-! ### The Gauss sum norm bound `‖τ(χ)‖ ≤ √q` -/

private lemma gaussSum_norm_le491 (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) :
    ‖gaussSum χ (ZMod.stdAddChar (N := q))‖ ≤ Real.sqrt q := by
  classical
  let e : AddChar (ZMod q) ℂ := ZMod.stdAddChar
  let G : ZMod q → ℂ := fun a => gaussSum χ (e.mulShift a)
  have hortho (t : ZMod q) : ∑ a : ZMod q, e (t * a) = if t = 0 then (q : ℂ) else 0 := by
    by_cases ht : t = 0
    · subst ht
      simp [e]
    · rw [ite_eq_right ht]
      change ∑ a : ZMod q, (e.mulShift t) a = 0
      refine AddChar.sum_eq_zero_of_ne_one (R' := ℂ) ?_
      intro h1
      have h2 : ZMod.stdAddChar t = 1 := by
        have hv := DFunLike.congr_fun h1 (1 : ZMod q)
        simpa [e, AddChar.mulShift_apply] using hv
      exact ht (ZMod.injective_stdAddChar (by simpa using h2))
  have hnorm_e (x : ZMod q) : ‖e x‖ = 1 := by
    show ‖ZMod.stdAddChar x‖ = 1
    rw [ZMod.stdAddChar_apply]; exact Circle.norm_coe _
  have hstar (x : ZMod q) : star (e x) = e (-x) := by
    have h2 : e x * e (-x) = 1 := by
      rw [← AddChar.map_add_eq_mul, add_neg_cancel, AddChar.map_zero_eq_one]
    have h1 : e x * star (e x) = 1 := by
      have h := Complex.mul_conj' (e x)
      rw [hnorm_e] at h
      simpa using h
    refine mul_left_cancel₀ (b := star (e x)) (c := e (-x)) ?_ (h1.trans h2.symm)
    intro h
    have hz := hnorm_e x
    rw [h, norm_zero] at hz
    norm_num at hz
  have henergy : (∑ a : ZMod q, G a * star (G a)) =
      q * ∑ x : ZMod q, χ x * star (χ x) := by
    simp only [G, gaussSum, star_sum, star_mul, AddChar.mulShift_apply]
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro x _
    rw [Finset.sum_comm]
    have hterm (a y : ZMod q) :
        χ x * e (a * x) * (star (e (a * y)) * star (χ y)) =
          (χ x * star (χ y)) * e ((x - y) * a) := by
      rw [hstar]
      calc
        _ = (χ x * star (χ y)) * (e (a * x) * e (-(a * y))) := by ring
        _ = _ := by rw [← AddChar.map_add_eq_mul]; congr 2 <;> ring
    simp_rw [hterm]
    simp_rw [← Finset.mul_sum, hortho]
    simp [sub_eq_zero, mul_ite]
    ring
  have hchars : (∑ x : ZMod q, χ x * star (χ x)) = (q.totient : ℂ) := by
    have ht (x : ZMod q) : χ x * star (χ x) = (1 : DirichletCharacter ℂ q) x := by
      by_cases hx : IsUnit x
      · change χ x * (starRingEnd ℂ) (χ x) = _
        rw [Complex.mul_conj', ← hx.unit_spec, χ.unit_norm_eq_one]
        simp [MulChar.one_apply hx]
      · simp [MulChar.map_nonunit _ hx]
    simp_rw [ht]
    rw [MulChar.sum_one_eq_card_units, ZMod.card_units_eq_totient]
  rw [hchars] at henergy
  change (∑ a : ZMod q, G a * (starRingEnd ℂ) (G a)) = _ at henergy
  simp_rw [Complex.mul_conj'] at henergy
  have hreal : (∑ a : ZMod q, ‖G a‖ ^ 2) = (q : ℝ) * q.totient := by
    exact_mod_cast henergy
  have hunit (u : (ZMod q)ˣ) : ‖G u‖ = ‖gaussSum χ e‖ := by
    dsimp [G]
    rw [gaussSum_mulShift_eq, norm_mul, DirichletCharacter.unit_norm_eq_one, one_mul]
  have htriv : (∑ a : ZMod q, ((1 : DirichletCharacter ℂ q) a).re) = (q.totient : ℝ) := by
    have h := MulChar.sum_one_eq_card_units (R := ZMod q) (R' := ℂ)
    rw [ZMod.card_units_eq_totient] at h
    have hh := congrArg (fun z : ℂ => Complex.reCLM z) h
    rw [map_sum] at hh
    simpa using hh
  have hlow : (q.totient : ℝ) * ‖gaussSum χ e‖ ^ 2 ≤ ∑ a : ZMod q, ‖G a‖ ^ 2 := by
    calc
      _ = ∑ a : ZMod q, ((1 : DirichletCharacter ℂ q) a).re * ‖gaussSum χ e‖ ^ 2 := by
        rw [← Finset.sum_mul, htriv]
      _ ≤ _ := by
        apply Finset.sum_le_sum
        intro a _
        by_cases ha : IsUnit a
        · rw [← ha.unit_spec, MulChar.one_apply (Units.isUnit ha.unit), Complex.one_re, one_mul,
            hunit]
        · rw [MulChar.map_nonunit _ ha, Complex.zero_re, zero_mul]
          positivity
  have hpos : (0 : ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.mpr (NeZero.pos q)
  rw [Real.le_sqrt (norm_nonneg _) (by positivity)]
  change ‖gaussSum χ e‖ ^ 2 ≤ (q : ℝ)
  rw [hreal] at hlow
  nlinarith

private lemma conjugateGauss491_norm_le (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) :
    ‖conjugateGauss491 q χ‖ ≤ Real.sqrt q := by
  rw [conjugateGauss491_eq_star_gaussSum, norm_star]
  exact gaussSum_norm_le491 q χ

/-! ### The Ramanujan sum bound -/

private lemma signedRamanujan491_norm_le (q : ℕ) (hq : 1 ≤ q) (n : ℤ) :
    ‖signedRamanujan491 q n‖ ≤ (q.totient : ℝ) := by
  classical
  have hterm : ∀ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q),
      ‖Complex.exp (((2 * Real.pi * (n : ℝ) * ((a : ℝ) / q) : ℝ) : ℂ) * Complex.I)‖ = 1 := by
    intro a ha
    exact Complex.norm_exp_ofReal_mul_I _
  have hcard : ((Finset.range q).filter (fun a => Nat.Coprime a q)).card = q.totient := by
    rw [Nat.totient_eq_card_coprime]
    congr 1
    exact Finset.filter_congr (fun a _ => Nat.coprime_comm)
  unfold signedRamanujan491
  calc ‖∑ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q),
        Complex.exp (((2 * Real.pi * (n : ℝ) * ((a : ℝ) / q) : ℝ) : ℂ) * Complex.I)‖
      ≤ ∑ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q),
          ‖Complex.exp (((2 * Real.pi * (n : ℝ) * ((a : ℝ) / q) : ℝ) : ℂ) * Complex.I)‖ :=
        norm_sum_le _ _
    _ = ∑ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q), (1 : ℝ) :=
        Finset.sum_congr rfl hterm
    _ = (((Finset.range q).filter (fun a => Nat.Coprime a q)).card : ℝ) := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_one]
    _ = (q.totient : ℝ) := by rw [hcard]

/-! ### Summability and pointwise bounds for the character prime series -/

private lemma primes_exp_summable (N : ℕ) (hN : 1 ≤ N) :
    Summable (fun p : Nat.Primes => Real.exp (-(((p : ℕ) : ℝ)) / N)) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hr0 : 0 ≤ Real.exp (-(1 / (N : ℝ))) := (Real.exp_pos _).le
  have hr1 : Real.exp (-(1 / (N : ℝ))) < 1 := by
    rw [Real.exp_neg, inv_lt_one_iff₀]
    right
    exact Real.one_lt_exp_iff.mpr (by positivity)
  have hcomp : Summable (fun p : Nat.Primes => Real.exp (-(1 / (N : ℝ))) ^ (p : ℕ)) :=
    (summable_geometric_of_lt_one hr0 hr1).subtype _
  refine hcomp.congr (fun p => ?_)
  have hp : -(((p : ℕ) : ℝ)) / (N : ℝ) = ((p : ℕ) : ℝ) * (-(1 / (N : ℝ))) := by ring
  rw [hp, Real.exp_nat_mul]

private lemma characterPrime280_continuous (q : ℕ) (χ : DirichletCharacter ℂ q) (N : ℕ)
    (hN : 1 ≤ N) :
    Continuous (fun α : ℝ => characterPrime280 χ N α) := by
  unfold characterPrime280
  refine continuous_tsum (u := fun p : Nat.Primes => Real.exp (-(((p : ℕ) : ℝ)) / N))
    (f := fun (p : Nat.Primes) (α : ℝ) =>
    χ (p : ℕ) * (Real.exp (-(((p : ℕ) : ℝ)) / N) : ℂ) *
      Complex.exp ((-(2 * Real.pi * α * ((p : ℕ) : ℝ)) : ℝ) * Complex.I)) ?_ ?_ ?_
  · intro p
    fun_prop
  · exact primes_exp_summable N hN
  · intro p x
    have h1 : ‖χ ((p : ℕ) : ZMod q)‖ ≤ 1 := DirichletCharacter.norm_le_one χ ((p : ℕ) : ZMod q)
    have h2 : 0 < Real.exp (-(((p : ℕ) : ℝ)) / N) := Real.exp_pos _
    have h3 : ‖((Real.exp (-(((p : ℕ) : ℝ)) / N) : ℝ) : ℂ)‖ =
        Real.exp (-(((p : ℕ) : ℝ)) / N) := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg h2.le]
    rw [norm_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, h3]
    nlinarith

private lemma characterPrime280_bound (q : ℕ) (χ : DirichletCharacter ℂ q) (N : ℕ)
    (hN : 1 ≤ N) (α : ℝ) :
    ‖characterPrime280 χ N α‖ ≤
      ∑' p : Nat.Primes, Real.exp (-(((p : ℕ) : ℝ)) / N) := by
  have hsum := primes_exp_summable N hN
  have hu : ∀ p : Nat.Primes,
      ‖χ (p : ℕ) * (Real.exp (-(((p : ℕ) : ℝ)) / N) : ℂ) *
        Complex.exp ((-(2 * Real.pi * α * ((p : ℕ) : ℝ)) : ℝ) * Complex.I)‖ ≤
        Real.exp (-(((p : ℕ) : ℝ)) / N) := by
    intro p
    have h1 : ‖χ ((p : ℕ) : ZMod q)‖ ≤ 1 := DirichletCharacter.norm_le_one χ ((p : ℕ) : ZMod q)
    have h2 : 0 < Real.exp (-(((p : ℕ) : ℝ)) / N) := Real.exp_pos _
    have h3 : ‖((Real.exp (-(((p : ℕ) : ℝ)) / N) : ℝ) : ℂ)‖ =
        Real.exp (-(((p : ℕ) : ℝ)) / N) := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg h2.le]
    rw [norm_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, h3]
    nlinarith
  have hs : Summable (fun p : Nat.Primes =>
      ‖χ (p : ℕ) * (Real.exp (-(((p : ℕ) : ℝ)) / N) : ℂ) *
        Complex.exp ((-(2 * Real.pi * α * ((p : ℕ) : ℝ)) : ℝ) * Complex.I)‖) :=
    hsum.of_nonneg_of_le (fun p => norm_nonneg _) hu
  unfold characterPrime280
  calc ‖∑' p : Nat.Primes, χ (p : ℕ) * (Real.exp (-(((p : ℕ) : ℝ)) / N) : ℂ) *
        Complex.exp ((-(2 * Real.pi * α * ((p : ℕ) : ℝ)) : ℝ) * Complex.I)‖
      ≤ _ := norm_tsum_le_tsum_norm hs
    _ ≤ ∑' p : Nat.Primes, Real.exp (-(((p : ℕ) : ℝ)) / N) :=
        hs.tsum_le_tsum hu hsum

/-! ### Window energy from the Mellin input -/

/-- The local character pair integral over the window is bounded by the Mellin
input applied to the two characters, through the elementary quadratic bound and
the uniform boundedness of the character prime series. -/
private lemma window_energy_le (hM : MellinBound280) :
    ∃ B : ℝ, 0 < B ∧ ∃ N0 : ℕ, ∀ N : ℕ, N0 < N →
      ∀ q : ℕ, ∀ hq : 1 ≤ q, (q : ℝ) ≤ (N : ℝ) ^ (1 / 10 : ℝ) →
        letI : NeZero q := ⟨by omega⟩
        ∀ n : ℤ, ∀ χ ψ : DirichletCharacter ℂ q, χ ≠ 1 → ψ ≠ 1 →
          ‖∫ z in -(1 / ((q : ℝ) * (N : ℝ) ^ (1 / 7 : ℝ)))..
              (1 / ((q : ℝ) * (N : ℝ) ^ (1 / 7 : ℝ))),
            characterPrime280 χ N z * characterPrime280 ψ N z *
              Complex.exp (((2 * Real.pi * (n : ℝ) * z : ℝ) : ℂ) * Complex.I)‖ ≤
          B * (N : ℝ) / ((q : ℝ) * (N : ℝ) ^ (1 / 7 : ℝ)) * Real.log N ^ 13 := by
  classical
  obtain ⟨B, hB, N0, hN0⟩ := hM
  refine ⟨B, hB, max N0 1, ?_⟩
  intro N hN q hq hqQ
  letI : NeZero q := ⟨by omega⟩
  intro n χ ψ hχ hψ
  have hN1 : N0 < N := lt_of_le_of_lt (le_max_left _ _) hN
  have hNge1 : 1 ≤ N := le_of_lt (lt_of_le_of_lt (le_max_right _ _) hN)
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (show 0 < q by omega)
  have hτpos : (0 : ℝ) < (N : ℝ) ^ (1 / 7 : ℝ) := Real.rpow_pos_of_pos hNpos _
  have hQ7 : (q : ℝ) ≤ (N : ℝ) ^ (1 / 7 : ℝ) := by
    refine le_trans hqQ (Real.rpow_le_rpow_of_exponent_le ?_ ?_)
    · exact_mod_cast hNge1
    · norm_num
  have hMχ₀ := hN0 N hN1 q hq hQ7 χ hχ
  have hMψ₀ := hN0 N hN1 q hq hQ7 ψ hψ
  have hS0 : 0 ≤ ∑' p : Nat.Primes, Real.exp (-(((p : ℕ) : ℝ)) / N) :=
    tsum_nonneg (fun p => (Real.exp_pos _).le)
  have hbχ : ∀ z : ℝ, ‖characterPrime280 χ N z‖ ≤
      ∑' p : Nat.Primes, Real.exp (-(((p : ℕ) : ℝ)) / N) :=
    fun z => characterPrime280_bound q χ N hNge1 z
  have hbψ : ∀ z : ℝ, ‖characterPrime280 ψ N z‖ ≤
      ∑' p : Nat.Primes, Real.exp (-(((p : ℕ) : ℝ)) / N) :=
    fun z => characterPrime280_bound q ψ N hNge1 z
  have hmeasχ : Measurable (fun z : ℝ => characterPrime280 χ N z) :=
    (characterPrime280_continuous q χ N hNge1).measurable
  have hmeasψ : Measurable (fun z : ℝ => characterPrime280 ψ N z) :=
    (characterPrime280_continuous q ψ N hNge1).measurable
  set a : ℝ := -(1 / ((q : ℝ) * (N : ℝ) ^ (1 / 7 : ℝ))) with ha
  set b : ℝ := 1 / ((q : ℝ) * (N : ℝ) ^ (1 / 7 : ℝ)) with hb
  have hδpos : 0 < b := by rw [hb]; positivity
  have hab : a ≤ b := by rw [ha, hb]; linarith
  set S : ℝ := ∑' p : Nat.Primes, Real.exp (-(((p : ℕ) : ℝ)) / N) with hS
  have hMχ : ∫ z in a..b, ‖characterPrime280 χ N z‖ ^ 2 ≤
      B * (N : ℝ) / ((q : ℝ) * (N : ℝ) ^ (1 / 7 : ℝ)) * Real.log N ^ 13 := hMχ₀
  have hMψ : ∫ z in a..b, ‖characterPrime280 ψ N z‖ ^ 2 ≤
      B * (N : ℝ) / ((q : ℝ) * (N : ℝ) ^ (1 / 7 : ℝ)) * Real.log N ^ 13 := hMψ₀
  haveI : IsFiniteMeasure (volume.restrict (Set.uIoc a b)) := by
    rw [Set.uIoc_of_le hab]
    infer_instance
  have hIχ : IntervalIntegrable (fun z : ℝ => ‖characterPrime280 χ N z‖ ^ 2) volume a b := by
    rw [intervalIntegrable_iff]
    refine Integrable.of_bound ?_ (S ^ 2) ?_
    · exact (hmeasχ.norm.pow_const 2).aestronglyMeasurable
    · filter_upwards with z
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      have h1 := hbχ z
      have h2 : 0 ≤ ‖characterPrime280 χ N z‖ := norm_nonneg _
      have h3 : 0 ≤ S := hS0
      nlinarith
  have hIψ : IntervalIntegrable (fun z : ℝ => ‖characterPrime280 ψ N z‖ ^ 2) volume a b := by
    rw [intervalIntegrable_iff]
    refine Integrable.of_bound ?_ (S ^ 2) ?_
    · exact (hmeasψ.norm.pow_const 2).aestronglyMeasurable
    · filter_upwards with z
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      have h1 := hbψ z
      have h2 : 0 ≤ ‖characterPrime280 ψ N z‖ := norm_nonneg _
      have h3 : 0 ≤ S := hS0
      nlinarith
  have hInorm : IntervalIntegrable (fun z : ℝ =>
      ‖characterPrime280 χ N z * characterPrime280 ψ N z *
        Complex.exp (((2 * Real.pi * (n : ℝ) * z : ℝ) : ℂ) * Complex.I)‖) volume a b := by
    rw [intervalIntegrable_iff]
    refine Integrable.of_bound ?_ (S * S) ?_
    · refine Measurable.aestronglyMeasurable ?_
      exact ((hmeasχ.mul hmeasψ).mul (by fun_prop : Measurable
        (fun z : ℝ => Complex.exp (((2 * Real.pi * (n : ℝ) * z : ℝ) : ℂ) * Complex.I)))).norm
    · filter_upwards with z
      rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _),
        norm_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]
      have h1 := hbχ z
      have h2 := hbψ z
      have h3 : 0 ≤ ‖characterPrime280 χ N z‖ := norm_nonneg _
      have h4 : 0 ≤ ‖characterPrime280 ψ N z‖ := norm_nonneg _
      have h5 : 0 ≤ S := hS0
      nlinarith
  have hIam : IntervalIntegrable (fun z : ℝ =>
      (‖characterPrime280 χ N z‖ ^ 2 + ‖characterPrime280 ψ N z‖ ^ 2) / 2) volume a b :=
    (hIχ.add hIψ).div_const 2
  have hstep1 : ‖∫ z in a..b, characterPrime280 χ N z * characterPrime280 ψ N z *
        Complex.exp (((2 * Real.pi * (n : ℝ) * z : ℝ) : ℂ) * Complex.I)‖ ≤
      ∫ z in a..b, ‖characterPrime280 χ N z * characterPrime280 ψ N z *
        Complex.exp (((2 * Real.pi * (n : ℝ) * z : ℝ) : ℂ) * Complex.I)‖ := by
    rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hab]
    exact norm_integral_le_integral_norm _
  have hstep2 : ∫ z in a..b, ‖characterPrime280 χ N z * characterPrime280 ψ N z *
        Complex.exp (((2 * Real.pi * (n : ℝ) * z : ℝ) : ℂ) * Complex.I)‖ ≤
      ∫ z in a..b, (‖characterPrime280 χ N z‖ ^ 2 + ‖characterPrime280 ψ N z‖ ^ 2) / 2 := by
    refine intervalIntegral.integral_mono hab hInorm hIam (fun z => ?_)
    rw [norm_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]
    nlinarith [sq_nonneg (‖characterPrime280 χ N z‖ - ‖characterPrime280 ψ N z‖)]
  have hlin : ∫ z in a..b, (‖characterPrime280 χ N z‖ ^ 2 + ‖characterPrime280 ψ N z‖ ^ 2) / 2 =
      ((∫ z in a..b, ‖characterPrime280 χ N z‖ ^ 2) +
        (∫ z in a..b, ‖characterPrime280 ψ N z‖ ^ 2)) / 2 := by
    rw [show (fun z : ℝ => (‖characterPrime280 χ N z‖ ^ 2 + ‖characterPrime280 ψ N z‖ ^ 2) / 2)
        = fun z => (1 / 2 : ℝ) * (‖characterPrime280 χ N z‖ ^ 2 + ‖characterPrime280 ψ N z‖ ^ 2)
        from by funext z; ring]
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add hIχ hIψ]
    ring
  have hgoal : ∫ z in a..b, (‖characterPrime280 χ N z‖ ^ 2 + ‖characterPrime280 ψ N z‖ ^ 2) / 2 ≤
      B * (N : ℝ) / ((q : ℝ) * (N : ℝ) ^ (1 / 7 : ℝ)) * Real.log N ^ 13 := by
    rw [hlin]
    rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 2)]
    calc (∫ z in a..b, ‖characterPrime280 χ N z‖ ^ 2) +
          (∫ z in a..b, ‖characterPrime280 ψ N z‖ ^ 2)
        ≤ B * (N : ℝ) / ((q : ℝ) * (N : ℝ) ^ (1 / 7 : ℝ)) * Real.log N ^ 13 +
          B * (N : ℝ) / ((q : ℝ) * (N : ℝ) ^ (1 / 7 : ℝ)) * Real.log N ^ 13 :=
          add_le_add hMχ hMψ
      _ = B * (N : ℝ) / ((q : ℝ) * (N : ℝ) ^ (1 / 7 : ℝ)) * Real.log N ^ 13 * 2 := by ring
  calc ‖∫ z in a..b, characterPrime280 χ N z * characterPrime280 ψ N z *
        Complex.exp (((2 * Real.pi * (n : ℝ) * z : ℝ) : ℂ) * Complex.I)‖
      ≤ ∫ z in a..b, ‖characterPrime280 χ N z * characterPrime280 ψ N z *
          Complex.exp (((2 * Real.pi * (n : ℝ) * z : ℝ) : ℂ) * Complex.I)‖ := hstep1
    _ ≤ ∫ z in a..b, (‖characterPrime280 χ N z‖ ^ 2 + ‖characterPrime280 ψ N z‖ ^ 2) / 2 := hstep2
    _ ≤ B * (N : ℝ) / ((q : ℝ) * (N : ℝ) ^ (1 / 7 : ℝ)) * Real.log N ^ 13 := hgoal


/-! ### The principal product pair, `ψ = χ⁻¹` -/

private lemma characterPair491_principal_le (hM : MellinBound280) :
    ∃ C : ℝ, 0 < C ∧ ∃ N0 : ℕ, ∀ N : ℕ, N0 < N →
      ∀ q : ℕ, ∀ hq : 1 ≤ q, (q : ℝ) ≤ (N : ℝ) ^ (1 / 10 : ℝ) →
        letI : NeZero q := ⟨by omega⟩
        ∀ n : ℤ, ∀ χ : DirichletCharacter ℂ q, χ ≠ 1 →
          ‖characterPair491 N q n χ χ⁻¹‖ ≤
            C * (N : ℝ) / (N : ℝ) ^ (1 / 7 : ℝ) * Real.log N ^ 13 /
              (q.totient : ℝ) := by
  classical
  obtain ⟨B, hB, NB, hNB⟩ := window_energy_le hM
  refine ⟨B, hB, max NB 1, ?_⟩
  intro N hN q hq hqQ
  letI : NeZero q := ⟨by omega⟩
  intro n χ hχ
  have hN1 : NB < N := lt_of_le_of_lt (le_max_left _ _) hN
  have hNge1 : 1 ≤ N := le_of_lt (lt_of_le_of_lt (le_max_right _ _) hN)
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (show 0 < q by omega)
  have hφpos : (0 : ℝ) < (q.totient : ℝ) := by
    exact_mod_cast Nat.totient_pos.mpr (show 0 < q by omega)
  have hτpos : (0 : ℝ) < (N : ℝ) ^ (1 / 7 : ℝ) := Real.rpow_pos_of_pos hNpos _
  have hχinv : χ⁻¹ ≠ 1 := by
    intro h1
    apply hχ
    have hc := congrArg (fun x : DirichletCharacter ℂ q => x⁻¹) h1
    simpa using hc
  have hsum : (∑ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q),
        χ a * χ⁻¹ a * Complex.exp (((2 * Real.pi * (n : ℝ) * ((a : ℝ) / q) : ℝ) : ℂ) *
          Complex.I)) = signedRamanujan491 q n := by
    unfold signedRamanujan491
    apply Finset.sum_congr rfl
    intro a ha
    have hcop : Nat.Coprime a q := (Finset.mem_filter.mp ha).2
    have hunit : IsUnit ((a : ℕ) : ZMod q) := (ZMod.isUnit_iff_coprime a q).mpr hcop
    have h1 : χ ((a : ℕ) : ZMod q) * χ⁻¹ ((a : ℕ) : ZMod q) = 1 := by
      rw [← MulChar.mul_apply, mul_inv_cancel, MulChar.one_apply hunit]
    rw [h1, one_mul]
  have hG1 : ‖conjugateGauss491 q χ‖ ≤ Real.sqrt (q : ℝ) := conjugateGauss491_norm_le q χ
  have hG2 : ‖conjugateGauss491 q χ⁻¹‖ ≤ Real.sqrt (q : ℝ) := conjugateGauss491_norm_le q χ⁻¹
  have hS : ‖signedRamanujan491 q n‖ ≤ (q.totient : ℝ) := signedRamanujan491_norm_le q hq n
  have hI := hNB N hN1 q hq hqQ n χ χ⁻¹ hχ hχinv
  have hfac : characterPair491 N q n χ χ⁻¹ =
      (1 / (q.totient : ℂ) ^ 2) * conjugateGauss491 q χ * conjugateGauss491 q χ⁻¹ *
        signedRamanujan491 q n *
        (∫ z in -(1 / ((q : ℝ) * (N : ℝ) ^ (1 / 7 : ℝ)))..
            (1 / ((q : ℝ) * (N : ℝ) ^ (1 / 7 : ℝ))),
          characterPrime280 χ N z * characterPrime280 χ⁻¹ N z *
            Complex.exp (((2 * Real.pi * (n : ℝ) * z : ℝ) : ℂ) * Complex.I)) := by
    unfold characterPair491
    rw [hsum]
  have hn1 : ‖(1 / (q.totient : ℂ) ^ 2)‖ = 1 / (q.totient : ℝ) ^ 2 := by
    rw [norm_div, norm_one, norm_pow, Complex.norm_natCast]
  have hqleq : ‖conjugateGauss491 q χ‖ * ‖conjugateGauss491 q χ⁻¹‖ ≤ (q : ℝ) := by
    have h := mul_le_mul hG1 hG2 (norm_nonneg _) (Real.sqrt_nonneg (q : ℝ))
    rwa [Real.mul_self_sqrt (le_of_lt hqpos)] at h
  have hb1 : (1 / (q.totient : ℝ) ^ 2) *
        (‖conjugateGauss491 q χ‖ * ‖conjugateGauss491 q χ⁻¹‖) ≤
      (1 / (q.totient : ℝ) ^ 2) * (q : ℝ) :=
    mul_le_mul_of_nonneg_left hqleq (by positivity)
  have hb2 : ((1 / (q.totient : ℝ) ^ 2) *
        (‖conjugateGauss491 q χ‖ * ‖conjugateGauss491 q χ⁻¹‖)) *
        ‖signedRamanujan491 q n‖ ≤
      ((1 / (q.totient : ℝ) ^ 2) * (q : ℝ)) * (q.totient : ℝ) :=
    mul_le_mul hb1 hS (norm_nonneg _) (by positivity)
  have hb3 : (((1 / (q.totient : ℝ) ^ 2) *
        (‖conjugateGauss491 q χ‖ * ‖conjugateGauss491 q χ⁻¹‖)) *
        ‖signedRamanujan491 q n‖) *
        ‖∫ z in -(1 / ((q : ℝ) * (N : ℝ) ^ (1 / 7 : ℝ)))..
            (1 / ((q : ℝ) * (N : ℝ) ^ (1 / 7 : ℝ))),
          characterPrime280 χ N z * characterPrime280 χ⁻¹ N z *
            Complex.exp (((2 * Real.pi * (n : ℝ) * z : ℝ) : ℂ) * Complex.I)‖ ≤
      (((1 / (q.totient : ℝ) ^ 2) * (q : ℝ)) * (q.totient : ℝ)) *
        (B * (N : ℝ) / ((q : ℝ) * (N : ℝ) ^ (1 / 7 : ℝ)) * Real.log N ^ 13) :=
    mul_le_mul hb2 hI (norm_nonneg _) (by positivity)
  have hgoal : (((1 / (q.totient : ℝ) ^ 2) * (q : ℝ)) * (q.totient : ℝ)) *
        (B * (N : ℝ) / ((q : ℝ) * (N : ℝ) ^ (1 / 7 : ℝ)) * Real.log N ^ 13) =
      B * (N : ℝ) / (N : ℝ) ^ (1 / 7 : ℝ) * Real.log N ^ 13 / (q.totient : ℝ) := by
    field_simp
  rw [hfac]
  simp only [norm_mul, hn1]
  calc (1 / (q.totient : ℝ) ^ 2) * ‖conjugateGauss491 q χ‖ * ‖conjugateGauss491 q χ⁻¹‖ *
        ‖signedRamanujan491 q n‖ *
        ‖∫ z in -(1 / ((q : ℝ) * (N : ℝ) ^ (1 / 7 : ℝ)))..
            (1 / ((q : ℝ) * (N : ℝ) ^ (1 / 7 : ℝ))),
          characterPrime280 χ N z * characterPrime280 χ⁻¹ N z *
            Complex.exp (((2 * Real.pi * (n : ℝ) * z : ℝ) : ℂ) * Complex.I)‖
      = ((1 / (q.totient : ℝ) ^ 2) * (‖conjugateGauss491 q χ‖ * ‖conjugateGauss491 q χ⁻¹‖)) *
          ‖signedRamanujan491 q n‖ *
          ‖∫ z in -(1 / ((q : ℝ) * (N : ℝ) ^ (1 / 7 : ℝ)))..
              (1 / ((q : ℝ) * (N : ℝ) ^ (1 / 7 : ℝ))),
            characterPrime280 χ N z * characterPrime280 χ⁻¹ N z *
              Complex.exp (((2 * Real.pi * (n : ℝ) * z : ℝ) : ℂ) * Complex.I)‖ := by ring
    _ ≤ (((1 / (q.totient : ℝ) ^ 2) * (q : ℝ)) * (q.totient : ℝ)) *
        (B * (N : ℝ) / ((q : ℝ) * (N : ℝ) ^ (1 / 7 : ℝ)) * Real.log N ^ 13) := hb3
    _ = B * (N : ℝ) / (N : ℝ) ^ (1 / 7 : ℝ) * Real.log N ^ 13 / (q.totient : ℝ) := hgoal


/-- LEAF. Step one of the nonprincipal block, the counting step. The nonprincipal
characters of a positive modulus number at most the totient of the modulus, so
the outer sum of the block has at most that many terms. -/
theorem nonprincipal_character_count491 (q : ℕ) (hq : 1 ≤ q) :
    letI : NeZero q := ⟨by omega⟩
    (univ.filter (fun χ : DirichletCharacter ℂ q => χ ≠ 1)).card ≤ q.totient := by
  classical
  letI : NeZero q := ⟨by omega⟩
  have hcard : Nat.card (DirichletCharacter ℂ q) = q.totient :=
    DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ q
  rw [Nat.card_eq_fintype_card] at hcard
  have hle := Finset.card_filter_le (univ : Finset (DirichletCharacter ℂ q))
    (fun χ => χ ≠ 1)
  simpa [hcard] using hle

/-- LEAF. Step two of the nonprincipal block, the pairs with a principal product,
for one fixed nonprincipal character. The reduced residue phase of such a pair is
an untwisted Ramanujan phase, bounded by the residue count, so this block of
pairs is bounded with one factor of the totient in the denominator and without
any character square saving. -/
theorem nonprincipal_principal_product491 (hM : MellinBound280) :
    ∃ C : ℝ, 0 < C ∧ ∃ N0 : ℕ, ∀ N : ℕ, N0 < N →
      ∀ q : ℕ, ∀ hq : 1 ≤ q, (q : ℝ) ≤ (N : ℝ) ^ (1 / 10 : ℝ) →
        letI : NeZero q := ⟨by omega⟩
        ∀ n : ℤ, ∀ χ : DirichletCharacter ℂ q, χ ≠ 1 →
          ‖∑ ψ ∈ (univ.filter (fun ψ : DirichletCharacter ℂ q => ψ ≠ 1)).filter
              (fun ψ => ψ * χ = 1),
            characterPair491 N q n χ ψ‖ ≤
            C * (N : ℝ) / (N : ℝ) ^ (1 / 7 : ℝ) * Real.log N ^ 13 /
              (q.totient : ℝ) := by
  classical
  obtain ⟨C, hC, N0, hle⟩ := characterPair491_principal_le hM
  refine ⟨C, hC, N0, ?_⟩
  intro N hN q hq hqQ
  letI : NeZero q := ⟨by omega⟩
  intro n χ hχ
  have hχinv : χ⁻¹ ≠ 1 := by
    intro h1
    apply hχ
    have hc := congrArg (fun x : DirichletCharacter ℂ q => x⁻¹) h1
    simpa using hc
  have hsingle : ∀ ψ ∈ (univ.filter (fun ψ : DirichletCharacter ℂ q => ψ ≠ 1)).filter
      (fun ψ => ψ * χ = 1), ψ = χ⁻¹ := by
    intro ψ hψ
    exact eq_inv_of_mul_eq_one_left (Finset.mem_filter.mp hψ).2
  have hsum : (∑ ψ ∈ (univ.filter (fun ψ : DirichletCharacter ℂ q => ψ ≠ 1)).filter
        (fun ψ => ψ * χ = 1), characterPair491 N q n χ ψ) =
      characterPair491 N q n χ χ⁻¹ := by
    refine Finset.sum_eq_single (χ⁻¹) ?_ ?_
    · intro ψ hψ hne
      exact absurd (hsingle ψ hψ) hne
    · intro hnot
      exfalso
      apply hnot
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hχinv⟩, by rw [inv_mul_cancel]⟩
  rw [hsum]
  exact hle N hN q hq hqQ n χ hχ

/-- LEAF. Step three of the nonprincipal block, the pairs with a nonprincipal
product, for one fixed nonprincipal character. Here the twisted reduced residue
phase is a character sum of nonprincipal product, and the character square
estimate saves the factor of the modulus needed for modulus uniformity, so this
block also carries one factor of the totient in the denominator. -/
theorem nonprincipal_off_product491 (hM : MellinBound280) :
    ∃ C : ℝ, 0 < C ∧ ∃ N0 : ℕ, ∀ N : ℕ, N0 < N →
      ∀ q : ℕ, ∀ hq : 1 ≤ q, (q : ℝ) ≤ (N : ℝ) ^ (1 / 10 : ℝ) →
        letI : NeZero q := ⟨by omega⟩
        ∀ n : ℤ, ∀ χ : DirichletCharacter ℂ q, χ ≠ 1 →
          ‖∑ ψ ∈ (univ.filter (fun ψ : DirichletCharacter ℂ q => ψ ≠ 1)).filter
              (fun ψ => ψ * χ ≠ 1),
            characterPair491 N q n χ ψ‖ ≤
            C * (N : ℝ) / (N : ℝ) ^ (1 / 7 : ℝ) * Real.log N ^ 13 /
              (q.totient : ℝ) := by
  sorry

/-- The nonprincipal block, assembled from the two one-index estimates and the
character count. Each fixed nonprincipal character contributes its principal
product block and its nonprincipal product block, both bounded by the same
quantity, and there are at most a totient of such characters, so the totient
cancels and the modulus disappears from the bound. -/
theorem nonprincipal_bound491_split (hM : MellinBound280) :
    ∃ C : ℝ, 0 < C ∧ ∃ N0 : ℕ, ∀ N : ℕ, N0 < N →
      ∀ q : ℕ, ∀ hq : 1 ≤ q, (q : ℝ) ≤ (N : ℝ) ^ (1 / 10 : ℝ) →
        letI : NeZero q := ⟨by omega⟩
        ∀ n : ℤ, ‖nonprincipalTerm491 N q n‖ ≤
          C * (N : ℝ) / (N : ℝ) ^ (1 / 7 : ℝ) * Real.log N ^ 13 := by
  obtain ⟨C1, hC1, N1, h1⟩ := nonprincipal_principal_product491 hM
  obtain ⟨C2, hC2, N2, h2⟩ := nonprincipal_off_product491 hM
  refine ⟨C1 + C2, add_pos hC1 hC2, max N1 (max N2 1), ?_⟩
  intro N hN q hq hqQ n
  letI : NeZero q := ⟨by omega⟩
  have hN1 : N1 < N := lt_of_le_of_lt (le_max_left _ _) hN
  have hNs : max N2 1 < N := lt_of_le_of_lt (le_max_right _ _) hN
  have hN2 : N2 < N := lt_of_le_of_lt (le_max_left _ _) hNs
  have hNgt : 1 < N := lt_of_le_of_lt (le_max_right N2 1) hNs
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hτ : (0 : ℝ) < (N : ℝ) ^ (1 / 7 : ℝ) := Real.rpow_pos_of_pos hNpos _
  have hlog : 0 ≤ Real.log N := Real.log_nonneg (by exact_mod_cast (show 1 ≤ N by omega))
  have hφpos : (0 : ℝ) < (q.totient : ℝ) := by
    exact_mod_cast (Nat.totient_pos.mpr (show 0 < q by omega))
  have hCpos : (0 : ℝ) < C1 + C2 := add_pos hC1 hC2
  have hX : 0 ≤ (C1 + C2) *
      ((N : ℝ) / (N : ℝ) ^ (1 / 7 : ℝ) * Real.log N ^ 13) / (q.totient : ℝ) := by
    apply div_nonneg
    · apply mul_nonneg hCpos.le
      exact mul_nonneg (div_nonneg hNpos.le hτ.le) (pow_nonneg hlog 13)
    · exact hφpos.le
  have hmain : ∀ χ : DirichletCharacter ℂ q, χ ≠ 1 →
      ‖∑ ψ ∈ (univ.filter (fun ψ : DirichletCharacter ℂ q => ψ ≠ 1)),
          characterPair491 N q n χ ψ‖ ≤
        (C1 + C2) *
          ((N : ℝ) / (N : ℝ) ^ (1 / 7 : ℝ) * Real.log N ^ 13) / (q.totient : ℝ) := by
    intro χ hχne
    have hA := h1 N hN1 q hq hqQ n χ hχne
    have hB := h2 N hN2 q hq hqQ n χ hχne
    have hsplit : (∑ ψ ∈ (univ.filter (fun ψ : DirichletCharacter ℂ q => ψ ≠ 1)).filter
            (fun ψ => ψ * χ = 1), characterPair491 N q n χ ψ) +
          (∑ ψ ∈ (univ.filter (fun ψ : DirichletCharacter ℂ q => ψ ≠ 1)).filter
            (fun ψ => ψ * χ ≠ 1), characterPair491 N q n χ ψ) =
        ∑ ψ ∈ (univ.filter (fun ψ : DirichletCharacter ℂ q => ψ ≠ 1)),
          characterPair491 N q n χ ψ :=
      Finset.sum_filter_add_sum_filter_not _ _ _
    calc ‖∑ ψ ∈ (univ.filter (fun ψ : DirichletCharacter ℂ q => ψ ≠ 1)),
          characterPair491 N q n χ ψ‖
        = ‖(∑ ψ ∈ (univ.filter (fun ψ : DirichletCharacter ℂ q => ψ ≠ 1)).filter
              (fun ψ => ψ * χ = 1), characterPair491 N q n χ ψ) +
            (∑ ψ ∈ (univ.filter (fun ψ : DirichletCharacter ℂ q => ψ ≠ 1)).filter
              (fun ψ => ψ * χ ≠ 1), characterPair491 N q n χ ψ)‖ := by
          rw [hsplit]
      _ ≤ ‖∑ ψ ∈ (univ.filter (fun ψ : DirichletCharacter ℂ q => ψ ≠ 1)).filter
              (fun ψ => ψ * χ = 1), characterPair491 N q n χ ψ‖ +
            ‖∑ ψ ∈ (univ.filter (fun ψ : DirichletCharacter ℂ q => ψ ≠ 1)).filter
              (fun ψ => ψ * χ ≠ 1), characterPair491 N q n χ ψ‖ := norm_add_le _ _
      _ ≤ C1 * (N : ℝ) / (N : ℝ) ^ (1 / 7 : ℝ) * Real.log N ^ 13 /
              (q.totient : ℝ) +
            C2 * (N : ℝ) / (N : ℝ) ^ (1 / 7 : ℝ) * Real.log N ^ 13 /
              (q.totient : ℝ) := add_le_add hA hB
      _ = (C1 + C2) *
          ((N : ℝ) / (N : ℝ) ^ (1 / 7 : ℝ) * Real.log N ^ 13) / (q.totient : ℝ) := by
          ring
  change ‖∑ χ ∈ (univ.filter (fun χ : DirichletCharacter ℂ q => χ ≠ 1)),
      ∑ ψ ∈ (univ.filter (fun ψ : DirichletCharacter ℂ q => ψ ≠ 1)),
        characterPair491 N q n χ ψ‖ ≤
    (C1 + C2) * (N : ℝ) / (N : ℝ) ^ (1 / 7 : ℝ) * Real.log N ^ 13
  calc ‖∑ χ ∈ (univ.filter (fun χ : DirichletCharacter ℂ q => χ ≠ 1)),
        ∑ ψ ∈ (univ.filter (fun ψ : DirichletCharacter ℂ q => ψ ≠ 1)),
          characterPair491 N q n χ ψ‖
      ≤ ∑ χ ∈ (univ.filter (fun χ : DirichletCharacter ℂ q => χ ≠ 1)),
          ‖∑ ψ ∈ (univ.filter (fun ψ : DirichletCharacter ℂ q => ψ ≠ 1)),
            characterPair491 N q n χ ψ‖ := norm_sum_le _ _
    _ ≤ ∑ _χ ∈ (univ.filter (fun χ : DirichletCharacter ℂ q => χ ≠ 1)),
          (C1 + C2) *
            ((N : ℝ) / (N : ℝ) ^ (1 / 7 : ℝ) * Real.log N ^ 13) /
              (q.totient : ℝ) := by
        apply Finset.sum_le_sum
        intro χ hχ
        exact hmain χ (by simpa using hχ)
    _ = ((univ.filter (fun χ : DirichletCharacter ℂ q => χ ≠ 1)).card : ℝ) *
          ((C1 + C2) *
            ((N : ℝ) / (N : ℝ) ^ (1 / 7 : ℝ) * Real.log N ^ 13) /
              (q.totient : ℝ)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (q.totient : ℝ) *
          ((C1 + C2) *
            ((N : ℝ) / (N : ℝ) ^ (1 / 7 : ℝ) * Real.log N ^ 13) /
              (q.totient : ℝ)) := by
        apply mul_le_mul_of_nonneg_right _ hX
        exact_mod_cast (nonprincipal_character_count491 q hq)
    _ = (C1 + C2) * ((N : ℝ) / (N : ℝ) ^ (1 / 7 : ℝ) * Real.log N ^ 13) := by
        rw [mul_comm]
        exact div_mul_cancel₀ _ hφpos.ne'
    _ = (C1 + C2) * (N : ℝ) / (N : ℝ) ^ (1 / 7 : ℝ) * Real.log N ^ 13 := by
        ring

/-! ### The printed Parseval argument over the reduced residues, P0093 page 160 -/

private lemma sum_range_eq_sum_zmod_real (q : ℕ) [NeZero q] (f : ZMod q → ℝ) :
    ∑ a ∈ Finset.range q, f (a : ZMod q) = ∑ a : ZMod q, f a := by
  symm
  refine Finset.sum_nbij' (fun x => x.val) (fun c => (c : ZMod q)) ?_ ?_ ?_ ?_ ?_
  · intro x _; rw [Finset.mem_range]; exact ZMod.val_lt x
  · intro c _; exact Finset.mem_univ _
  · intro x _; exact ZMod.natCast_zmod_val x
  · intro c hc; rw [Finset.mem_range] at hc; exact ZMod.val_natCast_of_lt hc
  · intro x _; rw [ZMod.natCast_zmod_val]

/-- Orthogonality of two Dirichlet characters summed over the residues. -/
private lemma char_orth491 (q : ℕ) [NeZero q] (χ ψ : DirichletCharacter ℂ q) :
    ∑ x : ZMod q, χ x * (starRingEnd ℂ) (ψ x) =
      if χ = ψ then (q.totient : ℂ) else 0 := by
  have hconj : ∀ x : ZMod q, (starRingEnd ℂ) (ψ x) = ψ⁻¹ x := by
    intro x
    rw [MulChar.inv_apply_eq_inv']
    by_cases hx : IsUnit x
    · have h1 : ‖ψ x‖ = 1 := by
        rw [← hx.unit_spec]
        exact ψ.unit_norm_eq_one _
      exact (Complex.inv_eq_conj h1).symm
    · simp [MulChar.map_nonunit _ hx]
  simp_rw [hconj, ← MulChar.mul_apply]
  split_ifs with h
  · subst h
    rw [mul_inv_cancel, MulChar.sum_one_eq_card_units, ZMod.card_units_eq_totient]
  · apply MulChar.sum_eq_zero_of_ne_one
    intro h1
    exact h (mul_inv_eq_one.mp h1)

/-- Parseval over the residues for a combination of Dirichlet characters. -/
private lemma char_parseval491 (q : ℕ) [NeZero q] (T : Finset (DirichletCharacter ℂ q))
    (c : DirichletCharacter ℂ q → ℂ) :
    ∑ x : ZMod q, ‖∑ χ ∈ T, c χ * χ x‖ ^ 2 =
      (q.totient : ℝ) * ∑ χ ∈ T, ‖c χ‖ ^ 2 := by
  classical
  apply Complex.ofReal_injective
  push_cast
  have hsq : ∀ w : ℂ, ((‖w‖ : ℝ) : ℂ) ^ 2 = w * (starRingEnd ℂ) w :=
    fun w => (Complex.mul_conj' w).symm
  simp_rw [hsq, map_sum, map_mul, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro χ hχ
  rw [Finset.sum_comm]
  have hin : ∀ ψ ∈ T,
      ∑ x : ZMod q, c χ * χ x * ((starRingEnd ℂ) (c ψ) * (starRingEnd ℂ) (ψ x)) =
        c χ * (starRingEnd ℂ) (c ψ) * (if χ = ψ then (q.totient : ℂ) else 0) := by
    intro ψ _
    rw [← char_orth491, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro x _
    ring
  rw [Finset.sum_congr rfl hin, Finset.sum_eq_single_of_mem χ hχ]
  · rw [if_pos rfl]
    ring
  · intro ψ _ hne
    rw [if_neg (fun h => hne h.symm), mul_zero]

/-- Parseval over the reduced residues in natural form, as an upper bound. -/
private lemma char_parseval_range491 (q : ℕ) [NeZero q]
    (T : Finset (DirichletCharacter ℂ q)) (c : DirichletCharacter ℂ q → ℂ) :
    ∑ a ∈ (range q).filter (fun a => Nat.Coprime a q),
        ‖∑ χ ∈ T, c χ * χ (a : ZMod q)‖ ^ 2 ≤
      (q.totient : ℝ) * ∑ χ ∈ T, ‖c χ‖ ^ 2 := by
  rw [← char_parseval491]
  calc ∑ a ∈ (range q).filter (fun a => Nat.Coprime a q),
        ‖∑ χ ∈ T, c χ * χ (a : ZMod q)‖ ^ 2
      ≤ ∑ a ∈ range q, ‖∑ χ ∈ T, c χ * χ (a : ZMod q)‖ ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          (fun _ _ _ => by positivity)
    _ = ∑ x : ZMod q, ‖∑ χ ∈ T, c χ * χ x‖ ^ 2 :=
        sum_range_eq_sum_zmod_real q (fun x => ‖∑ χ ∈ T, c χ * χ x‖ ^ 2)

/-- The finite sums over the character pairs and over the residues go inside the
integral, where the double character sum is a square. -/
private lemma pair_sum_eq_integral491 {ι : Type*} (T : Finset ι) (A : Finset ℕ)
    (g : ι → ℂ) (c : ι → ℕ → ℂ) (e : ℕ → ℂ) (S : ι → ℝ → ℂ) (E : ℝ → ℂ)
    (hS : ∀ i, Continuous (S i)) (hE : Continuous E) (K : ℂ) (a0 b0 : ℝ) :
    ∑ χ ∈ T, ∑ ψ ∈ T, K * g χ * g ψ * (∑ a ∈ A, c χ a * c ψ a * e a) *
        (∫ z in a0..b0, S χ z * S ψ z * E z) =
      K * ∫ z in a0..b0, ∑ a ∈ A, e a * (∑ χ ∈ T, g χ * c χ a * S χ z) ^ 2 * E z := by
  have hc : ∀ χ ψ a, Continuous (fun z : ℝ =>
      (g χ * g ψ * (c χ a * c ψ a * e a)) * (S χ z * S ψ z * E z)) := by
    intro χ ψ a
    exact continuous_const.mul (((hS χ).mul (hS ψ)).mul hE)
  have hpt : ∀ z, ∑ a ∈ A, e a * (∑ χ ∈ T, g χ * c χ a * S χ z) ^ 2 * E z =
      ∑ χ ∈ T, ∑ ψ ∈ T, ∑ a ∈ A,
        (g χ * g ψ * (c χ a * c ψ a * e a)) * (S χ z * S ψ z * E z) := by
    intro z
    have hsq : ∀ a, e a * (∑ χ ∈ T, g χ * c χ a * S χ z) ^ 2 * E z =
        ∑ χ ∈ T, ∑ ψ ∈ T,
          (g χ * g ψ * (c χ a * c ψ a * e a)) * (S χ z * S ψ z * E z) := by
      intro a
      rw [sq, Finset.sum_mul_sum, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun χ _ => ?_
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun ψ _ => ?_
      ring
    simp_rw [hsq]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun χ _ => ?_
    rw [Finset.sum_comm]
  simp_rw [hpt]
  rw [intervalIntegral.integral_finsetSum (fun χ _ =>
    (continuous_finsetSum _ fun ψ _ => continuous_finsetSum _ fun a _ =>
      hc χ ψ a).intervalIntegrable _ _), Finset.mul_sum]
  refine Finset.sum_congr rfl fun χ _ => ?_
  rw [intervalIntegral.integral_finsetSum (fun ψ _ =>
    (continuous_finsetSum _ fun a _ => hc χ ψ a).intervalIntegrable _ _), Finset.mul_sum]
  refine Finset.sum_congr rfl fun ψ _ => ?_
  rw [intervalIntegral.integral_finsetSum (fun a _ => (hc χ ψ a).intervalIntegrable _ _)]
  simp_rw [intervalIntegral.integral_const_mul]
  rw [← Finset.sum_mul, ← Finset.mul_sum]
  ring

/-- P0093 page 160 equation 5.4, by the printed Parseval argument over the reduced residues. -/
theorem nonprincipal_bound491_parseval (hM : MellinBound280) :
    ∃ C : ℝ, 0 < C ∧ ∃ N0 : ℕ, ∀ N : ℕ, N0 < N →
      ∀ q : ℕ, ∀ hq : 1 ≤ q, (q : ℝ) ≤ (N : ℝ) ^ (1 / 10 : ℝ) →
        letI : NeZero q := ⟨by omega⟩
        ∀ n : ℤ, ‖nonprincipalTerm491 N q n‖ ≤
          C * (N : ℝ) / (N : ℝ) ^ (1 / 7 : ℝ) * Real.log N ^ 13 := by
  obtain ⟨B, hB, N0, hN0⟩ := hM
  refine ⟨B, hB, max N0 1, ?_⟩
  intro N hN q hq hqQ
  letI : NeZero q := ⟨by omega⟩
  intro n
  have hN1 : N0 < N := lt_of_le_of_lt (le_max_left _ _) hN
  have hNge1 : 1 ≤ N := le_of_lt (lt_of_le_of_lt (le_max_right _ _) hN)
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (show 0 < q by omega)
  have hφpos : (0 : ℝ) < (q.totient : ℝ) := by
    exact_mod_cast Nat.totient_pos.mpr (show 0 < q by omega)
  have hτpos : (0 : ℝ) < (N : ℝ) ^ (1 / 7 : ℝ) := Real.rpow_pos_of_pos hNpos _
  have hlog : 0 ≤ Real.log N := Real.log_nonneg (by exact_mod_cast hNge1)
  have hQ7 : (q : ℝ) ≤ (N : ℝ) ^ (1 / 7 : ℝ) := by
    refine le_trans hqQ (Real.rpow_le_rpow_of_exponent_le ?_ ?_)
    · exact_mod_cast hNge1
    · norm_num
  have hSc : ∀ χ : DirichletCharacter ℂ q,
      Continuous (fun z : ℝ => characterPrime280 χ N z) :=
    fun χ => characterPrime280_continuous q χ N hNge1
  have hEc : Continuous (fun z : ℝ =>
      Complex.exp (((2 * Real.pi * (n : ℝ) * z : ℝ) : ℂ) * Complex.I)) := by
    fun_prop
  have hg2 : ∀ χ : DirichletCharacter ℂ q, ‖conjugateGauss491 q χ‖ ^ 2 ≤ (q : ℝ) := by
    intro χ
    have h2 := pow_le_pow_left₀ (norm_nonneg _) (conjugateGauss491_norm_le q χ) 2
    rwa [Real.sq_sqrt hqpos.le] at h2
  set b0 : ℝ := 1 / ((q : ℝ) * (N : ℝ) ^ (1 / 7 : ℝ)) with hb0
  have hb0pos : 0 < b0 := by rw [hb0]; positivity
  have hab : -b0 ≤ b0 := by linarith
  set M : ℝ := B * (N : ℝ) / ((q : ℝ) * (N : ℝ) ^ (1 / 7 : ℝ)) * Real.log N ^ 13 with hMdef
  have hM0 : 0 ≤ M :=
    mul_nonneg (div_nonneg (mul_nonneg hB.le hNpos.le) (mul_pos hqpos hτpos).le)
      (pow_nonneg hlog 13)
  have hEq : nonprincipalTerm491 N q n = (1 / (q.totient : ℂ) ^ 2) *
      ∫ z in -b0..b0, ∑ a ∈ (range q).filter (fun a => Nat.Coprime a q),
        Complex.exp (((2 * Real.pi * (n : ℝ) * ((a : ℝ) / q) : ℝ) : ℂ) * Complex.I) *
        (∑ χ ∈ univ.filter (fun χ : DirichletCharacter ℂ q => χ ≠ 1),
          conjugateGauss491 q χ * χ (a : ZMod q) * characterPrime280 χ N z) ^ 2 *
        Complex.exp (((2 * Real.pi * (n : ℝ) * z : ℝ) : ℂ) * Complex.I) :=
    pair_sum_eq_integral491 (univ.filter (fun χ : DirichletCharacter ℂ q => χ ≠ 1))
      ((range q).filter (fun a => Nat.Coprime a q))
      (fun χ => conjugateGauss491 q χ) (fun χ a => χ (a : ZMod q))
      (fun a => Complex.exp (((2 * Real.pi * (n : ℝ) * ((a : ℝ) / q) : ℝ) : ℂ) * Complex.I))
      (fun χ z => characterPrime280 χ N z)
      (fun z => Complex.exp (((2 * Real.pi * (n : ℝ) * z : ℝ) : ℂ) * Complex.I))
      hSc hEc (1 / (q.totient : ℂ) ^ 2) (-b0) b0
  set T : Finset (DirichletCharacter ℂ q) :=
    univ.filter (fun χ : DirichletCharacter ℂ q => χ ≠ 1) with hT
  have hpt : ∀ z : ℝ, ‖∑ a ∈ (range q).filter (fun a => Nat.Coprime a q),
        Complex.exp (((2 * Real.pi * (n : ℝ) * ((a : ℝ) / q) : ℝ) : ℂ) * Complex.I) *
        (∑ χ ∈ T, conjugateGauss491 q χ * χ (a : ZMod q) * characterPrime280 χ N z) ^ 2 *
        Complex.exp (((2 * Real.pi * (n : ℝ) * z : ℝ) : ℂ) * Complex.I)‖ ≤
      (q.totient : ℝ) * ((q : ℝ) * ∑ χ ∈ T, ‖characterPrime280 χ N z‖ ^ 2) := by
    intro z
    calc ‖∑ a ∈ (range q).filter (fun a => Nat.Coprime a q),
          Complex.exp (((2 * Real.pi * (n : ℝ) * ((a : ℝ) / q) : ℝ) : ℂ) * Complex.I) *
          (∑ χ ∈ T, conjugateGauss491 q χ * χ (a : ZMod q) * characterPrime280 χ N z) ^ 2 *
          Complex.exp (((2 * Real.pi * (n : ℝ) * z : ℝ) : ℂ) * Complex.I)‖
        ≤ ∑ a ∈ (range q).filter (fun a => Nat.Coprime a q),
          ‖Complex.exp (((2 * Real.pi * (n : ℝ) * ((a : ℝ) / q) : ℝ) : ℂ) * Complex.I) *
          (∑ χ ∈ T, conjugateGauss491 q χ * χ (a : ZMod q) * characterPrime280 χ N z) ^ 2 *
          Complex.exp (((2 * Real.pi * (n : ℝ) * z : ℝ) : ℂ) * Complex.I)‖ :=
          norm_sum_le _ _
      _ = ∑ a ∈ (range q).filter (fun a => Nat.Coprime a q),
          ‖∑ χ ∈ T, (conjugateGauss491 q χ * characterPrime280 χ N z) *
            χ (a : ZMod q)‖ ^ 2 := by
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [norm_mul, norm_mul, norm_pow, Complex.norm_exp_ofReal_mul_I,
            Complex.norm_exp_ofReal_mul_I, one_mul, mul_one]
          congr 2
          exact Finset.sum_congr rfl fun χ _ => by ring
      _ ≤ (q.totient : ℝ) *
          ∑ χ ∈ T, ‖conjugateGauss491 q χ * characterPrime280 χ N z‖ ^ 2 :=
          char_parseval_range491 q T
            (fun χ => conjugateGauss491 q χ * characterPrime280 χ N z)
      _ ≤ (q.totient : ℝ) * ((q : ℝ) * ∑ χ ∈ T, ‖characterPrime280 χ N z‖ ^ 2) := by
          refine mul_le_mul_of_nonneg_left ?_ hφpos.le
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun χ _ => ?_
          rw [norm_mul, mul_pow]
          exact mul_le_mul_of_nonneg_right (hg2 χ) (by positivity)
  have hgint : IntervalIntegrable (fun z : ℝ =>
      (q.totient : ℝ) * ((q : ℝ) * ∑ χ ∈ T, ‖characterPrime280 χ N z‖ ^ 2))
      volume (-b0) b0 := by
    refine Continuous.intervalIntegrable ?_ _ _
    exact continuous_const.mul (continuous_const.mul
      (continuous_finsetSum _ fun χ _ => (hSc χ).norm.pow 2))
  have hI := intervalIntegral.norm_integral_le_of_norm_le hab
    (Filter.Eventually.of_forall fun z _ => hpt z) hgint
  have hsum : ∫ z in -b0..b0,
        (q.totient : ℝ) * ((q : ℝ) * ∑ χ ∈ T, ‖characterPrime280 χ N z‖ ^ 2) =
      (q.totient : ℝ) * ((q : ℝ) *
        ∑ χ ∈ T, ∫ z in -b0..b0, ‖characterPrime280 χ N z‖ ^ 2) := by
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_finsetSum]
    intro χ _
    exact ((hSc χ).norm.pow 2).intervalIntegrable _ _
  have hen : ∑ χ ∈ T, ∫ z in -b0..b0, ‖characterPrime280 χ N z‖ ^ 2 ≤
      (q.totient : ℝ) * M := by
    calc ∑ χ ∈ T, ∫ z in -b0..b0, ‖characterPrime280 χ N z‖ ^ 2
        ≤ ∑ _χ ∈ T, M :=
          Finset.sum_le_sum fun χ hχ =>
            hN0 N hN1 q hq hQ7 χ (Finset.mem_filter.mp hχ).2
      _ = (T.card : ℝ) * M := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (q.totient : ℝ) * M :=
          mul_le_mul_of_nonneg_right
            (by exact_mod_cast nonprincipal_character_count491 q hq) hM0
  have hfin : (1 / (q.totient : ℝ) ^ 2) *
        ((q.totient : ℝ) * ((q : ℝ) * ((q.totient : ℝ) * M))) =
      B * (N : ℝ) / (N : ℝ) ^ (1 / 7 : ℝ) * Real.log N ^ 13 := by
    rw [hMdef]
    field_simp
  have hn1 : ‖(1 / (q.totient : ℂ) ^ 2)‖ = 1 / (q.totient : ℝ) ^ 2 := by
    rw [norm_div, norm_one, norm_pow, Complex.norm_natCast]
  rw [hEq, norm_mul, hn1]
  refine le_of_le_of_eq (mul_le_mul_of_nonneg_left (hI.trans ?_) (by positivity)) hfin
  rw [hsum]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hen hqpos.le) hφpos.le

/-- In the character pair sum of P0093 page 156 equation 3.4, a residual divisible
by the modulus kills the entire fixed row with nonprincipal product. -/
theorem nonprincipal_off_product_zero_of_dvd769 (N q : ℕ) [NeZero q]
    (n : ℤ) (hn : (q : ℤ) ∣ n) (χ : DirichletCharacter ℂ q) :
    ∑ ψ ∈ (univ.filter (fun ψ : DirichletCharacter ℂ q => ψ ≠ 1)).filter
      (fun ψ => ψ * χ ≠ 1), characterPair491 N q n χ ψ = 0 := by
  classical
  obtain ⟨k, rfl⟩ := hn
  have hq : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
  have phase (a : ℕ) :
      Complex.exp (((2 * Real.pi * ((↑q * k : ℤ) : ℝ) * ((a : ℝ) / q) : ℝ) : ℂ) *
        Complex.I) = 1 := by
    convert Complex.exp_int_mul_two_pi_mul_I (k * a) using 1
    push_cast
    field_simp
  apply sum_eq_zero
  intro ψ hψ
  have hoff := (Finset.mem_filter.mp hψ).2
  have orth := MulChar.sum_eq_zero_of_ne_one hoff
  rw [← sum_range_eq_sum_zmod q (fun x => (ψ * χ) x)] at orth
  have hres : ∑ a ∈ (range q).filter (fun a => Nat.Coprime a q), χ a * ψ a = 0 := by
    rw [Finset.sum_filter]
    refine (Finset.sum_congr rfl fun a _ => ?_).trans orth
    by_cases ha : Nat.Coprime a q
    · simp [ha, MulChar.mul_apply, mul_comm]
    · have hu : ¬ IsUnit (a : ZMod q) := by rwa [ZMod.isUnit_iff_coprime]
      simp [ha, MulChar.map_nonunit _ hu]
  simp only [characterPair491, phase, mul_one, hres, mul_zero, zero_mul]

/-- For one fixed character in page 156 equation 3.4 the two finite Parseval
identities leave only its Gauss coefficient multiplying the window energy of
page 159 equation 5.2. -/
theorem nonprincipal_off_product_gauss_bound769 (hM : MellinBound280) :
    ∃ C : ℝ, 0 < C ∧ ∃ N0 : ℕ, ∀ N : ℕ, N0 < N →
      ∀ q : ℕ, ∀ hq : 1 ≤ q, (q : ℝ) ≤ (N : ℝ) ^ (1 / 10 : ℝ) →
        letI : NeZero q := ⟨by omega⟩
        ∀ n : ℤ, ∀ χ : DirichletCharacter ℂ q, χ ≠ 1 →
          ‖∑ ψ ∈ (univ.filter (fun ψ : DirichletCharacter ℂ q => ψ ≠ 1)).filter
              (fun ψ => ψ * χ ≠ 1), characterPair491 N q n χ ψ‖ ≤
            ‖conjugateGauss491 q χ‖ *
              (C * (N : ℝ) / ((q : ℝ) * (N : ℝ) ^ (1 / 7 : ℝ)) * Real.log N ^ 13) := by
  classical
  obtain ⟨C, hC, N0, henergy⟩ := window_energy_le hM
  refine ⟨C, hC, max N0 1, ?_⟩
  intro N hN q hq hqQ
  let : NeZero q := ⟨by omega⟩
  intro n χ hχ
  have hN' : N0 < N := lt_of_le_of_lt (le_max_left _ _) hN
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hφ : (0 : ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.mpr (NeZero.pos q)
  let T := (univ.filter (fun ψ : DirichletCharacter ℂ q => ψ ≠ 1)).filter
    (fun ψ => ψ * χ ≠ 1)
  let G := conjugateGauss491 q
  let R := fun ψ : DirichletCharacter ℂ q => residuePhase555 q n (χ * ψ)
  let M := C * (N : ℝ) / ((q : ℝ) * (N : ℝ) ^ (1 / 7 : ℝ)) * Real.log N ^ 13
  have hM0 : 0 ≤ M := by
    dsimp [M]
    exact mul_nonneg (by positivity) (pow_nonneg (Real.log_nonneg hN1) _)
  have hR : ∑ ψ : DirichletCharacter ℂ q, ‖R ψ‖ ^ 2 = (q.totient : ℝ) ^ 2 :=
    (Equiv.sum_comp (Equiv.mulLeft χ) (fun θ => ‖residuePhase555 q n θ‖ ^ 2)).trans
      (residuePhase_energy555 q n)
  have hcoeff : ∑ ψ ∈ T, ‖G ψ‖ * ‖R ψ‖ ≤ (q.totient : ℝ) ^ 2 := by
    calc
      _ ≤ ∑ ψ : DirichletCharacter ℂ q, ‖G ψ‖ * ‖R ψ‖ :=
        sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ =>
          mul_nonneg (norm_nonneg _) (norm_nonneg _)
      _ ≤ _ := Real.sum_mul_le_sqrt_mul_sqrt univ (fun ψ => ‖G ψ‖) (fun ψ => ‖R ψ‖)
      _ = _ := by rw [hR, show ∑ ψ, ‖G ψ‖ ^ 2 = _ from conjugateGauss_energy555 q,
        Real.sqrt_sq hφ.le, sq]
  let K := 1 / (q.totient : ℝ) ^ 2 * ‖G χ‖ * M
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hpair (ψ) (hψ : ψ ∈ T) : ‖characterPair491 N q n χ ψ‖ ≤ K * (‖G ψ‖ * ‖R ψ‖) := by
    have hψ' := (mem_filter.mp (mem_filter.mp hψ).1).2
    have hI := henergy N hN' q hq hqQ n χ ψ hχ hψ'
    unfold characterPair491
    rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_div, norm_one, norm_pow, Complex.norm_natCast]
    refine (mul_le_mul_of_nonneg_left hI (by positivity)).trans_eq ?_
    change 1 / (q.totient : ℝ) ^ 2 * ‖G χ‖ * ‖G ψ‖ * ‖R ψ‖ * M = _
    dsimp only [K]
    ring
  change ‖∑ ψ ∈ T, characterPair491 N q n χ ψ‖ ≤ ‖G χ‖ * M
  calc
    _ ≤ ∑ ψ ∈ T, ‖characterPair491 N q n χ ψ‖ := norm_sum_le _ _
    _ ≤ ∑ ψ ∈ T, K * (‖G ψ‖ * ‖R ψ‖) := sum_le_sum hpair
    _ = K * ∑ ψ ∈ T, ‖G ψ‖ * ‖R ψ‖ := (mul_sum ..).symm
    _ ≤ K * (q.totient : ℝ) ^ 2 := mul_le_mul_of_nonneg_left hcoeff hK
    _ = _ := by dsimp only [K]; field_simp

/-- The full totient denominator in the fixed row holds uniformly for
characters of bounded conductor, with the modulus still free to grow. -/
theorem nonprincipal_off_product_bounded_conductor769 (hM : MellinBound280) (D : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∃ N0 : ℕ, ∀ N : ℕ, N0 < N →
      ∀ q : ℕ, ∀ hq : 1 ≤ q, (q : ℝ) ≤ (N : ℝ) ^ (1 / 10 : ℝ) →
        letI : NeZero q := ⟨by omega⟩
        ∀ n : ℤ, ∀ χ : DirichletCharacter ℂ q, χ ≠ 1 → χ.conductor ≤ D →
          ‖∑ ψ ∈ (univ.filter (fun ψ : DirichletCharacter ℂ q => ψ ≠ 1)).filter
              (fun ψ => ψ * χ ≠ 1), characterPair491 N q n χ ψ‖ ≤
            C * (N : ℝ) / (N : ℝ) ^ (1 / 7 : ℝ) * Real.log N ^ 13 /
              (q.totient : ℝ) := by
  obtain ⟨B, hB, N0, hrow⟩ := nonprincipal_off_product_gauss_bound769 hM
  let K := max 1 (Real.sqrt D)
  have hK : 0 < K := lt_of_lt_of_le zero_lt_one (le_max_left ..)
  refine ⟨K * B, mul_pos hK hB, max N0 1, ?_⟩
  intro N hN q hq hqQ
  let : NeZero q := ⟨by omega⟩
  intro n χ hχ hD
  have hN' : N0 < N := lt_of_le_of_lt (le_max_left _ _) hN
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hg := conjugateGauss_changeLevel_norm_le1129 χ.conductor q hq
    χ.conductor_dvd_level χ.primitiveCharacter
  rw [DirichletCharacter.changeLevel_primitiveCharacter] at hg
  let : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
  have hgK : ‖conjugateGauss491 q χ‖ ≤ K :=
    hg.trans ((conjugateGauss491_norm_le _ _).trans
      ((Real.sqrt_le_sqrt (by exact_mod_cast hD)).trans (le_max_right ..)))
  let X := K * B * (N : ℝ) / (N : ℝ) ^ (1 / 7 : ℝ) * Real.log N ^ 13
  have hφ : (0 : ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.mpr (NeZero.pos q)
  have hφq : (q.totient : ℝ) ≤ q := by exact_mod_cast Nat.totient_le q
  refine (hrow N hN' q hq hqQ n χ hχ).trans ?_
  calc
    _ ≤ K * (B * (N : ℝ) / ((q : ℝ) * (N : ℝ) ^ (1 / 7 : ℝ)) * Real.log N ^ 13) :=
      mul_le_mul_of_nonneg_right hgK (mul_nonneg (by positivity) (pow_nonneg (Real.log_nonneg hN1) _))
    _ = X / q := by dsimp [X]; ring
    _ ≤ X / q.totient := div_le_div_of_nonneg_left
      (mul_nonneg (by positivity) (pow_nonneg (Real.log_nonneg hN1) _)) hφ hφq

/-- At prime modulus and residual one, bounded test weights can align all the
arithmetic coefficients of one row in page 156 equation 3.4. -/
theorem off_product_prime_weight_witness769 (p : ℕ) [hp : Fact p.Prime]
    (χ : DirichletCharacter ℂ p) (hχ : χ ≠ 1) :
    ∃ w : DirichletCharacter ℂ p → ℂ, (∀ ψ, ‖w ψ‖ ≤ 1) ∧
      ‖∑ ψ ∈ (univ.filter (fun ψ : DirichletCharacter ℂ p => ψ ≠ 1)).filter
          (fun ψ => ψ * χ ≠ 1),
        (1 / (p.totient : ℂ) ^ 2) * conjugateGauss491 p χ * conjugateGauss491 p ψ *
          star (conjugateGauss491 p (ψ * χ)) * w ψ‖ =
        ((p - 3 : ℕ) : ℝ) * ((p : ℝ) * Real.sqrt p / (p.totient : ℝ) ^ 2) := by
  classical
  let T := (univ.filter (fun ψ : DirichletCharacter ℂ p => ψ ≠ 1)).filter
    (fun ψ => ψ * χ ≠ 1)
  let c := fun ψ : DirichletCharacter ℂ p =>
    (1 / (p.totient : ℂ) ^ 2) * conjugateGauss491 p χ * conjugateGauss491 p ψ *
      star (conjugateGauss491 p (ψ * χ))
  have hgauss (θ : DirichletCharacter ℂ p) (hθ : θ ≠ 1) :
      ‖conjugateGauss491 p θ‖ = Real.sqrt p := by
    rw [conjugateGauss491_eq_star_gaussSum, norm_star]
    have h := gaussSum_mul_gaussSum_eq_card hθ (ZMod.isPrimitive_stdAddChar p)
    rw [← star_gaussSum_eq, ZMod.card] at h
    have hsq := congrArg norm h
    rw [norm_mul, norm_star, Complex.norm_natCast, ← sq] at hsq
    rw [← hsq, Real.sqrt_sq (norm_nonneg _)]
  have hc (ψ) (hψ : ψ ∈ T) :
      ‖c ψ‖ = (p : ℝ) * Real.sqrt p / (p.totient : ℝ) ^ 2 := by
    obtain ⟨hmem, hoff⟩ := mem_filter.mp hψ
    have hψ' := (mem_filter.mp hmem).2
    simp only [c, norm_mul, norm_star, norm_div, norm_pow, norm_one, Complex.norm_natCast,
      hgauss χ hχ, hgauss ψ hψ', hgauss _ hoff]
    rw [show (1 / (p.totient : ℝ) ^ 2 * Real.sqrt p * Real.sqrt p * Real.sqrt p) =
        (Real.sqrt p ^ 2) * Real.sqrt p / (p.totient : ℝ) ^ 2 by ring,
      Real.sq_sqrt (Nat.cast_nonneg _)]
  have hcard : T.card = p - 3 := by
    have hset : T = ((univ : Finset (DirichletCharacter ℂ p)).erase 1).erase χ⁻¹ := by
      ext ψ
      simp [T, mul_eq_one_iff_eq_inv, and_comm]
    have hc' := DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ p
    rw [Nat.card_eq_fintype_card, Nat.totient_prime hp.out] at hc'
    rw [hset, card_erase_of_mem (by simp [hχ]), card_erase_of_mem (mem_univ _),
      card_univ, hc']
    omega
  refine ⟨fun ψ => star (c ψ) / (‖c ψ‖ : ℂ), ?_, ?_⟩
  · intro ψ
    rw [norm_div, norm_star, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _)]
    by_cases h : c ψ = 0 <;> simp [h]
  · change ‖∑ ψ ∈ T, c ψ * (star (c ψ) / (‖c ψ‖ : ℂ))‖ = _
    have align (ψ) : c ψ * (star (c ψ) / (‖c ψ‖ : ℂ)) = (‖c ψ‖ : ℂ) := by
      rw [← mul_div_assoc, show c ψ * star (c ψ) = (‖c ψ‖ : ℂ) ^ 2 from Complex.mul_conj' _]
      by_cases h : c ψ = 0 <;> simp [sq, h]
    simp_rw [align]
    rw [← Complex.ofReal_sum, Complex.norm_real, Real.norm_of_nonneg (sum_nonneg fun _ _ => norm_nonneg _)]
    rw [sum_congr rfl hc, sum_const, nsmul_eq_mul, hcard]

/-- Pointwise bounds on the pair integrals alone leave an unbounded loss in
the fixed row of page 156 equation 3.4, already at residual one. -/
theorem off_product_weight_loss_unbounded769 (C : ℝ) (hC : 0 ≤ C) :
    ∃ p : ℕ, ∃ hp : p.Prime,
      letI : Fact p.Prime := ⟨hp⟩
      ∃ χ : DirichletCharacter ℂ p, χ ≠ 1 ∧
        ∃ w : DirichletCharacter ℂ p → ℂ, (∀ ψ, ‖w ψ‖ ≤ 1) ∧
          C * p / (p.totient : ℝ) <
            ‖∑ ψ ∈ (univ.filter (fun ψ : DirichletCharacter ℂ p => ψ ≠ 1)).filter
                (fun ψ => ψ * χ ≠ 1),
              (1 / (p.totient : ℂ) ^ 2) * conjugateGauss491 p χ * conjugateGauss491 p ψ *
                star (conjugateGauss491 p (ψ * χ)) * w ψ‖ := by
  obtain ⟨m, hm⟩ := exists_nat_gt ((2 * C) ^ 2)
  obtain ⟨p, hpge, hp⟩ := Nat.exists_infinite_primes (max 5 m)
  have h5 : 5 ≤ p := (le_max_left _ _).trans hpge
  have hm' : (m : ℝ) ≤ p := by exact_mod_cast (le_max_right _ _).trans hpge
  have : Fact p.Prime := ⟨hp⟩
  refine ⟨p, hp, ?_⟩
  have hcard := DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ p
  rw [Nat.card_eq_fintype_card, Nat.totient_prime hp] at hcard
  have : Nontrivial (DirichletCharacter ℂ p) := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨χ, hχ⟩ := exists_ne (1 : DirichletCharacter ℂ p)
  obtain ⟨w, hw, heq⟩ := off_product_prime_weight_witness769 p χ hχ
  refine ⟨χ, hχ, w, hw, ?_⟩
  rw [heq]
  have hφ : (0 : ℝ) < p.totient := by exact_mod_cast Nat.totient_pos.mpr hp.pos
  have hφ' : (p.totient : ℝ) = p - 1 := by
    rw [Nat.totient_prime hp, Nat.cast_sub (by omega)]; norm_num
  have hroot : 2 * C < Real.sqrt p := (Real.lt_sqrt (by positivity)).mpr (hm.trans_le hm')
  have h3 : ((p - 3 : ℕ) : ℝ) = p - 3 := by rw [Nat.cast_sub (by omega)]; norm_num
  have hp5 : (5 : ℝ) ≤ p := by exact_mod_cast h5
  have hgap : C * p.totient < (p - 3) * Real.sqrt (p : ℝ) := by
    calc C * (p.totient : ℝ) ≤ (p - 3) * (2 * C) := by rw [hφ']; nlinarith [mul_nonneg hC (sub_nonneg.mpr hp5)]
         _ < _ := mul_lt_mul_of_pos_left hroot (by linarith)
  rw [h3]
  field_simp
  nlinarith only [hgap, mul_lt_mul_of_pos_right hgap (show (0 : ℝ) < p by positivity)]

/-- In the character expansion of P0093 page 156 equation 3.4, evaluate one
prime coefficient at a unit t and sum over the second character. The resulting
Gauss sum of the fixed character has additive frequency n minus t. -/
theorem character_row_shifted_gauss769 (q : ℕ) [NeZero q]
    (χ : DirichletCharacter ℂ q) (n : ZMod q) (t : (ZMod q)ˣ) :
    ∑ ψ : DirichletCharacter ℂ q, conjugateGauss491 q ψ * ψ (t : ZMod q) *
        gaussSum (χ * ψ) ((ZMod.stdAddChar (N := q)).mulShift n) =
      (q.totient : ℂ) * gaussSum χ ((ZMod.stdAddChar (N := q)).mulShift (n - t)) := by
  classical
  let e : AddChar (ZMod q) ℂ := ZMod.stdAddChar
  have fourier (y : ZMod q) (hy : IsUnit y) :
      ∑ ψ : DirichletCharacter ℂ q, conjugateGauss491 q ψ * ψ y =
        (q.totient : ℂ) * e (-y) := by
    have orth (b : ZMod q) :
        ∑ ψ : DirichletCharacter ℂ q, ψ⁻¹ b * ψ y = if b = y then (q.totient : ℂ) else 0 := by
      by_cases hb : IsUnit b
      · rw [← DirichletCharacter.sum_char_inv_mul_char_eq ℂ hb y]
        refine sum_congr rfl fun ψ _ => ?_
        rw [MulChar.inv_apply, ← hb.unit_spec, Ring.inverse_unit, ZMod.inv_coe_unit]
      · have hby : b ≠ y := fun h => hb (h ▸ hy)
        simp [hby, MulChar.map_nonunit _ hb]
    simp_rw [conjugateGauss491_eq_star_gaussSum, star_gaussSum_eq, gaussSum, sum_mul]
    rw [sum_comm]
    change ∑ b : ZMod q, (∑ ψ : DirichletCharacter ℂ q, ψ⁻¹ b * e (-b) * ψ y) = _
    have term (b : ZMod q) : ∑ ψ : DirichletCharacter ℂ q, ψ⁻¹ b * e (-b) * ψ y =
        (if b = y then (q.totient : ℂ) else 0) * e (-b) := by
      rw [← orth, sum_mul]
      exact sum_congr rfl fun _ _ => by ring
    simp [term, ite_mul]
  change ∑ ψ : DirichletCharacter ℂ q, conjugateGauss491 q ψ * ψ ↑t *
      gaussSum (χ * ψ) (e.mulShift n) = (q.totient : ℂ) * gaussSum χ (e.mulShift (n - ↑t))
  simp only [gaussSum, MulChar.mul_apply, AddChar.mulShift_apply, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun a _ => ?_
  by_cases ha : IsUnit a
  · have rearrange (ψ : DirichletCharacter ℂ q) :
        conjugateGauss491 q ψ * ψ ↑t * (χ a * ψ a * e (n * a)) =
          (χ a * e (n * a)) * (conjugateGauss491 q ψ * ψ (↑t * a)) := by
      rw [map_mul ψ]; ring
    simp_rw [rearrange]
    rw [← mul_sum, fourier _ (t.isUnit.mul ha)]
    rw [sub_mul, sub_eq_add_neg, AddChar.map_add_eq_mul]
    ring
  · simp [MulChar.map_nonunit _ ha]

/-- Restoring the principal and inverse indices in the fixed off-product row
turns the second character prime series into one prime series at frequency
n minus p. This is the character factor in page 156 equation 3.4, before
multiplication by the first character prime series and integration. -/
theorem off_product_shifted_prime_series769 (N q : ℕ) (hN : 1 ≤ N) [NeZero q]
    (n : ZMod q) (z : ℝ) (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) :
    let e : AddChar (ZMod q) ℂ := ZMod.stdAddChar
    let F := fun ψ : DirichletCharacter ℂ q =>
      conjugateGauss491 q ψ * gaussSum (χ * ψ) (e.mulShift n) * characterPrime280 ψ N z
    (∑ ψ ∈ (univ.filter (fun ψ : DirichletCharacter ℂ q => ψ ≠ 1)).filter
          (fun ψ => ψ * χ ≠ 1), F ψ) + F χ⁻¹ + F 1 =
      (q.totient : ℂ) * ∑' p : Nat.Primes,
        (if IsUnit ((p : ℕ) : ZMod q) then gaussSum χ (e.mulShift (n - (p : ℕ))) else 0) *
        (Real.exp (-((p : ℕ) : ℝ) / N) : ℂ) *
        Complex.exp ((-(2 * Real.pi * z * (p : ℕ)) : ℝ) * Complex.I) := by
  classical
  intro e F
  let A := fun ψ : DirichletCharacter ℂ q => conjugateGauss491 q ψ * gaussSum (χ * ψ) (e.mulShift n)
  let v := fun p : Nat.Primes => (Real.exp (-((p : ℕ) : ℝ) / N) : ℂ) *
    Complex.exp ((-(2 * Real.pi * z * (p : ℕ)) : ℝ) * Complex.I)
  have hsum (ψ : DirichletCharacter ℂ q) : Summable (fun p : Nat.Primes => ψ (p : ℕ) * v p) := by
    refine (primes_exp_summable N hN).of_norm_bounded fun p => ?_
    rw [norm_mul, show ‖v p‖ = Real.exp (-((p : ℕ) : ℝ) / N) by
      dsimp only [v]
      rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
        Real.norm_of_nonneg (Real.exp_pos _).le]]
    exact mul_le_of_le_one_left (Real.exp_pos _).le (DirichletCharacter.norm_le_one _ _)
  have expand (ψ : DirichletCharacter ℂ q) : F ψ = ∑' p : Nat.Primes, A ψ * (ψ (p : ℕ) * v p) := by
    simp only [F, A, characterPrime280, v, tsum_mul_left, mul_assoc]
  have hset : ((univ.filter (fun ψ : DirichletCharacter ℂ q => ψ ≠ 1)).filter
        (fun ψ => ψ * χ ≠ 1)) = ((univ : Finset (DirichletCharacter ℂ q)).erase 1).erase χ⁻¹ := by
    ext ψ
    simp [mul_eq_one_iff_eq_inv, and_comm]
  rw [hset, sum_erase_add _ _ (by simp [hχ]), sum_erase_add _ _ (mem_univ _)]
  simp_rw [expand]
  rw [← Summable.tsum_finsetSum (fun ψ _ => (hsum ψ).mul_left (A ψ)), ← tsum_mul_left]
  refine tsum_congr fun p => ?_
  have hterm (ψ : DirichletCharacter ℂ q) : A ψ * (ψ (p : ℕ) * v p) =
      (conjugateGauss491 q ψ * ψ (p : ℕ) * gaussSum (χ * ψ) (e.mulShift n)) * v p := by
    dsimp [A]
    ring
  simp_rw [hterm]
  rw [← sum_mul]
  by_cases hu : IsUnit ((p : ℕ) : ZMod q)
  · rw [ite_eq_left hu]
    have h := character_row_shifted_gauss769 q χ n hu.unit
    rw [hu.unit_spec] at h
    rw [h]
    dsimp [v]
    ring
  · simp [hu, MulChar.map_nonunit _ hu]

/-- Multiplying by the residual phase between two character transforms
preserves squared energy up to the square of the totient. The frequency is
arbitrary, including nonunits. This is the finite matrix in equation 3.4. -/
theorem character_pair_phase_energy769 (q : ℕ) [NeZero q] (n : ZMod q)
    (T : Finset (DirichletCharacter ℂ q)) (c : DirichletCharacter ℂ q → ℂ) :
    ∑ χ : DirichletCharacter ℂ q,
        ‖∑ ψ ∈ T, c ψ * gaussSum (χ * ψ) ((ZMod.stdAddChar (N := q)).mulShift n)‖ ^ 2 =
      (q.totient : ℝ) ^ 2 * ∑ ψ ∈ T, ‖c ψ‖ ^ 2 := by
  classical
  let F := fun a : ZMod q => ∑ ψ ∈ T, c ψ * ψ a
  let e := (ZMod.stdAddChar (N := q)).mulShift n
  have transform (χ : DirichletCharacter ℂ q) :
      ∑ ψ ∈ T, c ψ * gaussSum (χ * ψ) e = ∑ a : ZMod q, χ a * (e a * F a) := by
    simp only [gaussSum, MulChar.mul_apply, F, mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun a _ => sum_congr rfl fun ψ _ => by ring
  have energy (a : ZMod q) : (if IsUnit a then ‖e a * F a‖ ^ 2 else 0) = ‖F a‖ ^ 2 := by
    by_cases ha : IsUnit a
    · have he : ‖e a‖ = 1 := by
        change ‖ZMod.stdAddChar (n * a)‖ = 1
        rw [ZMod.stdAddChar_apply]; exact Circle.norm_coe _
      rw [ite_eq_left ha, norm_mul, he, one_mul]
    · simp [ha, F, MulChar.map_nonunit _ ha]
  change ∑ χ : DirichletCharacter ℂ q, ‖∑ ψ ∈ T, c ψ * gaussSum (χ * ψ) e‖ ^ 2 = _
  simp_rw [transform]
  rw [LeanLab.PNTPort.LargeSieve.sum_chars_normSq]
  simp_rw [energy]
  rw [show ∑ a : ZMod q, ‖F a‖ ^ 2 = _ from char_parseval491 q T c]
  ring

/-- Deleting the principal and inverse indices from the character pair matrix
in page 156 equation 3.4 increases its squared operator norm by at most a
factor of four. -/
theorem off_product_phase_energy769 (q : ℕ) [NeZero q] (n : ZMod q)
    (c : DirichletCharacter ℂ q → ℂ) :
    let T := univ.filter (fun ψ : DirichletCharacter ℂ q => ψ ≠ 1)
    let R := fun θ : DirichletCharacter ℂ q =>
      gaussSum θ ((ZMod.stdAddChar (N := q)).mulShift n)
    ∑ χ ∈ T, ‖∑ ψ ∈ T.filter (fun ψ => ψ * χ ≠ 1), c ψ * R (χ * ψ)‖ ^ 2 ≤
      4 * (q.totient : ℝ) ^ 2 * ∑ ψ ∈ T, ‖c ψ‖ ^ 2 := by
  classical
  intro T R
  let H := fun χ : DirichletCharacter ℂ q => ∑ ψ ∈ T, c ψ * R (χ * ψ)
  have hfull : ∑ χ ∈ T, ‖H χ‖ ^ 2 ≤ (q.totient : ℝ) ^ 2 * ∑ ψ ∈ T, ‖c ψ‖ ^ 2 :=
    (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => sq_nonneg _).trans_eq
      (character_pair_phase_energy769 q n T c)
  have hone : ‖R 1‖ ^ 2 ≤ (q.totient : ℝ) ^ 2 := by
    have he := character_pair_phase_energy769 q n {1} (fun _ => 1)
    change ∑ χ : DirichletCharacter ℂ q, ‖∑ ψ ∈ {1}, (1 : ℂ) * R (χ * ψ)‖ ^ 2 = _ at he
    simpa using (single_le_sum (f := fun χ => ‖R χ‖ ^ 2) (fun _ _ => sq_nonneg _) (mem_univ 1)).trans_eq
      (show ∑ χ : DirichletCharacter ℂ q, ‖R χ‖ ^ 2 = (q.totient : ℝ) ^ 2 by simpa using he)
  have hinv : ∑ χ ∈ T, ‖c χ⁻¹‖ ^ 2 = ∑ χ ∈ T, ‖c χ‖ ^ 2 := by
    refine sum_nbij' Inv.inv Inv.inv ?_ ?_ (fun χ _ => inv_inv χ) (fun χ _ => inv_inv χ) (fun _ _ => rfl)
    all_goals intro χ hχ; simpa [T] using hχ
  have hdiag : ∑ χ ∈ T, ‖c χ⁻¹ * R 1‖ ^ 2 ≤ (q.totient : ℝ) ^ 2 * ∑ ψ ∈ T, ‖c ψ‖ ^ 2 := by
    simp_rw [norm_mul, mul_pow]
    rw [← sum_mul, hinv, mul_comm]
    exact mul_le_mul_of_nonneg_right hone (sum_nonneg fun _ _ => sq_nonneg _)
  have split (χ) (hχ : χ ∈ T) :
      (∑ ψ ∈ T.filter (fun ψ => ψ * χ ≠ 1), c ψ * R (χ * ψ)) = H χ - c χ⁻¹ * R 1 := by
    have hψ : χ⁻¹ ∈ T := by simpa [T] using hχ
    have hset : T.filter (fun ψ => ψ * χ ≠ 1) = T.erase χ⁻¹ := by
      ext ψ
      simp [mul_eq_one_iff_eq_inv, and_comm]
    have he := sum_erase_add T (fun ψ => c ψ * R (χ * ψ)) hψ
    rwa [mul_inv_cancel, ← hset, ← eq_sub_iff_add_eq] at he
  calc
    _ ≤ ∑ χ ∈ T, (2 * ‖H χ‖ ^ 2 + 2 * ‖c χ⁻¹ * R 1‖ ^ 2) := by
      refine sum_le_sum fun χ hχ => ?_
      rw [split χ hχ]
      refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le ..) 2).trans ?_
      nlinarith only [sq_nonneg (‖H χ‖ - ‖c χ⁻¹ * R 1‖)]
    _ = 2 * (∑ χ ∈ T, ‖H χ‖ ^ 2) + 2 * ∑ χ ∈ T, ‖c χ⁻¹ * R 1‖ ^ 2 := by
      rw [sum_add_distrib, ← mul_sum, ← mul_sum]
    _ ≤ _ := by linarith only [hfull, hdiag]

/-- With the Mellin input of page 159 equation 5.2, the fixed rows of page 156
equation 3.4 have the full saving in root mean square over characters. -/
theorem nonprincipal_off_product_square_mean769 (hM : MellinBound280) :
    ∃ B : ℝ, 0 < B ∧ ∃ N0 : ℕ, ∀ N : ℕ, N0 < N →
      ∀ q : ℕ, ∀ hq : 1 ≤ q, (q : ℝ) ≤ (N : ℝ) ^ (1 / 10 : ℝ) →
        letI : NeZero q := ⟨by omega⟩
        ∀ n : ℤ, let T := univ.filter (fun ψ : DirichletCharacter ℂ q => ψ ≠ 1)
        ∑ χ ∈ T, ‖∑ ψ ∈ T.filter (fun ψ => ψ * χ ≠ 1), characterPair491 N q n χ ψ‖ ^ 2 ≤
          4 * (q : ℝ) * (B * (N : ℝ) / ((q : ℝ) * (N : ℝ) ^ (1 / 7 : ℝ)) * Real.log N ^ 13) ^ 2 := by
  classical
  obtain ⟨B, hB, N0, henergy⟩ := hM
  refine ⟨B, hB, max N0 1, ?_⟩
  intro N hN q hq hqQ
  let : NeZero q := ⟨by omega⟩
  intro n T
  have hN' : N0 < N := lt_of_le_of_lt (le_max_left _ _) hN
  have hNnat : 1 ≤ N := by omega
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hNnat
  have hqpos : 0 < (q : ℝ) := by exact_mod_cast NeZero.pos q
  have hφ : 0 < (q.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr (NeZero.pos q)
  have hq7 := hqQ.trans (Real.rpow_le_rpow_of_exponent_le hN1 (show (1 / 10 : ℝ) ≤ 1 / 7 by norm_num))
  let b := 1 / ((q : ℝ) * (N : ℝ) ^ (1 / 7 : ℝ))
  have hb : -b ≤ b := neg_le_self (by dsimp [b]; positivity)
  let M := B * (N : ℝ) / ((q : ℝ) * (N : ℝ) ^ (1 / 7 : ℝ)) * Real.log N ^ 13
  have hM0 : 0 ≤ M := mul_nonneg (by positivity) (pow_nonneg (Real.log_nonneg hN1) _)
  let G := conjugateGauss491 q
  let S := fun χ : DirichletCharacter ℂ q => characterPrime280 χ N
  let P := fun χ z => G χ * S χ z
  let R := fun θ : DirichletCharacter ℂ q => gaussSum θ ((ZMod.stdAddChar (N := q)).mulShift (n : ZMod q))
  let U := fun χ : DirichletCharacter ℂ q => T.filter (fun ψ => ψ * χ ≠ 1)
  let H := fun χ z => ∑ ψ ∈ U χ, P ψ z * R (χ * ψ)
  let E := fun z : ℝ => Complex.exp (((2 * Real.pi * (n : ℝ) * z : ℝ) : ℂ) * Complex.I)
  have hS (χ) : Continuous (S χ) := characterPrime280_continuous q χ N hNnat
  have hP (χ) : Continuous (P χ) := continuous_const.mul (hS χ)
  have hH (χ) : Continuous (H χ) := continuous_finsetSum _ fun ψ _ => (hP ψ).mul continuous_const
  have hE : Continuous E := by dsimp [E]; fun_prop
  have hSI (χ) (hχ : χ ∈ T) : ∫ z in -b..b, ‖S χ z‖ ^ 2 ≤ M :=
    henergy N hN' q hq hq7 χ (mem_filter.mp hχ).2
  have hPI : (∫ z in -b..b, ∑ ψ ∈ T, ‖P ψ z‖ ^ 2) ≤ (q.totient : ℝ) ^ 2 * M := by
    rw [intervalIntegral.integral_finsetSum (f := fun ψ z => ‖P ψ z‖ ^ 2) (fun ψ _ => ((hP ψ).norm.pow 2).intervalIntegrable _ _)]
    have each (ψ) (hψ : ψ ∈ T) : (∫ z in -b..b, ‖P ψ z‖ ^ 2) ≤ ‖G ψ‖ ^ 2 * M := by
      simp only [P, norm_mul, mul_pow, intervalIntegral.integral_const_mul]
      exact mul_le_mul_of_nonneg_left (hSI ψ hψ) (sq_nonneg _)
    refine (sum_le_sum each).trans ?_
    rw [← sum_mul]
    exact mul_le_mul_of_nonneg_right
      ((sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => sq_nonneg _).trans_eq
        (conjugateGauss_energy555 q)) hM0
  have hHI : (∑ χ ∈ T, ∫ z in -b..b, ‖H χ z‖ ^ 2) ≤
      (4 * (q.totient : ℝ) ^ 2) * ((q.totient : ℝ) ^ 2 * M) := by
    rw [← intervalIntegral.integral_finsetSum (f := fun χ z => ‖H χ z‖ ^ 2) (fun χ _ => ((hH χ).norm.pow 2).intervalIntegrable _ _)]
    have hint := intervalIntegral.integral_mono (μ := volume) hb
      ((continuous_finsetSum T fun χ _ => (hH χ).norm.pow 2).intervalIntegrable (-b) b)
      ((continuous_const.mul (continuous_finsetSum T fun ψ _ => (hP ψ).norm.pow 2)).intervalIntegrable (-b) b)
      (fun z => off_product_phase_energy769 q (n : ZMod q) (fun ψ => P ψ z))
    change (∫ z in -b..b, ∑ χ ∈ T, ‖H χ z‖ ^ 2) ≤
      (∫ z in -b..b, (4 * (q.totient : ℝ) ^ 2) * ∑ ψ ∈ T, ‖P ψ z‖ ^ 2) at hint
    rw [intervalIntegral.integral_const_mul] at hint
    exact hint.trans (mul_le_mul_of_nonneg_left hPI (by positivity))
  have hrow (χ) : ∑ ψ ∈ U χ, characterPair491 N q n χ ψ =
      (1 / (q.totient : ℂ) ^ 2 * G χ) *
        ∫ z in -b..b, S χ z * H χ z * E z := by
    have exchange (z) : S χ z * H χ z * E z =
        ∑ ψ ∈ U χ, (G ψ * R (χ * ψ)) * (S χ z * S ψ z * E z) := by
      simp only [H, P, mul_sum, sum_mul]
      exact sum_congr rfl fun _ _ => by ring
    simp_rw [exchange]
    rw [intervalIntegral.integral_finsetSum (f := fun ψ z => (G ψ * R (χ * ψ)) * (S χ z * S ψ z * E z)) (fun ψ _ =>
      (continuous_const.mul (((hS χ).mul (hS ψ)).mul hE)).intervalIntegrable _ _), mul_sum]
    refine sum_congr rfl fun ψ _ => ?_
    rw [intervalIntegral.integral_const_mul]
    unfold characterPair491
    change (1 / (q.totient : ℂ) ^ 2) * G χ * G ψ * residuePhase555 q n (χ * ψ) *
      (∫ z in -b..b, S χ z * S ψ z * E z) = _
    rw [residuePhase_eq_gaussSum1129]
    dsimp only [R]
    ring
  have each (χ) (hχ : χ ∈ T) : ‖∑ ψ ∈ U χ, characterPair491 N q n χ ψ‖ ^ 2 ≤
      ((q : ℝ) / (q.totient : ℝ) ^ 4 * M) * (∫ z in -b..b, ‖H χ z‖ ^ 2) := by
    let μ := volume.restrict (Set.Ioc (-b) b)
    have lp (f : ℝ → ℂ) (hf : Continuous f) : MemLp f 2 μ :=
      (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mpr
        ((hf.norm.pow 2).intervalIntegrable (-b) b).1
    have cs := integral_mul_norm_le_Lp_mul_Lq (μ := μ) (f := S χ) (g := H χ) Real.HolderConjugate.two_two
      (by simpa using lp (S χ) (hS χ)) (by simpa using lp (H χ) (hH χ))
    have hcs : ‖∫ z in -b..b, S χ z * H χ z * E z‖ ≤
        Real.sqrt (∫ z in -b..b, ‖S χ z‖ ^ 2) * Real.sqrt (∫ z in -b..b, ‖H χ z‖ ^ 2) := by
      simp only [intervalIntegral.integral_of_le hb]
      refine (norm_integral_le_integral_norm _).trans ?_
      simp only [E, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]
      simpa only [μ, Real.rpow_two, ← Real.sqrt_eq_rpow] using cs
    have hH0 : 0 ≤ ∫ z in -b..b, ‖H χ z‖ ^ 2 :=
      intervalIntegral.integral_nonneg hb fun _ _ => sq_nonneg _
    have hs := pow_le_pow_left₀ (norm_nonneg _) hcs 2
    rw [mul_pow, Real.sq_sqrt (intervalIntegral.integral_nonneg hb fun _ _ => sq_nonneg _),
      Real.sq_sqrt hH0] at hs
    have hcs2 := hs.trans (mul_le_mul_of_nonneg_right (hSI χ hχ) hH0)
    have hg := pow_le_pow_left₀ (norm_nonneg _) (conjugateGauss491_norm_le q χ) 2
    rw [Real.sq_sqrt hqpos.le] at hg
    rw [hrow, norm_mul, norm_mul, norm_div, norm_one, norm_pow, Complex.norm_natCast,
      mul_pow, mul_pow]
    calc
      _ ≤ ((1 / (q.totient : ℝ) ^ 2) ^ 2 * (q : ℝ)) * (M * (∫ z in -b..b, ‖H χ z‖ ^ 2)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hg (sq_nonneg _)) hcs2 (sq_nonneg _) (by positivity)
      _ = _ := by ring
  change (∑ χ ∈ T, ‖∑ ψ ∈ U χ, characterPair491 N q n χ ψ‖ ^ 2) ≤ 4 * (q : ℝ) * M ^ 2
  refine (sum_le_sum each).trans ?_
  rw [← mul_sum]
  refine (mul_le_mul_of_nonneg_left hHI (by positivity)).trans_eq ?_
  field_simp

/-- Linnik page 156 Lemma 1. The conjugate Gauss norm is the square root of the
conductor exactly in the coprime squarefree case and is zero in every other case. -/
theorem conjugateGauss_norm_conductor769 (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) :
    ‖conjugateGauss491 q χ‖ =
      if χ.conductor.Coprime (q / χ.conductor) ∧ Squarefree (q / χ.conductor)
      then Real.sqrt χ.conductor else 0 := by
  classical
  split_ifs with h
  · rw [conjugateGauss_norm_eq1129]
    rw [← Real.sqrt_sq (norm_nonneg _),
      LeanLab.RieselVaughan1983.GaussImprim.norm_sq_gaussSum_eq_conductor χ h.2 h.1]
  · let f := χ.conductor
    let r := q / f
    have hf : 0 < f := Nat.pos_of_ne_zero χ.conductor_ne_zero
    have hqr : q = f * r := (Nat.mul_div_cancel' χ.conductor_dvd_level).symm
    have bad : ∃ p k : ℕ, p.Prime ∧ r = k * p ∧ p ∣ f * k := by
      by_cases hc : f.Coprime r
      · have hs : ¬ Squarefree r := fun hs => h ⟨hc, hs⟩
        rw [Nat.squarefree_iff_prime_squarefree] at hs
        push Not at hs
        obtain ⟨p, hp, j, hj⟩ := hs
        exact ⟨p, p * j, hp, by rw [hj]; ring, ⟨f * j, by ring⟩⟩
      · obtain ⟨p, hp, hd, k, hk⟩ := Nat.Prime.not_coprime_iff_dvd.mp hc
        exact ⟨p, k, hp, hk.trans (Nat.mul_comm p k), dvd_mul_of_dvd_left hd k⟩
    obtain ⟨p, k, hp, hk, hpk⟩ := bad
    have hq : q = (f * k) * p := by rw [hqr, hk, Nat.mul_assoc]
    have hm : 1 ≤ f * k := Nat.pos_of_ne_zero fun e => NeZero.ne q (by simpa [e] using hq)
    have d₁ : f ∣ f * k := dvd_mul_right _ _
    have d₂ : f * k ∣ q := ⟨p, hq⟩
    let ψ := DirichletCharacter.changeLevel d₁ χ.primitiveCharacter
    have hχ : χ = DirichletCharacter.changeLevel d₂ ψ :=
      χ.changeLevel_primitiveCharacter.symm.trans
        (DirichletCharacter.changeLevel_trans χ.primitiveCharacter d₁ d₂)
    rw [hχ, norm_eq_zero]
    have vanish (m b : ℕ) (d : m ∣ b) (θ : DirichletCharacter ℂ m) (hm : 1 ≤ m)
        (hpm : p ∣ m) (eqn : b = m * p) :
        conjugateGauss491 b (DirichletCharacter.changeLevel d θ) = 0 := by
      subst b
      exact gaussSum_changeLevel_prime_dvd1129 m p hm hp hpm d θ
    exact vanish _ _ d₂ ψ hm hpk hq

/-- The row in P0093 page 156 equation 3.4 vanishes at every residual when the
conductor and cofactor share a prime or the cofactor contains a prime square. -/
theorem nonprincipal_off_product_zero_of_bad_lift769 (N q : ℕ) [NeZero q] (n : ℤ)
    (χ : DirichletCharacter ℂ q)
    (hbad : ¬ (χ.conductor.Coprime (q / χ.conductor) ∧ Squarefree (q / χ.conductor))) :
    ∑ ψ ∈ (univ.filter (fun ψ : DirichletCharacter ℂ q => ψ ≠ 1)).filter
      (fun ψ => ψ * χ ≠ 1), characterPair491 N q n χ ψ = 0 := by
  have hg := conjugateGauss_norm_conductor769 q χ
  have hz : conjugateGauss491 q χ = 0 := norm_eq_zero.mp (by simpa [hbad] using hg)
  simp [characterPair491, hz]

end LeanLab.Linnik1951
