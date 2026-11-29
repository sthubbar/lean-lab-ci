import LeanLab.HelfgottMajor.BookZeroHonest1123
import LeanLab.HelfgottMajor.S2G4TallMellinLower

/-!
The two sided zero count of Bennett, Martin, O'Bryant and Rechnitzer implies
unbounded multiplicity in the fixed band of absolute heights 100 to 200.

AI wrote the Lean code. Binary Goldbach is open.
-/

namespace LeanLab.HelfgottMajor.TallBand735

open ZeroCount1623

private theorem band_count_eq_difference {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) :
    (∑' ρ : ZeroIdx χ 200,
      Set.indicator {ρ | 100 < |ρ.val.im|} (fun ρ => (mult χ ρ.val : ℝ)) ρ) =
    (∑ ρ ∈ (stripZeros_finite χ 200).toFinset, (mult χ ρ : ℝ)) -
      (∑ ρ ∈ (stripZeros_finite χ 100).toFinset, (mult χ ρ : ℝ)) := by
  classical
  change (∑' ρ : ZeroIdx χ 200,
    Set.indicator {z : ℂ | 100 < |z.im|} (fun z => (mult χ z : ℝ)) ρ.val) = _
  rw [tsum_zeroIdx]
  let low := (stripZeros_finite χ 100).toFinset
  let high := (stripZeros_finite χ 200).toFinset
  have hsubset : low ⊆ high := by
    intro z hz
    simp only [low, high, Set.Finite.mem_toFinset, stripZeros, Set.mem_ofPred_eq] at hz ⊢
    exact ⟨hz.1, hz.2.1, hz.2.2.1, hz.2.2.2.trans (by norm_num)⟩
  have hfilter : high.filter (fun z => 100 < |z.im|) = high \ low := by
    ext z
    simp only [Finset.mem_filter, Finset.mem_sdiff, low, high, Set.Finite.mem_toFinset,
      stripZeros, Set.mem_ofPred_eq]
    refine and_congr_right fun hz => ?_
    simp [hz.1, hz.2.1, hz.2.2.1]
  simp only [Set.indicator_apply, Set.mem_ofPred_eq]
  rw [← Finset.sum_filter, hfilter]
  exact Finset.sum_sdiff_eq_sub hsubset

private theorem exists_large_primitive (L : ℝ) :
    ∃ (q : ℕ) (_ : NeZero q) (χ : DirichletCharacter ℂ q),
      1 < q ∧ χ.IsPrimitive ∧ L ≤ Real.log (q : ℝ) := by
  obtain ⟨q, hq, hp⟩ := Nat.exists_infinite_primes (max 3 ⌈Real.exp L⌉₊)
  have hq3 : 3 ≤ q := (le_max_left _ _).trans hq
  let _ : NeZero q := ⟨hp.ne_zero⟩
  let _ : Fact q.Prime := ⟨hp⟩
  let χ : DirichletCharacter ℂ q := (quadraticChar (ZMod q)).ringHomComp (Int.castRingHom ℂ)
  have hne : χ ≠ 1 := by
    apply (MulChar.ringHomComp_ne_one_iff (Int.cast_injective (α := ℂ))).mpr
    apply quadraticChar_ne_one
    rw [ZMod.ringChar_zmod_n]
    omega
  have hprim : χ.IsPrimitive := by
    change DirichletCharacter.conductor χ = q
    rcases (Nat.dvd_prime hp).mp (DirichletCharacter.conductor_dvd_level χ) with h | h
    · exact False.elim (hne (DirichletCharacter.eq_one_iff_conductor_eq_one.mpr h))
    · exact h
  refine ⟨q, inferInstance, χ, by omega, hprim, ?_⟩
  apply (Real.le_log_iff_exp_le (by positivity)).mpr
  exact (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right 3 ⌈Real.exp L⌉₊).trans hq)

/-- Bennett, Martin, O'Bryant and Rechnitzer Corollary 1.2, page 1456, gives unbounded
multiplicity in the interval of absolute heights from 100 to 200.
Conditional on that cited count. -/
theorem band_count_unbounded_of_bmor (hcount : type_of% @BookZeroHonest1123.bmor_two_sided)
    (M : ℝ) :
    ∃ (q : ℕ) (_ : NeZero q) (χ : DirichletCharacter ℂ q),
      M ≤ ∑' ρ : ZeroIdx χ 200,
        Set.indicator {ρ | 100 < |ρ.val.im|} (fun ρ => (mult χ ρ.val : ℝ)) ρ := by
  let c : ℝ := 2 * Real.pi * Real.exp 1
  let A : ℝ := 100 / Real.pi - 0.596
  let B : ℝ := 200 / Real.pi * Real.log (200 / c) - 100 / Real.pi * Real.log (100 / c) -
    0.298 * (Real.log 200 + Real.log 100) - 8.716
  have hc : 0 < c := by dsimp [c]; positivity
  have hA : 0 < A := by
    have h : (1 : ℝ) < 100 / Real.pi :=
      (lt_div_iff₀ Real.pi_pos).mpr (by linarith [Real.pi_lt_four])
    dsimp [A]
    linarith
  obtain ⟨q, hqz, χ, hq, hprim, hlog⟩ := exists_large_primitive ((M - B) / A)
  let _ : NeZero q := hqz
  refine ⟨q, hqz, χ, ?_⟩
  rw [band_count_eq_difference]
  have hqpos : 0 < (q : ℝ) := by exact_mod_cast (zero_lt_one.trans hq)
  have hlarge := (abs_le.mp (hcount χ hprim hq (T := 200) (by norm_num))).1
  have hsmall := (abs_le.mp (hcount χ hprim hq (T := 100) (by norm_num))).2
  have split_log {t : ℝ} (ht : 0 < t) :
      Real.log (q * t / c) = Real.log q + Real.log (t / c) := by
    rw [show (q : ℝ) * t / c = q * (t / c) by ring, Real.log_mul hqpos.ne' (div_pos ht hc).ne']
  change
    -(0.298 * Real.log ((q : ℝ) * 200) + 4.358) ≤
      (∑ ρ ∈ (stripZeros_finite χ 200).toFinset, (mult χ ρ : ℝ)) -
        200 / Real.pi * Real.log (q * 200 / c) at hlarge
  change
    (∑ ρ ∈ (stripZeros_finite χ 100).toFinset, (mult χ ρ : ℝ)) -
      100 / Real.pi * Real.log (q * 100 / c) ≤
        0.298 * Real.log ((q : ℝ) * 100) + 4.358 at hsmall
  rw [split_log (by norm_num : (0 : ℝ) < 200), Real.log_mul hqpos.ne' (by norm_num)] at hlarge
  rw [split_log (by norm_num : (0 : ℝ) < 100), Real.log_mul hqpos.ne' (by norm_num)] at hsmall
  have hM := (div_le_iff₀ hA).mp hlog
  dsimp [A, B] at hM
  ring_nf at hlarge hsmall hM
  linarith only [hlarge, hsmall, hM]

/-- The constant tall Mellin mass bound fails from the count of Bennett and colleagues.
The transform and cutoff are those of Helfgott arXiv pages 33, 39 and 43.
Conditional on Corollary 1.2 of the cited count. -/
theorem leaf_high_mass_tall_le_false_of_bmor
    (hcount : type_of% @BookZeroHonest1123.bmor_two_sided) :
    ¬ (type_of% @DecompJ1153.leaf_high_mass_tall_le) := by
  apply DecompJ1153.tall_le_false_of_count 100
  intro M
  rw [show (100 : ℝ) + 100 = 200 by norm_num]
  exact band_count_unbounded_of_bmor hcount M

end LeanLab.HelfgottMajor.TallBand735
