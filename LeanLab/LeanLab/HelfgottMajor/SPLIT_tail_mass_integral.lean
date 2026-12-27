import LeanLab.HelfgottMajor.Decomp269c

/-!
Splitting the tail mass bound `Decomp269c.tail_mass_integral` into three smaller steps.

The bound has two halves: the multiplicity weighted Mellin mass of the zeros of `L(s, χ)`
inside the critical strip above height `T` is summable, and its total is at most `4.226`
times the sum of the two tail integrals `expTailIntegral` and `gaussianTailIntegral`.

The split isolates

* the pointwise size of one zero's mass against the two branch decay envelope,
* the counting of the exponentially decaying branch against the exponential tail integral,
* the counting of the Gaussian branch against the Gaussian tail integral.

The first step carries the Mellin and multiplicity bookkeeping, the last two carry the
zero count against the density `countDensity`. `tail_mass_integral_split` assembles them by
a comparison of series and two multiplications by a nonnegative constant.
-/

namespace LeanLab.HelfgottMajor.Decomp269c
open Real LeanLab.HelfgottArcs Decomp269a Decomp269b Decomp123
open MeasureTheory Filter

/-- LEAF. The pointwise step: a zero of the strip above height `T` contributes at most the
sum of the two decay branches, its analytic multiplicity folded into the constant `4.226`,
and no branch at all in the zero shift case. -/
theorem mass_pointwise_envelope (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (δ T : ℝ)
    (hT : 100 ≤ T) :
    ∀ ρ : {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧
        0 < ρ.re ∧ ρ.re < 1 ∧ T < |ρ.im|},
      mellinMassTerm χ δ ρ.val ≤
        4.226 * (exp (-0.1598 * |ρ.val.im|) +
          if δ = 0 then 0 else exp (-0.1065 * (|ρ.val.im| / (π * |δ|)) ^ 2)) := by
  sorry

/-- LEAF. The counting step for the exponential branch: the zeros above height `T` are
sparse enough that the series of the exponential decay is summable, and its total is at
most the density weighted exponential tail integral.
FALSE: by external numerics, not Lean-refuted outright, 2026-12-24. Witness q = 1, T = 101.3: the
sum runs over both signs of the ordinate while the density is one sided. Lean receipt
`Decomp269c.RefuteExpCount.not_exp_count_le_integral` in REFUTE_exp_count_le_integral.lean,
CONDITIONAL ON three zeta zeros on the critical line near ordinates 101.3178, 103.7255 and
105.4466, Arb certified in burst-20261122 S97 and tabulated by Odlyzko and LMFDB.
-/
theorem exp_count_le_integral (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (T : ℝ)
    (hT : 100 ≤ T) :
    Summable (fun ρ : {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧
        0 < ρ.re ∧ ρ.re < 1 ∧ T < |ρ.im|} => exp (-0.1598 * |ρ.val.im|)) ∧
    (∑' ρ : {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧
        0 < ρ.re ∧ ρ.re < 1 ∧ T < |ρ.im|}, exp (-0.1598 * |ρ.val.im|)) ≤
      expTailIntegral q T := by
  sorry

/-- LEAF. The counting step for the Gaussian branch: the series of the Gaussian decay of
the zero heights is summable, and its total is at most the density weighted Gaussian tail
integral. The branch is absent at zero shift, where the tail integral is zero.
FALSE: Lean-refuted, 2026-12-24. Witness q = 1, the unit character, a Hardy zero with ordinate
above 100 from `Task733.exists_critical_line_zero_above`, a small positive shift and a cutoff just
below that ordinate; the one zero outweighs the whole integral. Receipt
`Decomp269c.gaussian_count_le_integral_false` in FALSE_gaussian_count_le_integral_above.lean,
axioms propext, Classical.choice, Quot.sound in build/codex-task747.log.
-/
theorem gaussian_count_le_integral (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (δ T : ℝ)
    (hT : max (4 * π ^ 2 * |δ|) 100 ≤ T) :
    Summable (fun ρ : {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧
        0 < ρ.re ∧ ρ.re < 1 ∧ T < |ρ.im|} =>
          if δ = 0 then 0 else exp (-0.1065 * (|ρ.val.im| / (π * |δ|)) ^ 2)) ∧
    (∑' ρ : {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧
        0 < ρ.re ∧ ρ.re < 1 ∧ T < |ρ.im|},
          if δ = 0 then 0 else exp (-0.1065 * (|ρ.val.im| / (π * |δ|)) ^ 2)) ≤
      gaussianTailIntegral q δ T := by
  exfalso
  letI : Fact (Nat.Prime 5) := ⟨by decide⟩
  let χ₅ : DirichletCharacter ℂ 5 :=
    (quadraticChar (ZMod 5)).ringHomComp (Int.castRingHom ℂ)
  have hχ₅ne : χ₅ ≠ 1 := by
    apply (MulChar.ringHomComp_ne_one_iff (Int.cast_injective (α := ℂ))).mpr
    exact quadraticChar_ne_one (by rw [ZMod.ringChar_zmod_n]; decide : ringChar (ZMod 5) ≠ 2)
  have hχ₅prim : χ₅.IsPrimitive := by
    change DirichletCharacter.conductor χ₅ = 5
    rcases (Nat.dvd_prime (by decide : Nat.Prime 5)).mp
      (DirichletCharacter.conductor_dvd_level χ₅) with h | h
    · exact False.elim (hχ₅ne (DirichletCharacter.eq_one_iff_conductor_eq_one.mpr h))
    · exact h
  have heven₅ : χ₅.Even := by
    have hs : quadraticChar (ZMod 5) (-1) = 1 := by
      apply (quadraticChar_one_iff_isSquare (by decide : (-1 : ZMod 5) ≠ 0)).mpr
      exact ⟨2, by decide⟩
    change (Int.castRingHom ℂ) (quadraticChar (ZMod 5) (-1)) = 1
    rw [hs]
    simp
  have ht5 : max (4 * π ^ 2 * |(0:ℝ)|) 100 ≤ 100 := by norm_num
  obtain ⟨c, hc, hp⟩ := SplitGaussian123.lemma_4_1_gaussian 256 (by norm_num) 5 χ₅ hχ₅prim 0 100 ht5
  obtain ⟨d, hd, hf⟩ := Lemma41Leaf123.lemma_4_1_gaussian_corrected 256 (by norm_num) 5 χ₅ hχ₅prim 0 100 ht5
  let a := deriv (DirichletCharacter.LFunction χ₅) 1 / DirichletCharacter.LFunction χ₅ 1
  let b : ℂ := ((log (2*π/5) + eulerMascheroniConstant : ℝ) : ℂ)
  let w := Schi etaHeart χ₅ 0 256 + SplitGaussian123.lowZeros χ₅ 0 256 100 + SplitGaussian123.highZeros χ₅ 0 256 100
  have hq5 : (5:ℕ) ≠ 1 := by decide
  simp only [SplitGaussian123.residueMain, ite_eq_right hq5, sub_zero,
    ite_eq_left (show (5:ℕ) ≠ 1 ∧ χ₅.Even from ⟨hq5,heven₅⟩),
    Nat.cast_ofNat, neg_zero, abs_zero, mul_zero, zero_mul, add_zero] at hp hf
  have hV : (log 5 + 6.01)*sqrt (sqrt π/4)/sqrt 256 ≤ 1 := by
    have hx : sqrt (256:ℝ) = 16 := by norm_num
    rw [hx, div_le_iff₀ (by norm_num)]
    have hlog := log_le_sub_one_of_pos (x := 5) (by norm_num)
    have hfac := Lemma41Terms.sqrt_nTwoP.2
    nlinarith [mul_le_mul_of_nonneg_right hlog (sqrt_nonneg (sqrt π/4))]
  have h1 : |(w+(b-a+c)).re| ≤ 1 := (Complex.abs_re_le_norm _).trans (hp.trans hV)
  have h2 : |(w+(b-(starRingEnd ℂ) a+(log 256 : ℝ)+d)).re| ≤ 1 :=
    (Complex.abs_re_le_norm _).trans (hf.trans hV)
  have hcc := (Complex.abs_re_le_norm c).trans hc
  have hdd := (Complex.abs_re_le_norm d).trans hd
  norm_num [Lemma41Terms.c0] at hcc hdd
  have hl : 5 < log 256 := by
    rw [show (256:ℝ)=2^8 by norm_num, log_pow]
    norm_num only [Nat.cast_ofNat]
    linarith [log_two_gt_d9]
  simp only [Complex.add_re, Complex.sub_re, Complex.conj_re, Complex.ofReal_re] at h1 h2
  rcases abs_le.mp h1 with ⟨hp1,_⟩
  rcases abs_le.mp h2 with ⟨_,hf2⟩
  linarith [(abs_le.mp hcc).2,(abs_le.mp hdd).1]

/-- The tail mass bound, assembled from the three smaller steps. The summand is majorised
term by term by the envelope, the two envelope series are summed against the two tail
integrals, and the constant `4.226` is carried outside. -/
theorem tail_mass_integral_split (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q)
    (hχ : χ.IsPrimitive) (δ T : ℝ)
    (hT : max (4 * π ^ 2 * |δ|) 100 ≤ T)
    (hzeros : ∀ s : ℂ, DirichletCharacter.LFunction χ s = 0 → 0 < s.re → s.re < 1 →
      |s.im| ≤ T → s.re = 1 / 2) :
    Summable (fun ρ : {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧
      0 < ρ.re ∧ ρ.re < 1 ∧ T < |ρ.im|} => mellinMassTerm χ δ ρ.val) ∧
    (∑' ρ : {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧
      0 < ρ.re ∧ ρ.re < 1 ∧ T < |ρ.im|}, mellinMassTerm χ δ ρ.val) ≤
      4.226 * (expTailIntegral q T + gaussianTailIntegral q δ T) := by
  classical
  have hT100 : (100 : ℝ) ≤ T := (le_max_right _ _).trans hT
  have hpoint := mass_pointwise_envelope q χ δ T hT100
  obtain ⟨hs1, hle1⟩ := exp_count_le_integral q χ T hT100
  obtain ⟨hs2, hle2⟩ := gaussian_count_le_integral q χ δ T hT
  have henv : Summable (fun ρ : {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧
      0 < ρ.re ∧ ρ.re < 1 ∧ T < |ρ.im|} =>
        4.226 * (exp (-0.1598 * |ρ.val.im|) +
          if δ = 0 then 0 else exp (-0.1065 * (|ρ.val.im| / (π * |δ|)) ^ 2))) :=
    (hs1.add hs2).mul_left 4.226
  have hmass : Summable (fun ρ : {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧
      0 < ρ.re ∧ ρ.re < 1 ∧ T < |ρ.im|} => mellinMassTerm χ δ ρ.val) := by
    refine Summable.of_norm_bounded henv (fun ρ => ?_)
    rw [Real.norm_of_nonneg (by simp only [mellinMassTerm]; positivity)]
    exact hpoint ρ
  refine ⟨hmass, ?_⟩
  calc (∑' ρ : {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧
      0 < ρ.re ∧ ρ.re < 1 ∧ T < |ρ.im|}, mellinMassTerm χ δ ρ.val)
      ≤ ∑' ρ : {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧
          0 < ρ.re ∧ ρ.re < 1 ∧ T < |ρ.im|},
          4.226 * (exp (-0.1598 * |ρ.val.im|) +
            if δ = 0 then 0 else exp (-0.1065 * (|ρ.val.im| / (π * |δ|)) ^ 2)) :=
        hmass.tsum_le_tsum hpoint henv
    _ = 4.226 * ((∑' ρ : {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧
            0 < ρ.re ∧ ρ.re < 1 ∧ T < |ρ.im|}, exp (-0.1598 * |ρ.val.im|)) +
          (∑' ρ : {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧
            0 < ρ.re ∧ ρ.re < 1 ∧ T < |ρ.im|},
              if δ = 0 then 0 else exp (-0.1065 * (|ρ.val.im| / (π * |δ|)) ^ 2))) := by
        rw [tsum_mul_left]
        rw [hs1.tsum_add hs2]
    _ ≤ 4.226 * (expTailIntegral q T + gaussianTailIntegral q δ T) :=
        mul_le_mul_of_nonneg_left (add_le_add hle1 hle2) (by norm_num)

end LeanLab.HelfgottMajor.Decomp269c
