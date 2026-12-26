import LeanLab.HelfgottMajor.SPLIT_leaf_moment_high_mass_le

/-!
Split of the open target `leaf_high_mass_tall_le` of `SPLIT_leaf_moment_high_mass_le.lean`.

The target bounds the multiplicity weighted squared Mellin mass of the zeros of `L χ` in the
strip `0 < re ρ < 1` whose height exceeds the threshold `c = max 100 (4 π² |δ|)` and is at most
the window height `T`, by half of the log weighted energy `Sec45.nLog`, a constant free of `q`,
`δ` and `T`.

Two mechanisms are needed above the threshold, and this split separates them.

- The first is pointwise: above the threshold the Mellin transform of the Gaussian profile is
  dominated by the two exponential branches of the envelope of this folder, so the squared norm
  of the transform at a single zero is at most the sum of two squared exponentials, each scaled
  by the recorded factor `4.226`.  This carries no sum, no count and no constant `Sec45.nLog`.
- The second is the summation of each branch against the zero density: the branch weights decay
  geometrically in the height, so each of the two branch masses is at most an eighth of the log
  weighted energy, uniformly in the conductor `q` and in the window height `T`.

The assembly `leaf_high_mass_tall_le_split` below is the pointwise comparison of the summand of
the target with the sum of the two branch summands, the comparison being at a single zero, and
then the addition of the two branch bounds; the identity `(a + b)² ≤ 2 a² + 2 b²` turns the sum
of the two branches into twice each branch, which is why the leaves carry an eighth of the
budget and the assembly half of it.

On the index set both leaves keep the indicator of the target, whose set
`{height above the threshold} ∩ {height at most 1}ᶜ` could equally drop the second conjunct,
since the threshold is at least `100`; keeping it makes the leaves sub-sums of the target's sum
syntactically, so neither leaf contains the sum of the other or the target.

Degenerate values, checked before the leaves were kept.  `T ≤ c` makes the window meet the tall
range in no point, so all three sums are the empty sum `0` and the leaves hold trivially;
`δ = 0` makes the Gaussian branch `0` and leaves the whole budget to the exponential branch;
a negative `δ` enters only through `|δ|`, and the threshold `c` is even in `δ`, so no leaf can
see the sign; a window holding no zero gives `0` against the positive constants `Sec45.nLog / 8`;
the multiplicity is a natural number cast to `ℝ`, hence nonnegative, so multiplying a pointwise
bound by it preserves the inequality; no division by a quantity that can vanish occurs, since
the Gaussian branch is guarded by the case `δ = 0`; and the only other quotient is by the
numerals `8` and `2`.
-/

namespace LeanLab.HelfgottMajor.DecompJ1153
open Real LeanLab.HelfgottArcs Decomp269a Decomp269b

/-- LEAF. Pointwise envelope on the tall range.  At a zero `ρ` of the strip window whose height
exceeds the threshold `max 100 (4 π² |δ|)`, the squared Mellin norm of the Gaussian profile is at
most the sum of the two squared exponential branches of the envelope of this folder, each scaled
by the recorded factor `4.226`, the inequality `(a + b)² ≤ 2 a² + 2 b²` having been spent on the
two branches.  This is a statement about a single zero: it has no sum, no multiplicity, no zero
count and no constant `Sec45.nLog`. -/
theorem leaf_tall_pointwise_envelope (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (δ T : ℝ)
    (ρ : {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧ |ρ.im| ≤ T})
    (hρ : max 100 (4 * π ^ 2 * |δ|) < |ρ.val.im|) :
    ‖gaussianMellin δ ρ.val‖ ^ 2 ≤
      2 * (4.226 * exp (-0.1598 * |ρ.val.im|)) ^ 2 +
        2 * (4.226 * (if δ = 0 then 0 else
          exp (-0.1065 * (|ρ.val.im| / (π * |δ|)) ^ 2))) ^ 2 := by
  have hσ0 : 0 ≤ ρ.val.re := le_of_lt ρ.2.2.1
  have hσ1 : ρ.val.re ≤ 1 := le_of_lt ρ.2.2.2.1
  have hτ : max 100 (4 * π ^ 2 * |δ|) ≤ |ρ.val.im| := le_of_lt hρ
  have hpair := LeanLab.HelfgottMajor.SplitGaussian123.corollary_3_2_k0 δ ρ.val hσ0 hσ1 hτ
  have hpair' : ‖gaussianMellin δ ρ.val‖ + ‖gaussianMellin δ (1 - ρ.val)‖ ≤
      4.226 * LeanLab.HelfgottMajor.SplitGaussian123.corEnvelope δ ρ.val.im := by
    simpa only [LeanLab.HelfgottMajor.Decomp269a.gaussianMellin,
      LeanLab.HelfgottMajor.SplitGaussian123.gaussianMellin] using hpair
  have hle := LeanLab.HelfgottMajor.SplitGaussian123.corEnvelope_le δ ρ.val.im
  have hnorm : ‖gaussianMellin δ ρ.val‖ ≤
      4.226 * (exp (-0.1598 * |ρ.val.im|) +
        if δ = 0 then 0 else exp (-0.1065 * (|ρ.val.im| / (π * |δ|)) ^ 2)) := by
    have hp : ‖gaussianMellin δ ρ.val‖ ≤
        4.226 * LeanLab.HelfgottMajor.SplitGaussian123.corEnvelope δ ρ.val.im := by
      have := norm_nonneg (gaussianMellin δ (1 - ρ.val))
      linarith
    exact hp.trans (mul_le_mul_of_nonneg_left hle (by norm_num))
  set A : ℝ := 4.226 * exp (-0.1598 * |ρ.val.im|) with hA
  set B : ℝ := 4.226 * (if δ = 0 then 0 else
          exp (-0.1065 * (|ρ.val.im| / (π * |δ|)) ^ 2)) with hB
  have hAB : ‖gaussianMellin δ ρ.val‖ ≤ A + B := by
    have hE : 4.226 * (exp (-0.1598 * |ρ.val.im|) +
        if δ = 0 then 0 else exp (-0.1065 * (|ρ.val.im| / (π * |δ|)) ^ 2)) = A + B := by
      rw [hA, hB]; ring
    rwa [hE] at hnorm
  have hsq : ‖gaussianMellin δ ρ.val‖ ^ 2 ≤ (A + B) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hAB 2
  have htwo : (A + B) ^ 2 ≤ 2 * A ^ 2 + 2 * B ^ 2 := by
    nlinarith [sq_nonneg (A - B)]
  have hfin : 2 * A ^ 2 + 2 * B ^ 2 =
      2 * (4.226 * exp (-0.1598 * |ρ.val.im|)) ^ 2 +
        2 * (4.226 * (if δ = 0 then 0 else
          exp (-0.1065 * (|ρ.val.im| / (π * |δ|)) ^ 2))) ^ 2 := by
    rw [hA, hB]
  rw [← hfin]
  exact hsq.trans htwo

/-- LEAF. Exponential branch mass.  The sum over the tall window of the multiplicity weighted
squared exponential branch `(4.226 * exp (-0.1598 * t))²` of the envelope is at most an eighth of
the log weighted energy `Sec45.nLog`.  This is the summation of one decaying branch against the
zero density of the window, and it says nothing about the other branch of the envelope. -/
theorem leaf_tall_exp_branch_mass_le (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (δ T : ℝ) :
    (∑' ρ : {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧
        |ρ.im| ≤ T},
      Set.indicator ({ρ | max 100 (4 * π ^ 2 * |δ|) < |ρ.val.im|} ∩
          {ρ | |ρ.val.im| ≤ 1}ᶜ)
        (fun ρ => (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ.val : ℝ) *
          (4.226 * exp (-0.1598 * |ρ.val.im|)) ^ 2) ρ) ≤
    Sec45.nLog / 8 := by
  sorry

/-- LEAF. Gaussian branch mass.  The sum over the tall window of the multiplicity weighted
squared Gaussian branch `(4.226 * exp (-0.1065 * (t / (π |δ|))²))²` of the envelope, taken to be
`0` at zero shift, is at most an eighth of the log weighted energy `Sec45.nLog`.  This is the
summation of the second branch against the zero density of the window; the threshold grows with
`|δ|`, so above it this branch is already small when it is switched on.  It says nothing about
the other branch of the envelope. -/
theorem leaf_tall_gauss_branch_mass_le (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (δ T : ℝ) :
    (∑' ρ : {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧
        |ρ.im| ≤ T},
      Set.indicator ({ρ | max 100 (4 * π ^ 2 * |δ|) < |ρ.val.im|} ∩
          {ρ | |ρ.val.im| ≤ 1}ᶜ)
        (fun ρ => (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ.val : ℝ) *
          (4.226 * (if δ = 0 then 0 else
            exp (-0.1065 * (|ρ.val.im| / (π * |δ|)) ^ 2))) ^ 2) ρ) ≤
    Sec45.nLog / 8 := by
  sorry

/-- Assembly of the split: the window is finite, so the target's sum is a finite sum; at a point
of the tall range the pointwise envelope bounds the summand by twice the exponential branch plus
twice the Gaussian branch, and outside the tall range both sides of that comparison vanish;
summing and using the two branch bounds, twice an eighth plus twice an eighth is a half. -/
theorem leaf_high_mass_tall_le_split (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (δ T : ℝ) : (∑' ρ : {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧ |ρ.im| ≤ T}, Set.indicator ({ρ | max 100 (4 * π ^ 2 * |δ|) < |ρ.val.im|} ∩ {ρ | |ρ.val.im| ≤ 1}ᶜ) (fun ρ => (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ.val : ℝ) * ‖gaussianMellin δ ρ.val‖ ^ 2) ρ) ≤ Sec45.nLog / 2 := by
  classical
  haveI : Fintype {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧
      |ρ.im| ≤ T} := (leaf_moment_window_finite q χ T).fintype
  have hterm : ∀ ρ : {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧ 0 < ρ.re ∧
      ρ.re < 1 ∧ |ρ.im| ≤ T},
      Set.indicator ({ρ | max 100 (4 * π ^ 2 * |δ|) < |ρ.val.im|} ∩ {ρ | |ρ.val.im| ≤ 1}ᶜ)
          (fun ρ => (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ.val : ℝ) *
            ‖gaussianMellin δ ρ.val‖ ^ 2) ρ
        ≤ 2 * Set.indicator ({ρ | max 100 (4 * π ^ 2 * |δ|) < |ρ.val.im|} ∩
              {ρ | |ρ.val.im| ≤ 1}ᶜ)
            (fun ρ => (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ.val : ℝ) *
              (4.226 * exp (-0.1598 * |ρ.val.im|)) ^ 2) ρ
          + 2 * Set.indicator ({ρ | max 100 (4 * π ^ 2 * |δ|) < |ρ.val.im|} ∩
              {ρ | |ρ.val.im| ≤ 1}ᶜ)
            (fun ρ => (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ.val : ℝ) *
              (4.226 * (if δ = 0 then 0 else
                exp (-0.1065 * (|ρ.val.im| / (π * |δ|)) ^ 2))) ^ 2) ρ := by
    intro ρ
    by_cases h : ρ ∈ ({ρ : {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧ 0 < ρ.re ∧
        ρ.re < 1 ∧ |ρ.im| ≤ T} | max 100 (4 * π ^ 2 * |δ|) < |ρ.val.im|} ∩
        {ρ : {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧
          |ρ.im| ≤ T} | |ρ.val.im| ≤ 1}ᶜ)
    · have eF : Set.indicator ({ρ | max 100 (4 * π ^ 2 * |δ|) < |ρ.val.im|} ∩
          {ρ | |ρ.val.im| ≤ 1}ᶜ)
          (fun ρ => (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ.val : ℝ) *
            ‖gaussianMellin δ ρ.val‖ ^ 2) ρ
          = (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ.val : ℝ) *
            ‖gaussianMellin δ ρ.val‖ ^ 2 :=
        Set.indicator_of_mem (f := fun ρ => (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ.val : ℝ) *
          ‖gaussianMellin δ ρ.val‖ ^ 2) h
      have e1 : Set.indicator ({ρ | max 100 (4 * π ^ 2 * |δ|) < |ρ.val.im|} ∩
          {ρ | |ρ.val.im| ≤ 1}ᶜ)
          (fun ρ => (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ.val : ℝ) *
            (4.226 * exp (-0.1598 * |ρ.val.im|)) ^ 2) ρ
          = (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ.val : ℝ) *
            (4.226 * exp (-0.1598 * |ρ.val.im|)) ^ 2 :=
        Set.indicator_of_mem (f := fun ρ => (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ.val : ℝ) *
          (4.226 * exp (-0.1598 * |ρ.val.im|)) ^ 2) h
      have e2 : Set.indicator ({ρ | max 100 (4 * π ^ 2 * |δ|) < |ρ.val.im|} ∩
          {ρ | |ρ.val.im| ≤ 1}ᶜ)
          (fun ρ => (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ.val : ℝ) *
            (4.226 * (if δ = 0 then 0 else
              exp (-0.1065 * (|ρ.val.im| / (π * |δ|)) ^ 2))) ^ 2) ρ
          = (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ.val : ℝ) *
            (4.226 * (if δ = 0 then 0 else
              exp (-0.1065 * (|ρ.val.im| / (π * |δ|)) ^ 2))) ^ 2 :=
        Set.indicator_of_mem (f := fun ρ => (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ.val : ℝ) *
          (4.226 * (if δ = 0 then 0 else
            exp (-0.1065 * (|ρ.val.im| / (π * |δ|)) ^ 2))) ^ 2) h
      rw [eF, e1, e2]
      have hleaf := leaf_tall_pointwise_envelope q χ δ T ρ h.1
      have hm : (0 : ℝ) ≤
          (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ.val : ℝ) := by positivity
      have hmul := mul_le_mul_of_nonneg_left hleaf hm
      nlinarith [hmul]
    · have eF : Set.indicator ({ρ | max 100 (4 * π ^ 2 * |δ|) < |ρ.val.im|} ∩
          {ρ | |ρ.val.im| ≤ 1}ᶜ)
          (fun ρ => (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ.val : ℝ) *
            ‖gaussianMellin δ ρ.val‖ ^ 2) ρ = 0 :=
        Set.indicator_of_notMem (f := fun ρ => (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ.val : ℝ) *
          ‖gaussianMellin δ ρ.val‖ ^ 2) h
      have e1 : Set.indicator ({ρ | max 100 (4 * π ^ 2 * |δ|) < |ρ.val.im|} ∩
          {ρ | |ρ.val.im| ≤ 1}ᶜ)
          (fun ρ => (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ.val : ℝ) *
            (4.226 * exp (-0.1598 * |ρ.val.im|)) ^ 2) ρ = 0 :=
        Set.indicator_of_notMem (f := fun ρ => (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ.val : ℝ) *
          (4.226 * exp (-0.1598 * |ρ.val.im|)) ^ 2) h
      have e2 : Set.indicator ({ρ | max 100 (4 * π ^ 2 * |δ|) < |ρ.val.im|} ∩
          {ρ | |ρ.val.im| ≤ 1}ᶜ)
          (fun ρ => (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ.val : ℝ) *
            (4.226 * (if δ = 0 then 0 else
              exp (-0.1065 * (|ρ.val.im| / (π * |δ|)) ^ 2))) ^ 2) ρ = 0 :=
        Set.indicator_of_notMem (f := fun ρ => (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ.val : ℝ) *
          (4.226 * (if δ = 0 then 0 else
            exp (-0.1065 * (|ρ.val.im| / (π * |δ|)) ^ 2))) ^ 2) h
      rw [eF, e1, e2]
      norm_num
  have hconv : (∑' ρ : {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧ 0 < ρ.re ∧
        ρ.re < 1 ∧ |ρ.im| ≤ T},
      Set.indicator ({ρ | max 100 (4 * π ^ 2 * |δ|) < |ρ.val.im|} ∩ {ρ | |ρ.val.im| ≤ 1}ᶜ)
        (fun ρ => (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ.val : ℝ) *
          ‖gaussianMellin δ ρ.val‖ ^ 2) ρ)
      = ∑ ρ : {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧
          |ρ.im| ≤ T},
        Set.indicator ({ρ | max 100 (4 * π ^ 2 * |δ|) < |ρ.val.im|} ∩ {ρ | |ρ.val.im| ≤ 1}ᶜ)
          (fun ρ => (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ.val : ℝ) *
            ‖gaussianMellin δ ρ.val‖ ^ 2) ρ := tsum_fintype _
  rw [hconv]
  calc (∑ ρ : {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧
        |ρ.im| ≤ T},
      Set.indicator ({ρ | max 100 (4 * π ^ 2 * |δ|) < |ρ.val.im|} ∩ {ρ | |ρ.val.im| ≤ 1}ᶜ)
        (fun ρ => (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ.val : ℝ) *
          ‖gaussianMellin δ ρ.val‖ ^ 2) ρ)
      ≤ ∑ ρ : {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧
          |ρ.im| ≤ T},
          (2 * Set.indicator ({ρ | max 100 (4 * π ^ 2 * |δ|) < |ρ.val.im|} ∩
                {ρ | |ρ.val.im| ≤ 1}ᶜ)
              (fun ρ => (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ.val : ℝ) *
                (4.226 * exp (-0.1598 * |ρ.val.im|)) ^ 2) ρ
            + 2 * Set.indicator ({ρ | max 100 (4 * π ^ 2 * |δ|) < |ρ.val.im|} ∩
                {ρ | |ρ.val.im| ≤ 1}ᶜ)
              (fun ρ => (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ.val : ℝ) *
                (4.226 * (if δ = 0 then 0 else
                  exp (-0.1065 * (|ρ.val.im| / (π * |δ|)) ^ 2))) ^ 2) ρ) :=
        Finset.sum_le_sum (fun ρ _ => hterm ρ)
    _ = 2 * (∑ ρ : {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧ 0 < ρ.re ∧
            ρ.re < 1 ∧ |ρ.im| ≤ T},
          Set.indicator ({ρ | max 100 (4 * π ^ 2 * |δ|) < |ρ.val.im|} ∩
              {ρ | |ρ.val.im| ≤ 1}ᶜ)
            (fun ρ => (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ.val : ℝ) *
              (4.226 * exp (-0.1598 * |ρ.val.im|)) ^ 2) ρ)
        + 2 * (∑ ρ : {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧ 0 < ρ.re ∧
            ρ.re < 1 ∧ |ρ.im| ≤ T},
          Set.indicator ({ρ | max 100 (4 * π ^ 2 * |δ|) < |ρ.val.im|} ∩
              {ρ | |ρ.val.im| ≤ 1}ᶜ)
            (fun ρ => (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ.val : ℝ) *
              (4.226 * (if δ = 0 then 0 else
                exp (-0.1065 * (|ρ.val.im| / (π * |δ|)) ^ 2))) ^ 2) ρ) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    _ ≤ 2 * (Sec45.nLog / 8) + 2 * (Sec45.nLog / 8) := by
        have e1 : (∑' ρ : {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧ 0 < ρ.re ∧
              ρ.re < 1 ∧ |ρ.im| ≤ T},
              Set.indicator ({ρ | max 100 (4 * π ^ 2 * |δ|) < |ρ.val.im|} ∩
                  {ρ | |ρ.val.im| ≤ 1}ᶜ)
                (fun ρ => (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ.val : ℝ) *
                  (4.226 * exp (-0.1598 * |ρ.val.im|)) ^ 2) ρ)
            = ∑ ρ : {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧ 0 < ρ.re ∧
              ρ.re < 1 ∧ |ρ.im| ≤ T},
              Set.indicator ({ρ | max 100 (4 * π ^ 2 * |δ|) < |ρ.val.im|} ∩
                  {ρ | |ρ.val.im| ≤ 1}ᶜ)
                (fun ρ => (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ.val : ℝ) *
                  (4.226 * exp (-0.1598 * |ρ.val.im|)) ^ 2) ρ := tsum_fintype _
        have h1 : (∑ ρ : {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧ 0 < ρ.re ∧
              ρ.re < 1 ∧ |ρ.im| ≤ T},
            Set.indicator ({ρ | max 100 (4 * π ^ 2 * |δ|) < |ρ.val.im|} ∩
                {ρ | |ρ.val.im| ≤ 1}ᶜ)
              (fun ρ => (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ.val : ℝ) *
                (4.226 * exp (-0.1598 * |ρ.val.im|)) ^ 2) ρ) ≤ Sec45.nLog / 8 := by
          rw [← e1]
          exact leaf_tall_exp_branch_mass_le q χ δ T
        have e2 : (∑' ρ : {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧ 0 < ρ.re ∧
              ρ.re < 1 ∧ |ρ.im| ≤ T},
              Set.indicator ({ρ | max 100 (4 * π ^ 2 * |δ|) < |ρ.val.im|} ∩
                  {ρ | |ρ.val.im| ≤ 1}ᶜ)
                (fun ρ => (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ.val : ℝ) *
                  (4.226 * (if δ = 0 then 0 else
                    exp (-0.1065 * (|ρ.val.im| / (π * |δ|)) ^ 2))) ^ 2) ρ)
            = ∑ ρ : {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧ 0 < ρ.re ∧
              ρ.re < 1 ∧ |ρ.im| ≤ T},
              Set.indicator ({ρ | max 100 (4 * π ^ 2 * |δ|) < |ρ.val.im|} ∩
                  {ρ | |ρ.val.im| ≤ 1}ᶜ)
                (fun ρ => (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ.val : ℝ) *
                  (4.226 * (if δ = 0 then 0 else
                    exp (-0.1065 * (|ρ.val.im| / (π * |δ|)) ^ 2))) ^ 2) ρ := tsum_fintype _
        have h2 : (∑ ρ : {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧ 0 < ρ.re ∧
              ρ.re < 1 ∧ |ρ.im| ≤ T},
            Set.indicator ({ρ | max 100 (4 * π ^ 2 * |δ|) < |ρ.val.im|} ∩
                {ρ | |ρ.val.im| ≤ 1}ᶜ)
              (fun ρ => (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ.val : ℝ) *
                (4.226 * (if δ = 0 then 0 else
                  exp (-0.1065 * (|ρ.val.im| / (π * |δ|)) ^ 2))) ^ 2) ρ) ≤ Sec45.nLog / 8 := by
          rw [← e2]
          exact leaf_tall_gauss_branch_mass_le q χ δ T
        linarith
    _ = Sec45.nLog / 2 := by ring

end LeanLab.HelfgottMajor.DecompJ1153
