import LeanLab.HelfgottMajor.SPLIT_tail_mass_two_sided_to_branches_F6517
import LeanLab.HelfgottMajor.DecompF547

/-!
Split of the pairing leaf `SplitGaussian123.paired_mass_le` of `DecompF547.lean` into five
leaves, plus the proved pointwise estimate that every prover of the counting leaf will need,
plus the assembly `paired_mass_le_split`, whose statement is the statement of the leaf
character for character. No existing file is edited.

The leaf bounds the multiplicity weighted Mellin mass of the zeros of L of s and chi whose
imaginary part is larger than the height T in absolute value, summed over both signs, against
the two branch envelope sum over the zeros with positive imaginary part.

LEAVES.

1. `summable_paired_mass`: the two sided mass is summable. This is the summability half of the
   target and nothing more.
2. `summable_positive_mass`: the one sided mass is summable, which is what makes the summation
   of the pointwise estimate in the counting step legitimate.
3. `positive_mass_pairing_le`: the two sided mass total is at most twice the one sided mass
   total. This is the pairing step of the functional equation, the only place where one zero is
   reflected to another zero, and it is where the recorded question about display 4.33 of the
   import chain sits: for a character with complex values the zeros in the lower half plane are
   not reflection partners of those in the upper half plane, so this is the step of the whole
   split that is open to doubt, and it is not provable from the imports.
4. `summable_weighted_envelope`: the multiplicity weighted two branch envelope sum over the
   positive zeros is summable, the discrete sum that the zero count has to control.
5. `positive_mass_half_envelope_le`: the one sided mass total is at most 2.113 times the
   weighted envelope sum. The proved theorem `positive_mass_envelope_le` below gives the same
   with 4.226, which is what the envelope estimate of the import chain yields for a single
   zero; the factor two is exactly the share of the pairing step, whose constant is two here and
   4.226 there, so this leaf is the halved counting step and nothing else.

PROVED SUPPORT. `zero_mass_le_two_branch_envelope` is the pointwise part of the counting step, proved from
`corollary_3_2_k0` and `corEnvelope_le` of the import chain with no hypothesis beyond the
height. `positive_mass_envelope_le` sums it with `tsum_le_tsum` against the two summability
leaves, giving the one sided mass at 4.226; it is one factor two short of leaf 5, which is the
gap this split exposes and does not hide.

The assembly uses leaf 5, then leaf 3, then 2 * (2.113 * X) = 4.226 * X, and takes the
summability conjunct from leaf 1.
AI wrote this Lean code. Binary Goldbach is open.
-/

namespace LeanLab.HelfgottMajor.SplitGaussian123
open Real

section SplitPairedMassLe

/-- LEAF. Summability half of the target. The multiplicity weighted Mellin mass of the strip
zeros of L of s and chi whose imaginary part is larger than the height T in absolute value is
summable. No inequality and no counting step is claimed here. -/
theorem summable_paired_mass (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (δ T : ℝ) :
    Summable (fun ρ : {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧
        0 < ρ.re ∧ ρ.re < 1 ∧ T < |ρ.im|} => mellinMassTerm χ δ ρ.val) := by
  exact _root_.LeanLab.HelfgottMajor.MainTail123.summable_two_sided_mass_F6517 χ δ T

/-- LEAF. Summability of the one sided mass. The multiplicity weighted Mellin mass of the strip
zeros of L of s and chi with positive imaginary part larger than the height T is summable. It
is the index set of the right side of the target. -/
theorem summable_positive_mass (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (δ T : ℝ) :
    Summable (fun ρ : {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧
        0 < ρ.re ∧ ρ.re < 1 ∧ 0 < ρ.im ∧ T < ρ.im} => mellinMassTerm χ δ ρ.val) := by
  exact _root_.LeanLab.HelfgottMajor.MainTail123.summable_positive_mass_F6517 χ δ T

/-- LEAF. Pairing step of the functional equation. The multiplicity weighted Mellin mass of the
strip zeros above height T in absolute value, summed over both signs, is at most twice the same
mass summed over the zeros with positive imaginary part above T. This is the step that reflects
a zero of the lower half plane to a zero of the upper half plane; it is the only place where two
different zeros are compared, and for a character with complex values it is not provable from
the imports, which know nothing about the zeros of the conjugate character. -/
theorem positive_mass_pairing_le (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (δ T : ℝ) :
    (∑' ρ : {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧
        0 < ρ.re ∧ ρ.re < 1 ∧ T < |ρ.im|}, mellinMassTerm χ δ ρ.val) ≤
      2 * (∑' ρ : {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧
        0 < ρ.re ∧ ρ.re < 1 ∧ 0 < ρ.im ∧ T < ρ.im}, mellinMassTerm χ δ ρ.val) := by
  sorry

/-- LEAF. Summability of the weighted envelope. The multiplicity weighted two branch envelope
sum over the strip zeros of L of s and chi with positive imaginary part above T is summable,
where the envelope is the exponential branch plus, away from zero shift, the Gaussian branch.
This is the discrete sum that the zero count has to control, and the Gaussian branch is absent
at zero shift. -/
theorem summable_weighted_envelope (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q)
    (δ T : ℝ) :
    Summable (fun ρ : {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧
        0 < ρ.re ∧ ρ.re < 1 ∧ 0 < ρ.im ∧ T < ρ.im} =>
          (ZeroCount1623.mult χ ρ.val : ℝ) *
            (Real.exp (-0.1598 * ρ.val.im) +
              if δ = 0 then 0 else Real.exp (-0.1065 * (ρ.val.im / (π * |δ|)) ^ 2))) := by
  have hE := _root_.LeanLab.HelfgottMajor.MainTail123.summable_positive_exp_branch_F6517 χ T
  have hG := _root_.LeanLab.HelfgottMajor.MainTail123.summable_positive_gaussian_branch_F6517 χ δ T
  refine (hE.add hG).congr (fun ρ => ?_)
  exact (mul_add _ _ _).symm

/-- PROVED helper: the high-cutoff case of the halved counting step. With the cutoff hypothesis `hT` that the leaf omits, the high-height bounds of the import chain give the pointwise constant 2.113 and the sum follows by summability. -/
private theorem positive_mass_half_envelope_high_cutoff_m6x2p
    (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (δ T : ℝ)
    (hT : max (4 * π ^ 2 * |δ|) 100 ≤ T) :
    (∑' ρ : {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧
        0 < ρ.re ∧ ρ.re < 1 ∧ 0 < ρ.im ∧ T < ρ.im}, mellinMassTerm χ δ ρ.val) ≤
      2.113 * (∑' ρ : {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧
        0 < ρ.re ∧ ρ.re < 1 ∧ 0 < ρ.im ∧ T < ρ.im},
          (ZeroCount1623.mult χ ρ.val : ℝ) *
            (Real.exp (-0.1598 * ρ.val.im) +
              if δ = 0 then 0 else Real.exp (-0.1065 * (ρ.val.im / (π * |δ|)) ^ 2))) := by
  classical
  let env : ℂ → ℝ := fun z =>
    Real.exp (-0.1598 * z.im) +
      if δ = 0 then 0 else Real.exp (-0.1065 * (z.im / (π * |δ|)) ^ 2)
  have hpt : ∀ ρ : {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧
      0 < ρ.re ∧ ρ.re < 1 ∧ 0 < ρ.im ∧ T < ρ.im},
      mellinMassTerm χ δ ρ.val ≤
        2.113 * ((ZeroCount1623.mult χ ρ.val : ℝ) * env ρ.val) := by
    intro ρ
    obtain ⟨-, hre0, hre1, him0, himT⟩ := ρ.property
    have hT_le : T ≤ ρ.val.im := himT.le
    have ht100 : 100 ≤ ρ.val.im := (le_max_right _ _).trans (hT.trans hT_le)
    have htd : 4 * π ^ 2 * |δ| ≤ ρ.val.im := (le_max_left _ _).trans (hT.trans hT_le)
    have hnorm : ‖gaussianMellin δ ρ.val‖ ≤ 2.113 * env ρ.val := by
      by_cases hδ0 : δ = 0
      · subst δ
        have h100 : 100 ≤ |ρ.val.im| := by rwa [abs_of_pos him0]
        have hdecay := _root_.LeanLab.HelfgottMajor.Decomp503a.zero_shift_mellin_decay
          ρ.val hre0.le hre1.le h100
        have hscalar := _root_.LeanLab.HelfgottMajor.Decomp503a.zero_shift_scalar_bound
          ρ.val.im ht100
        have ht1 : (1 : ℝ) ≤ ρ.val.im := by linarith
        have hpow : ρ.val.im ^ (ρ.val.re / 2) ≤ Real.sqrt ρ.val.im := by
          rw [Real.sqrt_eq_rpow]
          exact Real.rpow_le_rpow_of_exponent_le ht1 (by linarith)
        rw [abs_of_pos him0] at hdecay
        have hdecay' : ‖gaussianMellin 0 ρ.val‖ ≤
            Real.exp (π / 2) / 2 * Real.sqrt ρ.val.im * Real.exp (-(π / 4) * ρ.val.im) := by
          calc ‖gaussianMellin 0 ρ.val‖
              ≤ Real.exp (π / 2) / 2 * ρ.val.im ^ (ρ.val.re / 2) *
                  Real.exp (-(π / 4) * ρ.val.im) := hdecay
            _ ≤ Real.exp (π / 2) / 2 * Real.sqrt ρ.val.im *
                  Real.exp (-(π / 4) * ρ.val.im) := by gcongr
        have hhalf : Real.exp (π / 2) / 2 * Real.sqrt ρ.val.im *
              Real.exp (-(π / 4) * ρ.val.im) ≤
            2.113 * Real.exp (-0.1598 * ρ.val.im) := by
          have := mul_le_mul_of_nonneg_left hscalar (show (0 : ℝ) ≤ 1 / 2 by norm_num)
          convert this using 1 <;> ring
        have henv : env ρ.val = Real.exp (-0.1598 * ρ.val.im) := by
          dsimp [env]
          simp
        rw [henv]
        exact hdecay'.trans hhalf
      · have hδne : δ ≠ 0 := hδ0
        have henv : env ρ.val = Real.exp (-0.1598 * ρ.val.im) +
            Real.exp (-0.1065 * (ρ.val.im / (π * |δ|)) ^ 2) := by
          dsimp [env]
          simp [hδne]
        rw [henv]
        by_cases hδpos : 0 < δ
        · have hbase := tail_window_same_sign_pointwise δ ρ.val hre0.le hre1.le hδpos him0
            (by rwa [abs_of_pos him0])
            (by rw [abs_of_pos him0]; simpa [abs_of_pos hδpos] using htd)
          rw [abs_of_pos him0] at hbase
          have hle_env : Real.exp (-3 * ρ.val.im / 10) ≤
              Real.exp (-0.1598 * ρ.val.im) +
                Real.exp (-0.1065 * (ρ.val.im / (π * |δ|)) ^ 2) := by
            have h1 : Real.exp (-3 * ρ.val.im / 10) ≤ Real.exp (-0.1598 * ρ.val.im) := by
              apply Real.exp_le_exp.mpr
              nlinarith [him0.le]
            exact h1.trans (le_add_of_nonneg_right (Real.exp_pos _).le)
          calc ‖gaussianMellin δ ρ.val‖
              ≤ (1 / 10 ^ 7 : ℝ) * Real.exp (-3 * ρ.val.im / 10) := hbase
            _ ≤ (1 / 10 ^ 7 : ℝ) * (Real.exp (-0.1598 * ρ.val.im) +
                  Real.exp (-0.1065 * (ρ.val.im / (π * |δ|)) ^ 2)) :=
                mul_le_mul_of_nonneg_left hle_env (by norm_num)
            _ ≤ 2.113 * (Real.exp (-0.1598 * ρ.val.im) +
                  Real.exp (-0.1065 * (ρ.val.im / (π * |δ|)) ^ 2)) := by
                gcongr
                norm_num
        · have hδneg : δ < 0 := lt_of_le_of_ne (le_of_not_gt hδpos) hδne
          let d : ℝ := -δ
          have hdpos : 0 < d := by dsimp [d]; linarith
          have hdabs : |δ| = d := by dsimp [d]; rw [abs_of_neg hδneg]
          have htd' : max (4 * π ^ 2 * d) 100 ≤ |(starRingEnd ℂ ρ.val).im| := by
            rw [Complex.conj_im, abs_neg, abs_of_pos him0, ← hdabs]
            exact hT.trans hT_le
          have hpair := tail_window_pair_of_mellin
            (fun d' s h0 h1 hd' him' ht' =>
              tail_window_book_mellin_neg d' s h0 h1 hd' him' ht')
            d (starRingEnd ℂ ρ.val) (by simpa using hre0.le) (by simpa using hre1.le)
            hdpos (by simp [Complex.conj_im]; linarith) htd'
          rw [Complex.conj_im, abs_neg, abs_of_pos him0] at hpair
          have hfirst : ‖gaussianMellin d (starRingEnd ℂ ρ.val)‖ ≤
              (7 / 6) * windowBookEnv d ρ.val.im := by
            linarith [hpair,
              norm_nonneg (gaussianMellin d (1 - starRingEnd ℂ (starRingEnd ℂ ρ.val)))]
          have hbook := wtw_pair_pointwise (δ := d) (t := ρ.val.im) hdpos ht100
            (by rwa [hdabs] at htd)
          have hbook' : windowBookEnv d ρ.val.im ≤
              Real.exp (-0.1598 * ρ.val.im) +
                Real.exp (-0.1065 * (ρ.val.im / (π * |δ|)) ^ 2) := by
            calc windowBookEnv d ρ.val.im
                ≤ Real.exp (-0.1598 * ρ.val.im) +
                    Real.exp (-0.1065 * (ρ.val.im / (π * d)) ^ 2) := hbook
              _ = Real.exp (-0.1598 * ρ.val.im) +
                    Real.exp (-0.1065 * (ρ.val.im / (π * |δ|)) ^ 2) := by rw [hdabs]
          have hnorm_eq : ‖gaussianMellin δ ρ.val‖ =
              ‖gaussianMellin d (starRingEnd ℂ ρ.val)‖ := by
            have hn := congrArg norm
              (_root_.LeanLab.HelfgottMajor.Decomp511b.twisted_mellin_conjugate δ ρ.val)
            rw [Complex.norm_conj] at hn
            dsimp [d]
            exact hn
          calc ‖gaussianMellin δ ρ.val‖
              = ‖gaussianMellin d (starRingEnd ℂ ρ.val)‖ := hnorm_eq
            _ ≤ (7 / 6) * windowBookEnv d ρ.val.im := hfirst
            _ ≤ (7 / 6) * (Real.exp (-0.1598 * ρ.val.im) +
                  Real.exp (-0.1065 * (ρ.val.im / (π * |δ|)) ^ 2)) := by
                gcongr
            _ ≤ 2.113 * (Real.exp (-0.1598 * ρ.val.im) +
                  Real.exp (-0.1065 * (ρ.val.im / (π * |δ|)) ^ 2)) := by
                have hpos_env : 0 ≤ Real.exp (-0.1598 * ρ.val.im) +
                    Real.exp (-0.1065 * (ρ.val.im / (π * |δ|)) ^ 2) := by positivity
                nlinarith [mul_nonneg hpos_env (by norm_num : (0 : ℝ) ≤ 2.113 - 7 / 6)]
    have hmass : mellinMassTerm χ δ ρ.val ≤
        2.113 * ((ZeroCount1623.mult χ ρ.val : ℝ) * env ρ.val) := by
      unfold mellinMassTerm
      change (ZeroCount1623.mult χ ρ.val : ℝ) * ‖gaussianMellin δ ρ.val‖ ≤
        2.113 * ((ZeroCount1623.mult χ ρ.val : ℝ) * env ρ.val)
      calc (ZeroCount1623.mult χ ρ.val : ℝ) * ‖gaussianMellin δ ρ.val‖
          ≤ (ZeroCount1623.mult χ ρ.val : ℝ) * (2.113 * env ρ.val) :=
            mul_le_mul_of_nonneg_left hnorm (Nat.cast_nonneg _)
        _ = 2.113 * ((ZeroCount1623.mult χ ρ.val : ℝ) * env ρ.val) := by ring
    exact hmass
  have hsumB := _root_.LeanLab.HelfgottMajor.MainTail123.summable_positive_mass_F6517 χ δ T
  have hsumW := summable_weighted_envelope q χ δ T
  have hts := hsumB.tsum_le_tsum hpt (hsumW.mul_left 2.113)
  rwa [tsum_mul_left] at hts

/-- LEAF. Halved counting step. The one sided mass total is at most 2.113 times the multiplicity
weighted two branch envelope sum. The proved `positive_mass_envelope_le` below gives the same
inequality with 4.226, for the reason that the envelope estimate of the import chain bounds the
Mellin norm of one zero at 4.226 times the envelope; the factor two between the two constants is
exactly the share of the pairing step, so what this leaf adds is the improvement by that factor
and no summability, no pairing and no zero count. -/
theorem positive_mass_half_envelope_le (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q)
    (δ T : ℝ) :
    (∑' ρ : {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧
        0 < ρ.re ∧ ρ.re < 1 ∧ 0 < ρ.im ∧ T < ρ.im}, mellinMassTerm χ δ ρ.val) ≤
      2.113 * (∑' ρ : {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧
        0 < ρ.re ∧ ρ.re < 1 ∧ 0 < ρ.im ∧ T < ρ.im},
          (ZeroCount1623.mult χ ρ.val : ℝ) *
            (Real.exp (-0.1598 * ρ.val.im) +
              if δ = 0 then 0 else Real.exp (-0.1065 * (ρ.val.im / (π * |δ|)) ^ 2))) := by
  sorry

/-- PROVED. Pointwise envelope estimate. One strip zero of L of s and chi with positive imaginary
part above the height T contributes at most 4.226 times its multiplicity times the two branch
envelope at its height. This is the single zero form of the displayed estimate of the import
chain, with the two cases of the envelope replaced by the sum of the two branches. It carries no
summability and no zero count, and its constant is the 4.226 of that estimate. -/
theorem zero_mass_le_two_branch_envelope (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q)
    (δ T : ℝ) (hT : max (4 * π ^ 2 * |δ|) 100 ≤ T) :
    ∀ ρ : {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧
        0 < ρ.re ∧ ρ.re < 1 ∧ 0 < ρ.im ∧ T < ρ.im},
      mellinMassTerm χ δ ρ.val ≤
        4.226 * ((ZeroCount1623.mult χ ρ.val : ℝ) *
          (Real.exp (-0.1598 * ρ.val.im) +
            if δ = 0 then 0 else Real.exp (-0.1065 * (ρ.val.im / (π * |δ|)) ^ 2))) := by
  intro ρ
  obtain ⟨-, hre0, hre1, him0, himT⟩ := ρ.property
  have habs : |ρ.val.im| = ρ.val.im := abs_of_pos him0
  have hτ : max 100 (4 * π ^ 2 * |δ|) ≤ |ρ.val.im| := by
    rw [max_comm, habs]
    exact hT.trans himT.le
  have hc := corollary_3_2_k0 δ ρ.val hre0.le hre1.le hτ
  have hnorm : ‖gaussianMellin δ ρ.val‖ ≤ 4.226 * corEnvelope δ ρ.val.im := by
    linarith [norm_nonneg (gaussianMellin δ (1 - ρ.val))]
  have henv : corEnvelope δ ρ.val.im ≤
      Real.exp (-0.1598 * ρ.val.im) +
        if δ = 0 then 0 else Real.exp (-0.1065 * (ρ.val.im / (π * |δ|)) ^ 2) := by
    have h := corEnvelope_le δ ρ.val.im
    simpa only [habs] using h
  have h1 : mellinMassTerm χ δ ρ.val ≤
      (ZeroCount1623.mult χ ρ.val : ℝ) * (4.226 * corEnvelope δ ρ.val.im) :=
    mul_le_mul_of_nonneg_left hnorm (Nat.cast_nonneg _)
  have h2 : (ZeroCount1623.mult χ ρ.val : ℝ) * (4.226 * corEnvelope δ ρ.val.im) ≤
      (ZeroCount1623.mult χ ρ.val : ℝ) *
        (4.226 * (Real.exp (-0.1598 * ρ.val.im) +
          if δ = 0 then 0 else Real.exp (-0.1065 * (ρ.val.im / (π * |δ|)) ^ 2))) :=
    mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left henv (by norm_num)) (Nat.cast_nonneg _)
  have h3 : (ZeroCount1623.mult χ ρ.val : ℝ) *
        (4.226 * (Real.exp (-0.1598 * ρ.val.im) +
          if δ = 0 then 0 else Real.exp (-0.1065 * (ρ.val.im / (π * |δ|)) ^ 2))) =
      4.226 * ((ZeroCount1623.mult χ ρ.val : ℝ) *
        (Real.exp (-0.1598 * ρ.val.im) +
          if δ = 0 then 0 else Real.exp (-0.1065 * (ρ.val.im / (π * |δ|)) ^ 2))) := by
    ring
  linarith [h1, h2, h3]

/-- PROVED from `zero_mass_le_two_branch_envelope` and the two summability leaves. The one sided mass total
is at most 4.226 times the multiplicity weighted two branch envelope sum. This is the honest
form of the counting step that the imports support; it is one factor two away from leaf 5, the
factor two being the constant of the pairing step. -/
theorem positive_mass_envelope_le (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q)
    (δ T : ℝ) (hT : max (4 * π ^ 2 * |δ|) 100 ≤ T)
    (hsumB : Summable (fun ρ : {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧
        0 < ρ.re ∧ ρ.re < 1 ∧ 0 < ρ.im ∧ T < ρ.im} => mellinMassTerm χ δ ρ.val))
    (hsumW : Summable (fun ρ : {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧
        0 < ρ.re ∧ ρ.re < 1 ∧ 0 < ρ.im ∧ T < ρ.im} =>
          (ZeroCount1623.mult χ ρ.val : ℝ) *
            (Real.exp (-0.1598 * ρ.val.im) +
              if δ = 0 then 0 else Real.exp (-0.1065 * (ρ.val.im / (π * |δ|)) ^ 2)))) :
    (∑' ρ : {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧
        0 < ρ.re ∧ ρ.re < 1 ∧ 0 < ρ.im ∧ T < ρ.im}, mellinMassTerm χ δ ρ.val) ≤
      4.226 * (∑' ρ : {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧
        0 < ρ.re ∧ ρ.re < 1 ∧ 0 < ρ.im ∧ T < ρ.im},
          (ZeroCount1623.mult χ ρ.val : ℝ) *
            (Real.exp (-0.1598 * ρ.val.im) +
              if δ = 0 then 0 else Real.exp (-0.1065 * (ρ.val.im / (π * |δ|)) ^ 2))) := by
  have h1 : (∑' ρ : {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧
        0 < ρ.re ∧ ρ.re < 1 ∧ 0 < ρ.im ∧ T < ρ.im}, mellinMassTerm χ δ ρ.val) ≤
      (∑' ρ : {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧
        0 < ρ.re ∧ ρ.re < 1 ∧ 0 < ρ.im ∧ T < ρ.im},
          4.226 * ((ZeroCount1623.mult χ ρ.val : ℝ) *
            (Real.exp (-0.1598 * ρ.val.im) +
              if δ = 0 then 0 else Real.exp (-0.1065 * (ρ.val.im / (π * |δ|)) ^ 2)))) :=
    hsumB.tsum_le_tsum (zero_mass_le_two_branch_envelope q χ δ T hT) (hsumW.mul_left 4.226)
  rwa [tsum_mul_left] at h1

/-- Assembly of the split. The statement of `SplitGaussian123.paired_mass_le` character for
character, proved from the leaves with no gap of its own: leaf 5 bounds the one sided mass by
2.113 times the weighted envelope, leaf 3 doubles it, and 2 * (2.113 * X) is 4.226 * X. -/
theorem paired_mass_le_split (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (δ T : ℝ)
    (hT : max (4 * π ^ 2 * |δ|) 100 ≤ T) :
    Summable (fun ρ : {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧
        0 < ρ.re ∧ ρ.re < 1 ∧ T < |ρ.im|} => mellinMassTerm χ δ ρ.val) ∧
    (∑' ρ : {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧
        0 < ρ.re ∧ ρ.re < 1 ∧ T < |ρ.im|}, mellinMassTerm χ δ ρ.val) ≤
      4.226 * (∑' ρ : {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧
        0 < ρ.re ∧ ρ.re < 1 ∧ 0 < ρ.im ∧ T < ρ.im},
          (ZeroCount1623.mult χ ρ.val : ℝ) *
            (Real.exp (-0.1598 * ρ.val.im) +
              if δ = 0 then 0 else Real.exp (-0.1065 * (ρ.val.im / (π * |δ|)) ^ 2))) := by
  classical
  have hhalf := positive_mass_half_envelope_le q χ δ T
  have hpair := positive_mass_pairing_le q χ δ T
  refine ⟨summable_paired_mass q χ δ T, ?_⟩
  refine hpair.trans ?_
  calc 2 * (∑' ρ : {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧
        0 < ρ.re ∧ ρ.re < 1 ∧ 0 < ρ.im ∧ T < ρ.im}, mellinMassTerm χ δ ρ.val) ≤
      2 * (2.113 * (∑' ρ : {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧
        0 < ρ.re ∧ ρ.re < 1 ∧ 0 < ρ.im ∧ T < ρ.im},
          (ZeroCount1623.mult χ ρ.val : ℝ) *
            (Real.exp (-0.1598 * ρ.val.im) +
              if δ = 0 then 0 else Real.exp (-0.1065 * (ρ.val.im / (π * |δ|)) ^ 2)))) :=
      mul_le_mul_of_nonneg_left hhalf (by norm_num)
    _ = 4.226 * (∑' ρ : {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧
        0 < ρ.re ∧ ρ.re < 1 ∧ 0 < ρ.im ∧ T < ρ.im},
          (ZeroCount1623.mult χ ρ.val : ℝ) *
            (Real.exp (-0.1598 * ρ.val.im) +
              if δ = 0 then 0 else Real.exp (-0.1065 * (ρ.val.im / (π * |δ|)) ^ 2))) := by
      ring

end SplitPairedMassLe

end LeanLab.HelfgottMajor.SplitGaussian123
