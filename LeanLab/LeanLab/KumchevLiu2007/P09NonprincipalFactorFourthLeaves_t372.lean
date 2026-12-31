import LeanLab.KumchevLiu2007.Recut893_SPLIT_SPLIT_leaf_block_square_semiprime_
import LeanLab.KumchevLiu2007.SPLIT_leaf_factor_fourth_moment_principal

/-!
Split leaves for `leaf_P09_nonprincipal_factor_fourth_moment_t369` in
`P09NonprincipalOneWidthLeaves_t369.lean`.
Decomposes the fourth moment of the twisted prime factor polynomial on the
enlarged middle band into the diagonal and off-diagonal decomposition, the
diagonal pair-count bound, the elementary small-exponent range `B < 1 / 10`,
and the off-diagonal oscillatory core for `1 / 10 ≤ B`.
AI wrote the Lean code. Goldbach is open.
-/

namespace LeanLab.KumchevLiu2007.BlockSplit628

open Filter MeasureTheory Set Task556a
open LeanLab.KumchevLiu2007.BlockSplit628.Recut893
open scoped BigOperators Topology
attribute [local instance] Classical.propDecidable

noncomputable section

/-- Pointwise fourth-moment expansion with the actual squared coefficient
norm on each equal-product pair. -/
theorem p09_factor_fourth_weighted_expansion_t959
    (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) (c : ℕ → ℂ) (t : ℝ) :
    (∑ x ∈ S ×ˢ S, ∑ y ∈ S ×ˢ S,
      if x.1 * x.2 = y.1 * y.2 then (0 : ℂ) else
        (c x.1 * c x.2) * star (c y.1 * c y.2) *
          LeanLab.PNTPort.LargeSieve.e (Real.log ((x.1 * x.2 : ℕ) : ℝ) * t) *
          star (LeanLab.PNTPort.LargeSieve.e (Real.log ((y.1 * y.2 : ℕ) : ℝ) * t))).re =
      ‖logPolynomial S c t‖ ^ 4 -
        ∑ x ∈ S ×ˢ S, ∑ y ∈ S ×ˢ S,
          if x.1 * x.2 = y.1 * y.2 then ‖c x.1 * c x.2‖ ^ 2 else 0 := by
  let Q := S ×ˢ S
  let coeff (x : ℕ × ℕ) := c x.1 * c x.2
  let phase (x : ℕ × ℕ) :=
    LeanLab.PNTPort.LargeSieve.e (Real.log ((x.1 * x.2 : ℕ) : ℝ) * t)
  let term (x : ℕ × ℕ) := coeff x * phase x
  let diagonal (x y : ℕ × ℕ) : ℝ :=
    if x.1 * x.2 = y.1 * y.2 then ‖coeff x‖ ^ 2 else 0
  let off (x y : ℕ × ℕ) :=
    if x.1 * x.2 = y.1 * y.2 then (0 : ℂ) else
      coeff x * star (coeff y) * phase x * star (phase y)
  have hsq : logPolynomial S c t ^ 2 = ∑ x ∈ Q, term x := by
    dsimp [logPolynomial, Q, term, coeff, phase]
    rw [sq, Finset.sum_mul_sum, Finset.sum_product]
    refine Finset.sum_congr rfl fun p hp => Finset.sum_congr rfl fun r hr => ?_
    have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast (hS p hp).pos.ne'
    have hr0 : (r : ℝ) ≠ 0 := by exact_mod_cast (hS r hr).pos.ne'
    rw [Nat.cast_mul, Real.log_mul hp0 hr0, add_mul, LeanLab.PNTPort.LargeSieve.e_add]
    ring
  have hnorm (z : ℂ) : ‖z‖ ^ 4 = (z ^ 2 * star (z ^ 2)).re := by
    rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq,
      norm_pow]
    ring
  have hphaseNorm (x : ℕ × ℕ) : ‖phase x‖ = 1 :=
    LeanLab.PNTPort.LargeSieve.norm_e _
  have hterm (x y : ℕ × ℕ) (hx : x ∈ Q) (hy : y ∈ Q) :
      (term x * star (term y)).re = diagonal x y + (off x y).re := by
    by_cases hxy : x.1 * x.2 = y.1 * y.2
    · obtain ⟨hx1, hx2⟩ := Finset.mem_product.mp hx
      obtain ⟨hy1, hy2⟩ := Finset.mem_product.mp hy
      have hcxy : coeff x = coeff y := by
        rcases prime_mul_eq_prime_mul_x4f9 (hS _ hx1) (hS _ hx2)
            (hS _ hy1) (hS _ hy2) hxy with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · simp only [coeff, h1, h2]
        · simp only [coeff, h1, h2]
          exact mul_comm _ _
      have hphase : phase x = phase y := by simp only [phase, hxy]
      have htermEq : term x = term y := by simp only [term, hcxy, hphase]
      rw [← htermEq]
      simp only [diagonal, off, hxy, ite_true, Complex.zero_re, add_zero,
        Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
      have hnormTerm : ‖term x‖ = ‖coeff x‖ := by
        change ‖coeff x * phase x‖ = ‖coeff x‖
        rw [norm_mul, hphaseNorm, mul_one]
      rw [hnormTerm]
    · simp only [diagonal, off, hxy, ite_false, zero_add]
      unfold term
      rw [star_mul]
      congr 1
      ring
  have hsum : ‖logPolynomial S c t‖ ^ 4 =
      (∑ x ∈ Q, ∑ y ∈ Q, diagonal x y) + (∑ x ∈ Q, ∑ y ∈ Q, off x y).re := by
    rw [hnorm, hsq, star_sum, Finset.sum_mul_sum]
    simp only [Complex.re_sum]
    rw [show (∑ x ∈ Q, ∑ y ∈ Q, (term x * star (term y)).re) =
      ∑ x ∈ Q, ∑ y ∈ Q, (diagonal x y + (off x y).re) from
        Finset.sum_congr rfl fun x hx => Finset.sum_congr rfl fun y hy => hterm x y hx hy]
    simp only [Finset.sum_add_distrib]
  change (∑ x ∈ Q, ∑ y ∈ Q, off x y).re =
    ‖logPolynomial S c t‖ ^ 4 - ∑ x ∈ Q, ∑ y ∈ Q, diagonal x y
  linarith only [hsum]

/-- LEAF. Class EASY. Step 1 of `leaf_P09_nonprincipal_factor_fourth_moment_t369`.
Diagonal and off-diagonal decomposition for the fourth moment of a prime
logarithmic polynomial: for any finite set `S` of primes, any coefficient
function `c` bounded in norm by one on `S`, and any real band endpoints `a`
and `b`, the integral of the fourth power of `logPolynomial S c t` over
`a ≤ |t| ≤ b` is at most the band integral of the diagonal pair count plus
the band integral of the real part of the off-diagonal double exponential sum. -/
theorem leaf_P09_factor_fourth_decompose_t372
    (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime)
    (c : ℕ → ℂ) (hc : ∀ p ∈ S, ‖c p‖ ≤ 1) (a b : ℝ) :
    (∫ t in {t : ℝ | a ≤ |t| ∧ |t| ≤ b}, ‖logPolynomial S c t‖ ^ 4) ≤
      (∫ t in {t : ℝ | a ≤ |t| ∧ |t| ≤ b},
        (∑ x ∈ S ×ˢ S, ∑ y ∈ S ×ˢ S,
          if x.1 * x.2 = y.1 * y.2 then (1 : ℝ) else 0)) +
      (∫ t in {t : ℝ | a ≤ |t| ∧ |t| ≤ b},
        (∑ x ∈ S ×ˢ S, ∑ y ∈ S ×ˢ S,
          if x.1 * x.2 = y.1 * y.2 then (0 : ℂ) else
            (c x.1 * c x.2) * star (c y.1 * c y.2) *
              LeanLab.PNTPort.LargeSieve.e (Real.log ((x.1 * x.2 : ℕ) : ℝ) * t) *
              star (LeanLab.PNTPort.LargeSieve.e (Real.log ((y.1 * y.2 : ℕ) : ℝ) * t))).re) := by
  let Q := S ×ˢ S
  let coeff (x : ℕ × ℕ) := c x.1 * c x.2
  let phase (x : ℕ × ℕ) (t : ℝ) :=
    LeanLab.PNTPort.LargeSieve.e (Real.log ((x.1 * x.2 : ℕ) : ℝ) * t)
  let off (x y : ℕ × ℕ) (t : ℝ) :=
    if x.1 * x.2 = y.1 * y.2 then (0 : ℂ) else
      coeff x * star (coeff y) * phase x t * star (phase y t)
  let d : ℝ → ℝ := fun _ => ∑ x ∈ Q, ∑ y ∈ Q,
    if x.1 * x.2 = y.1 * y.2 then 1 else 0
  let o (t : ℝ) : ℝ := (∑ x ∈ Q, ∑ y ∈ Q, off x y t).re
  have hpoint (t : ℝ) : ‖logPolynomial S c t‖ ^ 4 ≤ d t + o t := by
    have hexp : o t = ‖logPolynomial S c t‖ ^ 4 -
        ∑ x ∈ Q, ∑ y ∈ Q,
          if x.1 * x.2 = y.1 * y.2 then ‖coeff x‖ ^ 2 else 0 :=
      p09_factor_fourth_weighted_expansion_t959 S hS c t
    have hdiag : (∑ x ∈ Q, ∑ y ∈ Q,
        if x.1 * x.2 = y.1 * y.2 then ‖coeff x‖ ^ 2 else 0) ≤ d t := by
      refine Finset.sum_le_sum fun x hx => Finset.sum_le_sum fun y _ => ?_
      obtain ⟨hx1, hx2⟩ := Finset.mem_product.mp hx
      have hxnorm : ‖coeff x‖ ≤ 1 := by
        change ‖c x.1 * c x.2‖ ≤ 1
        rw [norm_mul]
        simpa only [one_mul] using mul_le_mul (hc _ hx1) (hc _ hx2) (norm_nonneg _) zero_le_one
      split_ifs
      · simpa only [one_pow] using pow_le_pow_left₀ (norm_nonneg (coeff x)) hxnorm 2
      · exact le_rfl
    linarith only [hexp, hdiag]
  let band : Set ℝ := {t | a ≤ |t| ∧ |t| ≤ b}
  have hmeas : MeasurableSet band := by dsimp [band]; measurability
  have hbox : band ⊆ Set.Icc (-b) b := fun _ ht => Set.mem_Icc.mpr (abs_le.mp ht.2)
  have hpolyCont : Continuous (logPolynomial S c) := by
    unfold logPolynomial
    refine continuous_finsetSum _ fun p _ => ?_
    unfold LeanLab.PNTPort.LargeSieve.e
    fun_prop
  have hoffCont (x y : ℕ × ℕ) : Continuous (off x y) := by
    by_cases hxy : x.1 * x.2 = y.1 * y.2
    · simpa only [off, hxy, ite_true] using
        (continuous_const : Continuous (fun _ : ℝ => (0 : ℂ)))
    · simp only [off, hxy, ite_false, coeff, phase, Complex.star_def]
      unfold LeanLab.PNTPort.LargeSieve.e
      fun_prop
  have hoCont : Continuous o := by
    exact Complex.continuous_re.comp
      (continuous_finsetSum _ fun x _ => continuous_finsetSum _ fun y _ => hoffCont x y)
  have hpI : IntegrableOn (fun t => ‖logPolynomial S c t‖ ^ 4) band :=
    ((hpolyCont.norm.pow _).integrableOn_Icc (a := -b) (b := b)).mono_set hbox
  have hdI : IntegrableOn d band := continuous_const.integrableOn_Icc.mono_set hbox
  have hoI : IntegrableOn o band := hoCont.integrableOn_Icc.mono_set hbox
  change (∫ t in band, ‖logPolynomial S c t‖ ^ 4) ≤
    (∫ t in band, d t) + (∫ t in band, o t)
  calc
    _ ≤ ∫ t in band, d t + o t :=
      setIntegral_mono_on hpI (hdI.add hoI) hmeas (fun t _ => hpoint t)
    _ = _ := integral_add hdI hoI

/-- LEAF. Class EASY. Step 2 of `leaf_P09_nonprincipal_factor_fourth_moment_t369`.
Diagonal band bound for the prime factor fourth moment: for positive B and
epsilon, the integral over the enlarged frequency band `P ^ 64 / 2 ≤ |t| ≤ 2 * T'`
of the diagonal count of ordered prime pairs in `factorSupport (Real.sqrt Y) z0`
with equal product is at most half of `Y * P ^ (-12 : ℤ)` for all sufficiently
large X. Unique prime factorization bounds the diagonal count by `2 * S.card ^ 2`,
the band measure is at most `4 * T'`, and `Y ^ (7 / 8) * P ^ 8` is eventually
dominated by `Y * P ^ (-12) / 2`. -/
theorem leaf_P09_factor_fourth_diagonal_t372 (B ε : ℝ)
    (hB : 0 < B) (hε : 0 < ε) :
    ∀ᶠ X : ℝ in atTop, let Y := windowY X ε
      let P := Real.log X ^ B
      let T' := highCutoff Y P * P ^ 2
      let S := factorSupport (Real.sqrt Y) (Task506b.z0 X B ε)
      (∫ t in {t : ℝ | P ^ (64 : ℕ) / 2 ≤ |t| ∧ |t| ≤ 2 * T'},
        (∑ x ∈ S ×ˢ S, ∑ y ∈ S ×ˢ S,
          if x.1 * x.2 = y.1 * y.2 then (1 : ℝ) else 0)) ≤
        Y * P ^ (-12 : ℤ) / 2 := by
  have hα : 0 < 7 / 12 + ε / 2 := by linarith
  have hpower : 0 < (7 / 12 + ε / 2) * (1 / 8) := by positivity
  have hgrowth := (isLittleO_log_rpow_rpow_atTop (128 * B) hpower).bound
    (by norm_num : (0 : ℝ) < 1)
  have hPevent : ∀ᶠ X : ℝ in atTop, 2 ≤ Real.log X ^ B :=
    ((tendsto_rpow_atTop hB).comp Real.tendsto_log_atTop).eventually_ge_atTop 2
  filter_upwards [leaf_principal_diagonal_integral (2 * B) ε (by linarith) hε,
    hgrowth, hPevent, eventually_ge_atTop (1 : ℝ),
    Real.tendsto_log_atTop.eventually_ge_atTop (1 : ℝ)] with X hprincipal hsmall hPeventX hX hL
  dsimp only
  let Y := windowY X ε
  let P := Real.log X ^ B
  let Q := Real.log X ^ (2 * B)
  let T := highCutoff Y P * P ^ 2
  let S := factorSupport (Real.sqrt Y) (Task506b.z0 X B ε)
  let S' := factorSupport (Real.sqrt Y) (Task506b.z0 X (2 * B) ε)
  let diag (F : Finset ℕ) : ℝ :=
    ∑ x ∈ F ×ˢ F, ∑ y ∈ F ×ˢ F, if x.1 * x.2 = y.1 * y.2 then 1 else 0
  let band (p : ℝ) : Set ℝ := {t : ℝ | p ^ (64 : ℕ) / 2 ≤ |t| ∧ |t| ≤ 2 * T}
  have hXpos : 0 < X := by linarith
  have hL0 : 0 ≤ Real.log X := by linarith
  have hYpos : 0 < Y := Real.rpow_pos_of_pos hXpos _
  have hY1 : 1 ≤ Y := Real.one_le_rpow hX hα.le
  have hP2 : 2 ≤ P := hPeventX
  have hP1 : 1 ≤ P := by linarith
  have hPpos : 0 < P := by linarith
  have hQ : Q = P ^ 2 := by
    dsimp [Q, P]
    rw [show 2 * B = B * (2 : ℕ) by ring, Real.rpow_mul_natCast hL0]
  have hQpos : 0 < Q := hQ.symm ▸ sq_pos_of_pos hPpos
  have hQt : highCutoff Y Q = T := by
    rw [hQ]
    unfold T highCutoff
    ring
  have hTpos : 0 < T := by
    rw [← hQt]
    unfold highCutoff
    positivity
  have hTpow : T = Y ^ (3 / 8 : ℝ) * Q ^ 2 := by
    rw [← hQt]
    unfold highCutoff
    rw [Real.sqrt_eq_rpow, div_eq_mul_inv, ← Real.rpow_neg hYpos.le,
      mul_right_comm (Y ^ (1 / 2 : ℝ)) (Q ^ 2) (Y ^ (-(1 / 8 : ℝ))),
      ← Real.rpow_add hYpos, show (1 / 2 : ℝ) + -(1 / 8) = 3 / 8 by norm_num]
  have hQ64 : Q ^ (64 : ℕ) ≤ Y ^ (1 / 8 : ℝ) := by
    have hcompare := hsmall
    rw [Real.norm_of_nonneg (Real.rpow_nonneg hL0 _),
      Real.norm_of_nonneg (Real.rpow_nonneg hXpos.le _), one_mul] at hcompare
    have hlog : Q ^ (64 : ℕ) = Real.log X ^ (128 * B : ℝ) := by
      dsimp [Q]
      rw [← Real.rpow_mul_natCast hL0, show 2 * B * (64 : ℕ) = 128 * B by ring]
    have hy : Y ^ (1 / 8 : ℝ) = X ^ ((7 / 12 + ε / 2) * (1 / 8)) := by
      dsimp [Y, windowY]
      rw [Real.rpow_mul hXpos.le]
    rw [hlog, hy]
    exact hcompare
  have hQ1 : 1 ≤ Q := hQ.symm ▸ one_le_pow₀ hP1
  have hleft : Q ^ (64 : ℕ) / 2 ≤ T := calc
    _ ≤ Q ^ (64 : ℕ) := by linarith [pow_nonneg hQpos.le 64]
    _ ≤ Y ^ (1 / 8 : ℝ) := hQ64
    _ ≤ Y ^ (3 / 8 : ℝ) := Real.rpow_le_rpow_of_exponent_le hY1 (by norm_num)
    _ ≤ T := by
      rw [hTpow]
      exact le_mul_of_one_le_right (by positivity) (one_le_pow₀ hQ1)
  have hzpos : 0 < Task506b.z0 X (2 * B) ε := by
    change 0 < Y ^ (1 / 4 : ℝ) * Q ^ (-2 : ℤ)
    positivity
  have hz : Task506b.z0 X (2 * B) ε ≤ Task506b.z0 X B ε := by
    change Y ^ (1 / 4 : ℝ) * Q ^ (-2 : ℤ) ≤ Y ^ (1 / 4 : ℝ) * P ^ (-2 : ℤ)
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    simp only [zpow_neg, zpow_ofNat]
    have hPQ : P ≤ Q := by
      rw [hQ]
      simpa only [pow_one] using (pow_le_pow_right₀ hP1 (show (1 : ℕ) ≤ 2 by norm_num))
    exact inv_anti₀ (by positivity) (pow_le_pow_left₀ hPpos.le hPQ 2)
  have hupper := div_le_div_of_nonneg_left (Real.sqrt_nonneg Y) hzpos hz
  have hsub : S ⊆ S' := by
    intro p hp
    obtain ⟨hrange, hprime, hzlower, hzupper⟩ := Finset.mem_filter.mp hp
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr
      ((Finset.mem_range.mp hrange).trans_le (Nat.succ_le_succ (Nat.floor_mono hupper))),
      hprime, hz.trans hzlower, hzupper.trans hupper⟩
  have hpairs : S ×ˢ S ⊆ S' ×ˢ S' := by
    intro x hx
    obtain ⟨h1, h2⟩ := Finset.mem_product.mp hx
    exact Finset.mem_product.mpr ⟨hsub h1, hsub h2⟩
  have hnonneg (F : Finset ℕ) : 0 ≤ diag F := by
    unfold diag
    refine Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ => ?_
    split_ifs <;> norm_num
  have hcount : diag S ≤ diag S' := by
    unfold diag
    refine (Finset.sum_le_sum (fun x _ => ?_)).trans
      (Finset.sum_le_sum_of_subset_of_nonneg hpairs (fun x _ _ => ?_))
    · exact Finset.sum_le_sum_of_subset_of_nonneg hpairs (fun _ _ _ => by split_ifs <;> norm_num)
    · exact Finset.sum_nonneg fun y _ => by split_ifs <;> norm_num
  have hbox (p : ℝ) : band p ⊆ Set.Icc (-(2 * T)) (2 * T) :=
    fun _ ht => Set.mem_Icc.mpr (abs_le.mp ht.2)
  have hslice : Set.Icc T (2 * T) ⊆ band Q := by
    intro t ht
    have ht0 : 0 ≤ t := hTpos.le.trans ht.1
    change Q ^ (64 : ℕ) / 2 ≤ |t| ∧ |t| ≤ 2 * T
    rw [abs_of_nonneg ht0]
    exact ⟨hleft.trans ht.1, ht.2⟩
  have hvol : (∫ t in Set.Icc T (2 * T), diag S') = diag S' * T := by
    rw [setIntegral_const, smul_eq_mul, Real.volume_real_Icc_of_le (by linarith : T ≤ 2 * T)]
    ring
  have hsliceI : (∫ t in Set.Icc T (2 * T), diag S') ≤ ∫ t in band Q, diag S' := by
    have hInt : IntegrableOn (fun _ : ℝ => diag S') (band Q) :=
      continuous_const.integrableOn_Icc.mono_set (hbox Q)
    exact setIntegral_mono_set hInt (Eventually.of_forall fun _ => hnonneg S')
      (Eventually.of_forall fun _ ht => hslice ht)
  have hwide : (∫ t in band P, diag S) ≤ diag S * (4 * T) := calc
    _ ≤ ∫ t in Set.Icc (-(2 * T)) (2 * T), diag S :=
      setIntegral_mono_set continuous_const.integrableOn_Icc
        (Eventually.of_forall fun _ => hnonneg S) (Eventually.of_forall fun _ ht => hbox P ht)
    _ = _ := by
      rw [setIntegral_const, smul_eq_mul,
        Real.volume_real_Icc_of_le (by linarith : -(2 * T) ≤ 2 * T)]
      ring
  change (∫ t in {t : ℝ | Q ^ (64 : ℕ) / 2 ≤ |t| ∧ |t| ≤ 2 * highCutoff Y Q},
      diag S') ≤ Y * Q ^ (-12 : ℤ) / 2 at hprincipal
  rw [hQt] at hprincipal
  have hfour : (4 : ℝ) ≤ P ^ (12 : ℕ) := calc
    _ = (2 : ℝ) ^ 2 := by norm_num
    _ ≤ P ^ 2 := pow_le_pow_left₀ (by norm_num) hP2 2
    _ ≤ _ := pow_le_pow_right₀ hP1 (by norm_num)
  have hbudget : 4 * (Y * Q ^ (-12 : ℤ) / 2) ≤ Y * P ^ (-12 : ℤ) / 2 := by
    rw [hQ]
    simp only [zpow_neg, zpow_ofNat]
    rw [show (P ^ 2) ^ (12 : ℕ) = (P ^ (12 : ℕ)) ^ 2 by ring]
    have hpow : 0 < P ^ (12 : ℕ) := by positivity
    have hinv : 4 * ((P ^ (12 : ℕ)) ^ 2)⁻¹ ≤ (P ^ (12 : ℕ))⁻¹ := by
      rw [← div_eq_mul_inv, ← one_div, div_le_div_iff₀ (by positivity) hpow]
      simpa only [one_mul, pow_two] using mul_le_mul_of_nonneg_right hfour hpow.le
    calc
      _ = (Y / 2) * (4 * ((P ^ (12 : ℕ)) ^ 2)⁻¹) := by ring
      _ ≤ (Y / 2) * (P ^ (12 : ℕ))⁻¹ := mul_le_mul_of_nonneg_left hinv (by positivity)
      _ = _ := by ring
  change (∫ t in band P, diag S) ≤ Y * P ^ (-12 : ℤ) / 2
  calc
    _ ≤ diag S * (4 * T) := hwide
    _ ≤ diag S' * (4 * T) := mul_le_mul_of_nonneg_right hcount (by positivity)
    _ = 4 * (∫ t in Set.Icc T (2 * T), diag S') := by rw [hvol]; ring
    _ ≤ 4 * (∫ t in band Q, diag S') := mul_le_mul_of_nonneg_left hsliceI (by norm_num)
    _ ≤ 4 * (Y * Q ^ (-12 : ℤ) / 2) := mul_le_mul_of_nonneg_left hprincipal (by norm_num)
    _ ≤ _ := hbudget

/-- LEAF. Class MEDIUM. Step 3 of `leaf_P09_nonprincipal_factor_fourth_moment_t369`.
Small-exponent fourth moment on the enlarged middle band: for `0 < B < 1 / 10`
and positive `ε`, the Chebyshev prime count and the Montgomery-Vaughan mean
value theorem applied to the square of the prime factor polynomial bound the
fourth moment over `P ^ 64 / 2 ≤ |t| ≤ 2 * T'` by `Y * P ^ (-12 : ℤ)` for all
sufficiently large X and every primitive Dirichlet character of modulus `q ≥ 2`
up to `P`. -/
theorem leaf_P09_factor_fourth_small_B_t372 (B ε : ℝ)
    (hB : 0 < B) (hB' : B < 1 / 10) (hε : 0 < ε) :
    ∀ᶠ X : ℝ in atTop, let Y := windowY X ε
      let P := Real.log X ^ B
      let T' := highCutoff Y P * P ^ 2
      ∀ (q : ℕ), 2 ≤ q → (q : ℝ) ≤ P →
        ∀ χ : DirichletCharacter ℂ q, χ.IsPrimitive →
          (∫ t in {t : ℝ | P ^ (64 : ℕ) / 2 ≤ |t| ∧ |t| ≤ 2 * T'},
            ‖logPolynomial (factorSupport (Real.sqrt Y) (Task506b.z0 X B ε))
              (fun p => χ p) t‖ ^ 4) ≤ Y * P ^ (-12 : ℤ) := by
  sorry

/-- At and above the small-exponent threshold, the elementary
fourth-moment budget exceeds the required logarithm bound. -/
theorem p09_fourth_mean_value_budget_lt_t959
    (L B C : ℝ) (hL : 1 ≤ L) (hB : 1 / 10 ≤ B) (hC : 1 < C) :
    L ^ (2 : ℕ) < C * (L ^ B) ^ (20 : ℕ) := by
  have hLpos : 0 < L := by linarith
  rw [← Real.rpow_mul_natCast hLpos.le]
  have hpow : L ^ (2 : ℕ) ≤ L ^ (B * (20 : ℕ)) := by
    rw [← Real.rpow_two]
    apply Real.rpow_le_rpow_of_exponent_le hL
    push_cast
    linarith
  have hstrict : L ^ (2 : ℕ) < C * L ^ (2 : ℕ) := by
    nlinarith only [mul_pos (sub_pos.mpr hC) (sq_pos_of_pos hLpos)]
  exact hstrict.trans_le (mul_le_mul_of_nonneg_left hpow (by linarith))

/-- LEAF. Class MEDIUM. Step 4 of `leaf_P09_nonprincipal_factor_fourth_moment_t369`.
Off-diagonal oscillatory fourth-moment bound for `1 / 10 ≤ B`: for positive `ε`
at most `7 / 18`, every conductor `q` from `2` to `P`, and every primitive
Dirichlet character `χ` modulo `q`, the band integral over
`P ^ 64 / 2 ≤ |t| ≤ 2 * T'` of the real part of the off-diagonal double
exponential sum for `factorSupport (Real.sqrt Y) (Task506b.z0 X B ε)` is at
most `Y * P ^ (-12 : ℤ) / 2` for all sufficiently large X. -/
theorem leaf_P09_factor_fourth_offdiag_t372 (B ε : ℝ)
    (hB : 1 / 10 ≤ B) (hε : 0 < ε) (hε' : ε ≤ 7 / 18) :
    ∀ᶠ X : ℝ in atTop, let Y := windowY X ε
      let P := Real.log X ^ B
      let T' := highCutoff Y P * P ^ 2
      let S := factorSupport (Real.sqrt Y) (Task506b.z0 X B ε)
      ∀ (q : ℕ), 2 ≤ q → (q : ℝ) ≤ P →
        ∀ χ : DirichletCharacter ℂ q, χ.IsPrimitive →
          (∫ t in {t : ℝ | P ^ (64 : ℕ) / 2 ≤ |t| ∧ |t| ≤ 2 * T'},
            (∑ x ∈ S ×ˢ S, ∑ y ∈ S ×ˢ S,
              if x.1 * x.2 = y.1 * y.2 then (0 : ℂ) else
                (χ x.1 * χ x.2) * star (χ y.1 * χ y.2) *
                  LeanLab.PNTPort.LargeSieve.e (Real.log ((x.1 * x.2 : ℕ) : ℝ) * t) *
                  star (LeanLab.PNTPort.LargeSieve.e (Real.log ((y.1 * y.2 : ℕ) : ℝ) * t))).re) ≤
            Y * P ^ (-12 : ℤ) / 2 := by
  sorry

end

end LeanLab.KumchevLiu2007.BlockSplit628
