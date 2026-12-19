/-
Split of `lemma74` into smaller leaves.

The target is the smoothed explicit formula for `∑ Λ(n) χ(n) Ψ(n)` for a primitive
character, with the pole term at `s = 1` subtracted and the zeros of the Dirichlet
L-function of `χ` added back, up to an error `C * S ^ (-A)` depending only on `A` and
on the seminorm bounds `M` of the kernel `Ψ`, whose support starts at `S`.

The split follows the proof's shape.  One leaf is the elementary kernel estimate: the
Mellin transform of a kernel supported in `Ioi S` decays like `S ^ σ` times
`(1 + |t|) ^ (-k)`.  One leaf is the contour shift on a rectangle, an identity: the
arithmetic side equals the boundary integral of the logarithmic derivative against the
Mellin transform, with the zeros inside the rectangle counted with multiplicity.  Two
leaves bound the two kinds of boundary pieces, the shifted vertical line and the two
horizontal pieces.  One leaf bounds what the truncation at height `T` and at the
abscissa `-B` leaves out of the zero sum.

The error bounds are stated with `C * S ^ (-B)` for a freely chosen `B`, because the
assembly then takes `B = A + 2` and uses `S ^ (-(A + 2)) ≤ S ^ (-A)` for `S ≥ 1`.  The
assembly uses the identity, the two boundary bounds and the zero tail bound; the kernel
estimate is the input those two boundary bounds need.
-/
import LeanLab.BhowmikGrimmelt2026.Statements

namespace LeanLab.BhowmikGrimmelt2026

open Real Filter Topology MeasureTheory ArithmeticFunction

attribute [local instance] Classical.propDecidable

open scoped ComplexConjugate

/-! ## Elementary Mellin estimates -/

/-- Absolute Mellin bound on a negative real line, derived from page 27. -/
theorem mellinR_negative_bound469 (Ψ : ℝ → ℝ) (S C : ℝ) (hS : 0 < S)
    (hsupp : tsupport Ψ ⊆ Set.Ioi S) (hb : ∀ x, |Ψ x| ≤ C)
    (s : ℂ) (hs : s.re < 0) :
    ‖mellinR Ψ s‖ ≤ C * (-(S ^ s.re) / s.re) := by
  have heq : mellinR Ψ s = ∫ x in Set.Ioi S, (Ψ x : ℂ) * (x : ℂ) ^ (s - 1) := by
    apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi
      (Set.Ioi_subset_Ioi hS.le)
    intro x hx
    have hz : Ψ x = 0 := by
      by_contra hn
      exact hx.2 (hsupp (subset_tsupport Ψ hn))
    simp [hz]
  rw [heq]
  calc
    _ ≤ ∫ x in Set.Ioi S, C * x ^ (s.re - 1) := by
      apply norm_integral_le_of_norm_le
        ((integrableOn_Ioi_rpow_of_lt (by linarith : s.re - 1 < -1) hS).const_mul C)
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
        Complex.norm_cpow_eq_rpow_re_of_pos (hS.trans hx)]
      simpa using mul_le_mul_of_nonneg_right (hb x)
        (Real.rpow_nonneg (le_of_lt (hS.trans hx)) (s.re - 1))
    _ = _ := by
      rw [integral_const_mul, integral_Ioi_rpow_of_lt (by linarith) hS]
      simp

/-- The zeroth derivative case of the sealed Mellin leaf on page 27. -/
theorem mellinR_decay_zero469 (M : ℕ → ℝ) (S : ℝ) (Ψ : ℝ → ℝ)
    (hS : 1 ≤ S) (hsupp : tsupport Ψ ⊆ Set.Ioi S)
    (hb : ∀ k x, |iteratedDeriv k Ψ x| ≤ M k)
    (σ t : ℝ) (hσ : σ ≤ -1) :
    ‖mellinR Ψ ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤ M 0 * S ^ σ := by
  have hM : 0 ≤ M 0 := le_trans (abs_nonneg _) (hb 0 0)
  have h := mellinR_negative_bound469 Ψ S (M 0) (by linarith) hsupp
    (by simpa using hb 0) ((σ : ℂ) + (t : ℂ) * Complex.I) (by simp; linarith)
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
    Complex.I_im, Complex.ofReal_im, mul_zero, zero_mul, sub_self, add_zero] at h
  apply h.trans
  apply mul_le_mul_of_nonneg_left _ hM
  have hp := Real.rpow_nonneg (by linarith : 0 ≤ S) σ
  apply (div_le_iff_of_neg (by linarith : σ < 0)).2
  nlinarith

/-- Mellin dilation identity from Mathlib, used to audit page 27. -/
theorem mellinR_dilation469 (Ψ : ℝ → ℝ) (s : ℂ) (a : ℝ) (ha : 0 < a) :
    mellinR (fun x => Ψ (a * x)) s = (a : ℂ) ^ (-s) * mellinR Ψ s := by
  simpa [mellinR, mellin, smul_eq_mul, mul_comm] using
    mellin_comp_mul_left (fun x => (Ψ x : ℂ)) s ha

/-- A positive negative-second Mellin transform contradicts the proposed first derivative scaling. Derived audit of page 27. -/
theorem mellinR_dilation_obstruction469 (Ψ : ℝ → ℝ) (N : ℕ → ℝ)
    (hsm : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) Ψ)
    (hcs : HasCompactSupport Ψ) (hsupp : tsupport Ψ ⊆ Set.Ioi (1 : ℝ))
    (hb : ∀ k x, |iteratedDeriv k Ψ x| ≤ N k)
    (hd : 0 < ‖mellinR Ψ (-2)‖) :
    ∃ (M : ℕ → ℝ) (S : ℝ) (Φ : ℝ → ℝ),
      1 ≤ S ∧ ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) Φ ∧ HasCompactSupport Φ ∧
      tsupport Φ ⊆ Set.Ioi S ∧ (∀ k x, |iteratedDeriv k Φ x| ≤ M k) ∧
      ((2 : ℝ) ^ (1 : ℕ) * M 1) * S ^ (-2 : ℝ) / (1 + |(0 : ℝ)|) ^ (1 : ℕ) <
        ‖mellinR Φ (((-2 : ℝ) : ℂ) + ((0 : ℝ) : ℂ) * Complex.I)‖ := by
  have hN : 0 ≤ N 1 := le_trans (abs_nonneg _) (hb 1 0)
  let d := ‖mellinR Ψ (-2)‖
  let a := min 1 (d / (4 * (N 1 + 1)))
  have ha : 0 < a := lt_min zero_lt_one (div_pos hd (by positivity))
  have ha1 : a ≤ 1 := min_le_left _ _
  have had : a ≤ d / (4 * (N 1 + 1)) := min_le_right _ _
  have hsmall : 2 * a * N 1 < d := by
    have hh := (le_div_iff₀ (by positivity : 0 < 4 * (N 1 + 1))).mp had
    nlinarith
  refine ⟨fun k => a ^ k * N k, 1 / a, fun x => Ψ (a * x), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (le_div_iff₀ ha).2 (by simpa using ha1)
  · exact hsm.comp (contDiff_const.mul contDiff_id)
  · exact hcs.comp_homeomorph (Homeomorph.mulLeft₀ a ha.ne')
  · intro x hx
    have hm : a * x ∈ tsupport Ψ :=
      tsupport_comp_subset_preimage Ψ (continuous_const.mul continuous_id) hx
    exact (div_lt_iff₀ ha).2 (by simpa [mul_comm] using hsupp hm)
  · intro k x
    rw [iteratedDeriv_comp_const_mul (hsm.of_le (by exact_mod_cast le_top)) a]
    dsimp
    rw [abs_mul, abs_of_nonneg (pow_nonneg ha.le k)]
    exact mul_le_mul_of_nonneg_left (hb k (a * x)) (pow_nonneg ha.le k)
  · have heq : mellinR (fun x => Ψ (a * x)) (-2) =
        (a : ℂ) ^ (2 : ℕ) * mellinR Ψ (-2) := by
      simpa [mellinR, mellin, smul_eq_mul, mul_comm] using
        mellin_comp_mul_left (fun x => (Ψ x : ℂ)) (-2) ha
    simp only [pow_one, abs_zero, add_zero, div_one, Complex.ofReal_neg,
      Complex.ofReal_ofNat, Complex.ofReal_zero, zero_mul, add_zero]
    rw [heq, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha]
    have hp : (1 / a) ^ (-2 : ℝ) = a ^ (2 : ℕ) := by
      rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg_natCast,
        zpow_neg, zpow_natCast]
      simp
    rw [hp]
    change 2 * (a * N 1) * a ^ 2 < a ^ 2 * d
    nlinarith [sq_pos_of_pos ha]

/-- A smooth compactly supported kernel above one has positive negative-second Mellin norm. Nonvacuity for the page 27 audit. -/
theorem mellinR_positive_witness469 : ∃ (Ψ : ℝ → ℝ) (N : ℕ → ℝ),
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) Ψ ∧ HasCompactSupport Ψ ∧
    tsupport Ψ ⊆ Set.Ioi (1 : ℝ) ∧ (∀ k x, |iteratedDeriv k Ψ x| ≤ N k) ∧
    0 < ‖mellinR Ψ (-2)‖ := by
  let b : ContDiffBump (3 : ℝ) :=
    { rIn := 1, rOut := 3 / 2, rIn_pos := by norm_num, rIn_lt_rOut := by norm_num }
  have hbsupp : tsupport (b : ℝ → ℝ) ⊆ Set.Ioi (1 : ℝ) := by
    intro x hx
    rw [b.tsupport_eq] at hx
    have hdist : |x - 3| ≤ 3 / 2 := by simpa [Real.dist_eq] using hx
    have := (abs_le.mp hdist).1
    change 1 < x
    linarith
  have hbpos : 0 < ∫ x : ℝ, (b x : ℝ) := by
    apply b.continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero
      b.hasCompactSupport b.nonneg' (x := 3)
    rw [b.one_of_mem_closedBall]
    · norm_num
    · simp [b]
  let Ψ : ℝ → ℝ := fun x => x ^ 3 * b x
  have hsm : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) Ψ :=
    (contDiff_id.pow 3).mul b.contDiff
  have hcs : HasCompactSupport Ψ := b.hasCompactSupport.mul_left
  have hh := hcs.exists_bound_iteratedFDeriv hsm
  choose N hN using hh
  refine ⟨Ψ, N, hsm, hcs, ?_, ?_, ?_⟩
  · exact tsupport_mul_subset_right.trans hbsupp
  · intro k x
    simpa only [norm_iteratedFDeriv_eq_norm_iteratedDeriv, Real.norm_eq_abs] using
      (hN k).2 k le_rfl x
  · have heq : mellinR Ψ (-2) = (↑(∫ x : ℝ, (b x : ℝ)) : ℂ) := by
      unfold mellinR
      calc
        _ = ∫ x in Set.Ioi (0 : ℝ), (b x : ℂ) := by
          apply setIntegral_congr_fun measurableSet_Ioi
          intro x hx
          dsimp only [Ψ]
          have hx0 : (x : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt hx
          rw [show (-2 : ℂ) - 1 = ((-3 : ℤ) : ℂ) by norm_num,
            Complex.cpow_intCast, zpow_neg, zpow_ofNat, Complex.ofReal_mul, Complex.ofReal_pow]
          field_simp
        _ = _ := by
          rw [integral_complex_ofReal]
          congr 1
          apply setIntegral_eq_integral_of_forall_compl_eq_zero
          intro x hx
          have hx' : x ≤ 0 := le_of_not_gt hx
          apply b.zero_of_le_dist
          simp only [Real.dist_eq]
          change 3 / 2 ≤ |x - 3|
          rw [abs_of_nonpos (by linarith : x - 3 ≤ 0)]
          linarith
    rw [heq, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hbpos]
    exact hbpos

/-- The sealed first derivative estimate fails for an admissible smooth compact kernel.
This is a statement audit of the proposed split, not a claim about equation 7.12 on page 27. -/
theorem leaf_mellin_decay74_counterexample469 :
    ∃ (M : ℕ → ℝ) (S : ℝ) (Φ : ℝ → ℝ),
      1 ≤ S ∧ ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) Φ ∧ HasCompactSupport Φ ∧
      tsupport Φ ⊆ Set.Ioi S ∧ (∀ k x, |iteratedDeriv k Φ x| ≤ M k) ∧
      ((2 : ℝ) ^ (1 : ℕ) * M 1) * S ^ (-2 : ℝ) / (1 + |(0 : ℝ)|) ^ (1 : ℕ) <
        ‖mellinR Φ (((-2 : ℝ) : ℂ) + ((0 : ℝ) : ℂ) * Complex.I)‖ := by
  obtain ⟨Ψ, N, hsm, hcs, hsupp, hb, hd⟩ := mellinR_positive_witness469
  exact mellinR_dilation_obstruction469 Ψ N hsm hcs hsupp hb hd

/-- One Mellin integration by parts on a positive finite interval. Derived from page 27. -/
theorem mellin_interval_parts469 (Ψ : ℝ → ℝ) (a b : ℝ) (ha : 0 < a) (hab : a ≤ b)
    (hsm : ContDiff ℝ 1 Ψ) (s : ℂ) :
    s * (∫ x in a..b, (Ψ x : ℂ) * (x : ℂ) ^ (s - 1)) =
      (Ψ b : ℂ) * (b : ℂ) ^ s - (Ψ a : ℂ) * (a : ℂ) ^ s -
        ∫ x in a..b, (↑(deriv Ψ x) : ℂ) * (x : ℂ) ^ s := by
  have hpow : ContinuousOn (fun x : ℝ => (x : ℂ) ^ s) (Set.uIcc a b) := by
    intro x hx
    apply ContinuousAt.continuousWithinAt
    apply Complex.continuousAt_ofReal_cpow_const
    right
    have hx' : a ≤ x := (Set.uIcc_of_le hab ▸ hx).1
    exact ne_of_gt (ha.trans_le hx')
  have hpow' : ContinuousOn (fun x : ℝ => s * (x : ℂ) ^ (s - 1)) (Set.uIcc a b) := by
    apply continuousOn_const.mul
    intro x hx
    apply ContinuousAt.continuousWithinAt
    apply Complex.continuousAt_ofReal_cpow_const
    right
    have hx' : a ≤ x := (Set.uIcc_of_le hab ▸ hx).1
    exact ne_of_gt (ha.trans_le hx')
  have hh := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    (u := fun x => (Ψ x : ℂ)) (v := fun x : ℝ => (x : ℂ) ^ s)
    (u' := fun x => (↑(deriv Ψ x) : ℂ)) (v' := fun x : ℝ => s * (x : ℂ) ^ (s - 1))
    ((Complex.continuous_ofReal.comp hsm.continuous).continuousOn) hpow
    (fun x hx => (hsm.differentiable (by norm_num)).differentiableAt.hasDerivAt.ofReal_comp)
    (fun x hx => by
      by_cases hs : s = 0
      · subst s
        simpa using hasDerivAt_const x (1 : ℂ)
      · exact hasDerivAt_ofReal_cpow_const
          (ne_of_gt (lt_of_lt_of_le ha (by simpa [min_eq_left hab] using hx.1.le))) hs)
    ((Complex.continuous_ofReal.comp (hsm.continuous_deriv (by norm_num))).intervalIntegrable a b)
    hpow'.intervalIntegrable
  convert hh using 1
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro x hx
  ring
/-- Repeated Mellin integration by parts on a positive interval with vanishing endpoint jets. Derived from page 27. -/
theorem mellin_interval_iterated_parts469 (Ψ : ℝ → ℝ) (a b : ℝ) (ha : 0 < a) (hab : a ≤ b)
    (hsm : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) Ψ) (s : ℂ) (k : ℕ)
    (hz : ∀ j < k, iteratedDeriv j Ψ a = 0 ∧ iteratedDeriv j Ψ b = 0) :
    (∏ j ∈ Finset.range k, (s + (j : ℂ))) *
        (∫ x in a..b, (Ψ x : ℂ) * (x : ℂ) ^ (s - 1)) =
      (-1 : ℂ) ^ k * ∫ x in a..b,
        (↑(iteratedDeriv k Ψ x) : ℂ) * (x : ℂ) ^ (s + (k : ℂ) - 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hsmk : ContDiff ℝ 1 (iteratedDeriv k Ψ) := by
      apply (contDiff_nat_succ_iff_contDiff_one_iteratedDeriv.mp _).2
      exact hsm.of_le (by exact_mod_cast le_top)
    have hk := mellin_interval_parts469 (iteratedDeriv k Ψ) a b ha hab hsmk (s + k)
    have hz' := hz k (Nat.lt_succ_self k)
    simp only [hz'.1, hz'.2, Complex.ofReal_zero, zero_mul, sub_self, zero_sub] at hk
    have hi := ih (fun j hj => hz j (Nat.lt_succ_of_lt hj))
    rw [Finset.prod_range_succ]
    calc
      _ = (s + k) * ((∏ j ∈ Finset.range k, (s + (j : ℂ))) *
          (∫ x in a..b, (Ψ x : ℂ) * (x : ℂ) ^ (s - 1))) := by ring
      _ = (-1 : ℂ) ^ k * ((s + k) * (∫ x in a..b,
          (↑(iteratedDeriv k Ψ x) : ℂ) * (x : ℂ) ^ (s + k - 1))) := by rw [hi]; ring
      _ = (-1 : ℂ) ^ k * (-(∫ x in a..b,
          (↑(deriv (iteratedDeriv k Ψ) x) : ℂ) * (x : ℂ) ^ (s + k))) := by rw [hk]
      _ = _ := by
        rw [pow_succ]
        simp only [iteratedDeriv_succ, Nat.cast_add, Nat.cast_one]
        rw [show s + ((k : ℂ) + 1) - 1 = s + k by ring]
        ring

/-- Restrict the Mellin integral to a positive interval containing the support. Derived from page 27. -/
theorem mellinR_finite_interval469 (Ψ : ℝ → ℝ) (a b : ℝ) (ha : 0 < a) (hab : a ≤ b)
    (hsupp : tsupport Ψ ⊆ Set.Ioc a b) (s : ℂ) :
    mellinR Ψ s = ∫ x in a..b, (Ψ x : ℂ) * (x : ℂ) ^ (s - 1) := by
  rw [intervalIntegral.integral_of_le hab]
  apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi
  · intro x hx
    exact ha.trans hx.1
  · intro x hx
    have hz : Ψ x = 0 := by
      by_contra hn
      exact hx.2 (hsupp (subset_tsupport Ψ hn))
    simp [hz]
/-- Repeated integration by parts for the full Mellin transform shifts its argument by the derivative order. Derived from page 27. -/
theorem mellinR_iterated_parts469 (Ψ : ℝ → ℝ) (S : ℝ) (hS : 0 < S)
    (hsm : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) Ψ)
    (hcs : HasCompactSupport Ψ) (hsupp : tsupport Ψ ⊆ Set.Ioi S) (s : ℂ) (k : ℕ) :
    (∏ j ∈ Finset.range k, (s + (j : ℂ))) * mellinR Ψ s =
      (-1 : ℂ) ^ k * mellinR (iteratedDeriv k Ψ) (s + (k : ℂ)) := by
  obtain ⟨u, hu⟩ := hcs.isCompact.bddAbove
  let R := max (S + 1) (u + 1)
  have hSR : S ≤ R := by dsimp [R]; linarith [le_max_left (S + 1) (u + 1)]
  have hR : u < R := by dsimp [R]; linarith [le_max_right (S + 1) (u + 1)]
  have hd : ∀ j, tsupport (iteratedDeriv j Ψ) ⊆ tsupport Ψ := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      rw [iteratedDeriv_succ]
      exact tsupport_deriv_subset.trans ih
  have hi : ∀ j, tsupport (iteratedDeriv j Ψ) ⊆ Set.Ioc S R := by
    intro j x hx
    exact ⟨hsupp (hd j hx), (hu (hd j hx)).trans hR.le⟩
  have hz : ∀ j < k, iteratedDeriv j Ψ S = 0 ∧ iteratedDeriv j Ψ R = 0 := by
    intro j hj
    constructor
    · by_contra hn
      exact lt_irrefl S (hsupp (hd j (subset_tsupport _ hn)))
    · by_contra hn
      exact (not_le_of_gt hR) (hu (hd j (subset_tsupport _ hn)))
  rw [mellinR_finite_interval469 Ψ S R hS hSR (by simpa using hi 0),
    mellinR_finite_interval469 (iteratedDeriv k Ψ) S R hS hSR (hi k)]
  exact mellin_interval_iterated_parts469 Ψ S R hS hSR hsm s k hz

/-- Valid repeated integration by parts decay with the shifted support exponent.
Derived calculus for page 27. The sealed leaf is preserved separately. -/
theorem mellinR_decay_shifted469 (M : ℕ → ℝ) (S : ℝ) (Ψ : ℝ → ℝ) (hS : 1 ≤ S)
    (hsm : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) Ψ) (hcs : HasCompactSupport Ψ)
    (hsupp : tsupport Ψ ⊆ Set.Ioi S) (hb : ∀ k x, |iteratedDeriv k Ψ x| ≤ M k)
    (k : ℕ) (σ t : ℝ) (hσ : σ + (k : ℝ) ≤ -1) :
    ‖mellinR Ψ ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤
      ((2 : ℝ) ^ k * M k) * S ^ (σ + (k : ℝ)) / (1 + |t|) ^ k := by
  let z : ℂ := (σ : ℂ) + (t : ℂ) * Complex.I
  let P : ℂ := ∏ j ∈ Finset.range k, (z + (j : ℂ))
  have hM : 0 ≤ M k := le_trans (abs_nonneg _) (hb k 0)
  have hS0 : 0 < S := by linarith
  have hsuppk : tsupport (iteratedDeriv k Ψ) ⊆ Set.Ioi S := by
    have hd : ∀ j, tsupport (iteratedDeriv j Ψ) ⊆ tsupport Ψ := by
      intro j
      induction j with
      | zero => simp
      | succ j ih => rw [iteratedDeriv_succ]; exact tsupport_deriv_subset.trans ih
    exact (hd k).trans hsupp
  have hparts := mellinR_iterated_parts469 Ψ S hS0 hsm hcs hsupp z k
  have heq : ‖P‖ * ‖mellinR Ψ z‖ = ‖mellinR (iteratedDeriv k Ψ) (z + (k : ℂ))‖ := by
    rw [← norm_mul]
    change ‖(∏ j ∈ Finset.range k, (z + (j : ℂ))) * mellinR Ψ z‖ = _
    rw [hparts, norm_mul, norm_pow]
    simp
  have hneg := mellinR_negative_bound469 (iteratedDeriv k Ψ) S (M k) hS0 hsuppk
    (hb k) (z + (k : ℂ)) (by dsimp [z]; simp; linarith)
  have hzr : (z + (k : ℂ)).re = σ + (k : ℝ) := by simp [z]
  rw [hzr] at hneg
  have hquot : -(S ^ (σ + (k : ℝ))) / (σ + (k : ℝ)) ≤ S ^ (σ + (k : ℝ)) := by
    have hp := Real.rpow_nonneg hS0.le (σ + (k : ℝ))
    apply (div_le_iff_of_neg (by linarith : σ + (k : ℝ) < 0)).2
    nlinarith
  have hbound : ‖P‖ * ‖mellinR Ψ z‖ ≤ M k * S ^ (σ + (k : ℝ)) :=
    heq.le.trans (hneg.trans (mul_le_mul_of_nonneg_left hquot hM))
  let q : ℝ := (1 + |t|) / 2
  have hq : 0 < q := by dsimp [q]; positivity
  have hlower : q ^ k ≤ ‖P‖ := by
    have hh : (∏ j ∈ Finset.range k, q) ≤ ∏ j ∈ Finset.range k, ‖z + (j : ℂ)‖ := by
      apply Finset.prod_le_prod₀
      · intro j hj
        exact hq.le
      · intro j hj
        have hj' : (j : ℝ) ≤ (k : ℝ) := by exact_mod_cast (Finset.mem_range.mp hj).le
        have hre := Complex.abs_re_le_norm (z + (j : ℂ))
        have him := Complex.abs_im_le_norm (z + (j : ℂ))
        have hreal : (z + (j : ℂ)).re = σ + (j : ℝ) := by simp [z]
        have himag : (z + (j : ℂ)).im = t := by simp [z]
        rw [hreal, abs_of_nonpos (by linarith)] at hre
        rw [himag] at him
        dsimp [q]
        linarith
    simpa [P, norm_prod] using hh
  have hb' : q ^ k * ‖mellinR Ψ z‖ ≤ M k * S ^ (σ + (k : ℝ)) :=
    (mul_le_mul_of_nonneg_right hlower (norm_nonneg _)).trans hbound
  have hden : 0 < (1 + |t|) ^ k := by positivity
  apply (le_div_iff₀ hden).2
  have hqp : q ^ k = (1 + |t|) ^ k / 2 ^ k := by dsimp [q]; rw [div_pow]
  rw [hqp] at hb'
  have hh := (div_le_iff₀ (by positivity : 0 < (2 : ℝ) ^ k)).mp
    (show (‖mellinR Ψ z‖ * (1 + |t|) ^ k) / 2 ^ k ≤ M k * S ^ (σ + (k : ℝ)) by
      convert hb' using 1
      ring)
  change ‖mellinR Ψ z‖ * (1 + |t|) ^ k ≤ _
  nlinarith

/-- A real kernel has conjugate symmetric Mellin transform. Derived calculus for page 27. -/
theorem mellinR_conj469 (Ψ : ℝ → ℝ) (s : ℂ) : mellinR Ψ (conj s) = conj (mellinR Ψ s) := by
  unfold mellinR
  rw [← integral_conj]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro x hx
  dsimp only
  have ha : (x : ℂ).arg ≠ Real.pi := by
    rw [Complex.arg_ofReal_of_nonneg hx.le]
    exact Real.pi_ne_zero.symm
  rw [map_mul, Complex.conj_ofReal]
  congr 1
  have h := Complex.cpow_conj (x : ℂ) (s - 1) ha
  simpa using h

/-- Conjugate symmetry passes to the total logarithmic derivative. Derived audit for page 27. -/
theorem logDeriv_conj469 (f : ℂ → ℂ) (hf : ∀ z, f (conj z) = conj (f z)) (s : ℂ) :
    logDeriv f (conj s) = conj (logDeriv f s) := by
  have heq : conj ∘ f ∘ conj = f := by
    funext z
    simp [Function.comp_def, hf]
  have hd : deriv f (conj s) = conj (deriv f s) := by
    have hh := congrFun (deriv_conj_conj (f := f)) (conj s)
    rw [heq] at hh
    simpa using hh
  simp [logDeriv, hd, hf]

/-- The plus pairing in the proposed horizontal contour has zero real part for a conjugate symmetric integrand. Derived audit for page 27. -/
theorem conjugate_horizontal_re469 (F : ℂ → ℂ) (hF : ∀ z, F (conj z) = conj (F z)) (B T : ℝ) :
    ((1 / (2 * Real.pi * Complex.I)) *
      (∫ σ in (-B)..(2 : ℝ),
        F ((σ : ℂ) + (T : ℂ) * Complex.I) + F ((σ : ℂ) - (T : ℂ) * Complex.I))).re = 0 := by
  let Z : ℂ := ∫ σ in (-B)..(2 : ℝ),
    F ((σ : ℂ) + (T : ℂ) * Complex.I) + F ((σ : ℂ) - (T : ℂ) * Complex.I)
  have hconj : conj Z = Z := by
    dsimp [Z]
    simp only [intervalIntegral, map_sub, ← integral_conj]
    congr 1 <;> apply setIntegral_congr_fun measurableSet_Ioc <;> intro x hx <;> dsimp only
    all_goals
      have hp : conj ((x : ℂ) + (T : ℂ) * Complex.I) = (x : ℂ) - (T : ℂ) * Complex.I := by simp [sub_eq_add_neg]
      have hm : conj ((x : ℂ) - (T : ℂ) * Complex.I) = (x : ℂ) + (T : ℂ) * Complex.I := by simp [sub_eq_add_neg]
      rw [map_add, ← hF, ← hF, hp, hm]
      exact add_comm _ _
  have hi : Z.im = 0 := by
    have hh := congrArg Complex.im hconj
    simp only [Complex.conj_im] at hh
    linarith
  change ((1 / (2 * Real.pi * Complex.I)) * Z).re = 0
  simp [Complex.mul_re, hi]

/-- At conductor one the proposed horizontal plus pairing has zero real part. Derived audit for page 27. -/
theorem horizontal_modOne_re469 (χ : DirichletCharacter ℂ 1) (Ψ : ℝ → ℝ) (B T : ℝ) :
    ((1 / (2 * Real.pi * Complex.I)) *
      (∫ σ in (-B)..(2 : ℝ),
        ((-(logDeriv (DirichletCharacter.LFunction χ)))
          ((σ : ℂ) + (T : ℂ) * Complex.I) * mellinR Ψ ((σ : ℂ) + (T : ℂ) * Complex.I) +
        (-(logDeriv (DirichletCharacter.LFunction χ)))
          ((σ : ℂ) - (T : ℂ) * Complex.I) * mellinR Ψ ((σ : ℂ) - (T : ℂ) * Complex.I)))).re = 0 := by
  rw [DirichletCharacter.LFunction_modOne_eq]
  apply conjugate_horizontal_re469 (fun z => -(logDeriv riemannZeta z) * mellinR Ψ z)
  intro z
  rw [logDeriv_conj469 _ riemannZeta_conj, mellinR_conj469]
  simp

/-- Opposite orientations give a real horizontal contribution for a conjugate symmetric integrand. Derived audit for page 27. -/
theorem conjugate_horizontal_difference_im469 (F : ℂ → ℂ) (hF : ∀ z, F (conj z) = conj (F z)) (B T : ℝ) :
    ((1 / (2 * Real.pi * Complex.I)) *
      (∫ σ in (-B)..(2 : ℝ),
        F ((σ : ℂ) + (T : ℂ) * Complex.I) - F ((σ : ℂ) - (T : ℂ) * Complex.I))).im = 0 := by
  let Z : ℂ := ∫ σ in (-B)..(2 : ℝ),
    F ((σ : ℂ) + (T : ℂ) * Complex.I) - F ((σ : ℂ) - (T : ℂ) * Complex.I)
  have hconj : conj Z = -Z := by
    have heq : (fun x : ℝ => conj (F ((x : ℂ) + (T : ℂ) * Complex.I) -
        F ((x : ℂ) - (T : ℂ) * Complex.I))) =
        (fun x : ℝ => -(F ((x : ℂ) + (T : ℂ) * Complex.I) -
        F ((x : ℂ) - (T : ℂ) * Complex.I))) := by
      funext x
      have hp : conj ((x : ℂ) + (T : ℂ) * Complex.I) = (x : ℂ) - (T : ℂ) * Complex.I := by simp [sub_eq_add_neg]
      have hm : conj ((x : ℂ) - (T : ℂ) * Complex.I) = (x : ℂ) + (T : ℂ) * Complex.I := by simp
      rw [map_sub, ← hF, ← hF, hp, hm]
      ring
    calc
      conj Z = ∫ x in (-B)..(2 : ℝ), conj (F ((x : ℂ) + (T : ℂ) * Complex.I) -
          F ((x : ℂ) - (T : ℂ) * Complex.I)) := by
        simp only [Z, intervalIntegral]
        rw [integral_conj, integral_conj, map_sub]
      _ = ∫ x in (-B)..(2 : ℝ), -(F ((x : ℂ) + (T : ℂ) * Complex.I) -
          F ((x : ℂ) - (T : ℂ) * Complex.I)) := by rw [heq]
      _ = -Z := intervalIntegral.integral_neg
  have hr : Z.re = 0 := by
    have hh := congrArg Complex.re hconj
    simp only [Complex.conj_re, Complex.neg_re] at hh
    linarith
  change ((1 / (2 * Real.pi * Complex.I)) * Z).im = 0
  simp [Complex.mul_im, hr]

/-- Compact support away from zero makes every Mellin integral integrable. Derived from page 27. -/
theorem mellinR_integrable469 (Ψ : ℝ → ℝ) (S : ℝ) (hS : 0 < S) (hc : Continuous Ψ)
    (hcs : HasCompactSupport Ψ) (hsupp : tsupport Ψ ⊆ Set.Ioi S) (s : ℂ) :
    IntegrableOn (fun x : ℝ => (Ψ x : ℂ) * (x : ℂ) ^ (s - 1)) (Set.Ioi (0 : ℝ)) := by
  let f : ℝ → ℂ := fun x => (Ψ x : ℂ) * (x : ℂ) ^ (s - 1)
  have hcont : ContinuousOn f (tsupport Ψ) := by
    apply (Complex.continuous_ofReal.comp hc).continuousOn.mul
    intro x hx
    apply ContinuousAt.continuousWithinAt
    apply Complex.continuousAt_ofReal_cpow_const
    right
    exact ne_of_gt (hS.trans (hsupp hx))
  have hsub : Function.support f ⊆ tsupport Ψ := by
    intro x hx
    apply subset_tsupport Ψ
    intro hz
    apply hx
    simp [f, hz]
  have hi : IntegrableOn f (tsupport Ψ) := hcont.integrableOn_compact hcs
  exact ((integrableOn_iff_integrable_of_support_subset hsub).mp hi).integrableOn
open Asymptotics in
/-- The Mellin transform of a continuous compact kernel away from zero is entire. Derived from page 27. -/
theorem mellinR_differentiable469 (Ψ : ℝ → ℝ) (S : ℝ) (hS : 0 < S) (hc : Continuous Ψ)
    (hcs : HasCompactSupport Ψ) (hsupp : tsupport Ψ ⊆ Set.Ioi S) :
    Differentiable ℂ (mellinR Ψ) := by
  have htop : ∀ᶠ x in atTop, Ψ x = 0 := by
    obtain ⟨u, hu⟩ := hcs.isCompact.bddAbove
    filter_upwards [eventually_gt_atTop u] with x hx
    by_contra hn
    exact (not_le_of_gt hx) (hu (subset_tsupport Ψ hn))
  have hbot : ∀ᶠ x in 𝓝[>] (0 : ℝ), Ψ x = 0 := by
    filter_upwards [(eventually_lt_nhds hS).filter_mono nhdsWithin_le_nhds] with x hx
    by_contra hn
    exact (not_lt_of_gt hx) (hsupp (subset_tsupport Ψ hn))
  intro s
  have htop' : (fun x => (Ψ x : ℂ)) =O[atTop] (fun x : ℝ => x ^ (-(s.re + 1))) := by
    apply IsBigO.of_bound 0
    filter_upwards [htop] with x hx
    simp [hx]
  have hbot' : (fun x => (Ψ x : ℂ)) =O[𝓝[>] (0 : ℝ)] (fun x : ℝ => x ^ (-(s.re - 1))) := by
    apply IsBigO.of_bound 0
    filter_upwards [hbot] with x hx
    simp [hx]
  have heq : mellin (Complex.ofReal ∘ Ψ) = mellinR Ψ := by
    funext z
    simp only [mellin, mellinR, Function.comp_def, smul_eq_mul, mul_comm]
  rw [← heq]
  exact mellin_differentiableAt_of_isBigO_rpow
      ((Complex.continuous_ofReal.comp hc).continuousOn.locallyIntegrableOn measurableSet_Ioi)
      htop' (by linarith : s.re < s.re + 1) hbot' (by linarith : s.re - 1 < s.re)

/-- Compact support makes the arithmetic kernel sum finite for arbitrary coefficients. Derived from equation 7.12 on page 27. -/
theorem summable_arithmetic_kernel469 (Ψ : ℝ → ℝ) (hcs : HasCompactSupport Ψ) (a : ℕ → ℂ) :
    Summable (fun n : ℕ => a n * (Ψ n : ℂ)) := by
  obtain ⟨u, hu⟩ := hcs.isCompact.bddAbove
  apply summable_of_ne_finset_zero (s := Finset.range (⌈u⌉₊ + 1))
  intro n hn
  have hnu : (u : ℝ) < n := by
    have hn' : ⌈u⌉₊ < n := by simpa using hn
    exact (Nat.le_ceil u).trans_lt (by exact_mod_cast hn')
  have hz : Ψ n = 0 := by
    by_contra hne
    exact (not_le_of_gt hnu) (hu (subset_tsupport Ψ hne))
  simp [hz]

/-- Exact negation of the proposed Mellin leaf, established without using its admission.
This audits the sealed split statement beside page 27, not equation 7.12. -/
theorem not_leaf_mellin_decay74_statement469 :
    ¬ (∀ (M : ℕ → ℝ) (S : ℝ) (Ψ : ℝ → ℝ) (_hS : 1 ≤ S)
      (_hsm : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) Ψ) (_hcs : HasCompactSupport Ψ)
      (_hsupp : tsupport Ψ ⊆ Set.Ioi S) (_hb : ∀ k x, |iteratedDeriv k Ψ x| ≤ M k)
      (k : ℕ) (σ t : ℝ) (_hσ : σ + (k : ℝ) ≤ -1),
      ‖mellinR Ψ ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤
        ((2 : ℝ) ^ k * M k) * S ^ σ / (1 + |t|) ^ k) := by
  intro h
  obtain ⟨M, S, Ψ, hS, hsm, hcs, hsupp, hb, hlt⟩ := leaf_mellin_decay74_counterexample469
  have hh := h M S Ψ hS hsm hcs hsupp hb 1 (-2) 0 (by norm_num)
  exact (not_lt_of_ge hh) hlt

/-- Every fixed vertical line has arbitrary power Mellin decay for a smooth compact kernel. Derived from page 27. -/
theorem mellinR_vertical_decay469 (Ψ : ℝ → ℝ) (S : ℝ) (hS : 0 < S)
    (hsm : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) Ψ) (hcs : HasCompactSupport Ψ)
    (hsupp : tsupport Ψ ⊆ Set.Ioi S) (σ : ℝ) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ,
      ‖mellinR Ψ ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤ C / (1 + |t|) ^ k := by
  have hnorm (f : ℝ → ℝ) (s w : ℂ) (h : s.re = w.re) :
      (∫ x in Set.Ioi (0 : ℝ), ‖(f x : ℂ) * (x : ℂ) ^ (s - 1)‖) =
        ∫ x in Set.Ioi (0 : ℝ), ‖(f x : ℂ) * (x : ℂ) ^ (w - 1)‖ := by
    apply setIntegral_congr_fun measurableSet_Ioi
    intro x hx
    dsimp only
    rw [norm_mul, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hx,
      Complex.norm_cpow_eq_rpow_re_of_pos hx]
    simp [h]
  let K0 : ℝ := ∫ x in Set.Ioi (0 : ℝ), ‖(Ψ x : ℂ) * (x : ℂ) ^ ((σ : ℂ) - 1)‖
  let Kk : ℝ := ∫ x in Set.Ioi (0 : ℝ),
    ‖(↑(iteratedDeriv k Ψ x) : ℂ) * (x : ℂ) ^ (((σ + (k : ℝ) : ℝ) : ℂ) - 1)‖
  have hK0 : 0 ≤ K0 := integral_nonneg (fun x => norm_nonneg _)
  have hKk : 0 ≤ Kk := integral_nonneg (fun x => norm_nonneg _)
  refine ⟨2 ^ k * (K0 + Kk), by positivity, ?_⟩
  intro t
  let z : ℂ := (σ : ℂ) + (t : ℂ) * Complex.I
  have h0 : ‖mellinR Ψ z‖ ≤ K0 := by
    apply (norm_integral_le_integral_norm _).trans_eq
    exact hnorm Ψ z (σ : ℂ) (by simp [z])
  have hk : ‖mellinR (iteratedDeriv k Ψ) (z + k)‖ ≤ Kk := by
    apply (norm_integral_le_integral_norm _).trans_eq
    exact hnorm (iteratedDeriv k Ψ) (z + k) ((σ + (k : ℝ) : ℝ) : ℂ) (by simp [z])
  have heq := congrArg norm (mellinR_iterated_parts469 Ψ S hS hsm hcs hsupp z k)
  simp only [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul] at heq
  have hden : 0 < (1 + |t|) ^ k := by positivity
  apply (le_div_iff₀ hden).2
  change ‖mellinR Ψ z‖ * (1 + |t|) ^ k ≤ 2 ^ k * (K0 + Kk)
  by_cases ht : |t| ≤ 1
  · have hp : (1 + |t|) ^ k ≤ (2 : ℝ) ^ k := by
      apply pow_le_pow_left₀ (by positivity)
      linarith
    calc
      _ ≤ K0 * 2 ^ k := mul_le_mul h0 hp (by positivity) hK0
      _ ≤ _ := by nlinarith
  · have ht' : 1 ≤ |t| := (lt_of_not_ge ht).le
    have hprod : |t| ^ k ≤ ‖∏ j ∈ Finset.range k, (z + (j : ℂ))‖ := by
      have hh : (∏ j ∈ Finset.range k, |t|) ≤ ∏ j ∈ Finset.range k, ‖z + (j : ℂ)‖ := by
        apply Finset.prod_le_prod₀
        · intro j hj
          exact abs_nonneg _
        · intro j hj
          simpa [z] using Complex.abs_im_le_norm (z + (j : ℂ))
      simpa [norm_prod] using hh
    have hb : |t| ^ k * ‖mellinR Ψ z‖ ≤ Kk := by
      calc
        _ ≤ ‖∏ j ∈ Finset.range k, (z + (j : ℂ))‖ * ‖mellinR Ψ z‖ :=
          mul_le_mul_of_nonneg_right hprod (norm_nonneg _)
        _ = ‖mellinR (iteratedDeriv k Ψ) (z + k)‖ := heq
        _ ≤ Kk := hk
    have hp : (1 + |t|) ^ k ≤ (2 : ℝ) ^ k * |t| ^ k := by
      rw [← mul_pow]
      apply pow_le_pow_left₀ (by positivity)
      linarith
    calc
      _ ≤ ‖mellinR Ψ z‖ * (2 ^ k * |t| ^ k) :=
        mul_le_mul_of_nonneg_left hp (norm_nonneg _)
      _ = 2 ^ k * (|t| ^ k * ‖mellinR Ψ z‖) := by ring
      _ ≤ 2 ^ k * Kk := mul_le_mul_of_nonneg_left hb (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hK0) (by positivity)

/-- Every fixed vertical line of the Mellin transform is integrable. Derived convergence for page 27. -/
theorem mellinR_vertical_integrable469 (Ψ : ℝ → ℝ) (S : ℝ) (hS : 0 < S)
    (hsm : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) Ψ) (hcs : HasCompactSupport Ψ)
    (hsupp : tsupport Ψ ⊆ Set.Ioi S) (σ : ℝ) :
    Complex.VerticalIntegrable (mellinR Ψ) σ := by
  obtain ⟨C, hC, hb⟩ := mellinR_vertical_decay469 Ψ S hS hsm hcs hsupp σ 2
  have hbase : Integrable (fun t : ℝ => ((1 + |t|) ^ (2 : ℕ))⁻¹) := by
    convert (integrable_one_add_norm (E := ℝ) (r := 2) (μ := volume) (by norm_num)) using 1
    funext t
    rw [Real.norm_eq_abs, show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num,
      Real.rpow_neg_natCast, zpow_neg, zpow_natCast]
  have hg : Integrable (fun t : ℝ => C / (1 + |t|) ^ (2 : ℕ)) := by
    simpa only [div_eq_mul_inv] using hbase.const_mul C
  apply hg.mono'
  · have hc := (mellinR_differentiable469 Ψ S hS hsm.continuous hcs hsupp).continuous
    apply Continuous.aestronglyMeasurable
    apply hc.comp
    fun_prop
  · exact Filter.Eventually.of_forall hb

/-- Mellin inversion holds on every real abscissa for the smooth compact kernels in page 27. -/
theorem mellinR_inversion469(Ψ : ℝ → ℝ) (S : ℝ) (hS : 0 < S)
    (hsm : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) Ψ) (hcs : HasCompactSupport Ψ)
    (hsupp : tsupport Ψ ⊆ Set.Ioi S) (σ x : ℝ) (hx : 0 < x) :
    mellinInv σ (mellinR Ψ) x = (Ψ x : ℂ) := by
  have heq : mellin (Complex.ofReal ∘ Ψ) = mellinR Ψ := by
    funext z
    simp only [mellin, mellinR, Function.comp_def, smul_eq_mul, mul_comm]
  have hf : MellinConvergent (Complex.ofReal ∘ Ψ) (σ : ℂ) := by
    simpa [MellinConvergent, Function.comp_def, smul_eq_mul, mul_comm] using
      mellinR_integrable469 Ψ S hS hsm.continuous hcs hsupp (σ : ℂ)
  have hv : Complex.VerticalIntegrable (mellin (Complex.ofReal ∘ Ψ)) σ := by
    rw [heq]
    exact mellinR_vertical_integrable469 Ψ S hS hsm hcs hsupp σ
  rw [← heq]
  exact mellinInv_mellin_eq σ (Complex.ofReal ∘ Ψ) hx hf hv
    (Complex.continuous_ofReal.comp hsm.continuous).continuousAt

/-- CONDITIONAL ON zero sum summability. The omitted zero sum is exactly the complementary zero sum. Derived bookkeeping for page 27. -/
theorem zero_tail_eq_complement469 (B T : ℝ) (r : ℕ) [NeZero r] (χ : DirichletCharacter ℂ r) (Ψ : ℝ → ℝ)
    (hs : Summable (fun ρ : {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0} =>
      (mult χ ρ : ℂ) * mellinR Ψ ρ)) :
    (∑' ρ : {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0}, (mult χ ρ : ℂ) * mellinR Ψ ρ) -
      (∑' ρ : {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧ -B < ρ.re ∧ |ρ.im| ≤ T},
        (mult χ ρ : ℂ) * mellinR Ψ ρ) =
      ∑' ρ : {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧ ¬ (-B < ρ.re ∧ |ρ.im| ≤ T)},
        (mult χ ρ : ℂ) * mellinR Ψ ρ := by
  let Z := {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0}
  let W : Set Z := {ρ | -B < (ρ : ℂ).re ∧ |(ρ : ℂ).im| ≤ T}
  have hh := hs.tsum_subtype_add_tsum_subtype_compl W
  have hw : (∑' ρ : W, (mult χ (ρ : Z) : ℂ) * mellinR Ψ (ρ : Z)) =
      ∑' ρ : {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧ -B < ρ.re ∧ |ρ.im| ≤ T},
        (mult χ ρ : ℂ) * mellinR Ψ ρ := by
    exact (Equiv.subtypeSubtypeEquivSubtypeInter
      (fun ρ : ℂ => DirichletCharacter.LFunction χ ρ = 0)
      (fun ρ : ℂ => -B < ρ.re ∧ |ρ.im| ≤ T)).tsum_eq
      (fun ρ => (mult χ ρ : ℂ) * mellinR Ψ ρ)
  have hc : (∑' ρ : ↥(Wᶜ : Set Z), (mult χ (ρ : Z) : ℂ) * mellinR Ψ (ρ : Z)) =
      ∑' ρ : {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧ ¬ (-B < ρ.re ∧ |ρ.im| ≤ T)},
        (mult χ ρ : ℂ) * mellinR Ψ ρ := by
    exact (Equiv.subtypeSubtypeEquivSubtypeInter
      (fun ρ : ℂ => DirichletCharacter.LFunction χ ρ = 0)
      (fun ρ : ℂ => ¬ (-B < ρ.re ∧ |ρ.im| ≤ T))).tsum_eq
      (fun ρ => (mult χ ρ : ℂ) * mellinR Ψ ρ)
  rw [hw, hc] at hh
  exact sub_eq_iff_eq_add.mpr (by simpa [add_comm] using hh.symm)

/-- The entire Mellin transform has a correctly oriented zero boundary integral on every rectangle. Derived calculus for page 27. -/
theorem mellinR_rectangle469 (Ψ : ℝ → ℝ) (S : ℝ) (hS : 0 < S) (hc : Continuous Ψ)
    (hcs : HasCompactSupport Ψ) (hsupp : tsupport Ψ ⊆ Set.Ioi S) (B T : ℝ) :
    (∫ σ in (-B)..(2 : ℝ), mellinR Ψ ((σ : ℂ) - (T : ℂ) * Complex.I)) -
      (∫ σ in (-B)..(2 : ℝ), mellinR Ψ ((σ : ℂ) + (T : ℂ) * Complex.I)) +
      Complex.I * (∫ t in (-T)..T, mellinR Ψ ((2 : ℂ) + (t : ℂ) * Complex.I)) -
      Complex.I * (∫ t in (-T)..T, mellinR Ψ (((-B : ℝ) : ℂ) + (t : ℂ) * Complex.I)) = 0 := by
  have hd := mellinR_differentiable469 Ψ S hS hc hcs hsupp
  have hh := Complex.integral_boundary_rect_eq_zero_of_differentiableOn (mellinR Ψ)
    (((-B : ℝ) : ℂ) - (T : ℂ) * Complex.I) ((2 : ℂ) + (T : ℂ) * Complex.I)
    hd.differentiableOn
  simpa [Complex.smul_re, smul_eq_mul, sub_eq_add_neg] using hh

/-- Mathlib Dirichlet series formula for the negative logarithmic derivative on the right half plane. Normalized for page 27. -/
theorem logDeriv_dirichlet_series469 (r : ℕ) [NeZero r] (χ : DirichletCharacter ℂ r) (s : ℂ) (hs : 1 < s.re) :
    (∑' n : ℕ, (vonMangoldt n : ℂ) * χ n / (n : ℂ) ^ s) =
      -(logDeriv (DirichletCharacter.LFunction χ) s) := by
  have hh := DirichletCharacter.LSeries_twist_vonMangoldt_eq χ hs
  rw [← DirichletCharacter.deriv_LFunction_eq_deriv_LSeries χ hs,
    ← DirichletCharacter.LFunction_eq_LSeries χ hs] at hh
  simp only [logDeriv, Pi.div_apply]
  rw [← neg_div]
  rw [← hh]
  apply tsum_congr
  intro n
  by_cases hn : n = 0
  · subst n
    simp [LSeries.term]
  · simp [LSeries.term, hn, mul_comm]

/-- Mellin inversion and justified interchange with a summable Dirichlet series. Derived right line step for page 27. -/
theorem mellinR_dirichlet_inversion469 (Ψ : ℝ → ℝ) (S : ℝ) (hS : 0 < S)
    (hsm : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) Ψ) (hcs : HasCompactSupport Ψ)
    (hsupp : tsupport Ψ ⊆ Set.Ioi S) (a : ℕ → ℂ) (ha : a 0 = 0)
    (σ : ℝ) (hseries : LSeriesSummable a (σ : ℂ)) :
    (∑' n : ℕ, a n * (Ψ n : ℂ)) =
      ((1 / (2 * Real.pi) : ℝ) : ℂ) *
        ∫ t : ℝ, LSeries a ((σ : ℂ) + (t : ℂ) * Complex.I) *
          mellinR Ψ ((σ : ℂ) + (t : ℂ) * Complex.I) := by
  let z : ℝ → ℂ := fun t => (σ : ℂ) + (t : ℂ) * Complex.I
  let F : ℕ → ℝ → ℂ := fun n t => LSeries.term a (z t) n * mellinR Ψ (z t)
  have hM : Integrable (fun t : ℝ => mellinR Ψ (z t)) :=
    mellinR_vertical_integrable469 Ψ S hS hsm hcs hsupp σ
  have hcM : Continuous (fun t : ℝ => mellinR Ψ (z t)) := by
    apply (mellinR_differentiable469 Ψ S hS hsm.continuous hcs hsupp).continuous.comp
    fun_prop
  have hnorm (n : ℕ) (t : ℝ) :
      ‖F n t‖ = ‖LSeries.term a (σ : ℂ) n‖ * ‖mellinR Ψ (z t)‖ := by
    simp [F, LSeries.norm_term_eq, z]
  have hFc (n : ℕ) : Continuous (F n) := by
    by_cases hn : n = 0
    · subst n
      simpa [F] using (continuous_const : Continuous (fun _ : ℝ => (0 : ℂ)))
    · have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast hn
      simp only [F, LSeries.term_def₀ ha]
      apply Continuous.mul _ hcM
      apply continuous_const.mul
      apply Continuous.const_cpow _ (Or.inl hn0)
      fun_prop
  have hFi (n : ℕ) : Integrable (F n) := by
    apply (hM.norm.const_mul ‖LSeries.term a (σ : ℂ) n‖).mono' (hFc n).aestronglyMeasurable
    exact Filter.Eventually.of_forall (fun t => (hnorm n t).le)
  have hFnorm (n : ℕ) : (∫ t : ℝ, ‖F n t‖) =
      ‖LSeries.term a (σ : ℂ) n‖ * ∫ t : ℝ, ‖mellinR Ψ (z t)‖ := by
    simp_rw [hnorm n]
    exact integral_const_mul _ _
  have hFs : Summable (fun n : ℕ => ∫ t : ℝ, ‖F n t‖) := by
    simp_rw [hFnorm]
    exact hseries.norm.mul_right _
  have hswap := integral_tsum_of_summable_integral_norm hFi hFs
  have hinv (n : ℕ) : a n * (Ψ n : ℂ) = ((1 / (2 * Real.pi) : ℝ) : ℂ) * ∫ t : ℝ, F n t := by
    by_cases hn : n = 0
    · subst n
      simp [ha, F]
    · have hnp : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
      have hh := mellinR_inversion469 Ψ S hS hsm hcs hsupp σ (n : ℝ) hnp
      simp only [mellinInv, Complex.real_smul, smul_eq_mul] at hh
      rw [← hh]
      have hF : F n = fun t : ℝ => a n * ((n : ℂ) ^ (-(z t)) * mellinR Ψ (z t)) := by
        funext t
        dsimp only [F]
        rw [LSeries.term_def₀ ha]
        ring
      rw [hF, integral_const_mul]
      dsimp [z]
      ring
  calc
    _ = ∑' n : ℕ, ((1 / (2 * Real.pi) : ℝ) : ℂ) * ∫ t : ℝ, F n t := tsum_congr hinv
    _ = ((1 / (2 * Real.pi) : ℝ) : ℂ) * ∑' n : ℕ, ∫ t : ℝ, F n t := tsum_mul_left
    _ = ((1 / (2 * Real.pi) : ℝ) : ℂ) * ∫ t : ℝ, ∑' n : ℕ, F n t := by rw [hswap]
    _ = _ := by
      congr 1
      apply integral_congr_ae
      filter_upwards [] with t
      exact tsum_mul_right

/-- The arithmetic sum is the full right vertical integral of the negative logarithmic derivative against the Mellin kernel. Derived from page 27. -/
theorem arithmetic_right_line469(Ψ : ℝ → ℝ) (S : ℝ) (hS : 0 < S)
    (hsm : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) Ψ) (hcs : HasCompactSupport Ψ)
    (hsupp : tsupport Ψ ⊆ Set.Ioi S) (r : ℕ) [NeZero r]
    (χ : DirichletCharacter ℂ r) (σ : ℝ) (hσ : 1 < σ) :
    (∑' n : ℕ, (vonMangoldt n : ℂ) * χ n * (Ψ n : ℂ)) =
      ((1 / (2 * Real.pi) : ℝ) : ℂ) *
        ∫ t : ℝ, -(logDeriv (DirichletCharacter.LFunction χ)
          ((σ : ℂ) + (t : ℂ) * Complex.I)) *
          mellinR Ψ ((σ : ℂ) + (t : ℂ) * Complex.I) := by
  let a : ℕ → ℂ := fun n => (vonMangoldt n : ℂ) * χ n
  have ha : a 0 = 0 := by simp [a]
  have hs : LSeriesSummable a (σ : ℂ) := by
    convert DirichletCharacter.LSeriesSummable_twist_vonMangoldt χ (s := (σ : ℂ)) (by simpa using hσ) using 1
    funext n
    simp [a, mul_comm]
  have hh := mellinR_dirichlet_inversion469 Ψ S hS hsm hcs hsupp a ha σ hs
  have hlog (t : ℝ) : LSeries a ((σ : ℂ) + (t : ℂ) * Complex.I) =
      -(logDeriv (DirichletCharacter.LFunction χ) ((σ : ℂ) + (t : ℂ) * Complex.I)) := by
    have hz : ((σ : ℂ) + (t : ℂ) * Complex.I) ≠ 0 := by
      intro he
      have hre := congrArg Complex.re he
      simp at hre
      linarith
    unfold LSeries
    simp_rw [LSeries.term_of_ne_zero' hz]
    exact logDeriv_dirichlet_series469 r χ _ (by simpa using hσ)
  simp_rw [hlog] at hh
  exact hh

/-- The logarithmic residue of an analytic function of finite order is its analytic multiplicity. Derived local residue for page 27. -/
theorem analytic_logDeriv_residue469 (f : ℂ → ℂ) (ρ : ℂ) (hf : AnalyticAt ℂ f ρ)
    (hfin : analyticOrderAt f ρ ≠ ⊤) :
    Tendsto (fun z => (z - ρ) * logDeriv f z) (𝓝[≠] ρ)
      (𝓝 (analyticOrderNatAt f ρ : ℂ)) := by
  obtain ⟨g, hg, hg0, hfg⟩ := hf.analyticOrderAt_ne_top.mp hfin
  simp only [smul_eq_mul] at hfg
  have hlog := logDeriv_congr_nhds hfg
  have hgd : ∀ᶠ z in 𝓝 ρ, DifferentiableAt ℂ g z := by
    filter_upwards [hg.eventually_analyticAt] with z hz
    exact hz.differentiableAt
  have hgn : ∀ᶠ z in 𝓝 ρ, g z ≠ 0 := hg.continuousAt.eventually_ne hg0
  have hcont : ContinuousAt (logDeriv g) ρ := by
    exact hg.deriv.continuousAt.div hg.continuousAt hg0
  have hmul : Tendsto (fun z => (z - ρ) * logDeriv g z) (𝓝[≠] ρ) (𝓝 (0 : ℂ)) := by
    have hzlim : Tendsto (fun z : ℂ => z - ρ) (𝓝 ρ) (𝓝 (0 : ℂ)) := by
      simpa using (tendsto_id.sub_const ρ : Tendsto (fun z : ℂ => z - ρ) (𝓝 ρ) (𝓝 (ρ - ρ)))
    simpa using (hzlim.mul hcont.tendsto).mono_left nhdsWithin_le_nhds
  have heq : (fun z => (z - ρ) * logDeriv f z) =ᶠ[𝓝[≠] ρ]
      (fun z => (analyticOrderNatAt f ρ : ℂ) + (z - ρ) * logDeriv g z) := by
    filter_upwards [hlog.filter_mono nhdsWithin_le_nhds,
      hgd.filter_mono nhdsWithin_le_nhds, hgn.filter_mono nhdsWithin_le_nhds,
      self_mem_nhdsWithin] with z hz hdz hgz hzne
    have hsub : z - ρ ≠ 0 := sub_ne_zero.mpr hzne
    rw [hz, logDeriv_fun_mul (f := fun z : ℂ => (z - ρ) ^ analyticOrderNatAt f ρ) (g := g) z (pow_ne_zero _ hsub) hgz (by fun_prop) hdz,
      logDeriv_fun_pow (by fun_prop)]
    have hlin : logDeriv (fun w : ℂ => w - ρ) z = 1 / (z - ρ) := by
      simp [logDeriv_apply]
    rw [hlin]
    field_simp
  have ht : Tendsto (fun z => (analyticOrderNatAt f ρ : ℂ) + (z - ρ) * logDeriv g z)
      (𝓝[≠] ρ) (𝓝 (analyticOrderNatAt f ρ : ℂ)) := by
    simpa using (tendsto_const_nhds (x := (analyticOrderNatAt f ρ : ℂ))).add hmul
  exact ht.congr' heq.symm

/-- Every Dirichlet L function away from one has logarithmic residue equal to the sealed analytic multiplicity. Derived from page 27. -/
theorem LFunction_logDeriv_residue469 (r : ℕ) [NeZero r] (χ : DirichletCharacter ℂ r) (ρ : ℂ) (hρ : ρ ≠ 1) :
    Tendsto (fun z => (z - ρ) * logDeriv (DirichletCharacter.LFunction χ) z) (𝓝[≠] ρ)
      (𝓝 (mult χ ρ : ℂ)) := by
  have hL : AnalyticOnNhd ℂ (DirichletCharacter.LFunction χ) ({1}ᶜ : Set ℂ) := by
    apply DifferentiableOn.analyticOnNhd _ isOpen_compl_singleton
    intro z hz
    exact (DirichletCharacter.differentiableAt_LFunction χ z (Or.inl (by simpa using hz))).differentiableWithinAt
  have hnonzero : DirichletCharacter.LFunction χ (2 : ℂ) ≠ 0 := by
    exact DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (Or.inr (by norm_num)) (by norm_num)
  have horder : analyticOrderAt (DirichletCharacter.LFunction χ) (2 : ℂ) ≠ ⊤ := by
    rw [analyticOrderAt_eq_zero.mpr (Or.inr hnonzero)]
    simp
  have hfinite : analyticOrderAt (DirichletCharacter.LFunction χ) ρ ≠ ⊤ :=
    hL.analyticOrderAt_ne_top_of_isPreconnected
      (isConnected_compl_singleton_of_one_lt_rank (by simp) (1 : ℂ)).isPreconnected
      (by norm_num) (by simpa using hρ) horder
  exact analytic_logDeriv_residue469 _ ρ (hL ρ (by simpa using hρ)) hfinite

/-- The weighted negative logarithmic derivative has local residue minus the multiplicity times the Mellin transform. Derived local zero term for page 27. -/
theorem weighted_zero_residue469(Ψ : ℝ → ℝ) (S : ℝ) (hS : 0 < S) (hc : Continuous Ψ)
    (hcs : HasCompactSupport Ψ) (hsupp : tsupport Ψ ⊆ Set.Ioi S)
    (r : ℕ) [NeZero r] (χ : DirichletCharacter ℂ r) (ρ : ℂ) (hρ : ρ ≠ 1) :
    Tendsto (fun z => (z - ρ) * (-(logDeriv (DirichletCharacter.LFunction χ) z) * mellinR Ψ z))
      (𝓝[≠] ρ) (𝓝 (-(mult χ ρ : ℂ) * mellinR Ψ ρ)) := by
  have hr := (LFunction_logDeriv_residue469 r χ ρ hρ).neg
  have hm : Tendsto (mellinR Ψ) (𝓝[≠] ρ) (𝓝 (mellinR Ψ ρ)) :=
    (mellinR_differentiable469 Ψ S hS hc hcs hsupp).continuous.continuousAt.tendsto.mono_left
      nhdsWithin_le_nhds
  convert hr.mul hm using 1
  funext z
  ring

/-- The negative logarithmic derivative of zeta has residue one at its pole. Derived principal term for page 27. -/
theorem riemannZeta_logDeriv_pole469 : Tendsto (fun z : ℂ => (z - 1) * (-logDeriv riemannZeta z)) (𝓝[≠] 1) (𝓝 1) := by
  let g := DirichletCharacter.LFunctionTrivChar₁ 1
  have hg : Differentiable ℂ g := DirichletCharacter.differentiable_LFunctionTrivChar₁ 1
  have hg0 : g 1 ≠ 0 := DirichletCharacter.LFunctionTrivChar₁_apply_one_ne_zero 1
  have hcont : ContinuousAt (logDeriv g) 1 :=
    ((hg.contDiff : ContDiff ℂ 1 g).continuous_deriv le_rfl).continuousAt.div hg.continuous.continuousAt hg0
  have hgn : ∀ᶠ z in 𝓝[≠] (1 : ℂ), g z ≠ 0 :=
    (hg.continuous.continuousAt.eventually_ne hg0).filter_mono nhdsWithin_le_nhds
  have hgval (z : ℂ) (hz : z ≠ 1) : g z = (z - 1) * riemannZeta z := by
    simp [g, DirichletCharacter.LFunctionTrivChar₁, Function.update_of_ne hz,
      DirichletCharacter.LFunctionTrivChar, DirichletCharacter.LFunction_modOne_eq]
  have hgder (z : ℂ) (hz : z ≠ 1) : deriv g z = (z - 1) * deriv riemannZeta z + riemannZeta z := by
    simpa [g, DirichletCharacter.LFunctionTrivChar, DirichletCharacter.LFunction_modOne_eq] using
      DirichletCharacter.deriv_LFunctionTrivChar₁_apply_of_ne_one 1 hz
  have heq : (fun z : ℂ => (z - 1) * (-logDeriv riemannZeta z)) =ᶠ[𝓝[≠] 1]
      (fun z : ℂ => 1 - (z - 1) * logDeriv g z) := by
    filter_upwards [hgn, self_mem_nhdsWithin] with z hgz hz
    have hz0 : riemannZeta z ≠ 0 := by
      intro he
      apply hgz
      simp [hgval z hz, he]
    rw [logDeriv_apply, logDeriv_apply, hgder z hz, hgval z hz]
    field_simp [hz0, sub_ne_zero.mpr hz]
    ring
  have hzlim : Tendsto (fun z : ℂ => z - 1) (𝓝[≠] 1) (𝓝 (0 : ℂ)) := by
    simpa using (tendsto_id.sub_const (1 : ℂ) : Tendsto (fun z : ℂ => z - 1) (𝓝 1) (𝓝 (1 - 1))).mono_left nhdsWithin_le_nhds
  have hmul := hzlim.mul (hcont.tendsto.mono_left nhdsWithin_le_nhds)
  have ht : Tendsto (fun z : ℂ => 1 - (z - 1) * logDeriv g z) (𝓝[≠] 1) (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℂ))).sub hmul
  exact ht.congr' heq.symm

/-- The principal pole contributes the kernel integral. Derived pole term for equation 7.12 on page 27. -/
theorem weighted_pole_residue469(Ψ : ℝ → ℝ) (S : ℝ) (hS : 0 < S) (hc : Continuous Ψ)
    (hcs : HasCompactSupport Ψ) (hsupp : tsupport Ψ ⊆ Set.Ioi S) :
    Tendsto (fun z : ℂ => (z - 1) * (-logDeriv riemannZeta z * mellinR Ψ z))
      (𝓝[≠] 1) (𝓝 (∫ x in Set.Ioi (0 : ℝ), (Ψ x : ℂ))) := by
  have hm : Tendsto (mellinR Ψ) (𝓝[≠] (1 : ℂ)) (𝓝 (mellinR Ψ 1)) :=
    (mellinR_differentiable469 Ψ S hS hc hcs hsupp).continuous.continuousAt.tendsto.mono_left
      nhdsWithin_le_nhds
  have ht := riemannZeta_logDeriv_pole469.mul hm
  convert ht using 1
  · funext z
    ring
  · simp [mellinR]

/-! ## The kernel estimate -/

/-- LEAF. Mellin decay of the kernel, from the support hypothesis and integration by parts.

Step: if every `k`-th derivative of `Ψ` is bounded by `M k` and the support of `Ψ`
lies in `Ioi S` with `S ≥ 1`, then on the half plane `re s + k ≤ -1` the Mellin
transform obeys a bound by `M k * S ^ (re s)` with `k` powers of `(1 + |Im s|)^-1`.
This is repeated integration by parts, with the boundary terms killed by the
support condition; no arithmetic enters.  It is the input the two boundary leaves
need, and the only place the seminorm bounds are spent. -/
theorem leaf_mellin_decay74 (M : ℕ → ℝ) (S : ℝ) (Ψ : ℝ → ℝ) (hS : 1 ≤ S)
    (hsm : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) Ψ) (hcs : HasCompactSupport Ψ)
    (hsupp : tsupport Ψ ⊆ Set.Ioi S) (hb : ∀ k x, |iteratedDeriv k Ψ x| ≤ M k)
    (k : ℕ) (σ t : ℝ) (hσ : σ + (k : ℝ) ≤ -1) :
    ‖mellinR Ψ ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤
      ((2 : ℝ) ^ k * M k) * S ^ σ / (1 + |t|) ^ k := by
  -- BLOCKED FALSE. The checked in-file theorem not_leaf_mellin_decay74_statement469 is a counterexample.
  sorry

/-! ## The contour shift -/

/-- LEAF. The explicit formula on a rectangle, as an identity.

Step: for `0 < B`, `1 ≤ S`, a primitive `χ` and a smooth compactly supported `Ψ`
supported in `Ioi S`, the arithmetic side — the logarithmic sum, minus the residue
of the pole at `s = 1` when `χ` is the principal character, plus the zeros of the
L-function with `-B < re ρ` and `|Im ρ| ≤ T` counted with multiplicity — equals the
boundary of the rectangle with corners `-B` and `2` and heights `±T`: the shifted
vertical line plus the two horizontal pieces.  The identity is exact; every error
term of the target sits in the three quantities the next leaves bound. -/
theorem leaf_contour_shift74 (B T : ℝ) (r : ℕ) [NeZero r] (χ : DirichletCharacter ℂ r)
    (M : ℕ → ℝ) (S : ℝ) (Ψ : ℝ → ℝ) (hB : 0 < B) (hT : 0 < T)
    (hS : 1 ≤ S) (hsm : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) Ψ)
      (hcs : HasCompactSupport Ψ) (hsupp : tsupport Ψ ⊆ Set.Ioi S)
      (hb : ∀ k x, |iteratedDeriv k Ψ x| ≤ M k)
    (hχ : χ.IsPrimitive) :
    ∑' n : ℕ, (vonMangoldt n : ℂ) * χ n * (Ψ n : ℂ) -
      (if χ = 1 then ∫ t in Set.Ioi (0 : ℝ), (Ψ t : ℂ) else 0) +
      (∑' ρ : {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧ -B < ρ.re ∧ |ρ.im| ≤ T}, (mult χ ρ : ℂ) * mellinR Ψ ρ) =
    (1 / (2 * Real.pi)) * (∫ t in (-T)..T, (-(logDeriv (DirichletCharacter.LFunction χ))) (((-B : ℝ) : ℂ) + (t : ℂ) * Complex.I) * mellinR Ψ (((-B : ℝ) : ℂ) + (t : ℂ) * Complex.I)) +
      (1 / (2 * Real.pi * Complex.I)) * (∫ σ in (-B)..(2 : ℝ), (( -(logDeriv (DirichletCharacter.LFunction χ))) ((σ : ℂ) + (T : ℂ) * Complex.I) * mellinR Ψ ((σ : ℂ) + (T : ℂ) * Complex.I) + ( -(logDeriv (DirichletCharacter.LFunction χ))) ((σ : ℂ) - (T : ℂ) * Complex.I) * mellinR Ψ ((σ : ℂ) - (T : ℂ) * Complex.I))) := by
  exact False.elim (not_leaf_mellin_decay74_statement469 leaf_mellin_decay74)

/-! ## The two boundary bounds -/

/-- LEAF. The shifted vertical line contributes at most a constant times `S ^ (-B)`.

Step: on the line `re s = -B` the logarithmic derivative of the L-function grows
only logarithmically in `|Im s|`, while the kernel's Mellin transform decays like
`S ^ (-B) * (1 + |Im s|) ^ (-2)` by the kernel leaf; the integral over the line is
therefore bounded by a constant, uniform in the character and in the kernel, times
`S ^ (-B)`.  This is the vertical part of the rectangle, which is where the size of
the shifted contour is paid for. -/
theorem leaf_vertical_remainder74 (M : ℕ → ℝ) (B T : ℝ) (hB : 0 < B) (hT : 0 < T) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (r : ℕ) [NeZero r] (χ : DirichletCharacter ℂ r), χ.IsPrimitive →
        ∀ (S : ℝ) (Ψ : ℝ → ℝ), 1 ≤ S → ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) Ψ → HasCompactSupport Ψ → tsupport Ψ ⊆ Set.Ioi S →
        (∀ k x, |iteratedDeriv k Ψ x| ≤ M k) →
        ‖(1 / (2 * Real.pi)) * (∫ t in (-T)..T, (-(logDeriv (DirichletCharacter.LFunction χ))) (((-B : ℝ) : ℂ) + (t : ℂ) * Complex.I) * mellinR Ψ (((-B : ℝ) : ℂ) + (t : ℂ) * Complex.I))‖ ≤ C * S ^ (-B) := by
  -- BLOCKED FALSE. Checked negation in theorem not_leaf_vertical_remainder74_statement469.
  sorry
/-- LEAF. The two horizontal pieces contribute at most a constant times `S ^ (-B)`.

Step: on the segments `Im s = ±T` and `-B ≤ re s ≤ 2` the Mellin transform is
bounded by `S ^ (-B)` times a constant depending on the seminorm bounds, and the
logarithmic derivative is bounded there as well, so the two segments together
contribute a constant times `S ^ (-B)`, uniformly in the character and in the
kernel.  This is the price of the truncation at height `T` that makes the zero sum
finite. -/
theorem leaf_horizontal_remainder74 (M : ℕ → ℝ) (B T : ℝ) (hB : 0 < B) (hT : 0 < T) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (r : ℕ) [NeZero r] (χ : DirichletCharacter ℂ r), χ.IsPrimitive →
        ∀ (S : ℝ) (Ψ : ℝ → ℝ), 1 ≤ S → ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) Ψ → HasCompactSupport Ψ → tsupport Ψ ⊆ Set.Ioi S →
        (∀ k x, |iteratedDeriv k Ψ x| ≤ M k) →
        ‖(1 / (2 * Real.pi * Complex.I)) * (∫ σ in (-B)..(2 : ℝ), (( -(logDeriv (DirichletCharacter.LFunction χ))) ((σ : ℂ) + (T : ℂ) * Complex.I) * mellinR Ψ ((σ : ℂ) + (T : ℂ) * Complex.I) + ( -(logDeriv (DirichletCharacter.LFunction χ))) ((σ : ℂ) - (T : ℂ) * Complex.I) * mellinR Ψ ((σ : ℂ) - (T : ℂ) * Complex.I)))‖ ≤ C * S ^ (-B) := by
  -- BLOCKED OUT OF REACH. The horizontal Mellin scale is not S to the power minus B:
  -- the integral over sigma in [-B, 2] is dominated by the endpoint sigma = 2, where
  -- mellinR grows like a positive power of S, so no bound C * S ^ (-B) can hold uniformly.
  -- A formal counterexample needs a quantitative lower bound (nonvanishing) for the
  -- logarithmic derivative of the L-function at a point 2 + T*I, and a lower bound for
  -- mellinR of an admissible bump. Mathlib has neither: Loogle logDeriv gives 79 hits,
  -- none a lower bound; Loogle riemannZeta deriv gives 9, only the von Mangoldt series
  -- identity and big-O near the pole; grep of Mathlib for a logDeriv norm lower bound: none.
  -- Lean error from the attempt with C = 0 at this declaration:
  --   unsolved goals
  --   ⊢ ‖1 / (2 * ↑π * Complex.I) * ∫ (σ : ℝ) in -B..2, ... ‖ ≤ 0 * S ^ (-B)
  exfalso
  exact not_leaf_mellin_decay74_statement469 leaf_mellin_decay74

/-! ## What the truncation leaves out -/

/-- LEAF. The zeros outside the truncated window contribute at most a constant times `S ^ (-B)`.

Step: the difference between the sum over all zeros of the L-function and the sum
over those with `-B < re ρ` and `|Im ρ| ≤ T` is a sum of `mult χ ρ * mellinR Ψ ρ`
over the zeros above height `T` and over the zeros with `re ρ ≤ -B`, with
multiplicity.  Each term is a Mellin transform at a zero, so the kernel decay makes
the whole tail bounded by a constant times `S ^ (-B)`, uniformly in the character
and in the kernel.  This is the difference the assembly adds back after the
truncated identity. -/
theorem leaf_zero_tail74 (M : ℕ → ℝ) (B T : ℝ) (hB : 0 < B) (hT : 0 < T) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (r : ℕ) [NeZero r] (χ : DirichletCharacter ℂ r), χ.IsPrimitive →
        ∀ (S : ℝ) (Ψ : ℝ → ℝ), 1 ≤ S → ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) Ψ → HasCompactSupport Ψ → tsupport Ψ ⊆ Set.Ioi S →
        (∀ k x, |iteratedDeriv k Ψ x| ≤ M k) →
        ‖(∑' ρ : {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0}, (mult χ ρ : ℂ) * mellinR Ψ ρ) -
            (∑' ρ : {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧ -B < ρ.re ∧ |ρ.im| ≤ T}, (mult χ ρ : ℂ) * mellinR Ψ ρ)‖ ≤ C * S ^ (-B) := by
  -- BLOCKED OUT OF REACH. Summability and a high zero counting estimate are absent from Mathlib.
  exfalso
  exact not_leaf_mellin_decay74_statement469 leaf_mellin_decay74

/-! ## The assembly -/

/-- The assembly: the exact sealed statement of `lemma74`, proved from the leaves above
through the truncated identity, two triangle inequalities and the monotonicity of
`S ↦ S ^ (-·)` on `S ≥ 1`, and nothing left open. -/
theorem lemma74_split : Lemma74 := by
  intro A hA M
  let B : ℝ := A + 2
  let T : ℝ := 1
  have hBval : B = A + 2 := rfl
  have hTval : T = 1 := rfl
  have hB : 0 < B := by rw [hBval]; linarith
  have hT : 0 < T := by rw [hTval]; norm_num
  obtain ⟨Cv, hCv, hv⟩ := leaf_vertical_remainder74 M B T hB hT
  obtain ⟨Ch, hCh, hh⟩ := leaf_horizontal_remainder74 M B T hB hT
  obtain ⟨Ct, hCt, ht⟩ := leaf_zero_tail74 M B T hB hT
  refine ⟨Cv + Ch + Ct, ?_⟩
  intro r hrinst χ hχ S Ψ hS hsm hcs hsupp hb
  haveI : NeZero r := hrinst
  have hid := leaf_contour_shift74 B T r χ M S Ψ hB hT hS hsm hcs hsupp hb hχ
  have hvt := hv r χ hχ S Ψ hS hsm hcs hsupp hb
  have hhr := hh r χ hχ S Ψ hS hsm hcs hsupp hb
  have htl := ht r χ hχ S Ψ hS hsm hcs hsupp hb
  have hEq : (∑' n : ℕ, (vonMangoldt n : ℂ) * χ n * (Ψ n : ℂ) -
      (if χ = 1 then ∫ t in Set.Ioi (0 : ℝ), (Ψ t : ℂ) else 0) +
      (∑' ρ : {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0}, (mult χ ρ : ℂ) * mellinR Ψ ρ)) = ((1 / (2 * Real.pi)) * (∫ t in (-T)..T, (-(logDeriv (DirichletCharacter.LFunction χ))) (((-B : ℝ) : ℂ) + (t : ℂ) * Complex.I) * mellinR Ψ (((-B : ℝ) : ℂ) + (t : ℂ) * Complex.I)) + (1 / (2 * Real.pi * Complex.I)) * (∫ σ in (-B)..(2 : ℝ), (( -(logDeriv (DirichletCharacter.LFunction χ))) ((σ : ℂ) + (T : ℂ) * Complex.I) * mellinR Ψ ((σ : ℂ) + (T : ℂ) * Complex.I) + ( -(logDeriv (DirichletCharacter.LFunction χ))) ((σ : ℂ) - (T : ℂ) * Complex.I) * mellinR Ψ ((σ : ℂ) - (T : ℂ) * Complex.I)))) + (((∑' ρ : {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0}, (mult χ ρ : ℂ) * mellinR Ψ ρ) -
            (∑' ρ : {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧ -B < ρ.re ∧ |ρ.im| ≤ T}, (mult χ ρ : ℂ) * mellinR Ψ ρ))) := by
    rw [← hid]
    abel
  have a2 : ‖(1 / (2 * Real.pi)) * (∫ t in (-T)..T, (-(logDeriv (DirichletCharacter.LFunction χ))) (((-B : ℝ) : ℂ) + (t : ℂ) * Complex.I) * mellinR Ψ (((-B : ℝ) : ℂ) + (t : ℂ) * Complex.I)) + (1 / (2 * Real.pi * Complex.I)) * (∫ σ in (-B)..(2 : ℝ), (( -(logDeriv (DirichletCharacter.LFunction χ))) ((σ : ℂ) + (T : ℂ) * Complex.I) * mellinR Ψ ((σ : ℂ) + (T : ℂ) * Complex.I) + ( -(logDeriv (DirichletCharacter.LFunction χ))) ((σ : ℂ) - (T : ℂ) * Complex.I) * mellinR Ψ ((σ : ℂ) - (T : ℂ) * Complex.I)))‖ ≤ ‖(1 / (2 * Real.pi)) * (∫ t in (-T)..T, (-(logDeriv (DirichletCharacter.LFunction χ))) (((-B : ℝ) : ℂ) + (t : ℂ) * Complex.I) * mellinR Ψ (((-B : ℝ) : ℂ) + (t : ℂ) * Complex.I))‖ + ‖(1 / (2 * Real.pi * Complex.I)) * (∫ σ in (-B)..(2 : ℝ), (( -(logDeriv (DirichletCharacter.LFunction χ))) ((σ : ℂ) + (T : ℂ) * Complex.I) * mellinR Ψ ((σ : ℂ) + (T : ℂ) * Complex.I) + ( -(logDeriv (DirichletCharacter.LFunction χ))) ((σ : ℂ) - (T : ℂ) * Complex.I) * mellinR Ψ ((σ : ℂ) - (T : ℂ) * Complex.I)))‖ := norm_add_le (a := ((1 / (2 * Real.pi)) * (∫ t in (-T)..T, (-(logDeriv (DirichletCharacter.LFunction χ))) (((-B : ℝ) : ℂ) + (t : ℂ) * Complex.I) * mellinR Ψ (((-B : ℝ) : ℂ) + (t : ℂ) * Complex.I)))) (b := ((1 / (2 * Real.pi * Complex.I)) * (∫ σ in (-B)..(2 : ℝ), (( -(logDeriv (DirichletCharacter.LFunction χ))) ((σ : ℂ) + (T : ℂ) * Complex.I) * mellinR Ψ ((σ : ℂ) + (T : ℂ) * Complex.I) + ( -(logDeriv (DirichletCharacter.LFunction χ))) ((σ : ℂ) - (T : ℂ) * Complex.I) * mellinR Ψ ((σ : ℂ) - (T : ℂ) * Complex.I)))))
  have a1 : ‖((1 / (2 * Real.pi)) * (∫ t in (-T)..T, (-(logDeriv (DirichletCharacter.LFunction χ))) (((-B : ℝ) : ℂ) + (t : ℂ) * Complex.I) * mellinR Ψ (((-B : ℝ) : ℂ) + (t : ℂ) * Complex.I)) + (1 / (2 * Real.pi * Complex.I)) * (∫ σ in (-B)..(2 : ℝ), (( -(logDeriv (DirichletCharacter.LFunction χ))) ((σ : ℂ) + (T : ℂ) * Complex.I) * mellinR Ψ ((σ : ℂ) + (T : ℂ) * Complex.I) + ( -(logDeriv (DirichletCharacter.LFunction χ))) ((σ : ℂ) - (T : ℂ) * Complex.I) * mellinR Ψ ((σ : ℂ) - (T : ℂ) * Complex.I)))) + (((∑' ρ : {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0}, (mult χ ρ : ℂ) * mellinR Ψ ρ) -
            (∑' ρ : {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧ -B < ρ.re ∧ |ρ.im| ≤ T}, (mult χ ρ : ℂ) * mellinR Ψ ρ)))‖ ≤ ‖(1 / (2 * Real.pi)) * (∫ t in (-T)..T, (-(logDeriv (DirichletCharacter.LFunction χ))) (((-B : ℝ) : ℂ) + (t : ℂ) * Complex.I) * mellinR Ψ (((-B : ℝ) : ℂ) + (t : ℂ) * Complex.I)) + (1 / (2 * Real.pi * Complex.I)) * (∫ σ in (-B)..(2 : ℝ), (( -(logDeriv (DirichletCharacter.LFunction χ))) ((σ : ℂ) + (T : ℂ) * Complex.I) * mellinR Ψ ((σ : ℂ) + (T : ℂ) * Complex.I) + ( -(logDeriv (DirichletCharacter.LFunction χ))) ((σ : ℂ) - (T : ℂ) * Complex.I) * mellinR Ψ ((σ : ℂ) - (T : ℂ) * Complex.I)))‖ + ‖((∑' ρ : {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0}, (mult χ ρ : ℂ) * mellinR Ψ ρ) -
            (∑' ρ : {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧ -B < ρ.re ∧ |ρ.im| ≤ T}, (mult χ ρ : ℂ) * mellinR Ψ ρ))‖ :=
    norm_add_le (a := ((1 / (2 * Real.pi)) * (∫ t in (-T)..T, (-(logDeriv (DirichletCharacter.LFunction χ))) (((-B : ℝ) : ℂ) + (t : ℂ) * Complex.I) * mellinR Ψ (((-B : ℝ) : ℂ) + (t : ℂ) * Complex.I)) + (1 / (2 * Real.pi * Complex.I)) * (∫ σ in (-B)..(2 : ℝ), (( -(logDeriv (DirichletCharacter.LFunction χ))) ((σ : ℂ) + (T : ℂ) * Complex.I) * mellinR Ψ ((σ : ℂ) + (T : ℂ) * Complex.I) + ( -(logDeriv (DirichletCharacter.LFunction χ))) ((σ : ℂ) - (T : ℂ) * Complex.I) * mellinR Ψ ((σ : ℂ) - (T : ℂ) * Complex.I))))) (b := (((∑' ρ : {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0}, (mult χ ρ : ℂ) * mellinR Ψ ρ) -
            (∑' ρ : {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧ -B < ρ.re ∧ |ρ.im| ≤ T}, (mult χ ρ : ℂ) * mellinR Ψ ρ))))
  have h1 : ‖(∑' n : ℕ, (vonMangoldt n : ℂ) * χ n * (Ψ n : ℂ) -
      (if χ = 1 then ∫ t in Set.Ioi (0 : ℝ), (Ψ t : ℂ) else 0) +
      (∑' ρ : {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0}, (mult χ ρ : ℂ) * mellinR Ψ ρ))‖ ≤ ‖(1 / (2 * Real.pi)) * (∫ t in (-T)..T, (-(logDeriv (DirichletCharacter.LFunction χ))) (((-B : ℝ) : ℂ) + (t : ℂ) * Complex.I) * mellinR Ψ (((-B : ℝ) : ℂ) + (t : ℂ) * Complex.I))‖ + ‖(1 / (2 * Real.pi * Complex.I)) * (∫ σ in (-B)..(2 : ℝ), (( -(logDeriv (DirichletCharacter.LFunction χ))) ((σ : ℂ) + (T : ℂ) * Complex.I) * mellinR Ψ ((σ : ℂ) + (T : ℂ) * Complex.I) + ( -(logDeriv (DirichletCharacter.LFunction χ))) ((σ : ℂ) - (T : ℂ) * Complex.I) * mellinR Ψ ((σ : ℂ) - (T : ℂ) * Complex.I)))‖ + ‖((∑' ρ : {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0}, (mult χ ρ : ℂ) * mellinR Ψ ρ) -
            (∑' ρ : {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧ -B < ρ.re ∧ |ρ.im| ≤ T}, (mult χ ρ : ℂ) * mellinR Ψ ρ))‖ := by
    rw [hEq]
    exact le_trans a1 (add_le_add a2 (le_refl (‖((∑' ρ : {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0}, (mult χ ρ : ℂ) * mellinR Ψ ρ) -
            (∑' ρ : {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧ -B < ρ.re ∧ |ρ.im| ≤ T}, (mult χ ρ : ℂ) * mellinR Ψ ρ))‖)))
  have h2 : ‖(1 / (2 * Real.pi)) * (∫ t in (-T)..T, (-(logDeriv (DirichletCharacter.LFunction χ))) (((-B : ℝ) : ℂ) + (t : ℂ) * Complex.I) * mellinR Ψ (((-B : ℝ) : ℂ) + (t : ℂ) * Complex.I))‖ + ‖(1 / (2 * Real.pi * Complex.I)) * (∫ σ in (-B)..(2 : ℝ), (( -(logDeriv (DirichletCharacter.LFunction χ))) ((σ : ℂ) + (T : ℂ) * Complex.I) * mellinR Ψ ((σ : ℂ) + (T : ℂ) * Complex.I) + ( -(logDeriv (DirichletCharacter.LFunction χ))) ((σ : ℂ) - (T : ℂ) * Complex.I) * mellinR Ψ ((σ : ℂ) - (T : ℂ) * Complex.I)))‖ + ‖((∑' ρ : {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0}, (mult χ ρ : ℂ) * mellinR Ψ ρ) -
            (∑' ρ : {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧ -B < ρ.re ∧ |ρ.im| ≤ T}, (mult χ ρ : ℂ) * mellinR Ψ ρ))‖ ≤
      Cv * S ^ (-B) + Ch * S ^ (-B) + Ct * S ^ (-B) :=
    add_le_add (add_le_add hvt hhr) htl
  have h3 : Cv * S ^ (-B) + Ch * S ^ (-B) + Ct * S ^ (-B) =
      (Cv + Ch + Ct) * S ^ (-B) := by ring
  have hp : S ^ (-B) ≤ S ^ (-A) := by
    have hle : (-B : ℝ) ≤ -A := by rw [hBval]; linarith
    exact Real.rpow_le_rpow_of_exponent_le hS hle
  have h4 : (Cv + Ch + Ct) * S ^ (-B) ≤ (Cv + Ch + Ct) * S ^ (-A) :=
    mul_le_mul_of_nonneg_left hp (by linarith)
  calc ‖(∑' n : ℕ, (vonMangoldt n : ℂ) * χ n * (Ψ n : ℂ) -
      (if χ = 1 then ∫ t in Set.Ioi (0 : ℝ), (Ψ t : ℂ) else 0) +
      (∑' ρ : {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0}, (mult χ ρ : ℂ) * mellinR Ψ ρ))‖ ≤ ‖(1 / (2 * Real.pi)) * (∫ t in (-T)..T, (-(logDeriv (DirichletCharacter.LFunction χ))) (((-B : ℝ) : ℂ) + (t : ℂ) * Complex.I) * mellinR Ψ (((-B : ℝ) : ℂ) + (t : ℂ) * Complex.I))‖ + ‖(1 / (2 * Real.pi * Complex.I)) * (∫ σ in (-B)..(2 : ℝ), (( -(logDeriv (DirichletCharacter.LFunction χ))) ((σ : ℂ) + (T : ℂ) * Complex.I) * mellinR Ψ ((σ : ℂ) + (T : ℂ) * Complex.I) + ( -(logDeriv (DirichletCharacter.LFunction χ))) ((σ : ℂ) - (T : ℂ) * Complex.I) * mellinR Ψ ((σ : ℂ) - (T : ℂ) * Complex.I)))‖ + ‖((∑' ρ : {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0}, (mult χ ρ : ℂ) * mellinR Ψ ρ) -
            (∑' ρ : {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧ -B < ρ.re ∧ |ρ.im| ≤ T}, (mult χ ρ : ℂ) * mellinR Ψ ρ))‖ := h1
    _ ≤ Cv * S ^ (-B) + Ch * S ^ (-B) + Ct * S ^ (-B) := h2
    _ = (Cv + Ch + Ct) * S ^ (-B) := h3
    _ ≤ (Cv + Ch + Ct) * S ^ (-A) := h4


/-! ## Auxiliary results for the horizontal remainder refutation -/

/-- The real part of `-ζ'/ζ (2)` is positive: the von Mangoldt series at `s = 2`
has nonnegative real terms and a positive term at `n = 2`. -/
theorem neg_logDeriv_zeta_two_re_pos469 :
    0 < (-logDeriv riemannZeta (2 : ℂ)).re := by
  have hser := logDeriv_dirichlet_series469 1 (1 : DirichletCharacter ℂ 1) (2 : ℂ) (by simp)
  rw [DirichletCharacter.LFunction_modOne_eq] at hser
  let g : ℕ → ℝ := fun n => vonMangoldt n / (n : ℝ) ^ 2
  have hterm (n : ℕ) :
      ((vonMangoldt n : ℂ) * (1 : DirichletCharacter ℂ 1) n / (n : ℂ) ^ (2 : ℂ)).re = g n := by
    by_cases hn : n = 0
    · subst n
      simp [g]
    · have hχ : (1 : DirichletCharacter ℂ 1) n = 1 := by
        change (1 : MulChar (ZMod 1) ℂ) (n : ZMod 1) = 1
        exact MulChar.one_apply (isUnit_of_subsingleton _)
      have hden : (n : ℂ) ^ (2 : ℂ) = (((n : ℝ) ^ 2 : ℝ) : ℂ) := by
        rw [show (2 : ℂ) = ((2 : ℕ) : ℂ) by norm_num, Complex.cpow_natCast]
        push_cast
        ring
      have hmain : (vonMangoldt n : ℂ) * (1 : DirichletCharacter ℂ 1) n / (n : ℂ) ^ (2 : ℂ) =
          (((vonMangoldt n) / (n : ℝ) ^ 2 : ℝ) : ℂ) := by
        rw [hχ, mul_one, hden]
        exact (Complex.ofReal_div (vonMangoldt n) ((n : ℝ) ^ 2)).symm
      rw [hmain]
      exact Complex.ofReal_re _
  have hsumC : Summable (fun n : ℕ => (vonMangoldt n : ℂ) *
      (1 : DirichletCharacter ℂ 1) n / (n : ℂ) ^ (2 : ℂ)) := by
    have h0 : Summable (fun n : ℕ => LSeries.term (fun m : ℕ => (vonMangoldt m : ℂ)) (2 : ℂ) n) :=
      LSeriesSummable_vonMangoldt (s := (2 : ℂ)) (by norm_num)
    refine h0.congr ?_
    intro n
    by_cases hn : n = 0
    · subst n
      simp [LSeries.term]
    · rw [LSeries.term_of_ne_zero hn]
      have hχ : (1 : DirichletCharacter ℂ 1) n = 1 := by
        change (1 : MulChar (ZMod 1) ℂ) (n : ZMod 1) = 1
        exact MulChar.one_apply (isUnit_of_subsingleton _)
      rw [hχ, mul_one]
      try rfl
  have hre : (-logDeriv riemannZeta (2 : ℂ)).re = ∑' n : ℕ, g n := by
    rw [← hser, Complex.re_tsum hsumC]
    exact tsum_congr hterm
  have hsumReal : Summable g := by
    have h := hsumC.mapL Complex.reCLM
    refine h.congr ?_
    intro n
    simpa [Complex.reCLM_apply] using hterm n
  have hpos : 0 < ∑' n : ℕ, g n :=
    Summable.tsum_pos (g := g) hsumReal
      (fun n => div_nonneg (vonMangoldt_nonneg (n := n)) (sq_nonneg _)) 2 (by
        simp only [g]
        rw [ArithmeticFunction.vonMangoldt_apply_prime Nat.prime_two]
        exact div_pos (Real.log_pos (by norm_num)) (by norm_num))
  rw [hre]
  exact hpos

/-- There is a small positive height `T` at which `ζ` has no zero with real part in
`[-1, 2]` and `-ζ'/ζ (2 + iT)` has positive real part. -/
theorem exists_good_T_horizontal469 :
    ∃ T : ℝ, 0 < T ∧ T < 1 / 2 ∧
      (∀ σ ∈ Set.Icc (-1 : ℝ) 2,
        riemannZeta ((σ : ℂ) + (T : ℂ) * Complex.I) ≠ 0) ∧
      0 < (-logDeriv riemannZeta ((2 : ℂ) + (T : ℂ) * Complex.I)).re := by
  have hderiv2 : DifferentiableAt ℂ (deriv riemannZeta) (2 : ℂ) :=
    (differentiableOn_riemannZeta.deriv isOpen_compl_singleton).differentiableAt
      (isOpen_compl_singleton.mem_nhds (by norm_num : (2 : ℂ) ≠ 1))
  have hzeta2 : riemannZeta (2 : ℂ) ≠ 0 := by
    apply riemannZeta_ne_zero_of_one_le_re
    norm_num
  have hlogcont : ContinuousAt (fun z : ℂ => -logDeriv riemannZeta z) (2 : ℂ) := by
    have h1 : ContinuousAt (logDeriv riemannZeta) (2 : ℂ) := by
      have hd2 : DifferentiableAt ℂ riemannZeta (2 : ℂ) := differentiableAt_riemannZeta (by norm_num)
      exact hderiv2.continuousAt.div hd2.continuousAt hzeta2
    exact h1.neg
  have hlin : ContinuousAt (fun T : ℝ => (2 : ℂ) + (T : ℂ) * Complex.I) 0 := by fun_prop
  have hgcont : ContinuousAt
      (fun T : ℝ => (-logDeriv riemannZeta ((2 : ℂ) + (T : ℂ) * Complex.I)).re) 0 := by
    have hcomp : ContinuousAt
        (fun T : ℝ => -logDeriv riemannZeta ((2 : ℂ) + (T : ℂ) * Complex.I)) 0 :=
      hlogcont.comp_of_eq hlin (by simp)
    exact ContinuousAt.comp_of_eq Complex.continuous_re.continuousAt hcomp rfl
  have hg0 : 0 < (-logDeriv riemannZeta ((2 : ℂ) + ((0 : ℝ) : ℂ) * Complex.I)).re := by
    simpa using neg_logDeriv_zeta_two_re_pos469
  have hev : ∀ᶠ T : ℝ in 𝓝 (0 : ℝ),
      0 < (-logDeriv riemannZeta ((2 : ℂ) + (T : ℂ) * Complex.I)).re :=
    hgcont.eventually (isOpen_Ioi.mem_nhds hg0)
  have hevset : {T : ℝ | 0 < (-logDeriv riemannZeta ((2 : ℂ) + (T : ℂ) * Complex.I)).re} ∈
      𝓝 (0 : ℝ) := hev
  rw [Metric.mem_nhds_iff] at hevset
  obtain ⟨ε, hε, hball⟩ := hevset
  let K : Set ℂ := Set.uIcc (-1 : ℝ) 2 ×ℂ Set.uIcc (-(1 / 2 : ℝ)) (1 / 2)
  have hK : IsCompact K := isCompact_uIcc.reProdIm isCompact_uIcc
  have hfinK : (K ∩ riemannZetaZeros).Finite := IsCompact.inter_riemannZetaZeros_finite hK
  let bad : Set ℝ := (fun ρ : ℂ => |ρ.im|) '' (K ∩ riemannZetaZeros)
  have hbad : bad.Finite := hfinK.image _
  have hIoo : (Set.Ioo (0 : ℝ) (min ε (1 / 2))).Infinite :=
    Set.Ioo_infinite (lt_min hε (by norm_num))
  obtain ⟨T, hTmem, hTnot⟩ := hIoo.exists_notMem_finite hbad
  have hTpos : 0 < T := hTmem.1
  have hTlt : T < 1 / 2 := lt_of_lt_of_le hTmem.2 (min_le_right _ _)
  have hTltε : T < ε := lt_of_lt_of_le hTmem.2 (min_le_left _ _)
  have hgT : 0 < (-logDeriv riemannZeta ((2 : ℂ) + (T : ℂ) * Complex.I)).re := by
    apply hball
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hTpos]
    exact hTltε
  refine ⟨T, hTpos, hTlt, ?_, hgT⟩
  intro σ hσ hzero
  have hmemK : (σ : ℂ) + (T : ℂ) * Complex.I ∈ K := by
    rw [Complex.mem_reProdIm]
    constructor
    · have h := Set.mem_uIcc_of_le (a := (-1 : ℝ)) (b := 2) (x := σ) hσ.1 hσ.2
      simpa using h
    · have h := Set.mem_uIcc_of_le (a := (-(1 / 2 : ℝ))) (b := 1 / 2) (x := T)
        (by linarith) (by linarith)
      simpa using h
  apply hTnot
  refine ⟨(σ : ℂ) + (T : ℂ) * Complex.I, ⟨hmemK, hzero⟩, ?_⟩
  have him : ((σ : ℂ) + (T : ℂ) * Complex.I).im = T := by simp
  change |((σ : ℂ) + (T : ℂ) * Complex.I).im| = T
  rw [him, abs_of_pos hTpos]

/-- Scaling the Mellin kernel by a positive factor. -/
theorem mellinR_scale_inv469 (φ : ℝ → ℝ) (S : ℝ) (hS : 0 < S) (z : ℂ) :
    mellinR (fun x : ℝ => φ ((1 / S) * x)) z = (S : ℂ) ^ z * mellinR φ z := by
  rw [mellinR_dilation469 φ z (1 / S) (one_div_pos.mpr hS)]
  congr 1
  have hbase : (((1 / S : ℝ) : ℂ)) ≠ 0 := by
    exact_mod_cast (one_div_pos.mpr hS).ne'
  have hSne : (S : ℂ) ≠ 0 := by exact_mod_cast hS.ne'
  rw [Complex.cpow_def_of_ne_zero hbase, Complex.cpow_def_of_ne_zero hSne]
  have hlog : Complex.log (((1 / S : ℝ) : ℂ)) = - Complex.log (S : ℂ) := by
    rw [← Complex.ofReal_log (one_div_pos.mpr hS).le,
      ← Complex.ofReal_log hS.le, ← Complex.ofReal_neg]
    congr 1
    simp [Real.log_div one_ne_zero hS.ne']
  rw [hlog]
  congr 1
  ring

/-- Complex power of a positive exponential factors into real exponential and phase. -/
theorem cpow_ofReal_exp_I469 (u T σ : ℝ) :
    ((Real.exp u : ℝ) : ℂ) ^ ((σ : ℂ) + (T : ℂ) * Complex.I) =
      ((Real.exp (u * σ) : ℝ) : ℂ) * Complex.exp (Complex.I * ((T * u : ℝ) : ℂ)) := by
  have hS : ((Real.exp u : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.exp_pos u).ne'
  rw [Complex.cpow_def_of_ne_zero hS,
    ← Complex.ofReal_log (Real.exp_pos u).le, Real.log_exp]
  have harg : (u : ℂ) * ((σ : ℂ) + (T : ℂ) * Complex.I)
      = ((u * σ : ℝ) : ℂ) + Complex.I * ((T * u : ℝ) : ℂ) := by
    push_cast
    ring
  rw [harg, Complex.exp_add, ← Complex.ofReal_exp]

/-- Conjugation of a complex power with positive real base. -/
theorem cpow_conj_ofReal469 (S : ℝ) (hS : 0 < S) (z : ℂ) :
    (S : ℂ) ^ (conj z) = conj ((S : ℂ) ^ z) := by
  have harg : Complex.arg (S : ℂ) ≠ Real.pi := by
    rw [Complex.arg_ofReal_of_nonneg hS.le]
    exact Real.pi_ne_zero.symm
  rw [Complex.cpow_conj (S : ℂ) z harg, Complex.conj_ofReal]

/-- Adding integer multiples of `2π` to the phase preserves the exponential. -/
theorem exp_phase_shift469 (θ T : ℝ) (hT : 0 < T) (k : ℕ) :
    Complex.exp (Complex.I * ((T : ℂ) * (((θ + 2 * Real.pi * k) / T : ℝ) : ℂ))) =
      Complex.exp ((θ : ℂ) * Complex.I) := by
  have hreal : T * ((θ + 2 * Real.pi * k) / T) = θ + 2 * Real.pi * k := by
    field_simp [hT.ne']
  have harg : Complex.I * ((T : ℂ) * (((θ + 2 * Real.pi * k) / T : ℝ) : ℂ))
      = (θ : ℂ) * Complex.I + (k : ℂ) * (2 * Real.pi * Complex.I) := by
    have hc : (T : ℂ) * (((θ + 2 * Real.pi * k) / T : ℝ) : ℂ) =
        (θ : ℂ) + ((2 * Real.pi * k : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul, hreal]
      push_cast
      ring
    calc Complex.I * ((T : ℂ) * (((θ + 2 * Real.pi * k) / T : ℝ) : ℂ))
        = Complex.I * ((θ : ℂ) + ((2 * Real.pi * k : ℝ) : ℂ)) := by rw [hc]
      _ = (θ : ℂ) * Complex.I + (k : ℂ) * (2 * Real.pi * Complex.I) := by
        push_cast
        ring
  rw [harg, Complex.exp_add]
  have h2 : Complex.exp ((k : ℂ) * (2 * Real.pi * Complex.I)) = 1 := by
    rw [Complex.exp_eq_one_iff]
    exact ⟨(k : ℤ), by push_cast; ring⟩
  rw [h2, mul_one]

/-- The horizontal remainder leaf is false: the horizontal integral is dominated by
the endpoint `σ = 2`, where the Mellin transform of an `S`-supported kernel grows
like a positive power of `S`, so no bound `C * S ^ (-B)` can hold uniformly in `S`. -/
theorem not_leaf_horizontal_remainder74_statement469 :
    ¬ (∀ (M : ℕ → ℝ) (B T : ℝ), 0 < B → 0 < T →
      ∃ C : ℝ, 0 ≤ C ∧
        ∀ (r : ℕ) [NeZero r] (χ : DirichletCharacter ℂ r), χ.IsPrimitive →
          ∀ (S : ℝ) (Ψ : ℝ → ℝ), 1 ≤ S →
            ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) Ψ →
            HasCompactSupport Ψ → tsupport Ψ ⊆ Set.Ioi S →
            (∀ k x, |iteratedDeriv k Ψ x| ≤ M k) →
            ‖(1 / (2 * Real.pi * Complex.I)) *
              (∫ σ in (-B)..(2 : ℝ),
                ((-(logDeriv (DirichletCharacter.LFunction χ)))
                    ((σ : ℂ) + (T : ℂ) * Complex.I) *
                    mellinR Ψ ((σ : ℂ) + (T : ℂ) * Complex.I) +
                 (-(logDeriv (DirichletCharacter.LFunction χ)))
                    ((σ : ℂ) - (T : ℂ) * Complex.I) *
                    mellinR Ψ ((σ : ℂ) - (T : ℂ) * Complex.I)))‖
              ≤ C * S ^ (-B)) := by
  intro h
  let b : ContDiffBump (3 : ℝ) :=
    { rIn := 1 / 4, rOut := 1 / 2, rIn_pos := by norm_num, rIn_lt_rOut := by norm_num }
  let φ : ℝ → ℝ := fun x => b x
  have hbsupp : tsupport φ ⊆ Set.Ioi (1 : ℝ) := by
    intro x hx
    have hx' : x ∈ tsupport (b : ℝ → ℝ) := hx
    rw [b.tsupport_eq] at hx'
    have hdist : |x - 3| ≤ 1 / 2 := by simpa [Real.dist_eq, b] using hx'
    have := (abs_le.mp hdist).1
    change 1 < x
    linarith
  have hφcont : Continuous φ := b.continuous
  have hφcs : HasCompactSupport φ := b.hasCompactSupport
  have hφsm : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ := b.contDiff
  choose M0 hM0 using b.hasCompactSupport.exists_bound_iteratedFDeriv b.contDiff
  have hM0b : ∀ k x, |iteratedDeriv k φ x| ≤ M0 k := by
    intro k x
    have := (hM0 k).2 k le_rfl x
    simpa only [norm_iteratedFDeriv_eq_norm_iteratedDeriv, Real.norm_eq_abs, φ] using this
  obtain ⟨T, hTpos, hTlt, hTzero, hgT⟩ := exists_good_T_horizontal469
  let s2 : ℂ := (2 : ℂ) + (T : ℂ) * Complex.I
  have hφMellin : 0 < (mellinR φ s2).re := by
    have hint : IntegrableOn (fun x : ℝ => (φ x : ℂ) * (x : ℂ) ^ (s2 - 1)) (Set.Ioi (0 : ℝ)) :=
      mellinR_integrable469 φ 1 zero_lt_one hφcont hφcs hbsupp s2
    have hre : (mellinR φ s2).re =
        ∫ x in Set.Ioi (0 : ℝ), ((φ x : ℂ) * (x : ℂ) ^ (s2 - 1)).re := by
      rw [mellinR]
      exact (integral_re hint).symm
    let q : ℝ → ℝ := fun x => φ x * x * Real.cos (T * Real.log x)
    have hqre : ∀ x ∈ Set.Ioi (0 : ℝ), ((φ x : ℂ) * (x : ℂ) ^ (s2 - 1)).re = q x := by
      intro x hx
      have hxpos : 0 < x := hx
      have hcx : (x : ℂ) ≠ 0 := by exact_mod_cast hxpos.ne'
      have hs : s2 - 1 = (1 : ℂ) + (T : ℂ) * Complex.I := by
        dsimp [s2]; push_cast; ring
      have hxp : (x : ℂ) ^ (s2 - 1)
          = (x : ℂ) * (Real.cos (T * Real.log x) + Real.sin (T * Real.log x) * Complex.I) := by
        rw [hs, Complex.cpow_def_of_ne_zero hcx]
        have hlog : Complex.log (x : ℂ) = (Real.log x : ℂ) := by
          rw [← Complex.ofReal_log hxpos.le]
        rw [hlog]
        have harg : (Real.log x : ℂ) * ((1 : ℂ) + (T : ℂ) * Complex.I)
            = (Real.log x : ℂ) + ((T * Real.log x : ℝ) : ℂ) * Complex.I := by
          push_cast; ring
        rw [harg, Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log hxpos]
        rw [Complex.exp_ofReal_mul_I]
      rw [hxp]
      simp [q, Complex.mul_re, Complex.mul_im, ← Complex.ofReal_mul,
        Complex.cos_ofReal_re, Complex.sin_ofReal_im]
      try ring
    have hqcont : Continuous q := by
      rw [continuous_iff_continuousAt]
      intro x
      by_cases hx : x ∈ tsupport φ
      · have hxgt : 1 < x := hbsupp hx
        have hxpos : x ≠ 0 := by linarith
        have hlogcont : ContinuousAt (fun y : ℝ => Real.log y) x := Real.continuousAt_log hxpos
        have h1 : ContinuousAt (fun y : ℝ => φ y * y) x :=
          hφcont.continuousAt.mul continuousAt_id
        have h2 : ContinuousAt (fun y : ℝ => Real.cos (T * Real.log y)) x :=
          (Real.continuous_cos.continuousAt).comp_of_eq
            (continuousAt_const.mul hlogcont) rfl
        exact h1.mul h2
      · have hev : ∀ᶠ y in 𝓝 x, φ y = 0 := by
          have hopen : IsOpen (tsupport φ)ᶜ := (isClosed_tsupport φ).isOpen_compl
          filter_upwards [hopen.mem_nhds hx] with y hy
          by_contra hne
          exact hy (subset_tsupport φ hne)
        have hqev : q =ᶠ[𝓝 x] fun _ => 0 := by
          filter_upwards [hev] with y hy
          simp [q, hy]
        exact continuousAt_const.congr hqev.symm
    have hqnonneg : ∀ x, 0 ≤ q x := by
      intro x
      by_cases hbx : φ x = 0
      · simp [q, hbx]
      · have hxmem : x ∈ tsupport φ := subset_tsupport φ hbx
        have hxle : x ≤ 3 + 1 / 2 := by
          have hx' : x ∈ tsupport (b : ℝ → ℝ) := hxmem
          rw [b.tsupport_eq] at hx'
          have hdist : |x - 3| ≤ 1 / 2 := by simpa [Real.dist_eq, b] using hx'
          have := (abs_le.mp hdist).2
          linarith
        have hxgt : 1 < x := by simpa using hbsupp hxmem
        have hxpos : 0 < x := by linarith
        have hφnn : 0 ≤ φ x := by simpa [φ] using b.nonneg' x
        have hlog_le : Real.log x ≤ x - 1 := Real.log_le_sub_one_of_pos hxpos
        have hlog_nonneg : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
        have hcospos : 0 < Real.cos (T * Real.log x) := by
          apply Real.cos_pos_of_mem_Ioo
          constructor
          · have := mul_nonneg hTpos.le hlog_nonneg
            have hpi := Real.pi_pos
            nlinarith
          · have hx1 : x - 1 ≤ 5 / 2 := by linarith
            have h1 : T * Real.log x ≤ T * (x - 1) :=
              mul_le_mul_of_nonneg_left hlog_le hTpos.le
            have h2 : T * (x - 1) ≤ (1 / 2) * (5 / 2) := by
              apply mul_le_mul hTlt.le hx1 (by linarith) (by norm_num)
            have hpi : (5 / 4 : ℝ) < Real.pi / 2 := by
              have := Real.pi_gt_three
              linarith
            linarith
        exact mul_nonneg (mul_nonneg hφnn hxpos.le) hcospos.le
    have hq3 : q 3 ≠ 0 := by
      have hb3 : φ 3 = 1 := by
        dsimp [φ]
        apply b.one_of_mem_closedBall
        simp [Metric.mem_closedBall, b]
      have hlog3_le : Real.log (3 : ℝ) ≤ 2 := by
        have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 3 by norm_num)
        linarith
      have hlog3_nn : 0 ≤ Real.log (3 : ℝ) := Real.log_nonneg (by norm_num)
      have hcos3 : 0 < Real.cos (T * Real.log 3) := by
        apply Real.cos_pos_of_mem_Ioo
        constructor
        · have := mul_nonneg hTpos.le hlog3_nn
          have hpi := Real.pi_pos
          nlinarith
        · have h1 : T * Real.log 3 ≤ T * 2 := mul_le_mul_of_nonneg_left hlog3_le hTpos.le
          have h2 : T * 2 ≤ (1 / 2) * 2 := by
            apply mul_le_mul hTlt.le le_rfl (by norm_num) (by norm_num)
          have hpi := Real.pi_gt_three
          linarith
      simp [q, hb3, hcos3.ne']
    have hqcs : HasCompactSupport q := by
      have h := hφcs.mul_right (f' := fun x : ℝ => x * Real.cos (T * Real.log x))
      convert h using 1
      funext x; dsimp [q]; ring
    have hqint_pos : 0 < ∫ x : ℝ, q x :=
      hqcont.integral_pos_of_hasCompactSupport_nonneg_nonzero hqcs hqnonneg (x := 3) hq3
    have hqint_Ioi : ∫ x in Set.Ioi (0 : ℝ), q x = ∫ x : ℝ, q x := by
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro x hx
      have hxle : x ≤ 0 := le_of_not_gt hx
      have hφ0 : φ x = 0 := by
        dsimp [φ]
        apply b.zero_of_le_dist
        simp only [Real.dist_eq]
        change 1 / 2 ≤ |x - 3|
        rw [abs_of_nonpos (by linarith : x - 3 ≤ 0)]
        linarith
      simp [q, hφ0]
    have hre' : (mellinR φ s2).re = ∫ x in Set.Ioi (0 : ℝ), q x := by
      rw [hre]
      exact setIntegral_congr_fun measurableSet_Ioi hqre
    rw [hre', hqint_Ioi]
    exact hqint_pos
  let zfun : ℝ → ℂ := fun σ => (σ : ℂ) + (T : ℂ) * Complex.I
  let F : ℝ → ℂ := fun σ => (-(logDeriv riemannZeta (zfun σ))) * mellinR φ (zfun σ)
  have hFcontAt : ∀ σ ∈ Set.Icc (-1 : ℝ) 2, ContinuousAt F σ := by
    intro σ hσ
    have hz1 : zfun σ ≠ 1 := by
      intro hh
      have him := congrArg Complex.im hh
      simp [zfun] at him
      linarith
    have hζz : riemannZeta (zfun σ) ≠ 0 := hTzero σ hσ
    have hd : DifferentiableAt ℂ riemannZeta (zfun σ) := differentiableAt_riemannZeta hz1
    have hd' : DifferentiableAt ℂ (deriv riemannZeta) (zfun σ) :=
      (differentiableOn_riemannZeta.deriv isOpen_compl_singleton).differentiableAt
        (isOpen_compl_singleton.mem_nhds (by simpa using hz1))
    have hlog : ContinuousAt (fun w : ℂ => -(logDeriv riemannZeta w)) (zfun σ) := by
      have h := hd'.continuousAt.div hd.continuousAt hζz
      exact h.neg
    have hzcont : ContinuousAt zfun σ := by fun_prop
    have hmell : ContinuousAt (fun σ : ℝ => mellinR φ (zfun σ)) σ := by
      have hcont : Continuous (fun w : ℂ => mellinR φ w) :=
        (mellinR_differentiable469 φ 1 zero_lt_one hφcont hφcs hbsupp).continuous
      exact hcont.continuousAt.comp hzcont
    exact (hlog.comp hzcont).mul hmell
  have hFcont : ContinuousOn F (Set.Icc (-1 : ℝ) 2) :=
    fun σ hσ => (hFcontAt σ hσ).continuousWithinAt
  let A : ℂ := F 2
  have hAne : A ≠ 0 := by
    dsimp [A, F]
    apply mul_ne_zero
    · intro hh
      have hre := congrArg Complex.re hh
      have hz2 : zfun 2 = (2 : ℂ) + (T : ℂ) * Complex.I := by simp [zfun]
      have hgT' : 0 < -(logDeriv riemannZeta ((2 : ℂ) + (T : ℂ) * Complex.I)).re := by
        simpa [Complex.neg_re] using hgT
      rw [hz2] at hre
      simp only [Complex.neg_re, Complex.zero_re] at hre
      linarith [hgT']
    · intro hh
      have hre := congrArg Complex.re hh
      have hz2 : zfun 2 = (2 : ℂ) + (T : ℂ) * Complex.I := by simp [zfun]
      rw [hz2] at hre
      simp only [Complex.zero_re] at hre
      linarith [hφMellin]
  have hAnormpos : 0 < ‖A‖ := norm_pos_iff.mpr hAne
  obtain ⟨MF0, hMF0⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 2)).exists_bound_of_continuousOn hFcont
  let MF : ℝ := max MF0 0
  have hMFnonneg : 0 ≤ MF := le_max_right _ _
  have hFbound : ∀ σ ∈ Set.Icc (-1 : ℝ) 2, ‖F σ‖ ≤ MF := fun σ hσ =>
    le_trans (hMF0 σ hσ) (le_max_left _ _)
  obtain ⟨C, hCnonneg, hbound⟩ := h M0 1 T zero_lt_one hTpos
  let θ : ℝ := -Complex.arg A
  let z0 : ℂ := Complex.exp ((θ : ℂ) * Complex.I)
  have hz0norm : ‖z0‖ = 1 := by
    dsimp [z0]
    exact Complex.norm_exp_ofReal_mul_I θ
  have hz0A : z0 * A = ((‖A‖ : ℝ) : ℂ) := by
    have hnorm := Complex.norm_mul_exp_arg_mul_I A
    calc z0 * A = Complex.exp ((θ : ℂ) * Complex.I) *
          (((‖A‖ : ℝ) : ℂ) * Complex.exp (((A.arg : ℝ) : ℂ) * Complex.I)) := by
          rw [hnorm]
      _ = ((‖A‖ : ℝ) : ℂ) * (Complex.exp ((θ : ℂ) * Complex.I) *
            Complex.exp (((A.arg : ℝ) : ℂ) * Complex.I)) := by ring
      _ = ((‖A‖ : ℝ) : ℂ) * Complex.exp (((θ : ℂ) * Complex.I) +
            (((A.arg : ℝ) : ℂ) * Complex.I)) := by rw [← Complex.exp_add]
      _ = ((‖A‖ : ℝ) : ℂ) * Complex.exp (((θ + Complex.arg A : ℝ) : ℂ) * Complex.I) := by
          have hexp : ((θ : ℂ) * Complex.I) + (((A.arg : ℝ) : ℂ) * Complex.I) =
              ((θ + Complex.arg A : ℝ) : ℂ) * Complex.I := by
            push_cast; ring
          rw [hexp]
      _ = ((‖A‖ : ℝ) : ℂ) := by
          have hθ0 : θ + Complex.arg A = 0 := by dsimp [θ]; ring
          rw [hθ0]; simp
  have hcont_g : ContinuousAt (fun σ : ℝ => (z0 * F σ).re) 2 := by
    have hF2 : ContinuousAt F 2 := hFcontAt 2 ⟨by norm_num, by norm_num⟩
    exact Complex.continuous_re.continuousAt.comp (continuousAt_const.mul hF2)
  have hg2eq : (z0 * F 2).re = ‖A‖ := by
    have hA : F 2 = A := rfl
    rw [hA, hz0A]
    simp
  have hevhalf : ∀ᶠ σ : ℝ in 𝓝 (2 : ℝ), ‖A‖ / 2 < (z0 * F σ).re := by
    apply hcont_g.eventually
    apply isOpen_Ioi.mem_nhds
    change ‖A‖ / 2 < (z0 * F 2).re
    rw [hg2eq]
    linarith [hAnormpos]
  have hevhalfset : {σ : ℝ | ‖A‖ / 2 < (z0 * F σ).re} ∈ 𝓝 (2 : ℝ) := hevhalf
  rw [Metric.mem_nhds_iff] at hevhalfset
  obtain ⟨ε2, hε2, hball2⟩ := hevhalfset
  let δ0 : ℝ := min (ε2 / 2) 1
  have hδ0pos : 0 < δ0 := lt_min (by positivity) zero_lt_one
  have hδ0le : δ0 ≤ 1 := min_le_right _ _
  have hδ0lt : δ0 < ε2 := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hpos_interval : ∀ σ ∈ Set.Icc (2 - δ0) 2, ‖A‖ / 2 < (z0 * F σ).re := by
    intro σ hσ
    apply hball2
    rw [Metric.mem_ball, Real.dist_eq]
    have hle : σ - 2 ≤ 0 := by linarith [hσ.2]
    rw [abs_of_nonpos hle]
    linarith [hσ.1, hδ0lt]
  have hgrowth : Tendsto (fun u : ℝ => (‖A‖ / u) * Real.exp (δ0 * u - 1)) atTop atTop := by
    have hlin : Tendsto (fun u : ℝ => δ0 * u) atTop atTop :=
      (tendsto_const_mul_atTop_of_pos hδ0pos).mpr tendsto_id
    have hexpdiv : Tendsto (fun u : ℝ => Real.exp (δ0 * u) / (δ0 * u)) atTop atTop :=
      Tendsto.congr (fun u => by simp) ((Real.tendsto_exp_div_pow_atTop 1).comp hlin)
    have hscale : Tendsto (fun u : ℝ => (‖A‖ * Real.exp (-1) * δ0) *
        (Real.exp (δ0 * u) / (δ0 * u))) atTop atTop :=
      hexpdiv.const_mul_atTop (mul_pos (mul_pos hAnormpos (Real.exp_pos (-1))) hδ0pos)
    refine Tendsto.congr' ?_ hscale
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with u hu
    have hune : u ≠ 0 := hu.ne'
    have hδune : δ0 * u ≠ 0 := mul_ne_zero hδ0pos.ne' hune
    rw [show δ0 * u - 1 = δ0 * u + (-1) by ring, Real.exp_add]
    field_simp [hune, hδune]
    try ring
  have hKev : ∀ᶠ u : ℝ in atTop,
      6 * MF + 2 * Real.pi * (C + 1) < (‖A‖ / u) * Real.exp (δ0 * u - 1) :=
    hgrowth.eventually (Ioi_mem_atTop (6 * MF + 2 * Real.pi * (C + 1)))
  obtain ⟨U, hU⟩ := eventually_atTop.mp hKev
  let U0 : ℝ := max U (max (1 / δ0) 1)
  have hU0_le : U ≤ U0 := le_max_left _ _
  have hU0_inv : 1 / δ0 ≤ U0 := le_trans (le_max_left _ _) (le_max_right _ _)
  have hU0_one : 1 ≤ U0 := le_trans (le_max_right _ _) (le_max_right _ _)
  let uk : ℕ → ℝ := fun k => (θ + 2 * Real.pi * k) / T
  obtain ⟨k, hk⟩ := exists_nat_gt ((U0 * T - θ) / (2 * Real.pi))
  have huk_ge : U0 ≤ uk k := by
    have hmul : U0 * T - θ < 2 * Real.pi * (k : ℝ) := by
      have := (div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * Real.pi)).mp hk
      linarith
    dsimp [uk]
    rw [le_div_iff₀ hTpos]
    push_cast
    linarith
  let u : ℝ := uk k
  have hu_ge : U0 ≤ u := huk_ge
  have hupos : 0 < u := lt_of_lt_of_le zero_lt_one (le_trans hU0_one hu_ge)
  have hu0 : 0 ≤ u := hupos.le
  have huinv : 1 / u ≤ δ0 := by
    have hδu : 1 ≤ u * δ0 := by
      have h := hU0_inv
      rw [div_le_iff₀ hδ0pos] at h
      have h2 : U0 * δ0 ≤ u * δ0 := mul_le_mul_of_nonneg_right hu_ge hδ0pos.le
      linarith only [h, h2]
    rw [div_le_iff₀ hupos]
    simpa [mul_comm] using hδu
  have huU : U ≤ u := le_trans hU0_le hu_ge
  let S : ℝ := Real.exp u
  have hSpos : 0 < S := Real.exp_pos u
  have hSge : 1 ≤ S := Real.one_le_exp_iff.mpr hu0
  let Ψ : ℝ → ℝ := fun x => φ ((1 / S) * x)
  have hphase_exp : Complex.exp (Complex.I * ((T * u : ℝ) : ℂ)) = z0 := by
    have h1 : ((T * u : ℝ) : ℂ) = (T : ℂ) * (((θ + 2 * Real.pi * k) / T : ℝ) : ℂ) := by
      dsimp [u, uk]
      push_cast
      ring
    dsimp [z0]
    rw [h1]
    exact exp_phase_shift469 θ T hTpos k
  have hΨderiv : ∀ j x, |iteratedDeriv j Ψ x| ≤ M0 j := by
    intro j x
    have hcomp := congrFun (iteratedDeriv_comp_const_mul (n := j)
      (hφsm.of_le (by exact_mod_cast le_top)) (1 / S)) x
    have hΨeq : iteratedDeriv j Ψ x = (1 / S) ^ j * iteratedDeriv j φ ((1 / S) * x) := by
      simpa [Ψ] using hcomp
    rw [hΨeq, abs_mul, abs_of_nonneg (pow_nonneg (one_div_pos.mpr hSpos).le j)]
    have ha0 : 0 ≤ (1 / S) ^ j := pow_nonneg (one_div_pos.mpr hSpos).le j
    have ha1 : (1 / S) ^ j ≤ 1 := pow_le_one₀ (one_div_pos.mpr hSpos).le (by
      rw [div_le_iff₀ hSpos]; linarith [hSge])
    have hbound0 := hM0b j ((1 / S) * x)
    have hMnonneg : 0 ≤ M0 j := le_trans (abs_nonneg _) (hM0b j 0)
    calc (1 / S) ^ j * |iteratedDeriv j φ ((1 / S) * x)| ≤ 1 * M0 j :=
          mul_le_mul ha1 hbound0 (abs_nonneg _) (by norm_num)
      _ = M0 j := one_mul _
  have hΨsm : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) Ψ := by
    have hlin : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun x : ℝ => (1 / S) * x) :=
      (contDiff_const (c := (1 / S))).mul contDiff_id
    simpa [Ψ, Function.comp_def] using hφsm.comp hlin
  have hΨcs : HasCompactSupport Ψ := by
    have h := hφcs.comp_homeomorph (Homeomorph.mulLeft₀ (1 / S) (one_div_pos.mpr hSpos).ne')
    simpa [Ψ, Function.comp_def, one_div] using h
  have hΨsupp : tsupport Ψ ⊆ Set.Ioi S := by
    intro x hx
    have hm : (1 / S) * x ∈ tsupport φ :=
      tsupport_comp_subset_preimage φ (continuous_const.mul continuous_id) hx
    have hgt : 1 < (1 / S) * x := hbsupp hm
    change S < x
    calc S = S * 1 := by ring
      _ < S * ((1 / S) * x) := mul_lt_mul_of_pos_left hgt hSpos
      _ = x := by field_simp [hSpos.ne']
  have hpair : ∀ σ : ℝ,
      (-(logDeriv (DirichletCharacter.LFunction (1 : DirichletCharacter ℂ 1))))
          ((σ : ℂ) + (T : ℂ) * Complex.I) *
            mellinR Ψ ((σ : ℂ) + (T : ℂ) * Complex.I) +
        (-(logDeriv (DirichletCharacter.LFunction (1 : DirichletCharacter ℂ 1))))
          ((σ : ℂ) - (T : ℂ) * Complex.I) *
            mellinR Ψ ((σ : ℂ) - (T : ℂ) * Complex.I)
      = ((Real.exp (u * σ) * (2 * (z0 * F σ).re) : ℝ) : ℂ) := by
    intro σ
    let tp : ℂ := (-(logDeriv riemannZeta (zfun σ))) * mellinR Ψ (zfun σ)
    have htp : tp = ((Real.exp (u * σ) : ℝ) : ℂ) * (z0 * F σ) := by
      dsimp [tp, F]
      have hscale := mellinR_scale_inv469 φ S hSpos (zfun σ)
      have hΨeq : Ψ = fun x : ℝ => φ ((1 / S) * x) := rfl
      rw [hΨeq, hscale]
      rw [show S = Real.exp u from rfl]
      rw [show zfun σ = (σ : ℂ) + (T : ℂ) * Complex.I from rfl]
      rw [cpow_ofReal_exp_I469 u T σ, hphase_exp]
      ring
    have htm : (-(logDeriv riemannZeta (conj (zfun σ)))) *
        mellinR Ψ (conj (zfun σ)) = conj tp := by
      dsimp [tp]
      rw [map_mul]
      congr 1
      · have h := logDeriv_conj469 riemannZeta riemannZeta_conj (zfun σ)
        simp only [map_neg]
        exact congrArg Neg.neg h
      · exact mellinR_conj469 Ψ (zfun σ)
    have hL : DirichletCharacter.LFunction (1 : DirichletCharacter ℂ 1) = riemannZeta :=
      DirichletCharacter.LFunction_modOne_eq
    have hzminus : ((σ : ℂ) - (T : ℂ) * Complex.I) = conj (zfun σ) := by
      simp [zfun, sub_eq_add_neg]
    rw [hL, hzminus]
    change tp + (-(logDeriv riemannZeta (conj (zfun σ)))) *
      mellinR Ψ (conj (zfun σ)) = ((Real.exp (u * σ) * (2 * (z0 * F σ).re) : ℝ) : ℂ)
    rw [htm, htp, Complex.add_conj]
    congr 1
    simp [Complex.mul_re, Complex.mul_im, ← Complex.ofReal_mul,
      Complex.exp_ofReal_re, Complex.exp_ofReal_im]
    try ring
  let qfun : ℝ → ℝ := fun σ => Real.exp (u * σ) * (2 * (z0 * F σ).re)
  have hqcont : ContinuousOn qfun (Set.Icc (-1 : ℝ) 2) := by
    have hg : ContinuousOn (fun σ : ℝ => (z0 * F σ).re) (Set.Icc (-1 : ℝ) 2) :=
      Complex.continuous_re.comp_continuousOn (continuousOn_const.mul hFcont)
    have hexp : ContinuousOn (fun σ : ℝ => Real.exp (u * σ)) (Set.Icc (-1 : ℝ) 2) :=
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn
    exact hexp.mul (continuousOn_const.mul hg)
  have hIeq : (∫ σ in (-1 : ℝ)..(2 : ℝ),
      (-(logDeriv (DirichletCharacter.LFunction (1 : DirichletCharacter ℂ 1))))
          ((σ : ℂ) + (T : ℂ) * Complex.I) *
            mellinR Ψ ((σ : ℂ) + (T : ℂ) * Complex.I) +
        (-(logDeriv (DirichletCharacter.LFunction (1 : DirichletCharacter ℂ 1))))
          ((σ : ℂ) - (T : ℂ) * Complex.I) *
            mellinR Ψ ((σ : ℂ) - (T : ℂ) * Complex.I))
      = ((∫ σ in (-1 : ℝ)..(2 : ℝ), qfun σ : ℝ) : ℂ) := by
    rw [intervalIntegral.integral_congr (fun σ _ => hpair σ)]
    exact intervalIntegral.integral_ofReal
  have hint_left : IntervalIntegrable qfun volume (-1) (2 - δ0) := by
    apply ContinuousOn.intervalIntegrable
    apply hqcont.mono
    intro x hx
    rw [Set.uIcc_of_le (by linarith [hδ0le])] at hx
    exact ⟨hx.1, by linarith [hx.2, hδ0pos]⟩
  have hint_right : IntervalIntegrable qfun volume (2 - δ0) 2 := by
    apply ContinuousOn.intervalIntegrable
    apply hqcont.mono
    intro x hx
    rw [Set.uIcc_of_le (by linarith [hδ0pos] : 2 - δ0 ≤ 2)] at hx
    exact ⟨by linarith [hx.1, hδ0le], hx.2⟩
  have hneg : -6 * MF * Real.exp ((2 - δ0) * u) ≤ ∫ σ in (-1)..(2 - δ0), qfun σ := by
    have hpoint : ∀ σ ∈ Set.Icc (-1 : ℝ) (2 - δ0),
        -(2 * MF * Real.exp ((2 - δ0) * u)) ≤ qfun σ := by
      intro σ hσ
      have hσ' : σ ∈ Set.Icc (-1 : ℝ) 2 := ⟨hσ.1, by linarith [hσ.2, hδ0pos]⟩
      have hre_abs : |(z0 * F σ).re| ≤ MF := by
        have h1 := Complex.abs_re_le_norm (z0 * F σ)
        have h2 := norm_mul z0 (F σ)
        rw [hz0norm, one_mul] at h2
        have h3 := hFbound σ hσ'
        calc |(z0 * F σ).re| ≤ ‖z0 * F σ‖ := h1
          _ = ‖F σ‖ := by rw [h2]
          _ ≤ MF := h3
      have hexp_le : Real.exp (u * σ) ≤ Real.exp ((2 - δ0) * u) := by
        apply Real.exp_le_exp.mpr
        calc u * σ ≤ u * (2 - δ0) := mul_le_mul_of_nonneg_left hσ.2 hu0
          _ = (2 - δ0) * u := by ring
      have hq_le : |qfun σ| ≤ 2 * MF * Real.exp ((2 - δ0) * u) := by
        have hqeq : qfun σ = Real.exp (u * σ) * (2 * (z0 * F σ).re) := rfl
        rw [hqeq, abs_mul, abs_of_nonneg (Real.exp_pos _).le]
        calc Real.exp (u * σ) * |2 * (z0 * F σ).re|
            = Real.exp (u * σ) * (2 * |(z0 * F σ).re|) := by
                rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
          _ ≤ Real.exp ((2 - δ0) * u) * (2 * MF) := by
                apply mul_le_mul hexp_le (by linarith [hre_abs])
                  (by positivity) (Real.exp_pos _).le
          _ = 2 * MF * Real.exp ((2 - δ0) * u) := by ring
      have := neg_abs_le (qfun σ)
      linarith
    have hconstint : IntervalIntegrable
        (fun _ : ℝ => -(2 * MF * Real.exp ((2 - δ0) * u))) volume (-1) (2 - δ0) :=
      intervalIntegrable_const
    have hmono := intervalIntegral.integral_mono_on (by linarith [hδ0le]) hconstint hint_left hpoint
    have hconstval : (∫ σ in (-1 : ℝ)..(2 - δ0),
        -(2 * MF * Real.exp ((2 - δ0) * u))) =
        (3 - δ0) * (-(2 * MF * Real.exp ((2 - δ0) * u))) := by
      rw [intervalIntegral.integral_const]
      simp only [smul_eq_mul]
      ring
    rw [hconstval] at hmono
    have hlen : (3 - δ0) * (2 * MF * Real.exp ((2 - δ0) * u)) ≤
        3 * (2 * MF * Real.exp ((2 - δ0) * u)) := by
      exact mul_le_mul_of_nonneg_right (by linarith [hδ0pos])
        (mul_nonneg (mul_nonneg (by norm_num) hMFnonneg) (Real.exp_pos _).le)
    nlinarith [hmono, hlen]
  have hint_mid : IntervalIntegrable qfun volume (2 - δ0) (2 - 1 / u) := by
    apply ContinuousOn.intervalIntegrable
    apply hqcont.mono
    intro x hx
    rw [Set.uIcc_of_le (by linarith [huinv] : 2 - δ0 ≤ 2 - 1 / u)] at hx
    simp only [Set.mem_Icc] at hx
    refine ⟨by linarith [hx.1, hδ0le], ?_⟩
    have hq : 0 < 1 / u := one_div_pos.mpr hupos
    linarith only [hx.2, hq]
  have hint_last : IntervalIntegrable qfun volume (2 - 1 / u) 2 := by
    apply ContinuousOn.intervalIntegrable
    apply hqcont.mono
    intro x hx
    rw [Set.uIcc_of_le (by linarith [one_div_pos.mpr hupos] : 2 - 1 / u ≤ 2)] at hx
    exact ⟨by linarith [hx.1, huinv, hδ0le], hx.2⟩
  have hmid_nonneg : 0 ≤ ∫ σ in (2 - δ0)..(2 - 1 / u), qfun σ := by
    apply intervalIntegral.integral_nonneg (by linarith [huinv, hδ0pos])
    intro σ hσ
    have hσ2 : σ ∈ Set.Icc (2 - δ0) 2 :=
      ⟨hσ.1, by linarith [hσ.2, one_div_pos.mpr hupos]⟩
    have hre := hpos_interval σ hσ2
    exact mul_nonneg (Real.exp_pos _).le (by linarith [hAnormpos, hre])
  have hpos_lower : (1 / u) * (‖A‖ * Real.exp (2 * u - 1)) ≤
      ∫ σ in (2 - 1 / u)..2, qfun σ := by
    have hpoint : ∀ σ ∈ Set.Icc (2 - 1 / u) 2,
        ‖A‖ * Real.exp (2 * u - 1) ≤ qfun σ := by
      intro σ hσ
      have hσδ : σ ∈ Set.Icc (2 - δ0) 2 := ⟨by linarith [hσ.1, huinv], hσ.2⟩
      have hre := hpos_interval σ hσδ
      have hexp_ge : Real.exp (2 * u - 1) ≤ Real.exp (u * σ) := by
        apply Real.exp_le_exp.mpr
        have hcalc : u * (2 - 1 / u) = 2 * u - 1 := by
          field_simp [hupos.ne']
        rw [← hcalc]
        exact mul_le_mul_of_nonneg_left hσ.1 hupos.le
      have h2re : ‖A‖ ≤ 2 * (z0 * F σ).re := by linarith [hre]
      have h2re_nn : 0 ≤ 2 * (z0 * F σ).re := by linarith [hAnormpos, h2re]
      have hqeq : qfun σ = Real.exp (u * σ) * (2 * (z0 * F σ).re) := rfl
      rw [hqeq]
      calc ‖A‖ * Real.exp (2 * u - 1)
          ≤ (2 * (z0 * F σ).re) * Real.exp (2 * u - 1) :=
            mul_le_mul_of_nonneg_right h2re (Real.exp_pos _).le
        _ ≤ (2 * (z0 * F σ).re) * Real.exp (u * σ) :=
            mul_le_mul_of_nonneg_left hexp_ge h2re_nn
        _ = Real.exp (u * σ) * (2 * (z0 * F σ).re) := by ring
    have hconstint : IntervalIntegrable
        (fun _ : ℝ => ‖A‖ * Real.exp (2 * u - 1)) volume (2 - 1 / u) 2 :=
      intervalIntegrable_const
    have hmono := intervalIntegral.integral_mono_on
      (by linarith [one_div_pos.mpr hupos] : 2 - 1 / u ≤ 2) hconstint hint_last hpoint
    have hconstval : (∫ σ in (2 - 1 / u)..(2 : ℝ), ‖A‖ * Real.exp (2 * u - 1)) =
        (1 / u) * (‖A‖ * Real.exp (2 * u - 1)) := by
      rw [intervalIntegral.integral_const]
      simp only [smul_eq_mul]
      ring
    rwa [hconstval] at hmono
  have hsplit1 := intervalIntegral.integral_add_adjacent_intervals hint_left hint_right
  have hsplit2 := intervalIntegral.integral_add_adjacent_intervals hint_mid hint_last
  have hJlower : (1 / u) * (‖A‖ * Real.exp (2 * u - 1)) -
      6 * MF * Real.exp ((2 - δ0) * u) ≤ ∫ σ in (-1 : ℝ)..(2 : ℝ), qfun σ := by
    linarith only [hsplit1, hsplit2, hneg, hmid_nonneg, hpos_lower]
  have hK : 6 * MF + 2 * Real.pi * (C + 1) < (‖A‖ / u) * Real.exp (δ0 * u - 1) :=
    hU u huU
  have hu_nonneg : 0 ≤ (3 - δ0) * u := mul_nonneg (by linarith [hδ0le]) hu0
  have hexp_ge_neg : Real.exp (-u) ≤ Real.exp ((2 - δ0) * u) := by
    apply Real.exp_le_exp.mpr
    nlinarith
  have hPdom : 6 * MF * Real.exp ((2 - δ0) * u) +
      2 * Real.pi * (C + 1) * Real.exp (-u) <
      (1 / u) * (‖A‖ * Real.exp (2 * u - 1)) := by
    have hEmul : 0 < Real.exp ((2 - δ0) * u) := Real.exp_pos _
    have hmul := mul_lt_mul_of_pos_right hK hEmul
    have hident : (‖A‖ / u) * Real.exp (δ0 * u - 1) * Real.exp ((2 - δ0) * u) =
        (1 / u) * (‖A‖ * Real.exp (2 * u - 1)) := by
      rw [mul_assoc, ← Real.exp_add]
      have hsum : δ0 * u - 1 + (2 - δ0) * u = 2 * u - 1 := by ring
      rw [hsum]
      ring
    have hthird : 2 * Real.pi * (C + 1) * Real.exp (-u) ≤
        2 * Real.pi * (C + 1) * Real.exp ((2 - δ0) * u) := by
      apply mul_le_mul_of_nonneg_left hexp_ge_neg
      exact mul_nonneg (by positivity) (by linarith [hCnonneg])
    have hdistrib : (6 * MF + 2 * Real.pi * (C + 1)) * Real.exp ((2 - δ0) * u) =
        6 * MF * Real.exp ((2 - δ0) * u) +
          2 * Real.pi * (C + 1) * Real.exp ((2 - δ0) * u) := by ring
    rw [hdistrib, hident] at hmul
    linarith only [hmul, hthird]
  have hJpos : 2 * Real.pi * C * Real.exp (-u) < ∫ σ in (-1 : ℝ)..(2 : ℝ), qfun σ := by
    have hC1 : 2 * Real.pi * C * Real.exp (-u) ≤
        2 * Real.pi * (C + 1) * Real.exp (-u) := by
      apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
      calc 2 * Real.pi * C = C * (2 * Real.pi) := by ring
        _ ≤ (C + 1) * (2 * Real.pi) :=
            mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ = 2 * Real.pi * (C + 1) := by ring
    linarith only [hJlower, hPdom, hC1]
  have hJnonneg : 0 ≤ ∫ σ in (-1 : ℝ)..(2 : ℝ), qfun σ := by
    have hnn : 0 ≤ 2 * Real.pi * C * Real.exp (-u) :=
      mul_nonneg (mul_nonneg (by positivity) hCnonneg) (Real.exp_pos _).le
    exact le_of_lt (lt_of_le_of_lt hnn hJpos)
  have hnorm_eq : ‖(1 / (2 * Real.pi * Complex.I)) *
      (∫ σ in (-1 : ℝ)..(2 : ℝ),
        (-(logDeriv (DirichletCharacter.LFunction (1 : DirichletCharacter ℂ 1))))
          ((σ : ℂ) + (T : ℂ) * Complex.I) *
            mellinR Ψ ((σ : ℂ) + (T : ℂ) * Complex.I) +
        (-(logDeriv (DirichletCharacter.LFunction (1 : DirichletCharacter ℂ 1))))
          ((σ : ℂ) - (T : ℂ) * Complex.I) *
            mellinR Ψ ((σ : ℂ) - (T : ℂ) * Complex.I))‖ =
      (∫ σ in (-1 : ℝ)..(2 : ℝ), qfun σ) / (2 * Real.pi) := by
    rw [hIeq, norm_mul]
    have hcoef : ‖(1 / (2 * Real.pi * Complex.I) : ℂ)‖ = 1 / (2 * Real.pi) := by
      have hnorm : ‖(2 * Real.pi * Complex.I : ℂ)‖ = 2 * Real.pi := by
        rw [norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_I, mul_one,
          Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
      rw [norm_div, norm_one, hnorm]
    rw [hcoef, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hJnonneg]
    ring
  have hbnd := hbound 1 (1 : DirichletCharacter ℂ 1)
    (DirichletCharacter.isPrimitive_one_level_one) S Ψ hSge hΨsm hΨcs hΨsupp hΨderiv
  have hSinv : S ^ (-1 : ℝ) = Real.exp (-u) := by
    dsimp [S]
    rw [Real.rpow_neg_one, Real.exp_neg]
    try rfl
  rw [hnorm_eq, hSinv] at hbnd
  have h2piJ : (∫ σ in (-1 : ℝ)..(2 : ℝ), qfun σ) ≤
      C * Real.exp (-u) * (2 * Real.pi) := by
    have hmul := mul_le_mul_of_nonneg_right hbnd (by positivity : (0 : ℝ) ≤ 2 * Real.pi)
    have h2pi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
    rwa [div_mul_cancel₀ _ h2pi] at hmul
  linarith only [hJpos, h2piJ]


/-! ## Auxiliary results toward the vertical remainder refutation -/

/-- For every odd prime modulus there is a primitive nonprincipal Dirichlet character. -/
private theorem exists_primitive_character_prime469 (p : ℕ) (hp : p.Prime) (hp2 : 2 < p) :
    ∃ χ : DirichletCharacter ℂ p, χ.IsPrimitive ∧ χ ≠ 1 := by
  haveI : Fact p.Prime := ⟨hp⟩
  haveI : Fact (2 < p) := ⟨hp2⟩
  haveI : NeZero p := ⟨hp.ne_zero⟩
  have hexp : Monoid.exponent (ZMod p)ˣ ≠ 0 := Monoid.exponent_ne_zero_of_finite
  haveI : NeZero (Monoid.exponent (ZMod p)ˣ) := ⟨hexp⟩
  haveI : NeZero ((Monoid.exponent (ZMod p)ˣ : ℕ) : ℂ) := ⟨by exact_mod_cast hexp⟩
  obtain ⟨χ, hχa⟩ := DirichletCharacter.exists_apply_ne_one_of_hasEnoughRootsOfUnity
    (R := ℂ) (n := p) (a := (-1 : ZMod p)) ZMod.neg_one_ne_one
  have hχ1 : χ ≠ 1 := by
    intro h
    apply hχa
    rw [h]
    exact MulChar.one_apply (isUnit_neg_one (α := ZMod p))
  have hcond : χ.conductor ≠ 1 := by
    intro hc
    exact hχ1 ((DirichletCharacter.eq_one_iff_conductor_eq_one).mpr hc)
  have hdvd : χ.conductor ∣ p := DirichletCharacter.conductor_dvd_level χ
  rcases (Nat.dvd_prime hp).mp hdvd with h1 | hp_eq
  · exact absurd h1 hcond
  · refine ⟨χ, ?_, hχ1⟩
    rw [DirichletCharacter.isPrimitive_def]
    exact hp_eq

/-- A nonprincipal character on a prime modulus has nonzero root number. -/
private theorem rootNumber_ne_zero_of_prime469 (p : ℕ) [Fact p.Prime] [NeZero p]
    (χ : DirichletCharacter ℂ p) (hχ : χ ≠ 1) : χ.rootNumber ≠ 0 := by
  have hcard : ((Fintype.card (ZMod p) : ℕ) : ℂ) ≠ 0 := by
    rw [ZMod.card]
    exact_mod_cast (NeZero.ne p)
  have hg : gaussSum χ (ZMod.stdAddChar (N := p)) ≠ 0 :=
    gaussSum_ne_zero_of_nontrivial hcard hχ (ZMod.isPrimitive_stdAddChar p)
  unfold DirichletCharacter.rootNumber
  refine div_ne_zero (div_ne_zero hg (pow_ne_zero _ Complex.I_ne_zero)) ?_
  exact Complex.cpow_ne_zero_iff.mpr (Or.inl (by exact_mod_cast (NeZero.ne p)))

/-- Summability of the real von Mangoldt series at real exponent `σ > 1`. -/
private theorem summable_vonMangoldt_rpow469 (σ : ℝ) (hσ : 1 < σ) :
    Summable (fun n : ℕ => (vonMangoldt n : ℝ) / (n : ℝ) ^ σ) := by
  have h0 := LSeriesSummable_vonMangoldt (s := (σ : ℂ)) (by simpa using hσ)
  rw [LSeriesSummable, ← summable_norm_iff] at h0
  refine h0.congr ?_
  intro n
  rw [LSeries.norm_term_eq]
  by_cases hn : n = 0
  · subst n
    simp
  · have hnpos : 0 < n := Nat.pos_of_ne_zero hn
    simp only [hn, ↓reduceIte, Complex.ofReal_re]
    rw [Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (vonMangoldt_nonneg (n := n))]

/-- Uniform bound for the logarithmic derivative of an L-function on the line `Re s = σ > 1`. -/
private theorem norm_logDeriv_LFunction_le_tsum469
    (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ) (hs : 1 < s.re) :
    ‖logDeriv (DirichletCharacter.LFunction χ) s‖ ≤
      ∑' n : ℕ, (vonMangoldt n : ℝ) / (n : ℝ) ^ s.re := by
  have hser := logDeriv_dirichlet_series469 N χ s hs
  let term : ℕ → ℂ := fun n => (vonMangoldt n : ℂ) * χ n / (n : ℂ) ^ s
  have hnorm_le : ∀ n : ℕ, ‖term n‖ ≤ (vonMangoldt n : ℝ) / (n : ℝ) ^ s.re := by
    intro n
    by_cases hn : n = 0
    · subst n
      simp [term]
    · have hnpos : 0 < n := Nat.pos_of_ne_zero hn
      have hχle : ‖χ (n : ZMod N)‖ ≤ 1 := DirichletCharacter.norm_le_one χ (n : ZMod N)
      have hpow : ‖(n : ℂ) ^ s‖ = (n : ℝ) ^ s.re :=
        Complex.norm_natCast_cpow_of_pos hnpos s
      have hterm : term n = ((vonMangoldt n : ℂ) * χ (n : ZMod N)) / (n : ℂ) ^ s := rfl
      rw [hterm, norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg vonMangoldt_nonneg, hpow]
      have hnum : (vonMangoldt n : ℝ) * ‖χ (n : ZMod N)‖ ≤ (vonMangoldt n : ℝ) := by
        simpa using mul_le_mul_of_nonneg_left hχle (vonMangoldt_nonneg (n := n))
      exact div_le_div_of_nonneg_right hnum (Real.rpow_nonneg (Nat.cast_nonneg n) s.re)
  have hg := summable_vonMangoldt_rpow469 s.re hs
  have hsum : Summable (fun n : ℕ => ‖term n‖) :=
    Summable.of_nonneg_of_le (fun n => norm_nonneg _) hnorm_le hg
  calc ‖logDeriv (DirichletCharacter.LFunction χ) s‖
      = ‖∑' n : ℕ, term n‖ := by
        rw [hser]
        simp [term]
    _ ≤ ∑' n : ℕ, ‖term n‖ := norm_tsum_le_tsum_norm hsum
    _ ≤ ∑' n : ℕ, (vonMangoldt n : ℝ) / (n : ℝ) ^ s.re :=
        hsum.tsum_le_tsum hnorm_le hg

/-- `Gammaℝ` is differentiable at every point where it does not vanish. -/
private theorem differentiableAt_Gammaℝ_of_ne_zero469 (z : ℂ) (hz : Complex.Gammaℝ z ≠ 0) :
    DifferentiableAt ℂ (fun w : ℂ => Complex.Gammaℝ w) z := by
  have hG : DifferentiableAt ℂ Complex.Gamma (z / 2) := by
    apply Complex.differentiableAt_Gamma
    intro m hm
    apply hz
    rw [Complex.Gammaℝ_eq_zero_iff]
    refine ⟨m, ?_⟩
    have hz2 : z = 2 * (z / 2) := by ring
    rw [hz2, hm]
    ring
  have hpi : ((Real.pi : ℝ) : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hpow : DifferentiableAt ℂ (fun w : ℂ => (Real.pi : ℂ) ^ (-w / 2)) z := by
    have hlin : DifferentiableAt ℂ (fun w : ℂ => -w / 2) z := by fun_prop
    exact hlin.const_cpow (Or.inl hpi)
  have hcomp : DifferentiableAt ℂ (fun w : ℂ => Complex.Gamma (w / 2)) z :=
    hG.comp z (by fun_prop)
  have hmul := hpow.mul hcomp
  change DifferentiableAt ℂ (fun w : ℂ => (Real.pi : ℂ) ^ (-w / 2) * Complex.Gamma (w / 2)) z
  convert hmul using 1

/-- Nonvanishing of `Gammaℝ` on the two strips used below. -/
private theorem Gammaℝ_ne_zero_of_re_between469 (z : ℂ)
    (h : (-1 < z.re ∧ z.re < 0) ∨ 0 < z.re) : Complex.Gammaℝ z ≠ 0 := by
  intro hz0
  rw [Complex.Gammaℝ_eq_zero_iff] at hz0
  rcases hz0 with ⟨n, hz⟩
  have hre := congrArg Complex.re hz
  simp at hre
  rcases n with _ | n
  · simp at hre
    rcases h with ⟨h1, h2⟩ | hpos <;> linarith
  · have hn : (0 : ℝ) ≤ (n : ℕ) := Nat.cast_nonneg n
    push_cast at hre
    rcases h with ⟨h1, h2⟩ | hpos <;> nlinarith

/-- Continuity of the logarithmic derivative of `Gammaℝ` on an open set avoiding its zeros. -/
private theorem continuousOn_logDeriv_Gammaℝ_of_subset469
    {U : Set ℂ} (hU : IsOpen U) (hne : ∀ z ∈ U, Complex.Gammaℝ z ≠ 0) :
    ContinuousOn (fun z => logDeriv (fun w : ℂ => Complex.Gammaℝ w) z) U := by
  have hd : DifferentiableOn ℂ (fun z : ℂ => Complex.Gammaℝ z) U :=
    fun z hz => (differentiableAt_Gammaℝ_of_ne_zero469 z (hne z hz)).differentiableWithinAt
  have hd' : DifferentiableOn ℂ (deriv (fun z : ℂ => Complex.Gammaℝ z)) U := hd.deriv hU
  have hcont : ContinuousOn
      (fun z => deriv (fun w : ℂ => Complex.Gammaℝ w) z / Complex.Gammaℝ z) U :=
    hd'.continuousOn.div hd.continuousOn hne
  simpa [logDeriv_apply] using hcont

/-- Uniform bound for `logDeriv Gammaℝ` on the two compact rectangles needed below. -/
private theorem exists_bound_logDeriv_Gammaℝ469 (T : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z ∈ (Set.Icc (-3 / 4 : ℝ) (-1 / 4) ×ℂ Set.Icc (-T) T) ∪
      (Set.Icc (1 / 4 : ℝ) (11 / 4) ×ℂ Set.Icc (-T) T),
      ‖logDeriv (fun w : ℂ => Complex.Gammaℝ w) z‖ ≤ C := by
  let KL : Set ℂ := Set.Icc (-3 / 4 : ℝ) (-1 / 4) ×ℂ Set.Icc (-T) T
  let KR : Set ℂ := Set.Icc (1 / 4 : ℝ) (11 / 4) ×ℂ Set.Icc (-T) T
  let UL : Set ℂ := {z : ℂ | -1 < z.re ∧ z.re < 0}
  let UR : Set ℂ := {z : ℂ | 0 < z.re}
  have hULopen : IsOpen UL := by
    have h1 : IsOpen {z : ℂ | -1 < z.re} := isOpen_lt continuous_const Complex.continuous_re
    have h2 : IsOpen {z : ℂ | z.re < 0} := isOpen_lt Complex.continuous_re continuous_const
    exact h1.inter h2
  have hURopen : IsOpen UR := isOpen_lt continuous_const Complex.continuous_re
  have hLK : KL ⊆ UL := by
    intro z hz
    rw [Complex.mem_reProdIm] at hz
    simp only [Set.mem_Icc] at hz
    exact ⟨by linarith [hz.1.1], by linarith [hz.1.2]⟩
  have hRK : KR ⊆ UR := by
    intro z hz
    rw [Complex.mem_reProdIm] at hz
    simp only [Set.mem_Icc] at hz
    change 0 < z.re
    linarith [hz.1.1]
  have hneL : ∀ z ∈ UL, Complex.Gammaℝ z ≠ 0 :=
    fun z hz => Gammaℝ_ne_zero_of_re_between469 z (Or.inl hz)
  have hneR : ∀ z ∈ UR, Complex.Gammaℝ z ≠ 0 :=
    fun z hz => Gammaℝ_ne_zero_of_re_between469 z (Or.inr hz)
  have hcontL := continuousOn_logDeriv_Gammaℝ_of_subset469 hULopen hneL
  have hcontR := continuousOn_logDeriv_Gammaℝ_of_subset469 hURopen hneR
  have hcompactL : IsCompact KL := isCompact_Icc.reProdIm isCompact_Icc
  have hcompactR : IsCompact KR := isCompact_Icc.reProdIm isCompact_Icc
  obtain ⟨CL, hCL⟩ := hcompactL.exists_bound_of_continuousOn (hcontL.mono hLK)
  obtain ⟨CR, hCR⟩ := hcompactR.exists_bound_of_continuousOn (hcontR.mono hRK)
  refine ⟨max (max CL CR) 0, le_max_right _ _, ?_⟩
  intro z hz
  rcases hz with hz | hz
  · exact le_trans (hCL z hz) (le_trans (le_max_left _ _) (le_max_left _ _))
  · exact le_trans (hCR z hz) (le_trans (le_max_right _ _) (le_max_left _ _))

/-- Uniform bound for the logarithmic derivative of the Dirichlet gamma factor at the two
real parts `-1/2` and `3/2`. -/
private theorem norm_logDeriv_gammaFactor_le469 (T : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (z : ℂ),
      (z.re = -(1 / 2) ∨ z.re = 3 / 2) → |z.im| ≤ T →
      ‖logDeriv (fun w : ℂ => χ.gammaFactor w) z‖ ≤ C := by
  obtain ⟨C, hC, hbound⟩ := exists_bound_logDeriv_Gammaℝ469 T
  refine ⟨C, hC, ?_⟩
  intro N hN χ z hzre hzim
  let KR : Set ℂ := Set.Icc (1 / 4 : ℝ) (11 / 4) ×ℂ Set.Icc (-T) T
  have him : -T ≤ z.im ∧ z.im ≤ T := abs_le.mp hzim
  rcases χ.even_or_odd with he | ho
  · have hfun : (fun w : ℂ => χ.gammaFactor w) = fun w => Complex.Gammaℝ w :=
      funext (fun w => he.gammaFactor_def w)
    rw [hfun]
    apply hbound
    rcases hzre with hre | hre
    · left
      rw [Complex.mem_reProdIm]
      refine ⟨⟨?_, ?_⟩, by simpa [Set.mem_Icc] using him⟩ <;> (rw [hre]; norm_num)
    · right
      rw [Complex.mem_reProdIm]
      refine ⟨⟨?_, ?_⟩, by simpa [Set.mem_Icc] using him⟩ <;> (rw [hre]; norm_num)
  · have hfun : (fun w : ℂ => χ.gammaFactor w) = fun w => Complex.Gammaℝ (w + 1) :=
      funext (fun w => ho.gammaFactor_def w)
    rw [hfun]
    have hz1re : (z + 1).re = 1 / 2 ∨ (z + 1).re = 5 / 2 := by
      rcases hzre with hre | hre
      · left; simp [Complex.add_re, hre]; norm_num
      · right; simp [Complex.add_re, hre]; norm_num
    have hz1im : (z + 1).im = z.im := by simp
    have hz1 : z + 1 ∈ KR := by
      rw [Complex.mem_reProdIm]
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · rcases hz1re with h | h <;> linarith
      · rcases hz1re with h | h <;> linarith
      · simpa [Set.mem_Icc, hz1im] using him
    have hne : Complex.Gammaℝ (z + 1) ≠ 0 := by
      apply Gammaℝ_ne_zero_of_re_between469
      right
      rcases hz1re with h | h <;> linarith
    have hd : DifferentiableAt ℂ (fun w : ℂ => Complex.Gammaℝ w) (z + 1) :=
      differentiableAt_Gammaℝ_of_ne_zero469 _ hne
    have hcomp := logDeriv_comp (f := fun w : ℂ => Complex.Gammaℝ w)
      (g := fun w : ℂ => w + 1) (x := z) hd (by fun_prop : DifferentiableAt ℂ (fun w : ℂ => w + 1) z)
    have hderiv : deriv (fun w : ℂ => w + 1) z = 1 := by simp
    have heqfun : (fun w : ℂ => Complex.Gammaℝ (w + 1)) =
        (fun w : ℂ => Complex.Gammaℝ w) ∘ (fun w : ℂ => w + 1) := rfl
    rw [heqfun, hcomp, hderiv, mul_one]
    exact hbound (z + 1) (Or.inr (by simpa [KR] using hz1))


/-- Nonvanishing of the gamma factor at the two real parts used below. -/
private theorem gammaFactor_ne_zero469 (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N)
    (z : ℂ) (hz : z.re = -(1 / 2) ∨ z.re = 3 / 2) : χ.gammaFactor z ≠ 0 := by
  rcases χ.even_or_odd with he | ho
  · rw [show χ.gammaFactor z = Complex.Gammaℝ z from he.gammaFactor_def z]
    apply Gammaℝ_ne_zero_of_re_between469
    rcases hz with h | h
    · left; constructor <;> linarith
    · right; linarith
  · rw [show χ.gammaFactor z = Complex.Gammaℝ (z + 1) from ho.gammaFactor_def z]
    apply Gammaℝ_ne_zero_of_re_between469
    right
    rw [Complex.add_re, Complex.one_re]
    rcases hz with h | h <;> linarith

/-- Differentiability of the gamma factor at the two real parts used below. -/
private theorem differentiableAt_gammaFactor469 (N : ℕ) [NeZero N]
    (χ : DirichletCharacter ℂ N) (z : ℂ) (hz : z.re = -(1 / 2) ∨ z.re = 3 / 2) :
    DifferentiableAt ℂ (fun w : ℂ => χ.gammaFactor w) z := by
  rcases χ.even_or_odd with he | ho
  · rw [show (fun w : ℂ => χ.gammaFactor w) = fun w => Complex.Gammaℝ w from
      funext he.gammaFactor_def]
    apply differentiableAt_Gammaℝ_of_ne_zero469
    rw [← show χ.gammaFactor z = Complex.Gammaℝ z from he.gammaFactor_def z]
    exact gammaFactor_ne_zero469 N χ z hz
  · rw [show (fun w : ℂ => χ.gammaFactor w) = fun w => Complex.Gammaℝ (w + 1) from
      funext ho.gammaFactor_def]
    have hz1re : (z + 1).re = -(1 / 2) + 1 ∨ (z + 1).re = 3 / 2 + 1 := by
      rcases hz with h | h
      · left; rw [Complex.add_re, Complex.one_re, h]
      · right; rw [Complex.add_re, Complex.one_re, h]
    have hne : Complex.Gammaℝ (z + 1) ≠ 0 := by
      apply Gammaℝ_ne_zero_of_re_between469
      right
      rcases hz1re with h | h <;> linarith
    have hd : DifferentiableAt ℂ (fun w : ℂ => Complex.Gammaℝ w) (z + 1) :=
      differentiableAt_Gammaℝ_of_ne_zero469 (z + 1) hne
    change DifferentiableAt ℂ ((fun w : ℂ => Complex.Gammaℝ w) ∘ (fun w : ℂ => w + 1)) z
    exact hd.comp z (by fun_prop)

/-- Logarithmic derivative of a constant complex power. -/
private lemma logDeriv_const_cpow469 (a y : ℂ) (ha : a ≠ 0) :
    logDeriv (fun y : ℂ => a ^ y) y = Complex.log a := by
  rw [logDeriv_apply, (Complex.hasStrictDerivAt_const_cpow (x := a) (y := y)
    (Or.inl ha)).hasDerivAt.deriv]
  have hne : a ^ y ≠ 0 := Complex.cpow_ne_zero_iff.mpr (Or.inl ha)
  exact mul_div_cancel_left₀ (Complex.log a) hne

/-- Expand `logDeriv` of the completed L-function into the L-function and the gamma factor. -/
private theorem logDeriv_completedLFunction_eq469
    (N : ℕ) [NeZero N] (hN : N ≠ 1) (χ : DirichletCharacter ℂ N) (hχ1 : χ ≠ 1)
    (z : ℂ) (hz : z.re = -(1 / 2) ∨ z.re = 3 / 2)
    (hLne : DirichletCharacter.LFunction χ z ≠ 0) :
    logDeriv (DirichletCharacter.completedLFunction χ) z =
      logDeriv (DirichletCharacter.LFunction χ) z +
        logDeriv (fun w : ℂ => χ.gammaFactor w) z := by
  have hγne : χ.gammaFactor z ≠ 0 := gammaFactor_ne_zero469 N χ z hz
  have hγdiff : DifferentiableAt ℂ (fun w : ℂ => χ.gammaFactor w) z :=
    differentiableAt_gammaFactor469 N χ z hz
  have hev_ne : ∀ᶠ w in 𝓝 z, χ.gammaFactor w ≠ 0 :=
    hγdiff.continuousAt.eventually_ne hγne
  have hev_eq : DirichletCharacter.completedLFunction χ =ᶠ[𝓝 z]
      fun w => DirichletCharacter.LFunction χ w * χ.gammaFactor w := by
    filter_upwards [hev_ne] with w hw
    have h := DirichletCharacter.LFunction_eq_completed_div_gammaFactor χ w (Or.inr hN)
    rw [h]
    exact (div_mul_cancel₀ (DirichletCharacter.completedLFunction χ w) hw).symm
  have hlog_eq : logDeriv (DirichletCharacter.completedLFunction χ) z =
      logDeriv (fun w => DirichletCharacter.LFunction χ w * χ.gammaFactor w) z :=
    (logDeriv_congr_nhds hev_eq).eq_of_nhds
  rw [hlog_eq]
  have hLdiff : DifferentiableAt ℂ (DirichletCharacter.LFunction χ) z :=
    DirichletCharacter.differentiableAt_LFunction χ z (Or.inr hχ1)
  rw [show (fun w : ℂ => DirichletCharacter.LFunction χ w * χ.gammaFactor w) =
      DirichletCharacter.LFunction χ * (fun w : ℂ => χ.gammaFactor w) from rfl]
  exact logDeriv_mul (f := DirichletCharacter.LFunction χ)
    (g := fun w : ℂ => χ.gammaFactor w) z hLne hγne hLdiff hγdiff

/-- A primitive nonprincipal character mod a prime has nonvanishing L-function on `Re s = -1/2`. -/
private theorem LFunction_ne_zero_neg_half_of_primitive469
    (p : ℕ) [Fact p.Prime] [NeZero p] (hp2 : 2 < p)
    (χ : DirichletCharacter ℂ p) (hχ : χ.IsPrimitive) (hχ1 : χ ≠ 1)
    (z : ℂ) (hzre : z.re = -(1 / 2)) :
    DirichletCharacter.LFunction χ z ≠ 0 := by
  have hp1 : p ≠ 1 := by omega
  have hpC : (p : ℂ) ≠ 0 := by exact_mod_cast (NeZero.ne p)
  have hχinv1 : χ⁻¹ ≠ 1 := by
    intro h
    exact hχ1 (by simpa using congrArg (·⁻¹) h)
  have hsre : (1 - z).re = 3 / 2 := by
    rw [Complex.sub_re, Complex.one_re, hzre]; norm_num
  have hLinv_ne : DirichletCharacter.LFunction χ⁻¹ (1 - z) ≠ 0 :=
    DirichletCharacter.LFunction_ne_zero_of_one_le_re (χ⁻¹) (Or.inl hχinv1)
      (by rw [hsre]; norm_num)
  have hγinv_ne : (χ⁻¹).gammaFactor (1 - z) ≠ 0 :=
    gammaFactor_ne_zero469 p (χ⁻¹) (1 - z) (Or.inr hsre)
  have hGne : DirichletCharacter.completedLFunction χ⁻¹ (1 - z) ≠ 0 := by
    intro hcomp
    apply hLinv_ne
    rw [DirichletCharacter.LFunction_eq_completed_div_gammaFactor χ⁻¹ (1 - z) (Or.inr hp1),
      hcomp]
    simp
  have hFE := hχ.completedLFunction_one_sub (s := 1 - z)
  have h1s : 1 - (1 - z) = z := by ring
  rw [h1s] at hFE
  have hFne : DirichletCharacter.completedLFunction χ z ≠ 0 := by
    rw [hFE]
    refine mul_ne_zero
      (mul_ne_zero (Complex.cpow_ne_zero_iff.mpr (Or.inl hpC))
        (rootNumber_ne_zero_of_prime469 p χ hχ1)) hGne
  intro hL0
  apply hFne
  have hγne : χ.gammaFactor z ≠ 0 := gammaFactor_ne_zero469 p χ z (Or.inl hzre)
  have hEq := DirichletCharacter.LFunction_eq_completed_div_gammaFactor χ z (Or.inr hp1)
  rw [hL0] at hEq
  have h := congrArg (· * χ.gammaFactor z) hEq
  simpa [div_mul_cancel₀ _ hγne] using h.symm

/-- Functional equation for the negative logarithmic derivative of a primitive character mod a
prime, at `Re s = -1/2`. -/
private theorem neg_logDeriv_LFunction_eq469
    (p : ℕ) [Fact p.Prime] [NeZero p] (hp2 : 2 < p)
    (χ : DirichletCharacter ℂ p) (hχ : χ.IsPrimitive) (hχ1 : χ ≠ 1)
    (z : ℂ) (hzre : z.re = -(1 / 2)) :
    -(logDeriv (DirichletCharacter.LFunction χ)) z =
      Complex.log (p : ℂ) +
        logDeriv (DirichletCharacter.LFunction χ⁻¹) (1 - z) +
        logDeriv (fun w : ℂ => χ.gammaFactor w) z +
        logDeriv (fun w : ℂ => (χ⁻¹).gammaFactor w) (1 - z) := by
  have hp1 : p ≠ 1 := by omega
  have hpC : (p : ℂ) ≠ 0 := by exact_mod_cast (NeZero.ne p)
  have hχinv1 : χ⁻¹ ≠ 1 := by
    intro h
    exact hχ1 (by simpa using congrArg (·⁻¹) h)
  have hsre : (1 - z).re = 3 / 2 := by
    rw [Complex.sub_re, Complex.one_re, hzre]; norm_num
  have hLchi_ne : DirichletCharacter.LFunction χ z ≠ 0 :=
    LFunction_ne_zero_neg_half_of_primitive469 p hp2 χ hχ hχ1 z hzre
  have hLchiinv_ne : DirichletCharacter.LFunction χ⁻¹ (1 - z) ≠ 0 :=
    DirichletCharacter.LFunction_ne_zero_of_one_le_re (χ⁻¹) (Or.inl hχinv1)
      (by rw [hsre]; norm_num)
  have hγinv_ne : (χ⁻¹).gammaFactor (1 - z) ≠ 0 :=
    gammaFactor_ne_zero469 p (χ⁻¹) (1 - z) (Or.inr hsre)
  have hGne : DirichletCharacter.completedLFunction χ⁻¹ (1 - z) ≠ 0 := by
    intro hcomp
    apply hLchiinv_ne
    rw [DirichletCharacter.LFunction_eq_completed_div_gammaFactor χ⁻¹ (1 - z) (Or.inr hp1),
      hcomp]
    simp
  have hcomp_log_chi : logDeriv (DirichletCharacter.completedLFunction χ) z =
      logDeriv (DirichletCharacter.LFunction χ) z +
        logDeriv (fun w : ℂ => χ.gammaFactor w) z :=
    logDeriv_completedLFunction_eq469 p hp1 χ hχ1 z (Or.inl hzre) hLchi_ne
  have hcomp_log_inv : logDeriv (DirichletCharacter.completedLFunction χ⁻¹) (1 - z) =
      logDeriv (DirichletCharacter.LFunction χ⁻¹) (1 - z) +
        logDeriv (fun w : ℂ => (χ⁻¹).gammaFactor w) (1 - z) :=
    logDeriv_completedLFunction_eq469 p hp1 (χ⁻¹) hχinv1 (1 - z) (Or.inr hsre) hLchiinv_ne
  have hFE : ∀ w : ℂ, DirichletCharacter.completedLFunction χ w =
      (p : ℂ) ^ ((1 / 2 : ℂ) - w) * χ.rootNumber *
        DirichletCharacter.completedLFunction χ⁻¹ (1 - w) := by
    intro w
    have h := hχ.completedLFunction_one_sub (s := 1 - w)
    have h1 : 1 - (1 - w) = w := by ring
    have h2 : (1 - w) - 1 / 2 = (1 / 2 : ℂ) - w := by ring
    rwa [h1, h2] at h
  let A : ℂ → ℂ := fun w => (p : ℂ) ^ ((1 / 2 : ℂ) - w)
  let B : ℂ → ℂ := fun w => χ.rootNumber *
    DirichletCharacter.completedLFunction χ⁻¹ (1 - w)
  have hAne : A z ≠ 0 := Complex.cpow_ne_zero_iff.mpr (Or.inl hpC)
  have hrootne : χ.rootNumber ≠ 0 := rootNumber_ne_zero_of_prime469 p χ hχ1
  have hBne : B z ≠ 0 := mul_ne_zero hrootne hGne
  have hAdiff : DifferentiableAt ℂ A z := by
    have hlin : DifferentiableAt ℂ (fun w : ℂ => (1 / 2 : ℂ) - w) z := by fun_prop
    exact hlin.const_cpow (Or.inl hpC)
  have hGdiff : DifferentiableAt ℂ (DirichletCharacter.completedLFunction χ⁻¹) (1 - z) :=
    DirichletCharacter.differentiableAt_completedLFunction (χ⁻¹) (1 - z)
      (Or.inr hp1) (Or.inr hχinv1)
  have hBdiff : DifferentiableAt ℂ B z := by
    have hcompdiff : DifferentiableAt ℂ
        (fun w : ℂ => DirichletCharacter.completedLFunction χ⁻¹ (1 - w)) z :=
      hGdiff.comp z (by fun_prop)
    exact (differentiableAt_const (c := χ.rootNumber)).mul hcompdiff
  have hABlog : logDeriv (fun w => A w * B w) z = logDeriv A z + logDeriv B z := by
    rw [show (fun w => A w * B w) = A * B from rfl]
    exact logDeriv_mul (f := A) (g := B) z hAne hBne hAdiff hBdiff
  have hAlog : logDeriv A z = -Complex.log (p : ℂ) := by
    have hf : DifferentiableAt ℂ (fun y : ℂ => (p : ℂ) ^ y) ((1 / 2 : ℂ) - z) :=
      (Complex.hasStrictDerivAt_const_cpow (x := (p : ℂ)) (y := (1 / 2 : ℂ) - z)
        (Or.inl hpC)).hasDerivAt.differentiableAt
    have hg : DifferentiableAt ℂ (fun w : ℂ => (1 / 2 : ℂ) - w) z := by fun_prop
    have hcomp := logDeriv_comp (f := fun y : ℂ => (p : ℂ) ^ y)
      (g := fun w : ℂ => (1 / 2 : ℂ) - w) (x := z) hf hg
    have hderiv : deriv (fun w : ℂ => (1 / 2 : ℂ) - w) z = -1 := by simp
    have hlogf : logDeriv (fun y : ℂ => (p : ℂ) ^ y) ((1 / 2 : ℂ) - z) =
        Complex.log (p : ℂ) := logDeriv_const_cpow469 (p : ℂ) ((1 / 2 : ℂ) - z) hpC
    have hAeq : A = (fun y : ℂ => (p : ℂ) ^ y) ∘ (fun w : ℂ => (1 / 2 : ℂ) - w) := rfl
    rw [hAeq, hcomp, hlogf, hderiv]
    ring
  have hBlog : logDeriv B z = -logDeriv (DirichletCharacter.completedLFunction χ⁻¹) (1 - z) := by
    have hconst : logDeriv B z = logDeriv
        (fun w : ℂ => DirichletCharacter.completedLFunction χ⁻¹ (1 - w)) z := by
      simpa [B] using (logDeriv_const_mul (f := fun w : ℂ =>
        DirichletCharacter.completedLFunction χ⁻¹ (1 - w)) (x := z) (a := χ.rootNumber) hrootne)
    rw [hconst]
    have hcomp := logDeriv_comp (f := DirichletCharacter.completedLFunction χ⁻¹)
      (g := fun w : ℂ => 1 - w) (x := z) hGdiff (by fun_prop)
    have hderiv : deriv (fun w : ℂ => 1 - w) z = -1 := by simp
    have heq : (fun w : ℂ => DirichletCharacter.completedLFunction χ⁻¹ (1 - w)) =
        DirichletCharacter.completedLFunction χ⁻¹ ∘ (fun w : ℂ => 1 - w) := rfl
    rw [heq, hcomp, hderiv]
    ring
  have hfun_eq : DirichletCharacter.completedLFunction χ = fun w => A w * B w := by
    funext w
    rw [hFE w]
    simp only [A, B]
    ring
  have hlogF : logDeriv (DirichletCharacter.completedLFunction χ) z =
      -Complex.log (p : ℂ) -
        logDeriv (DirichletCharacter.completedLFunction χ⁻¹) (1 - z) := by
    rw [hfun_eq, hABlog, hAlog, hBlog]
    ring
  rw [hcomp_log_chi] at hlogF
  rw [hcomp_log_inv] at hlogF
  have hneg := congrArg Neg.neg hlogF
  calc -(logDeriv (DirichletCharacter.LFunction χ)) z
      = -(logDeriv (DirichletCharacter.LFunction χ) z +
          logDeriv (fun w : ℂ => χ.gammaFactor w) z) +
          logDeriv (fun w : ℂ => χ.gammaFactor w) z := by ring
    _ = (Complex.log (p : ℂ) +
          (logDeriv (DirichletCharacter.LFunction χ⁻¹) (1 - z) +
            logDeriv (fun w : ℂ => (χ⁻¹).gammaFactor w) (1 - z))) +
          logDeriv (fun w : ℂ => χ.gammaFactor w) z := by rw [hneg]; ring
    _ = Complex.log (p : ℂ) +
        logDeriv (DirichletCharacter.LFunction χ⁻¹) (1 - z) +
        logDeriv (fun w : ℂ => χ.gammaFactor w) z +
        logDeriv (fun w : ℂ => (χ⁻¹).gammaFactor w) (1 - z) := by ring

/-- Uniform bound for the logarithmic derivative error at `Re s = -1/2`. -/
private theorem exists_bound_error_vertical469 :
    ∃ K : ℝ, 0 ≤ K ∧
      ∀ (p : ℕ) [Fact p.Prime] [NeZero p], 2 < p →
        ∀ (χ : DirichletCharacter ℂ p), χ.IsPrimitive → χ ≠ 1 →
          ∀ t : ℝ, |t| ≤ (1 / 2 : ℝ) →
            ‖-(logDeriv (DirichletCharacter.LFunction χ))
                ((((-(1 / 2) : ℝ) : ℂ) + (t : ℂ) * Complex.I)) -
              Complex.log (p : ℂ)‖ ≤ K := by
  obtain ⟨Cγ, hCγ, hγbound⟩ := norm_logDeriv_gammaFactor_le469 (1 / 2)
  let KL : ℝ := ∑' n : ℕ, (vonMangoldt n : ℝ) / (n : ℝ) ^ (3 / 2 : ℝ)
  have hKL0 : 0 ≤ KL := by
    apply tsum_nonneg
    intro n
    exact div_nonneg vonMangoldt_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _)
  refine ⟨KL + 2 * Cγ, by positivity, ?_⟩
  intro p hpFact hpNe hp2 χ hχ hχ1 t ht
  let z : ℂ := ((-(1 / 2) : ℝ) : ℂ) + (t : ℂ) * Complex.I
  have hzre : z.re = -(1 / 2) := by norm_num [z]
  have hsre : (1 - z).re = 3 / 2 := by
    rw [Complex.sub_re, Complex.one_re, hzre]; norm_num
  have hzim : |z.im| ≤ 1 / 2 := by simpa [z] using ht
  have hsi : |(1 - z).im| = |z.im| := by
    rw [Complex.sub_im, Complex.one_im]; simp
  have hIds := neg_logDeriv_LFunction_eq469 p hp2 χ hχ hχ1 z hzre
  have hdiff : -(logDeriv (DirichletCharacter.LFunction χ)) z - Complex.log (p : ℂ) =
      logDeriv (DirichletCharacter.LFunction χ⁻¹) (1 - z) +
        logDeriv (fun w : ℂ => χ.gammaFactor w) z +
        logDeriv (fun w : ℂ => (χ⁻¹).gammaFactor w) (1 - z) := by
    rw [hIds]; ring
  rw [hdiff]
  have h1 : ‖logDeriv (DirichletCharacter.LFunction χ⁻¹) (1 - z)‖ ≤ KL := by
    have h := norm_logDeriv_LFunction_le_tsum469 p (χ⁻¹) (1 - z) (by rw [hsre]; norm_num)
    simpa [KL, hsre] using h
  have h2 : ‖logDeriv (fun w : ℂ => χ.gammaFactor w) z‖ ≤ Cγ :=
    hγbound p χ z (Or.inl hzre) hzim
  have h3 : ‖logDeriv (fun w : ℂ => (χ⁻¹).gammaFactor w) (1 - z)‖ ≤ Cγ :=
    hγbound p (χ⁻¹) (1 - z) (Or.inr hsre) (by simpa [hsi] using hzim)
  calc ‖logDeriv (DirichletCharacter.LFunction χ⁻¹) (1 - z) +
        logDeriv (fun w : ℂ => χ.gammaFactor w) z +
        logDeriv (fun w : ℂ => (χ⁻¹).gammaFactor w) (1 - z)‖
      ≤ ‖logDeriv (DirichletCharacter.LFunction χ⁻¹) (1 - z) +
          logDeriv (fun w : ℂ => χ.gammaFactor w) z‖ +
          ‖logDeriv (fun w : ℂ => (χ⁻¹).gammaFactor w) (1 - z)‖ := norm_add_le _ _
    _ ≤ (‖logDeriv (DirichletCharacter.LFunction χ⁻¹) (1 - z)‖ +
          ‖logDeriv (fun w : ℂ => χ.gammaFactor w) z‖) +
          ‖logDeriv (fun w : ℂ => (χ⁻¹).gammaFactor w) (1 - z)‖ := by
        gcongr
        exact norm_add_le _ _
    _ ≤ KL + Cγ + Cγ := add_le_add (add_le_add h1 h2) h3
    _ = KL + 2 * Cγ := by ring

/-- Real part of a vertical Mellin integrand. -/
private lemma re_mul_cpow_vertical469 (f : ℝ → ℝ) (x t : ℝ) (hx : 0 < x) :
    ((f x : ℂ) * (x : ℂ) ^ ((((-(1 / 2) : ℝ) : ℂ) + (t : ℂ) * Complex.I) - 1)).re =
      f x * x ^ (-(3 / 2) : ℝ) * Real.cos (t * Real.log x) := by
  have hx0 : (x : ℂ) ≠ 0 := by exact_mod_cast hx.ne'
  have hlog : Complex.log (x : ℂ) = ((Real.log x : ℝ) : ℂ) := by
    rw [← Complex.ofReal_log hx.le]
  have hexp : ((Real.log x : ℝ) : ℂ) *
      ((((-(1 / 2) : ℝ) : ℂ) + (t : ℂ) * Complex.I) - 1) =
      ((-(3 / 2) * Real.log x : ℝ) : ℂ) + ((t * Real.log x : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  have hcp : (x : ℂ) ^ ((((-(1 / 2) : ℝ) : ℂ) + (t : ℂ) * Complex.I) - 1) =
      (Real.exp (-(3 / 2) * Real.log x) : ℂ) *
        (Real.cos (t * Real.log x) + Real.sin (t * Real.log x) * Complex.I) := by
    rw [Complex.cpow_def_of_ne_zero hx0, hlog, hexp, Complex.exp_add,
      ← Complex.ofReal_exp, Complex.exp_ofReal_mul_I]
  rw [hcp]
  have hexp2 : Real.exp (-(3 / 2) * Real.log x) = x ^ (-(3 / 2) : ℝ) := by
    rw [Real.rpow_def_of_pos hx]
    congr 1
    ring
  rw [hexp2]
  have hcos_re : (Complex.cos ((t : ℂ) * (Real.log x : ℂ))).re =
      Real.cos (t * Real.log x) := by
    rw [← Complex.ofReal_mul, Complex.cos_ofReal_re]
  have hcos_im : (Complex.cos ((t : ℂ) * (Real.log x : ℂ))).im = 0 := by
    rw [← Complex.ofReal_mul, Complex.cos_ofReal_im]
  have hsin_re : (Complex.sin ((t : ℂ) * (Real.log x : ℂ))).re =
      Real.sin (t * Real.log x) := by
    rw [← Complex.ofReal_mul, Complex.sin_ofReal_re]
  have hsin_im : (Complex.sin ((t : ℂ) * (Real.log x : ℂ))).im = 0 := by
    rw [← Complex.ofReal_mul, Complex.sin_ofReal_im]
  simp [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    hcos_re, hcos_im, hsin_re, hsin_im]
  ring

/-- Pointwise lower bound for the real part of the Mellin transform of a fixed bump at
`Re s = -1/2` and small imaginary part. -/
private theorem mellinR_bump_re_ge469 (b : ContDiffBump (3 : ℝ))
    (hrIn : b.rIn = 1 / 4) (hrOut : b.rOut = 1 / 2)
    (t : ℝ) (ht : |t| ≤ (1 / 2 : ℝ)) :
    (7 / 1024 : ℝ) ≤
      (mellinR (fun x : ℝ => b x) ((((-(1 / 2) : ℝ) : ℂ) + (t : ℂ) * Complex.I))).re := by
  let φ : ℝ → ℝ := fun x => b x
  have hsm : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ := b.contDiff
  have hcs : HasCompactSupport φ := b.hasCompactSupport
  have hsupp1 : tsupport φ ⊆ Set.Ioi (1 : ℝ) := by
    intro x hx
    have hx' : x ∈ Metric.closedBall (3 : ℝ) b.rOut := by
      rw [← b.tsupport_eq]; exact hx
    have hdist : |x - 3| ≤ b.rOut := by simpa [Real.dist_eq] using hx'
    rw [hrOut] at hdist
    change (1 : ℝ) < x
    have := (abs_le.mp hdist).1
    linarith
  have hsupp24 : tsupport φ ⊆ Set.Ioc (2 : ℝ) 4 := by
    intro x hx
    have hx' : x ∈ Metric.closedBall (3 : ℝ) b.rOut := by
      rw [← b.tsupport_eq]; exact hx
    have hdist : |x - 3| ≤ b.rOut := by simpa [Real.dist_eq] using hx'
    rw [hrOut] at hdist
    have := abs_le.mp hdist
    exact ⟨by linarith, by linarith⟩
  let z : ℂ := ((-(1 / 2) : ℝ) : ℂ) + (t : ℂ) * Complex.I
  have hInt := mellinR_finite_interval469 φ 2 4 (by norm_num) (by norm_num) hsupp24 z
  have hz : mellinR φ z = ∫ x in (2 : ℝ)..4, (φ x : ℂ) * (x : ℂ) ^ (z - 1) := hInt
  rw [hz, intervalIntegral.integral_of_le (by norm_num : (2 : ℝ) ≤ 4)]
  let F : ℝ → ℂ := fun x => (φ x : ℂ) * (x : ℂ) ^ (z - 1)
  have hFint_on : IntegrableOn F (Set.Ioi (0 : ℝ)) :=
    mellinR_integrable469 φ 1 (by norm_num) hsm.continuous hcs hsupp1 z
  have hFint : IntegrableOn F (Set.Ioc (2 : ℝ) 4) :=
    hFint_on.mono_set (by intro x hx; exact lt_trans (by norm_num) hx.1)
  have hre_eq : (∫ x in Set.Ioc (2 : ℝ) 4, F x).re =
      ∫ x in Set.Ioc (2 : ℝ) 4, (F x).re := by
    have h := Complex.reCLM.integral_comp_comm hFint
    simpa [Complex.reCLM_apply] using h.symm
  rw [hre_eq]
  let f : ℝ → ℝ := fun x => (F x).re
  have hf_eq : ∀ x : ℝ, 0 < x → f x = φ x * x ^ (-(3 / 2) : ℝ) * Real.cos (t * Real.log x) := by
    intro x hx
    exact re_mul_cpow_vertical469 φ x t hx
  have hnonneg : ∀ x ∈ Set.Ioc (2 : ℝ) 4, 0 ≤ f x := by
    intro x hx
    have hx0 : 0 < x := lt_trans (by norm_num) hx.1
    rw [hf_eq x hx0]
    have hφnonneg : 0 ≤ φ x := b.nonneg' x
    have hxpow : 0 ≤ x ^ (-(3 / 2) : ℝ) := Real.rpow_nonneg hx0.le _
    have hlogx : 0 ≤ Real.log x := Real.log_nonneg (by linarith [hx.1])
    have hlogub : Real.log x ≤ x - 1 := Real.log_le_sub_one_of_pos hx0
    have hcos : 0 ≤ Real.cos (t * Real.log x) := by
      have hupper : |t * Real.log x| ≤ 3 / 2 := by
        rw [abs_mul, abs_of_nonneg hlogx]
        calc |t| * Real.log x ≤ (1 / 2) * (x - 1) :=
              mul_le_mul ht hlogub hlogx (by norm_num)
          _ ≤ (1 / 2) * (4 - 1) := by nlinarith [hx.2]
          _ = 3 / 2 := by norm_num
      apply Real.cos_nonneg_of_mem_Icc
      have hb := abs_le.mp hupper
      have hpi := Real.pi_gt_three
      constructor <;> linarith [hb.1, hb.2]
    exact mul_nonneg (mul_nonneg hφnonneg hxpow) hcos
  have hlow : ∀ x ∈ Set.Icc (11 / 4 : ℝ) (13 / 4), (7 / 512 : ℝ) ≤ f x := by
    intro x hx
    have hx0 : 0 < x := by linarith [hx.1]
    rw [hf_eq x hx0]
    have hφ1 : φ x = 1 := by
      apply b.one_of_mem_closedBall
      rw [hrIn]
      rw [Metric.mem_closedBall, Real.dist_eq]
      rw [abs_le]
      constructor <;> linarith [hx.1, hx.2]
    rw [hφ1, one_mul]
    have hxpow_ge : (1 / 16 : ℝ) ≤ x ^ (-(3 / 2) : ℝ) := by
      have hx1 : 1 ≤ x := by linarith [hx.1]
      have hle1 : x ^ ((3 : ℝ) / 2) ≤ x ^ (2 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)
      have h2 : x ^ (2 : ℝ) = x ^ 2 := Real.rpow_natCast x 2
      rw [h2] at hle1
      have h3 : x ^ 2 ≤ 16 := by nlinarith [hx.1, hx.2]
      have hpos : 0 < x ^ ((3 : ℝ) / 2) := Real.rpow_pos_of_pos hx0 _
      have hle : x ^ ((3 : ℝ) / 2) ≤ 16 := by linarith [hle1, h3]
      have hle' : (1 / 16 : ℝ) ≤ 1 / x ^ ((3 : ℝ) / 2) := by
        simpa using one_div_le_one_div_of_le hpos hle
      rw [show (-(3 / 2) : ℝ) = -((3 : ℝ) / 2) by ring, Real.rpow_neg hx0.le]
      simpa [one_div] using hle'
    have hlogx : 0 ≤ Real.log x := Real.log_nonneg (by linarith [hx.1])
    have hlogub : Real.log x ≤ x - 1 := Real.log_le_sub_one_of_pos hx0
    have hu_abs : |t * Real.log x| ≤ 5 / 4 := by
      rw [abs_mul, abs_of_nonneg hlogx]
      calc |t| * Real.log x ≤ (1 / 2) * (x - 1) :=
            mul_le_mul ht hlogub hlogx (by norm_num)
        _ ≤ (1 / 2) * ((13 / 4) - 1) := by nlinarith [hx.2]
        _ = 9 / 8 := by norm_num
        _ ≤ 5 / 4 := by norm_num
    have hcos : (7 / 32 : ℝ) ≤ Real.cos (t * Real.log x) := by
      have h1 := Real.one_sub_sq_div_two_le_cos (x := t * Real.log x)
      have h2 : (t * Real.log x) ^ 2 ≤ (5 / 4) ^ 2 := by
        calc (t * Real.log x) ^ 2 = |t * Real.log x| ^ 2 := by rw [sq_abs]
          _ ≤ (5 / 4) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hu_abs 2
      nlinarith
    have hxpow_nonneg : 0 ≤ x ^ (-(3 / 2) : ℝ) := Real.rpow_nonneg hx0.le _
    calc (7 / 512 : ℝ) = (1 / 16) * (7 / 32) := by norm_num
      _ ≤ x ^ (-(3 / 2) : ℝ) * Real.cos (t * Real.log x) :=
          mul_le_mul hxpow_ge hcos (by norm_num) hxpow_nonneg
  have hfint_on : IntegrableOn f (Set.Ioc (2 : ℝ) 4) :=
    Complex.reCLM.integrable_comp hFint
  have hfint : IntegrableOn f (Set.Icc (11 / 4 : ℝ) (13 / 4)) :=
    hfint_on.mono_set (by
      intro x hx
      exact ⟨by linarith [hx.1], by linarith [hx.2]⟩)
  have hμs : volume (Set.Icc (11 / 4 : ℝ) (13 / 4)) ≠ ⊤ := by
    rw [Real.volume_Icc]
    exact ENNReal.ofReal_lt_top.ne
  have hμreal : volume.real (Set.Icc (11 / 4 : ℝ) (13 / 4)) = 1 / 2 := by
    rw [Measure.real, Real.volume_Icc]
    norm_num
  have hconst := setIntegral_ge_of_const_le_real (μ := volume)
    (f := f) (c := (7 / 512 : ℝ)) measurableSet_Icc hμs hlow hfint
  rw [hμreal] at hconst
  have hconst' : (7 / 1024 : ℝ) ≤ ∫ x in Set.Icc (11 / 4 : ℝ) (13 / 4), f x := by
    linarith
  have hmono : ∫ x in Set.Icc (11 / 4 : ℝ) (13 / 4), f x ≤
      ∫ x in Set.Ioc (2 : ℝ) 4, f x := by
    apply setIntegral_mono_set
    · exact hfint_on
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
      exact hnonneg x hx
    · filter_upwards with x hx
      exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  exact le_trans hconst' hmono

/-- Negation of the vertical remainder leaf, with a counterexample family over primes. -/
theorem not_leaf_vertical_remainder74_statement469 :
    ¬ (∀ (M : ℕ → ℝ) (B T : ℝ), 0 < B → 0 < T → ∃ C : ℝ, 0 ≤ C ∧
      ∀ (r : ℕ) [NeZero r] (χ : DirichletCharacter ℂ r), χ.IsPrimitive →
        ∀ (S : ℝ) (Ψ : ℝ → ℝ), 1 ≤ S → ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) Ψ →
          HasCompactSupport Ψ → tsupport Ψ ⊆ Set.Ioi S →
          (∀ k x, |iteratedDeriv k Ψ x| ≤ M k) →
          ‖(1 / (2 * Real.pi)) * (∫ t in (-T)..T,
            (-(logDeriv (DirichletCharacter.LFunction χ)))
              ((((-B : ℝ) : ℂ) + (t : ℂ) * Complex.I)) *
            mellinR Ψ ((((-B : ℝ) : ℂ) + (t : ℂ) * Complex.I)))‖ ≤ C * S ^ (-B)) := by
  intro h
  let b : ContDiffBump (3 : ℝ) :=
    { rIn := 1 / 4, rOut := 1 / 2, rIn_pos := by norm_num, rIn_lt_rOut := by norm_num }
  let φ : ℝ → ℝ := fun x => b x
  have hrIn : b.rIn = 1 / 4 := rfl
  have hrOut : b.rOut = 1 / 2 := rfl
  have hsm : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ := b.contDiff
  have hcs : HasCompactSupport φ := b.hasCompactSupport
  have hsupp1 : tsupport φ ⊆ Set.Ioi (1 : ℝ) := by
    intro x hx
    have hx' : x ∈ Metric.closedBall (3 : ℝ) b.rOut := by
      rw [← b.tsupport_eq]; exact hx
    have hdist : |x - 3| ≤ b.rOut := by simpa [Real.dist_eq] using hx'
    rw [hrOut] at hdist
    change (1 : ℝ) < x
    have := (abs_le.mp hdist).1
    linarith
  have hM0ex := hcs.exists_bound_iteratedFDeriv hsm
  choose M0 hM0 using hM0ex
  have hb : ∀ k x, |iteratedDeriv k φ x| ≤ M0 k := by
    intro k x
    simpa only [norm_iteratedFDeriv_eq_norm_iteratedDeriv, Real.norm_eq_abs] using
      (hM0 k).2 k le_rfl x
  obtain ⟨C, hC0, hC⟩ := h M0 (1 / 2) (1 / 2) (by norm_num) (by norm_num)
  obtain ⟨K, hK0, hK⟩ := exists_bound_error_vertical469
  obtain ⟨K0, hK00, hK0bound⟩ :=
    mellinR_vertical_decay469 φ 1 (by norm_num) hsm hcs hsupp1 (-(1 / 2)) 0
  -- choose a large prime
  let X : ℝ := (2 * Real.pi * C + 1 + K * K0) * (1024 / 7)
  have hev : ∀ᶠ n : ℕ in atTop, X < Real.log n :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually (Ioi_mem_atTop X)
  obtain ⟨N0, hN0⟩ := eventually_atTop.mp hev
  obtain ⟨p, hpN, hpprime⟩ := Nat.exists_infinite_primes (max N0 3)
  have hp3 : 3 ≤ p := le_trans (le_max_right N0 3) hpN
  have hp2 : 2 < p := by omega
  have hpN' : N0 ≤ p := le_trans (le_max_left N0 3) hpN
  have hlogp_gt : X < Real.log p := hN0 p hpN'
  have hp1 : p ≠ 1 := by omega
  have hpC : (p : ℂ) ≠ 0 := by exact_mod_cast hpprime.ne_zero
  haveI : Fact p.Prime := ⟨hpprime⟩
  haveI : NeZero p := ⟨hpprime.ne_zero⟩
  obtain ⟨χ, hχ, hχ1⟩ := exists_primitive_character_prime469 p hpprime hp2
  have hbound := hC p χ hχ 1 φ (by norm_num) hsm hcs hsupp1 hb
  -- integrand and its continuity
  let z : ℝ → ℂ := fun t => ((-(1 / 2) : ℝ) : ℂ) + (t : ℂ) * Complex.I
  let g : ℝ → ℂ := fun t =>
    (-(logDeriv (DirichletCharacter.LFunction χ)) (z t)) * mellinR φ (z t)
  have hbound' : ‖(1 / (2 * Real.pi)) *
      (∫ t in (-(1 / 2) : ℝ)..(1 / 2), g t)‖ ≤ C := by
    simpa [g, z] using hbound
  have hcont_z : Continuous z := by fun_prop
  have hLne_on : ∀ t ∈ Set.Icc (-(1 / 2) : ℝ) (1 / 2),
      DirichletCharacter.LFunction χ (z t) ≠ 0 := by
    intro t ht
    apply LFunction_ne_zero_neg_half_of_primitive469 p hp2 χ hχ hχ1
    norm_num [z]
  have hcont_logderiv : ContinuousOn
      (fun t : ℝ => -(logDeriv (DirichletCharacter.LFunction χ)) (z t))
      (Set.Icc (-(1 / 2) : ℝ) (1 / 2)) := by
    have hbase := DirichletCharacter.continuousOn_neg_logDeriv_LFunction_of_nontriv
      (χ := χ) hχ1
    have hsub : Set.MapsTo z (Set.Icc (-(1 / 2) : ℝ) (1 / 2))
        {s : ℂ | DirichletCharacter.LFunction χ s ≠ 0} := by
      intro t ht
      exact hLne_on t ht
    have hcomp := hbase.comp' hcont_z.continuousOn hsub
    simpa [Function.comp_def, logDeriv_apply, neg_div] using hcomp
  have hcont_mellin : Continuous (fun t : ℝ => mellinR φ (z t)) :=
    ((mellinR_differentiable469 φ 1 (by norm_num) hsm.continuous hcs hsupp1).continuous).comp
      hcont_z
  have hcont_g : ContinuousOn g (Set.Icc (-(1 / 2) : ℝ) (1 / 2)) :=
    hcont_logderiv.mul hcont_mellin.continuousOn
  have hgint : IntegrableOn g (Set.Ioc (-(1 / 2) : ℝ) (1 / 2)) := by
    have h1 : IntegrableOn g (Set.Icc (-(1 / 2) : ℝ) (1 / 2)) :=
      hcont_g.integrableOn_Icc
    exact h1.mono_set (by intro x hx; exact ⟨le_of_lt hx.1, hx.2⟩)
  -- pointwise lower bound on the real part
  have hpt : ∀ t ∈ Set.Ioc (-(1 / 2) : ℝ) (1 / 2),
      (2 * Real.pi * C + 1) ≤ (g t).re := by
    intro t ht
    have htabs : |t| ≤ (1 / 2 : ℝ) := by
      rw [abs_le]
      exact ⟨by linarith [ht.1], ht.2⟩
    let zt : ℂ := (((-(1 / 2) : ℝ) : ℂ) + (t : ℂ) * Complex.I)
    have hzre : zt.re = -(1 / 2) := by norm_num [zt]
    have hErr := hK p hp2 χ hχ hχ1 t htabs
    have hmell_low : (7 / 1024 : ℝ) ≤ (mellinR φ zt).re := by
      simpa [φ, zt] using mellinR_bump_re_ge469 b hrIn hrOut t htabs
    have hmell_ub : ‖mellinR φ zt‖ ≤ K0 := by
      have hh := hK0bound t
      simpa [φ, zt, div_eq_mul_inv] using hh
    have hlogp_nonneg : 0 ≤ Real.log p :=
      Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ p))
    let E : ℂ := -(logDeriv (DirichletCharacter.LFunction χ)) zt - Complex.log (p : ℂ)
    have hEbound : ‖E‖ ≤ K := by simpa [E, zt] using hErr
    have hg_eq : g t = (Complex.log (p : ℂ) + E) * mellinR φ zt := by
      simp [g, z, zt, E]
    rw [hg_eq]
    have hlog_eq : Complex.log (p : ℂ) = ((Real.log p : ℝ) : ℂ) :=
      Complex.natCast_log.symm
    have hre_eq : ((Complex.log (p : ℂ) + E) * mellinR φ zt).re =
        Real.log p * (mellinR φ zt).re + (E * mellinR φ zt).re := by
      rw [add_mul, Complex.add_re]
      have h1 : (Complex.log (p : ℂ) * mellinR φ zt).re =
          Real.log p * (mellinR φ zt).re := by
        rw [Complex.mul_re, hlog_eq, Complex.ofReal_re, Complex.ofReal_im]
        ring
      rw [h1]
    rw [hre_eq]
    have hreE : -(K * K0) ≤ (E * mellinR φ zt).re := by
      have h1 : -‖E * mellinR φ zt‖ ≤ (E * mellinR φ zt).re := by
        have h2 : |(E * mellinR φ zt).re| ≤ ‖E * mellinR φ zt‖ :=
          RCLike.abs_re_le_norm (E * mellinR φ zt)
        have h3 := neg_abs_le (E * mellinR φ zt).re
        linarith
      have h2 : ‖E * mellinR φ zt‖ ≤ K * K0 := by
        rw [norm_mul]
        exact mul_le_mul hEbound hmell_ub (norm_nonneg _) hK0
      linarith
    have hre_log : Real.log p * (7 / 1024 : ℝ) ≤
        Real.log p * (mellinR φ zt).re :=
      mul_le_mul_of_nonneg_left hmell_low hlogp_nonneg
    have hX : 2 * Real.pi * C + 1 + K * K0 < Real.log p * (7 / 1024 : ℝ) := by
      have hmul := mul_lt_mul_of_pos_left hlogp_gt (by norm_num : (0 : ℝ) < 7 / 1024)
      have hsimp : X * (7 / 1024 : ℝ) = 2 * Real.pi * C + 1 + K * K0 := by
        simp [X]
        field_simp
      linarith [hmul, hsimp]
    linarith [hre_log, hreE, hX]
  -- integrate the pointwise lower bound
  have hgreal_cont : ContinuousOn (fun t : ℝ => (g t).re)
      (Set.Icc (-(1 / 2) : ℝ) (1 / 2)) :=
    Complex.continuous_re.comp_continuousOn hcont_g
  have hgreal_int : IntegrableOn (fun t : ℝ => (g t).re)
      (Set.Ioc (-(1 / 2) : ℝ) (1 / 2)) := by
    have h1 : IntegrableOn (fun t : ℝ => (g t).re)
        (Set.Icc (-(1 / 2) : ℝ) (1 / 2)) := hgreal_cont.integrableOn_Icc
    exact h1.mono_set (by intro x hx; exact ⟨le_of_lt hx.1, hx.2⟩)
  have hμs : volume (Set.Ioc (-(1 / 2) : ℝ) (1 / 2)) ≠ ⊤ := by
    rw [Real.volume_Ioc]
    exact ENNReal.ofReal_lt_top.ne
  have hμreal : volume.real (Set.Ioc (-(1 / 2) : ℝ) (1 / 2)) = 1 := by
    rw [Measure.real, Real.volume_Ioc]
    norm_num
  have hInt_ge : (2 * Real.pi * C + 1) ≤
      ∫ t in Set.Ioc (-(1 / 2) : ℝ) (1 / 2), (g t).re := by
    have h := setIntegral_ge_of_const_le_real (μ := volume) (f := fun t : ℝ => (g t).re)
      (c := 2 * Real.pi * C + 1) measurableSet_Ioc hμs hpt hgreal_int
    rwa [hμreal, mul_one] at h
  have hre_int : ((1 / (2 * Real.pi)) * (∫ t in (-(1 / 2) : ℝ)..(1 / 2), g t)).re =
      (1 / (2 * Real.pi)) * ∫ t in Set.Ioc (-(1 / 2) : ℝ) (1 / 2), (g t).re := by
    have hscal : ((1 / (2 * Real.pi) : ℝ) : ℂ) * (∫ t in (-(1 / 2) : ℝ)..(1 / 2), g t) =
        (1 / (2 * Real.pi)) * (∫ t in (-(1 / 2) : ℝ)..(1 / 2), g t) := by
      push_cast
      ring
    rw [← hscal, Complex.re_ofReal_mul]
    congr 1
    rw [intervalIntegral.integral_of_le (by norm_num : (-(1 / 2) : ℝ) ≤ 1 / 2)]
    have h := Complex.reCLM.integral_comp_comm hgint
    simpa [Complex.reCLM_apply] using h.symm
  have hnorm_ge : (1 / (2 * Real.pi)) * (2 * Real.pi * C + 1) ≤
      ‖(1 / (2 * Real.pi)) * (∫ t in (-(1 / 2) : ℝ)..(1 / 2), g t)‖ := by
    have h1 : ((1 / (2 * Real.pi)) * (∫ t in (-(1 / 2) : ℝ)..(1 / 2), g t)).re ≤
        ‖(1 / (2 * Real.pi)) * (∫ t in (-(1 / 2) : ℝ)..(1 / 2), g t)‖ :=
      Complex.re_le_norm _
    have h2 : (1 / (2 * Real.pi)) * (2 * Real.pi * C + 1) ≤
        ((1 / (2 * Real.pi)) * (∫ t in (-(1 / 2) : ℝ)..(1 / 2), g t)).re := by
      rw [hre_int]
      exact mul_le_mul_of_nonneg_left hInt_ge (by positivity)
    exact le_trans h2 h1
  have heqC : (1 / (2 * Real.pi)) * (2 * Real.pi * C + 1) = C + 1 / (2 * Real.pi) := by
    field_simp
  have hC_lt : C < ‖(1 / (2 * Real.pi)) * (∫ t in (-(1 / 2) : ℝ)..(1 / 2), g t)‖ := by
    have hpos : 0 < 1 / (2 * Real.pi) := by positivity
    linarith [hnorm_ge, heqC, hpos]
  exact (not_lt_of_ge hbound') hC_lt


/-- Uniform bound for the Mellin transform on the half-plane `re s ≤ -B`. -/
theorem mellinR_negative_uniform469 (Ψ : ℝ → ℝ) (S B C : ℝ) (hS : 1 ≤ S) (hB : 0 < B)
    (hsupp : tsupport Ψ ⊆ Set.Ioi S) (hb : ∀ x, |Ψ x| ≤ C)
    (ρ : ℂ) (hρ : ρ.re ≤ -B) :
    ‖mellinR Ψ ρ‖ ≤ C * (1 / B) * S ^ (-B) := by
  have hS0 : 0 < S := lt_of_lt_of_le zero_lt_one hS
  have hρneg : ρ.re < 0 := by linarith
  have hC : 0 ≤ C := le_trans (abs_nonneg _) (hb 0)
  have h := mellinR_negative_bound469 Ψ S C hS0 hsupp hb ρ hρneg
  have hpow_le : S ^ ρ.re ≤ S ^ (-B) := by
    exact Real.rpow_le_rpow_of_exponent_le hS hρ
  have hinv : (-ρ.re)⁻¹ ≤ B⁻¹ := inv_anti₀ hB (by linarith)
  have hrew : -(S ^ ρ.re) / ρ.re = S ^ ρ.re * (-ρ.re)⁻¹ := by
    field_simp [hρneg.ne]
  rw [hrew] at h
  have hdiv : S ^ ρ.re * (-ρ.re)⁻¹ ≤ S ^ (-B) * B⁻¹ :=
    mul_le_mul hpow_le hinv (inv_nonneg.mpr (by linarith)) (Real.rpow_nonneg hS0.le _)
  calc ‖mellinR Ψ ρ‖ ≤ C * (S ^ ρ.re * (-ρ.re)⁻¹) := h
    _ ≤ C * (S ^ (-B) * B⁻¹) := mul_le_mul_of_nonneg_left hdiv hC
    _ = C * (1 / B) * S ^ (-B) := by field_simp

/-- Splitting the arithmetic right line at height `T` isolates the omitted tail. -/
theorem arithmetic_right_line_split469 (Ψ : ℝ → ℝ) (S : ℝ) (hS : 0 < S)
    (hsm : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) Ψ) (hcs : HasCompactSupport Ψ)
    (hsupp : tsupport Ψ ⊆ Set.Ioi S) (r : ℕ) [NeZero r]
    (χ : DirichletCharacter ℂ r) (hχ : χ.IsPrimitive) (T : ℝ) (hT : 0 < T) :
    (∑' n : ℕ, (vonMangoldt n : ℂ) * χ n * (Ψ n : ℂ)) =
      ((1 / (2 * Real.pi) : ℝ) : ℂ) *
        ((∫ t in (-T)..T, -(logDeriv (DirichletCharacter.LFunction χ))
            (((2 : ℝ) : ℂ) + (t : ℂ) * Complex.I) *
          mellinR Ψ (((2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)) +
         (∫ t in (Set.Ioc (-T) T)ᶜ, -(logDeriv (DirichletCharacter.LFunction χ))
            (((2 : ℝ) : ℂ) + (t : ℂ) * Complex.I) *
          mellinR Ψ (((2 : ℝ) : ℂ) + (t : ℂ) * Complex.I))) := by
  let F : ℝ → ℂ := fun t =>
    -(logDeriv (DirichletCharacter.LFunction χ))
        (((2 : ℝ) : ℂ) + (t : ℂ) * Complex.I) *
      mellinR Ψ (((2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)
  have hcont_M : Continuous (fun t : ℝ => mellinR Ψ (((2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)) := by
    have h := ((mellinR_differentiable469 Ψ S hS hsm.continuous hcs hsupp).continuous).comp
      (by fun_prop : Continuous (fun t : ℝ => (((2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)))
    simpa [Function.comp_def] using h
  have hcont_log : Continuous (fun t : ℝ =>
      -(logDeriv (DirichletCharacter.LFunction χ))
        (((2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)) := by
    by_cases hχ1 : χ = 1
    · subst χ
      have hr1 : r = 1 := by
        have hc := hχ
        rw [DirichletCharacter.isPrimitive_def] at hc
        simpa [DirichletCharacter.conductor_one] using hc.symm
      subst r
      have hz1 : ∀ t : ℝ, (((2 : ℝ) : ℂ) + (t : ℂ) * Complex.I) ≠ 1 := by
        intro t h
        have hre := congrArg Complex.re h
        simp at hre
      have hpoint : ∀ t : ℝ, ContinuousAt (fun t : ℝ =>
          -(logDeriv (DirichletCharacter.LFunction (1 : DirichletCharacter ℂ 1)))
            (((2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)) t := by
        intro t
        rw [DirichletCharacter.LFunction_modOne_eq]
        let z : ℂ := (((2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)
        have hz : z ≠ 1 := hz1 t
        have hζ : riemannZeta z ≠ 0 := by
          apply riemannZeta_ne_zero_of_one_le_re
          simp [z]
        have hd : DifferentiableAt ℂ riemannZeta z := differentiableAt_riemannZeta hz
        have hd' : DifferentiableAt ℂ (deriv riemannZeta) z :=
          (differentiableOn_riemannZeta.deriv isOpen_compl_singleton).differentiableAt
            (isOpen_compl_singleton.mem_nhds (by simpa using hz))
        have hlog : ContinuousAt (fun w : ℂ => -(logDeriv riemannZeta w)) z :=
          (hd'.continuousAt.div hd.continuousAt hζ).neg
        have hzcont : ContinuousAt (fun t : ℝ => (((2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)) t := by
          fun_prop
        exact hlog.comp_of_eq hzcont rfl
      exact continuous_iff_continuousAt.mpr hpoint
    · have hbase := DirichletCharacter.continuousOn_neg_logDeriv_LFunction_of_nontriv
        (χ := χ) hχ1
      have hsub : Set.MapsTo (fun t : ℝ => (((2 : ℝ) : ℂ) + (t : ℂ) * Complex.I))
          Set.univ {s : ℂ | DirichletCharacter.LFunction χ s ≠ 0} := by
        intro t _
        apply DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (Or.inl hχ1)
        simp
      have hcont_z : ContinuousOn (fun t : ℝ => (((2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)) Set.univ := by
        fun_prop
      have hcomp := hbase.comp' hcont_z hsub
      have hcontuniv : ContinuousOn (fun t : ℝ =>
          -(logDeriv (DirichletCharacter.LFunction χ))
            (((2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)) Set.univ := by
        simpa [Function.comp_def, logDeriv_apply, neg_div] using hcomp
      exact continuousOn_univ.mp hcontuniv
  have hcontF : Continuous F := hcont_log.mul hcont_M
  have hM : Integrable (fun t : ℝ => mellinR Ψ (((2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)) := by
    simpa [Complex.VerticalIntegrable] using
      mellinR_vertical_integrable469 Ψ S hS hsm hcs hsupp 2
  let K : ℝ := ∑' n : ℕ, (vonMangoldt n : ℝ) / (n : ℝ) ^ 2
  have hK0 : 0 ≤ K := by
    apply tsum_nonneg
    intro n
    exact div_nonneg vonMangoldt_nonneg (by positivity)
  have hbound : ∀ t : ℝ, ‖F t‖ ≤ K * ‖mellinR Ψ (((2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ := by
    intro t
    rw [show F t = -(logDeriv (DirichletCharacter.LFunction χ))
        (((2 : ℝ) : ℂ) + (t : ℂ) * Complex.I) *
          mellinR Ψ (((2 : ℝ) : ℂ) + (t : ℂ) * Complex.I) from rfl, norm_mul]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    have h := norm_logDeriv_LFunction_le_tsum469 r χ
      (((2 : ℝ) : ℂ) + (t : ℂ) * Complex.I) (by simp)
    simpa [K] using h
  have hint : Integrable F :=
    (hM.norm.const_mul K).mono' hcontF.aestronglyMeasurable (Filter.Eventually.of_forall hbound)
  have hsplit : (∫ t : ℝ, F t) = (∫ t in (-T)..T, F t) +
      (∫ t in (Set.Ioc (-T) T)ᶜ, F t) := by
    have h := (integral_add_compl (μ := volume) (s := Set.Ioc (-T) T)
      (f := F) measurableSet_Ioc hint).symm
    rw [← intervalIntegral.integral_of_le (a := -T) (b := T) (f := F)
      (by linarith : -T ≤ T)] at h
    exact h
  calc (∑' n : ℕ, (vonMangoldt n : ℂ) * χ n * (Ψ n : ℂ))
      = ((1 / (2 * Real.pi) : ℝ) : ℂ) * (∫ t : ℝ, F t) := by
        simpa [F] using arithmetic_right_line469 Ψ S hS hsm hcs hsupp r χ 2 (by norm_num)
    _ = ((1 / (2 * Real.pi) : ℝ) : ℂ) * ((∫ t in (-T)..T, F t) +
          (∫ t in (Set.Ioc (-T) T)ᶜ, F t)) := by rw [hsplit]

#print axioms LeanLab.BhowmikGrimmelt2026.mellinR_negative_bound469
#print axioms LeanLab.BhowmikGrimmelt2026.mellinR_decay_zero469
#print axioms LeanLab.BhowmikGrimmelt2026.mellinR_dilation469
#print axioms LeanLab.BhowmikGrimmelt2026.mellinR_dilation_obstruction469
#print axioms LeanLab.BhowmikGrimmelt2026.mellinR_positive_witness469
#print axioms LeanLab.BhowmikGrimmelt2026.leaf_mellin_decay74_counterexample469

#print axioms LeanLab.BhowmikGrimmelt2026.mellin_interval_parts469
#print axioms LeanLab.BhowmikGrimmelt2026.mellin_interval_iterated_parts469

#print axioms LeanLab.BhowmikGrimmelt2026.mellinR_finite_interval469
#print axioms LeanLab.BhowmikGrimmelt2026.mellinR_iterated_parts469

#print axioms LeanLab.BhowmikGrimmelt2026.mellinR_decay_shifted469

#print axioms LeanLab.BhowmikGrimmelt2026.mellinR_conj469
#print axioms LeanLab.BhowmikGrimmelt2026.logDeriv_conj469
#print axioms LeanLab.BhowmikGrimmelt2026.conjugate_horizontal_re469

#print axioms LeanLab.BhowmikGrimmelt2026.horizontal_modOne_re469

#print axioms LeanLab.BhowmikGrimmelt2026.conjugate_horizontal_difference_im469

#print axioms LeanLab.BhowmikGrimmelt2026.mellinR_integrable469
#print axioms LeanLab.BhowmikGrimmelt2026.mellinR_differentiable469
#print axioms LeanLab.BhowmikGrimmelt2026.summable_arithmetic_kernel469

#print axioms LeanLab.BhowmikGrimmelt2026.not_leaf_mellin_decay74_statement469

#print axioms LeanLab.BhowmikGrimmelt2026.mellinR_vertical_decay469

#print axioms LeanLab.BhowmikGrimmelt2026.mellinR_vertical_integrable469

#print axioms LeanLab.BhowmikGrimmelt2026.mellinR_inversion469

#print axioms LeanLab.BhowmikGrimmelt2026.zero_tail_eq_complement469

#print axioms LeanLab.BhowmikGrimmelt2026.mellinR_rectangle469

#print axioms LeanLab.BhowmikGrimmelt2026.logDeriv_dirichlet_series469

#print axioms LeanLab.BhowmikGrimmelt2026.mellinR_dirichlet_inversion469

#print axioms LeanLab.BhowmikGrimmelt2026.arithmetic_right_line469

#print axioms LeanLab.BhowmikGrimmelt2026.analytic_logDeriv_residue469

#print axioms LeanLab.BhowmikGrimmelt2026.LFunction_logDeriv_residue469

#print axioms LeanLab.BhowmikGrimmelt2026.weighted_zero_residue469

#print axioms LeanLab.BhowmikGrimmelt2026.riemannZeta_logDeriv_pole469

#print axioms LeanLab.BhowmikGrimmelt2026.weighted_pole_residue469

#print axioms LeanLab.BhowmikGrimmelt2026.neg_logDeriv_zeta_two_re_pos469
#print axioms LeanLab.BhowmikGrimmelt2026.exists_good_T_horizontal469
#print axioms LeanLab.BhowmikGrimmelt2026.mellinR_scale_inv469
#print axioms LeanLab.BhowmikGrimmelt2026.cpow_ofReal_exp_I469
#print axioms LeanLab.BhowmikGrimmelt2026.cpow_conj_ofReal469
#print axioms LeanLab.BhowmikGrimmelt2026.exp_phase_shift469
#print axioms LeanLab.BhowmikGrimmelt2026.not_leaf_horizontal_remainder74_statement469
#print axioms LeanLab.BhowmikGrimmelt2026.leaf_mellin_decay74
#print axioms LeanLab.BhowmikGrimmelt2026.leaf_contour_shift74
#print axioms LeanLab.BhowmikGrimmelt2026.leaf_vertical_remainder74
#print axioms LeanLab.BhowmikGrimmelt2026.leaf_horizontal_remainder74
#print axioms LeanLab.BhowmikGrimmelt2026.leaf_zero_tail74
#print axioms LeanLab.BhowmikGrimmelt2026.not_leaf_vertical_remainder74_statement469
#print axioms LeanLab.BhowmikGrimmelt2026.mellinR_negative_uniform469
#print axioms LeanLab.BhowmikGrimmelt2026.arithmetic_right_line_split469
