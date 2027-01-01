/-
Split of `leaf_P01_nonprincipal_exceptional_lower` of
`LeanLab.BHP1997.SPLIT_leaf_P01_nonprincipal_exceptional` into three leaves.
The first two leaves carry the fixed-height mean square of the short window
sums over the non-principal characters outside the exceptional family, each on
one half of the lower shift range. The third leaf is the interchange identity
between the character sum and the y-integral. The assembly theorem
`leaf_P01_nonprincipal_exceptional_lower_split` has the same statement as the
namesake theorem in the imported module and is derived from the three leaves
with no open step of its own.
-/
import LeanLab.BHP1997.SPLIT_leaf_P01_nonprincipal_exceptional

namespace LeanLab.BHP1997.SplitP01
open Classical Complex Decomp132 DecompC165b DecompC165d LowerShortC165
open scoped BigOperators
set_option maxHeartbeats 400000

/-- LEAF: Step 1 of the lower-half split. The fixed-height mean square at the
height y, summed over the non-principal characters outside the exceptional
family, while z stays in the lower half of the lower shift range, from
q * sieveQ ε x / (6 * x ^ (11 / 20 + ε)) up to q * sieveQ ε x / (2 * x ^ (11 / 20 + ε)).
This is the analytic heart of the estimate at this range of z. The y-integral
and the interchange are assembled from this bound and the next two leaves. -/
theorem leaf_P01_lower_slice_bound_low_band
    (h4 : Thm4.Theorem4Paper) (h9 : MeanValue132.Lemma9)
    (ω : ℝ → ℝ)
    (hω : LeanLab.ChenDoubleSieve.Wu04Functional.IsBuchstab ω)
    (hz : LeanLab.ChenDoubleSieve.Wu04Functional.ZeroBelowOne ω)
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1/10^8)
    {E : ℝ → ℝ → (q : ℕ) → Finset (DirichletCharacter ℂ q)}
    (hcard : ∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ q : ℕ,
        1 ≤ q → q ≤ sieveQ ε x →
        ((E A x q).card : ℝ) ≤ C * (q : ℝ) ^ (1 / 2 : ℝ) * Real.log x ^ (-2 * A)) :
    ∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ q : ℕ,
        1 ≤ q → q ≤ sieveQ ε x →
        ∀ z : ℝ, (q * sieveQ ε x : ℝ) / (6 * x ^ (11 / 20 + ε)) ≤ z →
          z ≤ (q * sieveQ ε x : ℝ) / (2 * x ^ (11 / 20 + ε)) →
          ∀ y : ℝ, x ^ (11 / 20 + ε) / 2 ≤ y → y ≤ 3 * x ^ (11 / 20 + ε) →
            ∑ χ ∈ ((Finset.univ : Finset (DirichletCharacter ℂ q)) \ E A x q).filter
                (fun χ => χ ≠ 1),
              ‖∑ m ∈ (rightInterval ε x).filter
                  (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + y * z),
                ((lowerShortWeight ω ε x m : ℂ) * χ (m : ZMod q))‖ ^ 2 ≤
                    C * ((q : ℝ) * sieveQ ε x) ^ 2 * Real.log x ^ (-A) := by
  sorry

/-- LEAF: Step 2 of the lower-half split. The fixed-height mean square at the
height y, summed over the non-principal characters outside the exceptional
family, while z stays in the upper half of the lower shift range, from
q * sieveQ ε x / (2 * x ^ (11 / 20 + ε)) up to q * sieveQ ε x / x ^ (11 / 20 + ε).
This is the analytic heart of the estimate at this range of z. The y-integral
and the interchange are assembled from this bound and the other two leaves. -/
theorem leaf_P01_lower_slice_bound_high_band
    (h4 : Thm4.Theorem4Paper) (h9 : MeanValue132.Lemma9)
    (ω : ℝ → ℝ)
    (hω : LeanLab.ChenDoubleSieve.Wu04Functional.IsBuchstab ω)
    (hz : LeanLab.ChenDoubleSieve.Wu04Functional.ZeroBelowOne ω)
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1/10^8)
    {E : ℝ → ℝ → (q : ℕ) → Finset (DirichletCharacter ℂ q)}
    (hcard : ∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ q : ℕ,
        1 ≤ q → q ≤ sieveQ ε x →
        ((E A x q).card : ℝ) ≤ C * (q : ℝ) ^ (1 / 2 : ℝ) * Real.log x ^ (-2 * A)) :
    ∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ q : ℕ,
        1 ≤ q → q ≤ sieveQ ε x →
        ∀ z : ℝ, (q * sieveQ ε x : ℝ) / (2 * x ^ (11 / 20 + ε)) ≤ z →
          z ≤ q * sieveQ ε x / x ^ (11 / 20 + ε) →
          ∀ y : ℝ, x ^ (11 / 20 + ε) / 2 ≤ y → y ≤ 3 * x ^ (11 / 20 + ε) →
            ∑ χ ∈ ((Finset.univ : Finset (DirichletCharacter ℂ q)) \ E A x q).filter
                (fun χ => χ ≠ 1),
              ‖∑ m ∈ (rightInterval ε x).filter
                  (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + y * z),
                ((lowerShortWeight ω ε x m : ℂ) * χ (m : ZMod q))‖ ^ 2 ≤
                    C * ((q : ℝ) * sieveQ ε x) ^ 2 * Real.log x ^ (-A) := by
  sorry

/-- The slice set `{y : ℝ | y ≤ (m:ℝ) ∧ (m:ℝ) ≤ y + y*z}` is measurable: it is
the interval `Set.Iic m` intersected with the preimage of `Set.Ici m` under the
affine map `y ↦ y + y*z`. Private helper for the exchange leaf. -/
private theorem slice_measurableSet_k3v9 (z : ℝ) (m : ℕ) :
    MeasurableSet {y : ℝ | y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + y * z} := by
  have h1 : MeasurableSet {y : ℝ | y ≤ (m : ℝ)} := measurableSet_Iic
  have hf : Measurable fun y : ℝ => y + y * z :=
    measurable_id.add (measurable_id.mul measurable_const)
  have h2 : MeasurableSet {y : ℝ | (m : ℝ) ≤ y + y * z} := measurableSet_Ici.preimage hf
  exact h1.inter h2

/-- The constant-term summand `y ↦ if y ≤ m ∧ m ≤ y + y*z then c else 0` is
measurable: it is `c` on a measurable set and `0` elsewhere. Private helper for
the exchange leaf. -/
private theorem slice_measurable_ite_k3v9 (z : ℝ) (c : ℂ) (m : ℕ) :
    Measurable fun y : ℝ => if y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + y * z then c else 0 :=
  Measurable.ite (slice_measurableSet_k3v9 z m) measurable_const measurable_const

/-- The constant-term summand `y ↦ if y ≤ m ∧ m ≤ y + y*z then c else 0` is
interval integrable on any finite interval: bounded and measurable. Private
helper for the exchange leaf. -/
private theorem slice_intervalIntegrable_ite_k3v9 (a b z : ℝ) (c : ℂ) (m : ℕ) :
    IntervalIntegrable (fun y : ℝ => if y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + y * z then c else 0)
      MeasureTheory.volume a b := by
  have hfin : MeasureTheory.volume (Set.uIoc a b) < ⊤ :=
    Eq.trans_lt (Real.volume_uIoc (a := a) (b := b))
      (ENNReal.ofReal_lt_top (r := |b - a|))
  have hmeas : MeasureTheory.AEStronglyMeasurable (fun y : ℝ =>
      if y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + y * z then c else 0) (MeasureTheory.volume.restrict (Set.uIoc a b)) :=
    (slice_measurable_ite_k3v9 z c m).aestronglyMeasurable
  have hbdd : ∀ y : ℝ, ‖if y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + y * z then c else 0‖ ≤ ‖c‖ := by
    intro y
    by_cases hy : y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + y * z
    · rw [ite_eq_left hy]
    · rw [ite_eq_right hy, norm_zero]
      exact norm_nonneg c
  refine intervalIntegrable_iff.mpr
    (MeasureTheory.IntegrableOn.of_bound hfin hmeas ‖c‖ (Filter.Eventually.of_forall hbdd))

/-- The bound-`M` control of the window sum: pointwise in `y`, the norm of
`u y = Σ m ∈ rightInterval ε x, (if y ≤ m ∧ m ≤ y + y*z then c m else 0)` is at
most `Σ m, ‖c m‖`. Private helper for the exchange leaf. -/
private theorem window_norm_sum_bound_k3v9 (ω : ℝ → ℝ) (ε x z : ℝ) {q : ℕ}
    (χ : DirichletCharacter ℂ q) (y : ℝ) :
    ‖∑ m ∈ rightInterval ε x,
        (if y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + y * z then
          ((lowerShortWeight ω ε x m : ℂ) * χ (m : ZMod q)) else 0)‖
      ≤ ∑ m ∈ rightInterval ε x,
          ‖(lowerShortWeight ω ε x m : ℂ) * χ (m : ZMod q)‖ := by
  have h1 : ‖∑ m ∈ rightInterval ε x,
        (if y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + y * z then
          ((lowerShortWeight ω ε x m : ℂ) * χ (m : ZMod q)) else 0)‖
      ≤ ∑ m ∈ rightInterval ε x,
          ‖if y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + y * z then
            ((lowerShortWeight ω ε x m : ℂ) * χ (m : ZMod q)) else 0‖ :=
    norm_sum_le _ _
  refine h1.trans (Finset.sum_le_sum fun m _ => ?_)
  by_cases hy : y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + y * z
  · rw [ite_eq_left hy]
  · rw [ite_eq_right hy, norm_zero]
    exact norm_nonneg _

/-- The integrand `y ↦ ‖Σ_{m ∈ window} b0(m) χ(m)‖ ^ 2` of the lower-half
window sums is interval integrable on the integration interval of the exchange
leaf: it is the square of the norm of a finite sum of bounded measurable
functions, hence bounded and measurable, and the interval has finite MeasureTheory.volume.
Private helper for the exchange leaf. -/
private theorem window_integrand_intervalIntegrable_k3v9 (ω : ℝ → ℝ) (ε x z : ℝ)
    {q : ℕ} (χ : DirichletCharacter ℂ q) :
    IntervalIntegrable (fun y =>
      ‖∑ m ∈ (rightInterval ε x).filter (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + y * z),
        ((lowerShortWeight ω ε x m : ℂ) * χ (m : ZMod q))‖ ^ 2)
      MeasureTheory.volume (x ^ (11 / 20 + ε) / 2) (3 * x ^ (11 / 20 + ε)) := by
  set S := rightInterval ε x with hS
  set c : ℕ → ℂ := fun m => (lowerShortWeight ω ε x m : ℂ) * χ (m : ZMod q) with hc
  set M : ℝ := ∑ m ∈ S, ‖c m‖ with hM
  have hM0 : 0 ≤ M := Finset.sum_nonneg fun m _ => norm_nonneg _
  have hfun : (fun y =>
      ‖∑ m ∈ (rightInterval ε x).filter (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + y * z),
        ((lowerShortWeight ω ε x m : ℂ) * χ (m : ZMod q))‖ ^ 2)
      = fun y => ‖∑ m ∈ S, (if y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + y * z then c m else 0)‖ ^ 2 := by
    funext y
    rw [Finset.sum_filter]
  rw [hfun]
  have hu : Measurable (fun y : ℝ =>
      ∑ m ∈ S, (if y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + y * z then c m else 0)) := by
    refine Finset.measurable_sum S (fun m _ => ?_)
    exact slice_measurable_ite_k3v9 z (c m) m
  have hnorm : Measurable (fun y : ℝ =>
      ‖∑ m ∈ S, (if y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + y * z then c m else 0)‖) := hu.norm
  have hsq : Measurable (fun y : ℝ =>
      ‖∑ m ∈ S, (if y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + y * z then c m else 0)‖ ^ 2) := by
    rw [show (fun y : ℝ => ‖∑ m ∈ S, (if y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + y * z then c m else 0)‖ ^ 2)
        = (fun y : ℝ => ‖∑ m ∈ S, (if y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + y * z then c m else 0)‖
            * ‖∑ m ∈ S, (if y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + y * z then c m else 0)‖) from
      funext fun _ => pow_two _]
    exact hnorm.mul hnorm
  have hfin : MeasureTheory.volume (Set.uIoc (x ^ (11 / 20 + ε) / 2) (3 * x ^ (11 / 20 + ε))) < ⊤ :=
    Eq.trans_lt (Real.volume_uIoc (a := x ^ (11 / 20 + ε) / 2) (b := 3 * x ^ (11 / 20 + ε)))
      (ENNReal.ofReal_lt_top (r := |3 * x ^ (11 / 20 + ε) - x ^ (11 / 20 + ε) / 2|))
  have hmeas : MeasureTheory.AEStronglyMeasurable
      (fun y : ℝ => ‖∑ m ∈ S, (if y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + y * z then c m else 0)‖ ^ 2)
      (MeasureTheory.volume.restrict (Set.uIoc (x ^ (11 / 20 + ε) / 2) (3 * x ^ (11 / 20 + ε)))) :=
    hsq.aestronglyMeasurable
  have hbdd : ∀ y : ℝ,
      ‖‖∑ m ∈ S, (if y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + y * z then c m else 0)‖ ^ 2‖ ≤ M ^ 2 := by
    intro y
    have h0 := norm_nonneg (∑ m ∈ S, (if y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + y * z then c m else 0))
    have h1 := window_norm_sum_bound_k3v9 ω ε x z χ y
    have h2 : ‖∑ m ∈ S, (if y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + y * z then c m else 0)‖ ^ 2
        ≤ M ^ 2 := pow_le_pow_left₀ h0 h1 2
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact h2
  refine intervalIntegrable_iff.mpr
    (MeasureTheory.IntegrableOn.of_bound hfin hmeas (M ^ 2) (Filter.Eventually.of_forall hbdd))

/-- LEAF: Step 3 of the lower-half split. Interchanging the finite character
sum over the non-principal characters outside the exceptional family with the
y-integral over the window. This is the interchange identity only; the bound
comes from the other two leaves and is glued in the assembly step. -/
theorem leaf_P01_lower_integral_sum_exchange
    {ω : ℝ → ℝ} {ε x z : ℝ} {q : ℕ} (A : ℝ)
    (E : ℝ → ℝ → (r : ℕ) → Finset (DirichletCharacter ℂ r)) :
    ∑ χ ∈ ((Finset.univ : Finset (DirichletCharacter ℂ q)) \ E A x q).filter
        (fun χ => χ ≠ 1),
      ∫ y in (x ^ (11 / 20 + ε) / 2)..(3 * x ^ (11 / 20 + ε)),
        ‖∑ m ∈ (rightInterval ε x).filter
            (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + y * z),
          ((lowerShortWeight ω ε x m : ℂ) * χ (m : ZMod q))‖ ^ 2
    = ∫ y in (x ^ (11 / 20 + ε) / 2)..(3 * x ^ (11 / 20 + ε)),
        ∑ χ ∈ ((Finset.univ : Finset (DirichletCharacter ℂ q)) \ E A x q).filter
            (fun χ => χ ≠ 1),
          ‖∑ m ∈ (rightInterval ε x).filter
              (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + y * z),
            ((lowerShortWeight ω ε x m : ℂ) * χ (m : ZMod q))‖ ^ 2 := by
  rw [intervalIntegral.integral_finsetSum
    (fun χ _ => window_integrand_intervalIntegrable_k3v9 ω ε x z χ)]

/-- Assembly of `leaf_P01_nonprincipal_exceptional_lower` from the three
leaves above. The shift range is split at
q * sieveQ ε x / (2 * x ^ (11 / 20 + ε)); the two slice leaves bound the
character sum at each height y, the exchange leaf moves the character sum
outside the y-integral, and the y-integral of the bounded integrand is
compared with the constant times the window length. -/
theorem leaf_P01_nonprincipal_exceptional_lower_split (h4 : Thm4.Theorem4Paper) (h9 : MeanValue132.Lemma9) (ω : ℝ → ℝ) (hω : LeanLab.ChenDoubleSieve.Wu04Functional.IsBuchstab ω) (hz : LeanLab.ChenDoubleSieve.Wu04Functional.ZeroBelowOne ω) {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1/10^8) {E : ℝ → ℝ → (q : ℕ) → Finset (DirichletCharacter ℂ q)} (hcard : ∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ q : ℕ, 1 ≤ q → q ≤ sieveQ ε x → ((E A x q).card : ℝ) ≤ C * (q : ℝ) ^ (1 / 2 : ℝ) * Real.log x ^ (-2 * A)) : ∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ q : ℕ, 1 ≤ q → q ≤ sieveQ ε x → ∀ z : ℝ, (q * sieveQ ε x : ℝ) / (6 * x ^ (11 / 20 + ε)) ≤ z → z ≤ q * sieveQ ε x / x ^ (11 / 20 + ε) → ∑ χ ∈ ((Finset.univ : Finset (DirichletCharacter ℂ q)) \ E A x q).filter (fun χ => χ ≠ 1), ∫ y in (x ^ (11 / 20 + ε) / 2)..(3 * x ^ (11 / 20 + ε)), ‖∑ m ∈ (rightInterval ε x).filter (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + y * z), ((lowerShortWeight ω ε x m : ℂ) * χ (m : ZMod q))‖ ^ 2 ≤ C * ((q : ℝ) * sieveQ ε x) ^ 2 * x ^ (11 / 20 + ε) * Real.log x ^ (-A) := by
  intro A hA
  obtain ⟨C1, hC1⟩ :=
    leaf_P01_lower_slice_bound_low_band h4 h9 ω hω hz hε hε8 (E := E) hcard A hA
  obtain ⟨C2, hC2⟩ :=
    leaf_P01_lower_slice_bound_high_band h4 h9 ω hω hz hε hε8 (E := E) hcard A hA
  refine ⟨3 * |C1| + 3 * |C2| + 1, fun x hx q hq hqQ z hzlo hzhi => ?_⟩
  have hC1x : C1 ≤ x := by linarith [le_abs_self C1, abs_nonneg C1, abs_nonneg C2]
  have hC2x : C2 ≤ x := by linarith [le_abs_self C2, abs_nonneg C1, abs_nonneg C2]
  have hx1 : (1 : ℝ) ≤ x := by linarith [abs_nonneg C1, abs_nonneg C2]
  have hx0 : (0 : ℝ) ≤ x := by linarith
  have hlog0 : (0 : ℝ) ≤ Real.log x := Real.log_nonneg hx1
  have hLY : (0 : ℝ) ≤ Real.log x ^ (-A) := Real.rpow_nonneg hlog0 _
  have hY0 : (0 : ℝ) ≤ x ^ (11 / 20 + ε) := Real.rpow_nonneg hx0 _
  have hY2 : x ^ (11 / 20 + ε) / 2 ≤ 3 * x ^ (11 / 20 + ε) := by linarith
  have hY5 : (0 : ℝ) ≤ 3 * x ^ (11 / 20 + ε) - x ^ (11 / 20 + ε) / 2 := by linarith
  have hQQ0 : (0 : ℝ) ≤ ((q : ℝ) * sieveQ ε x) ^ 2 := sq_nonneg _
  have hD0 : (0 : ℝ) ≤ ((q : ℝ) * sieveQ ε x) ^ 2 * Real.log x ^ (-A) :=
    mul_nonneg hQQ0 hLY
  have hsum_nonneg : ∀ y : ℝ,
      0 ≤ ∑ χ ∈ ((Finset.univ : Finset (DirichletCharacter ℂ q)) \ E A x q).filter
          (fun χ => χ ≠ 1),
        ‖∑ m ∈ (rightInterval ε x).filter
            (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + y * z),
          ((lowerShortWeight ω ε x m : ℂ) * χ (m : ZMod q))‖ ^ 2 := fun y =>
    Finset.sum_nonneg (fun χ _ => sq_nonneg _)
  have hpoint : ∀ y : ℝ, x ^ (11 / 20 + ε) / 2 ≤ y → y ≤ 3 * x ^ (11 / 20 + ε) →
      ‖∑ χ ∈ ((Finset.univ : Finset (DirichletCharacter ℂ q)) \ E A x q).filter
          (fun χ => χ ≠ 1),
        ‖∑ m ∈ (rightInterval ε x).filter
            (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + y * z),
          ((lowerShortWeight ω ε x m : ℂ) * χ (m : ZMod q))‖ ^ 2‖
        ≤ (|C1| + |C2|) * ((q : ℝ) * sieveQ ε x) ^ 2 * Real.log x ^ (-A) := by
    intro y hy1 hy2
    rw [Real.norm_of_nonneg (hsum_nonneg y)]
    by_cases hz2 : z ≤ (q * sieveQ ε x : ℝ) / (2 * x ^ (11 / 20 + ε))
    · have hb := hC1 x hC1x q hq hqQ z hzlo hz2 y hy1 hy2
      calc ∑ χ ∈ ((Finset.univ : Finset (DirichletCharacter ℂ q)) \ E A x q).filter
              (fun χ => χ ≠ 1),
            ‖∑ m ∈ (rightInterval ε x).filter
                (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + y * z),
              ((lowerShortWeight ω ε x m : ℂ) * χ (m : ZMod q))‖ ^ 2
          ≤ C1 * ((q : ℝ) * sieveQ ε x) ^ 2 * Real.log x ^ (-A) := hb
        _ ≤ |C1| * ((q : ℝ) * sieveQ ε x) ^ 2 * Real.log x ^ (-A) := by
            calc C1 * ((q : ℝ) * sieveQ ε x) ^ 2 * Real.log x ^ (-A)
                = C1 * (((q : ℝ) * sieveQ ε x) ^ 2 * Real.log x ^ (-A)) := by ring
              _ ≤ |C1| * (((q : ℝ) * sieveQ ε x) ^ 2 * Real.log x ^ (-A)) :=
                  mul_le_mul_of_nonneg_right (le_abs_self C1) hD0
              _ = |C1| * ((q : ℝ) * sieveQ ε x) ^ 2 * Real.log x ^ (-A) := by ring
        _ ≤ (|C1| + |C2|) * ((q : ℝ) * sieveQ ε x) ^ 2 * Real.log x ^ (-A) := by
            calc |C1| * ((q : ℝ) * sieveQ ε x) ^ 2 * Real.log x ^ (-A)
                = |C1| * (((q : ℝ) * sieveQ ε x) ^ 2 * Real.log x ^ (-A)) := by ring
              _ ≤ (|C1| + |C2|) * (((q : ℝ) * sieveQ ε x) ^ 2 * Real.log x ^ (-A)) :=
                  mul_le_mul_of_nonneg_right
                    (by linarith [abs_nonneg C2]) hD0
              _ = (|C1| + |C2|) * ((q : ℝ) * sieveQ ε x) ^ 2 * Real.log x ^ (-A) := by ring
    · have hz3 : (q * sieveQ ε x : ℝ) / (2 * x ^ (11 / 20 + ε)) ≤ z := le_of_not_ge hz2
      have hb := hC2 x hC2x q hq hqQ z hz3 hzhi y hy1 hy2
      calc ∑ χ ∈ ((Finset.univ : Finset (DirichletCharacter ℂ q)) \ E A x q).filter
              (fun χ => χ ≠ 1),
            ‖∑ m ∈ (rightInterval ε x).filter
                (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + y * z),
              ((lowerShortWeight ω ε x m : ℂ) * χ (m : ZMod q))‖ ^ 2
          ≤ C2 * ((q : ℝ) * sieveQ ε x) ^ 2 * Real.log x ^ (-A) := hb
        _ ≤ |C2| * ((q : ℝ) * sieveQ ε x) ^ 2 * Real.log x ^ (-A) := by
            calc C2 * ((q : ℝ) * sieveQ ε x) ^ 2 * Real.log x ^ (-A)
                = C2 * (((q : ℝ) * sieveQ ε x) ^ 2 * Real.log x ^ (-A)) := by ring
              _ ≤ |C2| * (((q : ℝ) * sieveQ ε x) ^ 2 * Real.log x ^ (-A)) :=
                  mul_le_mul_of_nonneg_right (le_abs_self C2) hD0
              _ = |C2| * ((q : ℝ) * sieveQ ε x) ^ 2 * Real.log x ^ (-A) := by ring
        _ ≤ (|C1| + |C2|) * ((q : ℝ) * sieveQ ε x) ^ 2 * Real.log x ^ (-A) := by
            calc |C2| * ((q : ℝ) * sieveQ ε x) ^ 2 * Real.log x ^ (-A)
                = |C2| * (((q : ℝ) * sieveQ ε x) ^ 2 * Real.log x ^ (-A)) := by ring
              _ ≤ (|C1| + |C2|) * (((q : ℝ) * sieveQ ε x) ^ 2 * Real.log x ^ (-A)) :=
                  mul_le_mul_of_nonneg_right
                    (by linarith [abs_nonneg C1]) hD0
              _ = (|C1| + |C2|) * ((q : ℝ) * sieveQ ε x) ^ 2 * Real.log x ^ (-A) := by ring
  have hnorm : ‖∫ y in (x ^ (11 / 20 + ε) / 2)..(3 * x ^ (11 / 20 + ε)),
        ∑ χ ∈ ((Finset.univ : Finset (DirichletCharacter ℂ q)) \ E A x q).filter
          (fun χ => χ ≠ 1),
        ‖∑ m ∈ (rightInterval ε x).filter
            (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + y * z),
          ((lowerShortWeight ω ε x m : ℂ) * χ (m : ZMod q))‖ ^ 2‖
        ≤ (|C1| + |C2|) * ((q : ℝ) * sieveQ ε x) ^ 2 * Real.log x ^ (-A) *
            |3 * x ^ (11 / 20 + ε) - x ^ (11 / 20 + ε) / 2| :=
    intervalIntegral.norm_integral_le_of_norm_le_const (a := x ^ (11 / 20 + ε) / 2)
      (b := 3 * x ^ (11 / 20 + ε))
      (C := (|C1| + |C2|) * ((q : ℝ) * sieveQ ε x) ^ 2 * Real.log x ^ (-A))
      (fun y hy => by
        rw [Set.uIoc_of_le hY2] at hy
        exact hpoint y hy.1.le hy.2)
  have habs : |3 * x ^ (11 / 20 + ε) - x ^ (11 / 20 + ε) / 2|
      = 5 * x ^ (11 / 20 + ε) / 2 := by
    rw [abs_of_nonneg hY5]; ring
  rw [habs] at hnorm
  have hle1 : ∫ y in (x ^ (11 / 20 + ε) / 2)..(3 * x ^ (11 / 20 + ε)),
        ∑ χ ∈ ((Finset.univ : Finset (DirichletCharacter ℂ q)) \ E A x q).filter
          (fun χ => χ ≠ 1),
        ‖∑ m ∈ (rightInterval ε x).filter
            (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + y * z),
          ((lowerShortWeight ω ε x m : ℂ) * χ (m : ZMod q))‖ ^ 2
      ≤ (|C1| + |C2|) * ((q : ℝ) * sieveQ ε x) ^ 2 * Real.log x ^ (-A) *
          (5 * x ^ (11 / 20 + ε) / 2) :=
    le_trans (le_abs_self _) ((Real.norm_eq_abs _).symm ▸ hnorm)
  have hswap :=
    leaf_P01_lower_integral_sum_exchange (A := A) (E := E) (ω := ω) (ε := ε) (x := x)
      (z := z) (q := q)
  have hstep : (|C1| + |C2|) * ((q : ℝ) * sieveQ ε x) ^ 2 * Real.log x ^ (-A) *
        (5 * x ^ (11 / 20 + ε) / 2)
      ≤ (3 * |C1| + 3 * |C2| + 1) * ((q : ℝ) * sieveQ ε x) ^ 2 * x ^ (11 / 20 + ε) *
          Real.log x ^ (-A) := by
    have hcoef : (|C1| + |C2|) * (5 / 2 : ℝ) ≤ 3 * |C1| + 3 * |C2| + 1 := by
      linarith [abs_nonneg C1, abs_nonneg C2]
    calc (|C1| + |C2|) * ((q : ℝ) * sieveQ ε x) ^ 2 * Real.log x ^ (-A) *
          (5 * x ^ (11 / 20 + ε) / 2)
        = ((|C1| + |C2|) * (5 / 2 : ℝ)) *
            ((((q : ℝ) * sieveQ ε x) ^ 2 * Real.log x ^ (-A)) * x ^ (11 / 20 + ε)) := by
          ring
      _ ≤ (3 * |C1| + 3 * |C2| + 1) *
            ((((q : ℝ) * sieveQ ε x) ^ 2 * Real.log x ^ (-A)) * x ^ (11 / 20 + ε)) :=
          mul_le_mul_of_nonneg_right hcoef (mul_nonneg hD0 hY0)
      _ = (3 * |C1| + 3 * |C2| + 1) * ((q : ℝ) * sieveQ ε x) ^ 2 * x ^ (11 / 20 + ε) *
            Real.log x ^ (-A) := by ring
  calc ∑ χ ∈ ((Finset.univ : Finset (DirichletCharacter ℂ q)) \ E A x q).filter
          (fun χ => χ ≠ 1),
        ∫ y in (x ^ (11 / 20 + ε) / 2)..(3 * x ^ (11 / 20 + ε)),
          ‖∑ m ∈ (rightInterval ε x).filter
              (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + y * z),
            ((lowerShortWeight ω ε x m : ℂ) * χ (m : ZMod q))‖ ^ 2
      = ∫ y in (x ^ (11 / 20 + ε) / 2)..(3 * x ^ (11 / 20 + ε)),
          ∑ χ ∈ ((Finset.univ : Finset (DirichletCharacter ℂ q)) \ E A x q).filter
            (fun χ => χ ≠ 1),
            ‖∑ m ∈ (rightInterval ε x).filter
                (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + y * z),
              ((lowerShortWeight ω ε x m : ℂ) * χ (m : ZMod q))‖ ^ 2 := hswap
    _ ≤ (|C1| + |C2|) * ((q : ℝ) * sieveQ ε x) ^ 2 * Real.log x ^ (-A) *
          (5 * x ^ (11 / 20 + ε) / 2) := hle1
    _ ≤ (3 * |C1| + 3 * |C2| + 1) * ((q : ℝ) * sieveQ ε x) ^ 2 * x ^ (11 / 20 + ε) *
          Real.log x ^ (-A) := hstep

end LeanLab.BHP1997.SplitP01
