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
  sorry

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
