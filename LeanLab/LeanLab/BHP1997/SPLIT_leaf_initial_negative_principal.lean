/-
Split of `leaf_initial_negative_principal` in
`LeanLab.BHP1997.SPLIT_leaf_upper_initial_mean_value`.
The negative-height integral for a principal character is separated into
four sample bounds: the lower and upper height bands, each on the two halves
of the dyadic index window. Each leaf is a single well-spaced sum bound, and
the assembly discretizes the integral by two well-spaced sets, splits each
set at the height threshold and splits the dyadic sum at the middle index,
with no remaining open step.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.BHP1997.SPLIT_leaf_upper_initial_mean_value
import LeanLab.BHP1997.SPLIT_leaf_initial_positive_principal
import LeanLab.BHP1997.PrimeSample905

namespace LeanLab.BHP1997.Recut884_T131DiscardedSplit1208

open Classical Filter MeasureTheory DecompC165b Decomp312c Decomp132
open Task308 MinorantDefs1208
open scoped BigOperators

set_option quotPrecheck false

set_option quotPrecheck false in local notation "bump" =>
  (⟨3 / 8, 1 / 2, by norm_num, by norm_num⟩ : ContDiffBump (9 / 8 : ℝ))

/-- LEAF: Step 1 of 4, the lower height band for the lower half of the dyadic
index window. For principal characters of modulus at most `(log x)^A`, the
sum over any well spaced finite set of heights between `exp((log x)^(1/3))`
and `x^(1/4)` of the norm of the tapered rough sum over `(x/2, x]` at
negative height is at most `C * x^(1/2) * (log x)^(-A)` once `x` is large. CONDITIONAL on `leaf_initial_positive_principal_low_first`. -/
theorem leaf_initial_negative_principal_low_first
    (h4 : Thm4.Theorem4Paper) (ε : ℝ) (hε : 0 < ε) (hε10 : ε ≤ 1 / 10) :
    ∀ A : ℝ, 0 < A → ∃ C X : ℝ, ∀ x : ℝ, X ≤ x → ∀ q : ℕ,
      1 ≤ q → (q : ℝ) ≤ Real.log x ^ A → ∀ χ : DirichletCharacter ℂ q,
      χ = 1 → ∀ S : Finset ℝ,
        (∀ t ∈ S, Real.exp (Real.log x ^ (1 / 3 : ℝ)) ≤ t ∧
          t ≤ x ^ (1 / 4 : ℝ)) →
        (∀ s ∈ S, ∀ t ∈ S, s ≠ t → 1 ≤ |s - t|) →
        (∑ t ∈ S,
          ‖∑ k ∈ Finset.Ioc ⌊x / 2⌋₊ ⌊x⌋₊,
            ((bump ((k : ℝ) / x) * lowerC1 x k : ℝ) : ℂ) * χ (k : ZMod q) /
              (k : ℂ) ^ Thm4.half (-t)‖) ≤
          C * x ^ (1 / 2 : ℝ) * Real.log x ^ (-A) := by
  intro A hA
  obtain ⟨C, X, hbound⟩ := leaf_initial_positive_principal_low_first h4 ε hε hε10 A hA
  refine ⟨C, X, ?_⟩
  intro x hx q hq hqA χ hχ S hband hspaced
  have hstar : star χ = 1 := by simp [hχ]
  simpa only [LowerSupply795.Recut888.norm_dirichlet_sum_neg_eq_star
    (fun k => bump ((k : ℝ) / x) * lowerC1 x k) (Finset.Ioc ⌊x / 2⌋₊ ⌊x⌋₊) χ]
    using hbound x hx q hq hqA (star χ) hstar S hband hspaced

/-- LEAF: Step 2 of 4, the lower height band for the upper half of the dyadic
index window. For principal characters of modulus at most `(log x)^A`, the
sum over any well spaced finite set of heights between `exp((log x)^(1/3))`
and `x^(1/4)` of the norm of the tapered rough sum over `(x, 2x]` at
negative height is at most `C * x^(1/2) * (log x)^(-A)` once `x` is large. CONDITIONAL on `leaf_initial_positive_principal_low_second`. -/
theorem leaf_initial_negative_principal_low_second
    (h4 : Thm4.Theorem4Paper) (ε : ℝ) (hε : 0 < ε) (hε10 : ε ≤ 1 / 10) :
    ∀ A : ℝ, 0 < A → ∃ C X : ℝ, ∀ x : ℝ, X ≤ x → ∀ q : ℕ,
      1 ≤ q → (q : ℝ) ≤ Real.log x ^ A → ∀ χ : DirichletCharacter ℂ q,
      χ = 1 → ∀ S : Finset ℝ,
        (∀ t ∈ S, Real.exp (Real.log x ^ (1 / 3 : ℝ)) ≤ t ∧
          t ≤ x ^ (1 / 4 : ℝ)) →
        (∀ s ∈ S, ∀ t ∈ S, s ≠ t → 1 ≤ |s - t|) →
        (∑ t ∈ S,
          ‖∑ k ∈ Finset.Ioc ⌊x⌋₊ ⌊2 * x⌋₊,
            ((bump ((k : ℝ) / x) * lowerC1 x k : ℝ) : ℂ) * χ (k : ZMod q) /
              (k : ℂ) ^ Thm4.half (-t)‖) ≤
          C * x ^ (1 / 2 : ℝ) * Real.log x ^ (-A) := by
  intro A hA
  obtain ⟨C, X, hbound⟩ := leaf_initial_positive_principal_low_second h4 ε hε hε10 A hA
  refine ⟨C, X, ?_⟩
  intro x hx q hq hqA χ hχ S hband hspaced
  have hstar : star χ = 1 := by simp [hχ]
  simpa only [LowerSupply795.Recut888.norm_dirichlet_sum_neg_eq_star
    (fun k => bump ((k : ℝ) / x) * lowerC1 x k) (Finset.Ioc ⌊x⌋₊ ⌊2 * x⌋₊) χ]
    using hbound x hx q hq hqA (star χ) hstar S hband hspaced

/-- LEAF: Step 3 of 4, the upper height band for the lower half of the dyadic
index window. For principal characters of modulus at most `(log x)^A`, the
sum over any well spaced finite set of heights between `x^(1/4)` and
`x^(0.45 - 2 * ε / 3)` of the norm of the tapered rough sum over `(x/2, x]`
at negative height is at most `C * x^(1/2) * (log x)^(-A)` once `x` is large. CONDITIONAL on `leaf_initial_positive_principal_high_first`. -/
theorem leaf_initial_negative_principal_high_first
    (h4 : Thm4.Theorem4Paper) (ε : ℝ) (hε : 0 < ε) (hε10 : ε ≤ 1 / 10) :
    ∀ A : ℝ, 0 < A → ∃ C X : ℝ, ∀ x : ℝ, X ≤ x → ∀ q : ℕ,
      1 ≤ q → (q : ℝ) ≤ Real.log x ^ A → ∀ χ : DirichletCharacter ℂ q,
      χ = 1 → ∀ S : Finset ℝ,
        (∀ t ∈ S, x ^ (1 / 4 : ℝ) ≤ t ∧
          t ≤ x ^ (0.45 - 2 * ε / 3)) →
        (∀ s ∈ S, ∀ t ∈ S, s ≠ t → 1 ≤ |s - t|) →
        (∑ t ∈ S,
          ‖∑ k ∈ Finset.Ioc ⌊x / 2⌋₊ ⌊x⌋₊,
            ((bump ((k : ℝ) / x) * lowerC1 x k : ℝ) : ℂ) * χ (k : ZMod q) /
              (k : ℂ) ^ Thm4.half (-t)‖) ≤
          C * x ^ (1 / 2 : ℝ) * Real.log x ^ (-A) := by
  intro A hA
  obtain ⟨C, X, hbound⟩ := leaf_initial_positive_principal_high_first h4 ε hε hε10 A hA
  refine ⟨C, X, ?_⟩
  intro x hx q hq hqA χ hχ S hband hspaced
  have hstar : star χ = 1 := by simp [hχ]
  simpa only [LowerSupply795.Recut888.norm_dirichlet_sum_neg_eq_star
    (fun k => bump ((k : ℝ) / x) * lowerC1 x k) (Finset.Ioc ⌊x / 2⌋₊ ⌊x⌋₊) χ]
    using hbound x hx q hq hqA (star χ) hstar S hband hspaced

/-- LEAF: Step 4 of 4, the upper height band for the upper half of the dyadic
index window. For principal characters of modulus at most `(log x)^A`, the
sum over any well spaced finite set of heights between `x^(1/4)` and
`x^(0.45 - 2 * ε / 3)` of the norm of the tapered rough sum over `(x, 2x]`
at negative height is at most `C * x^(1/2) * (log x)^(-A)` once `x` is large. CONDITIONAL on `leaf_initial_positive_principal_high_second`. -/
theorem leaf_initial_negative_principal_high_second
    (h4 : Thm4.Theorem4Paper) (ε : ℝ) (hε : 0 < ε) (hε10 : ε ≤ 1 / 10) :
    ∀ A : ℝ, 0 < A → ∃ C X : ℝ, ∀ x : ℝ, X ≤ x → ∀ q : ℕ,
      1 ≤ q → (q : ℝ) ≤ Real.log x ^ A → ∀ χ : DirichletCharacter ℂ q,
      χ = 1 → ∀ S : Finset ℝ,
        (∀ t ∈ S, x ^ (1 / 4 : ℝ) ≤ t ∧
          t ≤ x ^ (0.45 - 2 * ε / 3)) →
        (∀ s ∈ S, ∀ t ∈ S, s ≠ t → 1 ≤ |s - t|) →
        (∑ t ∈ S,
          ‖∑ k ∈ Finset.Ioc ⌊x⌋₊ ⌊2 * x⌋₊,
            ((bump ((k : ℝ) / x) * lowerC1 x k : ℝ) : ℂ) * χ (k : ZMod q) /
              (k : ℂ) ^ Thm4.half (-t)‖) ≤
          C * x ^ (1 / 2 : ℝ) * Real.log x ^ (-A) := by
  intro A hA
  obtain ⟨C, X, hbound⟩ := leaf_initial_positive_principal_high_second h4 ε hε hε10 A hA
  refine ⟨C, X, ?_⟩
  intro x hx q hq hqA χ hχ S hband hspaced
  have hstar : star χ = 1 := by simp [hχ]
  simpa only [LowerSupply795.Recut888.norm_dirichlet_sum_neg_eq_star
    (fun k => bump ((k : ℝ) / x) * lowerC1 x k) (Finset.Ioc ⌊x⌋₊ ⌊2 * x⌋₊) χ]
    using hbound x hx q hq hqA (star χ) hstar S hband hspaced

/-- Splitting a sum over an index interval `Ioc a c` at an intermediate
natural number `b`. -/
private lemma sum_Ioc_split_at_neg (f : ℕ → ℂ) {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c) :
    (∑ k ∈ Finset.Ioc a c, f k) =
      (∑ k ∈ Finset.Ioc a b, f k) + (∑ k ∈ Finset.Ioc b c, f k) := by
  rw [← Finset.Ioc_union_Ioc_eq_Ioc hab hbc,
    Finset.sum_union (Finset.Ioc_disjoint_Ioc_of_le le_rfl)]

/-- Assembly of `leaf_initial_negative_principal` from the four sample
leaves. The integral is bounded by two well spaced sets of heights, each set
is split at `x^(1/4)`, the dyadic index interval is split at `⌊x⌋₊`, and the
four leaf bounds are added with the doubled constant. -/
theorem leaf_initial_negative_principal_split
    (h4 : Thm4.Theorem4Paper) (ε : ℝ) (hε : 0 < ε) (hε10 : ε ≤ 1 / 10) : ∀ A : ℝ, 0 < A → ∃ C X : ℝ, ∀ x : ℝ, X ≤ x → ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ Real.log x ^ A → ∀ χ : DirichletCharacter ℂ q, χ = 1 → (∫ t in (Real.exp (Real.log x ^ (1 / 3 : ℝ)))..(x ^ (0.45 - 2 * ε / 3)), ‖∑ k ∈ Finset.Ioc ⌊x / 2⌋₊ ⌊2 * x⌋₊, ((bump ((k : ℝ) / x) * lowerC1 x k : ℝ) : ℂ) * χ (k : ZMod q) / (k : ℂ) ^ Thm4.half (-t)‖) ≤ C * x ^ (1 / 2 : ℝ) * Real.log x ^ (-A) := by
  intro A hA
  obtain ⟨C1, X1, h1⟩ :=
    leaf_initial_negative_principal_low_first h4 ε hε hε10 A hA
  obtain ⟨C2, X2, h2⟩ :=
    leaf_initial_negative_principal_low_second h4 ε hε hε10 A hA
  obtain ⟨C3, X3, h3⟩ :=
    leaf_initial_negative_principal_high_first h4 ε hε hε10 A hA
  obtain ⟨C4, X4, h4b⟩ :=
    leaf_initial_negative_principal_high_second h4 ε hε hε10 A hA
  refine ⟨2 * (C1 + C2 + C3 + C4),
    max X1 (max X2 (max X3 (max X4 1))), ?_⟩
  intro x hx q hq hqA χ hχ
  have hx' : max X1 (max X2 (max X3 (max X4 1))) ≤ x := hx
  simp only [max_le_iff] at hx'
  obtain ⟨hX1, hX2, hX3, hX4, hx1⟩ := hx'
  let f : ℝ → ℝ := fun t : ℝ =>
    ‖∑ k ∈ Finset.Ioc ⌊x / 2⌋₊ ⌊2 * x⌋₊,
      ((bump ((k : ℝ) / x) * lowerC1 x k : ℝ) : ℂ) * χ (k : ZMod q) /
        (k : ℂ) ^ Thm4.half (-t)‖
  let F : ℝ := x ^ (1 / 2 : ℝ) * Real.log x ^ (-A)
  have hc : Continuous f := by
    have hcont := Decomp312aSupplyAdd.integrand_continuous
      (fun (y : ℝ) (k : ℕ) => bump ((k : ℝ) / y) * lowerC1 y k) x (-1) χ
    simpa only [f, neg_one_mul] using hcont
  obtain ⟨S₁, S₂, hmem₁, hmem₂, hsep₁, hsep₂, hint⟩ :=
    Decomp528a.leaf_section4Block_integral_le_two_wellspaced_sums f hc
      (fun t => norm_nonneg _) (Real.exp (Real.log x ^ (1 / 3 : ℝ)))
      (x ^ (0.45 - 2 * ε / 3))
  have hboundS : ∀ S : Finset ℝ,
      (∀ t ∈ S, Real.exp (Real.log x ^ (1 / 3 : ℝ)) ≤ t ∧
        t ≤ x ^ (0.45 - 2 * ε / 3)) →
      (∀ s ∈ S, ∀ t ∈ S, s ≠ t → 1 ≤ |s - t|) →
      (∑ t ∈ S, f t) ≤ (C1 + C2 + C3 + C4) * F := by
    intro S hS hsep
    let N1 : ℝ → ℂ := fun t =>
      ∑ k ∈ Finset.Ioc ⌊x / 2⌋₊ ⌊x⌋₊,
        ((bump ((k : ℝ) / x) * lowerC1 x k : ℝ) : ℂ) * χ (k : ZMod q) /
          (k : ℂ) ^ Thm4.half (-t)
    let N2 : ℝ → ℂ := fun t =>
      ∑ k ∈ Finset.Ioc ⌊x⌋₊ ⌊2 * x⌋₊,
        ((bump ((k : ℝ) / x) * lowerC1 x k : ℝ) : ℂ) * χ (k : ZMod q) /
          (k : ℂ) ^ Thm4.half (-t)
    have hfloor1 : ⌊x / 2⌋₊ ≤ ⌊x⌋₊ := Nat.floor_mono (by linarith)
    have hfloor2 : ⌊x⌋₊ ≤ ⌊2 * x⌋₊ := Nat.floor_mono (by linarith)
    have hhn : ∀ t : ℝ, f t ≤ ‖N1 t‖ + ‖N2 t‖ := by
      intro t
      rw [show f t = ‖∑ k ∈ Finset.Ioc ⌊x / 2⌋₊ ⌊2 * x⌋₊,
        ((bump ((k : ℝ) / x) * lowerC1 x k : ℝ) : ℂ) * χ (k : ZMod q) /
          (k : ℂ) ^ Thm4.half (-t)‖ from rfl]
      rw [sum_Ioc_split_at_neg
        (f := fun k => ((bump ((k : ℝ) / x) * lowerC1 x k : ℝ) : ℂ) *
          χ (k : ZMod q) / (k : ℂ) ^ Thm4.half (-t)) hfloor1 hfloor2]
      simpa only [N1, N2] using norm_add_le
        (∑ k ∈ Finset.Ioc ⌊x / 2⌋₊ ⌊x⌋₊,
          ((bump ((k : ℝ) / x) * lowerC1 x k : ℝ) : ℂ) * χ (k : ZMod q) /
            (k : ℂ) ^ Thm4.half (-t))
        (∑ k ∈ Finset.Ioc ⌊x⌋₊ ⌊2 * x⌋₊,
          ((bump ((k : ℝ) / x) * lowerC1 x k : ℝ) : ℂ) * χ (k : ZMod q) /
            (k : ℂ) ^ Thm4.half (-t))
    have hpair : ∀ T : Finset ℝ,
        (∑ t ∈ T, f t) ≤ (∑ t ∈ T, ‖N1 t‖) + (∑ t ∈ T, ‖N2 t‖) := by
      intro T
      calc
        (∑ t ∈ T, f t) ≤ ∑ t ∈ T, (‖N1 t‖ + ‖N2 t‖) :=
          Finset.sum_le_sum fun t _ => hhn t
        _ = (∑ t ∈ T, ‖N1 t‖) + (∑ t ∈ T, ‖N2 t‖) := Finset.sum_add_distrib
    let Slo : Finset ℝ := S.filter (fun t : ℝ => t ≤ x ^ (1 / 4 : ℝ))
    let Shi : Finset ℝ := S.filter (fun t : ℝ => ¬ t ≤ x ^ (1 / 4 : ℝ))
    have hSlo_range : ∀ t ∈ Slo,
        Real.exp (Real.log x ^ (1 / 3 : ℝ)) ≤ t ∧ t ≤ x ^ (1 / 4 : ℝ) := by
      intro t ht
      exact ⟨(hS t (Finset.mem_filter.mp ht).1).1, (Finset.mem_filter.mp ht).2⟩
    have hShi_range : ∀ t ∈ Shi,
        x ^ (1 / 4 : ℝ) ≤ t ∧ t ≤ x ^ (0.45 - 2 * ε / 3) := by
      intro t ht
      obtain ⟨htS, hnot⟩ := Finset.mem_filter.mp ht
      exact ⟨le_of_lt (not_le.mp hnot), (hS t htS).2⟩
    have hSlo_sep : ∀ s ∈ Slo, ∀ t ∈ Slo, s ≠ t → 1 ≤ |s - t| :=
      fun s hs t ht hne =>
        hsep s (Finset.mem_filter.mp hs).1 t (Finset.mem_filter.mp ht).1 hne
    have hShi_sep : ∀ s ∈ Shi, ∀ t ∈ Shi, s ≠ t → 1 ≤ |s - t| :=
      fun s hs t ht hne =>
        hsep s (Finset.mem_filter.mp hs).1 t (Finset.mem_filter.mp ht).1 hne
    have hSepS : (∑ t ∈ S, f t) = (∑ t ∈ Slo, f t) + (∑ t ∈ Shi, f t) :=
      (Finset.sum_filter_add_sum_filter_not S
        (fun t : ℝ => t ≤ x ^ (1 / 4 : ℝ)) f).symm
    have h1b : (∑ t ∈ Slo, ‖N1 t‖) ≤ C1 * F := by
      have hb := h1 x hX1 q hq hqA χ hχ Slo hSlo_range hSlo_sep
      simpa only [N1, F, mul_assoc] using hb
    have h2b : (∑ t ∈ Slo, ‖N2 t‖) ≤ C2 * F := by
      have hb := h2 x hX2 q hq hqA χ hχ Slo hSlo_range hSlo_sep
      simpa only [N2, F, mul_assoc] using hb
    have h3b : (∑ t ∈ Shi, ‖N1 t‖) ≤ C3 * F := by
      have hb := h3 x hX3 q hq hqA χ hχ Shi hShi_range hShi_sep
      simpa only [N1, F, mul_assoc] using hb
    have h4c : (∑ t ∈ Shi, ‖N2 t‖) ≤ C4 * F := by
      have hb := h4b x hX4 q hq hqA χ hχ Shi hShi_range hShi_sep
      simpa only [N2, F, mul_assoc] using hb
    rw [hSepS]
    calc
      (∑ t ∈ Slo, f t) + (∑ t ∈ Shi, f t)
          ≤ ((∑ t ∈ Slo, ‖N1 t‖) + (∑ t ∈ Slo, ‖N2 t‖)) +
            ((∑ t ∈ Shi, ‖N1 t‖) + (∑ t ∈ Shi, ‖N2 t‖)) :=
            add_le_add (hpair Slo) (hpair Shi)
      _ ≤ ((C1 * F + C2 * F) + (C3 * F + C4 * F)) :=
            add_le_add (add_le_add h1b h2b) (add_le_add h3b h4c)
      _ = (C1 + C2 + C3 + C4) * F := by ring
  have hS1 : (∑ t ∈ S₁, f t) ≤ (C1 + C2 + C3 + C4) * F :=
    hboundS S₁ hmem₁ hsep₁
  have hS2 : (∑ t ∈ S₂, f t) ≤ (C1 + C2 + C3 + C4) * F :=
    hboundS S₂ hmem₂ hsep₂
  calc
    (∫ t in (Real.exp (Real.log x ^ (1 / 3 : ℝ)))..(x ^ (0.45 - 2 * ε / 3)),
      f t) ≤ (∑ t ∈ S₁, f t) + (∑ t ∈ S₂, f t) := hint
    _ ≤ (C1 + C2 + C3 + C4) * F + (C1 + C2 + C3 + C4) * F :=
          add_le_add hS1 hS2
    _ = 2 * (C1 + C2 + C3 + C4) * x ^ (1 / 2 : ℝ) *
          Real.log x ^ (-A) := by
          simp only [F]
          ring

end LeanLab.BHP1997.Recut884_T131DiscardedSplit1208
