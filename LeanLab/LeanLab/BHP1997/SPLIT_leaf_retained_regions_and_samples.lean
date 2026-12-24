/-
Split of `leaf_retained_regions_and_samples` in
`LeanLab.BHP1997.Recut888_SPLIT_Decomp312a_lower_mean_value_supply`.
The statement follows from a depth zero unit cutoff prime witness: the raw
and truncated depth zero prime pieces are the prime indicator, the empty
discard regions identify the lower coefficient with the prime weight on
both index intervals, and the remaining analytic content is the uniform
well spaced sample estimate for the tapered prime indicator, split into
the principal and nonprincipal character cases. The assembly result
`leaf_retained_regions_and_samples_split` repeats the sealed statement
and is proved from the four leaves with no further open step.

AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.BHP1997.Recut888_SPLIT_Decomp312a_lower_mean_value_supply
import Batteries.Tactic.OpenPrivate

namespace LeanLab.BHP1997.LowerSupply795.Recut888

open Classical Filter
open Decomp132 Decomp312c DecompC165b MinorantDefs1208 Regions1209
open scoped BigOperators

open private referenceIndices heightNorm lossBudget
  from LeanLab.BHP1997.Recut888_SPLIT_Decomp312a_lower_mean_value_supply

/-- LEAF: Step 1 of 4, the depth zero raw prime piece.
With depth zero, the single prime region and unit last cutoff, the raw
Buchstab piece is the prime indicator at every real index x and every
natural number k, including k equal to zero and one. -/
theorem leaf_prime_weight_raw_piece (x : ℝ) (k : ℕ) :
    buchstabPiece 0 (fun _ n => (n 0).Prime) (fun _ _ _ => (1 : ℝ))
      (fun _ n t => siftedWeight n ⌈t⌉₊) x k = Decomp132.primeWeight k := by
  by_cases hk : k = 0
  · subst k
    simp [buchstabPiece, Decomp132.primeWeight, Nat.divisors_zero, Nat.not_prime_zero]
  · have hsw : siftedWeight k 1 = 1 := by
      unfold siftedWeight
      rw [ite_eq_left (Or.inr (Nat.succ_le_of_lt (Nat.minFac_pos k)))]
    unfold buchstabPiece Decomp132.primeWeight
    by_cases hp : k.Prime
    · rw [ite_eq_left hp]
      rw [Finset.sum_eq_single (fun _ : Fin 1 => k)]
      · simp [hsw]
      · intro n hn hnne
        simp only [Finset.mem_filter, Fintype.mem_piFinset] at hn
        have hprod : n 0 = k := by
          have h := hn.2.1
          rw [Fin.prod_univ_succ] at h
          simpa using h
        exact (hnne (funext fun i => by fin_cases i; exact hprod)).elim
      · intro hnot
        exfalso
        apply hnot
        simp only [Finset.mem_filter, Fintype.mem_piFinset]
        refine ⟨?_, ?_, hp⟩
        · intro i
          fin_cases i
          exact Nat.mem_divisors.mpr ⟨dvd_rfl, hk⟩
        · rw [Fin.prod_univ_succ]
          simp
    · rw [ite_eq_right hp]
      apply Finset.sum_eq_zero
      intro n hn
      simp only [Finset.mem_filter, Fintype.mem_piFinset] at hn
      have hprod : n 0 = k := by
        have h := hn.2.1
        rw [Fin.prod_univ_succ] at h
        simpa using h
      exact (hp (by simpa [hprod] using hn.2.2)).elim

/-- LEAF: Step 2 of 4, the depth zero truncated prime piece.
With depth zero, the single prime region and unit cutoff, any truncation
length at least one leaves the truncated rough weight equal to one on the
divisors that occur, so the truncated prime piece is the prime indicator
at every index. -/
theorem leaf_prime_weight_truncated_piece (x : ℝ) (k : ℕ) {γ : ℝ}
    (hγ : 1 ≤ γ) :
    buchstabPiece 0 (fun _ n => (n 0).Prime) (fun _ _ _ => (1 : ℝ))
      (fun _ n t => Decomp528a.truncatedRough n t γ) x k =
        Decomp132.primeWeight k := by
  by_cases hk : k = 0
  · subst k
    simp [buchstabPiece, Decomp132.primeWeight, Nat.divisors_zero, Nat.not_prime_zero]
  · have hprim : Thm2.primorialBelow (1 : ℝ) = 1 := by
      norm_num [Thm2.primorialBelow]
    have hrough : Decomp528a.truncatedRough k 1 γ = 1 := by
      have he : k.divisors.filter
          (fun d : ℕ => d ∣ Thm2.primorialBelow (1 : ℝ) ∧ (d : ℝ) ≤ γ) = {1} := by
        rw [hprim]
        ext d
        simp only [Finset.mem_filter, Finset.mem_singleton]
        constructor
        · rintro ⟨hd, hdvd, hdle⟩
          have hpos := Nat.pos_of_mem_divisors hd
          have hle : d ≤ 1 := Nat.le_of_dvd (by norm_num) hdvd
          omega
        · intro hd
          subst d
          exact ⟨Nat.one_mem_divisors.mpr hk, one_dvd 1, by simpa using hγ⟩
      rw [Decomp528a.truncatedRough, he]
      simp
    unfold buchstabPiece Decomp132.primeWeight
    by_cases hp : k.Prime
    · rw [ite_eq_left hp]
      rw [Finset.sum_eq_single (fun _ : Fin 1 => k)]
      · simp [hrough]
      · intro n hn hnne
        simp only [Finset.mem_filter, Fintype.mem_piFinset] at hn
        have hprod : n 0 = k := by
          have h := hn.2.1
          rw [Fin.prod_univ_succ] at h
          simpa using h
        exact (hnne (funext fun i => by fin_cases i; exact hprod)).elim
      · intro hnot
        exfalso
        apply hnot
        simp only [Finset.mem_filter, Fintype.mem_piFinset]
        refine ⟨?_, ?_, hp⟩
        · intro i
          fin_cases i
          exact Nat.mem_divisors.mpr ⟨dvd_rfl, hk⟩
        · rw [Fin.prod_univ_succ]
          simp
    · rw [ite_eq_right hp]
      apply Finset.sum_eq_zero
      intro n hn
      simp only [Finset.mem_filter, Fintype.mem_piFinset] at hn
      have hprod : n 0 = k := by
        have h := hn.2.1
        rw [Fin.prod_univ_succ] at h
        simpa using h
      exact (hp (by simpa [hprod] using hn.2.2)).elim

/-- LEAF: Step 3 of 4, the principal character sample estimate for the
tapered prime indicator.
For every positive ε below one tenth and every positive logarithm power A,
the sum of the height norms of the tapered prime indicator over any finite
set of well spaced heights in the lower height range is at most
C x^(1/2) (log x)^(-A) once x is large, uniformly for moduli q at most
(log x)^A, when the character is the principal character. -/
theorem leaf_prime_sample_principal (h4 : Thm4.Theorem4Paper) {ε : ℝ}
    (hε : 0 < ε) (hεη : ε < 1 / 10) :
    ∀ A : ℝ, 0 < A → ∃ C X : ℝ, ∀ x : ℝ, X ≤ x → ∀ q : ℕ,
      1 ≤ q → (q : ℝ) ≤ Real.log x ^ A → ∀ χ : DirichletCharacter ℂ q,
      χ = 1 → ∀ σ ∈ ({-1, 1} : Finset ℝ), ∀ S : Finset ℝ,
        (∀ t ∈ S, Real.exp (Real.log x ^ (1 / 3 : ℝ)) ≤ t ∧
          t ≤ x ^ (0.45 - 2 * ε / 3)) →
        (∀ s ∈ S, ∀ t ∈ S, s ≠ t → 1 ≤ |s - t|) →
        (∑ t ∈ S,
          heightNorm (Decomp528a.tapered (fun _ k => Decomp132.primeWeight k))
            x σ χ t) ≤
          C * x ^ (1 / 2 : ℝ) * Real.log x ^ (-A) := by
  sorry

/-- LEAF: Step 4 of 4, the nonprincipal character sample estimate for the
tapered prime indicator.
For every positive ε below one tenth and every positive logarithm power A,
the sum of the height norms of the tapered prime indicator over any finite
set of well spaced heights in the lower height range is at most
C x^(1/2) (log x)^(-A) once x is large, uniformly for moduli q at most
(log x)^A, when the character is a nonprincipal character. -/
theorem leaf_prime_sample_nonprincipal (h4 : Thm4.Theorem4Paper) {ε : ℝ}
    (hε : 0 < ε) (hεη : ε < 1 / 10) :
    ∀ A : ℝ, 0 < A → ∃ C X : ℝ, ∀ x : ℝ, X ≤ x → ∀ q : ℕ,
      1 ≤ q → (q : ℝ) ≤ Real.log x ^ A → ∀ χ : DirichletCharacter ℂ q,
      χ ≠ 1 → ∀ σ ∈ ({-1, 1} : Finset ℝ), ∀ S : Finset ℝ,
        (∀ t ∈ S, Real.exp (Real.log x ^ (1 / 3 : ℝ)) ≤ t ∧
          t ≤ x ^ (0.45 - 2 * ε / 3)) →
        (∀ s ∈ S, ∀ t ∈ S, s ≠ t → 1 ≤ |s - t|) →
        (∑ t ∈ S,
          heightNorm (Decomp528a.tapered (fun _ k => Decomp132.primeWeight k))
            x σ χ t) ≤
          C * x ^ (1 / 2 : ℝ) * Real.log x ^ (-A) := by
  sorry

/-- Assembly of `leaf_retained_regions_and_samples` from the four leaves
above through the depth zero unit cutoff prime witness. -/
theorem leaf_retained_regions_and_samples_split (h4 : Thm4.Theorem4Paper) :
    ∃ η : ℝ, 0 < η ∧ ∀ ε : ℝ, 0 < ε → ε < η →
      ∃ (w : ℝ) (D4 : (Fin 4 → ℝ) → Prop) (D6 : (Fin 6 → ℝ) → Prop)
        (z6 : (Fin 7 → ℕ) → Fin 7 → ℝ) (J : ℕ) (j : Fin J → ℕ)
        (R : (i : Fin J) → ℝ → (Fin (j i + 1) → ℕ) → Prop)
        (z : (i : Fin J) → ℝ → (Fin (j i + 1) → ℕ) → Fin (j i + 1) → ℝ)
        (δ : ℝ) (N : Fin 5 → ℕ) (r : (i : Fin 5) → Fin (N i) → ℕ)
        (rows : (i : Fin 5) → (l : Fin (N i)) → List ((Fin (r i l) → ℝ) × ℝ × Bool))
        (b : Fin 5 → ℝ),
        let raw i := buchstabPiece (j i) (R i) (z i) (fun _ n t => siftedWeight n ⌈t⌉₊)
        let trunc i := buchstabPiece (j i) (R i) (z i)
          (fun x n t => Decomp528a.truncatedRough n t (x ^ (ε / 12)))
        let loss i x k := ∑ l : Fin (N i), primeCellCount (r i l) δ (rows i l) x k
        (∀ a, D4 a → lowerDiscard4 w a) ∧ (∀ i, j i ≤ 6) ∧ 0 < δ ∧
        (∀ i, b i < lossBudget i) ∧
        (∀ᶠ x : ℝ in atTop, ∀ i,
          (∑ k ∈ referenceIndices x, loss i x k) / referenceWidth x ≤ b i / Real.log x) ∧
        (∀ᶠ x : ℝ in atTop, ∀ k ∈ leftInterval ε x,
          section4SiftedFamily (lowerCoefficient D4 D6 z6) x k =
            ∑ i : Fin J, (-1 : ℝ) ^ j i * raw i x k) ∧
        (∀ᶠ x : ℝ in atTop, ∀ k ∈ referenceIndices x,
          (∑ i : Fin J, (-1 : ℝ) ^ j i * raw i x k) = lowerCoefficient D4 D6 z6 x k ∧
          (∑ i : Fin 5, loss i x k) = buchstabSum 4 D4 lowerCut4 x k + buchstabSum 6 D6 z6 x k) ∧
        (∀ i, ∀ᶠ x : ℝ in atTop, ∀ n, R i x n →
          z i x n (Fin.last (j i)) ≤ Real.exp (Real.log x ^ (9 / 10 : ℝ))) ∧
        (∀ i, ∀ A : ℝ, 0 < A → ∃ C X : ℝ, ∀ x : ℝ, X ≤ x → ∀ q : ℕ,
          1 ≤ q → (q : ℝ) ≤ Real.log x ^ A → ∀ χ : DirichletCharacter ℂ q,
          ∀ σ ∈ ({-1, 1} : Finset ℝ), ∀ S : Finset ℝ,
            (∀ t ∈ S, Real.exp (Real.log x ^ (1 / 3 : ℝ)) ≤ t ∧
              t ≤ x ^ (0.45 - 2 * ε / 3)) →
            (∀ s ∈ S, ∀ t ∈ S, s ≠ t → 1 ≤ |s - t|) →
            (∑ t ∈ S, heightNorm (fun y k =>
              (-1 : ℝ) ^ j i * Decomp528a.tapered (trunc i) y k) x σ χ t) ≤
              C * x ^ (1 / 2 : ℝ) * Real.log x ^ (-A)) := by
  refine ⟨1 / 10, by norm_num, ?_⟩
  intro ε hε hεη
  refine ⟨0, (fun _ => False), (fun _ => False), (fun _ _ => 0), 1, (fun _ => 0),
    (fun _ _ n => (n 0).Prime), (fun _ _ _ _ => (1 : ℝ)), 1, (fun _ => 0),
    (fun _ l => Fin.elim0 l), (fun _ l => Fin.elim0 l), (fun _ => 0), ?_, by simp,
    by norm_num, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp
  · intro i
    fin_cases i <;> norm_num [lossBudget]
  · exact Filter.Eventually.of_forall (fun x i => by simp)
  · filter_upwards [lowerCoefficient_empty_discards_sifted_on_left (fun _ _ => 0)
      (show ε < 9 / 20 by linarith)] with x hx k hk
    rw [hx k hk]
    simp only [Fin.sum_univ_one, pow_zero, one_mul]
    exact (leaf_prime_weight_raw_piece x k).symm
  · filter_upwards [eventually_ge_atTop (4 : ℝ)] with x hx k hk
    have hk0 : k ≠ 0 := by
      have := (Finset.mem_Ioc.mp hk).1
      omega
    have hcoef : lowerCoefficient (fun _ => False) (fun _ => False)
        (fun _ _ => 0) x k = Decomp132.primeWeight k := by
      rw [lowerCoefficient_empty_discards (fun _ _ => 0) x hk0]
      exact Task795.lower_rho_eq_prime_on_reference hx hk
    constructor
    · simp only [Fin.sum_univ_one, pow_zero, one_mul]
      rw [leaf_prime_weight_raw_piece x k, hcoef]
    · simp [buchstabSum]
  · intro i
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx n hn
    exact Real.one_le_exp (Real.rpow_nonneg (Real.log_nonneg hx) _)
  · intro i A hA
    obtain ⟨C1, X1, h1⟩ := leaf_prime_sample_principal h4 hε hεη A hA
    obtain ⟨C2, X2, h2⟩ := leaf_prime_sample_nonprincipal h4 hε hεη A hA
    refine ⟨max C1 C2, max (max X1 X2) 1, ?_⟩
    intro x hx q hq hqx χ σ hσ S hS hsep
    have hx1 : 1 ≤ x := (le_max_right _ _).trans hx
    have hxX1 : X1 ≤ x :=
      (le_max_left X1 X2).trans ((le_max_left (max X1 X2) 1).trans hx)
    have hxX2 : X2 ≤ x :=
      (le_max_right X1 X2).trans ((le_max_left (max X1 X2) 1).trans hx)
    have hγ : 1 ≤ x ^ (ε / 12) := Real.one_le_rpow hx1 (by positivity)
    have heq (k : ℕ) :
        (-1 : ℝ) ^ (0 : ℕ) * Decomp528a.tapered
          (buchstabPiece 0 (fun _ n => (n 0).Prime) (fun _ _ _ => (1 : ℝ))
            (fun y n t => Decomp528a.truncatedRough n t (y ^ (ε / 12)))) x k =
          Decomp528a.tapered (fun _ k => Decomp132.primeWeight k) x k := by
      rw [pow_zero, one_mul]
      unfold Decomp528a.tapered
      apply congrArg (fun c : ℝ => Decomp528a.taper x (k : ℝ) * c)
      exact leaf_prime_weight_truncated_piece x k hγ
    have hfac : 0 ≤ x ^ (1 / 2 : ℝ) * Real.log x ^ (-A) :=
      mul_nonneg (Real.rpow_nonneg (by linarith) _)
        (Real.rpow_nonneg (Real.log_nonneg hx1) _)
    have hmono1 : C1 * x ^ (1 / 2 : ℝ) * Real.log x ^ (-A) ≤
        max C1 C2 * x ^ (1 / 2 : ℝ) * Real.log x ^ (-A) := by
      rw [mul_assoc, mul_assoc]
      exact mul_le_mul_of_nonneg_right (le_max_left C1 C2) hfac
    have hmono2 : C2 * x ^ (1 / 2 : ℝ) * Real.log x ^ (-A) ≤
        max C1 C2 * x ^ (1 / 2 : ℝ) * Real.log x ^ (-A) := by
      rw [mul_assoc, mul_assoc]
      exact mul_le_mul_of_nonneg_right (le_max_right C1 C2) hfac
    unfold heightNorm
    simp_rw [heq]
    by_cases hχ : χ = 1
    · exact (h1 x hxX1 q hq hqx χ hχ σ hσ S hS hsep).trans hmono1
    · exact (h2 x hxX2 q hq hqx χ hχ σ hσ S hS hsep).trans hmono2

end LeanLab.BHP1997.LowerSupply795.Recut888
