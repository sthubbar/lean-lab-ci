/-
PP1993 pages 43, 47 and 48, displays 16, 18, 21 and 22.
Source https://doi.org/10.1112/jlms/s2-47.1.41.
These cited analytic inputs remain OPEN. New paper propositions require review.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.Languasco2004.Density279
import LeanLab.Languasco2004.MajorData413
import LeanLab.BHP1997.Gallagher605

namespace LeanLab.Languasco2004.Decomp489a
open Finset Real MeasureTheory Decomp279b
open scoped ArithmeticFunction.vonMangoldt
noncomputable section
attribute [local instance] Classical.propDecidable

/-- Page 43: W2 is the character polynomial with its principal term removed. -/
def characterSum {q : ℕ} (χ : DirichletCharacter ℂ q) (Y t : ℝ) : ℂ :=
  ∑ n ∈ Icc 1 ⌊Y⌋₊,
    ((Λ n : ℂ) * χ n - if χ = 1 then 1 else 0) * phase ((n : ℝ) * t)

/-- Page 47 display 21: the short character sum, clipped at 1 and Y. -/
def shortCharacterSum {q : ℕ} (χ : DirichletCharacter ℂ q) (Y x h : ℝ) : ℂ :=
  ∑ n ∈ (Icc 1 ⌊Y⌋₊).filter (fun n : ℕ => x < (n : ℝ) ∧ (n : ℝ) ≤ x + h),
    ((Λ n : ℂ) * χ n - if χ = 1 then 1 else 0)

/-- Page 47 display 18: all characters of a fixed positive modulus are summed.
This is not a primitive character sum over moduli. -/
def FixedModulusDensity : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ q : ℕ, ∀ _ : NeZero q,
    ∀ T σ : ℝ, 2 ≤ T → 1 / 2 ≤ σ → σ ≤ 1 →
      (∑ χ : DirichletCharacter ℂ q, Density279.zeroCount χ σ T) ≤
        ENNReal.ofReal (C * ((q : ℝ) * T) ^ ((12 / 5 + ε) * (1 - σ)) *
          Real.log ((q : ℝ) * T) ^ (14 : ℕ))

/-- LEAF. Page 47 display 18, cited from Montgomery Theorem 12.1 and Huxley.
The implicit constant depends on positive epsilon only. -/
theorem density_input : FixedModulusDensity := by sorry

/-- Page 47 before display 17: the zero free region including Siegel's input.
The principal character pole is excluded from the zero convention. -/
def CharacterZeroFreeRegion : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ c : ℝ, 0 < c ∧ ∀ q : ℕ, ∀ _ : NeZero q,
    ∀ χ : DirichletCharacter ℂ q, ∀ s : ℂ,
      (χ ≠ 1 ∨ s ≠ 1) →
      1 - c / max ((q : ℝ) ^ ε) (Real.log (|s.im| + 2) ^ (4 / 5 : ℝ)) < s.re →
      DirichletCharacter.LFunction χ s ≠ 0

/-- LEAF. Page 47 before display 17, cited from Prachar Chapter 8 and Siegel.
The constant is allowed to be ineffective. -/
theorem zero_free_input : CharacterZeroFreeRegion := by sorry

/-- Page 47 display 21, first inequality, cited from Gallagher.
The short window has length qQ divided by two. -/
def CharacterGallagher : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ q : ℕ, 0 < q → ∀ χ : DirichletCharacter ℂ q,
    ∀ Y Q : ℝ, 0 < Y → 0 < Q →
      (∫ t in Set.Icc (-(1 / ((q : ℝ) * Q))) (1 / ((q : ℝ) * Q)),
        ‖characterSum χ Y t‖ ^ 2) ≤
      C / ((q : ℝ) * Q) ^ 2 *
        ∫ x in Set.Icc (-((q : ℝ) * Q / 2)) Y,
          ‖shortCharacterSum χ Y x ((q : ℝ) * Q / 2)‖ ^ 2

/-- The large-sieve exponential `e` agrees with the paper's phase. -/
private lemma e_eq_phase_k7q2 (x : ℝ) :
    LeanLab.PNTPort.LargeSieve.e x = phase x := by
  unfold LeanLab.PNTPort.LargeSieve.e phase
  congr 1
  push_cast
  ring

/-- LEAF. Page 47 display 21, cited from Gallagher 1970.
Only the Fourier to short sum inequality is asserted. -/
theorem gallagher_input : CharacterGallagher := by
  refine ⟨Real.pi ^ 2, by positivity, ?_⟩
  intro q hq χ Y Q hY hQ
  have hqR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hprod : (0 : ℝ) < (q : ℝ) * Q := mul_pos hqR hQ
  have hinvpos : 0 < 1 / ((q : ℝ) * Q) := one_div_pos.mpr hprod
  have hle : -(1 / ((q : ℝ) * Q)) ≤ 1 / ((q : ℝ) * Q) := by linarith
  have hδ : 0 < ((q : ℝ) * Q) / 2 := by positivity
  have hT : 0 ≤ 1 / ((q : ℝ) * Q) := hinvpos.le
  have hδT : ((q : ℝ) * Q) / 2 * (1 / ((q : ℝ) * Q)) ≤ 1 / 2 := by
    have heq : ((q : ℝ) * Q) / 2 * (1 / ((q : ℝ) * Q)) = 1 / 2 := by
      field_simp
    exact le_of_eq heq
  let s : Finset ℕ := Finset.Icc 1 ⌊Y⌋₊
  let a : ℕ → ℂ := fun n => ((Λ n : ℂ) * χ n - if χ = 1 then 1 else 0)
  let freq : ℕ → ℝ := fun n => (n : ℝ)
  have hchar : ∀ t : ℝ, characterSum χ Y t =
      ∑ i ∈ s, a i * LeanLab.PNTPort.LargeSieve.e (freq i * t) := by
    intro t
    unfold characterSum
    apply Finset.sum_congr rfl
    intro n hn
    have he := e_eq_phase_k7q2 ((n : ℝ) * t)
    simp only [freq]
    rw [← he]
  have hleft : (∫ t in (-(1 / ((q : ℝ) * Q)))..(1 / ((q : ℝ) * Q)),
        ‖∑ i ∈ s, a i * LeanLab.PNTPort.LargeSieve.e (freq i * t)‖ ^ 2) =
      ∫ t in Set.Icc (-(1 / ((q : ℝ) * Q))) (1 / ((q : ℝ) * Q)),
        ‖characterSum χ Y t‖ ^ 2 := by
    rw [intervalIntegral.integral_of_le hle, integral_Icc_eq_integral_Ioc]
    apply setIntegral_congr_fun measurableSet_Ioc
    intro t ht
    change ‖∑ i ∈ s, a i * LeanLab.PNTPort.LargeSieve.e (freq i * t)‖ ^ 2 =
      ‖characterSum χ Y t‖ ^ 2
    rw [hchar t]
  have hwin_eq : (∫ x : ℝ,
        ‖LeanLab.BHP1997.Gallagher605.frequencyWindow s a freq (((q : ℝ) * Q) / 2) x‖ ^ 2) =
      ∫ x in Set.Icc (-(((q : ℝ) * Q) / 2)) Y,
        ‖shortCharacterSum χ Y x (((q : ℝ) * Q) / 2)‖ ^ 2 := by
    have hbad_fin : ((s.image (fun n : ℕ => (n : ℝ)) : Finset ℝ) : Set ℝ).Finite :=
      Finset.finite_toSet (s.image (fun n : ℕ => (n : ℝ)))
    have hbad_zero : volume ((s.image (fun n : ℕ => (n : ℝ)) : Finset ℝ) : Set ℝ) = 0 :=
      hbad_fin.measure_zero volume
    have hae_bad : ∀ᵐ x : ℝ ∂volume, x ∉ ((s.image (fun n : ℕ => (n : ℝ)) : Finset ℝ) : Set ℝ) :=
      MeasureTheory.measure_eq_zero_iff_ae_notMem.mp hbad_zero
    have hpt : ∀ᵐ x : ℝ ∂volume,
        ‖LeanLab.BHP1997.Gallagher605.frequencyWindow s a freq (((q : ℝ) * Q) / 2) x‖ ^ 2 =
          (Set.Icc (-(((q : ℝ) * Q) / 2)) Y).indicator
            (fun x => ‖shortCharacterSum χ Y x (((q : ℝ) * Q) / 2)‖ ^ 2) x := by
      filter_upwards [hae_bad] with x hx
      by_cases hxI : x ∈ Set.Icc (-(((q : ℝ) * Q) / 2)) Y
      · rw [Set.indicator_of_mem hxI]
        have hw_eq :
            LeanLab.BHP1997.Gallagher605.frequencyWindow s a freq (((q : ℝ) * Q) / 2) x =
              shortCharacterSum χ Y x (((q : ℝ) * Q) / 2) := by
          have hshort_eq : shortCharacterSum χ Y x (((q : ℝ) * Q) / 2) =
              ∑ n ∈ s, if x < (n : ℝ) ∧ (n : ℝ) ≤ x + ((q : ℝ) * Q) / 2
                then a n else 0 := by
            unfold shortCharacterSum
            rw [Finset.sum_filter]
          have hfreq_eq :
              LeanLab.BHP1997.Gallagher605.frequencyWindow s a freq (((q : ℝ) * Q) / 2) x =
                ∑ n ∈ s, if (n : ℝ) - ((q : ℝ) * Q) / 2 ≤ x ∧ x ≤ (n : ℝ)
                  then a n else 0 := by
            unfold LeanLab.BHP1997.Gallagher605.frequencyWindow
            apply Finset.sum_congr rfl
            intro n hn
            by_cases hc : x ∈ Set.Icc (freq n - ((q : ℝ) * Q) / 2) (freq n)
            · rw [Set.indicator_of_mem hc]
              have hc' : (n : ℝ) - ((q : ℝ) * Q) / 2 ≤ x ∧ x ≤ (n : ℝ) := by
                simpa only [Set.mem_Icc, freq] using hc
              rw [if_pos hc']
            · rw [Set.indicator_of_notMem hc]
              have hc' : ¬ ((n : ℝ) - ((q : ℝ) * Q) / 2 ≤ x ∧ x ≤ (n : ℝ)) := by
                intro h
                exact hc (by simpa only [Set.mem_Icc, freq] using h)
              rw [if_neg hc']
          rw [hshort_eq, hfreq_eq]
          apply Finset.sum_congr rfl
          intro n hn
          have hxn : x ≠ (n : ℝ) := by
            intro hxn'
            apply hx
            apply Finset.mem_coe.mpr
            exact Finset.mem_image.mpr ⟨n, hn, hxn'.symm⟩
          have hcond : ((n : ℝ) - ((q : ℝ) * Q) / 2 ≤ x ∧ x ≤ (n : ℝ)) ↔
              (x < (n : ℝ) ∧ (n : ℝ) ≤ x + ((q : ℝ) * Q) / 2) := by
            constructor
            · intro ⟨h1, h2⟩
              exact ⟨lt_of_le_of_ne h2 hxn, by linarith⟩
            · intro ⟨h1, h2⟩
              exact ⟨by linarith, le_of_lt h1⟩
          by_cases hc : (n : ℝ) - ((q : ℝ) * Q) / 2 ≤ x ∧ x ≤ (n : ℝ)
          · rw [if_pos hc, if_pos (hcond.mp hc)]
          · have hc2 : ¬ (x < (n : ℝ) ∧ (n : ℝ) ≤ x + ((q : ℝ) * Q) / 2) :=
              fun h => hc (hcond.mpr h)
            rw [if_neg hc, if_neg hc2]
        rw [hw_eq]
      · rw [Set.indicator_of_notMem hxI]
        have hw0 :
            LeanLab.BHP1997.Gallagher605.frequencyWindow s a freq (((q : ℝ) * Q) / 2) x = 0 := by
          unfold LeanLab.BHP1997.Gallagher605.frequencyWindow
          apply Finset.sum_eq_zero
          intro n hn
          have hnI := Finset.mem_Icc.mp hn
          have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hnI.1
          have hnY : (n : ℝ) ≤ Y :=
            le_trans (Nat.cast_le.mpr hnI.2) (Nat.floor_le hY.le)
          simp only [Set.mem_Icc, not_and_or, not_le] at hxI
          have hxnot : x ∉ Set.Icc (freq n - ((q : ℝ) * Q) / 2) (freq n) := by
            intro hmem
            have hmem' := Set.mem_Icc.mp hmem
            simp only [freq] at hmem'
            rcases hxI with hlt | hgt
            · linarith [hmem'.1]
            · linarith [hmem'.2]
          rw [Set.indicator_of_notMem hxnot]
        rw [hw0]
        norm_num
    calc
      (∫ x : ℝ, ‖LeanLab.BHP1997.Gallagher605.frequencyWindow s a freq
          (((q : ℝ) * Q) / 2) x‖ ^ 2)
        = ∫ x : ℝ, (Set.Icc (-(((q : ℝ) * Q) / 2)) Y).indicator
            (fun x => ‖shortCharacterSum χ Y x (((q : ℝ) * Q) / 2)‖ ^ 2) x :=
          integral_congr_ae hpt
      _ = ∫ x in Set.Icc (-(((q : ℝ) * Q) / 2)) Y,
            ‖shortCharacterSum χ Y x (((q : ℝ) * Q) / 2)‖ ^ 2 := by
          rw [integral_indicator measurableSet_Icc]
  have hpref : Real.pi ^ 2 / (4 * (((q : ℝ) * Q) / 2) ^ 2) =
      Real.pi ^ 2 / ((q : ℝ) * Q) ^ 2 := by
    field_simp
    norm_num
  have hsmooth := LeanLab.BHP1997.Gallagher605.gallagher_window_smoothing
    s a freq (δ := ((q : ℝ) * Q) / 2) (T := 1 / ((q : ℝ) * Q)) hδ hT hδT
  calc
    (∫ t in Set.Icc (-(1 / ((q : ℝ) * Q))) (1 / ((q : ℝ) * Q)),
        ‖characterSum χ Y t‖ ^ 2)
      = (∫ t in (-(1 / ((q : ℝ) * Q)))..(1 / ((q : ℝ) * Q)),
          ‖∑ i ∈ s, a i * LeanLab.PNTPort.LargeSieve.e (freq i * t)‖ ^ 2) := hleft.symm
    _ ≤ (Real.pi ^ 2 / (4 * (((q : ℝ) * Q) / 2) ^ 2)) *
          ∫ x : ℝ, ‖LeanLab.BHP1997.Gallagher605.frequencyWindow s a freq
            (((q : ℝ) * Q) / 2) x‖ ^ 2 := hsmooth
    _ = Real.pi ^ 2 / ((q : ℝ) * Q) ^ 2 *
          ∫ x in Set.Icc (-(((q : ℝ) * Q) / 2)) Y,
            ‖shortCharacterSum χ Y x (((q : ℝ) * Q) / 2)‖ ^ 2 := by
          rw [hpref, hwin_eq]

/-- Page 48 display 22 as used for the good characters in display 25.
The character must satisfy the zero free rectangle of page 47 display 16.
The constants depend on the fixed positive rectangle parameter B.
F contains precisely the distinct zeros in the displayed strip and height.
The existing multiplicity convention supplies each zero's multiplicity. -/
def CharacterExplicitFormula : Prop :=
  ∀ B : ℝ, 0 < B → ∃ C N₀ : ℝ, 0 < C ∧
    ∀ N Y : ℝ, N₀ ≤ N → 2 ≤ Y → Y ≤ N →
    ∀ q : ℕ, ∀ _ : NeZero q, (q : ℝ) ≤ Y →
    ∀ χ : DirichletCharacter ℂ q,
      (∀ ρ : ℂ, (χ ≠ 1 ∨ ρ ≠ 1) →
        1 - 2 * B * Real.log (Real.log N) / Real.log N ≤ ρ.re →
        ρ.re ≤ 1 → |ρ.im| ≤ Y → DirichletCharacter.LFunction χ ρ ≠ 0) →
    ∀ x : ℝ, 4 ≤ x → x ≤ 2 * Y →
    ∃ F : Finset ℂ,
      (∀ ρ : ℂ, ρ ∈ F ↔ DirichletCharacter.LFunction χ ρ = 0 ∧
        0 < ρ.re ∧ ρ.re < 1 ∧ |ρ.im| ≤ Y) ∧
      ‖(∑ n ∈ Icc 1 ⌊x⌋₊, (Λ n : ℂ) * χ n) -
          (if χ = 1 then (x : ℂ) else 0) +
          ∑ ρ ∈ F, (LeanLab.LanguascoPerelli1996.mult χ ρ : ℂ) *
            (x : ℂ) ^ ρ / ρ‖ ≤ C * Real.log N ^ (2 : ℕ)

/-- LEAF. Page 48 display 22, cited from Prachar Chapter 7 Satz 4.4,
restricted to the good characters of display 16 used in display 25.
This asserts no formula for bad characters and no bound for the zero sum. -/
theorem explicit_formula_input : CharacterExplicitFormula := by sorry

#print axioms characterSum
#print axioms shortCharacterSum
#print axioms FixedModulusDensity
#print axioms CharacterZeroFreeRegion
#print axioms CharacterGallagher
#print axioms CharacterExplicitFormula
#print axioms density_input
#print axioms zero_free_input
#print axioms gallagher_input
#print axioms explicit_formula_input
end
end LeanLab.Languasco2004.Decomp489a
