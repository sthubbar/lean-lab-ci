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


/-! ### Block A k7q2: zeta truncated explicit formula at a good height (transplanted) -/
section K7q2_BlockA
section PrimitivePsiZeroAux508

open Complex Set Filter Topology MeasureTheory

open LeanLab.DERZ1997.Decomp1529b LeanLab.DERZ1997.Decomp1529a LeanLab.DERZ1997.Decomp1529b2

/-- The horizontal log-derivative bound of `Decomp1529b.perron_logDeriv_all197`, with the
separation hypothesis replaced by explicit bounds on the strip `-1/2 <= σ <= 2`
(the shape produced by `PNTPort.ExplicitPsi1.good_height_pm`). -/
private theorem logDeriv_all_gen_k7q2 :
    ∃ C : ℝ, 0 < C ∧ ∀ {T C₀ : ℝ}, 5 ≤ T → 0 ≤ C₀ →
      (∀ σ ∈ Set.Icc (-1 / 2 : ℝ) 2, ∀ y ∈ ({T, -T} : Set ℝ),
        riemannZeta ((σ : ℂ) + y * I) ≠ 0 ∧
          ‖deriv riemannZeta ((σ : ℂ) + y * I) / riemannZeta ((σ : ℂ) + y * I)‖ ≤ C₀ * Real.log T ^ 2) →
      ∀ σ : ℝ, σ ≤ 3 → ∀ y ∈ ({T, -T} : Set ℝ),
        riemannZeta ((σ : ℂ) + y * I) ≠ 0 ∧
          ‖deriv riemannZeta ((σ : ℂ) + y * I) / riemannZeta ((σ : ℂ) + y * I)‖ ≤
            C * (1 + C₀) * Real.log T ^ 2 * (1 + |σ|) := by
  obtain ⟨A, hA, hleft⟩ := LeanLab.PNTPort.ExplicitPsi1.Trivial.logDeriv_left_region
  refine ⟨1 + ‖deriv riemannZeta ((3 / 2 : ℝ) : ℂ) / riemannZeta ((3 / 2 : ℝ) : ℂ)‖ + 3 * A + 2, by positivity,
    ?_⟩
  intro T C₀ hT hC₀ hstrip σ hσ y hy
  set M : ℝ := ‖deriv riemannZeta ((3 / 2 : ℝ) : ℂ) / riemannZeta ((3 / 2 : ℝ) : ℂ)‖ with hMdef
  set C : ℝ := 1 + M + 3 * A + 2 with hCdef
  have hM : 0 ≤ M := norm_nonneg _
  have hC : 0 < C := by rw [hCdef]; positivity
  have hT0 : 0 < T := by linarith
  have hyT : |y| = T := by rcases hy with rfl | rfl <;> simp [abs_of_pos hT0]
  have hy1 : 1 ≤ |y| := by rw [hyT]; linarith
  have hL1 : 1 ≤ Real.log T := by
    rw [Real.le_log_iff_exp_le hT0]
    linarith [Real.exp_one_lt_d9]
  have hL2 : 1 ≤ Real.log T ^ 2 := by nlinarith
  have hLle : Real.log T ≤ Real.log T ^ 2 := by nlinarith
  have hσ1 : 1 ≤ 1 + |σ| := by linarith [abs_nonneg σ]
  have hC1 : 1 + C₀ ≤ 1 + C₀ := le_rfl
  have hCpos : 0 ≤ 1 + C₀ := by linarith
  have hCC1 : C₀ ≤ C * (1 + C₀) := by
    nlinarith [hC₀, mul_nonneg hC.le hCpos, abs_nonneg σ]
  by_cases hneg : σ < -1 / 2
  · obtain ⟨hne, hb⟩ := hleft σ y hneg.le hy1
    refine ⟨hne, ?_⟩
    have hlog : Real.log (|y| + 3) ≤ 2 * Real.log T := by
      have h3 : (|y| : ℝ) + 3 ≤ T ^ 2 := by rw [hyT]; nlinarith
      calc Real.log (|y| + 3) ≤ Real.log (T ^ 2) := Real.log_le_log (by positivity) h3
        _ = 2 * Real.log T := by rw [Real.log_pow]; norm_num
    have hlogA := mul_le_mul_of_nonneg_left hlog hA.le
    have hnegσ : -σ = |σ| := (abs_of_neg (by linarith)).symm
    have hCC : 3 * A + 1 ≤ C := by rw [hCdef]; nlinarith
    have hinner : A * Real.log (|y| + 3) - σ + A ≤
        (3 * A + 1) * Real.log T ^ 2 * (1 + |σ|) := by
      rw [sub_eq_add_neg, hnegσ]
      nlinarith [mul_nonneg hA.le (by positivity : (0:ℝ) ≤ Real.log T ^ 2 * |σ|),
        mul_nonneg hA.le (by positivity : (0:ℝ) ≤ Real.log T ^ 2), mul_nonneg hA.le (by linarith : (0:ℝ) ≤ Real.log T)]
    refine hb.trans (hinner.trans ?_)
    have hstep : (3 * A + 1) * Real.log T ^ 2 * (1 + |σ|) ≤
        C * (1 + C₀) * Real.log T ^ 2 * (1 + |σ|) := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      nlinarith [hCpos, hCC]
    exact hstep
  · have hσlo : -1 / 2 ≤ σ := le_of_not_gt hneg
    by_cases hσhi : σ ≤ 2
    · obtain ⟨hne, hb⟩ := hstrip σ ⟨hσlo, hσhi⟩ y hy
      refine ⟨hne, ?_⟩
      calc ‖deriv riemannZeta ((σ : ℂ) + y * I) / riemannZeta ((σ : ℂ) + y * I)‖
          ≤ C₀ * Real.log T ^ 2 := hb
        _ ≤ C * (1 + C₀) * Real.log T ^ 2 * (1 + |σ|) := by
            have h1 : C₀ * Real.log T ^ 2 ≤ C * (1 + C₀) * Real.log T ^ 2 := by
              apply mul_le_mul_of_nonneg_right hCC1 (by positivity)
            nlinarith [h1, mul_nonneg (mul_nonneg hC.le hCpos)
              (by positivity : (0:ℝ) ≤ Real.log T ^ 2), mul_nonneg (abs_nonneg σ)
              (by positivity : (0:ℝ) ≤ C * (1 + C₀) * Real.log T ^ 2), sq_nonneg (Real.log T)]
    · have hσ2 : 2 < σ := lt_of_not_ge hσhi
      by_cases hσ3 : 3 / 2 ≤ σ
      · have hne : riemannZeta ((σ : ℂ) + y * I) ≠ 0 := by
          apply riemannZeta_ne_zero_of_one_lt_re
          simp only [add_re, ofReal_re, mul_re, I_re, ofReal_im, mul_zero, I_im, mul_one]
          linarith
        refine ⟨hne, ?_⟩
        have hb : ‖deriv riemannZeta ((σ : ℂ) + y * I) / riemannZeta ((σ : ℂ) + y * I)‖ ≤ M := by
          have hre : ((σ : ℂ) + y * I).re = σ := by simp
          exact LeanLab.PNTPort.ExplicitPsi1.Trivial.logDeriv_right_le (u := (σ : ℂ) + y * I)
            (by rw [hre]; linarith)
        refine hb.trans ?_
        have hMC : M ≤ C := by rw [hCdef]; nlinarith
        calc M ≤ C := hMC
          _ ≤ C * Real.log T ^ 2 := le_mul_of_one_le_right hC.le hL2
          _ ≤ C * (1 + C₀) * Real.log T ^ 2 := by
              apply mul_le_mul_of_nonneg_right _ (by positivity)
              nlinarith [hCpos, hC.le]
          _ ≤ C * (1 + C₀) * Real.log T ^ 2 * (1 + |σ|) :=
              le_mul_of_one_le_right (by positivity) hσ1
      · exact absurd hσ2 (by linarith)

open LeanLab.Routes.Decomp1551a in
/-- The horizontal-edge integral bound of `Decomp1529b.perron_horizontal_bound197`, with the
separation hypothesis replaced by explicit `riemannZeta'/riemannZeta` bounds. -/
private theorem horizontal_gen_k7q2 {x T B : ℝ} (hx : 2 ≤ x) (hT : 2 ≤ T) (hB : 0 ≤ B)
    (hln : ∀ σ : ℝ, σ ≤ 3 → ∀ y ∈ ({T, -T} : Set ℝ),
      riemannZeta ((σ : ℂ) + y * I) ≠ 0 ∧
        ‖deriv riemannZeta ((σ : ℂ) + y * I) / riemannZeta ((σ : ℂ) + y * I)‖ ≤
          B * Real.log T ^ 2 * (1 + |σ|)) :
    ∀ a : ℝ, a ≤ 0 → ∀ y ∈ ({T, -T} : Set ℝ),
      IntervalIntegrable (fun u : ℝ => fK x ((u : ℂ) + y * I)) volume a
          (1 + 1 / Real.log x) ∧
      ‖∫ u in a..(1 + 1 / Real.log x), fK x ((u : ℂ) + y * I)‖ ≤
        39 * B * (x * Real.log T ^ 2 / T) := by
  have hnegative {a : ℝ} (ha : a ≤ 0) :
      ∫ u in a..0, Real.exp (u / 2) * (1 - u) ≤ 6 := by
    have hd (u : ℝ) : HasDerivAt (fun v : ℝ => (6 - 2 * v) * Real.exp (v / 2))
        (Real.exp (u / 2) * (1 - u)) u := by
      have h1 : HasDerivAt (fun v : ℝ => 6 - 2 * v) (-2) u := by
        convert (hasDerivAt_const u (6 : ℝ)).sub ((hasDerivAt_id u).const_mul 2) using 1
        · funext v
          simp [id]
        · norm_num
      have h2 : HasDerivAt (fun v : ℝ => Real.exp (v / 2)) (Real.exp (u / 2) / 2) u := by
        convert ((hasDerivAt_id u).div_const 2).exp using 1
        · funext v
          simp [id, div_eq_mul_inv]
        · simp [id, div_eq_mul_inv]
      convert h1.mul h2 using 1 <;> ring
    have hi : IntervalIntegrable (fun u : ℝ => Real.exp (u / 2) * (1 - u)) volume a 0 :=
      (by fun_prop : Continuous (fun u : ℝ => Real.exp (u / 2) * (1 - u))).intervalIntegrable _ _
    have heq := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => hd u) hi
    rw [heq]
    have hp : 0 ≤ (6 - 2 * a) * Real.exp (a / 2) := mul_nonneg (by linarith) (Real.exp_pos _).le
    norm_num only [mul_zero, sub_zero, zero_div, Real.exp_zero, mul_one]
    linarith
  intro a ha y hy
  have hx0 : 0 < x := by linarith
  have hT0 : 0 < T := by linarith
  have hLx : 1 / 2 ≤ Real.log x := by
    have hh := Real.log_le_log (by norm_num : (0 : ℝ) < 2) hx
    have := Real.log_two_gt_d9
    linarith
  have hLx0 : 0 < Real.log x := by linarith
  let c : ℝ := 1 + 1 / Real.log x
  have hc0 : 0 < c := by dsimp [c]; positivity
  have hc3 : c ≤ 3 := by
    have hh : 1 / Real.log x ≤ 2 := (div_le_iff₀ hLx0).mpr (by linarith)
    dsimp [c]
    linarith
  have hxc : x ^ c ≤ 3 * x := by
    have heq : x ^ c = x * Real.exp 1 := by
      dsimp [c]
      rw [Real.rpow_add hx0, Real.rpow_one, Real.rpow_def_of_pos hx0]
      congr 1
      rw [mul_one_div_cancel hLx0.ne']
    rw [heq]
    nlinarith [Real.exp_one_lt_three]
  let D : ℝ := B * Real.log T ^ 2 / T
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hyT : |y| = T := by rcases hy with rfl | rfl <;> simp [abs_of_pos hT0]
  have hy0 : y ≠ 0 := by intro hh; rw [hh, abs_zero] at hyT; linarith
  have hbound : ∀ u : ℝ, u ≤ 3 →
      riemannZeta ((u : ℂ) + y * I) ≠ 0 ∧
      ‖deriv riemannZeta ((u : ℂ) + y * I) / riemannZeta ((u : ℂ) + y * I)‖ ≤
        B * Real.log T ^ 2 * (1 + |u|) := by
    intro u hu
    exact hln u hu y hy
  have hpoint {u : ℝ} (hu : u ≤ 3) :
      ‖fK x ((u : ℂ) + y * I)‖ ≤ D * x ^ u * (1 + |u|) := by
    let z : ℂ := (u : ℂ) + y * I
    have hden : T ≤ ‖z‖ := by
      have hh := Complex.abs_im_le_norm z
      simpa [z, hyT] using hh
    have hn := (hbound u hu).2
    change ‖-logDeriv riemannZeta z * (x : ℂ) ^ z / z‖ ≤ _
    rw [norm_div, norm_mul, norm_neg, logDeriv_apply,
      Complex.norm_cpow_eq_rpow_re_of_pos hx0]
    have hre : z.re = u := by simp [z]
    rw [hre]
    calc
      _ ≤ (B * Real.log T ^ 2 * (1 + |u|)) * x ^ u / ‖z‖ :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hn (by positivity)) (norm_nonneg _)
      _ ≤ (B * Real.log T ^ 2 * (1 + |u|)) * x ^ u / T :=
        div_le_div_of_nonneg_left (by positivity) hT0 hden
      _ = _ := by dsimp [D]; ring
  have hcont : ContinuousOn (fun u : ℝ => fK x ((u : ℂ) + y * I)) (Set.Icc a c) := by
    intro u hu
    have hzne := (hbound u (by linarith [hu.2])).1
    have hz0 : (u : ℂ) + y * I ≠ 0 := by
      intro hh
      have hi := congrArg Complex.im hh
      simp at hi
      exact hy0 hi
    have hz1 : (u : ℂ) + y * I ≠ 1 := by
      intro hh
      have hi := congrArg Complex.im hh
      simp at hi
      exact hy0 hi
    have hcA : ContinuousAt (fK x) ((u : ℂ) + y * I) :=
      (perron_integrand_analytic197 hx0 hz0 hz1 hzne).continuousAt
    have hcB : ContinuousAt (fun v : ℝ => (v : ℂ) + y * I) u := by fun_prop
    have hcC : ContinuousAt (fun v : ℝ => fK x ((v : ℂ) + y * I)) u :=
      ContinuousAt.comp (g := fK x) (f := fun v : ℝ => (v : ℂ) + y * I) hcA hcB
    exact hcC.continuousWithinAt
  have hac : a ≤ c := by linarith
  have hint : IntervalIntegrable (fun u : ℝ => fK x ((u : ℂ) + y * I)) volume a c :=
    hcont.intervalIntegrable_of_Icc hac
  refine ⟨hint, ?_⟩
  have hi0 : IntervalIntegrable (fun u : ℝ => fK x ((u : ℂ) + y * I)) volume a 0 :=
    (hcont.mono (Set.Icc_subset_Icc le_rfl hc0.le)).intervalIntegrable_of_Icc ha
  have h0i : IntervalIntegrable (fun u : ℝ => fK x ((u : ℂ) + y * I)) volume 0 c :=
    (hcont.mono (Set.Icc_subset_Icc ha le_rfl)).intervalIntegrable_of_Icc hc0.le
  have hneg : ‖∫ u in a..0, fK x ((u : ℂ) + y * I)‖ ≤ 6 * D := by
    have hh := intervalIntegral.norm_integral_le_of_norm_le (μ := volume)
      (f := fun u : ℝ => fK x ((u : ℂ) + y * I))
      (g := fun u : ℝ => D * (Real.exp (u / 2) * (1 - u))) ha
      (Filter.Eventually.of_forall (fun u hu => by
        have hu0 : u ≤ 0 := hu.2
        have hxp : x ^ u ≤ Real.exp (u / 2) := by
          rw [Real.rpow_def_of_pos hx0]
          apply Real.exp_le_exp.mpr
          have hmul := mul_le_mul_of_nonpos_right hLx hu0
          nlinarith
        calc
          _ ≤ D * x ^ u * (1 + |u|) := hpoint (by linarith)
          _ = D * (x ^ u * (1 - u)) := by rw [abs_of_nonpos hu0]; ring
          _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hxp (by linarith)) hD))
      ((by fun_prop : Continuous (fun u : ℝ => D * (Real.exp (u / 2) * (1 - u)))).intervalIntegrable _ _)
    rw [intervalIntegral.integral_const_mul] at hh
    exact hh.trans (by have := mul_le_mul_of_nonneg_left (hnegative ha) hD; nlinarith)
  have hpos : ‖∫ u in (0 : ℝ)..c, fK x ((u : ℂ) + y * I)‖ ≤ 36 * D * x := by
    have hh := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := (0 : ℝ)) (b := c) (C := 12 * D * x) (fun u hu => by
        rw [Set.uIoc_of_le hc0.le] at hu
        have hu0 : 0 ≤ u := hu.1.le
        have hpow : x ^ u ≤ 3 * x :=
          (Real.rpow_le_rpow_of_exponent_le (by linarith) hu.2).trans hxc
        have hab : 1 + |u| ≤ 4 := by rw [abs_of_nonneg hu0]; linarith [hu.2]
        calc
          _ ≤ D * x ^ u * (1 + |u|) := hpoint (by linarith [hu.2])
          _ ≤ D * (3 * x) * 4 := mul_le_mul (mul_le_mul_of_nonneg_left hpow hD) hab
            (by positivity) (by positivity)
          _ = _ := by ring)
    rw [sub_zero, abs_of_pos hc0] at hh
    exact hh.trans (by have := mul_le_mul_of_nonneg_left hc3 (show 0 ≤ 12 * D * x by positivity); nlinarith)
  rw [← intervalIntegral.integral_add_adjacent_intervals hi0 h0i]
  have hh := norm_add_le (∫ u in a..0, fK x ((u : ℂ) + y * I))
    (∫ u in (0 : ℝ)..c, fK x ((u : ℂ) + y * I))
  have hscale := mul_le_mul_of_nonneg_left hx hD
  have hsum : ‖(∫ u in a..0, fK x ((u : ℂ) + y * I)) +
      (∫ u in (0 : ℝ)..c, fK x ((u : ℂ) + y * I))‖ ≤ 39 * D * x :=
    hh.trans (by nlinarith)
  convert hsum using 1 <;> dsimp [D] <;> ring

open LeanLab.Routes.Decomp1551a in
/-- The contour shift of `Decomp1529b.contour_shift` with the separation hypothesis replaced by
explicit `riemannZeta'/riemannZeta` bounds on `[-1/2, 2] x {±iT}` (the shape produced by
`PNTPort.ExplicitPsi1.good_height_pm`), uniformly in `x` and `T`. -/
private theorem contour_gen_k7q2 :
    ∃ C : ℝ, 0 < C ∧ ∀ {x T B : ℝ}, 2 ≤ x → 5 ≤ T → 0 ≤ B →
      (∀ σ ∈ Set.Icc (-1 / 2 : ℝ) 2, ∀ y ∈ ({T, -T} : Set ℝ),
        riemannZeta ((σ : ℂ) + y * I) ≠ 0 ∧
          ‖deriv riemannZeta ((σ : ℂ) + y * I) / riemannZeta ((σ : ℂ) + y * I)‖ ≤ B * Real.log T ^ 2) →
      ∀ hfin : (zetaZeros T).Finite,
      ‖perronPsi x (1 + 1 / Real.log x) T -
          ((x : ℂ) - ∑ ρ ∈ hfin.toFinset, (zetaMult ρ : ℂ) * (x : ℂ) ^ ρ / ρ
            - Real.log (2 * Real.pi) - (1 / 2 : ℂ) * Real.log (1 - x ^ (-2 : ℤ)))‖ ≤
        C * (1 + B) * (x * Real.log T ^ 2 / T) := by
  obtain ⟨Cl, hClpos, hCl⟩ := logDeriv_all_gen_k7q2
  refine ⟨2 * (39 * Cl) + 2, by positivity, ?_⟩
  intro x T B hx hT hB hstrip hfin
  set B' : ℝ := Cl * (1 + B) with hB'def
  have hB'0 : 0 ≤ B' := by rw [hB'def]; positivity
  have hB' : ∀ σ : ℝ, σ ≤ 3 → ∀ y ∈ ({T, -T} : Set ℝ),
      riemannZeta ((σ : ℂ) + y * I) ≠ 0 ∧
        ‖deriv riemannZeta ((σ : ℂ) + y * I) / riemannZeta ((σ : ℂ) + y * I)‖ ≤
          B' * Real.log T ^ 2 * (1 + |σ|) := by
    intro σ hσ y hy
    exact hCl (C₀ := B) (by linarith) hB hstrip σ hσ y hy
  have hhor := horizontal_gen_k7q2 (x := x) (T := T) (B := B') hx (by linarith) hB'0 hB'
  have hx1 : 1 < x := by linarith
  have hx0 : 0 < x := by linarith
  have hT0 : 0 < T := by linarith
  have hlog : 0 < Real.log x := Real.log_pos hx1
  let c : ℝ := 1 + 1 / Real.log x
  have hc : 1 < c := by dsimp [c]; linarith [one_div_pos.mpr hlog]
  have hc3 : c ≤ 3 := by
    have hh := Real.log_le_log (by norm_num : (0:ℝ)<2) hx
    have : 1/2 ≤ Real.log x := by linarith [Real.log_two_gt_d9]
    have : 1 / Real.log x ≤ 2 := (div_le_iff₀ hlog).mpr (by linarith)
    dsimp [c]; linarith
  let V (a : ℝ) : ℂ := ∫ t in -T..T, fK x ((a:ℂ)+t*I)
  let H (a b y : ℝ) : ℂ := ∫ u in a..b, fK x ((u:ℂ)+y*I)
  let r : ℂ := 1/(2*Real.pi)
  let s : ℂ := 1/(2*Real.pi*I)
  let Q : ℂ := (x:ℂ) - ∑ ρ ∈ hfin.toFinset, (zetaMult ρ:ℂ)*(x:ℂ)^ρ/ρ - Real.log (2*Real.pi)
  have hbound : ∀ u : ℝ, u ≤ 3 → ∀ y ∈ ({T,-T}:Set ℝ), riemannZeta ((u:ℂ)+y*I) ≠ 0 := by
    intro u hu y hy
    exact (hB' u hu y hy).1
  have hbd : ∀z ∈ RectangleBorder ⟨-1/2,-T⟩ ⟨c,T⟩, riemannZeta z ≠ 0 := by
    intro z hz
    have hzR := rectangleBorder_subset_rectangle _ _ hz
    have hmem := (LeanLab.PNTPort.ExplicitPsi1.mem_rect
      (by linarith : (-1/2:ℝ) ≤ c) hT0.le).mp hzR
    rcases LeanLab.PNTPort.ExplicitPsi1.border_cases hz with h | h | h | h
    · have he : z = (z.re:ℂ)+(-T:ℝ)*I := by apply Complex.ext <;> simp [h]
      rw [he]; exact hbound z.re (by linarith [hmem.1.2]) (-T) (by simp)
    · have he : z = (-1/2:ℂ)+z.im*I := by apply Complex.ext <;> simp [h]
      rw [he]; simpa using LeanLab.PNTPort.ZetaZeros.zeta_left_ne z.im
    · have he : z = (z.re:ℂ)+T*I := by apply Complex.ext <;> simp [h]
      rw [he]; exact hbound z.re (by linarith [hmem.1.2]) T (by simp)
    · exact riemannZeta_ne_zero_of_one_lt_re (by linarith)
  have hcentral : RectangleIntegral' (fK x) ⟨-1/2,-T⟩ ⟨c,T⟩ = Q := by
    have hrect := perron_rect_explicit197 hx0 hc hT0 hbd
    have hset : (LeanLab.PNTPort.ExplicitPsi1.zeros_rect_finite c T).toFinset =
        hfin.toFinset := by
      ext z
      simp only [Set.Finite.mem_toFinset]
      rw [perron_zeros_rect197 hc hT0.le]
    rw [hset] at hrect
    rw [hrect]
    dsimp [Q]
    simp only [zetaMult, mul_div_assoc]
    ring
  have hr : ‖r‖ ≤ 1 := by
    norm_num [r, norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
    simpa [mul_inv, mul_comm] using (inv_le_one₀ (by positivity : (0:ℝ) < 2 * Real.pi)).mpr
      (show 1 ≤ 2 * Real.pi by linarith [Real.pi_gt_three])
  have hs : ‖s‖ ≤ 1 := by
    have he : s = r / I := by dsimp [r,s]; field_simp
    rw [he, norm_div, norm_I, div_one]
    exact hr
  have hP : perronPsi x c T = r * V c := perronPsi_eq_logDeriv197 hc
  have hK : ∀ K : ℕ, 1 ≤ K →
      ‖perronPsi x c T - (Q + (TrivU x K:ℂ))‖ ≤
        ‖V (-2*(K:ℝ)-1/2)‖ + 2*(39*B')*(x*Real.log T^2/T) := by
    intro K hK
    let a : ℝ := -2*(K:ℝ)-1/2
    have ha : a ≤ 0 := by dsimp [a]; have := Nat.cast_nonneg (α:=ℝ) K; linarith
    have hi (y:ℝ) (hy:y∈({T,-T}:Set ℝ)) := (hhor a ha y hy).1
    have hi0 (y:ℝ) (hy:y∈({T,-T}:Set ℝ)) := (hhor (-1/2) (by norm_num) y hy).1
    have hadj (y:ℝ) (hy:y∈({T,-T}:Set ℝ)) : H a (-1/2) y + H (-1/2) c y = H a c y := by
      exact intervalIntegral.integral_add_adjacent_intervals ((hi y hy).trans (hi0 y hy).symm) (hi0 y hy)
    have hl := perron_rect_left197 hx0 hK hT0
    rw [perron_triv_sum197] at hl
    rw [perron_rect_decomp197] at hl hcentral
    change r*(V (-1/2)-V a)+s*(H a (-1/2) (-T)-H a (-1/2) T) = _ at hl
    change r*(V c-V (-1/2))+s*(H (-1/2) c (-T)-H (-1/2) c T) = Q at hcentral
    have heq : perronPsi x c T - (Q+(TrivU x K:ℂ)) =
        r*V a-s*(H a c (-T)-H a c T) := by
      rw [hP]
      linear_combination hcentral + hl - s*(hadj (-T) (by simp)) + s*(hadj T (by simp))
    rw [heq]
    calc
      _ ≤ ‖r*V a‖ + ‖s*(H a c (-T)-H a c T)‖ := norm_sub_le _ _
      _ ≤ ‖V a‖ + (‖H a c (-T)‖+‖H a c T‖) := by
        rw [norm_mul,norm_mul]
        exact add_le_add (mul_le_of_le_one_left (norm_nonneg _) hr)
          ((mul_le_of_le_one_left (norm_nonneg _) hs).trans (norm_sub_le _ _))
      _ ≤ _ := by
        have h1 := (hhor a ha (-T) (by simp)).2
        have h2 := (hhor a ha T (by simp)).2
        change ‖H a c (-T)‖ ≤ _ at h1
        change ‖H a c T‖ ≤ _ at h2
        linarith
  have hU : Tendsto (fun K:ℕ => (TrivU x K:ℂ)) atTop (nhds (TrivInf x:ℂ)) :=
    (Complex.continuous_ofReal.tendsto _).comp (trivU_tendsto x hx1)
  have hleft := perron_left_edge_limit197 hx1 hT0
  have hlim1 : Tendsto (fun K:ℕ => ‖perronPsi x c T - (Q+(TrivU x K:ℂ))‖) atTop
      (nhds ‖perronPsi x c T - (Q+(TrivInf x:ℂ))‖) :=
    (tendsto_const_nhds.sub (tendsto_const_nhds.add hU)).norm
  have hlim2 : Tendsto (fun K:ℕ => ‖V (-2*(K:ℝ)-1/2)‖ + 2*(39*B')*(x*Real.log T^2/T)) atTop
      (nhds (0 + 2*(39*B')*(x*Real.log T^2/T))) := by
    simpa only [norm_zero] using hleft.norm.add_const (2*(39*B')*(x*Real.log T^2/T))
  have hfinal : ‖perronPsi x c T - (Q+(TrivInf x:ℂ))‖ ≤ 0 + 2*(39*B')*(x*Real.log T^2/T) :=
    le_of_tendsto_of_tendsto hlim1 hlim2 (Filter.eventually_atTop.2 ⟨1,hK⟩)
  have hconst : 2 * (39 * B') * (x * Real.log T ^ 2 / T) ≤
      (2 * (39 * Cl) + 2) * (1 + B) * (x * Real.log T ^ 2 / T) := by
    have h0 : 0 ≤ x * Real.log T ^ 2 / T := by positivity
    have h1 : B' = Cl * (1 + B) := hB'def
    have h2 : 2 * (39 * B') ≤ (2 * (39 * Cl) + 2) * (1 + B) := by
      rw [h1]; nlinarith [hClpos.le, hB, mul_nonneg hClpos.le hB]
    exact mul_le_mul_of_nonneg_right h2 h0
  have hfin2 : ‖perronPsi x c T - (Q+(TrivInf x:ℂ))‖ ≤
      2 * (39 * B') * (x * Real.log T ^ 2 / T) := by
    simpa using hfinal
  exact (hfin2.trans hconst) |> fun h => by
    simpa [c,Q,TrivInf,zpow_neg,sub_eq_add_neg, mul_assoc] using h

/-- The sharp truncated explicit formula for `riemannZeta` at a good height, valid at **every** height
`5 <= T` (the `T <= x` restriction of `Decomp1529b2.explicit_formula_good266` is dropped: there it
only compared `log T` with `log x`). -/
private theorem explicit_gen508_k7q2 :
    ∃ A : ℝ, 0 < A ∧ ∀ {x T B : ℝ}, 2 ≤ x → 5 ≤ T → 0 ≤ B →
      (∀ n : ℕ, (n : ℝ) ≠ x) →
      (∀ σ ∈ Set.Icc (-1 / 2 : ℝ) 2, ∀ y ∈ ({T, -T} : Set ℝ),
        riemannZeta ((σ : ℂ) + y * I) ≠ 0 ∧
          ‖deriv riemannZeta ((σ : ℂ) + y * I) / riemannZeta ((σ : ℂ) + y * I)‖ ≤ B * Real.log T ^ 2) →
      ∀ hfin : (zetaZeros T).Finite,
      ‖(Chebyshev.psi x : ℂ) - x +
          ∑ ρ ∈ hfin.toFinset, (zetaMult ρ : ℂ) * (x : ℂ) ^ ρ / ρ‖ ≤
        A * (1 + B) * (x * Real.log x ^ 2 / T + Real.log x + x * Real.log T ^ 2 / T) := by
  obtain ⟨C, hCpos, hcont⟩ := contour_gen_k7q2
  refine ⟨432 + 2 * C + 2 * (|Real.log (2 * Real.pi)| + 1) + 1, by positivity, ?_⟩
  intro x T B hx hT hB hxn hstrip hfin
  set K : ℝ := |Real.log (2 * Real.pi)| + 1 with hKdef
  have hK0 : 0 ≤ K := by rw [hKdef]; positivity
  have hx0 : 0 < x := by linarith
  have hT0 : 0 < T := by linarith
  set a : ℝ := x * Real.log x ^ 2 / T with hadef
  set b : ℝ := Real.log x with hbdef
  set cc : ℝ := x * Real.log T ^ 2 / T with hccdef
  have ha0 : 0 ≤ a := by rw [hadef]; exact div_nonneg (by positivity) hT0.le
  have hb0 : 0 ≤ b := by rw [hbdef]; linarith [Real.log_pos (by linarith : (1:ℝ) < x)]
  have hc0 : 0 ≤ cc := by rw [hccdef]; exact div_nonneg (by positivity) hT0.le
  have hsum0 : 0 ≤ a + b + cc := by linarith
  have hbhalf : (1 / 2 : ℝ) ≤ b := by
    rw [hbdef]
    have hh := Real.log_le_log (by norm_num : (0 : ℝ) < 2) hx
    linarith [Real.log_two_gt_d9]
  have hper := perron_error_arbitrary266 (x := x) (T := T) hx (by linarith) hxn
  have hcontb := hcont hx hT hB hstrip hfin
  have hw : 1 / 2 ≤ 1 - x ^ (-2 : ℤ) := by
    have hs : 2 ≤ x ^ 2 := by nlinarith
    have hi : (x ^ 2)⁻¹ ≤ (2 : ℝ)⁻¹ := by
      simpa only [one_div] using one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 2) hs
    simp only [zpow_neg, zpow_ofNat] at *
    norm_num at hi
    linarith
  have hw1 : 1 - x ^ (-2 : ℤ) ≤ 1 := by
    have : 0 ≤ x ^ (-2 : ℤ) := by positivity
    linarith
  have hcorr : |Real.log (1 - x ^ (-2 : ℤ))| ≤ 1 := by
    have hlo := Real.one_sub_inv_le_log_of_pos (by linarith : 0 < 1 - x ^ (-2 : ℤ))
    have hi : (1 - x ^ (-2 : ℤ))⁻¹ ≤ (1 / 2 : ℝ)⁻¹ := by
      simpa only [one_div] using one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 1 / 2) hw
    have hhi := Real.log_nonpos (by linarith : 0 ≤ 1 - x ^ (-2 : ℤ)) hw1
    rw [abs_of_nonpos hhi]
    norm_num only [one_div, inv_inv] at hi
    linarith
  have hcorrection : ‖(Real.log (2 * Real.pi) : ℂ) +
      (1 / 2 : ℂ) * Real.log (1 - x ^ (-2 : ℤ))‖ ≤ K := by
    rw [hKdef]
    refine (norm_add_le _ _).trans ?_
    have h2 : ‖(1 / 2 : ℂ) * Real.log (1 - x ^ (-2 : ℤ))‖ ≤ 1 / 2 := by
      have hval : ‖(1 / 2 : ℂ) * Real.log (1 - x ^ (-2 : ℤ))‖ =
          (1 / 2) * |Real.log (1 - x ^ (-2 : ℤ))| := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        norm_num
      rw [hval]
      nlinarith [hcorr]
    have h1 : ‖(Real.log (2 * Real.pi) : ℂ)‖ = |Real.log (2 * Real.pi)| := by
      rw [Complex.norm_real, Real.norm_eq_abs]
    rw [h1]
    linarith
  set Z : ℂ := ∑ ρ ∈ hfin.toFinset, (zetaMult ρ : ℂ) * (x : ℂ) ^ ρ / ρ with hZdef
  have heq : (Chebyshev.psi x : ℂ) - x + Z =
      ((Chebyshev.psi x : ℂ) - perronPsi x (1 + 1 / Real.log x) T) +
        (perronPsi x (1 + 1 / Real.log x) T -
          ((x : ℂ) - Z - Real.log (2 * Real.pi) -
            (1 / 2 : ℂ) * Real.log (1 - x ^ (-2 : ℤ)))) -
        ((Real.log (2 * Real.pi) : ℂ) + (1 / 2 : ℂ) * Real.log (1 - x ^ (-2 : ℤ))) := by
    ring
  -- the arithmetic bookkeeping
  set A : ℝ := 432 + 2 * C + 2 * K + 1 with hAdef
  have hA432 : (432 : ℝ) ≤ A := by rw [hAdef]; nlinarith [hCpos.le, hK0]
  have hAC : C ≤ A := by rw [hAdef]; nlinarith [hCpos.le, hK0]
  have hA2K : 2 * K ≤ A := by rw [hAdef]; nlinarith [hCpos.le, hK0]
  have hA0 : 0 ≤ A := by linarith
  have hB0 : 0 ≤ 1 + B := by linarith
  have hAB : (1 / 2 : ℝ) ≤ (1 + B) * (a + b + cc) := by
    have h1 : (1 : ℝ) ≤ 1 + B := by linarith
    have h2 : (1 / 2 : ℝ) ≤ a + b + cc := by linarith
    calc (1 / 2 : ℝ) = 1 * (1 / 2) := by ring
      _ ≤ (1 + B) * (a + b + cc) := mul_le_mul h1 h2 (by norm_num) (by linarith)
  have htotal : 432 * (a + b) + C * (1 + B) * cc + K ≤ A * (1 + B) * (a + b + cc) := by
    have h1B : (1 : ℝ) ≤ 1 + B := by linarith
    have e1 : 432 * (a + b) ≤ 432 * (1 + B) * (a + b + cc) := by
      have h : a + b ≤ a + b + cc := by linarith
      have h2 : 432 * (a + b) ≤ 432 * (a + b + cc) :=
        mul_le_mul_of_nonneg_left h (by norm_num)
      have h3 : 432 * (a + b + cc) ≤ 432 * (1 + B) * (a + b + cc) := by
        have h4 : (432 : ℝ) ≤ 432 * (1 + B) := by nlinarith
        calc 432 * (a + b + cc) ≤ (432 * (1 + B)) * (a + b + cc) :=
              mul_le_mul_of_nonneg_right h4 hsum0
          _ = 432 * (1 + B) * (a + b + cc) := by ring
      linarith
    have e2 : C * (1 + B) * cc ≤ C * (1 + B) * (a + b + cc) := by
      have h : cc ≤ a + b + cc := by linarith
      apply mul_le_mul_of_nonneg_left h
      positivity
    have e3 : K ≤ 2 * K * (1 + B) * (a + b + cc) := by
      have h2 : (1 : ℝ) ≤ 2 * (1 + B) * (a + b + cc) := by
        have h3 : (1 / 2 : ℝ) ≤ a + b + cc := by linarith
        nlinarith [hB0, h3]
      calc K ≤ K * 1 := le_of_eq (mul_one K).symm
        _ ≤ K * (2 * (1 + B) * (a + b + cc)) := mul_le_mul_of_nonneg_left h2 hK0
        _ = 2 * K * (1 + B) * (a + b + cc) := by ring
    have hsum : 432 * (1 + B) * (a + b + cc) + C * (1 + B) * (a + b + cc) +
        2 * K * (1 + B) * (a + b + cc) =
        (432 + C + 2 * K) * (1 + B) * (a + b + cc) := by ring
    have hle : (432 + C + 2 * K) * (1 + B) * (a + b + cc) ≤
        A * (1 + B) * (a + b + cc) := by
      apply mul_le_mul_of_nonneg_right _ (by linarith)
      apply mul_le_mul_of_nonneg_right _ hB0
      rw [hAdef]; linarith
    linarith [e1, e2, e3, hsum, hle]
  set T1 : ℂ := (Chebyshev.psi x : ℂ) - perronPsi x (1 + 1 / Real.log x) T with hT1
  set T2 : ℂ := perronPsi x (1 + 1 / Real.log x) T -
    ((x : ℂ) - Z - Real.log (2 * Real.pi) - (1 / 2 : ℂ) * Real.log (1 - x ^ (-2 : ℤ))) with hT2
  set T3 : ℂ := (Real.log (2 * Real.pi) : ℂ) + (1 / 2 : ℂ) * Real.log (1 - x ^ (-2 : ℤ)) with hT3
  have hper1 : ‖T1‖ ≤ 432 * (a + b) := by
    have h1 : 432 * (x * Real.log x ^ 2 / T + Real.log x) = 432 * (a + b) := by
      rw [hadef, hbdef]
    rw [h1] at hper
    simpa [hT1] using hper
  have hcont1 : ‖T2‖ ≤ C * (1 + B) * cc := by
    have h2 : C * (1 + B) * (x * Real.log T ^ 2 / T) = C * (1 + B) * cc := by rw [hccdef]
    rw [h2] at hcontb
    simpa [hT2] using hcontb
  have hcorr1 : ‖T3‖ ≤ K := by simpa [hT3] using hcorrection
  have hgoal : A * (1 + B) * (x * Real.log x ^ 2 / T + Real.log x + x * Real.log T ^ 2 / T)
      = A * (1 + B) * (a + b + cc) := by rw [hadef, hbdef, hccdef]
  rw [heq, hgoal]
  have hstep : ‖T1 + T2 - T3‖ ≤ ‖T1‖ + ‖T2‖ + ‖T3‖ := by
    refine (norm_sub_le _ _).trans ?_
    exact add_le_add (norm_add_le _ _) le_rfl
  exact hstep.trans (by linarith [hper1, hcont1, hcorr1, htotal])

end PrimitivePsiZeroAux508

open LeanLab.DERZ1997.Decomp1529a

private theorem zeta_truncated_explicit_k7q2 :
    ∃ A : ℝ, 0 < A ∧ ∀ {x T B : ℝ}, 2 ≤ x → 5 ≤ T → 0 ≤ B →
      (∀ n : ℕ, (n : ℝ) ≠ x) →
      (∀ σ ∈ Set.Icc (-1 / 2 : ℝ) 2, ∀ y ∈ ({T, -T} : Set ℝ),
        riemannZeta ((σ : ℂ) + y * Complex.I) ≠ 0 ∧
          ‖deriv riemannZeta ((σ : ℂ) + y * Complex.I) /
            riemannZeta ((σ : ℂ) + y * Complex.I)‖ ≤ B * Real.log T ^ 2) →
      ∀ hfin : (zetaZeros T).Finite,
      ‖(Chebyshev.psi x : ℂ) - (x : ℂ) +
          ∑ ρ ∈ hfin.toFinset, (zetaMult ρ : ℂ) * (x : ℂ) ^ ρ / ρ‖ ≤
        A * (1 + B) * (x * Real.log x ^ 2 / T + Real.log x + x * Real.log T ^ 2 / T) :=
  explicit_gen508_k7q2

end K7q2_BlockA


/-! ### Block B k7q2: real-variable contour bound for primitive characters -/
section K7q2_BlockB
open Complex Filter Topology Set MeasureTheory
open LeanLab.PNTPort.ExplicitPsi1
open LeanLab.PNTPort.ExplicitPsi1.CharContour1122
open LeanLab.PNTPort.ExplicitPsi1.CharRect1122
open LeanLab.PNTPort.ExplicitPsi1.CharTrivial1122
open LeanLab.PNTPort.ExplicitPsi1.CharEdges1122

private theorem contour_bound_real_k7q2 : ∃ D : ℝ, 0 ≤ D ∧ ∀ (q : ℕ) [NeZero q]
    (χ : DirichletCharacter ℂ q), χ.IsPrimitive → χ ≠ 1 → ∀ T' K : ℝ, 2 ≤ T' → 0 ≤ K →
      (∀ σ ∈ Icc (-1 / 2 : ℝ) 2, ∀ τ ∈ ({T', -T'} : Set ℝ),
        χ.LFunction (σ + τ * I) ≠ 0 ∧
        ‖deriv χ.LFunction (σ + τ * I) / χ.LFunction (σ + τ * I)‖ ≤ K) →
      ∀ b : ℂ, ((χ.Odd ∧ b = deriv (DirichletCharacter.LFunction χ) 0 /
          DirichletCharacter.LFunction χ 0) ∨
        (χ.Even ∧ Tendsto (fun s => deriv (DirichletCharacter.LFunction χ) s /
          DirichletCharacter.LFunction χ s - 1 / s) (𝓝[≠] 0) (𝓝 b))) →
      ∀ x : ℝ, 2 ≤ x → ∀ Z' : Finset ℂ,
      (∀ ρ : ℂ, ρ ∈ Z' ↔ DirichletCharacter.LFunction χ ρ = 0 ∧
        0 < ρ.re ∧ ρ.re < 1 ∧ |ρ.im| < T') →
      ‖(1 / (2 * Real.pi) : ℂ) * (∫ t in (-T')..T',
          -(deriv (DirichletCharacter.LFunction χ)
              (((1 + 1 / Real.log x : ℝ) : ℂ) + t * I) /
            DirichletCharacter.LFunction χ (((1 + 1 / Real.log x : ℝ) : ℂ) + t * I)) *
          (x : ℂ) ^ (((1 + 1 / Real.log x : ℝ) : ℂ) + t * I) /
            (((1 + 1 / Real.log x : ℝ) : ℂ) + t * I)) +
        (∑ ρ ∈ Z', (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℂ) *
            (x : ℂ) ^ ρ / ρ) + ((if χ.Even then Real.log x else 0 : ℝ) : ℂ) + b -
          ((if χ.Even then -(1 / 2) * Real.log (1 - (x⁻¹) ^ 2)
            else (1 / 2) * (Real.log (1 + x⁻¹) - Real.log (1 - x⁻¹)) : ℝ) : ℂ)‖ ≤
        D * ((K + 1) * x / T' + Real.log ((q : ℝ) * T') / T' + Real.log x) := by
  obtain ⟨A1, hA1, h1⟩ := near_horizontal_bound
  obtain ⟨A2, hA2, h2⟩ := far_horizontal_bound
  obtain ⟨AL, -, hfl⟩ := LeanLab.PNTPort.ExplicitPsi1.CharEdges1122.logDeriv_far_left1122
  refine ⟨2 * A1 + 2 * A2, by positivity, ?_⟩
  intro q _ χ hprim hχ T' K hT' hK hgood b hb x hx Z' hZ'
  have hx2 : (2 : ℝ) ≤ x := hx
  have hx1 : (1 : ℝ) < x := by linarith
  have hx0 : (0 : ℝ) < x := by linarith
  have hlx := half_le_log hx2
  have hT0 : 0 < T' := by linarith
  have hc1 : 1 < 1 + 1 / Real.log x := by
    have : 0 < 1 / Real.log x := by
      have : 0 < Real.log x := by linarith
      positivity
    linarith
  have hc0 : 0 < 1 + 1 / Real.log x := by linarith
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  -- the parity
  obtain ⟨a, ha⟩ : ∃ a : ℕ, (χ.Even ∧ a = 0) ∨ (χ.Odd ∧ a = 1) := by
    rcases χ.even_or_odd with h | h
    · exact ⟨0, Or.inl ⟨h, rfl⟩⟩
    · exact ⟨1, Or.inr ⟨h, rfl⟩⟩
  have hre1 : ∀ z : ℂ, 1 ≤ z.re → DirichletCharacter.LFunction χ z ≠ 0 := fun z h =>
    DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (Or.inl hχ) h
  have hgoodz : ∀ z : ℂ, -1 / 2 ≤ z.re → z.re ≤ 2 → (z.im = T' ∨ z.im = -T') →
      DirichletCharacter.LFunction χ z ≠ 0 := by
    intro z h1 h2 h3
    have hm : z.im ∈ ({T', -T'} : Set ℝ) := by
      rcases h3 with h | h <;> rw [h] <;> simp
    have := (hgood z.re ⟨h1, h2⟩ z.im hm).1
    rwa [Complex.re_add_im] at this
  -- the border of `[-1/2, c] × [-T', T']`
  have hbd : ∀ z ∈ RectangleBorder (⟨-1 / 2, -T'⟩ : ℂ) ⟨1 + 1 / Real.log x, T'⟩,
      DirichletCharacter.LFunction χ z ≠ 0 := by
    intro z hz
    have hzR := (mem_rect (c := 1 + 1 / Real.log x) (T := T') (by linarith) hT0.le).1
      (rectangleBorder_subset_rectangle _ _ hz)
    rcases border_cases hz with h | h | h | h
    · by_cases h1 : 1 ≤ z.re
      · exact hre1 z h1
      · exact hgoodz z hzR.1.1 (by linarith) (Or.inr h)
    · refine (hfl q χ hprim z (by rw [h]) (fun j => ?_)).1
      have hh := Complex.abs_re_le_norm (z + j)
      have e : (z + j).re = -1 / 2 + j := by simp [h]
      rw [e] at hh
      rcases le_or_gt 1 j with hj | hj
      · have : (1 : ℝ) ≤ j := by exact_mod_cast hj
        rw [abs_of_nonneg (by linarith)] at hh; linarith
      · have : (j : ℝ) ≤ 0 := by exact_mod_cast (by omega : j ≤ 0)
        rw [abs_of_neg (by linarith)] at hh; linarith
    · by_cases h1 : 1 ≤ z.re
      · exact hre1 z h1
      · exact hgoodz z hzR.1.1 (by linarith) (Or.inl h)
    · exact hre1 z (by rw [h]; linarith)
  -- the zeros inside
  have hZset : (LeanLab.PNTPort.ExplicitPsi1.CharRect1122.charZeros_rect_finite χ hχ (1 + 1 / Real.log x) T').toFinset.erase 0
      = Z' := by
    ext ρ
    rw [Finset.mem_erase, Set.Finite.mem_toFinset, hZ']
    constructor
    · rintro ⟨hne, hR, hz⟩
      have hR' := (mem_rect (c := 1 + 1 / Real.log x) (T := T') (by linarith) hT0.le).1 hR
      have hz : DirichletCharacter.LFunction χ ρ = 0 := hz
      have hre0 : 0 < ρ.re := by
        by_contra hneg
        push_neg at hneg
        obtain ⟨k, hk⟩ :=
          (LeanLab.PNTPort.ExplicitPsi1.CharTrivial1122.LFunction_eq_zero_iff_of_re_nonpos hprim hχ ha hneg).1 hz
        have hkre := congrArg Complex.re hk
        simp at hkre
        have hlt : ((a + 2 * k : ℕ) : ℝ) < 1 := by push_cast; linarith [hR'.1.1]
        have hnat : a + 2 * k = 0 := by
          have : a + 2 * k < 1 := by exact_mod_cast hlt
          omega
        have ha0 : a = 0 := by omega
        have hk0 : k = 0 := by omega
        subst ha0 hk0
        apply hne
        rw [hk]; simp
      have hre1' : ρ.re < 1 := by
        by_contra h
        push_neg at h
        exact hre1 ρ h hz
      have him : |ρ.im| < T' := by
        have hle : |ρ.im| ≤ T' := abs_le.mpr hR'.2
        rcases lt_or_eq_of_le hle with h | h
        · exact h
        · exfalso
          refine hgoodz ρ (by linarith) (by linarith) ?_ hz
          rcases abs_eq (by linarith : (0 : ℝ) ≤ T') |>.1 h with h' | h'
          · exact Or.inl h'
          · exact Or.inr h'
      exact ⟨hz, hre0, hre1', him⟩
    · rintro ⟨hz, hre0, hre1', him⟩
      refine ⟨fun h => by rw [h] at hre0; simp at hre0, ?_, hz⟩
      rw [mem_rect (c := 1 + 1 / Real.log x) (T := T') (by linarith) hT0.le]
      rw [abs_lt] at him
      exact ⟨⟨by linarith, by linarith⟩, ⟨him.1.le, him.2.le⟩⟩
  -- the residue integral over `[-1/2, c] × [-T', T']`
  have hR1 : RectangleIntegral' (fun s : ℂ => -(deriv (DirichletCharacter.LFunction χ) s /
        DirichletCharacter.LFunction χ s) * (x : ℂ) ^ s / s)
        ⟨-1 / 2, -T'⟩ ⟨1 + 1 / Real.log x, T'⟩ =
      -(((if χ.Even then Real.log x else 0 : ℝ) : ℂ) + b) -
        ∑ ρ ∈ Z', (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℂ) *
          (x : ℂ) ^ ρ / ρ := by
    rcases hb with ⟨ho, rfl⟩ | ⟨he, hlim⟩
    · have h0 := (LeanLab.PNTPort.ExplicitPsi1.CharTrivial1122.residue_zero_odd hprim hχ ho hx0).1
      have hR := LeanLab.PNTPort.ExplicitPsi1.CharRect1122.char_rect_explicit_of_ne_zero χ hχ hx0 hc0 hT0 h0 hbd
      have hZ0 : (LeanLab.PNTPort.ExplicitPsi1.CharRect1122.charZeros_rect_finite χ hχ (1 + 1 / Real.log x) T').toFinset
          = Z' := by
        rw [← hZset, Finset.erase_eq_of_notMem]
        rw [Set.Finite.mem_toFinset]
        exact fun h => h0 h.2
      rw [if_neg (not_even_of_odd' ho), hR, hZ0]
      simp
    · obtain ⟨b0, hb0, hR⟩ :=
        LeanLab.PNTPort.ExplicitPsi1.CharRect1122.char_rect_explicit_even_primitive χ hχ hprim he hx0 hc0 hT0 hbd
      have hbb : b0 = b := tendsto_nhds_unique hb0 hlim
      rw [if_pos he, hR, hZset, hbb]
  -- the trivial zeros
  have hR2 := LeanLab.PNTPort.ExplicitPsi1.CharTrivial1122.tendsto_rect_left_char hprim hχ ha hx1 hT0
  have htr : (if a = 0 then ((-(1 / 2) * Real.log (1 - (x⁻¹) ^ 2) : ℝ) : ℂ)
        else (((1 / 2) * (Real.log (1 + x⁻¹) - Real.log (1 - x⁻¹)) : ℝ) : ℂ)) =
      ((if χ.Even then -(1 / 2) * Real.log (1 - (x⁻¹) ^ 2)
        else (1 / 2) * (Real.log (1 + x⁻¹) - Real.log (1 - x⁻¹)) : ℝ) : ℂ) := by
    rcases ha with ⟨he, rfl⟩ | ⟨ho, rfl⟩
    · rw [if_pos rfl, if_pos he]
    · rw [if_neg one_ne_zero, if_neg (not_even_of_odd' ho)]
  rw [htr] at hR2
  have hleft := LeanLab.PNTPort.ExplicitPsi1.CharTrivial1122.left_edge_tendsto_zero_of_leaf hprim hχ hx1 hT0
  -- the horizontal bounds
  have hK1b := h1 q χ x hx (-T') K (by linarith) hK
    (fun σ hσ => (hgood σ hσ (-T') (by simp)).2)
  have hK1t := h1 q χ x hx T' K (by linarith) hK
    (fun σ hσ => (hgood σ hσ T' (by simp)).2)
  rw [abs_neg, abs_of_pos hT0] at hK1b
  rw [abs_of_pos hT0] at hK1t
  have hK2b := fun Kn : ℕ => h2 q χ hprim x hx (-T') (by rw [abs_neg, abs_of_pos hT0]; exact hT')
    (-2 * (Kn : ℝ) - 1 / 2) (by have := (Nat.cast_nonneg Kn : (0 : ℝ) ≤ Kn); linarith)
  have hK2t := fun Kn : ℕ => h2 q χ hprim x hx T' (by rw [abs_of_pos hT0]; exact hT')
    (-2 * (Kn : ℝ) - 1 / 2) (by have := (Nat.cast_nonneg Kn : (0 : ℝ) ≤ Kn); linarith)
  simp only [abs_neg, abs_of_pos hT0] at hK2b hK2t
  have hcore := contour_core (fun s : ℂ => -(deriv (DirichletCharacter.LFunction χ) s /
        DirichletCharacter.LFunction χ s) * (x : ℂ) ^ s / s)
    (1 + 1 / Real.log x) T' (A1 * ((K + 1) * x / T')) (A2 * (Real.log ((q : ℝ) * T') / T'))
    _ hR2 hleft hK1b hK1t hK2b hK2t
  rw [hR1] at hcore
  have e : ∀ P S zl tr : ℂ, P + S + zl + b - tr = P - (-(zl + b) - S) - tr := by
    intros; ring
  rw [e]
  refine hcore.trans ?_
  have hlq : 0 ≤ Real.log ((q : ℝ) * T') := Real.log_nonneg (by nlinarith)
  have t1 : 0 ≤ (K + 1) * x / T' := by positivity
  have t2 : 0 ≤ Real.log ((q : ℝ) * T') / T' := by positivity
  have t3 : 0 ≤ Real.log x := by linarith
  nlinarith [mul_nonneg hA1 t2, mul_nonneg hA1 t3, mul_nonneg hA2 t1, mul_nonneg hA2 t3]
end K7q2_BlockB


/-! ### Block C k7q2: low zero reciprocal bound for primitive characters -/
section K7q2_BlockC
open Complex Filter Topology Set MeasureTheory

private theorem low_zero_sum_primitive_k7q2
    {B : ℝ} (hB : 0 < B) :
    ∃ K : ℝ, 0 < K ∧ ∀ (N Y : ℝ), Real.exp (Real.exp 1) ≤ N → 2 ≤ Y → Y ≤ N →
      ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ.IsPrimitive → χ ≠ 1 →
      (q : ℝ) ≤ Y →
      (∀ ρ : ℂ, (χ ≠ 1 ∨ ρ ≠ 1) →
        1 - 2 * B * Real.log (Real.log N) / Real.log N ≤ ρ.re →
        ρ.re ≤ 1 → |ρ.im| ≤ Y → DirichletCharacter.LFunction χ ρ ≠ 0) →
      ∀ Z : Finset ℂ,
        (∀ ρ : ℂ, ρ ∈ Z ↔ DirichletCharacter.LFunction χ ρ = 0 ∧
          0 < ρ.re ∧ ρ.re < 1 ∧ |ρ.im| < 1) →
      ‖∑ ρ ∈ Z, (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℂ) / ρ‖ ≤
        K * Real.log N ^ 2 := by
  obtain ⟨c0, c0', hc0, hc0', hreg⟩ := LeanLab.PNTPort.DirichletZF.zero_free_region
  obtain ⟨c1, hc1, hcx⟩ := LeanLab.PNTPort.DirichletZF.zero_free_complex
  obtain ⟨A, hA, hcount⟩ := LeanLab.BhowmikGrimmelt2026.zero_window_count508
  set Cq : ℝ := Real.log (8 * LeanLab.PNTPort.DirichletZF.Z) / Real.log 2 + 1 with hCqdef
  have hCq : 0 < Cq := by
    rw [hCqdef]
    have hZ := LeanLab.PNTPort.DirichletZF.one_le_Z
    have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have h8 : 0 ≤ Real.log (8 * LeanLab.PNTPort.DirichletZF.Z) := by
      apply Real.log_nonneg
      linarith
    positivity
  set m : ℝ := min (min (c0 / Cq) (c1 / Cq)) (2 * B) with hmdef
  have hm : 0 < m := by
    rw [hmdef]
    exact lt_min (lt_min (div_pos hc0 hCq) (div_pos hc1 hCq)) (by positivity)
  have hm_le_c0 : m ≤ c0 / Cq := le_trans (min_le_left _ _) (min_le_left _ _)
  have hm_le_c1 : m ≤ c1 / Cq := le_trans (min_le_left _ _) (min_le_right _ _)
  have hm_le_2B : m ≤ 2 * B := min_le_right _ _
  refine ⟨(2 * A + 1) / m, div_pos (by linarith) hm, ?_⟩
  intro N Y hN hY hYN q hq χ hprim hχ hqY hgood Z hZ
  have hExp1 : (1 : ℝ) ≤ Real.exp 1 := Real.one_le_exp_iff.mpr (by norm_num)
  have hNge : Real.exp 1 ≤ N := le_trans (Real.exp_le_exp.mpr hExp1) hN
  have hN2 : (2 : ℝ) ≤ N := by nlinarith [Real.exp_one_gt_d9]
  have hlogN_pos : (0 : ℝ) < Real.log N := by
    have hpos : 0 < N := by linarith
    exact Real.log_pos (by nlinarith [Real.exp_one_gt_d9])
  have hlog_ge : Real.exp 1 ≤ Real.log N := (Real.le_log_iff_exp_le (by linarith)).mpr hN
  have hloglog1 : (1 : ℝ) ≤ Real.log (Real.log N) := by
    have := (Real.le_log_iff_exp_le hlogN_pos).mpr hlog_ge
    simpa using this
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have hqN : (q : ℝ) ≤ N := le_trans hqY hYN
  have hlog2N_le : Real.log 2 ≤ Real.log N :=
    Real.log_le_log (by norm_num) hN2
  have hCq_bound : ∀ t : ℝ, |t| ≤ 1 →
      Real.log (LeanLab.PNTPort.DirichletZF.Bt q t) ≤ Cq * Real.log N := by
    intro t ht
    have hBt := LeanLab.PNTPort.DirichletZF.one_lt_Bt (N := q) t
    have hZ := LeanLab.PNTPort.DirichletZF.one_le_Z
    have hZpos := LeanLab.PNTPort.DirichletZF.Z_pos
    have hle : LeanLab.PNTPort.DirichletZF.Bt q t ≤ 8 * N * LeanLab.PNTPort.DirichletZF.Z := by
      unfold LeanLab.PNTPort.DirichletZF.Bt
      have hprod : 2 * (q : ℝ) * (|t| + 3) * LeanLab.PNTPort.DirichletZF.Z ≤
          2 * N * 4 * LeanLab.PNTPort.DirichletZF.Z := by
        apply mul_le_mul_of_nonneg_right _ hZpos.le
        have h1 : |t| + 3 ≤ (4 : ℝ) := by linarith
        have h2 : (q : ℝ) ≤ N := hqN
        have hq0 : 0 ≤ (q : ℝ) := by linarith
        have hs1 : 2 * (q : ℝ) * (|t| + 3) ≤ 2 * (q : ℝ) * 4 :=
          mul_le_mul_of_nonneg_left h1 (by linarith)
        have hs2 : 2 * (q : ℝ) * 4 ≤ 2 * N * 4 :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 (by norm_num)) (by norm_num)
        exact le_trans hs1 hs2
      calc 2 * (q : ℝ) * (|t| + 3) * LeanLab.PNTPort.DirichletZF.Z ≤
            2 * N * 4 * LeanLab.PNTPort.DirichletZF.Z := hprod
        _ = 8 * N * LeanLab.PNTPort.DirichletZF.Z := by ring
    have hlog_le := Real.log_le_log (by linarith) hle
    have hlog8 : 0 ≤ Real.log (8 * LeanLab.PNTPort.DirichletZF.Z) := by
      apply Real.log_nonneg
      linarith
    have hlogm : Real.log (8 * N * LeanLab.PNTPort.DirichletZF.Z) =
        Real.log (8 * LeanLab.PNTPort.DirichletZF.Z) + Real.log N := by
      rw [show 8 * N * LeanLab.PNTPort.DirichletZF.Z =
        (8 * LeanLab.PNTPort.DirichletZF.Z) * N by ring,
        Real.log_mul (mul_ne_zero (by norm_num) hZpos.ne') (ne_of_gt (by linarith : (0 : ℝ) < N))]
    have hlog2pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hfirst : Real.log (8 * LeanLab.PNTPort.DirichletZF.Z) ≤
        (Real.log (8 * LeanLab.PNTPort.DirichletZF.Z) / Real.log 2) * Real.log N := by
      calc Real.log (8 * LeanLab.PNTPort.DirichletZF.Z)
          = (Real.log (8 * LeanLab.PNTPort.DirichletZF.Z) / Real.log 2) * Real.log 2 := by
            field_simp
        _ ≤ (Real.log (8 * LeanLab.PNTPort.DirichletZF.Z) / Real.log 2) * Real.log N :=
            mul_le_mul_of_nonneg_left hlog2N_le (div_nonneg hlog8 hlog2pos.le)
    calc Real.log (LeanLab.PNTPort.DirichletZF.Bt q t) ≤
          Real.log (8 * N * LeanLab.PNTPort.DirichletZF.Z) := hlog_le
      _ = Real.log (8 * LeanLab.PNTPort.DirichletZF.Z) + Real.log N := hlogm
      _ ≤ (Real.log (8 * LeanLab.PNTPort.DirichletZF.Z) / Real.log 2) * Real.log N +
            Real.log N := by linarith
      _ = Cq * Real.log N := by rw [hCqdef]; ring
  have hlow : ∀ ρ ∈ Z, m / Real.log N ≤ ρ.re := by
    intro ρ hρ
    obtain ⟨hLzero, hre0, hre1, him⟩ := (hZ ρ).mp hρ
    have him_le1 : |ρ.im| ≤ 1 := le_of_lt him
    have href := LeanLab.BhowmikGrimmelt2026.primitive_zero_reflection541 χ hprim hLzero hre0 hre1
    by_cases hsq : χ ^ 2 = 1
    · have hinv_eq : χ⁻¹ = χ :=
        inv_eq_of_mul_eq_one_right (by rw [← sq]; exact hsq)
      have hrefχ : DirichletCharacter.LFunction χ (1 - ρ) = 0 := by
        simpa [hinv_eq] using href
      rcases (hreg q χ hχ).1 (1 - ρ) hrefχ with hle | hbox
      · have hre_eq : (1 - ρ).re = 1 - ρ.re := by simp
        have him_eq : (1 - ρ).im = -ρ.im := by simp
        rw [hre_eq, him_eq] at hle
        have hlogb := hCq_bound (-ρ.im) (by simpa using him_le1)
        have hlogpos : 0 < Real.log (LeanLab.PNTPort.DirichletZF.Bt q (-ρ.im)) := by
          have h1 := LeanLab.PNTPort.DirichletZF.one_le_log_Bt (N := q) (-ρ.im)
          linarith
        have hCqlogpos : 0 < Cq * Real.log N := mul_pos hCq hlogN_pos
        have hcdiv : c0 / (Cq * Real.log N) ≤
            c0 / Real.log (LeanLab.PNTPort.DirichletZF.Bt q (-ρ.im)) :=
          div_le_div_of_nonneg_left hc0.le hlogpos hlogb
        have hmdiv : m / Real.log N ≤ c0 / (Cq * Real.log N) := by
          have := div_le_div_of_nonneg_right hm_le_c0 hlogN_pos.le
          have he : c0 / Cq / Real.log N = c0 / (Cq * Real.log N) := by field_simp
          linarith
        linarith
      · by_contra hlt
        have hlt' : ρ.re < m / Real.log N := lt_of_not_ge hlt
        have hratio : m / Real.log N ≤ (2 * B) / Real.log N :=
          div_le_div_of_nonneg_right hm_le_2B hlogN_pos.le
        have hdelta_ge : (2 * B) / Real.log N ≤
            2 * B * Real.log (Real.log N) / Real.log N := by
          have h2B : 0 ≤ 2 * B := by positivity
          have hnum : 2 * B ≤ 2 * B * Real.log (Real.log N) := by
            have := mul_le_mul_of_nonneg_left hloglog1 h2B
            simpa using this
          exact div_le_div_of_nonneg_right hnum hlogN_pos.le
        have hre_delta : ρ.re ≤ 2 * B * Real.log (Real.log N) / Real.log N := by
          linarith
        have hRe_ge : 1 - 2 * B * Real.log (Real.log N) / Real.log N ≤ (1 - ρ).re := by
          simp only [Complex.sub_re, Complex.one_re]
          linarith
        have hle_one : (1 - ρ).re ≤ 1 := by
          simp only [Complex.sub_re, Complex.one_re]
          linarith
        have hIm_le : |(1 - ρ).im| ≤ Y := by
          have : (1 - ρ).im = -ρ.im := by simp
          rw [this, abs_neg]
          linarith
        have hnotzero := hgood (1 - ρ) (Or.inl hχ) hRe_ge hle_one hIm_le
        exact hnotzero hrefχ
    · have hχ2inv : (χ⁻¹) ^ 2 ≠ 1 := by
        intro h
        apply hsq
        have h' : (χ ^ 2)⁻¹ = 1 := by
          simpa [inv_pow] using h
        have h2 := congrArg (fun ψ : DirichletCharacter ℂ q => ψ⁻¹) h'
        simpa using h2
      have hle := hcx q χ⁻¹ hχ2inv (1 - ρ) href
      have hre_eq : (1 - ρ).re = 1 - ρ.re := by simp
      have him_eq : (1 - ρ).im = -ρ.im := by simp
      rw [hre_eq, him_eq] at hle
      have hlogb := hCq_bound (-ρ.im) (by simpa using him_le1)
      have hlogpos : 0 < Real.log (LeanLab.PNTPort.DirichletZF.Bt q (-ρ.im)) := by
        have h1 := LeanLab.PNTPort.DirichletZF.one_le_log_Bt (N := q) (-ρ.im)
        linarith
      have hcdiv : c1 / (Cq * Real.log N) ≤
          c1 / Real.log (LeanLab.PNTPort.DirichletZF.Bt q (-ρ.im)) :=
        div_le_div_of_nonneg_left hc1.le hlogpos hlogb
      have hmdiv : m / Real.log N ≤ c1 / (Cq * Real.log N) := by
        have := div_le_div_of_nonneg_right hm_le_c1 hlogN_pos.le
        have he : c1 / Cq / Real.log N = c1 / (Cq * Real.log N) := by field_simp
        linarith
      linarith
  have hrecip : ∀ ρ ∈ Z, 1 / ‖ρ‖ ≤ Real.log N / m := by
    intro ρ hρ
    have hre := hlow ρ hρ
    have hnorm : m / Real.log N ≤ ‖ρ‖ := by
      have h1 : ρ.re ≤ |ρ.re| := le_abs_self _
      have h2 : |ρ.re| ≤ ‖ρ‖ := Complex.abs_re_le_norm ρ
      linarith
    have hpos1 : 0 < m / Real.log N := by positivity
    calc 1 / ‖ρ‖ ≤ 1 / (m / Real.log N) := one_div_le_one_div_of_le hpos1 hnorm
      _ = Real.log N / m := by field_simp
  have hsumZ : ∑ ρ ∈ Z, (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℝ) ≤
      A * Real.log (2 * (q : ℝ)) := by
    have hc := hcount q χ 0 Z (by
      intro ρ hρ
      obtain ⟨h1, h2, h3, h4⟩ := (hZ ρ).mp hρ
      refine ⟨h1, h2, h3, ?_⟩
      simpa using h4.le)
    simpa [LeanLab.BhowmikGrimmelt2026.mult, mul_comm] using hc
  have hlog2q : Real.log (2 * (q : ℝ)) ≤ 2 * Real.log N := by
    have h2qpos : 0 < 2 * (q : ℝ) := by positivity
    calc Real.log (2 * (q : ℝ)) ≤ Real.log (2 * N) :=
          Real.log_le_log h2qpos (by nlinarith [hqN])
      _ = Real.log 2 + Real.log N := Real.log_mul (by norm_num) (by linarith)
      _ ≤ Real.log N + Real.log N := by linarith [hlog2N_le]
      _ = 2 * Real.log N := by ring
  calc ‖∑ ρ ∈ Z, (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℂ) / ρ‖
      ≤ ∑ ρ ∈ Z, ‖(analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℂ) / ρ‖ :=
        norm_sum_le _ _
    _ = ∑ ρ ∈ Z, (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℝ) / ‖ρ‖ := by
        apply Finset.sum_congr rfl
        intro ρ hρ
        rw [norm_div, Complex.norm_natCast]
    _ = ∑ ρ ∈ Z, (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℝ) * (1 / ‖ρ‖) := by
        apply Finset.sum_congr rfl
        intro ρ hρ
        ring
    _ ≤ ∑ ρ ∈ Z, (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℝ) *
          (Real.log N / m) := by
        apply Finset.sum_le_sum
        intro ρ hρ
        exact mul_le_mul_of_nonneg_left (hrecip ρ hρ) (Nat.cast_nonneg _)
    _ = (∑ ρ ∈ Z, (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℝ)) *
          (Real.log N / m) := by rw [Finset.sum_mul]
    _ ≤ (A * Real.log (2 * (q : ℝ))) * (Real.log N / m) :=
        mul_le_mul_of_nonneg_right hsumZ (div_pos hlogN_pos hm).le
    _ ≤ (A * (2 * Real.log N)) * (Real.log N / m) := by
        apply mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlog2q hA)
          (div_pos hlogN_pos hm).le
    _ = (2 * A / m) * Real.log N ^ 2 := by
        ring
    _ ≤ ((2 * A + 1) / m) * Real.log N ^ 2 := by
        apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
        exact div_le_div_of_nonneg_right (by linarith) hm.le

end K7q2_BlockC


/-! ### Block D k7q2: band zero mass bound -/
section K7q2_BlockD0
open Complex Filter Topology Set MeasureTheory

private lemma abs_sub_floor_step_k7q2 (z : ℝ) :
    |z - (if 0 ≤ z then (Int.floor |z| : ℝ) else -(Int.floor |z| : ℝ))| ≤ 1 := by
  by_cases hz : 0 ≤ z
  · rw [if_pos hz]
    have hf1 : (Int.floor |z| : ℝ) ≤ z := by
      calc (Int.floor |z| : ℝ) ≤ |z| := Int.floor_le |z|
        _ = z := abs_of_nonneg hz
    have hf2 : z < (Int.floor |z| : ℝ) + 1 := by
      calc z = |z| := (abs_of_nonneg hz).symm
        _ < (Int.floor |z| : ℝ) + 1 := Int.lt_floor_add_one |z|
    rw [abs_of_nonneg (by linarith : 0 ≤ z - (Int.floor |z| : ℝ))]
    linarith
  · have hz' : z < 0 := lt_of_not_ge hz
    rw [if_neg hz]
    have hf1 : (Int.floor |z| : ℝ) ≤ -z := by
      calc (Int.floor |z| : ℝ) ≤ |z| := Int.floor_le |z|
        _ = -z := abs_of_neg hz'
    have hf2 : -z < (Int.floor |z| : ℝ) + 1 := by
      calc -z = |z| := (abs_of_neg hz').symm
        _ < (Int.floor |z| : ℝ) + 1 := Int.lt_floor_add_one |z|
    have hneg : z + (Int.floor |z| : ℝ) ≤ 0 := by linarith
    rw [show z - (-(Int.floor |z| : ℝ)) = z + (Int.floor |z| : ℝ) by ring]
    rw [abs_of_nonpos hneg]
    linarith

private theorem character_band_mass_k7q2 :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q)
      (Y : ℝ) (S : Finset ℂ), 2 ≤ Y →
      (∀ ρ ∈ S, DirichletCharacter.LFunction χ ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧
        Y < |ρ.im| ∧ |ρ.im| ≤ Y + 4) →
      ∑ ρ ∈ S, (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℝ) ≤
        A * Real.log (2 * (q : ℝ) * (Y + 8)) := by
  obtain ⟨A0, hA0, hcount⟩ := LeanLab.BhowmikGrimmelt2026.zero_window_count508
  refine ⟨10 * A0, by positivity, ?_⟩
  intro q hq χ Y S hY hS
  classical
  have hqpos : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  let base : ℤ := Int.floor Y
  let T : Finset ℤ := (Finset.Icc base (base + 4)) ∪
      (Finset.Icc (-(base + 4)) (-base))
  let cen : ℂ → ℤ := fun ρ =>
    if 0 ≤ ρ.im then Int.floor |ρ.im| else -(Int.floor |ρ.im|)
  have hbase_nonneg : (0 : ℤ) ≤ base := by
    apply Int.le_floor.mpr
    norm_num
    linarith
  have hfloor_add : Int.floor (Y + 4) = base + 4 := by
    have h := Int.floor_add_intCast Y (4 : ℤ)
    simpa [base] using h
  have hmaps : ∀ ρ ∈ S, cen ρ ∈ T := by
    intro ρ hρ
    obtain ⟨-, -, -, hlo, hhi⟩ := hS ρ hρ
    have hYpos : (0 : ℝ) < Y := by linarith
    have hle1 : base ≤ Int.floor |ρ.im| := by
      apply Int.le_floor.mpr
      exact le_trans (Int.floor_le Y) (le_of_lt hlo)
    have hle2 : Int.floor |ρ.im| ≤ base + 4 := by
      rw [← hfloor_add]
      exact Int.floor_le_floor hhi
    by_cases hsign : 0 ≤ ρ.im
    · have hcen : cen ρ = Int.floor |ρ.im| := by simp [cen, hsign]
      rw [hcen]
      exact Finset.mem_union_left _ (Finset.mem_Icc.mpr ⟨hle1, hle2⟩)
    · have hsign' : ¬ (0 : ℝ) ≤ ρ.im := hsign
      have hcen : cen ρ = -(Int.floor |ρ.im|) := by simp [cen, hsign']
      rw [hcen]
      apply Finset.mem_union_right
      apply Finset.mem_Icc.mpr
      constructor <;> linarith
  have hTcard : (T.card : ℝ) ≤ 10 := by
    have h1 : (Finset.Icc base (base + 4)).card = 5 := by
      rw [Int.card_Icc]
      have : (base + 4 + 1 - base) = (5 : ℤ) := by ring
      rw [this]
      norm_num
    have h2 : (Finset.Icc (-(base + 4)) (-base)).card = 5 := by
      rw [Int.card_Icc]
      have : (-base + 1 - -(base + 4)) = (5 : ℤ) := by ring
      rw [this]
      norm_num
    have hu := Finset.card_union_le (Finset.Icc base (base + 4))
      (Finset.Icc (-(base + 4)) (-base))
    have hle : T.card ≤ 10 := by
      calc T.card ≤ (Finset.Icc base (base + 4)).card +
            (Finset.Icc (-(base + 4)) (-base)).card := hu
        _ = 10 := by rw [h1, h2]
    exact_mod_cast hle
  have hkabs : ∀ k ∈ T, |(k : ℝ)| ≤ Y + 4 := by
    intro k hk
    have hbaseY : (base : ℝ) ≤ Y := Int.floor_le Y
    have hbase0r : (0 : ℝ) ≤ (base : ℝ) := by exact_mod_cast hbase_nonneg
    rcases Finset.mem_union.mp hk with hk1 | hk2
    · rw [Finset.mem_Icc] at hk1
      have hk0 : (0 : ℝ) ≤ (k : ℝ) := by
        have : (0 : ℤ) ≤ k := le_trans hbase_nonneg hk1.1
        exact_mod_cast this
      rw [abs_of_nonneg hk0]
      have hku : (k : ℝ) ≤ (base : ℝ) + 4 := by exact_mod_cast hk1.2
      linarith
    · rw [Finset.mem_Icc] at hk2
      have hk0 : (k : ℝ) ≤ 0 := by
        have : k ≤ (0 : ℤ) := le_trans hk2.2 (neg_nonpos.mpr hbase_nonneg)
        exact_mod_cast this
      rw [abs_of_nonpos hk0]
      have hkl : -(k : ℝ) ≤ (base : ℝ) + 4 := by
        have hzi : -(k : ℤ) ≤ base + 4 := by linarith [hk2.1]
        have h' : (-(k : ℤ) : ℝ) ≤ ((base + 4 : ℤ) : ℝ) := by exact_mod_cast hzi
        push_cast at h'
        linarith
      linarith
  have hfiber : ∀ k ∈ T,
      ∑ ρ ∈ S.filter (fun ρ => cen ρ = k),
        (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℝ) ≤
        A0 * Real.log ((q : ℝ) * (|(k : ℝ)| + 2)) := by
    intro k hk
    have hmem : ∀ ρ ∈ S.filter (fun ρ => cen ρ = k),
        DirichletCharacter.LFunction χ ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧
          |ρ.im - (k : ℝ)| ≤ 1 := by
      intro ρ hρ
      obtain ⟨hρS, hcen⟩ := Finset.mem_filter.mp hρ
      obtain ⟨hz, h0, h1, hlo, hhi⟩ := hS ρ hρS
      refine ⟨hz, h0, h1, ?_⟩
      have hstep := abs_sub_floor_step_k7q2 ρ.im
      have hreal : ((cen ρ : ℤ) : ℝ) =
          if 0 ≤ ρ.im then (Int.floor |ρ.im| : ℝ) else -(Int.floor |ρ.im| : ℝ) := by
        dsimp [cen]
        split_ifs <;> simp
      rw [hcen] at hreal
      rw [← hreal] at hstep
      exact hstep
    have hc := hcount q χ (k : ℝ) (S.filter (fun ρ => cen ρ = k)) hmem
    simpa [LeanLab.BhowmikGrimmelt2026.mult] using hc
  have hsum : ∑ ρ ∈ S, (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℝ) =
      ∑ k ∈ T, ∑ ρ ∈ S.filter (fun ρ => cen ρ = k),
        (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℝ) :=
    (Finset.sum_fiberwise_of_maps_to hmaps _).symm
  rw [hsum]
  calc ∑ k ∈ T, ∑ ρ ∈ S.filter (fun ρ => cen ρ = k),
        (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℝ)
      ≤ ∑ k ∈ T, A0 * Real.log ((q : ℝ) * (|(k : ℝ)| + 2)) :=
        Finset.sum_le_sum hfiber
    _ ≤ ∑ k ∈ T, A0 * Real.log (2 * (q : ℝ) * (Y + 8)) := by
        apply Finset.sum_le_sum
        intro k hk
        apply mul_le_mul_of_nonneg_left _ hA0
        have hqpos : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
        apply Real.log_le_log (mul_pos hqpos (by linarith [abs_nonneg (k : ℝ)]))
        have hkab := hkabs k hk
        have h1 : |(k : ℝ)| + 2 ≤ Y + 6 := by linarith
        calc (q : ℝ) * (|(k : ℝ)| + 2) ≤ (q : ℝ) * (Y + 6) :=
              mul_le_mul_of_nonneg_left h1 (by positivity)
          _ ≤ (q : ℝ) * (2 * (Y + 8)) :=
              mul_le_mul_of_nonneg_left (by linarith) (by positivity)
          _ = 2 * (q : ℝ) * (Y + 8) := by ring
    _ = (T.card : ℝ) * (A0 * Real.log (2 * (q : ℝ) * (Y + 8))) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ 10 * (A0 * Real.log (2 * (q : ℝ) * (Y + 8))) := by
        have harg1 : (1 : ℝ) ≤ 2 * (q : ℝ) * (Y + 8) := by
          have hq1' : (1 : ℝ) ≤ q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
          have hY8 : (1 : ℝ) ≤ Y + 8 := by linarith
          have hm := one_le_mul_of_one_le_of_one_le hq1' hY8
          linarith
        have hlogpos : 0 ≤ Real.log (2 * (q : ℝ) * (Y + 8)) := Real.log_nonneg harg1
        exact mul_le_mul_of_nonneg_right hTcard (mul_nonneg hA0 hlogpos)
    _ = (10 * A0) * Real.log (2 * (q : ℝ) * (Y + 8)) := by ring

end K7q2_BlockD0


/-! ### Block D k7q2: primitive nonprincipal explicit formula for real noninteger x -/
section K7q2_BlockD1
open Complex Filter Topology Set MeasureTheory
open LeanLab.PNTPort.ExplicitPsi1

set_option maxHeartbeats 4000000 in
private theorem primitive_nonint_k7q2
    {B : ℝ} (hB : 0 < B) :
    ∃ C N0 : ℝ, 0 < C ∧
      ∀ N Y : ℝ, N0 ≤ N → 2 ≤ Y → Y ≤ N →
      ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
        χ.IsPrimitive → χ ≠ 1 → (q : ℝ) ≤ Y →
        (∀ ρ : ℂ, (χ ≠ 1 ∨ ρ ≠ 1) →
          1 - 2 * B * Real.log (Real.log N) / Real.log N ≤ ρ.re →
          ρ.re ≤ 1 → |ρ.im| ≤ Y → DirichletCharacter.LFunction χ ρ ≠ 0) →
        ∀ z : ℝ, 4 ≤ z → z ≤ 2 * Y + 1 → (∀ n : ℕ, (n : ℝ) ≠ z) →
        ∃ F : Finset ℂ,
          (∀ ρ : ℂ, ρ ∈ F ↔ DirichletCharacter.LFunction χ ρ = 0 ∧
            0 < ρ.re ∧ ρ.re < 1 ∧ |ρ.im| ≤ Y) ∧
          ‖(∑ n ∈ Icc 1 ⌊z⌋₊, (Λ n : ℂ) * χ n) +
             ∑ ρ ∈ F, (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℂ) *
               (z : ℂ) ^ ρ / ρ‖ ≤ C * Real.log N ^ 2 := by
  obtain ⟨D, hD, hcontour⟩ := contour_bound_real_k7q2
  obtain ⟨CG, hCG, hgood⟩ := LeanLab.PNTPort.ExplicitPsi1.char_good_height_pm1122
  obtain ⟨Cb, hCb, hbreg⟩ := LeanLab.PNTPort.ExplicitPsi1.CharBRegroup1122.b_regroup
  obtain ⟨Aband, hAband, hband⟩ := character_band_mass_k7q2
  obtain ⟨Klow, hKlow, hlowprop⟩ := low_zero_sum_primitive_k7q2 hB
  let C : ℝ := 10000 + 100 * D * CG + 100 * D + 100 * Klow + 100 * Cb + 100 * Aband
  have hCpos : 0 < C := by
    dsimp [C]
    positivity
  refine ⟨C, max (Real.exp (Real.exp 1)) 10, hCpos, ?_⟩
  intro N Y hN hY hYN q hq χ hprim hχ hqY hgoodχ z hz4 hzle hzn
  have hNlow : Real.exp (Real.exp 1) ≤ N := le_trans (le_max_left _ _) hN
  have hN10 : (10 : ℝ) ≤ N := le_trans (le_max_right _ _) hN
  have hNpos : (0 : ℝ) < N := by linarith
  have hN2 : (2 : ℝ) ≤ N := by linarith
  have hN5 : (5 : ℝ) ≤ N := by linarith
  have hN8 : (8 : ℝ) ≤ N := by linarith
  have hlogN1 : (1 : ℝ) ≤ Real.log N := by
    have hlog_ge : Real.exp 1 ≤ Real.log N :=
      (Real.le_log_iff_exp_le hNpos).mpr hNlow
    have hExp1 : (1 : ℝ) ≤ Real.exp 1 := Real.one_le_exp_iff.mpr (by norm_num)
    linarith [hNlow]
  have hlogN_pos : (0 : ℝ) < Real.log N := by linarith
  have hlogN_sq_log : Real.log N ≤ Real.log N ^ 2 := by
    have h := mul_le_mul_of_nonneg_left hlogN1 hlogN_pos.le
    simpa [sq] using h
  have hlog2N_le : Real.log 2 ≤ Real.log N := Real.log_le_log (by norm_num) hN2
  have hlog3N_le : Real.log 3 ≤ Real.log N := Real.log_le_log (by norm_num) (by linarith)
  have hlogN2 : Real.log N ^ 2 = Real.log N * Real.log N := sq _
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have hqpos : (0 : ℝ) < q := by linarith
  have hqN : (q : ℝ) ≤ N := le_trans hqY hYN
  have hz2 : (2 : ℝ) ≤ z := by linarith
  have hzpos : (0 : ℝ) < z := by linarith
  -- the good height
  let T0 : ℝ := max Y 5
  have hT05 : 5 ≤ T0 := le_max_right _ _
  have hYT0 : Y ≤ T0 := le_max_left _ _
  have hT0N : T0 ≤ N := max_le hYN (by linarith)
  obtain ⟨U, hU, hUgood⟩ := hgood q χ hprim T0 hT05
  have hTU : T0 ≤ U := hU.1
  have hYU : Y ≤ U := le_trans hYT0 hTU
  have hU2 : 2 ≤ U := by linarith
  have hU5 : 5 ≤ U := by linarith
  have hUY4 : U ≤ Y + 4 := by
    have hT0le : T0 ≤ Y + 3 := max_le (by linarith) (by linarith)
    linarith [hU.2]
  have hUN : U ≤ N + 1 := by linarith [hTU, hT0N, hU.2]
  let K : ℝ := CG * Real.log ((q : ℝ) * T0) ^ 2
  have hK0 : 0 ≤ K := by dsimp [K]; positivity
  have hgK : ∀ σ ∈ Icc (-1 / 2 : ℝ) 2, ∀ τ ∈ ({U, -U} : Set ℝ),
      DirichletCharacter.LFunction χ ((σ : ℂ) + τ * I) ≠ 0 ∧
        ‖deriv (DirichletCharacter.LFunction χ) ((σ : ℂ) + τ * I) /
          DirichletCharacter.LFunction χ ((σ : ℂ) + τ * I)‖ ≤ K := by
    intro σ hσ τ hτ
    exact hUgood σ hσ τ hτ
  -- zero sets
  obtain ⟨ZU, hZUchar⟩ := LeanLab.BhowmikGrimmelt2026.character_zero_finset504 χ U
  have hZU_lt : ∀ ρ : ℂ, ρ ∈ ZU ↔
      DirichletCharacter.LFunction χ ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧ |ρ.im| < U := by
    intro ρ
    rw [hZUchar ρ]
    constructor
    · rintro ⟨hz, h0, h1, him⟩
      refine ⟨hz, h0, h1, ?_⟩
      by_contra hge
      have hEq : |ρ.im| = U := le_antisymm him (le_of_not_gt hge)
      have hposU : 0 ≤ U := by linarith
      rcases (abs_eq hposU).mp hEq with himU | himU
      · have hne := (hgK ρ.re ⟨by linarith, by linarith⟩ U (by simp)).1
        apply hne
        have heq : ρ = (ρ.re : ℂ) + (U : ℂ) * I := by
          apply Complex.ext <;> simp [himU]
        rw [← heq]
        exact hz
      · have hne := (hgK ρ.re ⟨by linarith, by linarith⟩ (-U) (by simp)).1
        apply hne
        have heq : ρ = (ρ.re : ℂ) + ((-U : ℝ) : ℂ) * I := by
          apply Complex.ext <;> simp [himU]
        rw [← heq]
        exact hz
    · rintro ⟨hz, h0, h1, him⟩
      exact ⟨hz, h0, h1, le_of_lt him⟩
  let Zlow : Finset ℂ := ZU.filter (fun ρ => |ρ.im| < 1)
  have hZlow : ∀ ρ : ℂ, ρ ∈ Zlow ↔
      DirichletCharacter.LFunction χ ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧ |ρ.im| < 1 := by
    intro ρ
    constructor
    · intro hρ
      obtain ⟨hZU, hlt⟩ := Finset.mem_filter.mp hρ
      obtain ⟨hz, h0, h1, _⟩ := (hZU_lt ρ).mp hZU
      exact ⟨hz, h0, h1, hlt⟩
    · rintro ⟨hz, h0, h1, hlt⟩
      apply Finset.mem_filter.mpr
      refine ⟨(hZU_lt ρ).mpr ⟨hz, h0, h1, ?_⟩, hlt⟩
      linarith
  -- the constant b
  obtain ⟨b, hbIsB⟩ :=
    LeanLab.PNTPort.ExplicitPsi1.CharHalfAssembly1122.exists_isB (q := q) (χ := χ) hprim hχ
  have hb_raw : ((χ.Odd ∧ b = deriv (DirichletCharacter.LFunction χ) 0 /
        DirichletCharacter.LFunction χ 0) ∨
      (χ.Even ∧ Tendsto (fun s => deriv (DirichletCharacter.LFunction χ) s /
        DirichletCharacter.LFunction χ s - 1 / s) (𝓝[≠] 0) (𝓝 b))) := by
    simpa only [LeanLab.PNTPort.ExplicitPsi1.CharHalfAssembly1122.IsB] using hbIsB
  have hbreg_i := hbreg q χ hprim hχ b hb_raw Zlow hZlow
  have hlow_i := hlowprop N Y hNlow hY hYN q χ hprim hχ hqY hgoodχ Zlow hZlow
  have hb_bound : ‖b‖ ≤ (Cb + Klow) * Real.log N ^ 2 := by
    have hlowN : 0 ≤ Klow * Real.log N ^ 2 := mul_nonneg hKlow.le (sq_nonneg _)
    have hlogq_le : Real.log (q : ℝ) ≤ Real.log N := by
      apply Real.log_le_log hqpos hqN
    have hCbq : Cb * Real.log (q : ℝ) ≤ Cb * Real.log N :=
      mul_le_mul_of_nonneg_left hlogq_le hCb
    have hCbN : Cb * Real.log N ≤ Cb * Real.log N ^ 2 :=
      mul_le_mul_of_nonneg_left hlogN_sq_log hCb
    calc ‖b‖ = ‖(b + ∑ ρ ∈ Zlow,
            (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℂ) / ρ) -
            ∑ ρ ∈ Zlow,
              (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℂ) / ρ‖ := by
          congr 1; ring
      _ ≤ ‖b + ∑ ρ ∈ Zlow,
            (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℂ) / ρ‖ +
          ‖∑ ρ ∈ Zlow,
            (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℂ) / ρ‖ :=
          norm_sub_le _ _
      _ ≤ Cb * Real.log (q : ℝ) + Klow * Real.log N ^ 2 := add_le_add hbreg_i hlow_i
      _ ≤ Cb * Real.log N ^ 2 + Klow * Real.log N ^ 2 := by linarith
      _ = (Cb + Klow) * Real.log N ^ 2 := by ring
  -- the contour bound
  have hcont := hcontour q χ hprim hχ U K hU2 hK0 hgK b hb_raw z hz2 ZU hZU_lt
  -- the Perron error
  have hper := LeanLab.DERZ1997.Decomp1529b.character_perron_error623
    (q := q) χ (x := z) (T := U) hz2 hU2 hzn
  -- the target sum is psiChi
  have hpsi_eq : (∑ n ∈ Icc 1 ⌊z⌋₊, (Λ n : ℂ) * χ n) =
      LeanLab.DERZ1997.Decomp1529b.psiChi χ z := by
    unfold LeanLab.DERZ1997.Decomp1529b.psiChi
    rw [show Finset.Icc 1 ⌊z⌋₊ = Finset.Ioc 0 ⌊z⌋₊ by
      ext n; simp; omega]
    apply Finset.sum_congr rfl
    intro n hn
    ring
  -- build F
  obtain ⟨FY, hFYchar⟩ := LeanLab.BhowmikGrimmelt2026.character_zero_finset504 χ Y
  have hFY : ∀ ρ : ℂ, ρ ∈ FY ↔
      DirichletCharacter.LFunction χ ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧ |ρ.im| ≤ Y := hFYchar
  have hnoU : ∀ ρ : ℂ, DirichletCharacter.LFunction χ ρ = 0 → 0 < ρ.re → ρ.re < 1 →
      |ρ.im| = U → False := by
    intro ρ hz h0 h1 hEq
    have hposU : 0 ≤ U := by linarith
    rcases (abs_eq hposU).mp hEq with himU | himU
    · have hne := (hgK ρ.re ⟨by linarith, by linarith⟩ U (by simp)).1
      apply hne
      have heq : ρ = (ρ.re : ℂ) + (U : ℂ) * I := by
        apply Complex.ext <;> simp [himU]
      rw [← heq]; exact hz
    · have hne := (hgK ρ.re ⟨by linarith, by linarith⟩ (-U) (by simp)).1
      apply hne
      have heq : ρ = (ρ.re : ℂ) + ((-U : ℝ) : ℂ) * I := by
        apply Complex.ext <;> simp [himU]
      rw [← heq]; exact hz
  have hFsub : FY ⊆ ZU := by
    intro ρ hρ
    obtain ⟨hz, h0, h1, him⟩ := (hFY ρ).mp hρ
    apply (hZU_lt ρ).mpr
    refine ⟨hz, h0, h1, ?_⟩
    by_contra hge
    have hleU : |ρ.im| ≤ U := le_trans him hYU
    have hEq : |ρ.im| = U := le_antisymm hleU (le_of_not_gt hge)
    exact hnoU ρ hz h0 h1 hEq
  let Bnd : Finset ℂ := ZU.filter (fun ρ => ¬ |ρ.im| ≤ Y)
  have hAeq : ZU.filter (fun ρ => |ρ.im| ≤ Y) = FY := by
    ext ρ
    constructor
    · intro hρ
      obtain ⟨hZU, hle⟩ := Finset.mem_filter.mp hρ
      obtain ⟨hz, h0, h1, _⟩ := (hZU_lt ρ).mp hZU
      exact (hFY ρ).mpr ⟨hz, h0, h1, hle⟩
    · intro hρ
      exact Finset.mem_filter.mpr ⟨hFsub hρ, ((hFY ρ).mp hρ).2.2.2⟩
  have hband_ge : ∀ ρ ∈ Bnd, DirichletCharacter.LFunction χ ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧
      Y < |ρ.im| ∧ |ρ.im| ≤ Y + 4 := by
    intro ρ hρ
    obtain ⟨hZU, hgt⟩ := Finset.mem_filter.mp hρ
    obtain ⟨hz, h0, h1, himU⟩ := (hZU_lt ρ).mp hZU
    exact ⟨hz, h0, h1, not_le.mp hgt, le_of_lt (lt_of_lt_of_le himU hUY4)⟩
  have hband_mass := hband q χ Y Bnd hY hband_ge
  have hband_log_le : Real.log (2 * (q : ℝ) * (Y + 8)) ≤ 3 * Real.log N := by
    have hposarg : 0 < 2 * (q : ℝ) * (Y + 8) := by
      have h1 : (0 : ℝ) < q := by linarith
      have h2 : (0 : ℝ) < Y + 8 := by linarith
      positivity
    have hY8 : Y + 8 ≤ 2 * N := by linarith
    have hargle : 2 * (q : ℝ) * (Y + 8) ≤ 4 * N ^ 2 := by
      have h1 : 2 * (q : ℝ) * (Y + 8) ≤ 2 * N * (2 * N) := by
        have hqa : 2 * (q : ℝ) ≤ 2 * N := mul_le_mul_of_nonneg_left hqN (by norm_num)
        exact mul_le_mul hqa hY8 (by linarith) (by linarith)
      calc 2 * (q : ℝ) * (Y + 8) ≤ 2 * N * (2 * N) := h1
        _ = 4 * N ^ 2 := by ring
    have hlog4 : Real.log 4 ≤ Real.log N := Real.log_le_log (by norm_num) (by linarith)
    calc Real.log (2 * (q : ℝ) * (Y + 8)) ≤ Real.log (4 * N ^ 2) :=
          Real.log_le_log hposarg hargle
      _ = Real.log 4 + 2 * Real.log N := by
          rw [Real.log_mul (by norm_num) (pow_ne_zero 2 (ne_of_gt hNpos)), Real.log_pow]; norm_num
      _ ≤ 3 * Real.log N := by linarith
  have hband_norm : ‖∑ ρ ∈ Bnd,
      (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℂ) * (z : ℂ) ^ ρ / ρ‖ ≤
      9 * Aband * Real.log N ^ 2 := by
    have hterm : ∀ ρ ∈ Bnd,
        ‖(analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℂ) * (z : ℂ) ^ ρ / ρ‖ ≤
          (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℝ) * 3 := by
      intro ρ hρ
      obtain ⟨hz, h0, h1, hgt, hle4⟩ := hband_ge ρ hρ
      obtain ⟨hZU, hgt2⟩ := Finset.mem_filter.mp hρ
      have hpowle : z ^ ρ.re ≤ z := Real.rpow_le_self_of_one_le (by linarith) h1.le
      have hnormρ : Y ≤ ‖ρ‖ := le_trans (le_of_lt hgt) (Complex.abs_im_le_norm ρ)
      have hpow : ‖(z : ℂ) ^ ρ‖ = z ^ ρ.re :=
        Complex.norm_cpow_eq_rpow_re_of_pos hzpos ρ
      rw [norm_div, norm_mul, Complex.norm_natCast, hpow]
      have hm0 : 0 ≤ (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℝ) :=
        Nat.cast_nonneg _
      have h3 : z ≤ 3 * ‖ρ‖ := by linarith [hzle, hnormρ, hY]
      apply (div_le_iff₀ (by linarith : 0 < ‖ρ‖)).mpr
      calc (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℝ) * z ^ ρ.re
          ≤ (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℝ) * z :=
            mul_le_mul_of_nonneg_left hpowle hm0
        _ ≤ (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℝ) * (3 * ‖ρ‖) :=
            mul_le_mul_of_nonneg_left h3 hm0
        _ = (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℝ) * 3 * ‖ρ‖ := by ring
    calc ‖∑ ρ ∈ Bnd,
          (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℂ) * (z : ℂ) ^ ρ / ρ‖
        ≤ ∑ ρ ∈ Bnd,
          ‖(analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℂ) * (z : ℂ) ^ ρ / ρ‖ :=
          norm_sum_le _ _
      _ ≤ ∑ ρ ∈ Bnd, (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℝ) * 3 :=
          Finset.sum_le_sum hterm
      _ = (∑ ρ ∈ Bnd, (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℝ)) * 3 := by
          rw [Finset.sum_mul]
      _ ≤ (Aband * Real.log (2 * (q : ℝ) * (Y + 8))) * 3 :=
          mul_le_mul_of_nonneg_right hband_mass (by norm_num)
      _ ≤ (Aband * (3 * Real.log N)) * 3 := by
          have hAb : 0 ≤ Aband := hAband
          have hlogle := mul_le_mul_of_nonneg_left hband_log_le hAb
          exact mul_le_mul_of_nonneg_right hlogle (by norm_num)
      _ = 9 * Aband * Real.log N := by ring
      _ ≤ 9 * Aband * Real.log N ^ 2 := by
          exact mul_le_mul_of_nonneg_left hlogN_sq_log
            (mul_nonneg (by norm_num) hAband)
  -- arithmetic bounds in the contour and Perron estimates
  have hKU : K ≤ 4 * CG * Real.log N ^ 2 := by
    dsimp [K]
    have hqT0 : (q : ℝ) * T0 ≤ N ^ 2 := by
      have h := mul_le_mul hqN hT0N (by linarith) hNpos.le
      simpa [sq] using h
    have hlogqT0 : Real.log ((q : ℝ) * T0) ≤ 2 * Real.log N := by
      have hpos : 0 < (q : ℝ) * T0 := mul_pos hqpos (by linarith : (0 : ℝ) < T0)
      calc Real.log ((q : ℝ) * T0) ≤ Real.log (N ^ 2) :=
            Real.log_le_log hpos hqT0
        _ = 2 * Real.log N := by rw [Real.log_pow]; norm_num
    have hsq : Real.log ((q : ℝ) * T0) ^ 2 ≤ (2 * Real.log N) ^ 2 := by
      have hbase1 : (1 : ℝ) ≤ (q : ℝ) * T0 := by
        have h1 := one_le_mul_of_one_le_of_one_le hq1 (by linarith : (1 : ℝ) ≤ T0)
        linarith
      apply pow_le_pow_left₀ (Real.log_nonneg hbase1) hlogqT0 2
    have hCG0 : 0 ≤ CG := hCG.le
    calc CG * Real.log ((q : ℝ) * T0) ^ 2 ≤ CG * (2 * Real.log N) ^ 2 :=
          mul_le_mul_of_nonneg_left hsq hCG0
      _ = 4 * CG * Real.log N ^ 2 := by ring
  have hxU_le : z / U ≤ 3 := by
    rw [div_le_iff₀ (by linarith : 0 < U)]
    linarith [hzle, hYU, hU5]
  have hlogz_le : Real.log z ≤ 2 * Real.log N := by
    have hz3N : z ≤ 3 * N := by linarith [hzle, hYN, hN5]
    calc Real.log z ≤ Real.log (3 * N) :=
          Real.log_le_log hzpos (by linarith)
      _ = Real.log 3 + Real.log N := Real.log_mul (by norm_num) (by linarith)
      _ ≤ 2 * Real.log N := by linarith
  have hlogqU_le : Real.log ((q : ℝ) * U) ≤ 3 * Real.log N := by
    have hqU : (q : ℝ) * U ≤ 2 * N ^ 2 := by
      have hU2N : U ≤ 2 * N := by linarith
      have h := mul_le_mul hqN hU2N (by linarith) hNpos.le
      calc (q : ℝ) * U ≤ N * (2 * N) := h
        _ = 2 * N ^ 2 := by ring
    calc Real.log ((q : ℝ) * U) ≤ Real.log (2 * N ^ 2) :=
          Real.log_le_log (mul_pos hqpos (by linarith : (0 : ℝ) < U)) hqU
      _ = Real.log 2 + 2 * Real.log N := by
          rw [Real.log_mul (by norm_num) (pow_ne_zero 2 (ne_of_gt hNpos)), Real.log_pow]; norm_num
      _ ≤ 3 * Real.log N := by linarith
  have hlogz_sq_le : Real.log z ^ 2 ≤ 4 * Real.log N ^ 2 := by
    have h1 := pow_le_pow_left₀ (Real.log_nonneg (by linarith : (1 : ℝ) ≤ z)) hlogz_le 2
    calc Real.log z ^ 2 ≤ (2 * Real.log N) ^ 2 := h1
      _ = 4 * Real.log N ^ 2 := by ring
  have hper_bound : ‖LeanLab.DERZ1997.Decomp1529b.psiChi χ z -
      (1 / (2 * Real.pi) : ℂ) * (∫ t in (-U)..U,
        -(deriv (DirichletCharacter.LFunction χ)
            (((1 + 1 / Real.log z : ℝ) : ℂ) + t * I) /
          DirichletCharacter.LFunction χ
            (((1 + 1 / Real.log z : ℝ) : ℂ) + t * I)) *
        (z : ℂ) ^ (((1 + 1 / Real.log z : ℝ) : ℂ) + t * I) /
          (((1 + 1 / Real.log z : ℝ) : ℂ) + t * I))‖ ≤
      7000 * Real.log N ^ 2 := by
    have h1 : z * Real.log z ^ 2 / U ≤ 12 * Real.log N ^ 2 := by
      have hzU : z / U ≤ 3 := hxU_le
      calc z * Real.log z ^ 2 / U = (z / U) * Real.log z ^ 2 := by ring
        _ ≤ 3 * (4 * Real.log N ^ 2) := by
            apply mul_le_mul hzU hlogz_sq_le (sq_nonneg _) (by norm_num)
        _ = 12 * Real.log N ^ 2 := by ring
    exact hper.trans (by
      have hnonneg : 0 ≤ z * Real.log z ^ 2 / U + Real.log z := by
        have h1 : 0 ≤ z * Real.log z ^ 2 / U := div_nonneg (mul_nonneg (by linarith) (sq_nonneg _)) (by linarith)
        have h2 : 0 ≤ Real.log z := Real.log_nonneg (by linarith)
        linarith
      have : z * Real.log z ^ 2 / U + Real.log z ≤
          12 * Real.log N ^ 2 + 2 * Real.log N := by linarith
      have hlogNle := hlogN_sq_log
      have h432 : (432 : ℝ) * (z * Real.log z ^ 2 / U + Real.log z) ≤
          432 * (12 * Real.log N ^ 2 + 2 * Real.log N) :=
        mul_le_mul_of_nonneg_left this (by norm_num)
      have hL2 := hlogN_sq_log
      have h864 : (864 : ℝ) * Real.log N ≤ 864 * Real.log N ^ 2 :=
        mul_le_mul_of_nonneg_left hL2 (by norm_num)
      linarith [sq_nonneg (Real.log N)])
  -- combine psiChi and S_ZU
  have hmain_bound : ‖LeanLab.DERZ1997.Decomp1529b.psiChi χ z +
      ∑ ρ ∈ ZU, (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℂ) *
        (z : ℂ) ^ ρ / ρ‖ ≤
      (7000 + D * (50 * CG + 10) + 4 + (Cb + Klow)) * Real.log N ^ 2 := by
    set P : ℂ := (1 / (2 * Real.pi) : ℂ) * (∫ t in (-U)..U,
        -(deriv (DirichletCharacter.LFunction χ)
            (((1 + 1 / Real.log z : ℝ) : ℂ) + t * I) /
          DirichletCharacter.LFunction χ
            (((1 + 1 / Real.log z : ℝ) : ℂ) + t * I)) *
        (z : ℂ) ^ (((1 + 1 / Real.log z : ℝ) : ℂ) + t * I) /
          (((1 + 1 / Real.log z : ℝ) : ℂ) + t * I))
    set S : ℂ := ∑ ρ ∈ ZU, (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℂ) *
        (z : ℂ) ^ ρ / ρ
    set zl : ℂ := ((if χ.Even then Real.log z else 0 : ℝ) : ℂ)
    set tr : ℂ := ((if χ.Even then -(1 / 2) * Real.log (1 - (z⁻¹) ^ 2)
      else (1 / 2) * (Real.log (1 + z⁻¹) - Real.log (1 - z⁻¹)) : ℝ) : ℂ)
    have hcontP : ‖P + S + zl + b - tr‖ ≤
        D * ((K + 1) * z / U + Real.log ((q : ℝ) * U) / U + Real.log z) := by
      simpa [P, S, zl, tr] using hcont
    have hperP : ‖LeanLab.DERZ1997.Decomp1529b.psiChi χ z - P‖ ≤
        7000 * Real.log N ^ 2 := by
      simpa [P] using hper_bound
    have hzl_bound : ‖zl‖ ≤ 2 * Real.log N ^ 2 := by
      have hcast : ‖zl‖ = |(if χ.Even then Real.log z else 0 : ℝ)| := by
        dsimp [zl]
        rw [Complex.norm_real, Real.norm_eq_abs]
      rw [hcast]
      have h1 : |(if χ.Even then Real.log z else 0 : ℝ)| ≤ Real.log z := by
        split_ifs
        · rw [abs_of_nonneg (Real.log_nonneg (by linarith : (1 : ℝ) ≤ z))]
        · simp; exact Real.log_nonneg (by linarith : (1 : ℝ) ≤ z)
      have h2 : Real.log z ≤ 2 * Real.log N ^ 2 := by
        linarith [hlogz_le, hlogN_sq_log]
      linarith
    have htr_bound : ‖tr‖ ≤ 2 := by
      have hcast : ‖tr‖ =
          |(if χ.Even then -(1 / 2) * Real.log (1 - (z⁻¹) ^ 2)
            else (1 / 2) * (Real.log (1 + z⁻¹) - Real.log (1 - z⁻¹)) : ℝ)| := by
        dsimp [tr]
        rw [Complex.norm_real, Real.norm_eq_abs]
      rw [hcast]
      have ht_id : z⁻¹ = 1 / z := by rw [one_div]
      have ht_pos : 0 < z⁻¹ := inv_pos.mpr hzpos
      have ht_le : z⁻¹ ≤ 1 / 4 := by
        rw [inv_eq_one_div]
        exact one_div_le_one_div_of_le (by norm_num) hz4
      by_cases he : χ.Even
      · rw [if_pos he]
        have hy_le : 1 - (z⁻¹) ^ 2 ≤ 1 := by linarith [sq_nonneg (z⁻¹)]
        have hy_pos : (1 / 2 : ℝ) ≤ 1 - (z⁻¹) ^ 2 := by
          have hsq : (z⁻¹) ^ 2 ≤ (1 / 4) ^ 2 :=
            pow_le_pow_left₀ ht_pos.le ht_le 2
          have h14 : ((1 / 4 : ℝ) ^ 2) = 1 / 16 := by norm_num
          rw [h14] at hsq
          linarith
        have hlog_nonpos : Real.log (1 - (z⁻¹) ^ 2) ≤ 0 :=
          Real.log_nonpos (by linarith) hy_le
        have hlog_ge : Real.log (1 / 2 : ℝ) ≤ Real.log (1 - (z⁻¹) ^ 2) :=
          Real.log_le_log (by norm_num) hy_pos
        have hloghalf : Real.log (1 / 2 : ℝ) = -Real.log 2 := by
          rw [show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num, Real.log_inv]
        rw [abs_of_nonneg (by linarith [hlog_nonpos])]
        linarith [Real.log_two_lt_d9, hlog_ge, hloghalf]
      · rw [if_neg he]
        have h1t_pos : 0 < 1 + z⁻¹ := by linarith
        have h1mt_pos : 0 < 1 - z⁻¹ := by linarith
        have hlog1_le : Real.log (1 + z⁻¹) ≤ z⁻¹ := by
          have := Real.log_le_sub_one_of_pos h1t_pos
          linarith
        have hlog2_le : -Real.log (1 - z⁻¹) ≤ z⁻¹ / (1 - z⁻¹) := by
          have hinv : 0 < (1 - z⁻¹)⁻¹ := inv_pos.mpr h1mt_pos
          have := Real.log_le_sub_one_of_pos hinv
          rw [Real.log_inv] at this
          have he' : (1 - z⁻¹)⁻¹ - 1 = z⁻¹ / (1 - z⁻¹) := by
            have hz1 : z - 1 ≠ 0 := by linarith [hzpos]
            have hfrac : 1 - z⁻¹ = (z - 1) / z := by
              field_simp [hzpos.ne']
              try ring
            rw [hfrac]
            field_simp [hzpos.ne', hz1]
            try ring
          rw [he'] at this
          linarith
        have hlog1_nn : 0 ≤ Real.log (1 + z⁻¹) := Real.log_nonneg (by linarith)
        have hlog2_nn : Real.log (1 - z⁻¹) ≤ 0 :=
          Real.log_nonpos (by linarith) (by linarith)
        have hdiff_nn : 0 ≤ Real.log (1 + z⁻¹) - Real.log (1 - z⁻¹) := by linarith
        have hfrac_le : z⁻¹ / (1 - z⁻¹) ≤ 1 / 3 := by
          rw [div_le_iff₀ h1mt_pos]
          linarith [ht_le, ht_pos]
        have habs : |(1 / 2 : ℝ) * (Real.log (1 + z⁻¹) - Real.log (1 - z⁻¹))| =
            (1 / 2) * (Real.log (1 + z⁻¹) - Real.log (1 - z⁻¹)) := by
          rw [abs_of_nonneg (mul_nonneg (by norm_num) hdiff_nn)]
        rw [habs]
        linarith [hlog1_le, hlog2_le, hfrac_le, ht_le]
    have htri : ‖LeanLab.DERZ1997.Decomp1529b.psiChi χ z + S‖ ≤
        ‖LeanLab.DERZ1997.Decomp1529b.psiChi χ z - P‖ + ‖P + S + zl + b - tr‖ +
          ‖tr‖ + ‖zl‖ + ‖b‖ := by
      have he : LeanLab.DERZ1997.Decomp1529b.psiChi χ z + S =
          (LeanLab.DERZ1997.Decomp1529b.psiChi χ z - P) + (P + S + zl + b - tr) +
            tr - zl - b := by ring
      rw [he]
      calc ‖(LeanLab.DERZ1997.Decomp1529b.psiChi χ z - P) +
            (P + S + zl + b - tr) + tr - zl - b‖
          ≤ ‖(LeanLab.DERZ1997.Decomp1529b.psiChi χ z - P) +
              (P + S + zl + b - tr) + tr - zl‖ + ‖b‖ := norm_sub_le _ _
        _ ≤ ‖(LeanLab.DERZ1997.Decomp1529b.psiChi χ z - P) +
              (P + S + zl + b - tr) + tr‖ + ‖zl‖ + ‖b‖ := by
            have := norm_sub_le
              ((LeanLab.DERZ1997.Decomp1529b.psiChi χ z - P) +
                (P + S + zl + b - tr) + tr) zl
            linarith
        _ ≤ (‖(LeanLab.DERZ1997.Decomp1529b.psiChi χ z - P) +
              (P + S + zl + b - tr)‖ + ‖tr‖) + ‖zl‖ + ‖b‖ := by
            have := norm_add_le
              ((LeanLab.DERZ1997.Decomp1529b.psiChi χ z - P) +
                (P + S + zl + b - tr)) tr
            linarith
        _ ≤ (‖LeanLab.DERZ1997.Decomp1529b.psiChi χ z - P‖ +
              ‖P + S + zl + b - tr‖ + ‖tr‖) + ‖zl‖ + ‖b‖ := by
            have := norm_add_le
              (LeanLab.DERZ1997.Decomp1529b.psiChi χ z - P)
              (P + S + zl + b - tr)
            linarith
    have hcont_budget : D * ((K + 1) * z / U + Real.log ((q : ℝ) * U) / U + Real.log z)
        ≤ D * (50 * CG + 10) * Real.log N ^ 2 := by
      have hKb : (K + 1) * z / U ≤ (4 * CG * Real.log N ^ 2 + 1) * 3 := by
        have hzU : z / U ≤ 3 := hxU_le
        have : (K + 1) * z / U = (K + 1) * (z / U) := by ring
        rw [this]
        have hR0 : (0 : ℝ) ≤ 4 * CG * Real.log N ^ 2 + 1 := by
          have hCG0 : 0 ≤ CG := hCG.le
          have hmul : 0 ≤ 4 * CG * Real.log N ^ 2 :=
            mul_nonneg (mul_nonneg (by norm_num) hCG0) (sq_nonneg _)
          linarith
        exact mul_le_mul (by linarith) hzU (div_nonneg (by linarith) (by linarith)) hR0
      have hlogU : Real.log ((q : ℝ) * U) / U ≤ 3 * Real.log N := by
        have hU1 : (1 : ℝ) ≤ U := by linarith
        have hbase1 : (1 : ℝ) ≤ (q : ℝ) * U := by
          have h1 := one_le_mul_of_one_le_of_one_le hq1 hU1
          linarith
        have hlogpos : 0 ≤ Real.log ((q : ℝ) * U) := Real.log_nonneg hbase1
        have hdiv := div_le_self hlogpos hU1
        linarith [div_le_self hlogpos hU1, hlogqU_le]
      have hsum : (K + 1) * z / U + Real.log ((q : ℝ) * U) / U + Real.log z ≤
          (50 * CG + 10) * Real.log N ^ 2 := by
        have hCG0 : 0 ≤ CG := hCG.le
        have hlogN2 : 0 ≤ Real.log N ^ 2 := sq_nonneg _
        have hL1 : (1 : ℝ) ≤ Real.log N ^ 2 := by
          have h := one_le_mul_of_one_le_of_one_le hlogN1 hlogN1
          simpa [sq] using h
        have hKb' : (K + 1) * z / U ≤
            12 * (CG * Real.log N ^ 2) + 3 * Real.log N ^ 2 := by
          have h3 : (4 * CG * Real.log N ^ 2 + 1) * 3 =
              12 * (CG * Real.log N ^ 2) + 3 := by ring
          rw [h3] at hKb
          have h3le : (3 : ℝ) ≤ 3 * Real.log N ^ 2 := by linarith
          linarith
        have hlogU' : Real.log ((q : ℝ) * U) / U ≤ 3 * Real.log N ^ 2 := by
          linarith [hlogU, hL1]
        have hlogz' : Real.log z ≤ 2 * Real.log N ^ 2 := by
          linarith [hlogz_le, hlogN_sq_log]
        have hCGnn : 0 ≤ CG * Real.log N ^ 2 := mul_nonneg hCG0 hlogN2
        have hkey : 12 * (CG * Real.log N ^ 2) + 3 * Real.log N ^ 2 +
            3 * Real.log N ^ 2 + 2 * Real.log N ^ 2 ≤
            (50 * CG + 10) * Real.log N ^ 2 := by
          have hEq : (50 * CG + 10) * Real.log N ^ 2 =
              50 * (CG * Real.log N ^ 2) + 10 * Real.log N ^ 2 := by ring
          rw [hEq]
          linarith [hCGnn, hlogN2]
        linarith [hKb', hlogU', hlogz', hkey]
      simpa [mul_assoc] using mul_le_mul_of_nonneg_left hsum hD
    have htotal := htri
    have hper7000 := hperP
    have hb := hb_bound
    have hc := hcont_budget
    have hcontP' := hcontP
    have htr2 : ‖tr‖ ≤ 2 * Real.log N ^ 2 := by
      linarith [htr_bound, hlogN_sq_log, hlogN1]
    have hrhs : (7000 + D * (50 * CG + 10) + 4 + (Cb + Klow)) * Real.log N ^ 2 =
        7000 * Real.log N ^ 2 + D * (50 * CG + 10) * Real.log N ^ 2 +
          4 * Real.log N ^ 2 + (Cb + Klow) * Real.log N ^ 2 := by ring
    rw [hrhs]
    linarith [htotal, hper7000, hcontP, hc, htr2, hzl_bound, hb]
  -- end of main bound
  refine ⟨FY, hFY, ?_⟩
  have hsplit := (Finset.sum_filter_add_sum_filter_not ZU (fun ρ => |ρ.im| ≤ Y)
    (fun ρ => (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℂ) * (z : ℂ) ^ ρ / ρ)).symm
  have hsum_split : ∑ ρ ∈ ZU,
      (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℂ) * (z : ℂ) ^ ρ / ρ =
      (∑ ρ ∈ FY, (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℂ) *
        (z : ℂ) ^ ρ / ρ) +
      ∑ ρ ∈ Bnd, (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℂ) *
        (z : ℂ) ^ ρ / ρ := by
    rw [hsplit, hAeq]
  rw [hpsi_eq]
  have heq : LeanLab.DERZ1997.Decomp1529b.psiChi χ z +
      ∑ ρ ∈ FY, (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℂ) *
        (z : ℂ) ^ ρ / ρ =
      (LeanLab.DERZ1997.Decomp1529b.psiChi χ z +
        ∑ ρ ∈ ZU, (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℂ) *
          (z : ℂ) ^ ρ / ρ) -
      ∑ ρ ∈ Bnd, (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℂ) *
        (z : ℂ) ^ ρ / ρ := by
    rw [hsum_split]; ring
  rw [heq]
  calc ‖(LeanLab.DERZ1997.Decomp1529b.psiChi χ z +
        ∑ ρ ∈ ZU, (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℂ) *
          (z : ℂ) ^ ρ / ρ) -
      ∑ ρ ∈ Bnd, (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℂ) *
        (z : ℂ) ^ ρ / ρ‖
      ≤ ‖LeanLab.DERZ1997.Decomp1529b.psiChi χ z +
          ∑ ρ ∈ ZU, (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℂ) *
            (z : ℂ) ^ ρ / ρ‖ +
        ‖∑ ρ ∈ Bnd, (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℂ) *
          (z : ℂ) ^ ρ / ρ‖ := norm_sub_le _ _
    _ ≤ (7000 + D * (50 * CG + 10) + 4 + (Cb + Klow)) * Real.log N ^ 2 +
        9 * Aband * Real.log N ^ 2 := by
        linarith [hmain_bound, hband_norm]
    _ ≤ C * Real.log N ^ 2 := by
        have hD0 : 0 ≤ D := hD
        have hCG0 : 0 ≤ CG := hCG.le
        have hK0' : 0 ≤ Klow := hKlow.le
        have hCb0 : 0 ≤ Cb := hCb
        have hAb : 0 ≤ Aband := hAband
        have hL2nn : 0 ≤ Real.log N ^ 2 := sq_nonneg _
        have hDCG : 0 ≤ D * CG := mul_nonneg hD0 hCG0
        have h1 : 0 ≤ 50 * (D * CG) := mul_nonneg (by norm_num) hDCG
        have h2 : 0 ≤ 90 * D := mul_nonneg (by norm_num) hD0
        have h3 : 0 ≤ 99 * Klow := mul_nonneg (by norm_num) hK0'
        have h4 : 0 ≤ 99 * Cb := mul_nonneg (by norm_num) hCb0
        have h5 : 0 ≤ 91 * Aband := mul_nonneg (by norm_num) hAb
        have hdiff : (7000 + D * (50 * CG + 10) + 4 + (Cb + Klow)) +
            9 * Aband ≤ C := by
          have hCeq : C = 10000 + 100 * (D * CG) + 100 * D + 100 * Klow +
              100 * Cb + 100 * Aband := by dsimp [C]; ring
          have hLeq : (7000 + D * (50 * CG + 10) + 4 + (Cb + Klow)) + 9 * Aband =
              7004 + 50 * (D * CG) + 10 * D + Cb + Klow + 9 * Aband := by ring
          rw [hCeq, hLeq]
          linarith
        have hLHS : (7000 + D * (50 * CG + 10) + 4 + (Cb + Klow)) *
              Real.log N ^ 2 + 9 * Aband * Real.log N ^ 2 =
            ((7000 + D * (50 * CG + 10) + 4 + (Cb + Klow)) + 9 * Aband) *
              Real.log N ^ 2 := by ring
        rw [hLHS]
        exact mul_le_mul_of_nonneg_right hdiff hL2nn

end K7q2_BlockD1


/-! ### Block D2 k7q2: primitive explicit formula at integer x by right limit -/
section K7q2_BlockD2
open Complex Filter Topology Set MeasureTheory

set_option maxHeartbeats 2000000 in
private theorem primitive_explicit_formula_k7q2
    {B : ℝ} (hB : 0 < B) :
    ∃ C N0 : ℝ, 0 < C ∧
      ∀ N Y : ℝ, N0 ≤ N → 2 ≤ Y → Y ≤ N →
      ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
        χ.IsPrimitive → χ ≠ 1 → (q : ℝ) ≤ Y →
        (∀ ρ : ℂ, (χ ≠ 1 ∨ ρ ≠ 1) →
          1 - 2 * B * Real.log (Real.log N) / Real.log N ≤ ρ.re →
          ρ.re ≤ 1 → |ρ.im| ≤ Y → DirichletCharacter.LFunction χ ρ ≠ 0) →
        ∀ x : ℝ, 4 ≤ x → x ≤ 2 * Y →
        ∃ F : Finset ℂ,
          (∀ ρ : ℂ, ρ ∈ F ↔ DirichletCharacter.LFunction χ ρ = 0 ∧
            0 < ρ.re ∧ ρ.re < 1 ∧ |ρ.im| ≤ Y) ∧
          ‖(∑ n ∈ Icc 1 ⌊x⌋₊, (Λ n : ℂ) * χ n) +
             ∑ ρ ∈ F, (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℂ) *
               (x : ℂ) ^ ρ / ρ‖ ≤ C * Real.log N ^ 2 := by
  obtain ⟨C, N0, hC, hnum⟩ := primitive_nonint_k7q2 hB
  refine ⟨C, N0, hC, ?_⟩
  intro N Y hN hY hYN q hq χ hprim hχ hqY hgoodχ x hx4 hxle
  by_cases hnat : ∃ m : ℕ, (m : ℝ) = x
  · obtain ⟨m, hm⟩ := hnat
    have hxm : (m : ℝ) = x := hm
    have hm4 : (4 : ℝ) ≤ (m : ℝ) := by rw [hxm]; exact hx4
    have hmle : (m : ℝ) ≤ 2 * Y := by rw [hxm]; exact hxle
    obtain ⟨FY, hFYchar⟩ := LeanLab.BhowmikGrimmelt2026.character_zero_finset504 χ Y
    have hFY : ∀ ρ : ℂ, ρ ∈ FY ↔
        DirichletCharacter.LFunction χ ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧ |ρ.im| ≤ Y := hFYchar
    refine ⟨FY, hFY, ?_⟩
    let Tsum : ℂ := ∑ n ∈ Icc 1 m, (Λ n : ℂ) * χ n
    let f : ℝ → ℝ := fun y =>
      ‖Tsum + ∑ ρ ∈ FY, (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℂ) *
        (y : ℂ) ^ ρ / ρ‖
    have hm_pos : (0 : ℝ) < (m : ℝ) := by linarith
    have hpow (ρ : ℂ) : ContinuousAt (fun y : ℝ => (y : ℂ) ^ ρ) (m : ℝ) :=
      (continuousAt_cpow_const (Complex.ofReal_mem_slitPlane.mpr hm_pos)).comp
        Complex.continuous_ofReal.continuousAt
    have hsumcont : ContinuousAt (fun y : ℝ => ∑ ρ ∈ FY,
        (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℂ) *
          (y : ℂ) ^ ρ / ρ) (m : ℝ) := by
      apply tendsto_finsetSum FY
      intro ρ hρ
      exact (continuousAt_const.mul (hpow ρ)).div_const ρ
    have hfcont : ContinuousAt f (m : ℝ) :=
      (continuousAt_const.add hsumcont).norm
    have hlimit : f (m : ℝ) ≤ C * Real.log N ^ 2 := by
      apply le_of_tendsto_of_tendsto (b := 𝓝[>] (m : ℝ))
        (hfcont.tendsto.mono_left inf_le_left) (continuousAt_const.tendsto.mono_left inf_le_left)
      filter_upwards [Ioo_mem_nhdsGT (show (m : ℝ) < (m : ℝ) + 1 by linarith)] with y hy
      have hy_gt : (m : ℝ) < y := hy.1
      have hy_lt : y < (m : ℝ) + 1 := hy.2
      have hy4 : (4 : ℝ) ≤ y := by linarith
      have hyzle : y ≤ 2 * Y + 1 := by linarith
      have hyn : ∀ n : ℕ, (n : ℝ) ≠ y := by
        intro n hn
        have h1 : (m : ℝ) < (n : ℝ) := by
          rw [hn]; exact hy_gt
        have h2 : (n : ℝ) < (m : ℝ) + 1 := by
          rw [hn]; exact hy_lt
        have h1n : m < n := by exact_mod_cast h1
        have h2n : n < m + 1 := by exact_mod_cast h2
        omega
      obtain ⟨Fy, hFy, hb⟩ := hnum N Y hN hY hYN q χ hprim hχ hqY hgoodχ y hy4 hyzle hyn
      have hfloor : ⌊y⌋₊ = m :=
        (Nat.floor_eq_iff (by linarith [Nat.cast_nonneg (α := ℝ) m])).mpr ⟨hy_gt.le, hy_lt⟩
      have hTsum_y : (∑ n ∈ Icc 1 ⌊y⌋₊, (Λ n : ℂ) * χ n) = Tsum := by
        rw [hfloor]
      have hFyEq : Fy = FY := by
        apply Finset.ext
        intro ρ
        rw [hFy ρ, hFY ρ]
      rw [hTsum_y, hFyEq] at hb
      simpa [f, Tsum] using hb
    have hgoal : f (m : ℝ) =
        ‖(∑ n ∈ Icc 1 ⌊x⌋₊, (Λ n : ℂ) * χ n) +
          ∑ ρ ∈ FY, (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℂ) *
            (x : ℂ) ^ ρ / ρ‖ := by
      rw [← hxm]
      dsimp [f, Tsum]
      rw [Nat.floor_natCast]
    rw [hgoal] at hlimit
    exact hlimit
  · have hxn : ∀ n : ℕ, (n : ℝ) ≠ x := fun n hn => hnat ⟨n, hn⟩
    exact hnum N Y hN hY hYN q χ hprim hχ hqY hgoodχ x hx4 (by linarith) hxn

end K7q2_BlockD2


/-! ### Block E k7q2: zeta explicit formula for all real x -/
section K7q2_BlockE
open Complex Filter Topology Set MeasureTheory
open LeanLab.DERZ1997.Decomp1529a

private theorem zeta_band_mass_k7q2 :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ (Y : ℝ) (S : Finset ℂ), 2 ≤ Y →
      (∀ ρ ∈ S, riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧
        Y < |ρ.im| ∧ |ρ.im| ≤ Y + 4) →
      ∑ ρ ∈ S, (analyticOrderNatAt riemannZeta ρ : ℝ) ≤
        A * Real.log (2 * (1 : ℝ) * (Y + 8)) := by
  obtain ⟨A, hA, hband⟩ := character_band_mass_k7q2
  refine ⟨A, hA, ?_⟩
  intro Y S hY hS
  have hS' : ∀ ρ ∈ S, DirichletCharacter.LFunction (1 : DirichletCharacter ℂ 1) ρ = 0 ∧
      0 < ρ.re ∧ ρ.re < 1 ∧ Y < |ρ.im| ∧ |ρ.im| ≤ Y + 4 := by
    intro ρ hρ
    obtain ⟨hz, h0, h1, h2, h3⟩ := hS ρ hρ
    exact ⟨by rw [DirichletCharacter.LFunction_modOne_eq]; exact hz, h0, h1, h2, h3⟩
  have h := hband 1 (1 : DirichletCharacter ℂ 1) Y S hY hS'
  simpa [DirichletCharacter.LFunction_modOne_eq] using h

set_option maxHeartbeats 2000000 in
private theorem zeta_nonint_k7q2 :
    ∃ C N0 : ℝ, 0 < C ∧
      ∀ N Y : ℝ, N0 ≤ N → 2 ≤ Y → Y ≤ N →
        ∀ z : ℝ, 4 ≤ z → z ≤ 2 * Y + 1 → (∀ n : ℕ, (n : ℝ) ≠ z) →
        ∃ F : Finset ℂ,
          (∀ ρ : ℂ, ρ ∈ F ↔ riemannZeta ρ = 0 ∧
            0 < ρ.re ∧ ρ.re < 1 ∧ |ρ.im| ≤ Y) ∧
          ‖(Chebyshev.psi z : ℂ) - (z : ℂ) +
            ∑ ρ ∈ F, (analyticOrderNatAt riemannZeta ρ : ℂ) *
              (z : ℂ) ^ ρ / ρ‖ ≤ C * Real.log N ^ 2 := by
  obtain ⟨A, hA0, hzeta⟩ := zeta_truncated_explicit_k7q2
  obtain ⟨Cg, hCg, hgoodpm⟩ := LeanLab.PNTPort.ExplicitPsi1.good_height_pm
  obtain ⟨Ab, hAb, hband⟩ := zeta_band_mass_k7q2
  let C : ℝ := 10000 + 100 * A * (1 + Cg) + 100 * Ab
  have hCpos : 0 < C := by dsimp [C]; positivity
  refine ⟨C, max (Real.exp (Real.exp 1)) 10, hCpos, ?_⟩
  intro N Y hN hY hYN z hz4 hzle hzn
  have hNlow : Real.exp (Real.exp 1) ≤ N := le_trans (le_max_left _ _) hN
  have hN10 : (10 : ℝ) ≤ N := le_trans (le_max_right _ _) hN
  have hNpos : (0 : ℝ) < N := by linarith
  have hN2 : (2 : ℝ) ≤ N := by linarith
  have hlogN1 : (1 : ℝ) ≤ Real.log N := by
    have hlog_ge : Real.exp 1 ≤ Real.log N :=
      (Real.le_log_iff_exp_le hNpos).mpr hNlow
    have hExp1 : (1 : ℝ) ≤ Real.exp 1 := Real.one_le_exp_iff.mpr (by norm_num)
    linarith
  have hlogN_sq_log : Real.log N ≤ Real.log N ^ 2 := by nlinarith
  have hz2 : (2 : ℝ) ≤ z := by linarith
  have hzpos : (0 : ℝ) < z := by linarith
  let T0 : ℝ := max Y 5
  have hT05 : 5 ≤ T0 := le_max_right _ _
  have hYT0 : Y ≤ T0 := le_max_left _ _
  have hT0N : T0 ≤ N := max_le hYN (by linarith)
  obtain ⟨U, hU, hUgood0⟩ := hgoodpm T0 hT05
  have hTU : T0 ≤ U := hU.1
  have hYU : Y ≤ U := le_trans hYT0 hTU
  have hU5 : 5 ≤ U := by linarith
  have hUY4 : U ≤ Y + 4 := by
    have hT0le : T0 ≤ Y + 3 := max_le (by linarith) (by linarith)
    linarith [hU.2]
  have hUpos : 0 < U := by linarith
  have hstrip : ∀ σ ∈ Set.Icc (-1 / 2 : ℝ) 2, ∀ y ∈ ({U, -U} : Set ℝ),
      riemannZeta ((σ : ℂ) + y * I) ≠ 0 ∧
        ‖deriv riemannZeta ((σ : ℂ) + y * I) /
          riemannZeta ((σ : ℂ) + y * I)‖ ≤ Cg * Real.log U ^ 2 := by
    intro σ hσ y hy
    obtain ⟨hne, hb⟩ := hUgood0 σ hσ y hy
    refine ⟨hne, ?_⟩
    have hlogT0 : 0 ≤ Real.log T0 := Real.log_nonneg (by linarith)
    have hlogle : Real.log T0 ≤ Real.log U := Real.log_le_log (by linarith) hTU
    have hsq : Real.log T0 ^ 2 ≤ Real.log U ^ 2 :=
      pow_le_pow_left₀ hlogT0 hlogle 2
    exact hb.trans (mul_le_mul_of_nonneg_left hsq hCg.le)
  have hz2eq : 2 ≤ z := hz2
  have hmain := hzeta (x := z) (T := U) (B := Cg) hz2 hU5 hCg.le hzn hstrip
    (LeanLab.DERZ1997.Decomp1529a.zetaZeros_finite U)
  let FU : Finset ℂ := (LeanLab.DERZ1997.Decomp1529a.zetaZeros_finite U).toFinset
  have hFU : ∀ ρ : ℂ, ρ ∈ FU ↔ riemannZeta ρ = 0 ∧
      0 < ρ.re ∧ ρ.re < 1 ∧ |ρ.im| ≤ U := by
    intro ρ
    dsimp [FU]
    rw [Set.Finite.mem_toFinset]
    rfl
  obtain ⟨FY, hFYchar⟩ := LeanLab.BhowmikGrimmelt2026.character_zero_finset504
    (1 : DirichletCharacter ℂ 1) Y
  have hFY_zeta : ∀ ρ : ℂ, ρ ∈ FY ↔ riemannZeta ρ = 0 ∧
      0 < ρ.re ∧ ρ.re < 1 ∧ |ρ.im| ≤ Y := by
    intro ρ
    rw [hFYchar ρ]
    constructor
    · rintro ⟨hz, h0, h1, hle⟩
      exact ⟨by rwa [DirichletCharacter.LFunction_modOne_eq] at hz, h0, h1, hle⟩
    · rintro ⟨hz, h0, h1, hle⟩
      exact ⟨by rw [DirichletCharacter.LFunction_modOne_eq]; exact hz, h0, h1, hle⟩
  let Bnd : Finset ℂ := FU.filter (fun ρ => ¬ |ρ.im| ≤ Y)
  have hFsub : FY ⊆ FU := by
    intro ρ hρ
    obtain ⟨hz, h0, h1, hle⟩ := (hFY_zeta ρ).mp hρ
    rw [hFU ρ]
    exact ⟨hz, h0, h1, le_trans hle hYU⟩
  have hAeq : FU.filter (fun ρ => |ρ.im| ≤ Y) = FY := by
    ext ρ
    constructor
    · intro hρ
      obtain ⟨hFU_mem, hle⟩ := Finset.mem_filter.mp hρ
      obtain ⟨hz, h0, h1, _⟩ := (hFU ρ).mp hFU_mem
      exact (hFY_zeta ρ).mpr ⟨hz, h0, h1, hle⟩
    · intro hρ
      exact Finset.mem_filter.mpr ⟨hFsub hρ, ((hFY_zeta ρ).mp hρ).2.2.2⟩
  have hband_ge : ∀ ρ ∈ Bnd, riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧
      Y < |ρ.im| ∧ |ρ.im| ≤ Y + 4 := by
    intro ρ hρ
    obtain ⟨hFU_mem, hgt⟩ := Finset.mem_filter.mp hρ
    obtain ⟨hz, h0, h1, himU⟩ := (hFU ρ).mp hFU_mem
    have himle := le_trans himU hUY4
    exact ⟨hz, h0, h1, not_le.mp hgt, himle⟩
  have hband_mass := hband Y Bnd hY hband_ge
  have hband_log_le : Real.log (2 * (1 : ℝ) * (Y + 8)) ≤ 2 * Real.log N := by
    have hY8 : Y + 8 ≤ 2 * N := by linarith
    have harg : 2 * (1 : ℝ) * (Y + 8) ≤ 4 * N := by linarith
    have hlog4 : Real.log 4 ≤ Real.log N := Real.log_le_log (by norm_num) (by linarith)
    calc Real.log (2 * (1 : ℝ) * (Y + 8)) ≤ Real.log (4 * N) :=
          Real.log_le_log (by linarith) harg
      _ = Real.log 4 + Real.log N := Real.log_mul (by norm_num) (by linarith)
      _ ≤ 2 * Real.log N := by linarith
  have hband_norm : ‖∑ ρ ∈ Bnd,
      (analyticOrderNatAt riemannZeta ρ : ℂ) * (z : ℂ) ^ ρ / ρ‖ ≤
      6 * Ab * Real.log N ^ 2 := by
    have hterm : ∀ ρ ∈ Bnd,
        ‖(analyticOrderNatAt riemannZeta ρ : ℂ) * (z : ℂ) ^ ρ / ρ‖ ≤
          (analyticOrderNatAt riemannZeta ρ : ℝ) * 3 := by
      intro ρ hρ
      obtain ⟨hz, h0, h1, hgt, hle4⟩ := hband_ge ρ hρ
      have hpowle : z ^ ρ.re ≤ z := Real.rpow_le_self_of_one_le (by linarith) h1.le
      have hnormρ : Y ≤ ‖ρ‖ := le_trans (le_of_lt hgt) (Complex.abs_im_le_norm ρ)
      have hpow : ‖(z : ℂ) ^ ρ‖ = z ^ ρ.re :=
        Complex.norm_cpow_eq_rpow_re_of_pos hzpos ρ
      rw [norm_div, norm_mul, Complex.norm_natCast, hpow]
      have hm0 : 0 ≤ (analyticOrderNatAt riemannZeta ρ : ℝ) := Nat.cast_nonneg _
      have h3 : z ≤ 3 * ‖ρ‖ := by nlinarith [hzle, hnormρ, hY]
      apply (div_le_iff₀ (by linarith : 0 < ‖ρ‖)).mpr
      calc (analyticOrderNatAt riemannZeta ρ : ℝ) * z ^ ρ.re
          ≤ (analyticOrderNatAt riemannZeta ρ : ℝ) * z :=
            mul_le_mul_of_nonneg_left hpowle hm0
        _ ≤ (analyticOrderNatAt riemannZeta ρ : ℝ) * (3 * ‖ρ‖) :=
            mul_le_mul_of_nonneg_left h3 hm0
        _ = (analyticOrderNatAt riemannZeta ρ : ℝ) * 3 * ‖ρ‖ := by ring
    calc ‖∑ ρ ∈ Bnd, (analyticOrderNatAt riemannZeta ρ : ℂ) * (z : ℂ) ^ ρ / ρ‖
        ≤ ∑ ρ ∈ Bnd, ‖(analyticOrderNatAt riemannZeta ρ : ℂ) * (z : ℂ) ^ ρ / ρ‖ :=
          norm_sum_le _ _
      _ ≤ ∑ ρ ∈ Bnd, (analyticOrderNatAt riemannZeta ρ : ℝ) * 3 :=
          Finset.sum_le_sum hterm
      _ = (∑ ρ ∈ Bnd, (analyticOrderNatAt riemannZeta ρ : ℝ)) * 3 := by
          rw [Finset.sum_mul]
      _ ≤ (Ab * Real.log (2 * (1 : ℝ) * (Y + 8))) * 3 :=
          mul_le_mul_of_nonneg_right hband_mass (by norm_num)
      _ ≤ (Ab * (2 * Real.log N)) * 3 := by
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hband_log_le hAb) (by norm_num)
      _ ≤ 6 * Ab * Real.log N ^ 2 := by
          have hAb0 := hAb
          have hlogN2 : Real.log N ≤ Real.log N ^ 2 := hlogN_sq_log
          nlinarith [hAb0, hlogN1, sq_nonneg (Real.log N)]
  have hxU_le : z / U ≤ 3 := by
    rw [div_le_iff₀ hUpos]
    nlinarith [hzle, hYU, hY]
  have hlogz_le : Real.log z ≤ 2 * Real.log N := by
    have hz3N : z ≤ 3 * N := by nlinarith [hzle, hYN]
    calc Real.log z ≤ Real.log (3 * N) := Real.log_le_log hzpos (by linarith)
      _ = Real.log 3 + Real.log N := Real.log_mul (by norm_num) (by linarith)
      _ ≤ 2 * Real.log N := by
          have := Real.log_le_log (by norm_num : (0 : ℝ) < 3) (by linarith : (3 : ℝ) ≤ N)
          linarith
  have hlogU_le : Real.log U ≤ 2 * Real.log N := by
    have hUle : U ≤ 2 * N := by linarith [hTU, hT0N, hU.2]
    calc Real.log U ≤ Real.log (2 * N) := Real.log_le_log hUpos (by linarith)
      _ = Real.log 2 + Real.log N := Real.log_mul (by norm_num) (by linarith)
      _ ≤ 2 * Real.log N := by
          have := Real.log_le_log (by norm_num : (0 : ℝ) < 2) hN2
          linarith
  have hlogz_sq_le : Real.log z ^ 2 ≤ 4 * Real.log N ^ 2 := by
    have h1 := pow_le_pow_left₀ (Real.log_nonneg (by linarith : (1 : ℝ) ≤ z)) hlogz_le 2
    nlinarith
  have hlogU_sq_le : Real.log U ^ 2 ≤ 4 * Real.log N ^ 2 := by
    have h1 := pow_le_pow_left₀ (Real.log_nonneg (by linarith : (1 : ℝ) ≤ U)) hlogU_le 2
    nlinarith
  have hterm1 : z * Real.log z ^ 2 / U ≤ 12 * Real.log N ^ 2 := by
    calc z * Real.log z ^ 2 / U = (z / U) * Real.log z ^ 2 := by ring
      _ ≤ 3 * (4 * Real.log N ^ 2) :=
          mul_le_mul hxU_le hlogz_sq_le (sq_nonneg _) (by norm_num)
      _ = 12 * Real.log N ^ 2 := by ring
  have hterm3 : z * Real.log U ^ 2 / U ≤ 12 * Real.log N ^ 2 := by
    calc z * Real.log U ^ 2 / U = (z / U) * Real.log U ^ 2 := by ring
      _ ≤ 3 * (4 * Real.log N ^ 2) :=
          mul_le_mul hxU_le hlogU_sq_le (sq_nonneg _) (by norm_num)
      _ = 12 * Real.log N ^ 2 := by ring
  have hterm2 : Real.log z ≤ 2 * Real.log N ^ 2 := by
    have := hlogN1
    nlinarith [hlogz_le, sq_nonneg (Real.log N)]
  have hmain_bound : ‖(Chebyshev.psi z : ℂ) - (z : ℂ) +
      ∑ ρ ∈ FU, (analyticOrderNatAt riemannZeta ρ : ℂ) * (z : ℂ) ^ ρ / ρ‖ ≤
      A * (1 + Cg) * 26 * Real.log N ^ 2 := by
    have hmainU : ‖(Chebyshev.psi z : ℂ) - (z : ℂ) +
        ∑ ρ ∈ (LeanLab.DERZ1997.Decomp1529a.zetaZeros_finite U).toFinset,
          (LeanLab.DERZ1997.Decomp1529a.zetaMult ρ : ℂ) * (z : ℂ) ^ ρ / ρ‖ ≤
        A * (1 + Cg) * (z * Real.log z ^ 2 / U + Real.log z +
          z * Real.log U ^ 2 / U) := hmain
    have hmainU' : ‖(Chebyshev.psi z : ℂ) - (z : ℂ) +
        ∑ ρ ∈ FU, (analyticOrderNatAt riemannZeta ρ : ℂ) * (z : ℂ) ^ ρ / ρ‖ ≤
        A * (1 + Cg) * (z * Real.log z ^ 2 / U + Real.log z +
          z * Real.log U ^ 2 / U) := by
      simpa [LeanLab.DERZ1997.Decomp1529a.zetaMult, FU] using hmainU
    have hb1 : z * Real.log z ^ 2 / U + Real.log z + z * Real.log U ^ 2 / U ≤
        26 * Real.log N ^ 2 := by
      have := hlogN_sq_log
      nlinarith [hterm1, hterm2, hterm3, hlogN1]
    have hA1Cg : 0 ≤ A * (1 + Cg) := by
      have := hA0
      have := hCg.le
      positivity
    simpa [mul_assoc] using hmainU'.trans (mul_le_mul_of_nonneg_left hb1 hA1Cg)
  have hsplit := (Finset.sum_filter_add_sum_filter_not FU (fun ρ => |ρ.im| ≤ Y)
    (fun ρ => (analyticOrderNatAt riemannZeta ρ : ℂ) * (z : ℂ) ^ ρ / ρ)).symm
  have hsum_split : ∑ ρ ∈ FU, (analyticOrderNatAt riemannZeta ρ : ℂ) * (z : ℂ) ^ ρ / ρ =
      (∑ ρ ∈ FY, (analyticOrderNatAt riemannZeta ρ : ℂ) * (z : ℂ) ^ ρ / ρ) +
      ∑ ρ ∈ Bnd, (analyticOrderNatAt riemannZeta ρ : ℂ) * (z : ℂ) ^ ρ / ρ := by
    rw [hsplit, hAeq]
  refine ⟨FY, hFY_zeta, ?_⟩
  have heq : (Chebyshev.psi z : ℂ) - (z : ℂ) +
      ∑ ρ ∈ FY, (analyticOrderNatAt riemannZeta ρ : ℂ) * (z : ℂ) ^ ρ / ρ =
      ((Chebyshev.psi z : ℂ) - (z : ℂ) +
        ∑ ρ ∈ FU, (analyticOrderNatAt riemannZeta ρ : ℂ) * (z : ℂ) ^ ρ / ρ) -
      ∑ ρ ∈ Bnd, (analyticOrderNatAt riemannZeta ρ : ℂ) * (z : ℂ) ^ ρ / ρ := by
    rw [hsum_split]; ring
  rw [heq]
  calc ‖((Chebyshev.psi z : ℂ) - (z : ℂ) +
        ∑ ρ ∈ FU, (analyticOrderNatAt riemannZeta ρ : ℂ) * (z : ℂ) ^ ρ / ρ) -
      ∑ ρ ∈ Bnd, (analyticOrderNatAt riemannZeta ρ : ℂ) * (z : ℂ) ^ ρ / ρ‖
      ≤ ‖(Chebyshev.psi z : ℂ) - (z : ℂ) +
          ∑ ρ ∈ FU, (analyticOrderNatAt riemannZeta ρ : ℂ) * (z : ℂ) ^ ρ / ρ‖ +
        ‖∑ ρ ∈ Bnd, (analyticOrderNatAt riemannZeta ρ : ℂ) * (z : ℂ) ^ ρ / ρ‖ :=
          norm_sub_le _ _
    _ ≤ A * (1 + Cg) * 26 * Real.log N ^ 2 + 6 * Ab * Real.log N ^ 2 := by
        linarith [hmain_bound, hband_norm]
    _ ≤ C * Real.log N ^ 2 := by
        have hA0' := hA0
        have hCg0 := hCg.le
        have hAb0 := hAb
        have hlog2pos : 0 ≤ Real.log N ^ 2 := sq_nonneg _
        dsimp [C]
        nlinarith [hA0', hCg0, hAb0, hlog2pos]

end K7q2_BlockE


/-! ### Block E2 k7q2: zeta explicit formula at integer x by right limit -/
section K7q2_BlockE2
open Complex Filter Topology Set MeasureTheory
open LeanLab.DERZ1997.Decomp1529a

set_option maxHeartbeats 2000000 in
private theorem zeta_explicit_formula_k7q2 :
    ∃ C N0 : ℝ, 0 < C ∧
      ∀ N Y : ℝ, N0 ≤ N → 2 ≤ Y → Y ≤ N →
        ∀ x : ℝ, 4 ≤ x → x ≤ 2 * Y →
        ∃ F : Finset ℂ,
          (∀ ρ : ℂ, ρ ∈ F ↔ riemannZeta ρ = 0 ∧
            0 < ρ.re ∧ ρ.re < 1 ∧ |ρ.im| ≤ Y) ∧
          ‖(Chebyshev.psi x : ℂ) - (x : ℂ) +
            ∑ ρ ∈ F, (analyticOrderNatAt riemannZeta ρ : ℂ) *
              (x : ℂ) ^ ρ / ρ‖ ≤ C * Real.log N ^ 2 := by
  obtain ⟨C, N0, hC, hnum⟩ := zeta_nonint_k7q2
  refine ⟨C, N0, hC, ?_⟩
  intro N Y hN hY hYN x hx4 hxle
  by_cases hnat : ∃ m : ℕ, (m : ℝ) = x
  · obtain ⟨m, hm⟩ := hnat
    have hxm : (m : ℝ) = x := hm
    have hm4 : (4 : ℝ) ≤ (m : ℝ) := by rw [hxm]; exact hx4
    have hmle : (m : ℝ) ≤ 2 * Y := by rw [hxm]; exact hxle
    let Fz : Finset ℂ := (LeanLab.DERZ1997.Decomp1529a.zetaZeros_finite Y).toFinset
    have hFz : ∀ ρ : ℂ, ρ ∈ Fz ↔ riemannZeta ρ = 0 ∧
        0 < ρ.re ∧ ρ.re < 1 ∧ |ρ.im| ≤ Y := by
      intro ρ
      dsimp [Fz]
      rw [Set.Finite.mem_toFinset]
      rfl
    refine ⟨Fz, hFz, ?_⟩
    let f : ℝ → ℝ := fun y =>
      ‖(Chebyshev.psi (m : ℝ) : ℂ) - (y : ℂ) +
        ∑ ρ ∈ Fz, (analyticOrderNatAt riemannZeta ρ : ℂ) * (y : ℂ) ^ ρ / ρ‖
    have hm_pos : (0 : ℝ) < (m : ℝ) := by linarith
    have hpow (ρ : ℂ) : ContinuousAt (fun y : ℝ => (y : ℂ) ^ ρ) (m : ℝ) :=
      (continuousAt_cpow_const (Complex.ofReal_mem_slitPlane.mpr hm_pos)).comp
        Complex.continuous_ofReal.continuousAt
    have hsumcont : ContinuousAt (fun y : ℝ => ∑ ρ ∈ Fz,
        (analyticOrderNatAt riemannZeta ρ : ℂ) * (y : ℂ) ^ ρ / ρ) (m : ℝ) := by
      apply tendsto_finsetSum Fz
      intro ρ hρ
      exact (continuousAt_const.mul (hpow ρ)).div_const ρ
    have hfcont : ContinuousAt f (m : ℝ) :=
      ((continuousAt_const.sub Complex.continuous_ofReal.continuousAt).add hsumcont).norm
    have hlimit : f (m : ℝ) ≤ C * Real.log N ^ 2 := by
      apply le_of_tendsto_of_tendsto (b := 𝓝[>] (m : ℝ))
        (hfcont.tendsto.mono_left inf_le_left) (continuousAt_const.tendsto.mono_left inf_le_left)
      filter_upwards [Ioo_mem_nhdsGT (show (m : ℝ) < (m : ℝ) + 1 by linarith)] with y hy
      have hy_gt : (m : ℝ) < y := hy.1
      have hy_lt : y < (m : ℝ) + 1 := hy.2
      have hy4 : (4 : ℝ) ≤ y := by linarith
      have hyzle : y ≤ 2 * Y + 1 := by linarith
      have hyn : ∀ n : ℕ, (n : ℝ) ≠ y := by
        intro n hn
        have h1 : (m : ℝ) < (n : ℝ) := by
          rw [hn]; exact hy_gt
        have h2 : (n : ℝ) < (m : ℝ) + 1 := by
          rw [hn]; exact hy_lt
        have h1n : m < n := by exact_mod_cast h1
        have h2n : n < m + 1 := by exact_mod_cast h2
        omega
      obtain ⟨Fy, hFy, hb⟩ := hnum N Y hN hY hYN y hy4 hyzle hyn
      have hfloor : ⌊y⌋₊ = m :=
        (Nat.floor_eq_iff (by linarith [Nat.cast_nonneg (α := ℝ) m])).mpr ⟨hy_gt.le, hy_lt⟩
      have hpsi : Chebyshev.psi y = Chebyshev.psi (m : ℝ) := by
        rw [Chebyshev.psi_eq_psi_coe_floor, hfloor]
      have hFyEq : Fy = Fz := by
        apply Finset.ext
        intro ρ
        rw [hFy ρ, hFz ρ]
      rw [hpsi, hFyEq] at hb
      simpa [f] using hb
    have hgoal : f (m : ℝ) =
        ‖(Chebyshev.psi x : ℂ) - (x : ℂ) +
          ∑ ρ ∈ Fz, (analyticOrderNatAt riemannZeta ρ : ℂ) * (x : ℂ) ^ ρ / ρ‖ := by
      rw [← hxm]
    rw [hgoal] at hlimit
    exact hlimit
  · have hxn : ∀ n : ℕ, (n : ℝ) ≠ x := fun n hn => hnat ⟨n, hn⟩
    exact hnum N Y hN hY hYN x hx4 (by linarith) hxn

end K7q2_BlockE2


/-! ### Block F k7q2: assembly of `explicit_formula_input` -/
section K7q2_BlockF
open Complex Filter Topology Set MeasureTheory


private lemma isPrimePow_dvd_log_r8v3q {n q X : ℕ} (hn : IsPrimePow n)
    (hnX : n ≤ X) (hcop : ¬ Nat.Coprime n q) : n ∣ q ^ Nat.log 2 X := by
  obtain ⟨p, k, hp, hk, rfl⟩ := ((isPrimePow_nat_iff n).mp hn)
  have hpd : p ∣ q := by
    by_contra h
    exact hcop (Nat.Coprime.pow_left k (hp.coprime_iff_not_dvd.mpr h))
  have hkX : k ≤ Nat.log 2 X :=
    Nat.le_log_of_pow_le (by norm_num) ((Nat.pow_le_pow_left hp.two_le k).trans hnX)
  exact (pow_dvd_pow_of_dvd hpd k).trans (pow_dvd_pow _ hkX)

private lemma noncoprime_mangoldt_mass_r8v3q {q X : ℕ} (hq : 1 ≤ q) :
    (∑ n ∈ (Finset.Icc 1 X).filter (fun n => ¬ Nat.Coprime n q),
      ArithmeticFunction.vonMangoldt n) ≤ (Nat.log 2 X : ℝ) * Real.log q := by
  classical
  have hq0 : q ^ Nat.log 2 X ≠ 0 := pow_ne_zero _ (by omega)
  calc
    _ = ∑ n ∈ ((Finset.Icc 1 X).filter (fun n => ¬ Nat.Coprime n q)).filter
        (fun n => IsPrimePow n), ArithmeticFunction.vonMangoldt n := by
      symm
      apply Finset.sum_filter_of_ne
      intro n hn
      exact ArithmeticFunction.vonMangoldt_ne_zero_iff.mp
    _ ≤ ∑ n ∈ (q ^ Nat.log 2 X).divisors, ArithmeticFunction.vonMangoldt n := by
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro n hn
        obtain ⟨hn, hpp⟩ := Finset.mem_filter.mp hn
        obtain ⟨hn, hcop⟩ := Finset.mem_filter.mp hn
        exact Nat.mem_divisors.mpr
          ⟨isPrimePow_dvd_log_r8v3q hpp (Finset.mem_Icc.mp hn).2 hcop, hq0⟩
      · intro n _ _
        exact ArithmeticFunction.vonMangoldt_nonneg
    _ = _ := by rw [ArithmeticFunction.vonMangoldt_sum, Nat.cast_pow, Real.log_pow]

private lemma noncoprime_mangoldt_log_r8v3q {q n X : ℕ} (hq : 1 ≤ q) (hn : 1 ≤ n)
    (hnX : n ≤ X) (hqX : q ≤ X) :
    (∑ m ∈ (Finset.Icc 1 n).filter (fun m => ¬ Nat.Coprime m q),
      ArithmeticFunction.vonMangoldt m) ≤ Real.log X ^ 2 / Real.log 2 := by
  have hX : (1 : ℝ) ≤ X := by exact_mod_cast (hq.trans hqX)
  have hlog : 0 ≤ Real.log (X : ℝ) := Real.log_nonneg hX
  have hqlog : 0 ≤ Real.log (q : ℝ) := Real.log_nonneg (by exact_mod_cast hq)
  have hlogq : Real.log (q : ℝ) ≤ Real.log X := Real.log_le_log
    (by exact_mod_cast (by omega : 0 < q)) (by exact_mod_cast hqX)
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hnatlog : (Nat.log 2 n : ℝ) ≤ Real.log X / Real.log 2 := by
    have hh : (Nat.log 2 n : ℝ) ≤ Real.log n / Real.log 2 := by
      simpa only [Real.logb, Nat.cast_ofNat] using Real.natLog_le_logb n 2
    exact hh.trans (div_le_div_of_nonneg_right (Real.log_le_log
      (by exact_mod_cast (by omega : 0 < n)) (by exact_mod_cast hnX)) hlog2.le)
  calc
    _ ≤ (Nat.log 2 n : ℝ) * Real.log q := noncoprime_mangoldt_mass_r8v3q hq
    _ ≤ (Real.log X / Real.log 2) * Real.log X :=
      mul_le_mul hnatlog hlogq hqlog (by positivity)
    _ = _ := by ring

private theorem character_changeLevel_sum_r8v3q {r q : ℕ} (hd : r ∣ q)
    (χ : DirichletCharacter ℂ r) (s : Finset ℕ) (c : ℕ → ℂ) :
    ‖(∑ n ∈ s, c n * DirichletCharacter.changeLevel hd χ (n : ZMod q)) -
      ∑ n ∈ s, c n * χ (n : ZMod r)‖ ≤
        ∑ n ∈ s.filter (fun n => ¬ Nat.Coprime n q), ‖c n‖ := by
  classical
  rw [← Finset.sum_sub_distrib]
  apply (norm_sum_le _ _).trans
  rw [Finset.sum_filter]
  apply Finset.sum_le_sum
  intro n hn
  by_cases hcop : Nat.Coprime n q
  · have he : DirichletCharacter.changeLevel hd χ (n : ZMod q) = χ (n : ZMod r) := by
      simpa only [Int.cast_natCast] using DirichletCharacter.changeLevel_eq_cast_of_dvd'
        χ hd (Nat.isCoprime_iff_coprime.mpr hcop)
    simp [hcop, he]
  · have he : DirichletCharacter.changeLevel hd χ (n : ZMod q) = 0 :=
      MulChar.map_nonunit _ (fun h => hcop ((ZMod.isUnit_iff_coprime n q).mp h))
    simp only [hcop, not_false_eq_true, ite_true, he, mul_zero, zero_sub, norm_neg, norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (DirichletCharacter.norm_le_one χ _)

private theorem psi_changeLevel_bound_r8v3q {r q : ℕ} (hd : r ∣ q)
    (χ : DirichletCharacter ℂ r) (n X : ℕ) (hq : 1 ≤ q)
    (hn : 1 ≤ n) (hnX : n ≤ X) (hqX : q ≤ X) :
    ‖(∑ k ∈ Finset.range (n + 1), (ArithmeticFunction.vonMangoldt k : ℂ) *
        DirichletCharacter.changeLevel hd χ (k : ZMod q)) -
      ∑ k ∈ Finset.range (n + 1), (ArithmeticFunction.vonMangoldt k : ℂ) *
        χ (k : ZMod r)‖ ≤ Real.log X ^ 2 / Real.log 2 := by
  have hb := character_changeLevel_sum_r8v3q hd χ (Finset.range (n + 1))
    (fun k => (ArithmeticFunction.vonMangoldt k : ℂ))
  have he : (∑ k ∈ (Finset.range (n + 1)).filter (fun k => ¬ Nat.Coprime k q),
      ‖(ArithmeticFunction.vonMangoldt k : ℂ)‖) =
      ∑ k ∈ (Finset.Icc 1 n).filter (fun k => ¬ Nat.Coprime k q),
        ArithmeticFunction.vonMangoldt k := by
    simp_rw [Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
    symm
    apply Finset.sum_subset
    · intro k hk
      obtain ⟨hk, hcop⟩ := Finset.mem_filter.mp hk
      have hh := Finset.mem_Icc.mp hk
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hcop⟩
    · intro k hk hnot
      obtain ⟨hk, hcop⟩ := Finset.mem_filter.mp hk
      have h0 : k = 0 := by
        simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_range] at hk hnot
        omega
      subst k
      simp
  rw [he] at hb
  exact hb.trans (noncoprime_mangoldt_log_r8v3q hq hn hnX hqX)

set_option maxHeartbeats 2000000 in
private theorem explicit_formula_assembly_k7q2 :
    CharacterExplicitFormula := by
  intro B hB
  obtain ⟨Cp, Np, hCp, hprimf⟩ := primitive_explicit_formula_k7q2 hB
  obtain ⟨Cz, Nz, hCz, hzetaf⟩ := zeta_explicit_formula_k7q2
  let C : ℝ := Cp + Cz + 100
  have hCpos : 0 < C := by
    dsimp [C]
    linarith
  refine ⟨C, max (max Np Nz) (Real.exp (max 4 (64 * B ^ 2))), hCpos, ?_⟩
  intro N Y hN hY hYN q hq hqY χ hgoodχ
  haveI : NeZero q := hq
  have hNp : Np ≤ N :=
    le_trans (le_trans (le_max_left Np Nz) (le_max_left _ _)) hN
  have hNz : Nz ≤ N :=
    le_trans (le_trans (le_max_right Np Nz) (le_max_left _ _)) hN
  have hNdelta : Real.exp (max 4 (64 * B ^ 2)) ≤ N :=
    le_trans (le_max_right _ _) hN
  have hNpos : (0 : ℝ) < N := lt_of_lt_of_le (Real.exp_pos _) hNdelta
  have hlogNge : max 4 (64 * B ^ 2) ≤ Real.log N :=
    (Real.le_log_iff_exp_le hNpos).mpr hNdelta
  have hlogN4 : (4 : ℝ) ≤ Real.log N := le_trans (le_max_left _ _) hlogNge
  have hlogN64 : 64 * B ^ 2 ≤ Real.log N := le_trans (le_max_right _ _) hlogNge
  have hlogNpos : (0 : ℝ) < Real.log N := by linarith
  have hlogN1 : (1 : ℝ) ≤ Real.log N := by linarith
  have hsqrt_ge : 8 * B ≤ Real.sqrt (Real.log N) := by
    have hsq : (8 * B) ^ 2 ≤ Real.log N := by
      have : (8 * B) ^ 2 = 64 * B ^ 2 := by ring
      linarith
    have h1 : Real.sqrt ((8 * B) ^ 2) ≤ Real.sqrt (Real.log N) := Real.sqrt_le_sqrt hsq
    have h2 : Real.sqrt ((8 * B) ^ 2) = 8 * B := Real.sqrt_sq (by positivity)
    linarith
  have hloglog_le : Real.log (Real.log N) ≤ 2 * Real.sqrt (Real.log N) := by
    have h := Real.log_le_rpow_div (by linarith : (0 : ℝ) ≤ Real.log N)
      (by norm_num : (0 : ℝ) < 1 / 2)
    rw [Real.sqrt_eq_rpow]
    have : Real.log N ^ (1 / 2 : ℝ) / (1 / 2 : ℝ) =
        2 * Real.log N ^ (1 / 2 : ℝ) := by ring
    linarith
  have hratio_le : Real.log (Real.log N) / Real.log N ≤ 1 / (4 * B) := by
    have hsqrtpos : 0 < Real.sqrt (Real.log N) := Real.sqrt_pos.mpr hlogNpos
    have hlogN_sq : Real.log N = (Real.sqrt (Real.log N)) ^ 2 :=
      (Real.sq_sqrt hlogNpos.le).symm
    calc Real.log (Real.log N) / Real.log N
        ≤ (2 * Real.sqrt (Real.log N)) / Real.log N :=
          div_le_div_of_nonneg_right hloglog_le hlogNpos.le
      _ = 2 / Real.sqrt (Real.log N) := by
          set s := Real.sqrt (Real.log N) with hs_def
          have hs : Real.log N = s * s := by
            rw [hs_def, ← sq]
            exact (Real.sq_sqrt hlogNpos.le).symm
          have hspos : 0 < s := by rw [hs_def]; exact hsqrtpos
          change (2 * s) / Real.log N = 2 / s
          rw [hs]
          field_simp [hspos.ne']
      _ ≤ 2 / (8 * B) := by
          apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
          exact hsqrt_ge
      _ = 1 / (4 * B) := by
          field_simp
          ring
  have hdelta_le : 2 * B * Real.log (Real.log N) / Real.log N ≤ 1 / 2 := by
    have he : 2 * B * Real.log (Real.log N) / Real.log N =
        (2 * B) * (Real.log (Real.log N) / Real.log N) := by
      field_simp
    rw [he]
    have h1 := mul_le_mul_of_nonneg_left hratio_le (by positivity : (0 : ℝ) ≤ 2 * B)
    have h2 : (2 * B) * (1 / (4 * B)) = 1 / 2 := by field_simp; ring
    linarith
  have hqN : (q : ℝ) ≤ N := le_trans hqY hYN
  have hqpos : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  intro x hx4 hxle
  by_cases hchi : χ = 1
  · subst χ
    obtain ⟨Fz, hFz, hzb⟩ := hzetaf N Y hNz hY hYN x hx4 hxle
    have hFcond : ∀ ρ : ℂ, ρ ∈ Fz ↔
        DirichletCharacter.LFunction (1 : DirichletCharacter ℂ q) ρ = 0 ∧
          0 < ρ.re ∧ ρ.re < 1 ∧ |ρ.im| ≤ Y := by
      intro ρ
      rw [hFz ρ]
      constructor
      · rintro ⟨hz, h0, h1, hle⟩
        exact ⟨(LeanLab.DERZ1997.Decomp574b.principal_zero_data574 (q := q) h0 h1).1.mpr hz,
          h0, h1, hle⟩
      · rintro ⟨hL, h0, h1, hle⟩
        exact ⟨(LeanLab.DERZ1997.Decomp574b.principal_zero_data574 (q := q) h0 h1).1.mp hL,
          h0, h1, hle⟩
    have hsum_zero : ∑ ρ ∈ Fz,
        (LeanLab.LanguascoPerelli1996.mult (1 : DirichletCharacter ℂ q) ρ : ℂ) *
          (x : ℂ) ^ ρ / ρ =
        ∑ ρ ∈ Fz, (analyticOrderNatAt riemannZeta ρ : ℂ) * (x : ℂ) ^ ρ / ρ := by
      apply Finset.sum_congr rfl
      intro ρ hρ
      obtain ⟨hz, h0, h1, hle⟩ := (hFz ρ).mp hρ
      have hm := (LeanLab.DERZ1997.Decomp574b.principal_zero_data574 (q := q) h0 h1).2
      have hm' : analyticOrderNatAt
          (DirichletCharacter.LFunction (1 : DirichletCharacter ℂ q)) ρ =
          analyticOrderNatAt riemannZeta ρ := by
        simpa [LeanLab.DERZ1997.Decomp1529a.LMult, LeanLab.DERZ1997.Decomp1529a.zetaMult]
          using hm
      simp only [LeanLab.LanguascoPerelli1996.mult]
      rw [hm']
    have hsum_form :
        (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (Λ n : ℂ) * (1 : DirichletCharacter ℂ q) n) =
        (∑ n ∈ Finset.Ioc 0 ⌊x⌋₊,
          (1 : DirichletCharacter ℂ q) (n : ZMod q) * (Λ n : ℂ)) := by
      rw [show Finset.Icc 1 ⌊x⌋₊ = Finset.Ioc 0 ⌊x⌋₊ by ext m; simp; omega]
      apply Finset.sum_congr rfl
      intro n hn
      ring
    have hpsi_err := LeanLab.DERZ1997.Decomp574b.principal_psi_error574 (q := q) (x := x)
      (by linarith : (1 : ℝ) ≤ x)
    have hlogx_le : Real.log x ≤ 2 * Real.log N := by
      have hx2N : x ≤ 2 * N := by linarith
      calc Real.log x ≤ Real.log (2 * N) := Real.log_le_log (by linarith) hx2N
        _ = Real.log 2 + Real.log N := Real.log_mul (by norm_num) (by linarith)
        _ ≤ 2 * Real.log N := by
            have := Real.log_le_log (by norm_num : (0 : ℝ) < 2)
              (by linarith : (2 : ℝ) ≤ N)
            linarith
    have hlogq_le : Real.log (q : ℝ) ≤ Real.log N :=
      Real.log_le_log hqpos hqN
    have hlogx_nn : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
    have hq1R : (1 : ℝ) ≤ (q : ℝ) := by
      exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
    have hlogq_nn : 0 ≤ Real.log (q : ℝ) := Real.log_nonneg hq1R
    have hprinc_err : Real.log (q : ℝ) / Real.log 2 * Real.log x ≤
        100 * Real.log N ^ 2 := by
      have hmul : Real.log (q : ℝ) * Real.log x ≤ Real.log N * (2 * Real.log N) :=
        mul_le_mul hlogq_le hlogx_le hlogx_nn hlogNpos.le
      have hdiv : (Real.log (q : ℝ) * Real.log x) / Real.log 2 ≤
          (Real.log N * (2 * Real.log N)) / Real.log 2 :=
        div_le_div_of_nonneg_right hmul (Real.log_pos (by norm_num)).le
      have hlog2gt : (0.69 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
      have hcoef : (2 : ℝ) / Real.log 2 ≤ 100 := by
        rw [div_le_iff₀ (Real.log_pos (by norm_num))]
        linarith
      calc Real.log (q : ℝ) / Real.log 2 * Real.log x
          = (Real.log (q : ℝ) * Real.log x) / Real.log 2 := by ring
        _ ≤ (Real.log N * (2 * Real.log N)) / Real.log 2 := hdiv
        _ = (2 / Real.log 2) * Real.log N ^ 2 := by ring
        _ ≤ 100 * Real.log N ^ 2 :=
            mul_le_mul_of_nonneg_right hcoef (sq_nonneg _)
    refine ⟨Fz, hFcond, ?_⟩
    rw [if_pos rfl]
    rw [hsum_form]
    rw [hsum_zero]
    have heq : (∑ n ∈ Finset.Ioc 0 ⌊x⌋₊,
          (1 : DirichletCharacter ℂ q) (n : ZMod q) * (Λ n : ℂ)) - (x : ℂ) +
        ∑ ρ ∈ Fz, (analyticOrderNatAt riemannZeta ρ : ℂ) * (x : ℂ) ^ ρ / ρ =
        ((∑ n ∈ Finset.Ioc 0 ⌊x⌋₊,
            (1 : DirichletCharacter ℂ q) (n : ZMod q) * (Λ n : ℂ)) -
          (Chebyshev.psi x : ℂ)) +
        ((Chebyshev.psi x : ℂ) - (x : ℂ) +
          ∑ ρ ∈ Fz, (analyticOrderNatAt riemannZeta ρ : ℂ) * (x : ℂ) ^ ρ / ρ) := by
      ring
    rw [heq]
    calc ‖((∑ n ∈ Finset.Ioc 0 ⌊x⌋₊,
            (1 : DirichletCharacter ℂ q) (n : ZMod q) * (Λ n : ℂ)) -
          (Chebyshev.psi x : ℂ)) +
        ((Chebyshev.psi x : ℂ) - (x : ℂ) +
          ∑ ρ ∈ Fz, (analyticOrderNatAt riemannZeta ρ : ℂ) * (x : ℂ) ^ ρ / ρ)‖
        ≤ ‖(∑ n ∈ Finset.Ioc 0 ⌊x⌋₊,
            (1 : DirichletCharacter ℂ q) (n : ZMod q) * (Λ n : ℂ)) -
          (Chebyshev.psi x : ℂ)‖ +
          ‖(Chebyshev.psi x : ℂ) - (x : ℂ) +
            ∑ ρ ∈ Fz, (analyticOrderNatAt riemannZeta ρ : ℂ) * (x : ℂ) ^ ρ / ρ‖ :=
          norm_add_le _ _
      _ ≤ Real.log (q : ℝ) / Real.log 2 * Real.log x + Cz * Real.log N ^ 2 :=
          add_le_add hpsi_err hzb
      _ ≤ C * Real.log N ^ 2 := by
          have hCp0 : 0 ≤ Cp := hCp.le
          have hCz0 : 0 ≤ Cz := hCz.le
          dsimp [C]
          nlinarith [hprinc_err, hCp0, hCz0, sq_nonneg (Real.log N)]
  · -- nonprincipal character, reduce to its primitive inducing character
    let r : ℕ := χ.conductor
    haveI : NeZero r := ⟨χ.conductor_ne_zero⟩
    have hd : r ∣ q := χ.conductor_dvd_level
    let χs : DirichletCharacter ℂ r := χ.primitiveCharacter
    have hprim_s : χs.IsPrimitive := χ.primitiveCharacter_isPrimitive
    have hchange : DirichletCharacter.changeLevel hd χs = χ :=
      χ.changeLevel_primitiveCharacter
    have hne_s : χs ≠ 1 := by
      intro hs
      apply hchi
      rw [← hchange, hs, DirichletCharacter.changeLevel_one]
    have hrq : r ≤ q := Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne q)) hd
    have hqr : (r : ℝ) ≤ Y := by
      have h1 : (r : ℝ) ≤ (q : ℝ) := by exact_mod_cast hrq
      exact le_trans h1 hqY
    have hgood_s : ∀ ρ : ℂ, (χs ≠ 1 ∨ ρ ≠ 1) →
        1 - 2 * B * Real.log (Real.log N) / Real.log N ≤ ρ.re →
        ρ.re ≤ 1 → |ρ.im| ≤ Y → DirichletCharacter.LFunction χs ρ ≠ 0 := by
      intro ρ _ hre hle him hzero
      by_cases hlt : ρ.re < 1
      · have h0 : 0 < ρ.re := by linarith
        have hLchange : DirichletCharacter.LFunction χ ρ = 0 := by
          have hiff := LeanLab.BhowmikGrimmelt2026.character_zero_changeLevel508 hd χs h0 hlt
          rw [hchange] at hiff
          exact hiff.mpr hzero
        exact hgoodχ ρ (Or.inl hchi) hre hle him hLchange
      · have hre1 : ρ.re = 1 := le_antisymm hle (le_of_not_gt hlt)
        have h1le : (1 : ℝ) ≤ ρ.re := by linarith
        exact (DirichletCharacter.LFunction_ne_zero_of_one_le_re χs (Or.inl hne_s) h1le) hzero
    obtain ⟨F, hFstar, hbstar⟩ :=
      hprimf N Y hNp hY hYN r χs hprim_s hne_s hqr hgood_s x hx4 hxle
    have hFχ : ∀ ρ : ℂ, ρ ∈ F ↔
        DirichletCharacter.LFunction χ ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧ |ρ.im| ≤ Y := by
      intro ρ
      rw [hFstar ρ]
      constructor
      · rintro ⟨hz, h0, h1, hle⟩
        have hiff := LeanLab.BhowmikGrimmelt2026.character_zero_changeLevel508 hd χs h0 h1
        rw [hchange] at hiff
        exact ⟨hiff.mpr hz, h0, h1, hle⟩
      · rintro ⟨hz, h0, h1, hle⟩
        have hiff := LeanLab.BhowmikGrimmelt2026.character_zero_changeLevel508 hd χs h0 h1
        rw [hchange] at hiff
        exact ⟨hiff.mp hz, h0, h1, hle⟩
    have hsum_zero : ∑ ρ ∈ F,
        (LeanLab.LanguascoPerelli1996.mult χ ρ : ℂ) * (x : ℂ) ^ ρ / ρ =
        ∑ ρ ∈ F, (analyticOrderNatAt (DirichletCharacter.LFunction χs) ρ : ℂ) *
          (x : ℂ) ^ ρ / ρ := by
      apply Finset.sum_congr rfl
      intro ρ hρ
      obtain ⟨hz, h0, h1, hle⟩ := (hFstar ρ).mp hρ
      have hm := LeanLab.BhowmikGrimmelt2026.character_mult_changeLevel508 hd χs h0 h1
      rw [hchange] at hm
      have hm' : analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ =
          analyticOrderNatAt (DirichletCharacter.LFunction χs) ρ := by
        simpa [LeanLab.BhowmikGrimmelt2026.mult] using hm
      simp only [LeanLab.LanguascoPerelli1996.mult]
      rw [hm']
    let n : ℕ := ⌊x⌋₊
    have hn4 : 4 ≤ n := by
      apply Nat.le_floor
      exact hx4
    have hn1 : 1 ≤ n := by omega
    have hnpos : (0 : ℝ) < x := by linarith
    have hnR : (n : ℝ) ≤ x := Nat.floor_le hnpos.le
    let X : ℕ := max q n
    have hqX : q ≤ X := le_max_left _ _
    have hnX : n ≤ X := le_max_right _ _
    have hXpos : 0 < X := by
      have : 0 < q := Nat.pos_of_ne_zero (NeZero.ne q)
      omega
    have hXr : (X : ℝ) ≤ 2 * N := by
      have hq2 : (q : ℝ) ≤ 2 * N := by linarith
      have hn2 : (n : ℝ) ≤ 2 * N := by linarith
      have hXcast : (X : ℝ) = max (q : ℝ) (n : ℝ) := by
        dsimp [X]
        exact Nat.cast_max q n
      rw [hXcast]
      exact max_le hq2 hn2
    have hdiff := psi_changeLevel_bound_r8v3q hd χs n X
      (Nat.pos_of_ne_zero (NeZero.ne q)) hn1 hnX hqX
    have hSχ_range : (∑ k ∈ Finset.range (n + 1),
        (Λ k : ℂ) * DirichletCharacter.changeLevel hd χs (k : ZMod q)) =
        ∑ k ∈ Finset.Icc 1 n, (Λ k : ℂ) * χ k := by
      rw [show Finset.range (n + 1) = insert 0 (Finset.Icc 1 n) by ext k; simp; omega]
      rw [Finset.sum_insert (by simp)]
      have hΛ0 : (Λ 0 : ℂ) = 0 := by simp [ArithmeticFunction.vonMangoldt_apply]
      rw [hΛ0, zero_mul, zero_add]
      apply Finset.sum_congr rfl
      intro k hk
      rw [hchange]
    have hSs_range : (∑ k ∈ Finset.range (n + 1),
        (Λ k : ℂ) * χs (k : ZMod r)) =
        ∑ k ∈ Finset.Icc 1 n, (Λ k : ℂ) * χs k := by
      rw [show Finset.range (n + 1) = insert 0 (Finset.Icc 1 n) by ext k; simp; omega]
      rw [Finset.sum_insert (by simp)]
      have hΛ0 : (Λ 0 : ℂ) = 0 := by simp [ArithmeticFunction.vonMangoldt_apply]
      rw [hΛ0, zero_mul, zero_add]
    have hdiff' : ‖(∑ k ∈ Finset.Icc 1 n, (Λ k : ℂ) * χ k) -
        (∑ k ∈ Finset.Icc 1 n, (Λ k : ℂ) * χs k)‖ ≤
        Real.log X ^ 2 / Real.log 2 := by
      have hd0 := hdiff
      rw [hSχ_range, hSs_range] at hd0
      exact hd0
    have hlogX_le : Real.log (X : ℝ) ≤ 2 * Real.log N := by
      have hXposR : (0 : ℝ) < X := by exact_mod_cast hXpos
      calc Real.log (X : ℝ) ≤ Real.log (2 * N) :=
            Real.log_le_log hXposR (by linarith)
        _ = Real.log 2 + Real.log N := Real.log_mul (by norm_num) (by linarith)
        _ ≤ 2 * Real.log N := by
            have := Real.log_le_log (by norm_num : (0 : ℝ) < 2)
              (by linarith : (2 : ℝ) ≤ N)
            linarith
    have hdiff_bd : Real.log X ^ 2 / Real.log 2 ≤ 100 * Real.log N ^ 2 := by
      have hX1 : (1 : ℝ) ≤ (X : ℝ) := by
        have h1 : (1 : ℕ) ≤ X := by omega
        exact_mod_cast h1
      have hlogX_nn : 0 ≤ Real.log (X : ℝ) := Real.log_nonneg hX1
      have hsq : Real.log X ^ 2 ≤ 4 * Real.log N ^ 2 := by
        have h1 := pow_le_pow_left₀ hlogX_nn hlogX_le 2
        nlinarith
      have hdiv : Real.log X ^ 2 / Real.log 2 ≤ (4 * Real.log N ^ 2) / Real.log 2 :=
        div_le_div_of_nonneg_right hsq (Real.log_pos (by norm_num)).le
      have hcoef : (4 : ℝ) / Real.log 2 ≤ 100 := by
        rw [div_le_iff₀ (Real.log_pos (by norm_num))]
        linarith [Real.log_two_gt_d9]
      calc Real.log X ^ 2 / Real.log 2
          ≤ (4 * Real.log N ^ 2) / Real.log 2 := hdiv
        _ = (4 / Real.log 2) * Real.log N ^ 2 := by ring
        _ ≤ 100 * Real.log N ^ 2 :=
            mul_le_mul_of_nonneg_right hcoef (sq_nonneg _)
    refine ⟨F, hFχ, ?_⟩
    have hmain0 : (if χ = 1 then (x : ℂ) else 0) = 0 := by simp [hchi]
    rw [hmain0, sub_zero]
    rw [hsum_zero]
    have heq : (∑ k ∈ Finset.Icc 1 ⌊x⌋₊, (Λ k : ℂ) * χ k) +
        ∑ ρ ∈ F, (analyticOrderNatAt (DirichletCharacter.LFunction χs) ρ : ℂ) *
          (x : ℂ) ^ ρ / ρ =
        ((∑ k ∈ Finset.Icc 1 ⌊x⌋₊, (Λ k : ℂ) * χ k) -
          (∑ k ∈ Finset.Icc 1 ⌊x⌋₊, (Λ k : ℂ) * χs k)) +
        ((∑ k ∈ Finset.Icc 1 ⌊x⌋₊, (Λ k : ℂ) * χs k) +
          ∑ ρ ∈ F, (analyticOrderNatAt (DirichletCharacter.LFunction χs) ρ : ℂ) *
            (x : ℂ) ^ ρ / ρ) := by
      ring
    rw [heq]
    calc ‖((∑ k ∈ Finset.Icc 1 ⌊x⌋₊, (Λ k : ℂ) * χ k) -
          (∑ k ∈ Finset.Icc 1 ⌊x⌋₊, (Λ k : ℂ) * χs k)) +
        ((∑ k ∈ Finset.Icc 1 ⌊x⌋₊, (Λ k : ℂ) * χs k) +
          ∑ ρ ∈ F, (analyticOrderNatAt (DirichletCharacter.LFunction χs) ρ : ℂ) *
            (x : ℂ) ^ ρ / ρ)‖
        ≤ ‖(∑ k ∈ Finset.Icc 1 ⌊x⌋₊, (Λ k : ℂ) * χ k) -
          (∑ k ∈ Finset.Icc 1 ⌊x⌋₊, (Λ k : ℂ) * χs k)‖ +
          ‖(∑ k ∈ Finset.Icc 1 ⌊x⌋₊, (Λ k : ℂ) * χs k) +
            ∑ ρ ∈ F, (analyticOrderNatAt (DirichletCharacter.LFunction χs) ρ : ℂ) *
              (x : ℂ) ^ ρ / ρ‖ :=
          norm_add_le _ _
      _ ≤ Real.log X ^ 2 / Real.log 2 + Cp * Real.log N ^ 2 := by
          have hb' : ‖(∑ k ∈ Finset.Icc 1 ⌊x⌋₊, (Λ k : ℂ) * χs k) +
              ∑ ρ ∈ F, (analyticOrderNatAt (DirichletCharacter.LFunction χs) ρ : ℂ) *
                (x : ℂ) ^ ρ / ρ‖ ≤ Cp * Real.log N ^ 2 := hbstar
          have hd' : ‖(∑ k ∈ Finset.Icc 1 ⌊x⌋₊, (Λ k : ℂ) * χ k) -
              (∑ k ∈ Finset.Icc 1 ⌊x⌋₊, (Λ k : ℂ) * χs k)‖ ≤
              Real.log X ^ 2 / Real.log 2 := by
            simpa [n] using hdiff'
          linarith
      _ ≤ C * Real.log N ^ 2 := by
          have hCp0 : 0 ≤ Cp := hCp.le
          have hCz0 : 0 ≤ Cz := hCz.le
          dsimp [C]
          nlinarith [hdiff_bd, hCp0, hCz0, sq_nonneg (Real.log N)]

end K7q2_BlockF


/-- LEAF. Page 48 display 22, cited from Prachar Chapter 7 Satz 4.4,
restricted to the good characters of display 16 used in display 25.
This asserts no formula for bad characters and no bound for the zero sum. -/
theorem explicit_formula_input : CharacterExplicitFormula := explicit_formula_assembly_k7q2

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
