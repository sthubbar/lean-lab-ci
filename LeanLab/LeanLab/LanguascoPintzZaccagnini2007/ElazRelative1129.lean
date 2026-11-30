import LeanLab.LanguascoPintzZaccagnini2007.Audit2Sanity1129
import Batteries.Tactic.OpenPrivate

/-!
S18 elaz_relative, 2026-11-29. Answer to QUESTION Q1 of the S18 audit2 notes.

`ElazTheorem10Statement1762` follows Pintz's survey, `papers/Pintz2006-ELAZ.pdf` page 245,
displays 15.18 and 15.20, with a remainder and a small series bound that carry NO factor sigma(m).
The only printed proof, J. Pintz, A new explicit formula in the additive theory of primes with
applications I, arXiv 1804.05561 version 1, carries the factor sigma(m) on both:
* page 9, the paper's Theorem 1, display 2.10: remainder
  O(sigma(m) X e^(-c H)) + O(X^(1 - eps_0));
* page 37, display 10.27: remainder O(sigma(m) X / sqrt T_0) + O(X^(1 - eps_0 / 2));
* page 5, displays 1.20, 1.21, 1.22: |sigma(chi_1, chi_2, m)| <= sigma(m), and
  |sigma(chi_1, chi_2, m)| <= sigma(m) (log_2 U)^2 / sqrt U.
All four displays were read on page images rendered from the arXiv PDF in this session.

This file
* defines the one new Prop `ElazTheorem10Relative1129`, the survey shape with those two clauses
  in the relative form;
* proves `elazRelative_of_statement1762`: the survey form implies the relative form;
* proves `explicit_formula_reduction_relative1129`, the twin of
  `explicit_formula_reduction_window1762` from the relative form;
* proves `cor42_window_of_elaz_relative1129` and `repaired_mainJ131_of_elaz_relative1129`, the
  twins of `cor42_window_of_elaz1762` and `repaired_mainJ131_of_elaz1762`.

So the main route no longer needs the absolute survey form: it is CONDITIONAL ON the relative
Prop, on `JutilaStatement481`, `RealZeroStatement481` and `IwaniecStatement481`.
No existing file is edited. Five private helpers of Decomp481c.lean are reused through
`open private`; their statements are unchanged.

AI wrote the Lean code. Binary Goldbach is OPEN.
-/

namespace LeanLab.LPZ2007

open Finset Real MeasureTheory Filter
open scoped Classical

open private lpz_efr_log_threshold481 lpz_efr_zero_family_card_bound481
  lpz_efr_absorption_constants481 lpz_efr_explicit_formula_main_term481
  lpz_efr_explicit_formula_total_size481 from LeanLab.LanguascoPintzZaccagnini2007.Decomp481c

noncomputable section

/-- Pintz's explicit formula in the form that has a printed proof. Source: J. Pintz, A new explicit
formula in the additive theory of primes with applications I, arXiv 1804.05561 version 1, page 9
display 2.10, page 37 display 10.27, page 5 displays 1.20 to 1.22, read on page images.
WAITING COPY: Pintz, arXiv 1804.05561 v1, journal version Acta Arith. 210, 2023, read from arXiv,
not yet in papers.

Same shape as `ElazTheorem10Statement1762`, the survey form of `papers/Pintz2006-ELAZ.pdf`
page 245, with exactly two clauses weakened.
* Remainder clause: `B * Sing n * (X e^(-c H) + X / sqrt T)` in place of
  `B * (X e^(-c H) + X / sqrt T)`. Display 2.10 prints O(sigma(m) X e^(-c H)) + O(X^(1 - eps_0))
  and display 10.27 prints O(sigma(m) X / sqrt T_0) + O(X^(1 - eps_0 / 2)). The two power saving
  terms carry no sigma(m) in print; since sigma(m) is at least 1 at even m and X_0 is chosen after
  H, they are below sigma(m) X e^(-c H) for large X, so they are absorbed.
* Small series clause: `‖Sg i j n‖ ≤ ε * Sing n` in place of `‖Sg i j n‖ ≤ ε`. This is NOT a
  transcription of display 1.21. It is the weakest relative form that 1.21 with 1.22 implies:
  U is at least r_i / gcd(m, r_i) and at least the conductor of chi_i chi_j, and
  (log_2 U)^2 / sqrt U tends to 0, so the bound eps sigma(m) holds unless both r_i and r_j divide
  C(eps) m and the conductor is small. The exception clause keeps the survey shape of 15.21,
  with the same existential conductor witness `cnd`.
The pole clause, the bound by `Sing n` of display 1.20, the zero box, the multiplicity clause and
the window of even m in [X/2, X] are unchanged from `ElazTheorem10Statement1762`. -/
def ElazTheorem10Relative1129 : Prop :=
  ∃ c ε₀ B H₀ T₀ : ℝ, 0 < c ∧ 0 < ε₀ ∧ 0 ≤ B ∧
    ∃ Cε : ℝ → ℕ, (∀ ε, 0 < Cε ε) ∧
    ∀ H T : ℝ, H₀ ≤ H → T₀ ≤ T →
      ∃ ε₁ : ℝ, 0 < ε₁ ∧ ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
        ∃ P : ℝ, AdmissibleP131 X P ∧
        ∃ (K : ℕ) (z : Fin (K + 1) → Σ r : ℕ, DirichletCharacter ℂ r × ℂ)
          (Sg : Fin (K + 1) → Fin (K + 1) → ℕ → ℂ) (cnd : Fin (K + 1) → Fin (K + 1) → ℕ),
          (z 0).1 = 1 ∧ (z 0).2.2 = 1 ∧
          (∀ i, i ≠ 0 → z i ∈ zeroBox481 X H T P) ∧
          (∀ w, ((univ.filter (fun i => i ≠ 0 ∧ z i = w)).card : ℕ) ≤
            analyticOrderNatAt (Lfun481 w.2.1) w.2.2) ∧
          (∀ n ∈ evenWindow131 X, Sg 0 0 n = (Sing n : ℂ)) ∧
          (∀ i j n, n ∈ evenWindow131 X → ‖Sg i j n‖ ≤ Sing n) ∧
          (∀ ε : ℝ, 0 < ε → ε < ε₀ → ∀ i j n, n ∈ evenWindow131 X →
            ¬ ((z i).1 ∣ Cε ε * n ∧ (z j).1 ∣ Cε ε * n ∧ (cnd i j : ℝ) < ε ^ (-3 : ℤ)) →
              ‖Sg i j n‖ ≤ ε * Sing n) ∧
          ∀ n ∈ evenWindow131 X,
            ‖elazMajor1762 X n P ε₁ -
              ∑ i, ∑ j, Sg i j n * elazSign1762 i * elazSign1762 j *
                gammaPair481 (z i).2.2 (z j).2.2 n‖ ≤
              B * Sing n * ((X : ℝ) * Real.exp (-c * H) + X / Real.sqrt T)

/-- P0045 journal page 772, display 2: sigma(n) is at least 1 on the window of even n in
[X/2, X]. -/
theorem sing_ge_one_window1129 {X n : ℕ} (hn : n ∈ evenWindow131 X) : 1 ≤ Sing n := by
  obtain ⟨h1, -, hev⟩ := evenWindow_facts1762 X n hn
  exact audit2_sing_ge_one1129 hev (by omega)

/-- The survey form, ELAZ page 245, displays 15.18 and 15.20, implies the form of the proof paper,
Pintz arXiv 1804.05561 version 1, displays 2.10, 10.27 and 1.21. So the relative Prop is the
weaker cited input. -/
theorem elazRelative_of_statement1762 (hE : ElazTheorem10Statement1762) :
    ElazTheorem10Relative1129 := by
  obtain ⟨c, ε₀, B, H₀, T₀, hc, hε₀, hB, Cε, hCε, h⟩ := hE
  refine ⟨c, ε₀, B, H₀, T₀, hc, hε₀, hB, Cε, hCε, fun H T hH hT => ?_⟩
  obtain ⟨ε₁, hε₁, X₀, hX⟩ := h H T hH hT
  refine ⟨ε₁, hε₁, X₀, fun X hXge => ?_⟩
  obtain ⟨P, hP, K, z, Sg, cnd, h0, h1, hbox, hmult, hpole, hbd, hsmall, hrem⟩ := hX X hXge
  refine ⟨P, hP, K, z, Sg, cnd, h0, h1, hbox, hmult, hpole, hbd, ?_, ?_⟩
  · intro ε hε hε' i j n hn hnd
    obtain ⟨hn1, -, hev⟩ := evenWindow_facts1762 X n hn
    exact audit2_eps_relative1129 hev (by omega) hε.le (hsmall ε hε hε' i j n hn hnd)
  · intro n hn
    obtain ⟨hn1, -, hev⟩ := evenWindow_facts1762 X n hn
    have hE0 : 0 ≤ (X : ℝ) * Real.exp (-c * H) + X / Real.sqrt T := by positivity
    exact audit2_remainder_relative1129 hev (by omega) hB hE0 (hrem n hn)

/-- P0045 journal page 775, the paragraph before Corollary 4.2 and display 9, from the relative
explicit formula of Pintz, arXiv 1804.05561 version 1, displays 2.10, 10.27, 1.21. Twin of
`explicit_formula_reduction_window1762` on any window inside [X/2, X].
The remainder B sigma(n) X (e^(-c H) + T^(-1/2)) is compared with eta n sigma(n), and the pairs
with a zero contribute at most (K + 1)^2 pi n eps sigma(n), again against eta n sigma(n): both
comparisons are relative to sigma(n), so the absolute forms of the survey are not needed.
The change of the prime sum from ELAZ display 15.4 to von Mangoldt weights costs X e^(-c H),
which is at most sigma(n) X e^(-c H). -/
theorem explicit_formula_reduction_relative1129
    (W : ℕ → Finset ℕ) (hWsub : ∀ X, W X ⊆ evenWindow131 X)
    (hE : ElazTheorem10Relative1129) (hdensity : JutilaStatement481)
    (η : ℝ) (hη : 0 < η) :
    ∃ (K₁ Cstar : ℕ) (A H T : ℝ), 0 < Cstar ∧ 0 ≤ A ∧ 1 ≤ H ∧ 1 ≤ T ∧
      ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
        ∃ (P : ℝ) (E : Finset ℕ), AdmissibleP131 X P ∧ E.card ≤ K₁ ∧
          (∀ r ∈ E, ∃ z ∈ zeroBox481 X H T P, z.1 = r) ∧
          (∀ n ∈ W X, Nonexceptional131 Cstar E n →
            |binaryMajor131 X n P - n * Sing n| ≤ η * n * Sing n) ∧
          (∀ n ∈ W X, |binaryMajor131 X n P| ≤ A * n * Sing n) := by
  classical
  obtain ⟨C₀, hC₀, hdens⟩ := lpz_efr_zero_family_card_bound481 hdensity indexed_zero_count481
  obtain ⟨c, ε₀, B, H₀, T₀, hc, hε₀, hB, Cε, hCε, hmain⟩ := hE
  have hB1 : 0 ≤ B + 1 := by linarith
  obtain ⟨H, T, ε, hH₀, hH1, hT₀, hT1, hε, hεε₀, hAbs, hSmall⟩ :=
    lpz_efr_absorption_constants481 c (B + 1) ε₀ 1 C₀ η H₀ T₀ hc hB1 hε₀ one_pos hC₀ hη
  set K₁ : ℕ := ⌈C₀ * Real.exp (4 * H)⌉₊ + 1 with hK₁
  set Cstar : ℕ := Cε ε with hCs
  set A : ℝ := 1 + ((K₁ : ℝ) + 1) ^ 2 * Real.pi + η / 2 with hA
  have hCstar : 0 < Cstar := hCε ε
  have hA0 : 0 ≤ A := by rw [hA]; positivity
  obtain ⟨ε₁, hε₁, X₁, hX₁⟩ := hmain H T hH₀ hT₀
  obtain ⟨X₂, hX₂⟩ := hdens H T hH1 hT1
  obtain ⟨X₃, hX₃⟩ := lpz_efr_log_threshold481 H
  obtain ⟨a, ha3, habs⟩ := absorb1762 hε₁ (Real.exp_pos (-c * H))
  obtain ⟨b, hb⟩ := Filter.eventually_atTop.mp
    ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 18 / 100)).eventually_ge_atTop 3)
  refine ⟨K₁, Cstar, A, H, T, hCstar, hA0, hH1, hT1,
    max (max X₁ (max X₂ X₃)) (max ⌈a⌉₊ ⌈b⌉₊), ?_⟩
  intro X hX
  have hx1 : X₁ ≤ X := by omega
  have hx2 : X₂ ≤ X := by omega
  have hx3 : X₃ ≤ X := by omega
  have hXa : a ≤ X := Nat.ceil_le.mp (by omega)
  have hXb : b ≤ X := Nat.ceil_le.mp (by omega)
  have hX3 : (3 : ℝ) ≤ X := le_trans ha3 hXa
  have hXpos : 0 < X := by exact_mod_cast (show (0 : ℝ) < X by linarith)
  obtain ⟨P, hP, K, z, Sg, cnd, hz01, hz0s, hbox, hmult, hSg00, hSgb, hSgε, hrem⟩ :=
    hX₁ X hx1
  obtain ⟨hP0, hQ⟩ := admissible_arc_room1762 hP hX3 (hb _ hXb)
  have hnR : ∀ n : ℕ, (0 : ℝ) ≤ (n : ℝ) := fun n => Nat.cast_nonneg n
  have hlog : 2 * H ≤ Real.log X := hX₃ X hx3
  have hlogpos : 0 < Real.log X := by linarith
  have hdivH : H / Real.log X ≤ 1 / 2 := by
    rw [div_le_iff₀ hlogpos]
    linarith
  have hstrip : ∀ i : Fin (K + 1), (1 / 2 : ℝ) ≤ (z i).2.2.re ∧ (z i).2.2.re ≤ 1 := by
    intro i
    by_cases hi : i = 0
    · have hz : (z i).2.2 = 1 := by rw [hi]; exact hz0s
      rw [hz]
      norm_num
    · have hmem := hbox i hi
      simp only [zeroBox481, Set.mem_setOf_eq] at hmem
      obtain ⟨-, -, -, -, hre, hre1, -⟩ := hmem
      exact ⟨by linarith, le_of_lt hre1⟩
  have hγf : ∀ (n : ℕ), 1 ≤ n → ∀ i j,
      ‖gammaPair481 (z i).2.2 (z j).2.2 n‖ ≤ Real.pi * n :=
    fun n hn i j => gamma_pair_bound481 (hstrip i).1 (hstrip j).1 (hstrip i).2 (hstrip j).2 hn
  have hK : (K : ℝ) ≤ C₀ * Real.exp (4 * H) := hX₂ X hx2 P hP K z hz01 hz0s hbox hmult
  have hKle : K ≤ K₁ := by
    have h1 : (K : ℝ) ≤ (⌈C₀ * Real.exp (4 * H)⌉₊ : ℝ) := le_trans hK (Nat.le_ceil _)
    have h2 : K ≤ ⌈C₀ * Real.exp (4 * H)⌉₊ := by exact_mod_cast h1
    rw [hK₁]
    omega
  have hQ0 : 0 ≤ Real.exp (-c * H) + 1 / Real.sqrt T := by
    have h1 : (0 : ℝ) < Real.exp (-c * H) := Real.exp_pos _
    have h2 : (0 : ℝ) < Real.sqrt T := Real.sqrt_pos.mpr (by linarith)
    positivity
  -- The relative remainder with von Mangoldt weights, against eta n sigma(n) / 2.
  have hremW : ∀ n ∈ W X,
      |binaryMajor131 X n P - (∑ i, ∑ j, Sg i j n * zeroSign481 i * zeroSign481 j *
        gammaPair481 (z i).2.2 (z j).2.2 n).re| ≤ (η / 2) * (n * Sing n) := by
    intro n hnW
    have hn := hWsub X hnW
    have hS1 : 1 ≤ Sing n := sing_ge_one_window1129 hn
    have hX2n : (X : ℝ) ≤ 2 * n := (evenWindow_facts1762 X n hn).2.1
    set δ : ℝ := min ε₁ (1 / 2) / 2 with hδ
    have ht : 0 < (X : ℝ) ^ δ := Real.rpow_pos_of_pos (by linarith) δ
    have htr := elaz_major_transfer1762 (ε₁ := ε₁) hXpos hP0 hQ ht n
    have hsmallI := habs X hXa _ _ (sum_energy1762 X ε₁) (diff_energy1762 X ε₁)
    set IΛ : ℂ := ∫ α in majorArcs131 X P, primeSum131 X α ^ 2 * powerSum131 X α ^ 0 *
      phase131 (-(n : ℝ) * α) with hIΛ
    set Sz : ℂ := ∑ i, ∑ j, Sg i j n * zeroSign481 i * zeroSign481 j *
      gammaPair481 (z i).2.2 (z j).2.2 n with hSz
    have hSum : (∑ i, ∑ j, Sg i j n * elazSign1762 i * elazSign1762 j *
        gammaPair481 (z i).2.2 (z j).2.2 n) = Sz := by
      rw [hSz]
      apply sum_congr rfl
      intro i _
      apply sum_congr rfl
      intro j _
      rw [mul_assoc (Sg i j n), elazSign_mul1762, ← mul_assoc]
    have hr := hrem n hn
    rw [hSum] at hr
    have hbin : binaryMajor131 X n P = IΛ.re := rfl
    rw [hbin, ← Complex.sub_re]
    have hT : 0 ≤ (X : ℝ) / Real.sqrt T := by positivity
    have hE0 : 0 ≤ (X : ℝ) * Real.exp (-c * H) := by positivity
    have hEE : 0 ≤ (X : ℝ) * Real.exp (-c * H) + X / Real.sqrt T := by linarith
    have hfirst : Real.exp (-c * H) * X ≤
        Sing n * ((X : ℝ) * Real.exp (-c * H) + X / Real.sqrt T) := by
      calc Real.exp (-c * H) * X ≤ 1 * ((X : ℝ) * Real.exp (-c * H) + X / Real.sqrt T) := by
            linarith
        _ ≤ Sing n * ((X : ℝ) * Real.exp (-c * H) + X / Real.sqrt T) :=
            mul_le_mul_of_nonneg_right hS1 hEE
    have hSn : 0 ≤ (n : ℝ) * Sing n := mul_nonneg (hnR n) (by linarith)
    have hfac : 0 ≤ (B + 1) * Sing n * (Real.exp (-c * H) + 1 / Real.sqrt T) :=
      mul_nonneg (mul_nonneg hB1 (by linarith)) hQ0
    calc |(IΛ - Sz).re| ≤ ‖IΛ - Sz‖ := Complex.abs_re_le_norm _
      _ = ‖(IΛ - elazMajor1762 X n P ε₁) + (elazMajor1762 X n P ε₁ - Sz)‖ := by ring_nf
      _ ≤ ‖IΛ - elazMajor1762 X n P ε₁‖ + ‖elazMajor1762 X n P ε₁ - Sz‖ := norm_add_le _ _
      _ ≤ Real.exp (-c * H) * X +
            B * Sing n * ((X : ℝ) * Real.exp (-c * H) + X / Real.sqrt T) :=
          add_le_add (htr.trans hsmallI) hr
      _ ≤ Sing n * ((X : ℝ) * Real.exp (-c * H) + X / Real.sqrt T) +
            B * Sing n * ((X : ℝ) * Real.exp (-c * H) + X / Real.sqrt T) := by linarith
      _ = X * ((B + 1) * Sing n * (Real.exp (-c * H) + 1 / Real.sqrt T)) := by ring
      _ ≤ (2 * n) * ((B + 1) * Sing n * (Real.exp (-c * H) + 1 / Real.sqrt T)) :=
          mul_le_mul_of_nonneg_right hX2n hfac
      _ = (2 * (B + 1) * (Real.exp (-c * H) + 1 / Real.sqrt T)) * (n * Sing n) := by ring
      _ ≤ (η * 1 / 2) * (n * Sing n) := mul_le_mul_of_nonneg_right hAbs hSn
      _ = (η / 2) * (n * Sing n) := by ring
  refine ⟨P, (univ.erase (0 : Fin (K + 1))).image (fun i => (z i).1), hP, ?_, ?_, ?_, ?_⟩
  · have hcard : ((univ.erase (0 : Fin (K + 1))).image (fun i => (z i).1)).card ≤ K := by
      refine (Finset.card_image_le).trans ?_
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
      omega
    omega
  · intro r hr
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hr
    exact ⟨z i, hbox i (Finset.mem_erase.mp hi).1, rfl⟩
  · intro n hnW hnonexc
    have hn := hWsub X hnW
    have hn1 : 1 ≤ n := (evenWindow_facts1762 X n hn).1
    have hS1 : 1 ≤ Sing n := sing_ge_one_window1129 hn
    have hSn : 0 ≤ (n : ℝ) * Sing n := mul_nonneg (hnR n) (by linarith)
    have hSgε' : ∀ i j, (i ≠ 0 ∨ j ≠ 0) → ‖Sg i j n‖ ≤ ε * Sing n := by
      intro i j hij
      refine hSgε ε hε hεε₀ i j n hn ?_
      rintro ⟨hi', hj', -⟩
      rcases hij with hi | hj
      · exact hnonexc (z i).1 (Finset.mem_image.mpr
          ⟨i, Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩, rfl⟩) hi'
      · exact hnonexc (z j).1 (Finset.mem_image.mpr
          ⟨j, Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩, rfl⟩) hj'
    set Tsum : ℝ := (∑ i, ∑ j, Sg i j n * zeroSign481 i * zeroSign481 j *
      gammaPair481 (z i).2.2 (z j).2.2 n).re with hTsum
    have hrem' : |binaryMajor131 X n P - Tsum| ≤ (η / 2) * (n * Sing n) := hremW n hnW
    have h4 : |Tsum - n * Sing n| ≤ ((K : ℝ) + 1) ^ 2 * (ε * Sing n) * Real.pi * n := by
      have h := lpz_efr_explicit_formula_main_term481 z Sg n (ε * Sing n) hz0s (hSg00 n hn)
        (hγf n hn1) (mul_nonneg hε.le (by linarith)) hSgε'
      rw [← hTsum] at h
      exact h
    have hOffN : ((K : ℝ) + 1) ^ 2 * (ε * Sing n) * Real.pi * n ≤ (η / 2) * (n * Sing n) := by
      have hsq : ((K : ℝ) + 1) ^ 2 ≤ (C₀ * Real.exp (4 * H) + 2) ^ 2 := by
        nlinarith [hK]
      have hpe : 0 ≤ Real.pi * ε * (n * Sing n) :=
        mul_nonneg (mul_nonneg Real.pi_pos.le hε.le) hSn
      calc ((K : ℝ) + 1) ^ 2 * (ε * Sing n) * Real.pi * n
          = ((K : ℝ) + 1) ^ 2 * (Real.pi * ε * (n * Sing n)) := by ring
        _ ≤ (C₀ * Real.exp (4 * H) + 2) ^ 2 * (Real.pi * ε * (n * Sing n)) :=
            mul_le_mul_of_nonneg_right hsq hpe
        _ = ((C₀ * Real.exp (4 * H) + 2) ^ 2 * Real.pi * ε) * (n * Sing n) := by ring
        _ ≤ (η * 1 / 2) * (n * Sing n) := mul_le_mul_of_nonneg_right hSmall hSn
        _ = (η / 2) * (n * Sing n) := by ring
    calc |binaryMajor131 X n P - n * Sing n|
        ≤ |binaryMajor131 X n P - Tsum| + |Tsum - n * Sing n| := abs_sub_le _ _ _
      _ ≤ (η / 2) * (n * Sing n) + (η / 2) * (n * Sing n) :=
          add_le_add hrem' (h4.trans hOffN)
      _ = η * n * Sing n := by ring
  · intro n hnW
    have hn := hWsub X hnW
    have hn1 : 1 ≤ n := (evenWindow_facts1762 X n hn).1
    set Tsum : ℝ := (∑ i, ∑ j, Sg i j n * zeroSign481 i * zeroSign481 j *
      gammaPair481 (z i).2.2 (z j).2.2 n).re with hTsum
    have hrem' : |binaryMajor131 X n P - Tsum| ≤ (η / 2) * (n * Sing n) := hremW n hnW
    have h5 : |Tsum| ≤ n * Sing n + ((K : ℝ) + 1) ^ 2 * Real.pi * n * Sing n := by
      have h := lpz_efr_explicit_formula_total_size481 z Sg n (hγf n hn1)
        (fun i j => hSgb i j n hn) (Sing_nonneg131 n)
      rw [← hTsum] at h
      exact h
    have hKle' : ((K : ℝ) + 1) ^ 2 ≤ ((K₁ : ℝ) + 1) ^ 2 := by
      have h : (K : ℝ) ≤ (K₁ : ℝ) := by exact_mod_cast hKle
      nlinarith
    have hoffS : ((K : ℝ) + 1) ^ 2 * Real.pi * n * Sing n ≤
        ((K₁ : ℝ) + 1) ^ 2 * Real.pi * n * Sing n := by
      have h0 : 0 ≤ Real.pi * n * Sing n :=
        mul_nonneg (mul_nonneg Real.pi_pos.le (Nat.cast_nonneg n)) (Sing_nonneg131 n)
      calc ((K : ℝ) + 1) ^ 2 * Real.pi * n * Sing n
          = ((K : ℝ) + 1) ^ 2 * (Real.pi * n * Sing n) := by ring
        _ ≤ ((K₁ : ℝ) + 1) ^ 2 * (Real.pi * n * Sing n) :=
            mul_le_mul_of_nonneg_right hKle' h0
        _ = ((K₁ : ℝ) + 1) ^ 2 * Real.pi * n * Sing n := by ring
    have hb' : |binaryMajor131 X n P| ≤ |binaryMajor131 X n P - Tsum| + |Tsum| := by
      simpa using abs_add_le (binaryMajor131 X n P - Tsum) Tsum
    calc |binaryMajor131 X n P|
        ≤ |binaryMajor131 X n P - Tsum| + |Tsum| := hb'
      _ ≤ (η / 2) * (n * Sing n) +
          (n * Sing n + ((K : ℝ) + 1) ^ 2 * Real.pi * n * Sing n) := add_le_add hrem' h5
      _ ≤ (η / 2) * (n * Sing n) +
          (n * Sing n + ((K₁ : ℝ) + 1) ^ 2 * Real.pi * n * Sing n) :=
          add_le_add le_rfl (add_le_add le_rfl hoffS)
      _ = A * n * Sing n := by rw [hA]; ring

/-- P0045 journal page 775, Corollary 4.2 on any window inside [X/2, X], from the relative
explicit formula. Twin of `cor42_window_of_elaz1762`. CONDITIONAL ON `ElazTheorem10Relative1129`,
`JutilaStatement481`, `RealZeroStatement481` and `IwaniecStatement481`. -/
theorem cor42_on_window_of_elaz_relative1129 (W : ℕ → Finset ℕ)
    (hWsub : ∀ X, W X ⊆ evenWindow131 X) (hE : ElazTheorem10Relative1129)
    (hjut : JutilaStatement481) (hzero : RealZeroStatement481) (hiw : IwaniecStatement481) :
    Cor42OnWindow131 W := by
  intro η hη
  obtain ⟨K₁, Cstar, A, H, T, hC, hA, hH, hT, Xf, hf⟩ :=
    explicit_formula_reduction_relative1129 W hWsub hE hjut η hη
  obtain ⟨c, hc, Xr, hr⟩ := exceptional_radical481 davenport_classification481
    hzero hiw H T hH hT
  refine ⟨K₁, Cstar, c, A, hC, hc, hA, max Xf Xr, ?_⟩
  intro X hX
  obtain ⟨P, E, hP, hcard, hsource, hgood, hall⟩ :=
    hf X ((le_max_left _ _).trans hX)
  refine ⟨P, E, hP, ⟨hcard, ?_⟩, hgood, hall⟩
  intro r hmem
  obtain ⟨z, hz, hzr⟩ := hsource r hmem
  simpa only [hzr] using hr X ((le_max_right _ _).trans hX) P hP z hz

/-- P0045 journal page 775, Corollary 4.2 on the window [X/2, X] of displays 11 and 12, from the
relative explicit formula. CONDITIONAL ON `ElazTheorem10Relative1129`, `JutilaStatement481`,
`RealZeroStatement481` and `IwaniecStatement481`. -/
theorem cor42_window_of_elaz_relative1129 (hE : ElazTheorem10Relative1129)
    (hjut : JutilaStatement481) (hzero : RealZeroStatement481) (hiw : IwaniecStatement481) :
    Cor42OnWindow131 evenWindow131 :=
  cor42_on_window_of_elaz_relative1129 evenWindow131 (fun _ => Finset.Subset.refl _)
    hE hjut hzero hiw

/-- P0045 journal page 776 onward, the repaired main statement on J of X, display 25 with the
corrected coefficient, with the explicit formula input in the form that has a printed proof.
Twin of `repaired_mainJ131_of_elaz1762`. CONDITIONAL ON `ElazTheorem10Relative1129`,
`JutilaStatement481`, `RealZeroStatement481` and `IwaniecStatement481`. -/
theorem repaired_mainJ131_of_elaz_relative1129 (hE : ElazTheorem10Relative1129)
    (hjut : JutilaStatement481) (hzero : RealZeroStatement481) (hiw : IwaniecStatement481) :
    RepairedMainJ131 :=
  repaired_main_cor42_supply383
    (cor42_on_window_of_elaz_relative1129 evenJ131 evenJ_subset_window1762 hE hjut hzero hiw)

/-! ### Degenerate witness checks for the new Prop -/

/-- Check against a vacuous or trivially true reading, as in the audit2 attacks 1 and 3: under the
pole clauses of `ElazTheorem10Relative1129` the zero family K = 0 turns the remainder clause into
the classical asymptotic |R_1(n) - sigma(n) n| <= B sigma(n) X (e^(-c H) + T^(-1/2)), with the main
term pinned to sigma(n) n. So neither K = 0 nor Sg = 0 trivializes the clause. -/
theorem elazRelative_K0_remainder1129 (X n : ℕ) (P ε₁ R : ℝ)
    (z : Fin (0 + 1) → Σ r : ℕ, DirichletCharacter ℂ r × ℂ)
    (Sg : Fin (0 + 1) → Fin (0 + 1) → ℕ → ℂ) (hz : (z 0).2.2 = 1)
    (hpole : Sg 0 0 n = (Sing n : ℂ))
    (h : ‖elazMajor1762 X n P ε₁ -
      ∑ i, ∑ j, Sg i j n * elazSign1762 i * elazSign1762 j *
        gammaPair481 (z i).2.2 (z j).2.2 n‖ ≤ R) :
    ‖elazMajor1762 X n P ε₁ - (Sing n : ℂ) * n‖ ≤ R := by
  rwa [audit2_K0_sum1129 z Sg n hz, hpole] at h

/-- Check against falsity at the pole pair: the relative small series clause at i = j = 0 would
ask sigma(n) <= eps sigma(n), which fails for eps < 1 because sigma(n) >= 1. The exception clause
of display 15.21 switches it off there: modulus 1 divides everything and the conductor witness 0
is below eps^(-3). So the clause never applies to the pole pair. -/
theorem elazRelative_pole_exempt1129 (C n : ℕ) (ε : ℝ) (hε : 0 < ε) :
    (1 ∣ C * n ∧ 1 ∣ C * n ∧ ((0 : ℕ) : ℝ) < ε ^ (-3 : ℤ)) := by
  refine ⟨one_dvd _, one_dvd _, ?_⟩
  rw [Nat.cast_zero]
  exact zpow_pos hε _

/-- The factor sigma(n) in the new remainder is never zero on the window, and the new bound is at
least the survey bound: the relative clause is a true weakening, not a strengthening, there. -/
theorem elazRelative_remainder_ge1129 {X n : ℕ} (hn : n ∈ evenWindow131 X) {B E : ℝ}
    (hB : 0 ≤ B) (hE : 0 ≤ E) : B * E ≤ B * Sing n * E :=
  audit2_remainder_relative1129 (evenWindow_facts1762 X n hn).2.2
    (by have := (evenWindow_facts1762 X n hn).1; omega) hB hE le_rfl

end

end LeanLab.LPZ2007

#print axioms LeanLab.LPZ2007.elazRelative_of_statement1762
#print axioms LeanLab.LPZ2007.explicit_formula_reduction_relative1129
#print axioms LeanLab.LPZ2007.cor42_on_window_of_elaz_relative1129
#print axioms LeanLab.LPZ2007.cor42_window_of_elaz_relative1129
#print axioms LeanLab.LPZ2007.repaired_mainJ131_of_elaz_relative1129
#print axioms LeanLab.LPZ2007.elazRelative_K0_remainder1129
#print axioms LeanLab.LPZ2007.elazRelative_pole_exempt1129
#print axioms LeanLab.LPZ2007.elazRelative_remainder_ge1129
