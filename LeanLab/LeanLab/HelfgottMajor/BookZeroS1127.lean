import LeanLab.HelfgottMajor.BookZeroBW1123
import LeanLab.HelfgottMajor.BookContour756
import LeanLab.HelfgottMajor.BookGamma756
import LeanLab.HelfgottMajor.BookPath756
import Mathlib

/-!
# Split of the zeta LEAFs into book display 3.62 and bounds on S of T, burst-20261127, S1

Source: Helfgott, The ternary Goldbach problem, book draft Part I, page 73, display 3.62,
N of T = T over 2 pi log of T over 2 pi e + S of T + 7/8 + 5/48 over pi T + O star of
0.068 over T cubed, with S of T one over pi times the change of argument of zeta, and display
3.63; Bellotti and Wong, arXiv 2412.15470v2, page 3, Theorem 1.4 with Table 2 row 3 page 23 and
display 1.2; Hasanalizade, Shen, Wong, J. Number Theory 235, 2022, Corollary 1.4.

The four LEAFs `zeta_362_363_first`, `zeta_362_363_second`, `zeta_362_hsw` and the open case of
`bw_count` all have the shape display 3.62 plus a bound on S of T. Here S of T is defined once,
`zetaS`, and each of them is PROVED from the single LEAF `book_362_weak`, display 3.62 in a
weakened but true form, plus one LEAF bound on `zetaS` per source. The proofs handle the heights T
that are ordinates of zeros by one sided limits, so the LEAFs are only needed off ordinates.

QUESTION book-362: the printed coefficient 5/48 of 1 over pi T in display 3.62 does not match
Stirling; the Riemann Siegel theta function gives 1/48. See the note
notes/burst-20261127/HelfgottMajor-S1-zetaS.md. The LEAF below keeps 5/48 inside the error term,
which is true either way.

AI wrote this Lean code. Binary Goldbach is open.
-/

namespace LeanLab.HelfgottMajor.BookZeroS1127
open LeanLab.HelfgottMajor.ZeroCount1623 LeanLab.HelfgottMajor.BookZeroSplit1122
open LeanLab.HelfgottMajor.BookZeroHonest1123 LeanLab.HelfgottMajor.BookZeroBW1123
open Complex Set Filter Topology

/-- S of T, Bellotti and Wong arXiv 2412.15470v2 page 3 and Trudgian 2012: one over pi times the
change of the argument of zeta along the segments from 2 to 2 + iT and from 2 + iT to 1/2 + iT,
starting from arg zeta of 2 = 0, written as the imaginary part of the integral of the logarithmic
derivative. Book Part I page 73 writes the same S of T as one over 2 pi times the change of
argument along the symmetric contour C. Meaningful only when no zero of zeta lies on the path;
every statement below about it assumes that. -/
noncomputable def zetaS (T : ℝ) : ℝ :=
  ((∫ t in (0 : ℝ)..T, logDeriv riemannZeta (2 + (t : ℂ) * I) * I) -
    ∫ σ in (1 / 2 : ℝ)..2, logDeriv riemannZeta ((σ : ℂ) + (T : ℂ) * I)).im / Real.pi

/-! ### LEAFs -/

/-- LEAF: Helfgott book Part I, page 73, display 3.62, the Riemann von Mangoldt formula with
Stirling remainder, in the weakened form with the term 5/48 over pi T moved into the error.
Class HARD: argument principle on a rectangle and Stirling for log Gamma, no citation.
Stated off ordinates: T at least 14 and no zero of zeta in the critical strip at height T, so the
path of `zetaS` avoids every zero. The count is the one sided `bookCount` for chi modulo 1,
whose L function is zeta. True also with the Stirling value 1/48 in place of the printed 5/48. -/
theorem book_362_weak (χ : DirichletCharacter ℂ 1) {T : ℝ} (hT : 14 ≤ T)
    (hord : ∀ ρ : ℂ, riemannZeta ρ = 0 → 0 < ρ.re → ρ.re < 1 → ρ.im ≠ T) :
    |bookCount χ T - bookMain 1 T - 7 / 8 - zetaS T| ≤
      5 / (48 * Real.pi * T) + 0.068 / T ^ 3 := by
  have hT0 : 0 < T := by linarith
  have hπ := Real.pi_pos
  let G : ℝ := ∫ t in (0 : ℝ)..T, (logDeriv Complex.Gamma (1 / 4 + (t / 2 : ℝ) * I)).re / 2
  let A : ℝ := ((∫ t in (0 : ℝ)..T, logDeriv riemannZeta (2 + (t : ℂ) * I) * I) -
    ∫ σ in (1 / 2 : ℝ)..2, logDeriv riemannZeta ((σ : ℂ) + (T : ℂ) * I)).im
  have hcount := BookContour756.xi_path_counts χ hT0 hord
  rw [BookPath756.xi_path_im hT0 hord] at hcount
  change Real.pi - T / 2 * Real.log Real.pi + G + A = Real.pi * bookCount χ T at hcount
  have hMain : Real.pi * bookMain 1 T =
      T / 2 * (Real.log (T / 2) - Real.log Real.pi - 1) := by
    unfold bookMain
    have hscale : T / (2 * Real.pi * Real.exp 1) = (T / 2 / Real.pi) / Real.exp 1 := by
      rw [div_div, div_div, mul_assoc]
    rw [Nat.cast_one, one_mul, hscale, Real.log_div (by positivity) (Real.exp_pos 1).ne',
      Real.log_exp, Real.log_div (by positivity) Real.pi_ne_zero]
    field_simp
  have hArg : Real.pi * zetaS T = A := by
    change Real.pi * (A / Real.pi) = A
    field_simp
  have he : Real.pi * (bookCount χ T - bookMain 1 T - 7 / 8 - zetaS T) =
      G - (T / 2 * Real.log (T / 2) - T / 2 - Real.pi / 8) := by
    simp only [mul_sub, hMain, hArg]
    linear_combination -hcount
  have hΓ := BookGamma756.gamma_phase_error hT
  have hΓ' : |Real.pi * (bookCount χ T - bookMain 1 T - 7 / 8 - zetaS T)| ≤ 1 / (10 * T) := by
    rw [he]
    exact hΓ
  rw [abs_mul, abs_of_pos hπ, mul_comm, ← le_div_iff₀ hπ] at hΓ'
  calc
    _ ≤ 1 / (10 * T) / Real.pi := hΓ'
    _ ≤ 5 / (48 * Real.pi * T) := by
      have h : 1 / (10 * T) / Real.pi = (1 / 10) / (Real.pi * T) := by
        field_simp
      rw [h]
      have hc : (1 : ℝ) / 10 ≤ 5 / 48 := by norm_num
      simpa only [div_div, mul_assoc] using
        div_le_div_of_nonneg_right hc (mul_nonneg hπ.le hT0.le)
    _ ≤ _ := le_add_of_nonneg_right (by positivity)

/-- LEAF: Helfgott book Part I, page 73, display 3.63 first line, cited there as Trudgian 2012
Theorem 1: abs S of T at most 0.17 log T + 1.998 for T at least e. Stated for T at least 14 off
ordinates. Class HARD, citation wall. -/
theorem tru12_S {T : ℝ} (hT : 14 ≤ T)
    (hord : ∀ ρ : ℂ, riemannZeta ρ = 0 → 0 < ρ.re → ρ.re < 1 → ρ.im ≠ T) :
    |zetaS T| ≤ 0.17 * Real.log T + 1.998 := by
  sorry

/-- LEAF: Bellotti and Wong, arXiv 2412.15470v2, page 3, display 1.2: abs S of T at most 2.5167
for 0 at most T at most 30610046000, from the zeros of Platt at LMFDB. Stated for T from 14 on,
off ordinates. Class HARD, citation wall, a computation. -/
theorem bw_S_low {T : ℝ} (hT : 14 ≤ T) (hT1 : T ≤ 30610046000)
    (hord : ∀ ρ : ℂ, riemannZeta ρ = 0 → 0 < ρ.re → ρ.re < 1 → ρ.im ≠ T) :
    |zetaS T| ≤ 2.5167 := by
  sorry

/-- LEAF: Bellotti and Wong, arXiv 2412.15470v2, page 3, Theorem 1.4 with Table 2 row 3,
page 23, T0 = 30610046000, C1 = 0.11200, C2 = 0.12567, C3 tilde = 2.89916: abs S of T at most
C1 log T + C2 log log T + C3 tilde for T at least T0, off ordinates.
Class HARD, citation wall, a printed theorem resting on a computer check. -/
theorem bw_S_high {T : ℝ} (hT : 30610046000 ≤ T)
    (hord : ∀ ρ : ℂ, riemannZeta ρ = 0 → 0 < ρ.re → ρ.re < 1 → ρ.im ≠ T) :
    |zetaS T| ≤ 0.112 * Real.log T + 0.12567 * Real.log (Real.log T) + 2.89916 := by
  sorry

/-- LEAF: Hasanalizade, Shen, Wong, J. Number Theory 235, 2022, Corollary 1.4, journal page 222,
second member of the minimum: abs S of T at most 0.1095 log T + 0.2042 log log T + 3.0305 for
T at least e. Stated for T at least 14 off ordinates. Class HARD, citation wall. -/
theorem hsw_S {T : ℝ} (hT : 14 ≤ T)
    (hord : ∀ ρ : ℂ, riemannZeta ρ = 0 → 0 < ρ.re → ρ.re < 1 → ρ.im ≠ T) :
    |zetaS T| ≤ 0.1095 * Real.log T + 0.2042 * Real.log (Real.log T) + 3.0305 := by
  sorry

/-! ### Local structure of the count near a height. Proved, no input. -/

lemma strip_eq_filter (χ : DirichletCharacter ℂ 1) {t T' : ℝ} (h : t ≤ T') :
    (stripZeros_finite χ t).toFinset =
      (stripZeros_finite χ T').toFinset.filter (fun ρ => |ρ.im| ≤ t) := by
  ext ρ
  simp only [Finset.mem_filter, Set.Finite.mem_toFinset, stripZeros, Set.mem_setOf_eq]
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨⟨h1, h2, h3, h4.trans h⟩, h4⟩
  · rintro ⟨⟨h1, h2, h3, _⟩, h4⟩
    exact ⟨h1, h2, h3, h4⟩

/-- Weight of a zero at height gamma, away from the moving end: half at height 0, else one. -/
lemma bookCount_rep (χ : DirichletCharacter ℂ 1) {t T' : ℝ} (h : t ≤ T') :
    bookCount χ t = ∑ ρ ∈ (stripZeros_finite χ T').toFinset,
      (if 0 ≤ ρ.im ∧ ρ.im ≤ t then halfWeight t ρ.im * (mult χ ρ : ℝ) else 0) := by
  unfold bookCount
  rw [strip_eq_filter χ h, Finset.filter_filter, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro ρ _
  by_cases h0 : 0 ≤ ρ.im
  · rw [abs_of_nonneg h0]; by_cases hc : ρ.im ≤ t <;> simp [hc, h0]
  · simp [h0]

/-- Near a positive height T the count is constant on each side, with values L and R, and the
book count at T is their mean; the heights near T other than T are not ordinates. -/
theorem local_sides (χ : DirichletCharacter ℂ 1) {T : ℝ} (hT : 0 < T) :
    ∃ δ > 0, ∃ L : ℝ, bookCount χ T =
      (L + ∑ ρ ∈ (stripZeros_finite χ (T + 1)).toFinset,
        (if 0 ≤ ρ.im ∧ ρ.im ≤ T then (if ρ.im = 0 then 1 / 2 else 1) * (mult χ ρ : ℝ)
          else 0)) / 2 ∧
      (∀ t, T - δ < t → t < T → bookCount χ t = L ∧
        ∀ ρ : ℂ, riemannZeta ρ = 0 → 0 < ρ.re → ρ.re < 1 → ρ.im ≠ t) ∧
      (∀ t, T < t → t < T + δ → bookCount χ t =
        ∑ ρ ∈ (stripZeros_finite χ (T + 1)).toFinset,
          (if 0 ≤ ρ.im ∧ ρ.im ≤ T then (if ρ.im = 0 then 1 / 2 else 1) * (mult χ ρ : ℝ)
            else 0) ∧
        ∀ ρ : ℂ, riemannZeta ρ = 0 → 0 < ρ.re → ρ.re < 1 → ρ.im ≠ t) := by
  classical
  set Z := (stripZeros_finite χ (T + 1)).toFinset with hZ
  set A : Finset ℝ := (Z.filter (fun ρ => ρ.im ≠ T)).image (fun ρ => ρ.im) with hA
  have hTA : T ∉ (A : Set ℝ) := by
    intro hm
    rw [Finset.mem_coe, hA, Finset.mem_image] at hm
    obtain ⟨ρ, hρ, he⟩ := hm
    exact (Finset.mem_filter.mp hρ).2 he
  have hn : (A : Set ℝ)ᶜ ∈ 𝓝 T := A.finite_toSet.isClosed.isOpen_compl.mem_nhds hTA
  obtain ⟨r, hr, hb⟩ := Metric.mem_nhds_iff.mp hn
  have hsep : ∀ ρ ∈ Z, ρ.im ≠ T → r ≤ |ρ.im - T| := by
    intro ρ hρ hne
    by_contra hc
    have hball : ρ.im ∈ Metric.ball T r := by
      rw [Metric.mem_ball, Real.dist_eq]; exact not_le.mp hc
    apply hb hball
    rw [Finset.mem_coe, hA, Finset.mem_image]
    exact ⟨ρ, Finset.mem_filter.mpr ⟨hρ, hne⟩, rfl⟩
  set δ := min r (min 1 (T / 2)) with hδ
  have hδr : δ ≤ r := min_le_left _ _
  have hδ1 : δ ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
  have hδT : δ ≤ T / 2 := (min_le_right _ _).trans (min_le_right _ _)
  have hδpos : 0 < δ := lt_min hr (lt_min one_pos (by linarith))
  set hw0 : ℝ → ℝ := fun γ => if γ = 0 then 1 / 2 else 1 with hhw0
  set L := ∑ ρ ∈ Z, (if 0 ≤ ρ.im ∧ ρ.im < T then hw0 ρ.im * (mult χ ρ : ℝ) else 0) with hL
  -- non ordinates near T
  have hnonord : ∀ t, |t - T| < δ → t ≠ T →
      ∀ ρ : ℂ, riemannZeta ρ = 0 → 0 < ρ.re → ρ.re < 1 → ρ.im ≠ t := by
    intro t ht htT ρ hz h0 h1 he
    have htpos : 0 < t := by
      have := (abs_lt.mp ht).1; linarith
    have hρZ : ρ ∈ Z := by
      rw [hZ, Set.Finite.mem_toFinset]
      refine ⟨by rw [DirichletCharacter.LFunction_modOne_eq]; exact hz, h0, h1, ?_⟩
      rw [he, abs_of_pos htpos]
      have := (abs_lt.mp ht).2; linarith
    have := hsep ρ hρZ (by rw [he]; exact htT)
    rw [he] at this
    linarith
  have hhw : ∀ t γ, γ ≠ t → halfWeight t γ = hw0 γ := by
    intro t γ hne
    simp only [halfWeight, hhw0]
    by_cases h0 : γ = 0
    · simp [h0]
    · simp [h0, hne]
  refine ⟨δ, hδpos, L, ?_, ?_, ?_⟩
  · rw [bookCount_rep χ (show T ≤ T + 1 by linarith), hL, ← Finset.sum_add_distrib,
      Finset.sum_div]
    apply Finset.sum_congr rfl
    intro ρ hρ
    have hm : (0 : ℝ) ≤ mult χ ρ := Nat.cast_nonneg _
    by_cases hT' : ρ.im = T
    · have hw : halfWeight T ρ.im = 1 / 2 := by simp [halfWeight, hT']
      have h0 : ρ.im ≠ 0 := by rw [hT']; exact hT.ne'
      simp only [hT', le_refl, and_true, lt_irrefl, and_false, if_false, hT.le, if_true,
        hT.ne', hhw0] at hw ⊢
      rw [hw]; ring
    · rw [hhw T ρ.im hT']
      have hiff : ρ.im < T ↔ ρ.im ≤ T := ⟨le_of_lt, fun h => lt_of_le_of_ne h hT'⟩
      by_cases hc : 0 ≤ ρ.im ∧ ρ.im ≤ T
      · have hc' : 0 ≤ ρ.im ∧ ρ.im < T := ⟨hc.1, hiff.mpr hc.2⟩
        rw [if_pos hc, if_pos hc']; ring
      · have hc' : ¬ (0 ≤ ρ.im ∧ ρ.im < T) := fun h => hc ⟨h.1, hiff.mp h.2⟩
        rw [if_neg hc, if_neg hc']; ring
  · intro t ht1 ht2
    refine ⟨?_, hnonord t (by rw [abs_lt]; constructor <;> linarith) ht2.ne⟩
    rw [bookCount_rep χ (show t ≤ T + 1 by linarith), hL]
    apply Finset.sum_congr rfl
    intro ρ hρ
    by_cases hT' : ρ.im = T
    · have h1 : ¬ (0 ≤ ρ.im ∧ ρ.im ≤ t) := fun h => by linarith [h.2]
      have h2 : ¬ (0 ≤ ρ.im ∧ ρ.im < T) := fun h => by linarith [h.2]
      rw [if_neg h1, if_neg h2]
    · have hs := hsep ρ hρ hT'
      have hiff : ρ.im ≤ t ↔ ρ.im < T := by
        constructor
        · intro h; exact lt_of_le_of_lt h ht2
        · intro h
          have : ρ.im ≤ T - r := by
            rcases le_or_gt 0 (ρ.im - T) with h' | h'
            · linarith
            · rw [abs_of_neg h'] at hs; linarith
          linarith
      have hne : ρ.im ≠ t := by
        intro he
        rw [he] at hs
        have : |t - T| < r := by rw [abs_lt]; constructor <;> linarith
        linarith
      rw [hhw t ρ.im hne]
      by_cases hc : 0 ≤ ρ.im ∧ ρ.im < T
      · rw [if_pos ⟨hc.1, hiff.mpr hc.2⟩, if_pos hc]
      · rw [if_neg (fun h => hc ⟨h.1, hiff.mp h.2⟩), if_neg hc]
  · intro t ht1 ht2
    refine ⟨?_, hnonord t (by rw [abs_lt]; constructor <;> linarith) ht1.ne'⟩
    rw [bookCount_rep χ (show t ≤ T + 1 by linarith)]
    apply Finset.sum_congr rfl
    intro ρ hρ
    by_cases hT' : ρ.im = T
    · have hne : ρ.im ≠ t := by rw [hT']; exact ht1.ne
      rw [hhw t ρ.im hne]
      have h1 : 0 ≤ ρ.im ∧ ρ.im ≤ t := ⟨by rw [hT']; exact hT.le, by rw [hT']; exact ht1.le⟩
      have h2 : 0 ≤ ρ.im ∧ ρ.im ≤ T := ⟨by rw [hT']; exact hT.le, le_of_eq hT'⟩
      rw [if_pos h1, if_pos h2]
    · have hs := hsep ρ hρ hT'
      have hiff : ρ.im ≤ t ↔ ρ.im ≤ T := by
        constructor
        · intro h
          rcases le_or_gt 0 (ρ.im - T) with h' | h'
          · rw [abs_of_nonneg h'] at hs; linarith
          · linarith
        · intro h; linarith
      have hne : ρ.im ≠ t := by
        intro he
        rw [he] at hs
        have : |t - T| < r := by rw [abs_lt]; constructor <;> linarith
        linarith
      rw [hhw t ρ.im hne]
      by_cases hc : 0 ≤ ρ.im ∧ ρ.im ≤ T
      · rw [if_pos ⟨hc.1, hiff.mpr hc.2⟩, if_pos hc]
      · rw [if_neg (fun h => hc ⟨h.1, hiff.mp h.2⟩), if_neg hc]

lemma continuousAt_bookMain_one {T : ℝ} (hT : 0 < T) : ContinuousAt (bookMain 1) T := by
  have h : bookMain 1 = fun t => t / (2 * Real.pi) *
      Real.log ((1 : ℕ) * t / (2 * Real.pi * Real.exp 1)) := by
    funext t; rfl
  rw [h]
  exact ContinuousAt.mul (by fun_prop) (ContinuousAt.log (by fun_prop) (by
    rw [Nat.cast_one, one_mul]; positivity))

/-- A bound off ordinates on an open interval around T passes to T itself, both for the book
count and for the right hand value R of `local_sides`. -/
theorem bound_at (χ : DirichletCharacter ℂ 1) {T a b : ℝ} (hT0 : 0 < T) (haT : a < T)
    (hTb : T < b) (B : ℝ → ℝ) (hB : ContinuousAt B T)
    (h : ∀ t, a < t → t < b →
      (∀ ρ : ℂ, riemannZeta ρ = 0 → 0 < ρ.re → ρ.re < 1 → ρ.im ≠ t) →
        |bookCount χ t - bookMain 1 t - 7 / 8| ≤ B t) :
    |bookCount χ T - bookMain 1 T - 7 / 8| ≤ B T ∧
      |(∑ ρ ∈ (stripZeros_finite χ (T + 1)).toFinset,
        (if 0 ≤ ρ.im ∧ ρ.im ≤ T then (if ρ.im = 0 then 1 / 2 else 1) * (mult χ ρ : ℝ)
          else 0)) - bookMain 1 T - 7 / 8| ≤ B T := by
  obtain ⟨δ, hδ, L, hmid, hleft, hright⟩ := local_sides χ hT0
  set R := ∑ ρ ∈ (stripZeros_finite χ (T + 1)).toFinset,
    (if 0 ≤ ρ.im ∧ ρ.im ≤ T then (if ρ.im = 0 then 1 / 2 else 1) * (mult χ ρ : ℝ)
      else 0) with hR
  have hm := continuousAt_bookMain_one hT0
  have hlim : ∀ c : ℝ, Tendsto (fun t => |c - bookMain 1 t - 7 / 8| - B t) (𝓝 T)
      (𝓝 (|c - bookMain 1 T - 7 / 8| - B T)) := by
    intro c
    exact (((continuousAt_const.sub hm).sub continuousAt_const).abs.sub hB).tendsto
  have hL : |L - bookMain 1 T - 7 / 8| ≤ B T := by
    have hev : ∀ᶠ t in 𝓝[<] T, |L - bookMain 1 t - 7 / 8| - B t ≤ 0 := by
      have hlt : max (T - δ) a < T := max_lt (by linarith) haT
      filter_upwards [Ioo_mem_nhdsLT hlt] with t ht
      have h1 : T - δ < t := lt_of_le_of_lt (le_max_left _ _) ht.1
      have h2 : a < t := lt_of_le_of_lt (le_max_right _ _) ht.1
      obtain ⟨hc, ho⟩ := hleft t h1 ht.2
      have := h t h2 (by linarith [ht.2]) ho
      rw [hc] at this
      linarith
    have := le_of_tendsto ((hlim L).mono_left nhdsWithin_le_nhds) hev
    linarith
  have hRb : |R - bookMain 1 T - 7 / 8| ≤ B T := by
    have hev : ∀ᶠ t in 𝓝[>] T, |R - bookMain 1 t - 7 / 8| - B t ≤ 0 := by
      have hlt : T < min (T + δ) b := lt_min (by linarith) hTb
      filter_upwards [Ioo_mem_nhdsGT hlt] with t ht
      have h1 : t < T + δ := lt_of_lt_of_le ht.2 (min_le_left _ _)
      have h2 : t < b := lt_of_lt_of_le ht.2 (min_le_right _ _)
      obtain ⟨hc, ho⟩ := hright t ht.1 h1
      have := h t (by linarith [ht.1]) h2 ho
      rw [hc] at this
      linarith
    have := le_of_tendsto ((hlim R).mono_left nhdsWithin_le_nhds) hev
    linarith
  refine ⟨?_, hRb⟩
  rw [hmid]
  have e : (L + R) / 2 - bookMain 1 T - 7 / 8 =
      ((L - bookMain 1 T - 7 / 8) + (R - bookMain 1 T - 7 / 8)) / 2 := by ring
  rw [e, abs_div, abs_two]
  have := abs_add_le (L - bookMain 1 T - 7 / 8) (R - bookMain 1 T - 7 / 8)
  linarith

/-- From display 3.62 and a bound on S of T to a bound on the count, off ordinates. -/
lemma count_of_S (χ : DirichletCharacter ℂ 1) {t s : ℝ} (ht : 14 ≤ t)
    (ho : ∀ ρ : ℂ, riemannZeta ρ = 0 → 0 < ρ.re → ρ.re < 1 → ρ.im ≠ t)
    (hS : |zetaS t| ≤ s) :
    |bookCount χ t - bookMain 1 t - 7 / 8| ≤ s + (5 / (48 * Real.pi * t) + 0.068 / t ^ 3) := by
  have h := book_362_weak χ ht ho
  rw [abs_le] at h hS ⊢
  constructor <;> linarith [h.1, h.2, hS.1, hS.2]

lemma continuousAt_err {T : ℝ} (hT : 0 < T) :
    ContinuousAt (fun t : ℝ => 5 / (48 * Real.pi * t) + 0.068 / t ^ 3) T := by
  have hpi := Real.pi_pos
  exact (continuousAt_const.div (by fun_prop) (by positivity)).add
    (continuousAt_const.div (by fun_prop) (by positivity))

lemma continuousAt_loglog {T : ℝ} (hT : 1 < T) (c1 c2 c3 : ℝ) :
    ContinuousAt (fun t : ℝ => c1 * Real.log t + c2 * Real.log (Real.log t) + c3) T := by
  have h2 : ContinuousAt (fun t ↦ Real.log t) T := Real.continuousAt_log (by linarith)
  have h3 : ContinuousAt (fun t ↦ Real.log (Real.log t)) T :=
    ContinuousAt.log h2 (Real.log_pos hT).ne'
  exact ((continuousAt_const.mul h2).add (continuousAt_const.mul h3)).add continuousAt_const

/-! ### The four zeta statements, PROVED from the LEAFs above -/

/-- Twin of `BookZeroSplit1122.zeta_362_363_first`, PROVED from `book_362_weak` and `tru12_S`. -/
theorem zeta_362_363_first_of_S (χ : DirichletCharacter ℂ 1) {T : ℝ} (hT : 14.13 ≤ T) :
    |bookCount χ T - bookMain 1 T - 7 / 8| ≤
      0.17 * Real.log T + 1.998 + 5 / (48 * Real.pi * T) + 0.068 / T ^ 3 := by
  have hT0 : 0 < T := by linarith
  have hB : ContinuousAt (fun t : ℝ => 0.17 * Real.log t + 1.998 +
      (5 / (48 * Real.pi * t) + 0.068 / t ^ 3)) T :=
    ((continuousAt_const.mul (Real.continuousAt_log hT0.ne')).add continuousAt_const).add
      (continuousAt_err hT0)
  have := (bound_at χ hT0 (show (14 : ℝ) < T by linarith) (lt_add_one T) _ hB
    (fun t ht _ ho => count_of_S χ ht.le ho (tru12_S ht.le ho))).1
  linarith

/-- Twin of `BookZeroHonest1123.zeta_362_hsw`, PROVED from `book_362_weak` and `hsw_S`. -/
theorem zeta_362_hsw_of_S (χ : DirichletCharacter ℂ 1) {T : ℝ} (hT : 14.13 ≤ T) :
    |bookCount χ T - bookMain 1 T - 7 / 8| ≤
      0.1095 * Real.log T + 0.2042 * Real.log (Real.log T) + 3.0305 +
        5 / (48 * Real.pi * T) + 0.068 / T ^ 3 := by
  have hT0 : 0 < T := by linarith
  have hB := (continuousAt_loglog (show 1 < T by linarith) 0.1095 0.2042 3.0305).add
    (continuousAt_err hT0)
  have := (bound_at χ hT0 (show (14 : ℝ) < T by linarith) (lt_add_one T) _ hB
    (fun t ht _ ho => count_of_S χ ht.le ho (hsw_S ht.le ho))).1
  simp only [Pi.add_apply] at this
  linarith

/-- e to the 24 is below 30610046000. -/
lemma exp_24_le : Real.exp 24 ≤ 30610046000 := by
  have h := Real.exp_one_lt_d9
  have h24 : Real.exp 24 = Real.exp 1 ^ 24 := by
    rw [← Real.exp_nat_mul]; norm_num
  rw [h24]
  calc Real.exp 1 ^ 24 ≤ (2.7182818286 : ℝ) ^ 24 :=
        pow_le_pow_left₀ (Real.exp_pos 1).le h.le 24
    _ ≤ 30610046000 := by norm_num

/-- For T at least 30610046000, log T is at least 24 and log log T at least 3. -/
lemma log_bounds_T0 {T : ℝ} (hT : 30610046000 ≤ T) :
    24 ≤ Real.log T ∧ 3 ≤ Real.log (Real.log T) := by
  have h1 : 24 ≤ Real.log T := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    exact exp_24_le.trans hT
  refine ⟨h1, ?_⟩
  rw [Real.le_log_iff_exp_le (by linarith)]
  have h := Real.exp_one_lt_d9
  have h3 : Real.exp 3 = Real.exp 1 ^ 3 := by
    rw [← Real.exp_nat_mul]; norm_num
  rw [h3]
  calc Real.exp 1 ^ 3 ≤ (2.7182818286 : ℝ) ^ 3 :=
        pow_le_pow_left₀ (Real.exp_pos 1).le h.le 3
    _ ≤ 24 := by norm_num
    _ ≤ Real.log T := h1

/-- Twin of `BookZeroSplit1122.zeta_362_363_second`, PROVED from `book_362_weak`, `bw_S_low`
and `bw_S_high`: Bellotti and Wong restore line 2 of book display 3.63. -/
theorem zeta_362_363_second_of_S (χ : DirichletCharacter ℂ 1) {T : ℝ} (hT : 14.13 ≤ T) :
    |bookCount χ T - bookMain 1 T - 7 / 8| ≤
      0.112 * Real.log T + 0.278 * Real.log (Real.log T) + 2.51 +
        5 / (48 * Real.pi * T) + 0.068 / T ^ 3 := by
  have hT0 : 0 < T := by linarith
  have hlog1 : 1 ≤ Real.log T := by
    rw [Real.le_log_iff_exp_le hT0]; linarith [Real.exp_one_lt_d9]
  have hll : 0 ≤ Real.log (Real.log T) := Real.log_nonneg hlog1
  rcases lt_or_ge T 30610046000 with hlo | hhi
  · have hB : ContinuousAt (fun t : ℝ => 2.5167 +
        (5 / (48 * Real.pi * t) + 0.068 / t ^ 3)) T :=
      continuousAt_const.add (continuousAt_err hT0)
    have := (bound_at χ hT0 (show (14 : ℝ) < T by linarith) hlo _ hB
      (fun t ht ht2 ho => count_of_S χ ht.le ho (bw_S_low ht.le ht2.le ho))).1
    nlinarith
  · have hB := (continuousAt_loglog (show 1 < T by linarith) 0.112 0.12567 2.89916).add
      (continuousAt_err hT0)
    have := (bound_at χ hT0 (show (30610046000 - 1 : ℝ) < T by linarith) (lt_add_one T) _ hB
      (fun t ht _ ho => by
        have ht14 : 14 ≤ t := by linarith
        rcases lt_or_ge t 30610046000 with h1 | h1
        · have hS := bw_S_low ht14 h1.le ho
          have hlt : 1 ≤ Real.log t := by
            rw [Real.le_log_iff_exp_le (by linarith)]; linarith [Real.exp_one_lt_d9]
          have := Real.log_nonneg hlt
          exact count_of_S χ ht14 ho (by nlinarith)
        · exact count_of_S χ ht14 ho (bw_S_high h1 ho))).1
    simp only [Pi.add_apply] at this
    obtain ⟨h24, h3⟩ := log_bounds_T0 hhi
    nlinarith

/-- The open case of `BookZeroBW1123.bw_count`, T above 14.13, PROVED from `book_362_weak`,
`bw_S_low`, `bw_S_high` and the kept LEAF `BookZeroSplit1122.zeta_first_zero`, which rules out
zeros at height 0. -/
theorem bw_count_of_S (χ : DirichletCharacter ℂ 1) {T : ℝ} (hT : 14.13 < T) :
    |(∑ ρ ∈ (stripZeros_finite χ T).toFinset.filter (fun ρ => 0 < ρ.im), (mult χ ρ : ℝ)) -
      T / (2 * Real.pi) * Real.log (T / (2 * Real.pi * Real.exp 1))| ≤
        0.112 * Real.log T + 0.12567 * Real.log (Real.log T) + 3.77417 := by
  classical
  have hT0 : 0 < T := by linarith
  have hpi := Real.pi_gt_three
  have hlog1 : 1 ≤ Real.log T := by
    rw [Real.le_log_iff_exp_le hT0]; linarith [Real.exp_one_lt_d9]
  have hll : 0 ≤ Real.log (Real.log T) := Real.log_nonneg hlog1
  -- the full weight count is the right hand value of `local_sides`
  have hR : (∑ ρ ∈ (stripZeros_finite χ T).toFinset.filter (fun ρ => 0 < ρ.im),
      (mult χ ρ : ℝ)) = ∑ ρ ∈ (stripZeros_finite χ (T + 1)).toFinset,
        (if 0 ≤ ρ.im ∧ ρ.im ≤ T then (if ρ.im = 0 then 1 / 2 else 1) * (mult χ ρ : ℝ)
          else 0) := by
    rw [strip_eq_filter χ (show T ≤ T + 1 by linarith), Finset.filter_filter,
      Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro ρ hρ
    have hρ' := (stripZeros_finite χ (T + 1)).mem_toFinset.mp hρ
    have hz := hρ'.1
    rw [DirichletCharacter.LFunction_modOne_eq] at hz
    have hfirst := zeta_first_zero hz hρ'.2.1 hρ'.2.2.1
    have h0 : ρ.im ≠ 0 := by intro h; rw [h, abs_zero] at hfirst; linarith
    by_cases hp : 0 < ρ.im
    · rw [abs_of_pos hp]
      by_cases hc : ρ.im ≤ T
      · rw [if_pos ⟨hc, hp⟩, if_pos ⟨hp.le, hc⟩, if_neg h0, one_mul]
      · rw [if_neg (fun h => hc h.1), if_neg (fun h => hc h.2)]
    · have hn : ¬ 0 ≤ ρ.im := fun h => hp (lt_of_le_of_ne h (Ne.symm h0))
      rw [if_neg (fun h => hp h.2), if_neg (fun h => hn h.1)]
  rw [hR, ← bookMain_one_eq]
  rcases lt_or_ge T 30610046000 with hlo | hhi
  · have hB : ContinuousAt (fun t : ℝ => 2.5167 +
        (5 / (48 * Real.pi * t) + 0.068 / t ^ 3)) T :=
      continuousAt_const.add (continuousAt_err hT0)
    have := (bound_at χ hT0 (show (14 : ℝ) < T by linarith) hlo _ hB
      (fun t ht ht2 ho => count_of_S χ ht.le ho (bw_S_low ht.le ht2.le ho))).2
    have he1 : 5 / (48 * Real.pi * T) ≤ 0.01 := by
      rw [div_le_iff₀ (by positivity)]; nlinarith
    have he2 : 0.068 / T ^ 3 ≤ 0.01 := by
      rw [div_le_iff₀ (by positivity)]; nlinarith [pow_le_pow_left₀ (by norm_num) hT.le 3]
    rw [abs_le] at this ⊢
    constructor <;> nlinarith [this.1, this.2]
  · have hB := (continuousAt_loglog (show 1 < T by linarith) 0.112 0.12567 2.89916).add
      (continuousAt_err hT0)
    have := (bound_at χ hT0 (show (30610046000 - 1 : ℝ) < T by linarith) (lt_add_one T) _ hB
      (fun t ht _ ho => by
        have ht14 : 14 ≤ t := by linarith
        rcases lt_or_ge t 30610046000 with h1 | h1
        · have hS := bw_S_low ht14 h1.le ho
          have hlt : 1 ≤ Real.log t := by
            rw [Real.le_log_iff_exp_le (by linarith)]; linarith [Real.exp_one_lt_d9]
          have := Real.log_nonneg hlt
          exact count_of_S χ ht14 ho (by nlinarith)
        · exact count_of_S χ ht14 ho (bw_S_high h1 ho))).2
    simp only [Pi.add_apply] at this
    have he1 : 5 / (48 * Real.pi * T) ≤ 0.000001 := by
      rw [div_le_iff₀ (by positivity)]; nlinarith
    have he2 : 0.068 / T ^ 3 ≤ 0.000001 := by
      rw [div_le_iff₀ (by positivity)]; nlinarith [pow_le_pow_left₀ (by norm_num) hhi 3]
    rw [abs_le] at this ⊢
    constructor <;> nlinarith [this.1, this.2]

/-- Twin of `BookZeroBW1123.bw_count`, all T at least e, PROVED from the LEAFs of this file and
`BookZeroSplit1122.zeta_first_zero`; the case T at most 14.13 is copied from `bw_count`. -/
theorem bw_count_split (χ : DirichletCharacter ℂ 1) {T : ℝ} (hT : Real.exp 1 ≤ T) :
    |(∑ ρ ∈ (stripZeros_finite χ T).toFinset.filter (fun ρ => 0 < ρ.im), (mult χ ρ : ℝ)) -
      T / (2 * Real.pi) * Real.log (T / (2 * Real.pi * Real.exp 1))| ≤
        0.112 * Real.log T + 0.12567 * Real.log (Real.log T) + 3.77417 := by
  rcases le_or_gt T 14.13 with hlo | hhi
  · have hN : (∑ ρ ∈ (stripZeros_finite χ T).toFinset.filter (fun ρ => 0 < ρ.im),
        (mult χ ρ : ℝ)) = 0 := by
      refine Finset.sum_eq_zero fun ρ hρ => ?_
      rw [Finset.mem_filter, Set.Finite.mem_toFinset] at hρ
      obtain ⟨⟨hz, hre0, hre1, him⟩, _⟩ := hρ
      rw [DirichletCharacter.LFunction_modOne_eq] at hz
      have hfirst := zeta_first_zero hz hre0 hre1
      exfalso
      linarith
    have hb : T ≤ 2 * Real.pi * Real.exp 1 := by
      have hpi := Real.pi_gt_three
      have he := Real.exp_one_gt_d9
      nlinarith
    rw [hN, zero_sub, abs_neg]
    exact bw_main_term_le_error_in_band hT hb
  · exact bw_count_of_S χ hhi

end LeanLab.HelfgottMajor.BookZeroS1127
