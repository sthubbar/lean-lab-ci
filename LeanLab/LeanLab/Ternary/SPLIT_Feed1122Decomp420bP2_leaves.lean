/-
First and second moment steps for Helfgott 1312.7748v2.
AI wrote the Lean code. Binary Goldbach is open.
-/
import LeanLab.Ternary.Feed1122Decomp580b
import LeanLab.Ternary.Decomp580c
import LeanLab.Ternary.Decomp420b
import LeanLab.Ternary.Decomp573a
import LeanLab.Ternary.Decomp580g
import LeanLab.ChenExplicit.GammaBounds
import LeanLab.PNTPort.StrongPNT.Bridge
import LeanLab.Ternary.Feed1122Decomp580bP2

set_option maxHeartbeats 1000000

namespace LeanLab.Ternary.Task420

open MeasureTheory
open scoped Topology

/-- LEAF. Class EASY. Helfgott 1312.7748v2 page 63 before equation 7.27.
Use Abel summation for the fixed eta star smoothing. The cited
Chebyshev input combines Broadbent et al. 2002.11068v2 page 24 equation A.26,
page 25 after Corollary 15.1, page 26 Table 8 and page 3 beyond exp 3000. -/
theorem helfgott_Sstar_zero_upper_of_psi (N : ℕ) (hN : (10 : ℝ) ^ (27 : ℕ) ≤ N)
    (hPsi : ∀ t : ℝ, 100 < t →
      |(∑ n ∈ Finset.range (⌊t⌋₊ + 1), (ArithmeticFunction.vonMangoldt n : ℝ)) - t| ≤
        (if t ≤ 1e19 then 0.94 * Real.sqrt t
          else if t ≤ Real.exp 50 then 1.93378e-8 * t else 1.1199e-9 * t)) :
    (∑' n : ℕ, (ArithmeticFunction.vonMangoldt n : ℝ) *
        LeanLab.HelfgottArcs.mconv LeanLab.HelfgottArcs.eta2 LeanLab.HelfgottArcs.etaT2
          (49 * (n / LeanLab.Helfgott2013.xOf N))) ≤
      (Real.sqrt (Real.pi / 2) + 1.9075e-8) * LeanLab.Helfgott2013.xOf N /
        LeanLab.Helfgott2013.κ := by
  let x := LeanLab.Helfgott2013.xOf N
  have hx : 4.9e26 ≤ x :=
    (LeanLab.Helfgott2013.x_bounds (by
      convert hN using 1
      norm_num)).1
  have hx0 : 0 < x := by linarith
  obtain ⟨hint, hbudget⟩ := Feed1122Decomp580b.abel_numerics x hx
  have herror := (Feed1122Decomp580b.abel_star_bound x hx0 _ (by
    intro t ht
    by_cases h : t ≤ 100
    · rw [ite_eq_left h]
      exact Feed1122Decomp580b.psi_small_range t ht h
    · rw [ite_eq_right h]
      exact hPsi t (lt_of_not_ge h)) hint).trans hbudget
  rw [Task580.starWeight_integral] at herror
  change (∑' n : ℕ, (ArithmeticFunction.vonMangoldt n : ℝ) *
    Task580.starWeight (n / x)) ≤ _
  calc
    _ ≤ x * (Real.sqrt (Real.pi / 2) / LeanLab.Helfgott2013.κ) +
        1.9075e-8 * x / LeanLab.Helfgott2013.κ := by
      linarith only [(abs_le.mp herror).2]
    _ = _ := by ring

/-- LEAF. Class EASY. Helfgott 1312.7748v2 page 10 equation 3.5 and
page 49 before equation 6.13. At scale x over 49 and radius r over 49 the
interval widths agree with those at scale x and radius r. At scale x over 49
and unchanged radius r the intervals are wider. -/
theorem major_arcs_scale_sandwich {x δ r : ℝ} (hx : 0 < x) (hδ : 0 ≤ δ) (hr : 0 ≤ r) :
    Task580.majorArcs (x / 49) δ (r / 49) ⊆ Task580.majorArcs x δ r ∧
      Task580.majorArcs x δ r ⊆ Task580.majorArcs (x / 49) δ r := by
  constructor <;> intro α hα
  · simp only [Task580.majorArcs, Set.mem_iUnion] at hα ⊢
    rcases hα with ⟨q, ⟨hq, hqr⟩, a, ha, h⟩
    have hq0 : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
    have hw : (Nat.gcd q 2 * δ * (r / 49) : ℝ) / (2 * q * (x / 49)) =
        (Nat.gcd q 2 * δ * r : ℝ) / (2 * q * x) := by
      field_simp [hq0.ne', hx.ne']
    refine ⟨q, ⟨hq, hqr.trans ?_⟩, a, ha, ?_⟩
    · exact mul_le_mul_of_nonneg_left (div_le_self hr (by norm_num)) (Nat.cast_nonneg _)
    · simpa only [hw] using h
  · simp only [Task580.majorArcs, Set.mem_iUnion] at hα ⊢
    rcases hα with ⟨q, ⟨hq, hqr⟩, a, ha, h⟩
    have hq0 : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
    have hw : (Nat.gcd q 2 * δ * r : ℝ) / (2 * q * x) ≤
        (Nat.gcd q 2 * δ * r : ℝ) / (2 * q * (x / 49)) := by
      have hy : 0 < x / (49 : ℝ) := by positivity
      refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
      gcongr
      exact div_le_self hx.le (by norm_num)
    exact ⟨q, ⟨hq, hqr⟩, a, ha, Set.Ioo_subset_Ioo (by linarith) (by linarith) h⟩

/-- LEAF. Class MEDIUM. Helfgott 1312.7748v2 page 10 equation 3.5 and
page 49 before equation 6.13. The difference between the two major arc
scales contains an open interval in the fundamental period. -/
theorem major_arc_scale_difference_contains_Ioo {x : ℝ} (hx : 4.9e26 ≤ x) :
    Set.Ioo (1e6 / x) (2e6 / x) ⊆
      (Task580.majorArcs (x / 49) 8 150000 \ Task580.majorArcs x 8 150000) ∩
        Set.Ioc 0 1 := by
  have hx0 : 0 < x := by linarith
  intro α hα
  have hα0 : 0 < α := (by positivity : 0 < 1e6 / x).trans hα.1
  have hαx_lo := (div_lt_iff₀ hx0).mp hα.1
  have hαx_hi := (lt_div_iff₀ hx0).mp hα.2
  refine ⟨⟨?_, ?_⟩, ⟨hα0, hα.2.le.trans ((div_le_iff₀ hx0).mpr (by linarith))⟩⟩
  · simp only [Task580.majorArcs, Set.mem_iUnion]
    refine ⟨1, by norm_num, 0, by norm_num, ?_⟩
    norm_num [Set.mem_Ioo]
    constructor
    · exact (neg_lt_zero.mpr (by positivity)).trans hα0
    · apply (lt_div_iff₀ (by positivity : 0 < 2 * (x / 49))).mpr
      nlinarith only [hαx_hi]
  · intro h
    simp only [Task580.majorArcs, Set.mem_iUnion] at h
    rcases h with ⟨q, ⟨hq, hqr⟩, a, ha, hαq⟩
    have hqR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
    have hg : (Nat.gcd q 2 : ℝ) ≤ 2 := by
      exact_mod_cast (Nat.gcd_le_right q (by decide : 0 < 2))
    have hqmax : (q : ℝ) ≤ 300000 := by linarith
    have hnear : |α - (a : ℝ) / q| <
        (Nat.gcd q 2 * (8 : ℝ) * 150000) / (2 * q * x) := by
      apply abs_lt.mpr
      exact ⟨by linarith [hαq.1], by linarith [hαq.2]⟩
    have habs : |α * (q : ℝ) - (a : ℝ)| < 1200000 / x := by
      calc
        _ = |α - (a : ℝ) / q| * q := by
          rw [← abs_of_pos hqR, ← abs_mul]
          congr 1
          rw [abs_of_pos hqR]
          field_simp
        _ < (Nat.gcd q 2 * (8 : ℝ) * 150000) / (2 * q * x) * q :=
          mul_lt_mul_of_pos_right hnear hqR
        _ ≤ _ := by
          have hw : (Nat.gcd q 2 * (8 : ℝ) * 150000) / (2 * q * x) * q =
              Nat.gcd q 2 * 600000 / x := by
            field_simp
            norm_num
          rw [hw]
          exact div_le_div_of_nonneg_right (by linarith) hx0.le
    have ha0 : a = 0 := by
      have hαqhi : α * (q : ℝ) < 600000000000 / x := by
        calc
          _ ≤ α * 300000 := mul_le_mul_of_nonneg_left hqmax hα0.le
          _ < _ := (lt_div_iff₀ hx0).mpr (by nlinarith only [hαx_hi])
      have hαqlo : 0 ≤ α * (q : ℝ) := by positivity
      have he := abs_lt.mp habs
      have hs : (600001200000 : ℝ) / x < 1 := by
        exact (div_lt_iff₀ hx0).mpr (by linarith)
      have h1 : (a : ℝ) < 1 := by linarith [add_div (600000000000 : ℝ) 1200000 x]
      have h2 : (-1 : ℝ) < a := by
        have hs' : (1200000 : ℝ) / x < 1 := (div_lt_iff₀ hx0).mpr (by linarith)
        linarith
      have ha_lt : a < 1 := by exact_mod_cast h1
      have ha_gt : -1 < a := by exact_mod_cast h2
      omega
    subst a
    have hq1 : q = 1 := by simpa using ha
    subst q
    norm_num [Set.mem_Ioo] at hαq
    have hαx := (lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * x)).mp hαq.2
    nlinarith only [hαx, hαx_lo]

/-- LEAF. Class EASY. Helfgott 1312.7748v2 page 10 equation 3.5 and
page 49 before equation 6.13. Changing the scale from x to x over 49 removes
the integral over the added major arcs from the original minor arc integral. -/
theorem setIntegral_minor_scale_split {x : ℝ} (hx : 0 < x) {f : ℝ → ℝ}
    (hf : IntegrableOn f (Set.Ioc 0 1)) :
    (∫ α in Set.Ioc (0 : ℝ) 1 \ Task580.majorArcs x 8 150000, f α) =
      (∫ α in Set.Ioc (0 : ℝ) 1 \ Task580.majorArcs (x / 49) 8 150000, f α) +
        ∫ α in (Task580.majorArcs (x / 49) 8 150000 \ Task580.majorArcs x 8 150000) ∩
          Set.Ioc (0 : ℝ) 1, f α := by
  let C := Set.Ioc (0 : ℝ) 1
  let A := Task580.majorArcs x 8 150000
  let B := Task580.majorArcs (x / 49) 8 150000
  have hAB : A ⊆ B := (major_arcs_scale_sandwich hx (by norm_num) (by norm_num)).2
  have hBm : MeasurableSet B := (Task580.majorArcs_isOpen _ _ _).measurableSet
  have he₁ : (C \ A) ∩ B = (B \ A) ∩ C := by
    ext α
    simp only [Set.mem_inter_iff, Set.mem_sdiff]
    tauto
  have he₂ : (C \ A) \ B = C \ B := by
    ext α
    simp only [Set.mem_sdiff]
    exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, fun ha => h.2 (hAB ha)⟩, h.2⟩⟩
  have h := integral_inter_add_sdiff hBm (hf.mono_set (show C \ A ⊆ C from Set.sdiff_subset))
  rw [he₁, he₂, add_comm] at h
  exact h.symm

/-- LEAF. Class EASY. Helfgott 1312.7748v2 pages 49 to 51, equations
6.13 and 6.17. The exact large prime moment on the original minor arcs
is the moment on the complement of the wider major arcs plus the integral
over the added major arcs. -/
theorem prime_moment_exact_scale_split {x : ℝ} (hx : 0 < x) :
    (∫ α in Set.Ioc (0 : ℝ) 1 \ helfgottMajorArcs x,
      ‖LeanLab.HelfgottArcs.S
          (fun t => LeanLab.HelfgottArcs.mconv LeanLab.HelfgottArcs.eta2
            LeanLab.HelfgottArcs.etaT2 (49 * t)) α x‖ *
        ‖∑' n : ℕ, (if n.Prime ∧ Real.sqrt x < n then
            ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * LeanLab.HelfgottArcs.e (α * n) *
              (LeanLab.HelfgottArcs.etaPlus (n / x) : ℂ) else 0)‖ ^ 2) =
      (∫ α in Set.Ioc (0 : ℝ) 1 \ Task580.majorArcs (x / 49) 8 150000,
        Task573.starNorm x α * ‖Task573.primeSeries x α‖ ^ 2) +
        ∫ α in (Task580.majorArcs (x / 49) 8 150000 \ Task580.majorArcs x 8 150000) ∩
          Set.Ioc (0 : ℝ) 1, Task573.starNorm x α * ‖Task573.primeSeries x α‖ ^ 2 := by
  have hdom : Set.Ioc (0 : ℝ) 1 \ helfgottMajorArcs x =
      Set.Ioc (0 : ℝ) 1 \ Task580.majorArcs x 8 150000 :=
    Task580.minorDomain_eq_majorArcs_complement x
  have hseries (α : ℝ) :
      (∑' n : ℕ, (if n.Prime ∧ Real.sqrt x < n then
          ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * LeanLab.HelfgottArcs.e (α * n) *
            (LeanLab.HelfgottArcs.etaPlus (n / x) : ℂ) else 0)) =
          Task573.primeSeries x α := by
    unfold Task573.primeSeries charSeries
    apply tsum_congr
    intro n
    have he : LeanLab.HelfgottArcs.e (α * n) = LeanLab.Ternary.MMS.e ((n : ℝ) * α) := by
      unfold LeanLab.HelfgottArcs.e LeanLab.Ternary.MMS.e
      rw [mul_comm α (n : ℝ)]
    dsimp only
    by_cases hp : n.Prime ∧ Real.sqrt x < (n : ℝ)
    · simp only [ite_eq_left hp, he]
      ring
    · simp only [ite_eq_right hp, zero_mul]
  simp_rw [hseries]
  change (∫ α in Set.Ioc (0 : ℝ) 1 \ helfgottMajorArcs x,
      Task573.starNorm x α * ‖Task573.primeSeries x α‖ ^ 2) = _
  rw [hdom]
  exact setIntegral_minor_scale_split hx
    (Continuous.integrableOn_Ioc
      ((Task573.starNorm_continuous hx).mul ((Task573.primeSeries_continuous hx).norm.pow 2)))

/-- LEAF. Class EASY. Helfgott 1312.7748v2 page 64, the display immediately
before equation 7.35. The numerator with the page 51 value of c plus
exceeds the decimal used in that display. -/
theorem eq735_log_numerator_gt :
    (13.6164 : ℝ) < Real.log 150001 + 2.3912 := by
  have hl := Real.log_lt_log (by norm_num : (0 : ℝ) < 131072)
    (by norm_num : (131072 : ℝ) < 150001)
  rw [show (131072 : ℝ) = 2 ^ (17 : ℕ) by norm_num, Real.log_pow] at hl
  norm_num at hl
  linarith [Real.log_two_gt_d9]

/-- LEAF. Class EASY. Helfgott 1312.7748v2 page 63 before equation 7.30.
The integral of the Gaussian smoothing on the positive segment of length u,
with the normalization from equation 6.11, is at most 0.2779 times u cubed. -/
theorem minor_gaussian_tail_budget {u : ℝ} (hu : 0 ≤ u) :
    (1.04488 / Real.sqrt (Real.pi / 2)) *
      (∫ t in (0 : ℝ)..u, LeanLab.HelfgottArcs.etaT2 t) ≤ 0.2779 * u ^ 3 := by
  have hs := LeanLab.Helfgott2013.sqrt_pi_half_gt
  have hs0 : 0 < Real.sqrt (Real.pi / 2) := by linarith
  have hphi : ∀ t ∈ Set.Icc (0 : ℝ) u,
      LeanLab.HelfgottArcs.etaT2 t = t ^ 2 * Real.exp (-(t ^ 2) / 2) := by
    intro t ht
    rcases eq_or_lt_of_le ht.1 with he | hp
    · subst t
      norm_num [LeanLab.HelfgottArcs.etaT2]
    · simp [LeanLab.HelfgottArcs.etaT2, hp]
  have hle : (∫ t in (0 : ℝ)..u, LeanLab.HelfgottArcs.etaT2 t) ≤ u ^ 3 / 3 := by
    rw [intervalIntegral.integral_congr (fun t ht => hphi t (Set.uIcc_of_le hu ▸ ht))]
    have hi : Continuous (fun t : ℝ => t ^ 2 * Real.exp (-(t ^ 2) / 2)) := by fun_prop
    calc
      _ ≤ ∫ t in (0 : ℝ)..u, t ^ 2 := by
        refine intervalIntegral.integral_mono_on hu (hi.intervalIntegrable _ _)
          ((continuous_id.pow 2).intervalIntegrable _ _) ?_
        intro t _
        exact mul_le_of_le_one_right (sq_nonneg _) (Real.exp_le_one_iff.mpr
          (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg t)) (by norm_num)))
      _ = _ := by rw [integral_pow]; norm_num
  have hc : (1.04488 : ℝ) / Real.sqrt (Real.pi / 2) ≤ 3 * 0.2779 := by
    rw [div_le_iff₀ hs0]
    nlinarith only [hs]
  calc
    _ ≤ (1.04488 / Real.sqrt (Real.pi / 2)) * (u ^ 3 / 3) :=
      mul_le_mul_of_nonneg_left hle (by positivity)
    _ ≤ (3 * 0.2779) * (u ^ 3 / 3) :=
      mul_le_mul_of_nonneg_right hc (by positivity)
    _ = _ := by ring

/-- LEAF. Class MEDIUM. Helfgott 1312.7748v2 page 63 equations 7.28 to 7.30.
Here S is the full prime square mass and J is a lower bound for the major
arc prime square mass. The two explicit numerical premises give the T budget. -/
theorem minor_T_budget_of_mass_bounds {x S J : ℝ} (hx : 4.9e26 ≤ x)
    (hJS : J ≤ S) (hS : S ≤ 0.640209 * x * Real.log x - 0.021095 * x)
    (hJ : 8.6297 * x ≤ J) :
    (1.04488 / Real.sqrt (Real.pi / 2)) *
      (∫ t in (0 : ℝ)..(2 / Real.log (x / LeanLab.Helfgott2013.κ)),
        LeanLab.HelfgottArcs.etaT2 t) * (S - J) ≤ 3.5776e-4 * x := by
  have hx0 : 0 < x := by linarith
  have hk : LeanLab.Helfgott2013.κ = 49 := rfl
  let L := Real.log (x / LeanLab.Helfgott2013.κ)
  have hy : (10 : ℝ) ^ (25 : ℕ) ≤ x / LeanLab.Helfgott2013.κ := by
    rw [hk, le_div_iff₀ (by norm_num)]
    norm_num
    linarith
  have hLmin : 25 * Real.log 10 ≤ L := by
    have h := Real.log_le_log (by positivity : (0 : ℝ) < 10 ^ (25 : ℕ)) hy
    simpa [L, Real.log_pow] using h
  have hL : 0 < L := by linarith [Real.log_pos (by norm_num : (1 : ℝ) < 10)]
  have hlogx : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
  have hlog_split : Real.log x = L + Real.log 49 := by
    dsimp [L]
    rw [hk, Real.log_div hx0.ne' (by norm_num)]
    ring
  have hraw := sub_le_sub hS hJ
  have hmass : S - J ≤ x * (0.640209 * Real.log x - (0.021095 + 8.6297)) := by
    nlinarith only [hraw]
  obtain ⟨hcoef, hEq, hsub⟩ := LeanLab.Helfgott2013.T_coeffs
  have hcoef' := mul_le_mul_of_nonneg_right hcoef hlogx
  have hnum : (8 * 0.2779 : ℝ) * (0.640209 * Real.log x - (0.021095 + 8.6297)) ≤
      1.42336 * L - 13.69288 := by
    calc
      _ ≤ 1.42336 * Real.log x - 8 * 2.40405 := by
        nlinarith only [hcoef', hEq, hsub]
      _ ≤ _ := by
        rw [hlog_split]
        linarith only [LeanLab.Helfgott2013.T_split]
  have hfac : 0 ≤ (0.2779 : ℝ) * (2 / L) ^ 3 := by positivity
  calc
    _ ≤ 0.2779 * (2 / L) ^ 3 * (S - J) :=
      mul_le_mul_of_nonneg_right (minor_gaussian_tail_budget (by positivity)) (sub_nonneg.mpr hJS)
    _ ≤ 0.2779 * (2 / L) ^ 3 * (x * (0.640209 * Real.log x - (0.021095 + 8.6297))) :=
      mul_le_mul_of_nonneg_left hmass hfac
    _ = (8 * 0.2779 * (0.640209 * Real.log x - (0.021095 + 8.6297))) * (x / L ^ 3) := by ring
    _ ≤ (1.42336 * L - 13.69288) * (x / L ^ 3) :=
      mul_le_mul_of_nonneg_right hnum (by positivity)
    _ = (1.42336 / L ^ 2 - 13.69288 / L ^ 3) * x := by
      field_simp [hL.ne']
    _ ≤ _ := mul_le_mul_of_nonneg_right (LeanLab.Helfgott2013.T_final hLmin) hx0.le

/-- LEAF. Class EASY. Helfgott 1312.7748v2 page 52 after equation 6.20
and page 63 equation 7.29. A lower bound for the full major arc square
mass and an upper bound for the removed square mass give the lower
bound for the retained prime square mass. -/
theorem major_prime_second_moment_lower {μ : Measure ℝ} {full prime : ℝ → ℂ}
    (hfull : MemLp full 2 μ) (hprime : MemLp prime 2 μ) {x : ℝ} (hx : 0 ≤ x)
    (hJ : (8.7052 - 0.0754) * x ≤ ∫ t, ‖full t‖ ^ 2 ∂μ)
    (hE : (∫ t, ‖full t - prime t‖ ^ 2 ∂μ) ≤ 8.4031e-12 * x) :
    8.6297 * x ≤ ∫ t, ‖prime t‖ ^ 2 ∂μ := by
  have hlp (f : ℝ → ℂ) (hf : MemLp f 2 μ) :
      lpNorm f 2 μ = Real.sqrt (∫ t, ‖f t‖ ^ 2 ∂μ) := by
    rw [lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by simp) hf.aestronglyMeasurable]
    norm_num [ENNReal.toReal_ofNat, Real.rpow_two, Real.sqrt_eq_rpow]
  have htriangle := lpNorm_le_lpNorm_add_lpNorm_sub' (f := full) hprime (by norm_num)
  rw [hlp full hfull, hlp prime hprime, hlp (full - prime) (hfull.sub hprime)] at htriangle
  simp only [Pi.sub_apply] at htriangle
  have hlower : Real.sqrt ((8.7052 - 0.0754) * x) - Real.sqrt (8.4031e-12 * x) ≤
      Real.sqrt (∫ t, ‖prime t‖ ^ 2 ∂μ) := by
    linarith only [htriangle, Real.sqrt_le_sqrt hJ, Real.sqrt_le_sqrt hE]
  have hstart : 0 ≤ Real.sqrt ((8.7052 - 0.0754) * x) - Real.sqrt (8.4031e-12 * x) := by
    exact sub_nonneg.mpr (Real.sqrt_le_sqrt (by nlinarith))
  have hsq := pow_le_pow_left₀ hstart hlower 2
  rw [Real.sq_sqrt (integral_nonneg (fun _ => sq_nonneg _)),
    Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 8.7052 - 0.0754),
    Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 8.4031e-12)] at hsq
  calc
    _ ≤ (Real.sqrt (8.7052 - 0.0754) - Real.sqrt 8.4031e-12) ^ 2 * x :=
      mul_le_mul_of_nonneg_right LeanLab.Helfgott2013.J_bound hx
    _ = (Real.sqrt (8.7052 - 0.0754) * Real.sqrt x -
        Real.sqrt 8.4031e-12 * Real.sqrt x) ^ 2 := by
      rw [← mul_sub_right_distrib, mul_pow, Real.sq_sqrt hx]
    _ ≤ _ := hsq

/-- LEAF. Class MEDIUM. Helfgott 1312.7748v2 pages 48, 51 and 52, equations
6.8 and 6.19. For a real terminal radius, the continuously accumulated mass
uses its ordinary density. The remaining mass is weighted at the terminal
radius itself. A constant in the pointwise envelope contributes the same
constant times the full minor arc mass. -/
theorem weighted_integral_real_terminal {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {w s : X → ℝ} (hw0 : ∀ y, 0 ≤ w y) (hwi : Integrable w μ)
    (hsm : AEStronglyMeasurable s μ) (hs0 : ∀ y, 0 ≤ s y) {C : ℝ}
    (hsC : ∀ᵐ y ∂μ, s y ≤ C) {M : ℝ → Set X}
    (hM : ∀ r, MeasurableSet (M r)) (hmono : Monotone M)
    {a b : ℕ} {R : ℝ} (hab : a ≤ b) (hbR : (b : ℝ) ≤ R) (hRb : R ≤ (b : ℝ) + 1)
    {F F' g : ℝ → ℝ} (hF : LeanLab.Helfgott2013.U1538.NondecFTC F F' a R)
    (hg : AntitoneOn g (Set.Icc (a : ℝ) R))
    (hgI : IntervalIntegrable (fun u => g u * F' u) volume a R)
    (hCum : ∀ n ∈ Finset.Icc a b,
      (∫ y in M ((n : ℝ) + 1), w y ∂μ) - (∫ y in M a, w y ∂μ) ≤ F n)
    (offset : ℝ)
    (hEnv : ∀ r ∈ Set.Icc (a : ℝ) R, ∀ᵐ y ∂μ, y ∉ M r → s y ≤ g r + offset) :
    (∫ y in (M a)ᶜ, w y * s y ∂μ) ≤
      g a * F a + (∫ u in (a : ℝ)..R, g u * F' u) +
        g R * ((∫ y in (M a)ᶜ, w y ∂μ) - F R) +
        offset * (∫ y in (M a)ᶜ, w y ∂μ) := by
  have habR : (a : ℝ) ≤ b := by exact_mod_cast hab
  have haR : (a : ℝ) ≤ R := habR.trans hbR
  let G : ℝ → ℝ := fun u => g u + offset
  have hG : AntitoneOn G (Set.Icc (a : ℝ) R) :=
    fun _ hu _ hv huv => add_le_add (hg hu hv huv) le_rfl
  have hGI : IntervalIntegrable (fun u => G u * F' u) volume a R := by
    simpa only [G, add_mul] using hgI.add (hF.2.1.const_mul offset)
  suffices h :
      (∫ y in (M a)ᶜ, w y * s y ∂μ) ≤
        G a * F a + (∫ u in (a : ℝ)..R, G u * F' u) +
          G R * ((∫ y in (M a)ᶜ, w y ∂μ) - F R) by
    have hI : (∫ u in (a : ℝ)..R, G u * F' u) =
        (∫ u in (a : ℝ)..R, g u * F' u) + offset * (F R - F a) := by
      simp only [G, add_mul]
      rw [intervalIntegral.integral_add hgI (hF.2.1.const_mul offset),
        intervalIntegral.integral_const_mul, ← hF.2.2 _ _ le_rfl haR le_rfl]
    rw [hI] at h
    dsimp only [G] at h
    convert h using 1
    ring
  let r : ℕ → ℝ := fun n => min (n : ℝ) R
  have hr_a : r a = (a : ℝ) := min_eq_left haR
  have hr_b : r (b + 1) = R := min_eq_right (by exact_mod_cast hRb)
  have hr_int {n : ℕ} (hn : n ≤ b) : r n = (n : ℝ) :=
    min_eq_left ((show (n : ℝ) ≤ (b : ℝ) by exact_mod_cast hn).trans hbR)
  have hr_mono : Monotone r := fun _ _ h => min_le_min_right _ (by exact_mod_cast h)
  have hr_mem {n : ℕ} (hn : a ≤ n) : r n ∈ Set.Icc (a : ℝ) R :=
    ⟨le_min (by exact_mod_cast hn) haR, min_le_right _ _⟩
  have hradial := Task580.weighted_integral_with_terminal_mass
    (M := M ∘ r) hw0 hwi hsm hs0 hsC (fun n => hM (r n)) (hmono.comp hr_mono)
    hab (fun n => F n) (G ∘ r) (by
      intro n hn
      simp only [Function.comp_apply, hr_a]
      have hsub : M (r (n + 1)) ⊆ M ((n : ℝ) + 1) := by
        apply hmono
        simp [r]
      have hi : (∫ y in M (r (n + 1)), w y ∂μ) ≤ ∫ y in M ((n : ℝ) + 1), w y ∂μ :=
        setIntegral_mono_set hwi.integrableOn (Filter.Eventually.of_forall hw0) hsub.eventuallyLE
      exact (sub_le_sub_right hi _).trans (hCum n hn)) (by
      intro m hm n hn hmn
      exact hG (hr_mem hm.1) (hr_mem hn.1) (hr_mono hmn)) (by
      intro n hn
      exact hEnv (r n) (hr_mem (Finset.mem_Icc.mp hn).1))
  simp only [Function.comp_apply, hr_a, hr_b] at hradial
  have hpartial {u v : ℝ} (hu : (a : ℝ) ≤ u) (huv : u ≤ v) (hv : v ≤ R) :
      G v * (F v - F u) ≤ ∫ t in u..v, G t * F' t := by
    have hsub : Set.uIcc u v ⊆ Set.uIcc (a : ℝ) R := by
      rw [Set.uIcc_of_le huv, Set.uIcc_of_le haR]
      exact Set.Icc_subset_Icc hu hv
    rw [hF.2.2 u v hu huv hv, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on huv
      ((hF.2.1.mono_set hsub).const_mul _) (hGI.mono_set hsub) ?_
    intro t ht
    have htR : t ∈ Set.Icc (a : ℝ) R := ⟨hu.trans ht.1, ht.2.trans hv⟩
    exact mul_le_mul_of_nonneg_right (hG htR ⟨hu.trans huv, hv⟩ ht.2) (hF.1 t htR)
  have hsum :
      (∑ n ∈ Finset.Ico a b, G (r (n + 1)) * (F (↑(n + 1 : ℕ)) - F n)) ≤
        ∫ u in (a : ℝ)..b, G u * F' u := by
    rw [← LeanLab.Helfgott2013.U1538.sum_integral_unit _ hab (hGI.mono_set (by
      rw [Set.uIcc_of_le habR, Set.uIcc_of_le haR]
      exact Set.Icc_subset_Icc le_rfl hbR))]
    refine Finset.sum_le_sum fun n hn => ?_
    obtain ⟨han, hnb⟩ := Finset.mem_Ico.mp hn
    rw [hr_int (Nat.succ_le_of_lt hnb)]
    have hnb' : (n : ℝ) + 1 ≤ b := by
      exact_mod_cast (show n + 1 ≤ b by omega)
    simpa only [Nat.succ_eq_add_one, Nat.cast_add, Nat.cast_one] using
      (hpartial (u := (n : ℝ)) (v := (n : ℝ) + 1)
        (by exact_mod_cast han) (by linarith) (hnb'.trans hbR))
  have hlast := hpartial habR hbR le_rfl
  have htotal :
      (∫ u in (a : ℝ)..b, G u * F' u) + (∫ u in (b : ℝ)..R, G u * F' u) =
        ∫ u in (a : ℝ)..R, G u * F' u := by
    apply intervalIntegral.integral_add_adjacent_intervals
    · apply hGI.mono_set
      rw [Set.uIcc_of_le habR, Set.uIcc_of_le haR]
      exact Set.Icc_subset_Icc le_rfl hbR
    · apply hGI.mono_set
      rw [Set.uIcc_of_le hbR, Set.uIcc_of_le haR]
      exact Set.Icc_subset_Icc habR le_rfl
  have hterminal :
      G R * ((∫ y in (M a)ᶜ, w y ∂μ) - F b) =
        G R * ((∫ y in (M a)ᶜ, w y ∂μ) - F R) + G R * (F R - F b) := by ring
  rw [hterminal] at hradial
  linarith only [hradial, hsum, hlast, htotal]

/-- LEAF. Class MEDIUM. Helfgott 1312.7748v2 pages 47 and 48 Proposition
6.2 and page 52 equation 6.19. The normalized weighted prime moment follows
from cumulative square mass on the major arcs and a pointwise bound for
eta star on their exact x scale complements. -/
theorem prime_moment_radial_on_exact_arcs {x : ℝ} (hx : 0 < x)
    {b : ℕ} {R : ℝ} (hb : 150000 ≤ b) (hbR : (b : ℝ) ≤ R) (hRb : R ≤ (b : ℝ) + 1)
    {F F' g : ℝ → ℝ} (hF : LeanLab.Helfgott2013.U1538.NondecFTC F F' 150000 R)
    (hg : AntitoneOn g (Set.Icc (150000 : ℝ) R))
    (hgI : IntervalIntegrable (fun r => g r * F' r) volume 150000 R)
    (hCum : ∀ n ∈ Finset.Icc 150000 b,
      (∫ α in Task580.majorArcs x 8 ((n : ℝ) + 1) ∩ Set.Ioc (0 : ℝ) 1,
        ‖Task573.primeSeries x α‖ ^ 2) -
      (∫ α in Task580.majorArcs x 8 150000 ∩ Set.Ioc (0 : ℝ) 1,
        ‖Task573.primeSeries x α‖ ^ 2) ≤ F n)
    (offset : ℝ)
    (hEnv : ∀ r ∈ Set.Icc (150000 : ℝ) R, ∀ α ∈ Set.Ioc (0 : ℝ) 1,
      α ∉ Task580.majorArcs x 8 r →
      Task573.starNorm x α ≤ (Real.sqrt (Real.pi / 2) * x / LeanLab.Helfgott2013.κ) *
        (g r + offset)) :
    (∫ α in Task573.minorDomain x, Task573.starNorm x α * ‖Task573.primeSeries x α‖ ^ 2) ≤
      (Real.sqrt (Real.pi / 2) * x / LeanLab.Helfgott2013.κ) *
        (g 150000 * F 150000 + (∫ r in (150000 : ℝ)..R, g r * F' r) +
          g R * ((∫ α in Task573.minorDomain x, ‖Task573.primeSeries x α‖ ^ 2) - F R) +
          offset * (∫ α in Task573.minorDomain x, ‖Task573.primeSeries x α‖ ^ 2)) := by
  let C := Set.Ioc (0 : ℝ) 1
  let M := Task580.majorArcs x 8
  let μ := volume.restrict C
  let A := Real.sqrt (Real.pi / 2) * x / LeanLab.Helfgott2013.κ
  let w := fun α => ‖Task573.primeSeries x α‖ ^ 2
  let s := fun α => Task573.starNorm x α / A
  have hA : 0 < A := by
    dsimp [A, LeanLab.Helfgott2013.κ]
    positivity
  have hw : Integrable w μ := ((Task573.primeSeries_continuous hx).norm.pow 2).integrableOn_Ioc
  have hs : Continuous s := (Task573.starNorm_continuous hx).div_const A
  have hcompact : IsCompact (Set.Icc (0 : ℝ) 1) := isCompact_Icc
  obtain ⟨u, hu⟩ := hcompact.bddAbove_image hs.continuousOn
  have hsB : ∀ᵐ α ∂μ, s α ≤ u := by
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with α hα
    exact hu (Set.mem_image_of_mem _ (Set.Ioc_subset_Icc_self hα))
  have hMeas (r : ℝ) : MeasurableSet (M r) := (Task580.majorArcs_isOpen _ _ _).measurableSet
  have hrestrict (r : ℝ) :
      (∫ α in M r, w α ∂μ) = ∫ α in M r ∩ C, w α := by
    simp only [μ, Measure.restrict_restrict (hMeas r)]
  have hset : (M 150000)ᶜ ∩ C = Task573.minorDomain x := by
    change _ = Task580.minorDomain x
    rw [Task580.minorDomain_eq_majorArcs_complement]
    ext α
    simp only [C, M, Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_sdiff, and_comm]
  have h :=
    weighted_integral_real_terminal (μ := μ) (M := M) (w := w) (s := s)
      (fun _ => sq_nonneg _) hw hs.aestronglyMeasurable
      (fun _ => div_nonneg (norm_nonneg _) hA.le) hsB hMeas
      (Task580.majorArcs_mono hx (by norm_num)) hb hbR hRb hF hg hgI
      (fun n hn => by
        rw [hrestrict, hrestrict]
        exact hCum n hn) offset (fun r hr => by
        filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with α hα hnot
        change Task573.starNorm x α / A ≤ g r + offset
        exact (div_le_iff₀ hA).mpr ((hEnv r hr α hα hnot).trans_eq (mul_comm A _)))
  simp only [μ, Nat.cast_ofNat, Measure.restrict_restrict (hMeas 150000).compl, hset] at h
  have hnorm :
      (∫ α in Task573.minorDomain x, w α * s α) =
        (∫ α in Task573.minorDomain x, Task573.starNorm x α * ‖Task573.primeSeries x α‖ ^ 2) / A := by
    rw [← integral_div]
    apply setIntegral_congr_fun (Task580.minorDomain_measurable x)
    intro α _
    dsimp [s, w]
    ring
  rw [hnorm] at h
  simpa only [mul_comm _ A] using (div_le_iff₀ hA).mp h

/-- LEAF. Class MEDIUM. Helfgott 1312.7748v2 page 36 equation 5.14
and page 51 before equation 6.19. The primes up through 97 suffice
for the lower shift 0.6294 in the logarithmic sieve denominator. -/
theorem sieveConstant_sub_log_two_lower : (0.6294 : ℝ) ≤ Task580.sieveConstant - Real.log 2 := by
  let f : ℕ → ℝ := fun p => if p.Prime then Real.log p / ((p : ℝ) * (p - 1)) else 0
  have hf0 (p : ℕ) : 0 ≤ f p := by
    dsimp [f]
    split_ifs with hp
    · have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
      exact div_nonneg (Real.log_nonneg (by linarith)) (mul_nonneg (by positivity) (by linarith))
    · rfl
  have hf : Summable f := by
    have hs := (Real.summable_one_div_nat_rpow.mpr (by norm_num : (1 : ℝ) < 3 / 2)).mul_left 4
    refine Summable.of_nonneg_of_le hf0 (fun n => ?_) hs
    dsimp [f]
    split_ifs with hp
    · have hn : (2 : ℝ) ≤ n := by exact_mod_cast hp.two_le
      have hn0 : (0 : ℝ) < n := by linarith
      have hlog := Real.log_le_rpow_div hn0.le (by norm_num : (0 : ℝ) < 1 / 2)
      have hnm : 0 < (n : ℝ) - 1 := by linarith
      rw [mul_one_div, div_le_div_iff₀ (mul_pos hn0 hnm) (by positivity)]
      calc
        _ ≤ ((n : ℝ) ^ (1 / 2 : ℝ) / (1 / 2)) * (n : ℝ) ^ (3 / 2 : ℝ) :=
          mul_le_mul_of_nonneg_right hlog (by positivity)
        _ = 2 * (n : ℝ) ^ 2 := by
          rw [div_eq_mul_inv, mul_right_comm, ← Real.rpow_add hn0]
          norm_num
          ring
        _ ≤ _ := by nlinarith
    · positivity
  let b (p : ℕ) : ℝ := 2 ^ Nat.log 2 p
  let v (p : ℕ) : ℝ := ((p : ℝ) - b p) / ((p : ℝ) + b p)
  let lowerLog (p : ℕ) : ℝ := Nat.log 2 p * 0.6931471803 + 2 * v p + (2 / 3) * v p ^ 3
  have hlog (p : ℕ) (hp : p.Prime) : lowerLog p ≤ Real.log p := by
    have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
    have hb0 : 0 < b p := by dsimp [b]; positivity
    have hbp : b p ≤ p := by
      dsimp only [b]
      exact_mod_cast Nat.pow_log_le_self 2 hp.ne_zero
    have hb : Real.log (b p) = Nat.log 2 p * Real.log 2 := by
      simp [b, Real.log_pow]
    have hbin := mul_le_mul_of_nonneg_left Real.log_two_gt_d9.le
      (Nat.cast_nonneg (α := ℝ) (Nat.log 2 p))
    rcases eq_or_lt_of_le hbp with heq | hlt
    · have hv : v p = 0 := by simp [v, heq]
      have hl := (congrArg Real.log heq.symm).trans hb
      simpa [lowerLog, hv, hl] using hbin
    · let a := b p / ((p : ℝ) - b p)
      have ha : 0 < a := div_pos hb0 (sub_pos.mpr hlt)
      have haeq : 1 + a⁻¹ = (p : ℝ) / b p := by
        dsimp [a]
        rw [inv_div]
        field_simp [hb0.ne']
        ring
      have hva : 1 / (2 * a + 1) = v p := by
        dsimp [a, v]
        have hden : 0 < (p : ℝ) - b p := sub_pos.mpr hlt
        field_simp [hden.ne', (by positivity : (p : ℝ) + b p ≠ 0)]
        ring
      have ht := LeanLab.ChenExplicit.Gamma.log_one_add_inv_ge_sum ha 2
      simp only [Finset.sum_range_succ, Finset.sum_range_zero] at ht
      norm_num at ht
      have hiv : (2 * a + 1)⁻¹ = v p := (one_div _).symm.trans hva
      rw [← inv_pow, hiv, haeq, Real.log_div hp0.ne' hb0.ne', hb] at ht
      dsimp [lowerLog]
      linarith
  let P : Finset ℕ := (Finset.range 98).filter Nat.Prime
  have hnumeric :
      (0.74537 : ℝ) ≤ ∑ p ∈ P, lowerLog p / ((p : ℝ) * (p - 1)) := by
    simp only [P, Finset.sum_filter, Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num [lowerLog, v, b]
  have hpartial : (0.74537 : ℝ) ≤ ∑ p ∈ P, f p := by
    refine hnumeric.trans (Finset.sum_le_sum fun p hp => ?_)
    have hp' : p.Prime := (Finset.mem_filter.mp hp).2
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp'.two_le
    simp only [f, hp', ite_true]
    exact div_le_div_of_nonneg_right (hlog p hp') (mul_nonneg (by positivity) (by linarith))
  have htotal := hpartial.trans (hf.sum_le_tsum P (fun p _ => hf0 p))
  change (0.6294 : ℝ) ≤ Real.eulerMascheroniConstant + (∑' p, f p) - Real.log 2
  linarith [LeanLab.ChenExplicit.Gamma.gamma_gt, Real.log_two_lt_d9]

/-- LEAF. Class MEDIUM. Helfgott 1312.7748v2 page 51 before equation 6.19.
Between the initial and terminal radii, the enlarged radius r plus one
satisfies the size and power hypotheses of Corollary 5.7 on page 44. -/
theorem minor_sieve_radius_conditions {x r : ℝ} (hx : 4.9e26 ≤ x)
    (hr : 150000 ≤ r) (hr₁ : r ≤ (3 / 8) * (x / 49) ^ (4 / 15 : ℝ)) :
    1e5 ≤ r + 1 ∧ (20000 * (r + 1)) ^ 2 ≤ x / (2 * 8) ∧
      2 * (r + 1) ≤ (2 * Real.sqrt (x / (2 * 8))) ^ (0.6 : ℝ) := by
  let y := x / 49
  have hy : 1e25 ≤ y := (le_div_iff₀ (by norm_num)).mpr (by norm_num; linarith)
  have hy₀ : 0 < y := by linarith
  have hy₁ : 1 ≤ y := by linarith
  let A := y ^ (4 / 15 : ℝ)
  have hA : 8 ≤ A := by
    calc
      (8 : ℝ) = (4096 : ℝ) ^ (1 / 4 : ℝ) := by
        rw [show (4096 : ℝ) = 8 ^ (4 : ℕ) by norm_num, ← Real.rpow_natCast,
          ← Real.rpow_mul (by norm_num)]
        norm_num
      _ ≤ y ^ (1 / 4 : ℝ) := Real.rpow_le_rpow (by norm_num) (by linarith) (by norm_num)
      _ ≤ A := Real.rpow_le_rpow_of_exponent_le hy₁ (by norm_num)
  have hB : (1e10 : ℝ) ≤ y ^ (7 / 15 : ℝ) := by
    calc
      (1e10 : ℝ) = (1e25 : ℝ) ^ (2 / 5 : ℝ) := by
        rw [show (1e25 : ℝ) = (1e5 : ℝ) ^ (5 : ℕ) by norm_num, ← Real.rpow_natCast,
          ← Real.rpow_mul (by norm_num)]
        norm_num
      _ ≤ y ^ (2 / 5 : ℝ) := Real.rpow_le_rpow (by norm_num) hy (by norm_num)
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hy₁ (by norm_num)
  have hprod : A ^ 2 * y ^ (7 / 15 : ℝ) = y := by
    dsimp [A]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hy₀.le, ← Real.rpow_add hy₀]
    norm_num
  have hry : r ≤ (3 / 8) * A := hr₁
  have hxs : (49 : ℝ) * y = x := by dsimp [y]; ring
  refine ⟨by linarith, ?_, ?_⟩
  · calc
      (20000 * (r + 1)) ^ 2 ≤ (20000 * A) ^ 2 :=
        pow_le_pow_left₀ (by linarith) (by linarith) 2
      _ = 20000 ^ 2 * A ^ 2 := by ring
      _ ≤ (49 / 16) * (y ^ (7 / 15 : ℝ) * A ^ 2) := by
        have hcoef : (20000 : ℝ) ^ 2 ≤ 49 / 16 * y ^ (7 / 15 : ℝ) := by
          norm_num
          linarith
        nlinarith only [mul_le_mul_of_nonneg_right hcoef (sq_nonneg A)]
      _ = _ := by rw [mul_comm (y ^ (7 / 15 : ℝ)), hprod]; linarith
  · have hsqrt : Real.sqrt y ≤ 2 * Real.sqrt (x / (2 * 8)) := by
      have h := Real.sqrt_le_sqrt (show y ≤ x / (2 * 8) by dsimp [y]; linarith)
      linarith [Real.sqrt_nonneg (x / (2 * 8))]
    calc
      2 * (r + 1) ≤ A := by linarith
      _ ≤ y ^ (3 / 10 : ℝ) := Real.rpow_le_rpow_of_exponent_le hy₁ (by norm_num)
      _ = (Real.sqrt y) ^ (0.6 : ℝ) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hy₀.le]
        norm_num
      _ ≤ _ := Real.rpow_le_rpow (Real.sqrt_nonneg _) hsqrt (by norm_num)

/-- LEAF. Class EASY. Helfgott 1312.7748v2 pages 44 and 51, Corollary 5.7
and the cumulative arc mass before equation 6.19. The printed ratio is at
most the simpler logarithmic envelope with the book numerator shift. -/
theorem minor_sieve_ratio_le {x r : ℝ} (hx : 4.9e26 ≤ x) (hr : 150000 ≤ r) :
    (Real.log (2 * (r + 1)) + 1.36) /
        (Real.log (2 * Real.sqrt (x / (2 * 8))) + Task580.sieveConstant) ≤
      (Real.log (r + 1) + 2.0532) / (Real.log x / 2 + 0.6294) := by
  have hx0 : 0 < x := by linarith
  have hr0 : 0 < r + 1 := by linarith
  have hden :
      Real.log (2 * Real.sqrt (x / (2 * 8))) = Real.log x / 2 - Real.log 2 := by
    rw [Real.log_mul (by norm_num) (Real.sqrt_pos.mpr (by positivity)).ne',
      Real.sqrt_eq_rpow, Real.log_rpow (by positivity), Real.log_div hx0.ne' (by norm_num)]
    rw [show (2 * 8 : ℝ) = 2 ^ (4 : ℕ) by norm_num, Real.log_pow]
    ring
  have hlogx : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
  have hd0 : 0 < Real.log x / 2 + (0.6294 : ℝ) := by linarith
  have hd : Real.log x / 2 + (0.6294 : ℝ) ≤
      Real.log (2 * Real.sqrt (x / (2 * 8))) + Task580.sieveConstant := by
    rw [hden]
    linarith [sieveConstant_sub_log_two_lower]
  have hn₀ : 0 ≤ Real.log (2 * (r + 1)) + (1.36 : ℝ) := by
    have h := Real.log_nonneg (show 1 ≤ 2 * (r + 1) by linarith)
    linarith
  have hn : Real.log (2 * (r + 1)) + (1.36 : ℝ) ≤ Real.log (r + 1) + 2.0532 := by
    rw [Real.log_mul (by norm_num) hr0.ne']
    linarith [Real.log_two_lt_d9]
  exact (div_le_div_of_nonneg_left hn₀ hd0 hd).trans
    (div_le_div_of_nonneg_right hn hd0.le)

/-- LEAF. Class MEDIUM. Helfgott 1312.7748v2 page 44 Corollary 5.7
and page 51 before equation 6.19. The cited sieve gives the cumulative
large prime mass for the exact x scale arcs. Parseval identifies the
normalizing mass on the full period. -/
theorem prime_moment_prefix_of_cor57 {x r : ℝ} (hx : 4.9e26 ≤ x)
    (hr : 150000 ≤ r) (hr₁ : r ≤ (3 / 8) * (x / 49) ^ (4 / 15 : ℝ))
    (hCor57 : ∀ (a : ℕ → ℂ) (Q₀ : ℝ), 1e5 ≤ Q₀ →
      (20000 * Q₀) ^ 2 ≤ x / (2 * 8) →
      2 * Q₀ ≤ (2 * Real.sqrt (x / (2 * 8))) ^ (0.6 : ℝ) →
      Summable (fun n => ‖a n‖) → Summable (fun n => ‖a n‖ ^ 2) →
      (∀ n : ℕ, ¬n.Prime ∨ (n : ℝ) ≤ Real.sqrt x → a n = 0) →
      (∫ α in Task580.majorArcs x 8 Q₀ ∩ Set.Ioc (0 : ℝ) 1, ‖charSeries a α‖ ^ 2) ≤
        (Real.log (2 * Q₀) + 1.36) /
          (Real.log (2 * Real.sqrt (x / (2 * 8))) + Task580.sieveConstant) *
            ∑' n, ‖a n‖ ^ 2) :
    (∫ α in Task580.majorArcs x 8 (r + 1) ∩ Set.Ioc (0 : ℝ) 1,
      ‖Task573.primeSeries x α‖ ^ 2) ≤
      ((Real.log (r + 1) + 2.0532) / (Real.log x / 2 + 0.6294)) *
        ∫ α in Set.Ioc (0 : ℝ) 1, ‖Task573.primeSeries x α‖ ^ 2 := by
  let a : ℕ → ℂ := fun n => if n.Prime ∧ Real.sqrt x < (n : ℝ) then
    ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) *
      (LeanLab.HelfgottArcs.etaPlus (n / x) : ℂ) else 0
  have hx0 : 0 < x := by linarith
  have ha : Summable fun n => ‖a n‖ := by
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) ?_
      (etaPlus_coefficients_summable hx0)
    intro n
    dsimp [a]
    split_ifs
    · exact le_rfl
    · simp only [norm_zero]
      positivity
  have ha2 : Summable fun n => ‖a n‖ ^ 2 := by
    have hdiag : Function.Injective (fun n : ℕ => (n, n)) := fun _ _ h => congrArg Prod.fst h
    simpa only [Function.comp_def, norm_mul, ← pow_two] using (ha.mul_norm ha).comp_injective hdiag
  have hsupport (n : ℕ) (hn : ¬n.Prime ∨ (n : ℝ) ≤ Real.sqrt x) : a n = 0 := by
    dsimp only [a]
    exact ite_eq_right (fun h => hn.elim (fun hn => hn h.1) (fun hn => (not_lt_of_ge hn) h.2))
  have hparseval := Task580.charSeries_parseval a ha
  obtain ⟨hQ, hsize, hpower⟩ := minor_sieve_radius_conditions hx hr hr₁
  change (∫ α in Task580.majorArcs x 8 (r + 1) ∩ Set.Ioc (0 : ℝ) 1, ‖charSeries a α‖ ^ 2) ≤
    ((Real.log (r + 1) + 2.0532) / (Real.log x / 2 + 0.6294)) *
      ∫ α in Set.Ioc (0 : ℝ) 1, ‖charSeries a α‖ ^ 2
  rw [hparseval]
  exact (hCor57 a (r + 1) hQ hsize hpower ha ha2 hsupport).trans
    (mul_le_mul_of_nonneg_right (minor_sieve_ratio_le hx hr)
      (tsum_nonneg (fun _ => sq_nonneg _)))

/-- LEAF. Class MEDIUM. Helfgott 1312.7748v2 pages 59 and 60 equations
7.16 and 7.20. The normalized eta star mass tends to its integral.
The prime number theorem and the integrable Gaussian derivative give
the asymptotic without a numerical threshold. -/
theorem helfgott_star_mass_div_tendsto :
    Filter.Tendsto (fun x : ℝ =>
      (∑' n : ℕ, (ArithmeticFunction.vonMangoldt n : ℝ) *
        Task580.starWeight (n / x)) / x) Filter.atTop
      (𝓝 (Real.sqrt (Real.pi / 2) / LeanLab.Helfgott2013.κ)) := by
  let F (x s : ℝ) := -(Chebyshev.psi (x * s) / x) * deriv Task580.starWeight s
  have hpsi : ∀ t : ℝ, Chebyshev.psi t =
      ∑ n ∈ Finset.range (⌊t⌋₊ + 1), (ArithmeticFunction.vonMangoldt n : ℝ) := by
    intro t
    rw [Chebyshev.psi_eq_sum_Icc, ← Nat.range_succ_eq_Icc_zero]
  have hm : Measurable Chebyshev.psi := by
    simp_rw [show Chebyshev.psi = _ from funext hpsi]
    exact Feed1122Decomp580bP2.measurable_psiSum
  have hPNT : Filter.Tendsto (fun t : ℝ => Chebyshev.psi t / t) Filter.atTop (𝓝 1) := by
    obtain ⟨c, hc, K, hK⟩ := LeanLab.PNTPort.psi_explicit_strong
    have hroot := Real.tendsto_sqrt_atTop.comp Real.tendsto_log_atTop
    have hdecay : Filter.Tendsto
        (fun t : ℝ => Real.exp (-c * Real.sqrt (Real.log t))) Filter.atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (hroot.const_mul_atTop_of_neg (neg_lt_zero.mpr hc))
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    refine squeeze_zero_norm' ?_ (by simpa using hdecay.const_mul K)
    filter_upwards [Filter.eventually_ge_atTop (2 : ℝ)] with t ht
    have ht0 : 0 < t := by linarith
    have h := hK t ht
    rw [Real.norm_of_nonneg (norm_nonneg _), Real.norm_eq_abs, div_sub_one ht0.ne', abs_div,
      abs_of_pos ht0, div_le_iff₀ ht0]
    rw [neg_mul, mul_right_comm] at h
    exact h
  have hFi (x : ℝ) : AEStronglyMeasurable (F x) (volume.restrict (Set.Ioi 0)) := by
    have h : Measurable (fun s : ℝ => Chebyshev.psi (x * s) / x) :=
      (hm.comp ((measurable_const (a := x)).mul measurable_id)).div_const x
    exact (h.neg.mul (measurable_deriv _)).aestronglyMeasurable
  have hD := Feed1122Decomp580bP2.abel_deriv_moment.1
  have hconv := tendsto_integral_filter_of_dominated_convergence
    (μ := volume.restrict (Set.Ioi (0 : ℝ))) (F := F)
    (f := fun s => -s * deriv Task580.starWeight s)
    (fun s => (Real.log 4 + 4) * (s * |deriv Task580.starWeight s|))
    (Filter.Eventually.of_forall hFi) (by
      filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with x hx
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
      have hs0 : 0 < s := hs
      dsimp only [F]
      rw [Real.norm_eq_abs, abs_mul, abs_neg,
        abs_of_nonneg (div_nonneg (Chebyshev.psi_nonneg _) hx.le), ← mul_assoc]
      apply mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
      apply (div_le_iff₀ hx).mpr
      calc
        _ ≤ (Real.log 4 + 4) * (x * s) :=
          Chebyshev.psi_le_const_mul_self (by positivity)
        _ = _ := by ring)
    (hD.const_mul _) (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
      have hs0 : 0 < s := hs
      have ht : Filter.Tendsto (fun x : ℝ => x * s) Filter.atTop Filter.atTop :=
        Filter.tendsto_id.atTop_mul_const hs0
      have h := ((hPNT.comp ht).mul_const s).neg.mul_const (deriv Task580.starWeight s)
      simp only [one_mul, Function.comp_def] at h
      refine h.congr' ?_
      filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with x hx
      change -(Chebyshev.psi (x * s) / (x * s) * s) * deriv Task580.starWeight s =
        -(Chebyshev.psi (x * s) / x) * deriv Task580.starWeight s
      field_simp [hx.ne', hs0.ne'])
  have hlim :
      (∫ s in Set.Ioi (0 : ℝ), -s * deriv Task580.starWeight s) =
        Real.sqrt (Real.pi / 2) / LeanLab.Helfgott2013.κ := by
    have h := Feed1122Decomp580bP2.abel_mass_identity 1 one_pos
    rw [Task580.starWeight_integral] at h
    simpa only [one_mul, div_one, neg_mul, integral_neg] using h.symm
  rw [hlim] at hconv
  refine hconv.congr' ?_
  filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with x hx
  rw [Feed1122Decomp580bP2.abel_sum_identity x hx]
  simp_rw [← hpsi]
  let g : ℝ → ℝ := fun t => Chebyshev.psi t * deriv Task580.starWeight (t / x) / x
  calc
    (∫ s in Set.Ioi (0 : ℝ), F x s) = -(∫ s in Set.Ioi (0 : ℝ), g (s * x)) := by
      rw [← integral_neg]
      apply setIntegral_congr_fun measurableSet_Ioi
      intro s _
      dsimp [F, g]
      rw [mul_comm s x, mul_div_cancel_left₀ s hx.ne']
      ring
    _ = -(∫ s in Set.Ioi (0 : ℝ), g s) / x := by
      rw [integral_comp_mul_right_Ioi g 0 hx]
      simp only [zero_mul, smul_eq_mul]
      ring

/-- LEAF. Class EASY. Helfgott 1312.7748v2 page 64 equation 7.35.
At log x equal to one hundred, insert the stated upper bound for S and
lower bound for the retained major arc mass. The resulting expression
with the stated upper bound for g at r zero exceeds the printed budget. -/
theorem eq735_initial_budget_obstruction :
    (0.36155 : ℝ) <
      0.041014 * ((Real.log 150001 + 2.3912) / (100 / 2 + 0.6294) *
        (0.640209 * 100 - 0.021095) - 8.6297) := by
  have hlog := Real.log_lt_log (by norm_num : (0 : ℝ) < 131072)
    (by norm_num : (131072 : ℝ) < 150001)
  rw [show (131072 : ℝ) = 2 ^ (17 : ℕ) by norm_num, Real.log_pow] at hlog
  have hnum : (14.17 : ℝ) < Real.log 150001 + 2.3912 := by
    norm_num at hlog
    linarith [Real.log_two_gt_d9]
  have hdiv := div_lt_div_of_pos_right hnum
    (by norm_num : (0 : ℝ) < 100 / 2 + 0.6294)
  have hS := mul_lt_mul_of_pos_right hdiv (by norm_num : (0 : ℝ) < 0.640209 * 100 - 0.021095)
  have hM := mul_lt_mul_of_pos_left (sub_lt_sub_right hS (8.6297 : ℝ))
    (by norm_num : (0 : ℝ) < 0.041014)
  exact lt_trans (by norm_num) hM

/-- LEAF. Class MEDIUM. Helfgott 1312.7748v2 page 52 equations 6.21 and 6.22.
The logarithmic square moment with density r to the power minus three
halves has the stated polynomial boundary value at the initial radius. -/
theorem minor_integral_log_square {a : ℝ} (ha : 1 ≤ a) :
    (∫ r in Set.Ioi a, Real.log (2 * r) ^ 2 * r ^ (-(3 / 2 : ℝ))) =
      2 * (Real.log (2 * a) ^ 2 + 4 * Real.log (2 * a) + 8) / Real.sqrt a := by
  let b := Real.log a
  let c := Real.log 2
  let E (s : ℝ) := Real.exp (-(1 / 2) * s)
  let f (s : ℝ) := (c + s) ^ 2 * E s
  let F (s : ℝ) := -2 * ((c + s) ^ 2 + 4 * (c + s) + 8) * E s
  have ha0 : 0 < a := by linarith
  have hb : 0 ≤ b := Real.log_nonneg ha
  have hsub : (∫ r in Set.Ioi a, Real.log (2 * r) ^ 2 * r ^ (-(3 / 2 : ℝ))) =
      ∫ s in Set.Ioi b, f s := by
    rw [← Real.exp_log ha0, ← integral_comp_exp_Ioi]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro s _
    dsimp only [f, E, c]
    rw [smul_eq_mul, Real.log_mul (by norm_num) (Real.exp_pos s).ne', Real.log_exp,
      ← Real.exp_mul]
    rw [mul_left_comm, ← Real.exp_add]
    congr 2
    ring
  have hderiv (s : ℝ) : HasDerivAt F (f s) s := by
    have hbase : HasDerivAt (fun t : ℝ => c + t) 1 s := (hasDerivAt_id s).const_add c
    have hpoly := ((hbase.pow 2).add (hbase.const_mul 4)).add_const 8
    have he := ((hasDerivAt_id s).const_mul (-(1 / 2 : ℝ))).exp
    refine ((hpoly.const_mul (-2)).mul he).congr_deriv ?_
    norm_num [f, E]
    ring
  have hm (n : ℕ) : IntegrableOn (fun s : ℝ => s ^ n * E s) (Set.Ioi b) := by
    refine IntegrableOn.mono_set ?_ (Set.Ioi_subset_Ioi hb)
    have hn : (-1 : ℝ) < n := lt_of_lt_of_le (by norm_num) (Nat.cast_nonneg n)
    simpa [E, Real.rpow_natCast, neg_mul, Real.rpow_one] using
      (integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := n) (b := 1 / 2)
        hn (by norm_num) (by norm_num))
  have hI : IntegrableOn f (Set.Ioi b) := by
    have h₀ : IntegrableOn E (Set.Ioi b) := by simpa using hm 0
    have h₁ : IntegrableOn (fun s => s * E s) (Set.Ioi b) := by simpa using hm 1
    refine ((hm 2).add (h₁.const_mul (2 * c)) |>.add (h₀.const_mul (c ^ 2))).congr_fun
      (fun s _ => ?_) measurableSet_Ioi
    dsimp [f]
    ring
  have hdec (n : ℕ) : Filter.Tendsto (fun s : ℝ => s ^ n * E s) Filter.atTop (𝓝 0) := by
    simpa [E, Real.rpow_natCast, neg_mul] using
      tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero n (1 / 2) (by norm_num)
  have h₀ : Filter.Tendsto E Filter.atTop (𝓝 0) := by simpa using hdec 0
  have h₁ : Filter.Tendsto (fun s => s * E s) Filter.atTop (𝓝 0) := by simpa using hdec 1
  have hlim : Filter.Tendsto F Filter.atTop (𝓝 0) := by
    have h := (((hdec 2).add (h₁.const_mul (2 * c + 4))).add
      (h₀.const_mul (c ^ 2 + 4 * c + 8))).const_mul (-2)
    simp only [mul_zero, add_zero] at h
    refine h.congr fun s => ?_
    dsimp [F]
    ring
  rw [hsub, integral_Ioi_of_hasDerivAt_of_tendsto' (fun s _ => hderiv s) hI hlim]
  dsimp [F, E, c, b]
  rw [zero_sub, Real.log_mul (by norm_num) ha0.ne', Real.sqrt_eq_rpow, Real.rpow_def_of_pos ha0]
  simp only [div_eq_mul_inv, ← Real.exp_neg]
  rw [show -(1 * (2 : ℝ)⁻¹) * Real.log a = -(Real.log a * (1 * (2 : ℝ)⁻¹)) by ring]
  ring

/-- LEAF. Class MEDIUM. Helfgott 1312.7748v2 pages 51 and 52
equations 6.18 to 6.20. Insert the logarithmic prime prefix into the
real terminal radial transfer. The shift 2.0532 is from the book
page 252 before equation 13.20. -/
theorem prime_moment_radial_of_log_prefix {x : ℝ} (hx : 4.9e26 ≤ x)
    {b : ℕ} {R : ℝ} (hb : 150000 ≤ b) (hbR : (b : ℝ) ≤ R) (hRb : R ≤ (b : ℝ) + 1)
    {g : ℝ → ℝ} (hg : AntitoneOn g (Set.Icc (150000 : ℝ) R))
    (hgI : IntervalIntegrable (fun r => g r / (r + 1)) volume 150000 R)
    (offset : ℝ)
    (hEnv : ∀ r ∈ Set.Icc (150000 : ℝ) R, ∀ α ∈ Set.Ioc (0 : ℝ) 1,
      α ∉ Task580.majorArcs x 8 r →
      Task573.starNorm x α ≤ (Real.sqrt (Real.pi / 2) * x / LeanLab.Helfgott2013.κ) *
        (g r + offset)) :
    let S := ∫ α in Set.Ioc (0 : ℝ) 1, ‖Task573.primeSeries x α‖ ^ 2
    let J := ∫ α in Task580.majorArcs x 8 150000 ∩ Set.Ioc (0 : ℝ) 1,
      ‖Task573.primeSeries x α‖ ^ 2
    let D := Real.log x / 2 + 0.6294
    let H := fun r : ℝ => (Real.log (r + 1) + 2.0532) / D
    (∀ n ∈ Finset.Icc (150000 : ℕ) b,
      (∫ α in Task580.majorArcs x 8 ((n : ℝ) + 1) ∩ Set.Ioc (0 : ℝ) 1,
        ‖Task573.primeSeries x α‖ ^ 2) ≤ H n * S) →
    (∫ α in Task573.minorDomain x, Task573.starNorm x α * ‖Task573.primeSeries x α‖ ^ 2) ≤
      (Real.sqrt (Real.pi / 2) * x / LeanLab.Helfgott2013.κ) *
        (g 150000 * (H 150000 * S - J) + S / D * (∫ r in (150000 : ℝ)..R, g r / (r + 1)) +
          g R * ((1 - H R) * S) + offset * (S - J)) := by
  intro S J D H hPrefix
  let F (r : ℝ) := (Real.log (r + 1) + 2.0532) * (S / D) - J
  let F' (r : ℝ) := (S / D) / (r + 1)
  have hx0 : 0 < x := by linarith
  have hS0 : 0 ≤ S := integral_nonneg (fun _ => sq_nonneg _)
  have hD : 0 < D := by
    have := Real.log_nonneg (show 1 ≤ x by linarith)
    dsimp [D]
    linarith
  have hR : (150000 : ℝ) ≤ R := (by exact_mod_cast hb : (150000 : ℝ) ≤ b).trans hbR
  have hEq (r : ℝ) : F r = H r * S - J := by
    dsimp [F, H]
    ring
  have hder (r : ℝ) (hr : 150000 ≤ r) : HasDerivAt F (F' r) r := by
    have hn : r + 1 ≠ 0 := by linarith
    have h := ((Real.hasDerivAt_log hn).comp r ((hasDerivAt_id r).add_const 1)).add_const 2.0532
    refine ((h.mul_const (S / D)).sub_const J).congr_deriv ?_
    simp [F', div_eq_mul_inv, mul_comm]
  have hcont : ContinuousOn F' (Set.Ici (150000 : ℝ)) :=
    continuousOn_const.div (continuous_id.add continuous_const).continuousOn
      (fun r hr => by have : 150000 ≤ r := hr; linarith)
  have hFTC : LeanLab.Helfgott2013.U1538.NondecFTC F F' 150000 R := by
    refine ⟨fun r hr => div_nonneg (div_nonneg hS0 hD.le)
      (by linarith [hr.1]), ?_, ?_⟩
    · apply ContinuousOn.intervalIntegrable
      rw [Set.uIcc_of_le hR]
      exact hcont.mono Set.Icc_subset_Ici_self
    · intro u v hau huv hvR
      have hsub : Set.uIcc u v ⊆ Set.Ici (150000 : ℝ) := by
        rw [Set.uIcc_of_le huv]
        exact fun _ hz => hau.trans hz.1
      exact (intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun r hr => hder r (hsub hr)) (hcont.mono hsub).intervalIntegrable).symm
  have hprod : (fun r => g r * F' r) = fun r => S / D * (g r / (r + 1)) := by
    funext r
    dsimp [F']
    ring
  have hgF : IntervalIntegrable (fun r => g r * F' r) volume 150000 R := by
    rw [hprod]
    exact hgI.const_mul _
  have hminor :
      (∫ α in Task573.minorDomain x, ‖Task573.primeSeries x α‖ ^ 2) = S - J := by
    have hint : IntegrableOn (fun α => ‖Task573.primeSeries x α‖ ^ 2) (Set.Ioc (0 : ℝ) 1) :=
      ((Task573.primeSeries_continuous hx0).norm.pow 2).integrableOn_Ioc
    have h := integral_inter_add_sdiff
      (Task580.majorArcs_isOpen x 8 150000).measurableSet hint
    have hd : Task573.minorDomain x = Set.Ioc (0 : ℝ) 1 \ Task580.majorArcs x 8 150000 :=
      Task580.minorDomain_eq_majorArcs_complement x
    rw [hd, eq_sub_iff_add_eq, add_comm]
    simpa only [S, J, Set.inter_comm] using h
  have h := prime_moment_radial_on_exact_arcs hx0 hb hbR hRb hFTC hg hgF
    (fun n hn => by rw [hEq]; exact sub_le_sub_right (hPrefix n hn) J) offset hEnv
  rw [hEq, hEq, hminor, hprod, intervalIntegral.integral_const_mul] at h
  have hterm : S - J - (H R * S - J) = (1 - H R) * S := by ring
  rwa [hterm] at h

end LeanLab.Ternary.Task420
