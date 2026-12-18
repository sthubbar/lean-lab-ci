import LeanLab.KumchevLiu2007.VonMangoldtWindow870
import LeanLab.Halupczok2012.LongSW831

/-!
The primitive von Mangoldt square energy of Liu and Zhan, pages 388 and
389, in the wider range where the long interval Siegel Walfisz theorem
gives enough saving. AI wrote the Lean code.
-/

namespace LeanLab.KumchevLiu2007.BlockSplit628

open Filter
open LeanLab.Halupczok2012 (kRange)
open LeanLab.Halupczok2012.Split398aMajor (deltaChi)
open LeanLab.Halupczok2012.Split398aMajorLeaves (kRange_eq_floor_Ioc)

/-- The dyadic von Mangoldt square energy saves any fixed power of the
logarithm when the width is at least y divided by a fixed power of log y.
This range uses only the long interval character estimate. -/
theorem dyadic_vonMangoldt_energy_wide (B A D : ℝ)
    (hB : 0 < B) (hA : 0 < A) (hD : 0 < D) :
    ∃ C y0 : ℝ, 0 < C ∧ ∀ y : ℝ, y0 ≤ y → ∀ u : ℝ,
      y / Real.log y ^ D ≤ u → u ≤ y → ∀ q : ℕ,
      1 ≤ q → (q : ℝ) ≤ Real.log y ^ B → ∀ χ : DirichletCharacter ℂ q,
        dyadicSquareEnergy y u
          (squareCharacterCoefficient χ
            (fun m => ((ArithmeticFunction.vonMangoldt m : ℝ) : ℂ)) (fun _ => 1)) ≤
          C * u ^ 2 / Real.log y ^ A := by
  classical
  let R := D + A / 2
  have hR : 0 < R := by dsimp [R]; positivity
  obtain ⟨K, T, hSW⟩ := LeanLab.Halupczok2012.LongSW831.long_siegel_walfisz
    (B + 1) R (by positivity) hR
  have log_large : ∀ᶠ y : ℝ in atTop, (2 : ℝ) ^ (B + 1) ≤ Real.log y :=
    Real.tendsto_log_atTop.eventually_ge_atTop _
  have root_large : ∀ᶠ y : ℝ in atTop, max T 2 ≤ y ^ (1 / 2 : ℝ) :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).eventually_ge_atTop _
  have log_small := (isLittleO_log_rpow_rpow_atTop R (by norm_num : (0 : ℝ) < 1 / 2)).bound one_pos
  obtain ⟨y0, hy0⟩ := eventually_atTop.mp (log_large.and (root_large.and log_small))
  let F := 2 * max K 0 * (2 : ℝ) ^ R + 1
  have hF : 0 < F := by dsimp [F]; positivity
  refine ⟨4 * F ^ 2, max y0 2, by positivity, ?_⟩
  intro y hy u hul huu q hq hqy χ
  obtain ⟨hlog, hroot, hsmall⟩ := hy0 y ((le_max_left _ _).trans hy)
  have hy2 : 2 ≤ y := (le_max_right _ _).trans hy
  have hypos : 0 < y := by linarith
  set L := Real.log y
  have hL : 0 < L := Real.log_pos (by linarith)
  have hLR : 0 < L ^ R := Real.rpow_pos_of_pos hL _
  have hu : 0 ≤ u := (div_nonneg hypos.le (Real.rpow_nonneg hL.le _)).trans hul
  have hsmall' : L ^ R ≤ Real.sqrt y := by
    rw [Real.sqrt_eq_rpow]
    simpa only [one_mul, Real.norm_of_nonneg (Real.rpow_nonneg hL.le R),
      Real.norm_of_nonneg (Real.rpow_nonneg hypos.le (1 / 2 : ℝ))] using hsmall
  rw [← Real.sqrt_eq_rpow] at hroot
  let c := squareCharacterCoefficient χ
    (fun m => ((ArithmeticFunction.vonMangoldt m : ℝ) : ℂ)) (fun _ => 1)
  have hpref (x : ℝ) (hx : x ∈ Set.Icc (Real.sqrt y) (Real.sqrt (3 * y))) :
      ‖∑ m ∈ Finset.Ioc 0 ⌊x⌋₊, c m‖ ≤ F * Real.sqrt y / L ^ R := by
    have hx2 : 2 ≤ x := (le_max_right _ _).trans (hroot.trans hx.1)
    have hxpos : 0 < x := by linarith
    have hxlog : L / 2 ≤ Real.log x := by
      rw [← Real.log_sqrt hypos.le]
      exact Real.log_le_log (Real.sqrt_pos.mpr hypos) hx.1
    have hxlog0 : 0 < Real.log x := by linarith
    have hxhi : x ≤ 2 * Real.sqrt y := hx.2.trans
      ((Real.sqrt_le_left (by positivity)).2 (by nlinarith [Real.sq_sqrt hypos.le]))
    have hqx : (q : ℝ) ≤ Real.log x ^ (B + 1) := calc
      _ ≤ L ^ B := hqy
      _ ≤ L ^ (B + 1) / (2 : ℝ) ^ (B + 1) := by
        rw [le_div_iff₀ (by positivity), Real.rpow_add hL, Real.rpow_one]
        exact mul_le_mul_of_nonneg_left hlog (Real.rpow_nonneg hL.le _)
      _ = (L / 2) ^ (B + 1) := (Real.div_rpow hL.le (by norm_num) _).symm
      _ ≤ _ := Real.rpow_le_rpow (by positivity) hxlog (by positivity)
    have hwindow : kRange 0 x = Finset.Ioc 0 ⌊x⌋₊ := by
      rw [kRange_eq_floor_Ioc (by norm_num) hxpos.le, Nat.floor_zero, zero_add]
    let p := ∑ m ∈ kRange 0 x, ((ArithmeticFunction.vonMangoldt m : ℝ) : ℂ) * χ m
    have hform : (∑ m ∈ Finset.Ioc 0 ⌊x⌋₊, c m) = p - deltaChi χ * (⌊x⌋₊ : ℂ) := by
      by_cases heq : χ = 1 <;>
        simp [p, c, hwindow, squareCharacterCoefficient, deltaChi, heq, Finset.sum_sub_distrib,
          Finset.sum_const, Nat.card_Ioc, nsmul_eq_mul]
    have herr := hSW x q χ ((le_max_left _ _).trans (hroot.trans hx.1)) hq hqx
    change ‖p - deltaChi χ * (x : ℂ)‖ ≤ _ at herr
    have hdelta : ‖deltaChi χ‖ ≤ 1 := by
      by_cases heq : χ = 1 <;> simp [deltaChi, heq]
    have hfloor : ‖(x : ℂ) - (⌊x⌋₊ : ℂ)‖ ≤ 1 := by
      rw [← Complex.ofReal_natCast, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (sub_nonneg.mpr (Nat.floor_le hxpos.le))]
      linarith [Nat.lt_floor_add_one x]
    have hround : ‖deltaChi χ * ((x : ℂ) - (⌊x⌋₊ : ℂ))‖ ≤ 1 := by
      rw [norm_mul]
      calc
        _ ≤ 1 * ‖(x : ℂ) - (⌊x⌋₊ : ℂ)‖ := mul_le_mul_of_nonneg_right hdelta (norm_nonneg _)
        _ ≤ 1 := by simpa using hfloor
    have hdecay : Real.log x ^ (-R) ≤ (2 : ℝ) ^ R / L ^ R := calc
      _ ≤ (L / 2) ^ (-R) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) hxlog (by linarith)
      _ = _ := by
        rw [Real.rpow_neg (by positivity : 0 ≤ L / 2), Real.div_rpow hL.le (by norm_num), inv_div]
    rw [hform, show p - deltaChi χ * (⌊x⌋₊ : ℂ) =
      (p - deltaChi χ * (x : ℂ)) + deltaChi χ * ((x : ℂ) - (⌊x⌋₊ : ℂ)) by ring]
    have hone : 1 ≤ Real.sqrt y / L ^ R := by
      rw [le_div_iff₀ hLR, one_mul]
      exact hsmall'
    calc
      _ ≤ K * x * Real.log x ^ (-R) + 1 :=
        (norm_add_le _ _).trans (add_le_add herr hround)
      _ ≤ (max K 0 * (2 * Real.sqrt y)) * ((2 : ℝ) ^ R / L ^ R) + 1 := by
        gcongr
        exact le_max_left _ _
      _ ≤ (max K 0 * (2 * Real.sqrt y)) * ((2 : ℝ) ^ R / L ^ R) +
          Real.sqrt y / L ^ R :=
        add_le_add le_rfl hone
      _ = _ := by dsimp [F]; ring
  have hwidth : y / L ^ R ≤ u / L ^ (A / 2) := by
    rw [show L ^ R = L ^ D * L ^ (A / 2) by exact Real.rpow_add hL _ _, ← div_div]
    exact div_le_div_of_nonneg_right hul (Real.rpow_nonneg hL.le _)
  calc
    _ ≤ 4 * y * (F * Real.sqrt y / L ^ R) ^ 2 :=
      dyadicSquareEnergy_le_of_prefix (by linarith) hu huu c hpref
    _ = (4 * F ^ 2) * (y / L ^ R) ^ 2 := by
      rw [div_pow, div_pow, mul_pow, Real.sq_sqrt hypos.le]
      ring
    _ ≤ (4 * F ^ 2) * (u / L ^ (A / 2)) ^ 2 := by gcongr
    _ = _ := by
      have hpow : (L ^ (A / 2)) ^ 2 = L ^ A := by
        rw [← Real.rpow_two, ← Real.rpow_mul hL.le]
        congr 1
        ring
      rw [div_pow, hpow]
      ring

end LeanLab.KumchevLiu2007.BlockSplit628
