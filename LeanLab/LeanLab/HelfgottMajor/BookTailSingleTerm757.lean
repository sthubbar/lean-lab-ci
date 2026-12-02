import LeanLab.HelfgottMajor.BookTailRates757
import LeanLab.HelfgottMajor.BookT143Range

/-!
The lab lower bounds for the tail integrals in Helfgott Major arcs displays 4.36 and 4.40,
tested against the corrected envelope comparison from book Part IV pages 437 to 439.
AI wrote the Lean code. Binary Goldbach is open.
-/

namespace LeanLab.HelfgottMajor.BookTail757
open Real S16LargeSide S16LargeNumeric

/-- At conductor three, each closed form tail on its own can fall short of the required budget. -/
theorem large_scalar_single_terms_insufficient :
    ∃ δ T : ℝ, δ ≠ 0 ∧ max (4 * π ^ 2 * |δ|) 100 ≤ T ∧
      let L := log (3 * T / (2 * π))
      let a := 0.1065 / (π * δ) ^ 2
      max ((4.226 - 1 / 10 ^ 6) * (exp (-0.1598 * T) * L / (2 * π * 0.1598)))
        (4.226 * (exp (-a * T ^ 2) * (L / (2 * π)) *
          ((1 - 1 / (2 * a * T ^ 2)) / (2 * a * T)))) <
        bookEnv δ T * (L / (2 * π * rateMain 3 δ T) + 1 / (4 * T * rateInv δ T)) +
          2 * bookEnv δ T * ZeroCount1623.bookError 3 T := by
  let p : ℝ := 110 / 1.45
  let δ := √p / π
  have hp : 0 < p := by norm_num [p]
  have hd : 0 < δ := by dsimp [δ]; positivity
  have hπδ : π * δ = √p := by dsimp only [δ]; field_simp
  have hπδsq : (π * δ) ^ 2 = p := by rw [hπδ, Real.sq_sqrt hp.le]
  have hr : (110 : ℝ) / (π * δ) ^ 2 = 1.45 := by rw [hπδsq]; norm_num [p]
  have hπ : (π : ℝ) ^ 2 ≤ 3.15 ^ 2 := pow_le_pow_left₀ pi_pos.le pi_lt_d2.le 2
  have hf : 4 * π ^ 2 * |δ| ≤ 110 := by
    rw [abs_of_pos hd, show 4 * π ^ 2 * δ = 4 * π * (π * δ) by ring, hπδ]
    apply (sq_le_sq₀ (by positivity) (by norm_num)).1
    rw [mul_pow, Real.sq_sqrt hp.le]
    dsimp only [p]
    nlinarith only [hπ]
  have hT : max (4 * π ^ 2 * |δ|) 100 ≤ (110 : ℝ) := max_le hf (by norm_num)
  refine ⟨δ, 110, hd.ne', hT, ?_⟩
  let L := log (3 * 110 / (2 * π))
  let E := BookE.E 1.45
  let C := L / (2 * π) * exp (-E * 110)
  let F := (1 + 5.6 / 110) * (√(2 * π) * min 1 (√110 / (2 * π * |δ|)))
  let B := ZeroCount1623.bookError 3 110
  obtain ⟨hRm, hRi⟩ := book_tail_rates_pos 3 δ 110 hd.ne' hT
  norm_num at hRm
  have hL0 : 0 < L := by
    apply Real.log_pos
    rw [lt_div_iff₀ (by positivity)]
    linarith [pi_lt_d2]
  have hB : 4.139 ≤ B := by
    have hl : 5 ≤ log 330 := by
      apply (Real.le_log_iff_exp_le (by norm_num)).2
      calc
        _ = exp 1 ^ (5 : ℕ) := by rw [← exp_nat_mul]; norm_num
        _ ≤ (3 : ℝ) ^ 5 := pow_le_pow_left₀ (exp_pos _).le (by linarith [exp_one_lt_d9]) _
        _ ≤ _ := by norm_num
    unfold B ZeroCount1623.bookError
    norm_num
    linarith
  have hF : 1.46 ≤ F := by
    have hs : (2.44 : ℝ) ≤ √(2 * π) := Real.le_sqrt_of_sq_le (by linarith [pi_gt_three])
    have hm : (0.6 : ℝ) ≤ min 1 (√110 / (2 * π * |δ|)) := by
      refine le_min (by norm_num) ((le_div_iff₀ (by positivity)).2 ?_)
      rw [abs_of_pos hd, show 2 * π * δ = 2 * (π * δ) by ring, hπδ, ← mul_assoc]
      apply Real.le_sqrt_of_sq_le
      rw [mul_pow, Real.sq_sqrt hp.le]
      norm_num [p]
    have hprod : 1.46 ≤ √(2 * π) * min 1 (√110 / (2 * π * |δ|)) := by
      calc
        _ ≤ (2.44 : ℝ) * 0.6 := by norm_num
        _ ≤ _ := mul_le_mul hs hm (by norm_num) (by positivity)
    exact hprod.trans (le_mul_of_one_le_left (by positivity) (by norm_num))
  have hE : E ≤ 0.157 := by
    have he := BookT143Range.E_upper (b := 1.45) (sL := 1.76139)
      (sU := 1.7614) (XU := 0.61701) (uL := 1.17502)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    refine he.trans ?_
    norm_num [BookE.P17]
  have hw : arccos (1 / BookE.ups 1.45) / 2 ≤ 0.31 := by
    have hs : √(1 + (1.45 : ℝ) ^ 2) ≤ 1.7614 :=
      (sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩)
    have hu1 := (S16EnvProof.ups_gt_one (show (0 : ℝ) < 1.45 by norm_num)).le
    have hu2 : BookE.ups 1.45 ^ 2 = (1 + √(1 + (1.45 : ℝ) ^ 2)) / 2 := by
      unfold BookE.ups
      exact Real.sq_sqrt (by positivity)
    have hs2 : √(BookE.ups 1.45 ^ 2 - 1) ≤ 0.62 :=
      sqrt_le_iff.2 ⟨by norm_num, by linarith⟩
    rw [BookE.arccos_inv hu1]
    linarith [Real.arctan_le_self (sqrt_nonneg (BookE.ups 1.45 ^ 2 - 1))]
  have hR : rateMain 3 δ 110 ≤ 0.31 := by
    unfold rateMain rateInv
    rw [hr]
    have hcor : (0 : ℝ) ≤ (if (110 : ℝ) < (2 * π * δ) ^ 2 then 1 / (2 * 110) else 0) := by
      split <;> norm_num
    have hlog : 0 ≤ 1 / (110 * L) := by positivity
    exact (sub_le_self _ hlog).trans ((sub_le_self _ hcor).trans hw)
  have hBracket : 15 ≤ 1 / rateMain 3 δ 110 + π / (2 * 110 * rateInv δ 110 * L) + 4 * π * B / L := by
    have hrecip : 3.22 ≤ 1 / rateMain 3 δ 110 := by
      apply (le_div_iff₀ hRm).2
      linarith
    have hnon : 0 ≤ π / (2 * 110 * rateInv δ 110 * L) := by positivity
    have hL' : L ≤ 4.2 := by
      apply (Real.log_le_iff_le_exp (by positivity)).2
      calc
        _ ≤ (55 : ℝ) := by rw [div_le_iff₀ (by positivity)]; linarith [pi_gt_three]
        _ ≤ (2.718 : ℝ) ^ 4 * 1.2 := by norm_num
        _ ≤ exp 1 ^ (4 : ℕ) * exp 0.2 :=
          mul_le_mul (pow_le_pow_left₀ (by norm_num) (by linarith [exp_one_gt_d9]) _)
            (by linarith [add_one_le_exp (0.2 : ℝ)]) (by norm_num) (by positivity)
        _ = _ := by rw [← exp_nat_mul, ← exp_add]; norm_num
    have hbetter : 11.8 ≤ 4 * π * B / L := by
      apply (le_div_iff₀ hL0).2
      have hlower : 4 * 3 * 4.139 ≤ 4 * π * B :=
        mul_le_mul (by linarith [pi_gt_three]) hB (by norm_num) (by positivity)
      linarith
    linarith
  have hC : 0 < C := by dsimp [C]; positivity
  have hEnv : bookEnv δ 110 = F * exp (-E * 110) := by unfold bookEnv; rw [hr]
  have hbig :
      21 * C < bookEnv δ 110 * (L / (2 * π * rateMain 3 δ 110) +
        1 / (4 * 110 * rateInv δ 110)) + 2 * bookEnv δ 110 * B := by
    have hEq : bookEnv δ 110 * (L / (2 * π * rateMain 3 δ 110) +
        1 / (4 * 110 * rateInv δ 110)) + 2 * bookEnv δ 110 * B =
      F * (1 / rateMain 3 δ 110 + π / (2 * 110 * rateInv δ 110 * L) + 4 * π * B / L) * C := by
      rw [hEnv]
      dsimp only [C]
      field_simp [hRm.ne', hRi.ne', hL0.ne', pi_ne_zero]
      ring
    rw [hEq]
    apply mul_lt_mul_of_pos_right _ hC
    calc
      _ < (1.46 : ℝ) * 15 := by norm_num
      _ ≤ _ := mul_le_mul hF hBracket (by norm_num) (by positivity)
  have hleftExp : exp ((E - 0.1598) * 110) ≤ 0.77 := by
    have he := exp_le_exp.2 (show (E - 0.1598) * 110 ≤ -0.308 by linarith)
    refine he.trans ?_
    rw [exp_neg, inv_le_iff_one_le_mul₀ (exp_pos _)]
    linarith [add_one_le_exp (0.308 : ℝ)]
  have hrightExp : exp ((E - 0.1065 * 1.45) * 110) ≤ 1.4 := by
    have he := exp_le_exp.2 (show (E - 0.1065 * 1.45) * 110 ≤ 0.28325 by linarith)
    refine he.trans ?_
    rw [show (0.28325 : ℝ) = -(-0.28325) by norm_num, exp_neg, inv_le_iff_one_le_mul₀ (exp_pos _)]
    linarith [add_one_le_exp (-0.28325 : ℝ)]
  have hExp : (4.226 - 1 / 10 ^ 6) *
      (exp (-0.1598 * 110) * L / (2 * π * 0.1598)) ≤ 21 * C := by
    have heq : exp (-0.1598 * 110) = exp ((E - 0.1598) * 110) * exp (-E * 110) := by
      rw [← exp_add]
      congr 1
      ring
    rw [heq]
    calc
      _ = ((4.226 - 1 / 10 ^ 6) / 0.1598 * exp ((E - 0.1598) * 110)) * C := by
        dsimp only [C]
        ring
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_right _ hC.le
        linarith
  have hac : 0.1065 / (π * δ) ^ 2 = 0.1065 * 1.45 / 110 := by
    rw [hπδsq]
    norm_num [p]
  have hGauss : 4.226 * (exp (-(0.1065 / (π * δ) ^ 2) * 110 ^ 2) *
      (L / (2 * π)) * ((1 - 1 / (2 * (0.1065 / (π * δ) ^ 2) * 110 ^ 2)) /
        (2 * (0.1065 / (π * δ) ^ 2) * 110))) ≤ 21 * C := by
    rw [hac]
    rw [show -(0.1065 * 1.45 / 110 : ℝ) * 110 ^ 2 =
      (E - 0.1065 * 1.45) * 110 + -E * 110 by ring, exp_add]
    calc
      _ = (4.226 * ((1 - 1 / (2 * (0.1065 * 1.45 / 110) * 110 ^ 2)) /
        (2 * (0.1065 * 1.45 / 110) * 110)) * exp ((E - 0.1065 * 1.45) * 110)) * C := by
          dsimp only [C]
          ring
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_right _ hC.le
        linarith
  exact (max_le hExp hGauss).trans_lt hbig

end LeanLab.HelfgottMajor.BookTail757
