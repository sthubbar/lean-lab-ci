/-
Kumchev and Liu 2007, arXiv 0801.0130.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.KumchevLiu2007.CofactorTypeIIRows628
import LeanLab.KumchevLiu2007.CofactorWeightedResidues628

namespace LeanLab.KumchevLiu2007.BlockSplit628

open Finset LeanLab.HeathBrown1985
open scoped BigOperators

/-- Liu and Zhan 1997 page 382, second Cauchy Schwarz step. After
grouping by the second-factor gap, only the coefficient mass and the
squared norm of the unweighted phase rows remain. -/
theorem cofactor_typeII_rows_cauchy (x H α R : ℝ) (hx : 0 < x) (hH : 0 ≤ H)
    (hR : 1 ≤ R) (d : ℕ → ℂ) :
    let N := ⌊Real.sqrt (3 * x)⌋₊ + 1
    let D := Finset.Icc 1 ⌊H / (2 * Real.sqrt x * R)⌋₊
    let U := Finset.Icc 1 ⌊Real.sqrt (3 * x) / R⌋₊
    (∑ m ∈ cofactorTypeIIBlock R,
        quadraticOffDiagonal (Finset.range N) H α x (2 * x) (cofactorTypeIIFactor m d)) ^ 2 ≤
      4 * (∑ r ∈ D, ∑ n ∈ U, ‖d (n + r) * (starRingEnd ℂ) (d n)‖ ^ 2) *
        ∑ r ∈ D, ∑ n ∈ U, ‖cofactorTypeIIRow N x H α R r n‖ ^ 2 := by
  dsimp only
  rw [cofactor_typeII_rows_reindex x H α R hx hH hR d, mul_pow]
  let N := ⌊Real.sqrt (3 * x)⌋₊ + 1
  let D := Finset.Icc 1 ⌊H / (2 * Real.sqrt x * R)⌋₊
  let U := Finset.Icc 1 ⌊Real.sqrt (3 * x) / R⌋₊
  let c (p : ℕ × ℕ) := d (p.2 + p.1) * (starRingEnd ℂ) (d p.2)
  let f (p : ℕ × ℕ) := cofactorTypeIIRow N x H α R p.1 p.2
  have hn : ‖∑ p ∈ D ×ˢ U, c p * f p‖ ≤ ∑ p ∈ D ×ˢ U, ‖c p‖ * ‖f p‖ := by
    simpa only [norm_mul] using norm_sum_le (D ×ˢ U) (fun p => c p * f p)
  have hc : ((∑ p ∈ D ×ˢ U, c p * f p).re) ^ 2 ≤
      (∑ p ∈ D ×ˢ U, ‖c p‖ ^ 2) * ∑ p ∈ D ×ˢ U, ‖f p‖ ^ 2 := by
    rw [← sq_abs]
    exact (pow_le_pow_left₀ (abs_nonneg _) ((Complex.abs_re_le_norm _).trans hn) 2).trans
      (Finset.sum_mul_sq_le_sq_mul_sq _ (fun p => ‖c p‖) (fun p => ‖f p‖))
  simp only [Finset.sum_product, c, f] at hc
  nlinarith [hc]

/-- Liu and Zhan 1997 page 381 display 10 and page 382. The mass of the
second-factor coefficient products is at most H over R squared times
a fixed logarithmic power. -/
theorem cofactor_typeII_second_mass (x H R : ℝ) (hx : 0 < x) (hlog : 1 ≤ Real.log x)
    (hH : 0 ≤ H) (hHx : H ≤ x) (hR : 1 ≤ R) (d : ℕ → ℂ)
    (hd : ∀ n : ℕ, ‖d n‖ ≤ (n.divisors.card : ℝ) ^ 2) :
    (∑ r ∈ Finset.Icc 1 ⌊H / (2 * Real.sqrt x * R)⌋₊,
      ∑ n ∈ Finset.Icc 1 ⌊Real.sqrt (3 * x) / R⌋₊,
        ‖d (n + r) * (starRingEnd ℂ) (d n)‖ ^ 2) ≤
      2 * H / R ^ 2 * (4 * Real.log x) ^ (255 : ℕ) := by
  let D := ⌊H / (2 * Real.sqrt x * R)⌋₊
  let U := ⌊Real.sqrt (3 * x) / R⌋₊
  let T := U + D
  let L := (4 * Real.log x) ^ (255 : ℕ)
  have hL : 0 ≤ L := by dsimp [L]; positivity
  have hs := Real.sqrt_pos.2 hx
  have hR0 : 0 < R := zero_lt_one.trans_le hR
  have hD : (D : ℝ) ≤ H / (2 * Real.sqrt x * R) := Nat.floor_le (by positivity)
  have hU : (U : ℝ) ≤ Real.sqrt (3 * x) / R := Nat.floor_le (by positivity)
  have ht : Real.sqrt (3 * x) ≤ 2 * Real.sqrt x := by
    calc
      _ ≤ Real.sqrt (4 * x) := Real.sqrt_le_sqrt (by linarith)
      _ = _ := by rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4)]; norm_num
  have hD' : (D : ℝ) ≤ Real.sqrt x / (2 * R) := by
    refine hD.trans ((div_le_div_of_nonneg_right hHx (by positivity)).trans_eq ?_)
    have hxx := Real.sq_sqrt hx.le
    calc
      _ = (Real.sqrt x) ^ 2 / (2 * Real.sqrt x * R) := by rw [hxx]
      _ = _ := by field_simp
  have hT : (T : ℝ) ≤ 3 * Real.sqrt x / R := by
    dsimp only [T]
    push_cast
    apply (le_div_iff₀ hR0).2
    have hDu := (le_div_iff₀ (show 0 < 2 * R by positivity)).1 hD'
    have hUu := (le_div_iff₀ hR0).1 hU
    nlinarith
  have hX1 : 1 ≤ x := by
    by_contra! hbad
    linarith [Real.log_neg hx hbad]
  have hsx : Real.sqrt x ≤ x := (Real.sqrt_le_left hx.le).2
    (by nlinarith [mul_nonneg hx.le (sub_nonneg.mpr hX1)])
  have hTcap : (T : ℝ) ≤ 3 * x := hT.trans ((div_le_self (by positivity) hR).trans (by linarith))
  have hHT : Hn T ≤ 4 * Real.log x := by
    apply (Hn_le _).trans
    have hlog3 : Real.log (3 : ℝ) ≤ 2 := by
      linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3)]
    have hlogT : Real.log (T : ℝ) ≤ Real.log (3 * x) := by
      by_cases hT0 : T = 0
      · simp only [hT0, Nat.cast_zero, Real.log_zero]
        exact Real.log_nonneg (by linarith)
      · exact Real.log_le_log (by exact_mod_cast Nat.pos_of_ne_zero hT0) hTcap
    rw [Real.log_mul (by norm_num : (3 : ℝ) ≠ 0) hx.ne'] at hlogT
    linarith
  have hmass : (∑ n ∈ Finset.Icc 1 T, (n.divisors.card : ℝ) ^ 8) ≤ (T : ℝ) * L := by
    refine ((cofactor_divisor_moments 8 T).1).trans ?_
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Hn_nonneg _) hHT 255) (by positivity)
  have hpow (n : ℕ) : ‖d n‖ ^ 2 ≤ (n.divisors.card : ℝ) ^ 4 := by
    rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul]
    exact pow_le_pow_left₀ (norm_nonneg _) (hd n) 2
  have hshift (r : ℕ) (hr : r ≤ D) :
      (∑ n ∈ Finset.Icc 1 U, ((n + r).divisors.card : ℝ) ^ 8) ≤ (T : ℝ) * L := by
    have hsub : (Finset.Icc 1 U).image (fun n => n + r) ⊆ Finset.Icc 1 T := by
      intro j hj
      obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hj
      obtain ⟨hn0, hnU⟩ := Finset.mem_Icc.mp hn
      exact Finset.mem_Icc.mpr ⟨by omega, Nat.add_le_add hnU hr⟩
    have hid : Set.InjOn (fun n : ℕ => n + r) ↑(Finset.Icc 1 U) := fun _ _ _ _ h => Nat.add_right_cancel h
    calc
      _ = ∑ j ∈ (Finset.Icc 1 U).image (fun n => n + r), (j.divisors.card : ℝ) ^ 8 :=
        (Finset.sum_image (f := fun j : ℕ => (j.divisors.card : ℝ) ^ 8) hid).symm
      _ ≤ _ := (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)).trans hmass
  have hlocal (r : ℕ) (hr : r ∈ Finset.Icc 1 D) :
      (∑ n ∈ Finset.Icc 1 U, ‖d (n + r) * (starRingEnd ℂ) (d n)‖ ^ 2) ≤ (T : ℝ) * L := by
    calc
      _ ≤ ∑ n ∈ Finset.Icc 1 U, (((n + r).divisors.card : ℝ) ^ 8 + (n.divisors.card : ℝ) ^ 8) / 2 := by
        apply Finset.sum_le_sum
        intro n _
        rw [norm_mul, Complex.norm_conj, mul_pow]
        refine (mul_le_mul (hpow _) (hpow _) (sq_nonneg _) (by positivity)).trans ?_
        nlinarith [sq_nonneg (((n + r).divisors.card : ℝ) ^ 4 - (n.divisors.card : ℝ) ^ 4)]
      _ ≤ _ := by
        rw [← Finset.sum_div, Finset.sum_add_distrib]
        have h1 := hshift r (Finset.mem_Icc.mp hr).2
        have h2 := hshift 0 (Nat.zero_le _)
        simp only [Nat.add_zero] at h2
        linarith
  change (∑ r ∈ Finset.Icc 1 D, ∑ n ∈ Finset.Icc 1 U, _) ≤ 2 * H / R ^ 2 * L
  calc
    _ ≤ ∑ _ ∈ Finset.Icc 1 D, (T : ℝ) * L := Finset.sum_le_sum hlocal
    _ = (D : ℝ) * ((T : ℝ) * L) := by simp [nsmul_eq_mul, Nat.card_Icc]
    _ ≤ (H / (2 * Real.sqrt x * R)) * (3 * Real.sqrt x / R * L) :=
      mul_le_mul hD (mul_le_mul_of_nonneg_right hT hL) (by positivity) (by positivity)
    _ ≤ _ := by
      have he : H / (2 * Real.sqrt x * R) * (3 * Real.sqrt x / R * L) =
          (3 / 2) * (H / R ^ 2 * L) := by field_simp
      rw [he]
      calc
        _ ≤ 2 * (H / R ^ 2 * L) := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
        _ = _ := by ring

end LeanLab.KumchevLiu2007.BlockSplit628
