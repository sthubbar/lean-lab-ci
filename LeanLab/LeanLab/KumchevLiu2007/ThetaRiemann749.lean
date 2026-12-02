/-
Derived estimates for the character sum on P0088 pages 5 and 15.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.KumchevLiu2007.SPLIT_thetaChi_short
import LeanLab.PNTPort.ExplicitPsi1.VonKoch2

namespace LeanLab.KumchevLiu2007.Split1122A12Corr

open LeanLab.KumchevLiu2007 Task556a
open scoped Classical

/-- The modulus one leaf follows from von Koch's endpoint bound under the
Riemann hypothesis, with exact integer centering for every real subinterval. -/
theorem huxley_psi_short_of_RH (hRH : RiemannHypothesis) : type_of% @huxley_psi_short := by
  classical
  obtain ⟨K, hK⟩ := LeanLab.PNTPort.ExplicitPsi1.vonKoch_RH_log2 hRH
  intro A hA ε hε hε'
  have hp := (isLittleO_log_rpow_rpow_atTop (A+2) (by norm_num : (0 : ℝ) < 1/12)).bound one_pos
  have hleft := eventually_modulus_below_window (7/12+ε/2) 1 (by linarith)
  obtain ⟨R, hR⟩ := Filter.eventually_atTop.mp (hp.and (hleft.and
    (Real.tendsto_log_atTop.eventually_ge_atTop 8)))
  refine ⟨2*(|K|+1), max R 2, by positivity, ?_⟩
  intro X hX u v hu huv hv
  obtain ⟨hpoly, hstart, hlog8⟩ := hR X ((le_max_left _ _).trans hX)
  have hx2 : 2 ≤ X := (le_max_right _ _).trans hX
  have hx : 0 < X := by linarith
  let L := Real.log X
  have hL : 0 < L := by dsimp [L]; linarith
  rw [Real.rpow_one] at hstart
  change Real.log X < X-windowY X ε at hstart
  have hu8 : 8 ≤ u := by linarith
  let a := ⌈u⌉₊
  let b := ⌈v⌉₊
  have hab : a ≤ b := Nat.ceil_mono huv
  have ha : 7 ≤ (a : ℝ) := by dsimp only [a]; linarith [Nat.le_ceil u]
  have hb : (b : ℝ)-1 ≤ X := by
    dsimp only [b]
    linarith [Nat.ceil_lt_add_one (by linarith : 0 ≤ v)]
  have endpoints (n : ℕ) (han : a ≤ n) (hnb : n ≤ b) :
      |Chebyshev.psi ((n : ℝ)-1) - ((n : ℝ)-1)| ≤ (|K|+1)*Real.sqrt X*L^2 := by
    have hnlo : 6 ≤ (n : ℝ)-1 := by linarith [show (a : ℝ) ≤ n by exact_mod_cast han]
    have hnhi : (n : ℝ)-1 ≤ X := by linarith [show (n : ℝ) ≤ b by exact_mod_cast hnb]
    apply (hK _ hnlo).trans
    apply mul_le_mul _ _ (sq_nonneg _) (by positivity)
    · exact mul_le_mul ((le_abs_self K).trans (by linarith)) (Real.sqrt_le_sqrt hnhi)
        (Real.sqrt_nonneg _) (by positivity)
    · exact pow_le_pow_left₀ (Real.log_nonneg (by linarith)) (Real.log_le_log (by linarith) hnhi) _
  have hprefix (n : ℕ) (hn : 1 ≤ n) :
      (∑ m ∈ Finset.Ico 1 n, ArithmeticFunction.vonMangoldt m) = Chebyshev.psi ((n : ℝ)-1) := by
    have he : (n : ℝ)-1 = ((n-1 : ℕ) : ℝ) := by rw [Nat.cast_sub hn]; norm_num
    simp only [he, Chebyshev.psi, Nat.floor_natCast]
    congr 1
  have ha1 : 1 ≤ a := by exact_mod_cast (show (1 : ℝ) ≤ a by linarith)
  have hsum := Finset.sum_Ico_consecutive (fun m => ArithmeticFunction.vonMangoldt m) ha1 hab
  rw [hprefix a ha1, hprefix b (ha1.trans hab)] at hsum
  rw [filter_eq_Ico X u v (by linarith) hv]
  have he : (∑ m ∈ Finset.Ico a b, (((ArithmeticFunction.vonMangoldt m : ℝ) : ℂ)-1)) =
      (((Chebyshev.psi ((b : ℝ)-1) - ((b : ℝ)-1)) -
        (Chebyshev.psi ((a : ℝ)-1) - ((a : ℝ)-1)) : ℝ) : ℂ) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_one, Nat.card_Ico, Nat.cast_sub hab,
      ← Complex.ofReal_sum, show (∑ m ∈ Finset.Ico a b, ArithmeticFunction.vonMangoldt m) =
        Chebyshev.psi ((b : ℝ)-1) - Chebyshev.psi ((a : ℝ)-1) by linarith]
    push_cast
    ring
  change ‖∑ m ∈ Finset.Ico a b, _‖ ≤ _
  rw [he, Complex.norm_real, Real.norm_eq_abs]
  have hq : Real.sqrt X * L^2 ≤ windowY X ε * L^(-A) := by
    change ‖L ^ (A+2)‖ ≤ 1 * ‖X ^ (1/12 : ℝ)‖ at hpoly
    rw [Real.norm_of_nonneg (Real.rpow_nonneg hL.le _), one_mul,
      Real.norm_of_nonneg (Real.rpow_nonneg hx.le _)] at hpoly
    rw [Real.rpow_neg hL.le, ← div_eq_mul_inv, le_div_iff₀ (Real.rpow_pos_of_pos hL A),
      mul_assoc, mul_comm (L^2), ← Real.rpow_two, ← Real.rpow_add hL, Real.sqrt_eq_rpow]
    calc _ ≤ X ^ (1/2 : ℝ) * X ^ (1/12 : ℝ) := by gcongr
         _ = X ^ (7/12 : ℝ) := by rw [← Real.rpow_add hx]; norm_num
         _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
  calc
    _ ≤ _ := abs_sub _ _
    _ ≤ _ := add_le_add (endpoints b hab le_rfl) (endpoints a le_rfl hab)
    _ = (2*(|K|+1)) * (Real.sqrt X*L^2) := by ring
    _ ≤ (2*(|K|+1)) * (windowY X ε*L^(-A)) := mul_le_mul_of_nonneg_left hq (by positivity)
    _ = _ := by dsimp only [L]; ring

end LeanLab.KumchevLiu2007.Split1122A12Corr
