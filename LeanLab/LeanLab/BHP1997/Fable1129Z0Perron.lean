/-
Burst fable-20261129, CLOUD S5, unit z0-perron, BHP1997: proof of the LEAF
`DQSub519Principal.leaf_perron_window_z0` of `DQSub519PrincipalSplit.lean`.
Source: P0069 Baker Harman Pintz 1997, page 43, first step of the proof of Lemma 29, rerun on
page 52 for the principal character at `z0 = 1/T0^2`: by Titchmarsh [30] Lemma 3.19 the window
sum is the Perron integral at height `Y` plus `O(Y^ε)`.

* `perron_window_pointwise_unit`, PROVED: the pointwise finite Perron formula for every window
  ratio `0 ≤ z ≤ 1` and every character. The body is that of
  `S130PerronWindow.leaf_perron_window_of_s130`, which used its band for `z` only to get
  `0 ≤ z ≤ 1`.
* `perron_integrand_continuous`, PROVED: the Perron integrand is continuous in `t`.
* `leaf_perron_window_z0_closed`, PROVED: exactly the type of `leaf_perron_window_z0`, by
  splitting `[-Y, Y]` at `±T0` and integrating the pointwise bound over `y ∈ [Y/2, 3Y]`.

No new definition. AI wrote the Lean code. Binary Goldbach is open; nothing here changes that.
-/
import LeanLab.BHP1997.DQLowerExceptional520Split
import LeanLab.BHP1997.DQLeaf518SplitFeed1122Lemma29
import LeanLab.BHP1997.S130PerronWindow
import LeanLab.BHP1997.DQLeaf518PerronWindowS129

namespace LeanLab.BHP1997.Fable1129Z0Perron
open Classical Complex Decomp132 DecompC165b DecompC165d LowerShortC165 LowerShortMeanSquare
open LeanLab.BHP1997.DQLowerExceptionalMeanSquare
open LeanLab.DERZ1997.Decomp1529b
open LeanLab.BHP1997.S130PerronWindow
open scoped BigOperators
open MeasureTheory

/-- P0069 page 43, first step of the proof of Lemma 29, "by [30] Lemma 3.19", Titchmarsh 1986
p. 70, PROVED: for `x ≥ 6^32`, every modulus `q`, every character `χ`, every ratio
`0 ≤ z ≤ 1` and every `y ∈ [Y/2, 3Y]`, the window sum `Σ_{y ≤ m ≤ y+yz} b(m) χ(m)` over
`m ∈ J = (Y, 2Y]` is the Perron integral at height `Y` on `σ = 1/2` up to `K Y^(1/100)`.
Same proof as `S130PerronWindow.leaf_perron_window_of_s130`, whose band for `z` is replaced by
the two facts it was used for. -/
theorem perron_window_pointwise_unit (b : ℝ → ℕ → ℝ) {B : ℝ}
    (hb : ∃ C : ℝ, ∀ x k, |b x k| ≤ C * ((k.divisors.card : ℕ) : ℝ) ^ B) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ ε : ℝ, 0 < ε → ∀ x : ℝ, (6 : ℝ) ^ 32 ≤ x → ∀ q : ℕ,
      ∀ z : ℝ, 0 ≤ z → z ≤ 1 →
        ∀ χ : DirichletCharacter ℂ q, ∀ y : ℝ, x ^ (11 / 20 + ε) / 2 ≤ y →
          y ≤ 3 * x ^ (11 / 20 + ε) →
          ‖(∑ m ∈ (rightInterval ε x).filter
                (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + y * z),
              (b x m : ℂ) * χ (m : ZMod q)) -
            ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
              ∫ t in (-x ^ (11 / 20 + ε))..(x ^ (11 / 20 + ε)),
                (∑ m ∈ rightInterval ε x, (b x m : ℂ) * χ (m : ZMod q) /
                    (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)) *
                  ((((y + y * z : ℝ)) : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I) -
                    (y : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)) / ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ≤
            K * (x ^ (11 / 20 + ε)) ^ (1 / 100 : ℝ) := by
  obtain ⟨A0, hA0, hcoef⟩ := coeff_le_rpow b hb
  obtain ⟨Cc, hCc, hcount⟩ := leaf_perron_error_count
  refine ⟨2400 * Cc * A0, by positivity, fun ε hε x hx q z hz0 hzle χ y hy1 hy2 => ?_⟩
  set Y := x ^ (11 / 20 + ε) with hYdef
  have hx1 : (1 : ℝ) ≤ x := le_trans (by norm_num) hx
  have hY16 : (6 : ℝ) ^ 16 ≤ Y := by
    have h1 : ((6 : ℝ) ^ 32) ^ (1 / 2 : ℝ) ≤ x ^ (1 / 2 : ℝ) :=
      Real.rpow_le_rpow (by positivity) hx (by norm_num)
    have h2 : ((6 : ℝ) ^ 32) ^ (1 / 2 : ℝ) = 6 ^ 16 := by
      rw [show (6 : ℝ) ^ 32 = (6 ^ 16) ^ 2 by norm_num, ← Real.sqrt_eq_rpow,
        Real.sqrt_sq (by positivity)]
    have h3 : x ^ (1 / 2 : ℝ) ≤ Y := Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
    linarith
  have hY1 : (1 : ℝ) ≤ Y := le_trans (by norm_num) hY16
  have hY2 : (2 : ℝ) ≤ Y := le_trans (by norm_num) hY16
  have hY0 : 0 < Y := by linarith
  have hy0 : 0 < y := by linarith
  set w := y + y * z with hw
  have hyw : y ≤ w := by rw [hw]; nlinarith
  have hw0 : 0 < w := by linarith
  have hw6 : w ≤ 6 * Y := by rw [hw]; nlinarith
  have hwlo : Y / 2 ≤ w := by linarith
  -- the Perron identity
  set a : ℕ → ℂ := fun m => (b x m : ℂ) * χ (m : ZMod q) with ha
  have hJ : ∀ m ∈ rightInterval ε x, 1 ≤ m := by
    intro m hm; unfold rightInterval at hm; rw [Finset.mem_Ioc] at hm; omega
  have hid := perron_window_identity (rightInterval ε x) hJ a hy0 hw0 Y
  simp only [ha] at hid
  rw [hid, Finset.sum_filter, ← Finset.sum_sub_distrib]
  -- termwise bound
  set G : ℝ → ℝ := fun u =>
    if u = 1 then 1 else u ^ (1 / 2 : ℝ) * min 1 (1 / (Y * |Real.log u|)) with hG
  have hG0 : ∀ u, 0 < u → 0 ≤ G u := by
    intro u hu; simp only [hG]; split_ifs
    · norm_num
    · exact mul_nonneg (Real.rpow_nonneg hu.le _) (le_min zero_le_one (by positivity))
  have hcoefJ : ∀ m ∈ rightInterval ε x, ‖a m‖ ≤ A0 * (2 * Y) ^ (1 / 400 : ℝ) := by
    intro m hm
    have hm1 := hJ m hm
    refine (hcoef x m hm1 q χ).trans (mul_le_mul_of_nonneg_left ?_ hA0)
    have : (m : ℝ) ≤ 2 * Y := by
      unfold rightInterval at hm; rw [Finset.mem_Ioc] at hm
      exact (Nat.cast_le.mpr hm.2).trans (Nat.floor_le (by positivity))
    exact Real.rpow_le_rpow (by positivity) this (by norm_num)
  have hterm : ∀ m ∈ rightInterval ε x,
      ‖(if y ≤ (m : ℝ) ∧ (m : ℝ) ≤ w then a m else 0) -
          a m * (perronI (w / m) (1 / 2) Y - perronI (y / m) (1 / 2) Y)‖ ≤
        A0 * (2 * Y) ^ (1 / 400 : ℝ) * (2 * G (w / m) + G (y / m)) := by
    intro m hm
    have hm0 : (0 : ℝ) < m := by exact_mod_cast hJ m hm
    have hind := window_indicator hy0 hyw hm0
    have e : (if y ≤ (m : ℝ) ∧ (m : ℝ) ≤ w then a m else 0) =
        a m * (if y ≤ (m : ℝ) ∧ (m : ℝ) ≤ w then (1 : ℂ) else 0) := by
      split_ifs <;> simp
    rw [e, hind]
    have e2 : a m * ((((if 1 < w / m then 1 else 0) - (if 1 < y / m then 1 else 0)) +
          (if w / m = 1 then 1 else 0)) : ℂ) -
        a m * (perronI (w / m) (1 / 2) Y - perronI (y / m) (1 / 2) Y) =
        a m * ((if w / m = 1 then 1 else 0) -
          (perronI (w / m) (1 / 2) Y - (if 1 < w / m then 1 else 0)) +
          (perronI (y / m) (1 / 2) Y - (if 1 < y / m then 1 else 0))) := by ring
    rw [e2, norm_mul]
    have k1 := leaf_perron_kernel_half (w / m) (div_pos hw0 hm0) Y hY1
    have k2 := leaf_perron_kernel_half (y / m) (div_pos hy0 hm0) Y hY1
    have hind1 : ‖(if w / m = 1 then (1 : ℂ) else 0)‖ ≤ G (w / m) := by
      have := hG0 (w / m) (div_pos hw0 hm0)
      split_ifs with hh
      · simp only [hG, hh, ite_true]; simp
      · simpa using this
    have hsum : ‖((if w / m = 1 then 1 else 0) -
          (perronI (w / m) (1 / 2) Y - (if 1 < w / m then 1 else 0)) +
          (perronI (y / m) (1 / 2) Y - (if 1 < y / m then 1 else 0)) : ℂ)‖ ≤
        2 * G (w / m) + G (y / m) := by
      refine (norm_add_le _ _).trans ?_
      refine le_trans (add_le_add (norm_sub_le _ _) le_rfl) ?_
      have : ‖perronI (w / m) (1 / 2) Y - (if 1 < w / m then 1 else 0)‖ ≤ G (w / m) := k1
      have : ‖perronI (y / m) (1 / 2) Y - (if 1 < y / m then 1 else 0)‖ ≤ G (y / m) := k2
      linarith
    exact mul_le_mul (hcoefJ m hm) hsum (norm_nonneg _) (by positivity)
  -- sum the bounds
  have hcw := hcount Y hY2 w hwlo hw6
  have hcy := hcount Y hY2 y hy1 (by linarith)
  have hJdef : rightInterval ε x = Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊ := rfl
  have hsumG : ∑ m ∈ rightInterval ε x, (2 * G (w / m) + G (y / m)) ≤ 3 * Cc * Real.log Y := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, hJdef]
    simp only [hG]
    linarith
  have hlog : Real.log Y ≤ 400 * Y ^ (1 / 400 : ℝ) := by
    have := Real.log_le_rpow_div hY0.le (by norm_num : (0 : ℝ) < 1 / 400)
    linarith [show Y ^ (1 / 400 : ℝ) / (1 / 400) = 400 * Y ^ (1 / 400 : ℝ) by ring]
  have h2Y : (2 * Y) ^ (1 / 400 : ℝ) ≤ 2 * Y ^ (1 / 400 : ℝ) := by
    rw [Real.mul_rpow (by norm_num) hY0.le]
    refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hY0.le _)
    calc (2 : ℝ) ^ (1 / 400 : ℝ) ≤ 2 ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      _ = 2 := Real.rpow_one 2
  have hYpow : Y ^ (1 / 400 : ℝ) * Y ^ (1 / 400 : ℝ) ≤ Y ^ (1 / 100 : ℝ) := by
    rw [← Real.rpow_add hY0]
    exact Real.rpow_le_rpow_of_exponent_le hY1 (by norm_num)
  have hlog0 : 0 ≤ Real.log Y := Real.log_nonneg hY1
  have hP0 : 0 ≤ Y ^ (1 / 400 : ℝ) := Real.rpow_nonneg hY0.le _
  calc ‖∑ m ∈ rightInterval ε x, ((if y ≤ (m : ℝ) ∧ (m : ℝ) ≤ w then a m else 0) -
          a m * (perronI (w / m) (1 / 2) Y - perronI (y / m) (1 / 2) Y))‖
      ≤ ∑ m ∈ rightInterval ε x, A0 * (2 * Y) ^ (1 / 400 : ℝ) * (2 * G (w / m) + G (y / m)) :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum hterm)
    _ = A0 * (2 * Y) ^ (1 / 400 : ℝ) * ∑ m ∈ rightInterval ε x, (2 * G (w / m) + G (y / m)) := by
        rw [Finset.mul_sum]
    _ ≤ A0 * (2 * Y ^ (1 / 400 : ℝ)) * (3 * Cc * (400 * Y ^ (1 / 400 : ℝ))) := by
        apply mul_le_mul (mul_le_mul_of_nonneg_left h2Y hA0) _ (Finset.sum_nonneg fun m hm => by
          have hm0 : (0 : ℝ) < m := by exact_mod_cast hJ m hm
          have := hG0 (w / m) (div_pos hw0 hm0); have := hG0 (y / m) (div_pos hy0 hm0)
          positivity) (by positivity)
        exact hsumG.trans (mul_le_mul_of_nonneg_left hlog (by positivity))
    _ = 2400 * Cc * A0 * (Y ^ (1 / 400 : ℝ) * Y ^ (1 / 400 : ℝ)) := by ring
    _ ≤ 2400 * Cc * A0 * Y ^ (1 / 100 : ℝ) :=
        mul_le_mul_of_nonneg_left hYpow (by positivity)

/-- P0069 page 43, the integrand of the Perron integral in the proof of Lemma 29 is continuous
in `t`, for a finite Dirichlet polynomial over `m ≥ 1` and nonnegative real `w`, `y`. PROVED. -/
theorem perron_integrand_continuous (S : Finset ℕ) (a : ℕ → ℂ) (w y : ℝ) :
    Continuous fun t : ℝ =>
      (∑ m ∈ S, a m / (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)) *
        ((w : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I) - (y : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)) /
          ((1 / 2 : ℂ) + (t : ℂ) * I) := by
  have hs0 : ∀ t : ℝ, (1 / 2 : ℂ) + (t : ℂ) * I ≠ 0 := by
    intro t h
    have := congrArg Complex.re h
    simp at this
  have hs : Continuous fun t : ℝ => (1 / 2 : ℂ) + (t : ℂ) * I := by fun_prop
  have hc : ∀ u : ℂ, Continuous fun t : ℝ => u ^ ((1 / 2 : ℂ) + (t : ℂ) * I) :=
    fun u => hs.const_cpow (Or.inr hs0)
  refine Continuous.div (Continuous.mul ?_ ((hc _).sub (hc _))) hs hs0
  refine continuous_finsetSum _ fun m _ => ?_
  by_cases hm : (m : ℂ) = 0
  · have : (fun t : ℝ => a m / (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)) = fun _ => 0 := by
      funext t
      rw [hm, Complex.zero_cpow (hs0 t), div_zero]
    rw [this]; exact continuous_const
  · exact continuous_const.div (hc _) fun t => by
      rw [Ne, Complex.cpow_eq_zero_iff]; exact fun h => hm h.1

/-- P0069 page 43, first step of the proof of Lemma 29, rerun on page 52 for `χ0` at
`z0 = 1/T0^2`, Titchmarsh [30] Lemma 3.19: exactly the statement of
`DQSub519Principal.leaf_perron_window_z0`, PROVED. The pointwise Perron formula
`perron_window_pointwise_unit` at `z = z0 ∈ (0, 1]`, the split of `[-Y, Y]` at `±T0`, and
`DQLeaf518PerronWindowS129.integral_le_of_pointwise`. The constant is `(5/2) K^2`. -/
theorem leaf_perron_window_z0_closed (b : ℝ → ℕ → ℝ) {ε B : ℝ} (hε : 0 < ε)
    (hb : ∃ C : ℝ, ∀ x k, |b x k| ≤ C * ((k.divisors.card : ℕ) : ℝ) ^ B) :
    ∃ K : ℝ, 0 ≤ K ∧ ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ q : ℕ, 1 ≤ q → q ≤ sieveQ ε x →
      ∫ y in (x ^ (11 / 20 + ε) / 2)..(3 * x ^ (11 / 20 + ε)),
        ‖((∑ m ∈ (rightInterval ε x).filter
            (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + y * perronZ0 x),
          (b x m : ℂ) * (1 : DirichletCharacter ℂ q) (m : ZMod q)) -
          ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
            ∫ t in (-perronT0 x)..(perronT0 x),
              (∑ m ∈ rightInterval ε x, (b x m : ℂ) *
                  (1 : DirichletCharacter ℂ q) (m : ZMod q) /
                  (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)) *
                ((((y + y * perronZ0 x : ℝ)) : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I) -
                  (y : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)) / ((1 / 2 : ℂ) + (t : ℂ) * I)) -
          ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
            ((∫ t in (-x ^ (11 / 20 + ε))..(-perronT0 x),
              (∑ m ∈ rightInterval ε x, (b x m : ℂ) *
                  (1 : DirichletCharacter ℂ q) (m : ZMod q) /
                  (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)) *
                ((((y + y * perronZ0 x : ℝ)) : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I) -
                  (y : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)) / ((1 / 2 : ℂ) + (t : ℂ) * I)) +
             (∫ t in (perronT0 x)..(x ^ (11 / 20 + ε)),
              (∑ m ∈ rightInterval ε x, (b x m : ℂ) *
                  (1 : DirichletCharacter ℂ q) (m : ZMod q) /
                  (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)) *
                ((((y + y * perronZ0 x : ℝ)) : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I) -
                  (y : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)) / ((1 / 2 : ℂ) + (t : ℂ) * I)))‖ ^ 2 ≤
        K * x ^ (11 / 20 + ε) * (x ^ (11 / 20 + ε)) ^ (1 / 50 : ℝ) := by
  obtain ⟨K, hK, hC⟩ := perron_window_pointwise_unit b hb
  refine ⟨5 / 2 * K ^ 2, by positivity, (6 : ℝ) ^ 32, ?_⟩
  intro x hx q _hq1 _hqQ
  have hx1 : (1 : ℝ) ≤ x := le_trans (by norm_num) hx
  have hY : 0 < x ^ (11 / 20 + ε) := Real.rpow_pos_of_pos (by linarith) _
  have hz0 : 0 ≤ perronZ0 x := (perronZ0_pos x).le
  have hzle : perronZ0 x ≤ 1 := by
    have hT1 : 1 ≤ perronT0 x := Sub519.one_le_perronT0 hx1
    unfold perronZ0
    rw [div_le_one (by positivity)]
    nlinarith
  have hsq : ((x ^ (11 / 20 + ε)) ^ (1 / 100 : ℝ)) ^ 2 = (x ^ (11 / 20 + ε)) ^ (1 / 50 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hY.le]; norm_num
  have hP : 0 ≤ (x ^ (11 / 20 + ε)) ^ (1 / 100 : ℝ) := Real.rpow_nonneg hY.le _
  refine (DQLeaf518PerronWindowS129.integral_le_of_pointwise
    (M := (K * (x ^ (11 / 20 + ε)) ^ (1 / 100 : ℝ)) ^ 2) (by linarith) (by positivity) ?_).trans ?_
  · intro y hy1 hy2
    have h := hC ε hε x hx q (perronZ0 x) hz0 hzle (1 : DirichletCharacter ℂ q) y hy1 hy2
    have hci := fun a c : ℝ => (perron_integrand_continuous (rightInterval ε x)
      (fun m => (b x m : ℂ) * (1 : DirichletCharacter ℂ q) (m : ZMod q))
      (y + y * perronZ0 x) y).intervalIntegrable (μ := volume) a c
    have e1 := intervalIntegral.integral_add_adjacent_intervals
      (hci (-x ^ (11 / 20 + ε)) (-perronT0 x)) (hci (-perronT0 x) (perronT0 x))
    have e2 := intervalIntegral.integral_add_adjacent_intervals
      (hci (-x ^ (11 / 20 + ε)) (perronT0 x)) (hci (perronT0 x) (x ^ (11 / 20 + ε)))
    refine pow_le_pow_left₀ (norm_nonneg _) (le_of_eq_of_le ?_ h) 2
    congr 1
    rw [← e2, ← e1]
    ring
  · rw [mul_pow, hsq]
    have hE : 0 ≤ K ^ 2 * (x ^ (11 / 20 + ε)) ^ (1 / 50 : ℝ) := by positivity
    nlinarith [mul_nonneg hY.le hE]

end LeanLab.BHP1997.Fable1129Z0Perron

namespace LeanLab.BHP1997.DQSub519Principal
open Classical Complex Decomp132 DecompC165b DecompC165d LowerShortC165 LowerShortMeanSquare
open LeanLab.BHP1997.DQLowerExceptionalMeanSquare
open scoped BigOperators
open MeasureTheory

/-- page 43, first step of the proof of Lemma 29, rerun on page 52 for `χ0` at
`z0 = 1/T0^2`. Class HARD, CITED [30] Lemma 3.19, Titchmarsh 1986 book p. 70. P0069 Baker
Harman Pintz 1997: the window sum `Σ_{m ∈ J_y} b(m) χ0(m)` equals
`(1/2πi) ∫_{1/2-iY}^{1/2+iY} G(s, χ0) ((y+yz0)^s - y^s)/s ds + O(Y^ε)`, here with `ε = 1/100`.
Splitting `[-Y, Y]` at `±T0`, the window sum minus the `|t| ≤ T0` part minus the Perron
integral over `T0 ≤ |t| ≤ Y` is `O(Y^(1/100))`, so its mean square over `y ∈ [Y/2, 3Y]` is at
most a constant times `Y^(1+1/50)`. -/
theorem leaf_perron_window_z0 (b : ℝ → ℕ → ℝ) {ε B : ℝ} (hε : 0 < ε)
    (hb : ∃ C : ℝ, ∀ x k, |b x k| ≤ C * ((k.divisors.card : ℕ) : ℝ) ^ B) :
    ∃ K : ℝ, 0 ≤ K ∧ ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ q : ℕ, 1 ≤ q → q ≤ sieveQ ε x →
      ∫ y in (x ^ (11 / 20 + ε) / 2)..(3 * x ^ (11 / 20 + ε)),
        ‖((∑ m ∈ (rightInterval ε x).filter
            (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + y * perronZ0 x),
          (b x m : ℂ) * (1 : DirichletCharacter ℂ q) (m : ZMod q)) -
          ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
            ∫ t in (-perronT0 x)..(perronT0 x),
              (∑ m ∈ rightInterval ε x, (b x m : ℂ) *
                  (1 : DirichletCharacter ℂ q) (m : ZMod q) /
                  (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)) *
                ((((y + y * perronZ0 x : ℝ)) : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I) -
                  (y : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)) / ((1 / 2 : ℂ) + (t : ℂ) * I)) -
          ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
            ((∫ t in (-x ^ (11 / 20 + ε))..(-perronT0 x),
              (∑ m ∈ rightInterval ε x, (b x m : ℂ) *
                  (1 : DirichletCharacter ℂ q) (m : ZMod q) /
                  (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)) *
                ((((y + y * perronZ0 x : ℝ)) : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I) -
                  (y : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)) / ((1 / 2 : ℂ) + (t : ℂ) * I)) +
             (∫ t in (perronT0 x)..(x ^ (11 / 20 + ε)),
              (∑ m ∈ rightInterval ε x, (b x m : ℂ) *
                  (1 : DirichletCharacter ℂ q) (m : ZMod q) /
                  (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)) *
                ((((y + y * perronZ0 x : ℝ)) : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I) -
                  (y : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)) / ((1 / 2 : ℂ) + (t : ℂ) * I)))‖ ^ 2 ≤
        K * x ^ (11 / 20 + ε) * (x ^ (11 / 20 + ε)) ^ (1 / 50 : ℝ) :=
  Fable1129Z0Perron.leaf_perron_window_z0_closed b hε hb

example : type_of% @Fable1129Z0Perron.leaf_perron_window_z0_closed =
    type_of% @leaf_perron_window_z0 := rfl

end LeanLab.BHP1997.DQSub519Principal
