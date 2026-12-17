/-
P0088 pages 11 and 12 display 42 in Case 3.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.KumchevLiu2007.TypeTwoWrittenWindow858
import LeanLab.KumchevLiu2007.SPLIT_leaf_large_cutoff_right_half
import LeanLab.KumchevLiu2007.SPLIT_upper_half_square_case_three
import LeanLab.KumchevLiu2007.SPLIT_block_inner_model_tail
import LeanLab.KumchevLiu2007.SPLIT_lemma34_case3_core
import LeanLab.KumchevLiu2007.SPLIT_lemma34_first_sum

namespace LeanLab.KumchevLiu2007.BlockSplit628

open MeasureTheory Task556a Eq33RouteD
open scoped BigOperators Topology
attribute [local instance] Classical.propDecidable

/-- P0088 page 12, Case 3 of Lemma 3.4. The finite comparison and dyadic
steps use the factor cutoff and the clipped interval endpoints independently. -/
theorem case_three_dyadic_of_cutoff {X Y H α tStart tEnd P z V : ℝ} {j : ℕ}
    (hX3 : 3 ≤ X) (hL3 : 3 ≤ Real.log X) (hYhi : Y ≤ X)
    (hStart : 0 ≤ tStart) (hEnds : tStart ≤ tEnd) (hP : 1 < P) (hz2 : 2 < z)
    (hPV : P * z ≤ V) (hVV : V / P ≤ X) (hj : V < (2 : ℝ) ^ j) :
    ∃ w v : ℕ → ℂ, (∀ m : ℕ, ‖w m‖ ≤ 1) ∧ (∀ k : ℕ, ‖v k‖ ≤ (k.divisors.card : ℝ)) ∧
    ∃ M : ℝ, P ≤ M ∧ M ≤ V ∧
      quadraticEnergy (squareWindow Y) H α tStart tEnd
        (fun n => ∑ d ∈ (n.divisors.filter
            (fun d : ℕ => ∀ p : ℕ, p.Prime → p ∣ d → (p : ℝ) < z)).filter
            (fun d : ℕ => (2 : ℝ) ^ j ≤ (d : ℝ) ∧ (d : ℝ) < 2 * 2 ^ j),
          ((ArithmeticFunction.moebius d : ℤ) : ℂ)) ≤
        Real.log X ^ (20 : ℕ) * quadraticEnergy (squareWindow Y) H α tStart tEnd
          (fun n => ∑ m ∈ n.divisors.filter (fun m : ℕ => M ≤ (m : ℝ) ∧ (m : ℝ) < 2 * M),
            w m * v (n / m)) := by
  let D : ℝ := 2 ^ j
  have hL : 0 < Real.log X := by linarith
  have hP0 : 0 < P := by linarith
  have hz0 : 0 < z := by linarith
  let N := ⌊Real.sqrt Y⌋₊
  have hS : ∀ n ∈ squareWindow Y, n ≤ N := by
    intro n hn
    exact Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hn).1)
  have hNx : ((N + 1 : ℕ) : ℝ) ≤ X := by
    have hSqrt : Real.sqrt X ≤ X - 1 := by
      refine Real.sqrt_le_iff.mpr ⟨by linarith, ?_⟩
      nlinarith [sq_nonneg (X - 3)]
    have hf := (Nat.floor_le (Real.sqrt_nonneg Y)).trans ((Real.sqrt_le_sqrt hYhi).trans hSqrt)
    push_cast
    dsimp only [N]
    linarith
  obtain ⟨J, hJX, hJL⟩ := dyadic_count hX3
  have hJ : N + 1 < 2 ^ J := by exact_mod_cast hNx.trans_lt hJX
  let χ (n : ℕ) : ℂ := fourier ((n ^ 2 : ℕ) : ℤ) (α : AddCircle (1 : ℝ))
  obtain ⟨w, v, hw, hsupp, hv, hE⟩ := upper_half_square_case_three (squareWindow Y) N J hS hJ
    tStart tEnd H hStart hEnds χ P z D V hP hz0 hPV
  have hV : 1 < V := by
    have := mul_lt_mul_of_pos_left (show 1 < z by linarith) hP0
    rw [mul_one] at this
    exact hP.trans (this.trans_le hPV)
  have hCoeff (n : ℕ) :
      (∑ e ∈ n.divisors, w e * v (n / e)) =
      ∑ e ∈ n.divisors.filter (fun e : ℕ => P ≤ (e : ℝ) ∧ (e : ℝ) ≤ V),
        w e * v (n / e) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun e _ => ?_
    by_cases he : P ≤ (e : ℝ) ∧ (e : ℝ) ≤ V
    · simp [he]
    · have he0 : w e = 0 := hsupp e (fun h => he ⟨h.1, h.2.le⟩)
      simp [he, he0]
  have hFactor (n : ℕ) :
      (∑ e ∈ n.divisors, ∑ f ∈ (n / e).divisors,
        if (Squarefree e ∧ Squarefree f ∧
            (∀ p : ℕ, p.Prime → p ∣ e * f → (p : ℝ) < z) ∧
            (∀ p q : ℕ, p.Prime → q.Prime → p ∣ e → q ∣ f → q < p) ∧
            D ≤ ((e * f : ℕ) : ℝ) ∧ ((e * f : ℕ) : ℝ) < 2 * D ∧
            (e : ℝ) < V ∧ ∃ q : ℕ, q.Prime ∧ q ∣ f ∧ V ≤ (e : ℝ) * q)
        then ((ArithmeticFunction.moebius e : ℤ) : ℂ) * ((ArithmeticFunction.moebius f : ℤ) : ℂ)
        else 0) =
      ∑ d ∈ (n.divisors.filter (fun d : ℕ => ∀ p : ℕ, p.Prime → p ∣ d → (p : ℝ) < z)).filter
        (fun d : ℕ => D ≤ (d : ℝ) ∧ (d : ℝ) < 2 * D), ((ArithmeticFunction.moebius d : ℤ) : ℂ) := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    rw [← Case3Core1122.moebius_block_case3_factor z V D hV (le_of_lt hj) n hn.ne']
    simp only [Finset.filter_filter, Finset.sum_filter]
    refine Finset.sum_congr rfl fun d _ => ?_
    by_cases hd : Squarefree d
    · simp [hd]
    · simp [hd, ArithmeticFunction.moebius_eq_zero_of_not_squarefree hd]
  let E (a : ℕ → ℂ) := quadraticEnergy (squareWindow Y) H α tStart tEnd a
  change E _ ≤ (J : ℝ) ^ 8 * E _ at hE
  rw [funext hFactor, funext hCoeff] at hE
  let I := Nat.log 2 ⌊V / P⌋₊ + 1
  let w' (m : ℕ) := if (m : ℝ) ≤ V then w m else 0
  let W (i n : ℕ) : ℂ := ∑ m ∈ n.divisors.filter
    (fun m : ℕ => P * 2 ^ i ≤ (m : ℝ) ∧ (m : ℝ) < 2 * (P * 2 ^ i)), w' m * v (n / m)
  let G (i : ℕ) := E (W i)
  have hInonempty : (Finset.range I).Nonempty := ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ _)⟩
  obtain ⟨i, hi, hmax⟩ := Finset.exists_max_image (Finset.range I) G hInonempty
  have hVP : 1 ≤ V / P := by
    apply (le_div_iff₀ hP0).2
    rw [one_mul]
    exact (le_mul_of_one_le_right hP0.le (by linarith : 1 ≤ z)).trans hPV
  have hfloor : 0 < ⌊V / P⌋₊ := Nat.le_floor (by simpa using hVP : ((1 : ℕ) : ℝ) ≤ V / P)
  have hiLog : i ≤ Nat.log 2 ⌊V / P⌋₊ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hiV : (2 : ℝ) ^ i ≤ V / P := by
    have hpow : (2 : ℕ) ^ i ≤ ⌊V / P⌋₊ :=
      (Nat.pow_le_pow_right (by decide) hiLog).trans (Nat.pow_log_le_self 2 hfloor.ne')
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using
      ((Nat.cast_le.mpr hpow).trans (Nat.floor_le (by linarith)) : (((2 : ℕ) ^ i : ℕ) : ℝ) ≤ V / P)
  have hiUpper : P * 2 ^ i ≤ V := by
    rw [mul_comm]
    exact (le_div_iff₀ hP0).1 hiV
  have hE0 (a : ℕ → ℂ) : 0 ≤ E a :=
    intervalIntegral.integral_nonneg hEnds (fun _ _ => sq_nonneg _)
  have hSum : E (fun n => ∑ m ∈ n.divisors.filter
      (fun m : ℕ => P ≤ (m : ℝ) ∧ (m : ℝ) ≤ V), w m * v (n / m)) ≤
      (I : ℝ) ^ 2 * G i := by
    have hDq := dyadic_mean_square_le (squareWindow Y) I W χ H tStart tEnd (G i) hEnds hmax
    change E (fun n => ∑ k ∈ Finset.range I, W k n) ≤ _ at hDq
    refine (le_of_eq ?_).trans hDq
    congr 1
    funext n
    exact range_dyadic_split P V hP0 w v n
  have hJ8 : (J : ℝ) ^ 8 ≤ Real.log X ^ (16 : ℕ) := by
    rw [show (16 : ℕ) = 2 * 8 by norm_num, pow_mul]
    apply pow_le_pow_left₀ (Nat.cast_nonneg J)
    nlinarith only [hJL, mul_nonneg (show 0 ≤ Real.log X - 3 by linarith) hL.le]
  have hILog : (I : ℝ) ≤ 3 * Real.log X := by
    have hN : (⌊V / P⌋₊ : ℝ) ≤ X := (Nat.floor_le (by linarith)).trans hVV
    have hpow : (2 : ℝ) ^ (Nat.log 2 ⌊V / P⌋₊) ≤ (⌊V / P⌋₊ : ℝ) := by
      exact_mod_cast Nat.pow_log_le_self 2 hfloor.ne'
    have hlog : (Nat.log 2 ⌊V / P⌋₊ : ℝ) * Real.log 2 ≤ Real.log X := by
      rw [← Real.log_pow]
      exact Real.log_le_log (by positivity) (hpow.trans hN)
    have hhalf : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
    dsimp [I]
    push_cast
    linarith [mul_le_mul_of_nonneg_left hhalf
      (Nat.cast_nonneg (α := ℝ) (Nat.log 2 ⌊V / P⌋₊))]
  have hI2 : (I : ℝ) ^ 2 ≤ Real.log X ^ (4 : ℕ) := by
    rw [show (4 : ℕ) = 2 * 2 by norm_num, pow_mul]
    apply pow_le_pow_left₀ (Nat.cast_nonneg I)
    nlinarith only [hILog, mul_nonneg (show 0 ≤ Real.log X - 3 by linarith) hL.le]
  refine ⟨w', v, fun n => ?_, hv, P * 2 ^ i,
    le_mul_of_one_le_right hP0.le (one_le_pow₀ (by norm_num)), hiUpper, ?_⟩
  · by_cases hn : (n : ℝ) ≤ V
    · simpa [w', hn] using hw n
    · simp [w', hn]
  have hG0 : 0 ≤ G i := hE0 _
  calc
    _ ≤ (J : ℝ) ^ 8 * ((I : ℝ) ^ 2 * G i) :=
      hE.trans (mul_le_mul_of_nonneg_left hSum (by positivity))
    _ ≤ Real.log X ^ (16 : ℕ) * (Real.log X ^ (4 : ℕ) * G i) :=
      mul_le_mul hJ8 (mul_le_mul_of_nonneg_right hI2 hG0) (by positivity) (by positivity)
    _ = _ := by rw [← mul_assoc, ← pow_add]

/-- P0088 page 12, Case 3 of Lemma 3.4. Remove the finite comparison
restrictions and choose a dyadic range with maximal Type II energy. Both
clipped halves have a single resulting coefficient pair and dyadic range. -/
theorem case_three_clipped_dyadic (B ε : ℝ) (hB : 0 < B) (hε : 0 < ε) :
    ∃ X0 : ℝ, 2 ≤ X0 ∧ ∀ X H : ℝ, X0 ≤ X →
      X ^ (7 / 18 + ε) ≤ H → H ≤ X ^ (1 - ε) →
      ∀ α x z : ℝ, windowY X ε / 4 ≤ x → x ≤ windowY X ε / 2 →
      2 < z → z ≤ windowY X ε ^ (1 / 6 + ε / 2) →
      ∀ j : ℕ, H / Real.sqrt x / Real.log X ^ B < (2 : ℝ) ^ j →
      ∃ w v : ℕ → ℂ, (∀ m : ℕ, ‖w m‖ ≤ 1) ∧ (∀ k : ℕ, ‖v k‖ ≤ (k.divisors.card : ℝ)) ∧
      ∃ M : ℝ, Real.log X ^ B ≤ M ∧ M ≤ H / Real.sqrt x / Real.log X ^ B ∧
        quadraticEnergy (squareWindow (windowY X ε)) H α x (2 * x)
          (fun n => ∑ d ∈ (n.divisors.filter
              (fun d : ℕ => ∀ p : ℕ, p.Prime → p ∣ d → (p : ℝ) < z)).filter
              (fun d : ℕ => (2 : ℝ) ^ j ≤ (d : ℝ) ∧ (d : ℝ) < 2 * 2 ^ j),
            ((ArithmeticFunction.moebius d : ℤ) : ℂ)) ≤
          Real.log X ^ (20 : ℕ) * quadraticEnergy (squareWindow (windowY X ε)) H α x (2 * x)
            (fun n => ∑ m ∈ n.divisors.filter (fun m : ℕ => M ≤ (m : ℝ) ∧ (m : ℝ) < 2 * M),
              w m * v (n / m)) := by
  obtain ⟨T, hT⟩ := Filter.eventually_atTop.mp
    ((isLittleO_log_rpow_rpow_atTop (2 * B) (by linarith : 0 < ε / 4)).bound
      (by norm_num : (0 : ℝ) < 1))
  let X0 := max T (max ((4 : ℝ) ^ 12) (Real.exp 3))
  have hX0 : 2 ≤ X0 := (by norm_num : (2 : ℝ) ≤ 4 ^ 12).trans
    ((le_max_left _ _).trans (le_max_right _ _))
  refine ⟨X0, hX0, ?_⟩
  intro X H hX hHlo hHhi α x z hxlo hxhi hz2 hz j hj
  have hXbig : (4 : ℝ) ^ 12 ≤ X := ((le_max_left _ _).trans (le_max_right _ _)).trans hX
  have hX3 : 3 ≤ X := (by norm_num : (3 : ℝ) ≤ 4 ^ 12).trans hXbig
  have hX1 : 1 < X := by linarith
  have hXpos : 0 < X := by linarith
  have hL3 : 3 ≤ Real.log X :=
    (Real.le_log_iff_exp_le hXpos).mpr (((le_max_right _ _).trans (le_max_right _ _)).trans hX)
  have hL : 0 < Real.log X := by linarith
  let Y := windowY X ε
  let P := Real.log X ^ B
  let V := H / Real.sqrt x / P
  have hY : 0 < Y := Real.rpow_pos_of_pos hXpos _
  have hYlo : 0 ≤ x := by linarith
  have hroot := Real.sqrt_pos.mpr (by linarith : 0 < x)
  have hroot_le : Real.sqrt x ≤ Real.sqrt Y := Real.sqrt_le_sqrt (by linarith)
  have hP : 1 < P := Real.one_lt_rpow (by linarith) hB
  have hP0 : 0 < P := by linarith
  have hfix := hT X ((le_max_left _ _).trans hX)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hL _),
    abs_of_pos (Real.rpow_pos_of_pos hXpos _), one_mul] at hfix
  have hP2 : P ^ 2 ≤ X ^ (ε / 4) := by
    dsimp only [P]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hL.le]
    simpa [mul_comm] using hfix
  have hmargin := lemma34_cutoff_margin hX1 hε hHlo hHhi
  have hz0 : 0 < z := by linarith
  have hPV : P * z ≤ V := by
    dsimp only [V]
    rw [le_div_iff₀ hP0, le_div_iff₀ hroot]
    calc
      _ ≤ z * Real.sqrt Y * P ^ 2 := by
        calc
          _ = z * P ^ 2 * Real.sqrt x := by ring
          _ ≤ z * P ^ 2 * Real.sqrt Y :=
            mul_le_mul_of_nonneg_left hroot_le (by positivity)
          _ = _ := by ring
      _ ≤ windowY X ε ^ (1 / 6 + ε / 2) * Real.sqrt Y * X ^ (ε / 4) := by
        exact mul_le_mul (mul_le_mul_of_nonneg_right hz (Real.sqrt_nonneg Y)) hP2
          (sq_nonneg _) (mul_nonneg (Real.rpow_nonneg hY.le _) (Real.sqrt_nonneg Y))
      _ ≤ H := by simpa [Y, Real.sqrt_eq_rpow] using hmargin
  have hYhi : Y ≤ X := by
    have hεhi := written_range_epsilon_le hX1 hHlo hHhi
    dsimp [Y, windowY]
    simpa using Real.rpow_le_rpow_of_exponent_le hX1.le
      (show 7 / 12 + ε / 2 ≤ (1 : ℝ) by linarith)
  have hY4 : 1 ≤ Y / 4 := by
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 4), one_mul]
    have h4 : (4 : ℝ) ≤ X ^ (1 / 12 : ℝ) := by
      have hp := Real.rpow_le_rpow (by positivity) hXbig (by norm_num : (0 : ℝ) ≤ 1 / 12)
      have e : ((4 : ℝ) ^ 12) ^ (1 / 12 : ℝ) = 4 := by
        rw [show (1 / 12 : ℝ) = ((12 : ℕ) : ℝ)⁻¹ by norm_num]
        exact Real.pow_rpow_inv_natCast (by norm_num) (by norm_num)
      linarith
    exact h4.trans (Real.rpow_le_rpow_of_exponent_le hX1.le (by linarith))
  have hSqrt : 1 ≤ Real.sqrt x := Real.one_le_sqrt.mpr (hY4.trans hxlo)
  have hH0 : 0 ≤ H := (Real.rpow_nonneg hXpos.le _).trans hHlo
  have hHX : H ≤ X := by
    refine hHhi.trans ?_
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le hX1.le (show 1 - ε ≤ 1 by linarith)
  have hVV : V / P ≤ X :=
    (div_le_self (by positivity) hP.le).trans
      ((div_le_self (by positivity) hP.le).trans ((div_le_self hH0 hSqrt).trans hHX))
  exact case_three_dyadic_of_cutoff hX3 hL3 hYhi hYlo (by linarith) hP hz2 hPV hVV hj

end LeanLab.KumchevLiu2007.BlockSplit628

namespace LeanLab.KumchevLiu2007.Eq33RouteD

open Real Complex MeasureTheory LeanLab.KumchevLiu2007 Task556a BlockSplit628
open scoped BigOperators Topology ArithmeticFunction
attribute [local instance] Classical.propDecidable

/-- LEAF: P0088 page 12, Case 3 of Lemma 3.4: write d = d1 p p' d2 with
L^B ≤ d1 p < V ≤ d1 p p', remove p' < p, d ~ 2^j and d1 p p' ≥ V by
Lemma 3.3 at a cost L^c, split v = p d1 in [L^B, V] into dyadic blocks,
keep the worst block M. Here a_v is the coefficient of v, b_u that of
u = k p' d2 with |b_u| ≤ tau(u)^c. Class HARD. -/
theorem leaf_case3_lemma33_reduction_right :
    ∃ c : ℕ, ∀ B : ℝ, 0 < B → ∀ ε : ℝ, 0 < ε →
      ∃ C X0 : ℝ, 0 < C ∧ 2 ≤ X0 ∧ ∀ X H : ℝ,
        X0 ≤ X → X ^ (7 / 18 + ε) ≤ H → H ≤ X ^ (1 - ε) →
        ∀ α : ℝ, ∀ z : ℝ, 2 < z → z ≤ windowY X ε ^ (1 / 6 + ε / 2) →
        ∀ j : ℕ, H / Real.sqrt (windowY X ε / 2) / Real.log X ^ B < (2 : ℝ) ^ j →
        ∃ a b : ℕ → ℂ, (∀ m : ℕ, ‖a m‖ ≤ 1) ∧
          (∀ k : ℕ, ‖b k‖ ≤ (k.divisors.card : ℝ) ^ c) ∧
          ∃ M : ℝ, Real.log X ^ B ≤ M ∧
            M ≤ H / Real.sqrt (windowY X ε / 2) / Real.log X ^ B ∧
        (∫ t in (windowY X ε / 2)..windowY X ε,
          ‖∑ n ∈ (squareWindow (windowY X ε)).filter
              (fun n : ℕ => t < (n : ℝ) ^ 2 ∧ (n : ℝ) ^ 2 ≤ t + H),
            (∑ d ∈ (n.divisors.filter
                (fun d : ℕ => ∀ p : ℕ, p.Prime → p ∣ d → (p : ℝ) < z)).filter
                (fun d : ℕ => (2 : ℝ) ^ j ≤ (d : ℝ) ∧ (d : ℝ) < 2 * 2 ^ j),
              ((ArithmeticFunction.moebius d : ℤ) : ℂ)) *
              fourier ((n ^ 2 : ℕ) : ℤ) (α : AddCircle (1 : ℝ))‖ ^ 2) ≤
          C * Real.log X ^ c *
          (∫ t in (windowY X ε / 2)..windowY X ε,
          ‖∑ n ∈ (squareWindow (windowY X ε)).filter
              (fun n : ℕ => t < (n : ℝ) ^ 2 ∧ (n : ℝ) ^ 2 ≤ t + H),
            (∑ m ∈ n.divisors.filter (fun m : ℕ => M ≤ (m : ℝ) ∧ (m : ℝ) < 2 * M),
                a m * b (n / m)) *
              fourier ((n ^ 2 : ℕ) : ℤ) (α : AddCircle (1 : ℝ))‖ ^ 2) := by
  refine ⟨20, fun B hB ε hε => ?_⟩
  obtain ⟨X0, hX0, h⟩ := case_three_clipped_dyadic B ε hB hε
  refine ⟨1, X0, by norm_num, hX0, ?_⟩
  intro X H hX hHlo hHhi α z hz2 hz j hj
  let Y := windowY X ε
  have hY0 : 0 ≤ Y := Real.rpow_nonneg (by linarith [hX0.trans hX]) _
  obtain ⟨w, v, hw, hv, M, hlo, hhi, hE⟩ :=
    h X H hX hHlo hHhi α (Y / 2) z (by linarith) le_rfl hz2 hz j hj
  refine ⟨w, v, hw, ?_, M, hlo, hhi, ?_⟩
  · intro k
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simpa using hv 0
    have hcard : (1 : ℝ) ≤ k.divisors.card := by
      exact_mod_cast (show 1 ≤ k.divisors.card from
        Finset.card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr hk.ne'⟩)
    exact (hv k).trans (calc
      (k.divisors.card : ℝ) = (k.divisors.card : ℝ) ^ (1 : ℕ) := (pow_one _).symm
      _ ≤ _ := pow_le_pow_right₀ hcard (by norm_num : (1 : ℕ) ≤ 20))
  · simpa only [quadraticEnergy, one_mul, show 2 * (Y / 2) = Y by ring] using hE

end LeanLab.KumchevLiu2007.Eq33RouteD

namespace LeanLab.KumchevLiu2007.BlockSplit628

open MeasureTheory Task556a Eq33RouteD
open scoped BigOperators Topology
attribute [local instance] Classical.propDecidable

/-- P0088 page 12, Case 3 of Lemma 3.4 on the right half. The finite
comparison removal and the largest dyadic block give the exact sealed estimate. -/
theorem case_three_right_reduction_clean : type_of% @leaf_case3_lemma33_reduction_right :=
  leaf_case3_lemma33_reduction_right

/-- P0088 page 12, Case 3 of Lemma 3.4. On either clipped half, the finite
comparison loss is absorbed by the weighted Type II estimate. -/
theorem case_three_lemma34_halves_clean (A : ℝ) (hA : 0 < A) :
    (type_of% (leaf_case3_block A hA)) ∧ (type_of% (leaf_case3_block_right A hA)) := by
  obtain ⟨B0, C, hB0, hC, hTypeII⟩ := type_two_written_window 1 (A + 20) (by positivity)
  have uniform (B : ℝ) (hB : B0 ≤ B) (ε : ℝ) (hε : 0 < ε) :
      ∃ X0 : ℝ, 2 ≤ X0 ∧ ∀ X H : ℝ, X0 ≤ X →
        X ^ (7 / 18 + ε) ≤ H → H ≤ X ^ (1 - ε) →
        ∀ α : ℝ, ∀ q : ℕ, ∀ a : ℤ, IsCoprime a (q : ℤ) →
        Real.log X ^ B < (q : ℝ) → (q : ℝ) ≤ H / Real.log X ^ B →
        |(q : ℝ) * α - a| < (H / Real.log X ^ B)⁻¹ →
        ∀ x z : ℝ, windowY X ε / 4 ≤ x → x ≤ windowY X ε / 2 →
        2 < z → z ≤ windowY X ε ^ (1 / 6 + ε / 2) →
        ∀ j : ℕ, H / Real.sqrt x / Real.log X ^ B < (2 : ℝ) ^ j →
        quadraticEnergy (squareWindow (windowY X ε)) H α x (2 * x)
          (fun n => ∑ d ∈ (n.divisors.filter
              (fun d : ℕ => ∀ p : ℕ, p.Prime → p ∣ d → (p : ℝ) < z)).filter
              (fun d : ℕ => (2 : ℝ) ^ j ≤ (d : ℝ) ∧ (d : ℝ) < 2 * 2 ^ j),
            ((ArithmeticFunction.moebius d : ℤ) : ℂ)) ≤ C * H ^ 2 / Real.log X ^ A := by
    obtain ⟨X1, hX1, hRed⟩ := case_three_clipped_dyadic B ε (hB0.trans_le hB) hε
    refine ⟨max X1 (Real.exp 3), hX1.trans (le_max_left _ _), ?_⟩
    intro X H hX hHlo hHhi α q a hcop hqlo hqhi hα x z hxlo hxhi hz2 hz j hj
    let Y := windowY X ε
    have hX' := (le_max_left X1 _).trans hX
    have hXe := (le_max_right X1 _).trans hX
    have hL : 0 < Real.log X := Real.log_pos (by linarith [hX1.trans hX'])
    have hY : 0 ≤ Y := Real.rpow_nonneg (by linarith [hX1.trans hX']) _
    obtain ⟨w, v, hw, hv, M, hlo, hhi, hE⟩ :=
      hRed X H hX' hHlo hHhi α x z hxlo hxhi hz2 hz j hj
    have hw' (n : ℕ) (hn : n ≠ 0) : ‖w n‖ ≤ (n.divisors.card : ℝ) ^ (1 : ℕ) := by
      rw [pow_one]
      refine (hw n).trans ?_
      exact_mod_cast (show 1 ≤ n.divisors.card from
        Finset.card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr hn⟩)
    have hv' (n : ℕ) : ‖v n‖ ≤ (n.divisors.card : ℝ) ^ (1 : ℕ) := by
      simpa only [pow_one] using hv n
    have hT := hTypeII B hB ε hε X H hXe hHlo hHhi α q a hcop hqlo hqhi hα
      x M hxlo (by linarith) hlo hhi w v hw' (fun n _ => hv' n)
    refine hE.trans ((mul_le_mul_of_nonneg_left hT (by positivity)).trans_eq ?_)
    rw [Real.rpow_add hL, show (20 : ℝ) = ((20 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    field_simp
  refine ⟨⟨B0, hB0, ?_⟩, ⟨B0, hB0, ?_⟩⟩
  · intro B hB ε hε
    obtain ⟨X0, hX0, h⟩ := uniform B hB ε hε
    refine ⟨C, X0, hC, hX0, ?_⟩
    intro X H hX hHlo hHhi α q a hcop hqlo hqhi hα z hz2 hz j hj
    have hY : 0 ≤ windowY X ε := Real.rpow_nonneg (by linarith [hX0.trans hX]) _
    simpa only [quadraticEnergy, show 2 * (windowY X ε / 4) = windowY X ε / 2 by ring] using
      h X H hX hHlo hHhi α q a hcop hqlo hqhi hα (windowY X ε / 4) z le_rfl
        (by linarith) hz2 hz j hj
  · intro B hB ε hε
    obtain ⟨X0, hX0, h⟩ := uniform B hB ε hε
    refine ⟨C, X0, hC, hX0, ?_⟩
    intro X H hX hHlo hHhi α q a hcop hqlo hqhi hα z hz2 hz j hj
    have hY : 0 ≤ windowY X ε := Real.rpow_nonneg (by linarith [hX0.trans hX]) _
    simpa only [quadraticEnergy, show 2 * (windowY X ε / 2) = windowY X ε by ring] using
      h X H hX hHlo hHhi α q a hcop hqlo hqhi hα (windowY X ε / 2) z (by linarith)
        le_rfl hz2 hz j hj

end LeanLab.KumchevLiu2007.BlockSplit628

namespace LeanLab.KumchevLiu2007.Eq33RouteD.Case3BlockLeft1123

open Real Complex MeasureTheory LeanLab.KumchevLiu2007 Task556a LeanLab.KumchevLiu2007.Eq33RouteD
open scoped BigOperators Topology
attribute [local instance] Classical.propDecidable

/-- P0088 page 12. Case 3 on the left half below the empty block cutoff. -/
theorem leaf_case3_block_core (A : ℝ) (hA : 0 < A) :
    ∃ B0 : ℝ, 0 < B0 ∧ ∀ B : ℝ, B0 ≤ B → ∀ ε : ℝ, 0 < ε →
      ∃ C X0 : ℝ, 0 < C ∧ 2 ≤ X0 ∧ ∀ X H : ℝ,
        X0 ≤ X → X ^ (7 / 18 + ε) ≤ H → H ≤ X ^ (1 - ε) →
        H < windowY X ε * Real.log X ^ B / 2 →
        ∀ α : ℝ, ∀ q : ℕ, ∀ v : ℤ, IsCoprime v (q : ℤ) →
        Real.log X ^ B < (q : ℝ) → (q : ℝ) ≤ H / Real.log X ^ B →
        |(q : ℝ) * α - v| < (H / Real.log X ^ B)⁻¹ →
        ∀ z : ℝ, 2 < z → z ≤ windowY X ε ^ (1 / 6 + ε / 2) →
        ∀ j : ℕ, H / Real.sqrt (windowY X ε / 4) / Real.log X ^ B < (2 : ℝ) ^ j →
        (∫ t in (windowY X ε / 4)..(windowY X ε / 2),
          ‖∑ n ∈ (squareWindow (windowY X ε)).filter
              (fun n : ℕ => t < (n : ℝ) ^ 2 ∧ (n : ℝ) ^ 2 ≤ t + H),
            (∑ d ∈ (n.divisors.filter
                (fun d : ℕ => ∀ p : ℕ, p.Prime → p ∣ d → (p : ℝ) < z)).filter
                (fun d : ℕ => (2 : ℝ) ^ j ≤ (d : ℝ) ∧ (d : ℝ) < 2 * 2 ^ j),
              ((ArithmeticFunction.moebius d : ℤ) : ℂ)) *
              fourier ((n ^ 2 : ℕ) : ℤ) (α : AddCircle (1 : ℝ))‖ ^ 2) ≤
            C * H ^ 2 / Real.log X ^ A := by
  obtain ⟨B0, hB0, h⟩ := (BlockSplit628.case_three_lemma34_halves_clean A hA).1
  refine ⟨B0, hB0, fun B hB ε hε => ?_⟩
  obtain ⟨C, X0, hC, hX0, k⟩ := h B hB ε hε
  refine ⟨C, X0, hC, hX0, ?_⟩
  intro X H hX hHlo hHhi _
  exact k X H hX hHlo hHhi

end LeanLab.KumchevLiu2007.Eq33RouteD.Case3BlockLeft1123

namespace LeanLab.KumchevLiu2007.BlockSplit628

/-- P0088 page 12, Case 3 on the left half below the empty block cutoff. -/
theorem case_three_left_core_clean (A : ℝ) (hA : 0 < A) :
    type_of% (Eq33RouteD.Case3BlockLeft1123.leaf_case3_block_core A hA) :=
  Eq33RouteD.Case3BlockLeft1123.leaf_case3_block_core A hA

end LeanLab.KumchevLiu2007.BlockSplit628
