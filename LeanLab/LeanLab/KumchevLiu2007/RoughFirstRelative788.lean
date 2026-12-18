/-
P0088 page 7 hypothesis A2.3 and pages 11 and 12 Lemma 3.4.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.KumchevLiu2007.CaseThreeClipped788
import LeanLab.KumchevLiu2007.PrimeCofactorDyadic628
import LeanLab.KumchevLiu2007.TypeOneCaseF2085788
import LeanLab.KumchevLiu2007.TypeTwoCaseWindows788

namespace LeanLab.KumchevLiu2007.F2085

open Real Complex Filter MeasureTheory Task556a Eq33RouteD BlockSplit628
open scoped BigOperators Topology ArithmeticFunction
attribute [local instance] Classical.propDecidable

/-- P0088 page 12 display 42 in Case 3. The relative cutoff is smaller
than the available first factor cap by a positive power of Y. -/
theorem leaf_case3_F2085 (A : ℝ) (hA : 0 < A) :
    ∃ B0 : ℝ, 0 < B0 ∧ ∀ B : ℝ, B0 ≤ B →
      ∀ ε : ℝ, 0 < ε → ε ≤ 7 / 18 → ∀ η : ℝ, 0 < η →
      ∃ C X0 : ℝ, 0 < C ∧ 2 ≤ X0 ∧ ∀ X H : ℝ, X0 ≤ X →
        windowY X ε ^ (2 / 3 + η) ≤ H → H ≤ windowY X ε →
        ∀ α : ℝ, ∀ q : ℕ, ∀ a : ℤ, IsCoprime a (q : ℤ) →
        Real.log X ^ B < (q : ℝ) → (q : ℝ) ≤ H / Real.log X ^ B →
        |(q : ℝ) * α - a| < (H / Real.log X ^ B)⁻¹ →
        ∀ z : ℝ, z ≤ windowY X ε ^ (1 / 6 + η / 2) →
        ∀ j : ℕ, H / Real.sqrt (windowY X ε) / Real.log X ^ B < (2 : ℝ) ^ j →
        (∫ t in windowY X ε / 4..windowY X ε,
          ‖∑ m ∈ (squareWindow (windowY X ε)).filter
              (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + H),
            (∑ d ∈ (m.divisors.filter
                (fun d : ℕ => ∀ p : ℕ, p.Prime → p ∣ d → (p : ℝ) < z)).filter
                (fun d : ℕ => (2 : ℝ) ^ j ≤ (d : ℝ) ∧ (d : ℝ) < 2 * 2 ^ j),
              ((ArithmeticFunction.moebius d : ℤ) : ℂ)) *
              fourier ((m ^ 2 : ℕ) : ℤ) (α : AddCircle (1 : ℝ))‖ ^ 2) ≤
            C * H ^ 2 / Real.log X ^ A := by
  obtain ⟨B0, C, hB0, hC, hII⟩ := type_two_square_window_both 1 (A + 20) (by linarith)
  refine ⟨B0, hB0, fun B hB ε hε hεhi η hη => ?_⟩
  obtain ⟨T, hT⟩ := eventually_atTop.mp
    (Eq33RouteC.log_rpow_le_eventually (2 * B) (7 * η / 24) 1 (by linarith) zero_lt_one)
  have h4exp : (4 : ℝ) ≤ Real.exp 3 := by linarith [Real.add_one_le_exp (3 : ℝ)]
  refine ⟨C, max T (Real.exp 3), hC, (by linarith : (2 : ℝ) ≤ Real.exp 3).trans (le_max_right _ _), ?_⟩
  intro X H hX hlo hhi α q a hcop hqlo hqhi hclose z hz j hj
  let Y := windowY X ε
  let P := Real.log X ^ B
  let V := H / Real.sqrt Y / P
  let Z : ℝ := Y ^ (1 / 6 + η / 2)
  have hXe := (le_max_right T (Real.exp 3)).trans hX
  have hX4 := h4exp.trans hXe
  have hX0 : 0 < X := by linarith
  have hL3 := (Real.le_log_iff_exp_le hX0).2 hXe
  have hL : 0 < Real.log X := by linarith
  have hP : 1 < P := Real.one_lt_rpow (by linarith) (hB0.trans_le hB)
  have hP0 : 0 < P := by linarith
  have hY : 1 ≤ Y := Real.one_le_rpow (by linarith) (by linarith)
  have hY0 : 0 < Y := by linarith
  have hYX : Y ≤ X := by
    simpa only [Y, windowY, Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ X)
        (show 7 / 12 + ε / 2 ≤ 1 by linarith)
  have hH : 0 ≤ H := (Real.rpow_nonneg hY0.le _).trans hlo
  have hHX := hhi.trans hYX
  have hVV : V / P ≤ X := by
    exact (div_le_self (by positivity) hP.le).trans
      ((div_le_self (by positivity) hP.le).trans
        ((div_le_self hH (Real.one_le_sqrt.mpr hY)).trans hHX))
  have hPZ : P * Z ≤ V := by
    have hLog : Real.log X ^ (2 * B) ≤ X ^ (7 * η / 24) := by
      simpa only [one_mul] using hT X ((le_max_left _ _).trans hX)
    have hP2 : P ^ 2 ≤ Y ^ (η / 2) := by
      dsimp only [P, Y, windowY]
      rw [← Real.rpow_mul_natCast hL.le, ← Real.rpow_mul hX0.le]
      exact (by simpa only [Nat.cast_ofNat, mul_comm B] using hLog :
          Real.log X ^ (B * (2 : ℝ)) ≤ X ^ (7 * η / 24)).trans
        (Real.rpow_le_rpow_of_exponent_le (by linarith) (by nlinarith [mul_nonneg hε.le hη.le]))
    apply (le_div_iff₀ hP0).2
    apply (le_div_iff₀ (Real.sqrt_pos.2 hY0)).2
    calc
      _ = Z * Real.sqrt Y * P ^ 2 := by ring
      _ ≤ Z * Real.sqrt Y * Y ^ (η / 2) :=
        mul_le_mul_of_nonneg_left hP2 (by positivity)
      _ = Y ^ (2 / 3 + η) := by
        dsimp [Z]
        rw [Real.sqrt_eq_rpow, ← Real.rpow_add hY0, ← Real.rpow_add hY0]
        congr 1
        ring
      _ ≤ H := hlo
  have hZ : 1 ≤ Z := Real.one_le_rpow hY (by linarith)
  have hV : 1 < V := hP.trans_le ((le_mul_of_one_le_right hP0.le hZ).trans hPZ)
  by_cases hz2 : 2 < z
  · have hPV : P * z ≤ V := (mul_le_mul_of_nonneg_left hz hP0.le).trans hPZ
    obtain ⟨w, v, hw, hv, M, hM, hMV, he⟩ :=
      case_three_dyadic_of_cutoff (Y := Y) (H := H) (α := α) (tStart := Y / 4) (tEnd := Y)
        (by linarith) hL3 hYX (by linarith) (by linarith) hP hz2 hPV hVV hj
    have hq : 0 < q := by exact_mod_cast hP0.trans hqlo
    have hw' (n : ℕ) (hn : n ≠ 0) : ‖w n‖ ≤ (n.divisors.card : ℝ) ^ (1 : ℕ) := by
      rw [pow_one]
      refine (hw n).trans ?_
      exact_mod_cast (show 1 ≤ n.divisors.card from
        Finset.card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr hn⟩)
    have hType2 := hII B hB X Y H α M hX4 hL3 hY hYX hH hHX q a hcop hqlo.le hqhi
      (display41_of_minor hq hqhi hclose).le hM hMV w v hw'
      (fun n _ => by simpa only [pow_one] using hv n)
    refine he.trans ((mul_le_mul_of_nonneg_left hType2 (by positivity)).trans_eq ?_)
    rw [Real.rpow_add hL, show (20 : ℝ) = ((20 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    field_simp
  · have hz2' := le_of_not_gt hz2
    have he (m : ℕ) : (m.divisors.filter
        (fun d : ℕ => ∀ p : ℕ, p.Prime → p ∣ d → (p : ℝ) < z)).filter
        (fun d : ℕ => (2 : ℝ) ^ j ≤ (d : ℝ) ∧ (d : ℝ) < 2 * 2 ^ j) = ∅ := by
      apply Finset.eq_empty_of_forall_notMem
      intro d hd
      obtain ⟨hsmall, hlo', _⟩ := Finset.mem_filter.mp hd
      have hd1 : 1 < d := by exact_mod_cast hV.trans (hj.trans_le hlo')
      have hp := Nat.minFac_prime (by omega : d ≠ 1)
      have hu := (Finset.mem_filter.mp hsmall).2 d.minFac hp (Nat.minFac_dvd d)
      exact (not_lt_of_ge (hz2'.trans (by exact_mod_cast hp.two_le))) hu
    simp only [he, Finset.sum_empty, zero_mul, Finset.sum_const_zero, norm_zero, zero_pow (by decide : 2 ≠ 0),
      intervalIntegral.integral_zero]
    positivity

/-- LEAF: P0088 page 11 Lemma 3.4, as applied on page 15 after display 52 to the
first sum of display 52, with x = Y, y = H and (m, k) = (1, m), in the range
Y^(2/3 + eta) at most H at most Y (log X)^(-A) of hypothesis A2.3 on page 7.
The sieve cutoff z is any real at most z1 = Y^(1/6 + eta/2); the lemma is
uniform in z, and z1 Y^(1/2) L^(2B) is at most H for large X. The hypothesis on
alpha is display 41 with y = H, P < q at most H / P and |q alpha - a| < P / H,
P = (log X)^B. Class HARD. -/
theorem leaf_first_sum_F2085 (A : ℝ) (hA : 0 < A) :
    ∃ B0 : ℝ, 0 < B0 ∧ ∀ B : ℝ, B0 ≤ B →
      ∀ ε : ℝ, 0 < ε → ε ≤ 7 / 18 → ∀ η : ℝ, 0 < η →
      ∃ C X0 : ℝ, 0 < C ∧ 2 ≤ X0 ∧ ∀ X H : ℝ, X0 ≤ X →
        windowY X ε ^ (2 / 3 + η) ≤ H → H ≤ windowY X ε / Real.log X ^ A →
        ∀ α : ℝ, ∀ q : ℕ, ∀ a : ℤ, IsCoprime a (q : ℤ) →
        Real.log X ^ B < (q : ℝ) → (q : ℝ) ≤ H / Real.log X ^ B →
        |(q : ℝ) * α - a| < (H / Real.log X ^ B)⁻¹ →
        ∀ z : ℝ, z ≤ windowY X ε ^ (1 / 6 + η / 2) →
        (∫ t in windowY X ε / 4..windowY X ε,
          ‖∑ m ∈ (squareWindow (windowY X ε)).filter
              (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + H),
            roughWeight z m *
              fourier ((m ^ 2 : ℕ) : ℤ) (α : AddCircle (1 : ℝ))‖ ^ 2) ≤
            C * H ^ 2 / Real.log X ^ A := by
  have hA2 : 0 < A + 2 := by linarith
  obtain ⟨B1, hB1, h1⟩ := lemma34_case_one_F2085_clean (A + 2) hA2
  obtain ⟨B2, hB2, h2⟩ := lemma34_case_two_F2085_clean (A + 2) hA2
  obtain ⟨B3, hB3, h3⟩ := leaf_case3_F2085 (A + 2) hA2
  refine ⟨max B1 (max B2 B3), hB1.trans_le (le_max_left _ _), ?_⟩
  intro B hB ε hε hεhi η hη
  obtain ⟨C1, X1, hC1, hX1, k1⟩ := h1 B ((le_max_left _ _).trans hB) ε hε hεhi η hη
  obtain ⟨C2, X2, _, _, k2⟩ :=
    h2 B (((le_max_left _ _).trans (le_max_right _ _)).trans hB) ε hε hεhi η hη
  obtain ⟨C3, X3, _, _, k3⟩ :=
    h3 B (((le_max_right _ _).trans (le_max_right _ _)).trans hB) ε hε hεhi η hη
  let C := max C1 (max C2 C3)
  have hC : 0 < C := hC1.trans_le (le_max_left _ _)
  refine ⟨9 * C, max (Real.exp 3) (max X1 (max X2 X3)), by positivity,
    (by linarith [Real.add_one_le_exp (3 : ℝ)] : (2 : ℝ) ≤ Real.exp 3).trans
      (le_max_left _ _), ?_⟩
  intro X H hX hlo hhi α q a hcop hqlo hqhi hclose z hz
  have hXe : Real.exp 3 ≤ X := (le_max_left _ _).trans hX
  have hXthree : 3 ≤ X := (by linarith [Real.add_one_le_exp (3 : ℝ)] : (3 : ℝ) ≤ Real.exp 3).trans hXe
  have hX1' := ((le_max_left X1 _).trans (le_max_right _ _)).trans hX
  have hX2' := (((le_max_left X2 _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hX
  have hX3' := (((le_max_right X2 X3).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hX
  have hL3 := (Real.le_log_iff_exp_le (by linarith : 0 < X)).2 hXe
  have hL : 0 < Real.log X := by linarith
  let Y := windowY X ε
  let P := Real.log X ^ B
  let V := H / Real.sqrt Y / P
  have hY : 1 ≤ Y := Real.one_le_rpow (by linarith) (by linarith)
  have hYX : Y ≤ X := by
    simpa only [Y, windowY, Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ X)
        (show 7 / 12 + ε / 2 ≤ 1 by linarith)
  have hHY : H ≤ Y := hhi.trans
    (div_le_self (by linarith) (Real.one_le_rpow (by linarith) hA.le))
  have hEnds : Y / 4 ≤ Y := by linarith
  let w (j n : ℕ) := ∑ d ∈ (n.divisors.filter
      (fun d : ℕ => ∀ p : ℕ, p.Prime → p ∣ d → (p : ℝ) < z)).filter
      (fun d : ℕ => (2 : ℝ) ^ j ≤ (d : ℝ) ∧ (d : ℝ) < 2 * 2 ^ j),
    ((ArithmeticFunction.moebius d : ℤ) : ℂ)
  have hmono {K : ℝ} (hK : K ≤ C) : K * H ^ 2 / Real.log X ^ (A + 2) ≤
      C * H ^ 2 / Real.log X ^ (A + 2) :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hK (sq_nonneg _)) (by positivity)
  have hblock (j : ℕ) : quadraticEnergy (squareWindow Y) H α (Y / 4) Y (w j) ≤
      C * H ^ 2 / Real.log X ^ (A + 2) := by
    by_cases hSmall : (2 : ℝ) ^ j ≤ P
    · exact (k1 X H hX1' hlo hHY α q a hcop hqlo hqhi hclose z hz j hSmall).trans
        (hmono (le_max_left _ _))
    · by_cases hMid : (2 : ℝ) ^ j ≤ V
      · exact (k2 X H hX2' hlo hHY α q a hcop hqlo hqhi hclose z hz j (lt_of_not_ge hSmall) hMid).trans
          (hmono ((le_max_left _ _).trans (le_max_right _ _)))
      · exact (k3 X H hX3' hlo hHY α q a hcop hqlo hqhi hclose z hz j (lt_of_not_ge hMid)).trans
          (hmono ((le_max_right _ _).trans (le_max_right _ _)))
  obtain ⟨J, hJ, hJL⟩ := cofactor_dyadic_count hXthree
  have hw (n : ℕ) (hn : n ∈ squareWindow Y) : roughWeight z n = ∑ j ∈ Finset.range J, w j n := by
    obtain ⟨_, hLo, hHi⟩ := Finset.mem_filter.mp hn
    have hn0 : 0 < n := by
      exact_mod_cast (show (0 : ℝ) < n from (by positivity : 0 < Real.sqrt Y / 2).trans_le hLo)
    have hnJ : n < 2 ^ J := by
      have hs := (Real.sqrt_le_self_iff.mpr (Or.inr hY)).trans hYX
      exact_mod_cast hHi.trans (hs.trans_lt hJ)
    rw [roughWeight_eq_moebius_sum z n hn0]
    refine dyadic_partition _ J _ fun d hd => ?_
    have hd' := (Finset.mem_filter.mp hd).1
    exact ⟨(Nat.pos_of_mem_divisors hd').ne', (Nat.divisor_le hd').trans_lt hnJ⟩
  let χ (n : ℕ) := fourier ((n ^ 2 : ℕ) : ℤ) (α : AddCircle (1 : ℝ))
  have hDy := dyadic_mean_square_le (squareWindow Y) J w χ H (Y / 4) Y
    (C * H ^ 2 / Real.log X ^ (A + 2)) hEnds (fun j _ => hblock j)
  refine (le_of_eq ?_).trans (hDy.trans ?_)
  · refine intervalIntegral.integral_congr fun t _ => ?_
    refine congrArg (fun s : ℂ => ‖s‖ ^ 2) (Finset.sum_congr rfl fun n hn => ?_)
    rw [hw n (Finset.mem_filter.mp hn).1]
  have h9 := pow_le_pow_left₀ (Nat.cast_nonneg (α := ℝ) J) hJL 2
  refine (mul_le_mul_of_nonneg_right h9 (by positivity)).trans_eq ?_
  rw [mul_pow, Real.rpow_add hL, Real.rpow_two]
  field_simp
  ring

/-- The first rough sum from the three divisor cases in the range of A2.3. -/
theorem leaf_first_sum_F2085_split (A : ℝ) (hA : 0 < A) :
    ∃ B0 : ℝ, 0 < B0 ∧ ∀ B : ℝ, B0 ≤ B →
      ∀ ε : ℝ, 0 < ε → ε ≤ 7 / 18 → ∀ η : ℝ, 0 < η →
      ∃ C X0 : ℝ, 0 < C ∧ 2 ≤ X0 ∧ ∀ X H : ℝ, X0 ≤ X →
        windowY X ε ^ (2 / 3 + η) ≤ H → H ≤ windowY X ε / Real.log X ^ A →
        ∀ α : ℝ, ∀ q : ℕ, ∀ a : ℤ, IsCoprime a (q : ℤ) →
        Real.log X ^ B < (q : ℝ) → (q : ℝ) ≤ H / Real.log X ^ B →
        |(q : ℝ) * α - a| < (H / Real.log X ^ B)⁻¹ →
        ∀ z : ℝ, z ≤ windowY X ε ^ (1 / 6 + η / 2) →
        (∫ t in windowY X ε / 4..windowY X ε,
          ‖∑ m ∈ (squareWindow (windowY X ε)).filter
              (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + H),
            roughWeight z m *
              fourier ((m ^ 2 : ℕ) : ℤ) (α : AddCircle (1 : ℝ))‖ ^ 2) ≤
            C * H ^ 2 / Real.log X ^ A := by
  have hA2 : 0 < A + 2 := by linarith
  obtain ⟨B1, hB1, h1⟩ := leaf_case1_F2085 (A + 2) hA2
  obtain ⟨B2, hB2, h2⟩ := leaf_case2_F2085 (A + 2) hA2
  obtain ⟨B3, hB3, h3⟩ := leaf_case3_F2085 (A + 2) hA2
  refine ⟨max B1 (max B2 B3), lt_max_of_lt_left hB1, ?_⟩
  intro B hB ε hε hε' η hη
  obtain ⟨C1, X1, hC1, hX1, k1⟩ := h1 B (le_trans (le_max_left _ _) hB) ε hε hε' η hη
  obtain ⟨C2, X2, hC2, hX2, k2⟩ :=
    h2 B (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hB) ε hε hε' η hη
  obtain ⟨C3, X3, hC3, hX3, k3⟩ :=
    h3 B (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hB) ε hε hε' η hη
  set Cm := max C1 (max C2 C3) with hCm
  have hCm0 : 0 < Cm := lt_max_of_lt_left hC1
  refine ⟨(2 + ε) ^ 2 * Cm, max 3 (max X1 (max X2 X3)), by positivity,
    le_trans (by norm_num) (le_max_left _ _), ?_⟩
  intro X H hX hlow hup0 α q a hcop hq1 hq2 hdio z hzY
  have hX3' : 3 ≤ X := le_trans (le_max_left _ _) hX
  have hXX1 : X1 ≤ X := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hX
  have hXX2 : X2 ≤ X :=
    le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _)) hX
  have hXX3 : X3 ≤ X :=
    le_trans (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_right _ _)) hX
  set L := Real.log X with hL
  have hL1 : 1 ≤ L := by
    rw [hL, Real.le_log_iff_exp_le (by linarith)]
    have := Real.exp_one_lt_d9
    linarith
  have hLpos : 0 < L := by linarith
  set Y := windowY X ε with hY
  have hYpos : 0 < Y := by rw [hY]; unfold windowY; positivity
  have hup : H ≤ Y := hup0.trans (div_le_self hYpos.le (Real.one_le_rpow hL1 hA.le))
  set N := ⌊Real.sqrt Y⌋₊ with hN
  set J := Nat.log 2 N + 1 with hJdef
  set w : ℕ → ℕ → ℂ := fun j n => ∑ d ∈ (n.divisors.filter
                (fun d : ℕ => ∀ p : ℕ, p.Prime → p ∣ d → (p : ℝ) < z)).filter
                (fun d : ℕ => (2 : ℝ) ^ j ≤ (d : ℝ) ∧ (d : ℝ) < 2 * 2 ^ j),
              ((ArithmeticFunction.moebius d : ℤ) : ℂ) with hw
  have hrough : ∀ n ∈ squareWindow Y, roughWeight z n = ∑ j ∈ Finset.range J, w j n := by
    intro n hn
    unfold squareWindow at hn
    rw [Finset.mem_filter, Finset.mem_range] at hn
    obtain ⟨hnN, hlo, -⟩ := hn
    have hsq : 0 < Real.sqrt Y := Real.sqrt_pos.mpr hYpos
    have hn0 : 0 < n := by
      have : (0:ℝ) < n := by linarith
      exact_mod_cast this
    rw [roughWeight_eq_moebius_sum_f1 z n hn0]
    apply Eq33RouteD.dyadic_partition
    intro d hd
    have hd' := (Finset.mem_filter.mp hd).1
    have hdn : d ∣ n := Nat.dvd_of_mem_divisors hd'
    refine ⟨?_, ?_⟩
    · rintro rfl
      exact hn0.ne' (Nat.eq_zero_of_zero_dvd hdn)
    · have h1 : d ≤ n := Nat.le_of_dvd hn0 hdn
      have h2 : N < 2 ^ (Nat.log 2 N + 1) := Nat.lt_pow_succ_log_self (by norm_num) N
      exact lt_of_le_of_lt (h1.trans (by omega)) h2
  have hint : (∫ t in (Y / 4)..Y,
          ‖∑ m ∈ (squareWindow Y).filter
              (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + H),
            roughWeight z m *
              fourier ((m ^ 2 : ℕ) : ℤ) (α : AddCircle (1 : ℝ))‖ ^ 2) =
      (∫ t in (Y / 4)..Y,
          ‖∑ m ∈ (squareWindow Y).filter
              (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + H),
            (∑ j ∈ Finset.range J, w j m) *
              fourier ((m ^ 2 : ℕ) : ℤ) (α : AddCircle (1 : ℝ))‖ ^ 2) := by
    apply intervalIntegral.integral_congr
    intro t _
    simp only []
    congr 2
    refine Finset.sum_congr rfl fun m hm => ?_
    rw [hrough m (Finset.mem_filter.mp hm).1]
  rw [hint]
  set K := Cm * H ^ 2 / L ^ (A + 2) with hK
  have hCK : ∀ Ci : ℝ, Ci ≤ Cm → Ci * H ^ 2 / L ^ (A + 2) ≤ K := fun Ci h => by
    rw [hK]; gcongr
  have hblk : ∀ j ∈ Finset.range J, (∫ t in (Y / 4)..Y,
          ‖∑ m ∈ (squareWindow Y).filter
              (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + H),
            w j m * fourier ((m ^ 2 : ℕ) : ℤ) (α : AddCircle (1 : ℝ))‖ ^ 2) ≤ K := by
    intro j _
    by_cases hc1 : (2:ℝ) ^ j ≤ L ^ B
    · exact (k1 X H hXX1 hlow hup α q a hcop hq1 hq2 hdio z hzY j hc1).trans
        (hCK _ (le_max_left _ _))
    · by_cases hc2 : (2:ℝ) ^ j ≤ H / Real.sqrt Y / L ^ B
      · exact (k2 X H hXX2 hlow hup α q a hcop hq1 hq2 hdio z hzY j
          (lt_of_not_ge hc1) hc2).trans
          (hCK _ (le_trans (le_max_left _ _) (le_max_right _ _)))
      · exact (k3 X H hXX3 hlow hup α q a hcop hq1 hq2 hdio z hzY j
          (lt_of_not_ge hc2)).trans
          (hCK _ (le_trans (le_max_right _ _) (le_max_right _ _)))
  have hmain := Eq33RouteD.dyadic_mean_square_le (squareWindow Y) J w
    (fun m => fourier ((m ^ 2 : ℕ) : ℤ) (α : AddCircle (1 : ℝ))) H (Y / 4) Y K
    (by linarith) hblk
  refine hmain.trans ?_
  have hJ : (J : ℝ) ≤ (2 + ε) * L := by
    have hk : (Nat.log 2 N : ℝ) ≤ (7 / 12 + ε / 2) * L := by
      rcases Nat.eq_zero_or_pos N with h0 | hNpos
      · rw [h0]; simp; positivity
      · have hpow : (2:ℝ) ^ (Nat.log 2 N) ≤ (N:ℝ) := by
          exact_mod_cast Nat.pow_log_le_self 2 hNpos.ne'
        have hNs : (N:ℝ) ≤ Real.sqrt Y := Nat.floor_le (Real.sqrt_nonneg _)
        have hlog1 : (Nat.log 2 N : ℝ) * Real.log 2 ≤ Real.log (Real.sqrt Y) := by
          rw [← Real.log_pow]
          exact Real.log_le_log (by positivity) (hpow.trans hNs)
        have hsqrtlog : Real.log (Real.sqrt Y) = (7 / 12 + ε / 2) * L / 2 := by
          rw [Real.log_sqrt hYpos.le, hY]
          unfold windowY
          rw [Real.log_rpow (by linarith)]
        have hl2 : (1 / 2 : ℝ) < Real.log 2 := by
          have := Real.log_two_gt_d9
          linarith
        have hk0 : (0:ℝ) ≤ (Nat.log 2 N : ℝ) := Nat.cast_nonneg _
        nlinarith [mul_le_mul_of_nonneg_left hl2.le hk0]
    rw [hJdef]
    push_cast
    nlinarith
  have hLA : 0 < L ^ A := Real.rpow_pos_of_pos hLpos A
  have hsplit : L ^ (A + 2) = L ^ A * L ^ 2 := by
    rw [Real.rpow_add hLpos, Real.rpow_two]
  rw [hK, hsplit]
  have hJ2 : (J:ℝ) ^ 2 ≤ ((2 + ε) * L) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hJ 2
  calc (J:ℝ) ^ 2 * (Cm * H ^ 2 / (L ^ A * L ^ 2))
      ≤ ((2 + ε) * L) ^ 2 * (Cm * H ^ 2 / (L ^ A * L ^ 2)) := by gcongr
    _ = (2 + ε) ^ 2 * Cm * H ^ 2 / L ^ A := by field_simp


end LeanLab.KumchevLiu2007.F2085

namespace LeanLab.KumchevLiu2007.BlockSplit628

/-- P0088 page 12 display 42 in Case 3. The relative cutoff is smaller
than the available first factor cap by a positive power of Y. -/
theorem lemma34_case_three_F2085_clean (A : ℝ) (hA : 0 < A) :
    type_of% (F2085.leaf_case3_F2085 A hA) := by
  exact F2085.leaf_case3_F2085 A hA

/-- P0088 page 7 hypothesis A2.3 and page 15 display 52. The first rough
sum follows from all three divisor cases in the relative range. -/
theorem lemma34_first_sum_F2085_clean (A : ℝ) (hA : 0 < A) :
    type_of% (F2085.leaf_first_sum_F2085 A hA) := by
  exact F2085.leaf_first_sum_F2085 A hA

end LeanLab.KumchevLiu2007.BlockSplit628
