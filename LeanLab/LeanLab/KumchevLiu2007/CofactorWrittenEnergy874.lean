/-
P0088 page 11 display 42 and page 15 display 52.
The two written cofactor estimates keep their declarations and proofs.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.KumchevLiu2007.TypeOneWeightedBlocks788
import LeanLab.KumchevLiu2007.RoughFirstWritten788
import LeanLab.KumchevLiu2007.CofactorClippedReductions788

namespace LeanLab.KumchevLiu2007.BlockSplit628

open Real Filter MeasureTheory Task556a Eq33RouteD
open scoped BigOperators Topology
attribute [local instance] Classical.propDecidable

/-- P0088 page 11 display 42. The two logarithmic margins suffice for all
three divisor cases of one prime block. -/
theorem cofactor_dyadic_energy_of_cutoff (A : ℝ) (hA : 0 < A) :
    ∃ B0 C : ℝ, 0 < B0 ∧ 0 < C ∧ ∀ B : ℝ, B0 ≤ B →
      ∀ X Y H z : ℝ, 3 ≤ X → 4 ≤ Real.log X → 1 ≤ Y → Y ≤ X →
        Real.sqrt Y * Real.log X ^ ((A + 2) + 15) ≤ H → H ≤ X → 1 ≤ z →
        Real.log X ^ B * z ≤ H / (Real.sqrt Y * Real.log X ^ B) →
        ∀ α : ℝ, ∀ q : ℕ, ∀ a : ℤ, IsCoprime a (q : ℤ) →
          Real.log X ^ B < (q : ℝ) → (q : ℝ) ≤ H / Real.log X ^ B →
          |(q : ℝ) * α - a| < (H / Real.log X ^ B)⁻¹ →
          ∀ M : ℝ, ∀ j : ℕ,
            cofactorEnergy Y H α (Y / 4) Y
              (cofactorMoebiusWeight z (Y ^ (1 / 4 : ℝ) * (Real.log X ^ B) ^ (-2 : ℤ)) M ((2 : ℝ) ^ j)) ≤
              C * H ^ 2 / Real.log X ^ A := by
  obtain ⟨BI, KI, hBI, hKI, hwinI⟩ := type_one_weighted_square_blocks_at_margin (A + 2) (by linarith)
  obtain ⟨BII, KII, hBII, hKII, hwinII⟩ := type_two_square_window_both 2 (A + 10) (by linarith)
  let B0 : ℝ := max BI (max BII 1)
  have hB01 : 1 ≤ B0 := (le_max_right _ _).trans (le_max_right _ _)
  let K1 : ℝ := KI
  let K2 : ℝ := KII
  let K3 : ℝ := (9 * 5 ^ (8 : ℕ)) * K2
  let C : ℝ := max (9 * K1) (max K2 K3)
  have hC : 0 < C := (by dsimp [K1]; positivity : 0 < 9 * K1).trans_le (le_max_left _ _)
  refine ⟨2 * B0, C, by linarith, hC, ?_⟩
  intro B hB X Y H z hX3 hL4 hY1 hYX hHmargin hHX hz1 hPz α q a hcop hqP hqQ hclose M j
  have hb : B0 ≤ B / 2 := by linarith
  have hbI : BI ≤ B := ((le_max_left _ _).trans hb).trans (by linarith)
  have hbII : BII ≤ B / 2 := ((le_max_left _ _).trans (le_max_right _ _)).trans hb
  let P : ℝ := Real.log X ^ B
  let P' : ℝ := Real.log X ^ (B / 2)
  let Z : ℝ := Y ^ (1 / 4 : ℝ) * P ^ (-2 : ℤ)
  let U : ℝ := 2 * Y ^ (1 / 4 : ℝ) / P
  let V : ℝ := H / (Real.sqrt Y * P)
  let EI : ℝ := K1 * H ^ 2 / Real.log X ^ (A + 2)
  let EII : ℝ := K2 * H ^ 2 / Real.log X ^ (A + 10)
  have hL : 0 < Real.log X := by linarith
  have hL1 : 1 ≤ Real.log X := by linarith
  have hP'4 : 4 ≤ P' := by
    refine hL4.trans ?_
    rw [← Real.rpow_one (Real.log X)]
    exact Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
  have hP'0 : 0 < P' := by linarith
  have hP0 : 0 < P := Real.rpow_pos_of_pos hL _
  have hPmargin : 4 * P' ≤ P := by
    have hP2 : P' ^ 2 = P := by
      dsimp [P', P]
      rw [← Real.rpow_two, ← Real.rpow_mul hL.le, show (B / 2) * 2 = B by ring]
    rw [← hP2, pow_two]
    exact mul_le_mul_of_nonneg_right hP'4 hP'0.le
  have hPP' : P' ≤ P := by linarith
  have hY0 : 0 < Y := zero_lt_one.trans_le hY1
  have hab : Y / 4 ≤ Y := by linarith
  have hH : 0 ≤ H := (by positivity : 0 ≤ Real.sqrt Y * Real.log X ^ (A + 2 + 15)).trans hHmargin
  have hZ0 : 0 ≤ Z := by dsimp [Z]; positivity
  have hs : 0 < Real.sqrt Y := Real.sqrt_pos.2 hY0
  have hV1 : 1 < V := by
    have hp : 2 ≤ P := by linarith
    have hh : 2 * 1 ≤ P * z := mul_le_mul hp hz1 zero_le_one hP0.le
    linarith
  have hq0 : 0 < q := by exact_mod_cast hP0.trans hqP
  have happ := display41_of_minor hq0 hqQ hclose
  have hEI : 0 ≤ EI := by dsimp [EI, K1]; positivity
  have hEII : 0 ≤ EII := by dsimp [EII, K2]; positivity
  have hTypeI (R : ℝ) (hR : 1 ≤ R) (hRU : R ≤ U) (c : ℕ → ℂ)
      (hc : ∀ n : ℕ, ‖c n‖ ≤ (n.divisors.card : ℝ)) :
      cofactorEnergy Y H α (Y / 4) Y
        (fun n => ∑ m ∈ n.divisors.filter (fun m : ℕ => R ≤ (m : ℝ) ∧ (m : ℝ) < 2 * R), c m) ≤ EI := by
    exact hwinI B hbI X Y H hL4 hY1 hYX hHmargin hHX α q a hcop hqP hqQ hclose R hR
      ((le_div_iff₀ hP0).1 hRU) c (fun n _ => hc n)
  have hTypeII (R : ℝ) (hRP : P' ≤ R) (hRV : R ≤ V) (c d : ℕ → ℂ)
      (hc : ∀ n : ℕ, ‖c n‖ ≤ (n.divisors.card : ℝ) ^ 2)
      (hd : ∀ n : ℕ, ‖d n‖ ≤ (n.divisors.card : ℝ) ^ 2) :
      cofactorEnergy Y H α (Y / 4) Y
        (fun n => ∑ m ∈ n.divisors.filter (fun m : ℕ => R ≤ (m : ℝ) ∧ (m : ℝ) < 2 * R),
          c m * d (n / m)) ≤ EII := by
    have hr : R ≤ H / Real.sqrt Y / P' := by
      rw [div_div]
      exact hRV.trans (div_le_div_of_nonneg_left hH (mul_pos hs hP'0)
        (mul_le_mul_of_nonneg_left hPP' hs.le))
    exact hwinII (B / 2) hbII X Y H α R (by
        have hp := (Real.le_log_iff_exp_le (by linarith : 0 < X)).1 hL4
        linarith [Real.add_one_le_exp (4 : ℝ)]) (by linarith)
      hY1 hYX hH hHX q a hcop (hPP'.trans hqP.le)
      (hqQ.trans (div_le_div_of_nonneg_left hH hP'0 hPP')) happ.le hRP hr c d
      (fun n _ => hc n) (fun n _ => hd n)
  have hcase1 (j : ℕ) (hj : (2 : ℝ) ^ j ≤ P) :
      cofactorEnergy Y H α (Y / 4) Y (cofactorMoebiusWeight z Z M ((2 : ℝ) ^ j)) ≤
        (9 * K1) * H ^ 2 / Real.log X ^ A := by
    have hU : Z * (2 * (2 : ℝ) ^ j) ≤ U := by
      calc
        _ ≤ Z * (2 * P) := mul_le_mul_of_nonneg_left (by linarith) hZ0
        _ = U := by
          dsimp [Z, U]
          rw [zpow_neg, zpow_ofNat]
          field_simp
    have he := cofactor_small_divisor_clipped Y H α z Z M U (9 * Real.log X ^ 2 * EI) j hY0 hU
      (fun c hc hcs => cofactor_typeI_clipped_start c hX3 hYX hab hEI
        (fun n hn => (hcs n hn).2) (fun R hR hr => hTypeI R hR hr c hc))
    refine he.trans_eq ?_
    dsimp [EI]
    rw [Real.rpow_add hL, Real.rpow_two]
    have hn := (Real.rpow_pos_of_pos hL A).ne'
    field_simp
  have htau (c : ℕ → ℂ) (hc : ∀ n : ℕ, ‖c n‖ ≤ (n.divisors.card : ℝ)) (n : ℕ) :
      ‖c n‖ ≤ (n.divisors.card : ℝ) ^ 2 := by
    by_cases hn : n = 0
    · simpa [hn] using hc n
    · have h1 : (1 : ℝ) ≤ n.divisors.card := by
        exact_mod_cast Finset.card_pos.mpr (Nat.nonempty_divisors.mpr hn)
      exact (hc n).trans (by nlinarith)
  have hcase2 (j : ℕ) (hjP : P < (2 : ℝ) ^ j) (hjV : (2 : ℝ) ^ j ≤ V) :
      cofactorEnergy Y H α (Y / 4) Y (cofactorMoebiusWeight z Z M ((2 : ℝ) ^ j)) ≤
        K2 * H ^ 2 / Real.log X ^ A := by
    refine (cofactor_middle_divisor_clipped Y H α z Z M EII j hY0 ?_).trans ?_
    · intro c d hc hcs hd
      refine Eq.trans_le ?_ (hTypeII _ (hPP'.trans hjP.le) hjV c d (htau c hc) (htau d hd))
      congr 1
      funext n
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun m _ => ?_
      by_cases hh : (2 : ℝ) ^ j ≤ (m : ℝ) ∧ (m : ℝ) < 2 * 2 ^ j
      · simp [hh]
      · have h0 : c m = 0 := by by_contra h; exact hh (hcs m h)
        simp [hh, h0]
    · exact div_le_div_of_nonneg_left (by positivity) (Real.rpow_pos_of_pos hL _)
        (Real.rpow_le_rpow_of_exponent_le hL1 (by linarith))
  have hcase3 (D : ℝ) (hD : V ≤ D) :
      cofactorEnergy Y H α (Y / 4) Y (cofactorMoebiusWeight z Z M D) ≤
        K3 * H ^ 2 / Real.log X ^ A := by
    have hc := cofactor_large_divisor_clipped (H := H) (α := α) (Z := Z) (M := M) hX3 hY1 hab hYX
      (zero_lt_one.trans_le hz1)
      hV1 hD hPz (show 2 * P' ≤ P by linarith) hEII
    refine (hc ?_).trans_eq ?_
    · intro R hRP hRV c d hc0 hc hd
      have hc' (n : ℕ) : ‖c n‖ ≤ (n.divisors.card : ℝ) ^ 2 := by
        by_cases hn : n = 0
        · simp [hn, hc0]
        · have hn1 : (1 : ℝ) ≤ n.divisors.card := by
            exact_mod_cast Finset.card_pos.mpr (Nat.nonempty_divisors.mpr hn)
          exact (hc n).trans (by nlinarith)
      exact hTypeII R hRP.le hRV c d hc' hd
    · dsimp [EII, K3]
      rw [show A + 10 = A + (↑(10 : ℕ) : ℝ) by norm_num,
        Real.rpow_add hL, Real.rpow_natCast]
      have hn := (Real.rpow_pos_of_pos hL A).ne'
      field_simp
  have hfactor : 0 ≤ H ^ 2 / Real.log X ^ A := by positivity
  have hmono {c : ℝ} (hc : c ≤ C) :
      c * H ^ 2 / Real.log X ^ A ≤ C * H ^ 2 / Real.log X ^ A := by
    simpa only [mul_div_assoc] using mul_le_mul_of_nonneg_right hc hfactor
  by_cases hjP : (2 : ℝ) ^ j ≤ P
  · exact (hcase1 j hjP).trans (hmono (le_max_left _ _))
  · by_cases hjV : (2 : ℝ) ^ j ≤ V
    · exact (hcase2 j (lt_of_not_ge hjP) hjV).trans
        (hmono ((le_max_left _ _).trans (le_max_right _ _)))
    · exact (hcase3 _ (le_of_lt (lt_of_not_ge hjV))).trans
        (hmono ((le_max_right _ _).trans (le_max_right _ _)))

/-- P0088 page 11 display 42 and page 15 display 52. Each dyadic divisor
block in a dyadic prime sum has the required clipped mean square. -/
theorem cofactor_dyadic_written_energy (A : ℝ) (hA : 0 < A) :
    ∃ B0 : ℝ, 0 < B0 ∧ ∀ B : ℝ, B0 ≤ B → ∀ ε : ℝ, 0 < ε →
      ∃ C X0 : ℝ, 0 < C ∧ 3 ≤ X0 ∧ ∀ X H : ℝ,
        X0 ≤ X → X ^ (7 / 18 + ε) ≤ H → H ≤ X ^ (1 - ε) →
        ∀ α : ℝ, ∀ q : ℕ, ∀ a : ℤ, IsCoprime a (q : ℤ) →
        Real.log X ^ B < (q : ℝ) → (q : ℝ) ≤ H / Real.log X ^ B →
        |(q : ℝ) * α - a| < (H / Real.log X ^ B)⁻¹ →
        ∀ M : ℝ, 1 ≤ M → ∀ j : ℕ,
          let Y := windowY X ε
          let z : ℝ := Y ^ (1 / 6 + ε / 2)
          let Z : ℝ := Y ^ (1 / 4 : ℝ) * (Real.log X ^ B) ^ (-2 : ℤ)
          cofactorEnergy Y H α (Y / 4) Y (cofactorMoebiusWeight z Z M ((2 : ℝ) ^ j)) ≤
            C * H ^ 2 / Real.log X ^ A := by
  obtain ⟨B0, C, hB0, hC, h⟩ := cofactor_dyadic_energy_of_cutoff A hA
  refine ⟨B0, hB0, fun B hB ε hε => ?_⟩
  obtain ⟨T, hT⟩ := eventually_atTop.mp
    (Eq33RouteC.log_rpow_le_eventually (2 * B) (ε / 4) 1 (by linarith) zero_lt_one)
  obtain ⟨S, hS⟩ := eventually_atTop.mp
    (Eq33RouteC.log_rpow_le_eventually (A + 2 + 15) (7 / 72) 1 (by norm_num) zero_lt_one)
  have h3exp : (3 : ℝ) ≤ Real.exp 4 := by linarith [Real.add_one_le_exp (4 : ℝ)]
  refine ⟨C, max T (max S (Real.exp 4)), hC,
    h3exp.trans ((le_max_right _ _).trans (le_max_right _ _)), ?_⟩
  intro X H hX hlo hhi α q a hcop hqP hqQ hclose M _ j
  have hXT := (le_max_left T _).trans hX
  have hXS := ((le_max_left S _).trans (le_max_right T _)).trans hX
  have hXe := ((le_max_right S (Real.exp 4)).trans (le_max_right T _)).trans hX
  have hX3 : 3 ≤ X := h3exp.trans hXe
  have hX0 : 0 < X := by linarith
  have hX1 : 1 < X := by linarith
  have hεhi := written_range_epsilon_le hX1 hlo hhi
  let Y := windowY X ε
  let z : ℝ := Y ^ (1 / 6 + ε / 2)
  let P : ℝ := Real.log X ^ B
  let V : ℝ := H / (Real.sqrt Y * P)
  have hL : 0 < Real.log X := Real.log_pos hX1
  have hL4 : 4 ≤ Real.log X := (Real.le_log_iff_exp_le hX0).2 hXe
  have hP0 : 0 < P := Real.rpow_pos_of_pos hL _
  have hY1 : 1 ≤ Y := Real.one_le_rpow hX1.le (by linarith)
  have hY0 : 0 < Y := zero_lt_one.trans_le hY1
  have hYX : Y ≤ X := by
    simpa only [Y, windowY, Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le hX1.le (show 7 / 12 + ε / 2 ≤ 1 by linarith)
  have hHX : H ≤ X := by
    refine hhi.trans ?_
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le hX1.le (show 1 - ε ≤ 1 by linarith)
  have hz1 : 1 ≤ z := Real.one_le_rpow hY1 (by linarith)
  have hs : 0 < Real.sqrt Y := Real.sqrt_pos.2 hY0
  have hHmargin : Real.sqrt Y * Real.log X ^ (A + 2 + 15) ≤ H := by
    have hLog : Real.log X ^ (A + 2 + 15) ≤ X ^ (7 / 72 : ℝ) := by
      simpa only [one_mul] using hS X hXS
    calc
      _ ≤ Real.sqrt Y * X ^ (7 / 72 : ℝ) := mul_le_mul_of_nonneg_left hLog (Real.sqrt_nonneg _)
      _ = X ^ ((7 / 12 + ε / 2) * (1 / 2) + 7 / 72) := by
        rw [Real.rpow_add hX0, Real.sqrt_eq_rpow]
        simp only [Y, windowY, Real.rpow_mul hX0.le]
      _ ≤ H := (Real.rpow_le_rpow_of_exponent_le hX1.le (by linarith)).trans hlo
  have hPz : P * z ≤ V := by
    have hLog : Real.log X ^ (2 * B) ≤ X ^ (ε / 4) := by
      simpa only [one_mul] using hT X hXT
    have hP2 : P ^ 2 ≤ X ^ (ε / 4) := by
      dsimp only [P]
      rw [← Real.rpow_mul_natCast hL.le]
      simpa [mul_comm] using hLog
    have hcut := lemma34_cutoff_margin hX1 hε hlo hhi
    apply (le_div_iff₀ (mul_pos hs hP0)).2
    calc
      _ = z * Real.sqrt Y * P ^ 2 := by ring
      _ ≤ z * Real.sqrt Y * X ^ (ε / 4) :=
        mul_le_mul_of_nonneg_left hP2 (by positivity)
      _ ≤ H := by simpa [z, Y, Real.sqrt_eq_rpow] using hcut
  exact h B hB X Y H z hX3 hL4 hY1 hYX hHmargin hHX hz1 hPz α q a hcop hqP hqQ hclose M j

end LeanLab.KumchevLiu2007.BlockSplit628
