/-
P0088 page 11 Lemma 3.4 and page 15 display 52.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.KumchevLiu2007.CaseThreeClipped788
import LeanLab.KumchevLiu2007.Eq33RouteC
import LeanLab.KumchevLiu2007.SPLIT_lemma34_first_sum

namespace LeanLab.KumchevLiu2007.BlockSplit628

open Filter MeasureTheory Task556a Eq33RouteD
open scoped BigOperators Topology
attribute [local instance] Classical.propDecidable

/-- P0088 page 11 Lemma 3.4 for the unit first factor on the two clipped
halves used after display 52. All three dyadic cases retain the exact square
root window even when H exceeds the local integration base. -/
theorem rough_first_written_halves (A : ℝ) (hA : 0 < A) :
    (type_of% (leaf_large_cutoff_left_half A hA)) ∧
    (type_of% (leaf_large_cutoff_right_half A hA)) := by
  let A' := A + 2
  let BI : ℝ := 2 * A' + (2 ^ (2 * 5) : ℕ) + 1
  let CI : ℝ := 54 + 8 * Real.sqrt (240 * (2 : ℝ) ^ (2 ^ (2 * 5) : ℕ))
  obtain ⟨BII, CII, hBII, hCII, hTypeII⟩ := type_two_written_window 1 (A' + 20) (by dsimp [A']; positivity)
  let C := max CI CII
  have hC : 0 < C := hCII.trans_le (le_max_right _ _)
  have hB0 : 0 < max BI BII := hBII.trans_le (le_max_right _ _)
  have uniform (B : ℝ) (hB : max BI BII ≤ B) (ε : ℝ) (hε : 0 < ε) :
      ∃ X0 : ℝ, 2 ≤ X0 ∧ ∀ X H : ℝ, X0 ≤ X →
        X ^ (7 / 18 + ε) ≤ H → H ≤ X ^ (1 - ε) →
        ∀ α : ℝ, ∀ q : ℕ, ∀ a : ℤ, IsCoprime a (q : ℤ) →
        Real.log X ^ B < (q : ℝ) → (q : ℝ) ≤ H / Real.log X ^ B →
        |(q : ℝ) * α - a| < (H / Real.log X ^ B)⁻¹ →
        ∀ x z : ℝ, windowY X ε / 4 ≤ x → x ≤ windowY X ε / 2 →
        2 < z → z ≤ windowY X ε ^ (1 / 6 + ε / 2) →
        quadraticEnergy (squareWindow (windowY X ε)) H α x (2 * x) (roughWeight z) ≤
          9 * C * H ^ 2 / Real.log X ^ A := by
    have hBpos := hB0.trans_le hB
    have hB1 := (le_max_left BI BII).trans hB
    have hB2 := (le_max_right BI BII).trans hB
    obtain ⟨T, hT⟩ := eventually_atTop.mp
      (Eq33RouteC.log_rpow_le_eventually (A' + 3) (7 / 72) 1 (by norm_num) zero_lt_one)
    obtain ⟨U, hU⟩ := eventually_atTop.mp
      (Eq33RouteC.log_rpow_le_eventually (2 * B) (7 / 48) (1 / 4) (by norm_num) (by norm_num))
    obtain ⟨X1, hX1, hRed⟩ := case_three_clipped_dyadic B ε hBpos hε
    refine ⟨max (max T U) (max X1 (Real.exp 3)), hX1.trans ((le_max_left _ _).trans (le_max_right _ _)), ?_⟩
    intro X H hX hHlo hHhi α q a hcop hqlo hqhi hdir x z hxlo hxhi hz2 hz
    have hXT := ((le_max_left T U).trans (le_max_left _ _)).trans hX
    have hXU := ((le_max_right T U).trans (le_max_left _ _)).trans hX
    have hX' := ((le_max_left X1 _).trans (le_max_right _ _)).trans hX
    have hXe := ((le_max_right X1 (Real.exp 3)).trans (le_max_right _ _)).trans hX
    have hX3 : 3 ≤ X := (by linarith [Real.add_one_le_exp (3 : ℝ)] : (3 : ℝ) ≤ Real.exp 3).trans hXe
    have hX0 : 0 < X := by linarith
    have hLX : 3 ≤ Real.log X := (Real.le_log_iff_exp_le hX0).2 hXe
    have hL1 : 1 ≤ Real.log X := by linarith
    have hL0 : 0 < Real.log X := by linarith
    let Y := windowY X ε
    let P := Real.log X ^ B
    let V := H / Real.sqrt x / P
    have hY : 1 ≤ Y := Real.one_le_rpow (by linarith) (by linarith)
    have hεhi := written_range_epsilon_le (by linarith [hX3]) hHlo hHhi
    have hYX : Y ≤ X := by
      simpa only [Y, windowY, Real.rpow_one] using
        Real.rpow_le_rpow_of_exponent_le (by linarith : (1 : ℝ) ≤ X)
          (show 7 / 12 + ε / 2 ≤ 1 by linarith)
    have hHX : H ≤ X := by
      refine hHhi.trans ?_
      simpa only [Real.rpow_one] using
        Real.rpow_le_rpow_of_exponent_le (by linarith : (1 : ℝ) ≤ X) (show 1 - ε ≤ 1 by linarith)
    have hx : 0 < x := by linarith
    have hP : 0 < P := Real.rpow_pos_of_pos hL0 _
    have hHmargin : Real.sqrt Y * Real.log X ^ (A' + 3) ≤ H := by
      have hsY : Real.sqrt Y = X ^ (7 / 24 + ε / 4) := by
        dsimp only [Y, windowY]
        rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hX0.le]
        congr 1
        ring
      have hLog : Real.log X ^ (A' + 3) ≤ X ^ (7 / 72 : ℝ) := by
        simpa only [one_mul] using hT X hXT
      calc
        _ ≤ Real.sqrt Y * X ^ (7 / 72 : ℝ) :=
          mul_le_mul_of_nonneg_left hLog (Real.sqrt_nonneg _)
        _ = X ^ (7 / 24 + ε / 4 + 7 / 72) := by
          rw [hsY, Real.rpow_add hX0 (7 / 24 + ε / 4) (7 / 72)]
        _ ≤ H := (Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)).trans hHlo
    have hPcap : P * P ≤ x ^ (1 / 4 : ℝ) := by
      have hQuarter : (1 / 4 : ℝ) ≤ (1 / 4 : ℝ) ^ (1 / 4 : ℝ) := by
        calc
          _ = (1 / 4 : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
          _ ≤ _ := Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by norm_num)
      calc
        _ = Real.log X ^ (2 * B) := by
          rw [show (2 : ℝ) * B = B + B by ring, Real.rpow_add hL0]
        _ ≤ 1 / 4 * X ^ (7 / 48 : ℝ) := hU X hXU
        _ ≤ (1 / 4 : ℝ) ^ (1 / 4 : ℝ) * Y ^ (1 / 4 : ℝ) := by
          refine mul_le_mul hQuarter ?_ (by positivity) (by positivity)
          rw [show Y = X ^ (7 / 12 + ε / 2) from rfl, ← Real.rpow_mul hX0.le]
          exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
        _ = (Y / 4) ^ (1 / 4 : ℝ) := by
          rw [show Y / 4 = (1 / 4 : ℝ) * Y by ring,
            Real.mul_rpow (show 0 ≤ (1 / 4 : ℝ) by norm_num) (show 0 ≤ Y by linarith)]
        _ ≤ _ := Real.rpow_le_rpow (by linarith) hxlo (by norm_num)
    have hq : 0 < q := by exact_mod_cast hP.trans hqlo
    let μ (n : ℕ) : ℂ := if ∀ p : ℕ, p.Prime → p ∣ n → (p : ℝ) < z
      then ((ArithmeticFunction.moebius n : ℤ) : ℂ) else 0
    have hμ (n : ℕ) : ‖μ n‖ ≤ 1 := norm_block_coeff_le z n
    let W (j n : ℕ) := ∑ d ∈ (n.divisors.filter
        (fun d : ℕ => ∀ p : ℕ, p.Prime → p ∣ d → (p : ℝ) < z)).filter
        (fun d : ℕ => (2 : ℝ) ^ j ≤ (d : ℝ) ∧ (d : ℝ) < 2 * 2 ^ j),
      ((ArithmeticFunction.moebius d : ℤ) : ℂ)
    let E (f : ℕ → ℂ) := quadraticEnergy (squareWindow Y) H α x (2 * x) f
    let K := C * H ^ 2 / Real.log X ^ A'
    have hCbound (c : ℝ) (hc : c ≤ C) : c * H ^ 2 / Real.log X ^ A' ≤ K :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hc (sq_nonneg _)) (by positivity)
    have hScale : Real.log X ^ (20 : ℕ) * (CII * H ^ 2 / Real.log X ^ (A' + 20)) =
        CII * H ^ 2 / Real.log X ^ A' := by
      rw [Real.rpow_add hL0, show (20 : ℝ) = ((20 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      field_simp
    have hτ (n : ℕ) (hn : n ≠ 0) : (1 : ℝ) ≤ (n.divisors.card : ℝ) ^ (1 : ℕ) := by
      rw [pow_one]
      exact_mod_cast (show 1 ≤ n.divisors.card from
        Finset.card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr hn⟩)
    have hII (M : ℝ) (hM : P ≤ M) (hMV : M ≤ V) (w v : ℕ → ℂ)
        (hw : ∀ n, n ≠ 0 → ‖w n‖ ≤ (n.divisors.card : ℝ) ^ (1 : ℕ))
        (hv : ∀ n, n ≠ 0 → ‖v n‖ ≤ (n.divisors.card : ℝ) ^ (1 : ℕ)) :
        E (fun n => ∑ m ∈ n.divisors.filter (fun m : ℕ => M ≤ (m : ℝ) ∧ (m : ℝ) < 2 * M),
          w m * v (n / m)) ≤ CII * H ^ 2 / Real.log X ^ (A' + 20) :=
      hTypeII B hB2 ε hε X H hXe hHlo hHhi α q a hcop hqlo hqhi hdir x M hxlo (by linarith)
        hM hMV w v hw hv
    have hBlocks (j : ℕ) : E (W j) ≤ K := by
      let D : ℝ := 2 ^ j
      have hD1 : 1 ≤ D := one_le_pow₀ (by norm_num)
      by_cases hs : D ≤ P
      · have hDcap : D ≤ x ^ (1 / 4 : ℝ) / P :=
          (le_div_iff₀ hP).2 ((mul_le_mul_of_nonneg_right hs hP.le).trans hPcap)
        have hI := type_one_square_window_energy A' B X Y x H α D q a (by dsimp [A']; positivity)
          hB1 (by linarith) hY hYX hxlo hHmargin hHX hD1 hDcap hcop hqlo.le hqhi
          (display41_of_minor hq hqhi hdir).le μ hμ
        change E (cofactorTypeIWeight D μ) ≤ CI * H ^ 2 / Real.log X ^ A' at hI
        have hwEq : W j = cofactorTypeIWeight D μ := funext (block_weight_eq z j)
        rw [hwEq]
        exact hI.trans (hCbound CI (le_max_left _ _))
      by_cases hm : D ≤ V
      · have he (n : ℕ) : W j n = ∑ m ∈ n.divisors.filter
            (fun m : ℕ => D ≤ (m : ℝ) ∧ (m : ℝ) < 2 * D), μ m * (1 : ℂ) := by
          simpa only [mul_one] using block_weight_eq z j n
        rw [funext he]
        have ht := hII D (le_of_not_ge hs) hm μ (fun _ => 1)
          (fun n hn => (hμ n).trans (hτ n hn)) (fun n hn => by simpa using hτ n hn)
        have hPow : 1 ≤ Real.log X ^ (20 : ℕ) := one_le_pow₀ hL1
        exact ht.trans ((le_mul_of_one_le_left (by positivity) hPow).trans
          (hScale.le.trans (hCbound CII (le_max_right _ _))))
      · obtain ⟨w, v, hw, hv, M, hM, hMV, hE⟩ := hRed X H hX' hHlo hHhi α x z hxlo hxhi
          hz2 hz j (lt_of_not_ge hm)
        have hb := hII M hM hMV w v (fun n hn => (hw n).trans (hτ n hn))
          (fun n _ => by simpa only [pow_one] using hv n)
        exact hE.trans ((mul_le_mul_of_nonneg_left hb (by positivity)).trans
          (hScale.le.trans (hCbound CII (le_max_right _ _))))
    obtain ⟨J, hJX, hJL⟩ := dyadic_count hX3
    have hCoeff (n : ℕ) (hn : n ∈ squareWindow Y) :
        roughWeight z n = ∑ j ∈ Finset.range J, W j n := by
      obtain ⟨hn', hlo, _⟩ := Finset.mem_filter.mp hn
      have hn0 : 0 < n := by
        have hh : (0 : ℝ) < n := (half_pos (Real.sqrt_pos.mpr (by linarith))).trans_le hlo
        exact_mod_cast hh
      have hnN := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn')
      have hnX : (n : ℝ) ≤ X :=
        (Nat.cast_le.mpr hnN).trans ((Nat.floor_le (Real.sqrt_nonneg _)).trans
          ((Real.sqrt_le_self_iff.mpr (Or.inr hY)).trans hYX))
      have hnJ : n < 2 ^ J := by exact_mod_cast hnX.trans_lt hJX
      rw [roughWeight_eq_moebius_sum z n hn0]
      apply dyadic_partition
      intro d hd
      have hd' := (Finset.mem_filter.mp hd).1
      exact ⟨(Nat.pos_of_mem_divisors hd').ne', (Nat.divisor_le hd').trans_lt hnJ⟩
    let χ (n : ℕ) := fourier ((n ^ 2 : ℕ) : ℤ) (α : AddCircle (1 : ℝ))
    have hEq : E (roughWeight z) = E (fun n => ∑ j ∈ Finset.range J, W j n) := by
      unfold E quadraticEnergy
      refine intervalIntegral.integral_congr fun t _ => ?_
      refine congrArg (fun S : ℂ => ‖S‖ ^ 2) (Finset.sum_congr rfl fun n hn => ?_)
      rw [hCoeff n (Finset.mem_filter.mp hn).1]
    have hJ2 : (J : ℝ) ^ 2 ≤ 9 * Real.log X ^ 2 := by
      nlinarith [pow_le_pow_left₀ (Nat.cast_nonneg J) hJL 2]
    change E (roughWeight z) ≤ _
    rw [hEq]
    refine (dyadic_mean_square_le (squareWindow Y) J W χ H x (2 * x) K (by linarith)
      (fun j _ => hBlocks j)).trans ?_
    refine (mul_le_mul_of_nonneg_right hJ2 (show 0 ≤ K from by dsimp [K]; positivity)).trans_eq ?_
    dsimp only [K, A']
    rw [Real.rpow_add hL0, Real.rpow_two]
    field_simp
  refine ⟨⟨max BI BII, hB0, ?_⟩, ⟨max BI BII, hB0, ?_⟩⟩
  · intro B hB ε hε
    obtain ⟨X0, hX0, h⟩ := uniform B hB ε hε
    refine ⟨9 * C, X0, by positivity, hX0, ?_⟩
    intro X H hX hHlo hHhi α q a hcop hqlo hqhi hdir z hz2 hz
    have hY : 0 ≤ windowY X ε := Real.rpow_nonneg (by linarith [hX0.trans hX]) _
    simpa only [quadraticEnergy, show 2 * (windowY X ε / 4) = windowY X ε / 2 by ring] using
      h X H hX hHlo hHhi α q a hcop hqlo hqhi hdir (windowY X ε / 4) z le_rfl (by linarith) hz2 hz
  · intro B hB ε hε
    obtain ⟨X0, hX0, h⟩ := uniform B hB ε hε
    refine ⟨9 * C, X0, by positivity, hX0, ?_⟩
    intro X H hX hHlo hHhi α q a hcop hqlo hqhi hdir z hz2 hz
    have hY : 0 ≤ windowY X ε := Real.rpow_nonneg (by linarith [hX0.trans hX]) _
    simpa only [quadraticEnergy, show 2 * (windowY X ε / 2) = windowY X ε by ring] using
      h X H hX hHlo hHhi α q a hcop hqlo hqhi hdir (windowY X ε / 2) z (by linarith) le_rfl hz2 hz

end LeanLab.KumchevLiu2007.BlockSplit628

namespace LeanLab.KumchevLiu2007.Eq33RouteD

open Real Complex Filter MeasureTheory LeanLab.KumchevLiu2007 Task556a BlockSplit628
open scoped BigOperators Topology
attribute [local instance] Classical.propDecidable

/-- P0088 page 15. The written-range mean square for the first sum of display 52. -/
theorem lemma34_first_sum (A : ℝ) (hA : 0 < A) :
    ∃ B0 : ℝ, 0 < B0 ∧ ∀ B : ℝ, B0 ≤ B → ∀ ε : ℝ, 0 < ε →
      ∃ C X0 : ℝ, 0 < C ∧ 2 ≤ X0 ∧ ∀ X H : ℝ,
        X0 ≤ X → X ^ (7 / 18 + ε) ≤ H → H ≤ X ^ (1 - ε) →
        ∀ α : ℝ, ∀ q : ℕ, ∀ a : ℤ, IsCoprime a (q : ℤ) →
        Real.log X ^ B < (q : ℝ) → (q : ℝ) ≤ H / Real.log X ^ B →
        |(q : ℝ) * α - a| < (H / Real.log X ^ B)⁻¹ →
        ∀ z : ℝ, z ≤ windowY X ε ^ (1 / 6 + ε / 2) →
        (∫ t in windowY X ε / 4..windowY X ε,
          ‖∑ m ∈ (squareWindow (windowY X ε)).filter
              (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + H),
            roughWeight z m *
              fourier ((m ^ 2 : ℕ) : ℤ) (α : AddCircle (1 : ℝ))‖ ^ 2) ≤
            C * H ^ 2 / Real.log X ^ A := by
  obtain ⟨B1, hB1, h1⟩ := leaf_small_cutoff_left_half A hA
  obtain ⟨B2, hB2, h2⟩ := leaf_small_cutoff_right_half A hA
  obtain ⟨B3, hB3, h3⟩ := (rough_first_written_halves A hA).1
  obtain ⟨B4, hB4, h4⟩ := (rough_first_written_halves A hA).2
  refine ⟨max B1 (max B2 (max B3 B4)), lt_of_lt_of_le hB1 (le_max_left _ _),
    fun B hB ε hε => ?_⟩
  have hB1' : B1 ≤ B := (le_max_left _ _).trans hB
  have hB2' : B2 ≤ B := ((le_max_left _ _).trans (le_max_right _ _)).trans hB
  have hB3' : B3 ≤ B :=
    (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hB
  have hB4' : B4 ≤ B :=
    (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hB
  obtain ⟨C1, X1, hC1, hX1, k1⟩ := h1 B hB1' ε hε
  obtain ⟨C2, X2, hC2, hX2, k2⟩ := h2 B hB2' ε hε
  obtain ⟨C3, X3, hC3, hX3, k3⟩ := h3 B hB3' ε hε
  obtain ⟨C4, X4, hC4, hX4, k4⟩ := h4 B hB4' ε hε
  have hCpos : 0 < 2 * max C1 (max C2 (max C3 C4)) := by
    have hM : 0 < max C1 (max C2 (max C3 C4)) := lt_of_lt_of_le hC1 (le_max_left _ _)
    linarith
  refine ⟨2 * max C1 (max C2 (max C3 C4)), max X1 (max X2 (max X3 X4)),
    hCpos, hX1.trans (le_max_left _ _), ?_⟩
  intro X H hX hH hHU α q a hcop hqP hqQ hclose z hz
  have hXa : X1 ≤ X := (le_max_left _ _).trans hX
  have hXb : X2 ≤ X := ((le_max_left _ _).trans (le_max_right _ _)).trans hX
  have hXc : X3 ≤ X :=
    (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hX
  have hXd : X4 ≤ X :=
    (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hX
  have hX1' : 1 < X := by linarith [hX1.trans hXa]
  have hL : 0 < Real.log X := Real.log_pos hX1'
  have hY : 0 < windowY X ε := by
    unfold windowY
    exact Real.rpow_pos_of_pos (by linarith) _
  have hq : (0 : ℝ) ≤ H ^ 2 / Real.log X ^ A :=
    div_nonneg (by positivity) (Real.rpow_pos_of_pos hL A).le
  have hint1 : IntervalIntegrable (fun t : ℝ =>
      ‖∑ m ∈ (squareWindow (windowY X ε)).filter
          (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + H),
        roughWeight z m *
          fourier ((m ^ 2 : ℕ) : ℤ) (α : AddCircle (1 : ℝ))‖ ^ 2)
      volume (windowY X ε / 4) (windowY X ε / 2) :=
    short_sum_sq_intervalIntegrable (squareWindow (windowY X ε))
      (fun m : ℕ => roughWeight z m *
        fourier ((m ^ 2 : ℕ) : ℤ) (α : AddCircle (1 : ℝ))) H _ _
  have hint2 : IntervalIntegrable (fun t : ℝ =>
      ‖∑ m ∈ (squareWindow (windowY X ε)).filter
          (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + H),
        roughWeight z m *
          fourier ((m ^ 2 : ℕ) : ℤ) (α : AddCircle (1 : ℝ))‖ ^ 2)
      volume (windowY X ε / 2) (windowY X ε) :=
    short_sum_sq_intervalIntegrable (squareWindow (windowY X ε))
      (fun m : ℕ => roughWeight z m *
        fourier ((m ^ 2 : ℕ) : ℤ) (α : AddCircle (1 : ℝ))) H _ _
  rw [(intervalIntegral.integral_add_adjacent_intervals hint1 hint2).symm]
  have hkey1 : C1 * H ^ 2 / Real.log X ^ A = C1 * (H ^ 2 / Real.log X ^ A) := by ring
  have hkey2 : C2 * H ^ 2 / Real.log X ^ A = C2 * (H ^ 2 / Real.log X ^ A) := by ring
  have hkey3 : C3 * H ^ 2 / Real.log X ^ A = C3 * (H ^ 2 / Real.log X ^ A) := by ring
  have hkey4 : C4 * H ^ 2 / Real.log X ^ A = C4 * (H ^ 2 / Real.log X ^ A) := by ring
  have hkeyC : (2 * max C1 (max C2 (max C3 C4))) * H ^ 2 / Real.log X ^ A =
      (2 * max C1 (max C2 (max C3 C4))) * (H ^ 2 / Real.log X ^ A) := by ring
  by_cases hz2 : z ≤ 2
  · have e1 := k1 X H hXa hH hHU α q a hcop hqP hqQ hclose z hz2
    have e2 := k2 X H hXb hH hHU α q a hcop hqP hqQ hclose z hz2
    rw [hkey1] at e1
    rw [hkey2] at e2
    rw [hkeyC] at ⊢
    have hb1 : C1 * (H ^ 2 / Real.log X ^ A) ≤
        max C1 (max C2 (max C3 C4)) * (H ^ 2 / Real.log X ^ A) :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) hq
    have hb2 : C2 * (H ^ 2 / Real.log X ^ A) ≤
        max C1 (max C2 (max C3 C4)) * (H ^ 2 / Real.log X ^ A) :=
      mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _)) hq
    linarith
  · have hz2' : 2 < z := not_le.mp hz2
    have e3 := k3 X H hXc hH hHU α q a hcop hqP hqQ hclose z hz2' hz
    have e4 := k4 X H hXd hH hHU α q a hcop hqP hqQ hclose z hz2' hz
    rw [hkey3] at e3
    rw [hkey4] at e4
    rw [hkeyC] at ⊢
    have hb3 : C3 * (H ^ 2 / Real.log X ^ A) ≤
        max C1 (max C2 (max C3 C4)) * (H ^ 2 / Real.log X ^ A) :=
      mul_le_mul_of_nonneg_right
        (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)) hq
    have hb4 : C4 * (H ^ 2 / Real.log X ^ A) ≤
        max C1 (max C2 (max C3 C4)) * (H ^ 2 / Real.log X ^ A) :=
      mul_le_mul_of_nonneg_right
        (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)) hq
    linarith

end LeanLab.KumchevLiu2007.Eq33RouteD

namespace LeanLab.KumchevLiu2007.BlockSplit628

open Filter MeasureTheory Task556a Eq33RouteD
open scoped BigOperators Topology
attribute [local instance] Classical.propDecidable

/-- P0088 page 11 Lemma 3.4 as used in the first sum of display 52 on page 15.
The full written length range follows by adding the two clipped halves. -/
theorem lemma34_first_sum_written_clean (A : ℝ) (hA : 0 < A) :
    type_of% (Eq33RouteD.lemma34_first_sum A hA) := by
  exact Eq33RouteD.lemma34_first_sum A hA

end LeanLab.KumchevLiu2007.BlockSplit628
