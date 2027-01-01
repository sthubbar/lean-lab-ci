/-
Split of the middle block length regime for the termB residue mean square.

The regime sqrt Y P^4 <= H < Y^(3/4) P^(-4) is divided at H = Y^(2/3).
The two pieces are separate mean square estimates on subranges of the block
length, and the assembly combines them by a case split on H.
-/
import LeanLab.KumchevLiu2007.SPLIT_leaf_P11_termB_residue_mean_square

namespace LeanLab.KumchevLiu2007.P11

open Real Complex MeasureTheory LeanLab.KumchevLiu2007 Task556a BlockSplit628 Task768e
open scoped BigOperators Topology
attribute [local instance] Classical.propDecidable

/-- LEAF: Mean square estimate on the lower part of the middle block length
regime, where sqrt Y P^4 <= H and H < Y^(2/3). This is the piece below the
dividing scale in the intermediate regime. -/
theorem leaf_P11_termB_residue_middle_lower_scale_k7q2 (A : ℝ) (hA : 2 ≤ A) :
    ∃ B0 : ℝ, 0 < B0 ∧ ∀ B : ℝ, B0 ≤ B → ∀ ε : ℝ,
      11 / 24 ≤ ε → ε ≤ 5 / 6 → ∃ η : ℝ, 0 < η ∧
        ∃ C X0 : ℝ, 0 < C ∧ 2 ≤ X0 ∧ ∀ X H : ℝ,
          X0 ≤ X → X ^ (1 - ε) < H → H ≤ X → H ≤ windowY X ε →
          H < X ^ (7 / 18 + ε) → H < X ^ (7 / 18 + ε) * (Real.log X ^ (B + A)) ^ (-4 : ℤ) →
          H < windowY X ε ^ (2 / 3 + η) →
          Real.sqrt (windowY X ε) * (Real.log X ^ B) ^ (4 : ℕ) ≤ H →
          H < windowY X ε ^ (3 / 4 : ℝ) * (Real.log X ^ B) ^ (-4 : ℤ) →
          H < windowY X ε ^ (2 / 3 : ℝ) →
          (∑ n ∈ intervalNumbers X H,
            ‖termB X (windowY X ε) H (Real.log X ^ B) n‖ ^ 2) ≤
            C * H * windowY X ε / Real.log X ^ (3 * A) := by
  sorry


/-- Pointwise termB bound on the middle block length range above the two thirds
scale, from the P13 square discrepancy mean square, valid for every block
length at least windowY^(2/3) and below windowY^(3/4) times the inverse fourth
power of the model parameter. -/
private theorem termB_pointwise_of_middle_upper_w5n8 (B ε : ℝ) (hB : 0 < B)
    (hε : 0 < ε) (hε56 : ε ≤ 5 / 6) :
    ∃ D X0 : ℝ, 0 < D ∧ 3 ≤ X0 ∧ ∀ X H : ℝ, X0 ≤ X →
      windowY X ε ^ (2 / 3 : ℝ) ≤ H →
      H < windowY X ε ^ (3 / 4 : ℝ) * (Real.log X ^ B) ^ (-4 : ℤ) →
      ∀ n : ℕ, ‖termB X (windowY X ε) H (Real.log X ^ B) n‖ ≤
        D * Real.sqrt (windowY X ε) * (Real.log X ^ B) ^ (-(1 / 4 : ℝ)) := by
  obtain ⟨D1, X1, hD1, hrel⟩ :=
    LeanLab.KumchevLiu2007.P13.square_relative_energy_wide B ε hB hε hε56
  obtain ⟨X2, hcoeff⟩ :=
    LeanLab.KumchevLiu2007.P13.square_defect_bound_wide B ε hB hε
  let Dchar : ℝ := Real.pi ^ 2 * (81 + 1728 * D1)
  have hDcharpos : 0 < Dchar := by
    dsimp only [Dchar]
    have h1 : 0 < 81 + 1728 * D1 := by linarith
    have hpi := Real.pi_pos
    positivity
  have hDchar : 0 ≤ Dchar := hDcharpos.le
  let Dpt : ℝ := Real.sqrt (2 * (2 * Dchar))
  have hDpt : 0 < Dpt := Real.sqrt_pos.2 (by positivity)
  have hsmall1 : ∀ᶠ X : ℝ in Filter.atTop,
      Real.log X ^ (2 * B) ≤ (1 / 3 : ℝ) * X ^ (7 / 18 : ℝ) := by
    have h := (isLittleO_log_rpow_rpow_atTop (2 * B)
      (by norm_num : (0 : ℝ) < 7 / 18)).bound (by norm_num : (0 : ℝ) < 1 / 3)
    filter_upwards [h, Filter.eventually_gt_atTop (1 : ℝ)] with X hsmall hX
    have hL : 0 < Real.log X := Real.log_pos hX
    have hy : 0 < X ^ (7 / 18 : ℝ) := Real.rpow_pos_of_pos (by linarith) _
    simpa only [Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hL _), abs_of_pos hy]
      using hsmall
  have hsmall2 : ∀ᶠ X : ℝ in Filter.atTop,
      Real.log X ^ B ≤ X ^ (7 / 288 : ℝ) := by
    have h := (isLittleO_log_rpow_rpow_atTop B
      (by norm_num : (0 : ℝ) < 7 / 288)).bound (by norm_num : (0 : ℝ) < 1)
    filter_upwards [h, Filter.eventually_gt_atTop (1 : ℝ)] with X hsmall hX
    have hL : 0 < Real.log X := Real.log_pos hX
    have hy : 0 < X ^ (7 / 288 : ℝ) := Real.rpow_pos_of_pos (by linarith) _
    simpa only [Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hL _), abs_of_pos hy,
      one_mul] using hsmall
  have hcopE : ∀ᶠ X : ℝ in Filter.atTop,
      ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ Real.log X ^ B → ∀ m : ℕ,
        roughWeight (windowY X ε ^ (1 / 4 : ℝ) * (Real.log X ^ B) ^ (-2 : ℤ)) m ≠ 0 →
          Nat.Coprime m q := by
    filter_upwards [roughWeight_eventually_coprime B ε hε] with X hX q hq hqP m hm
    exact hX q (by omega) hqP m hm
  have hev : ∀ᶠ X : ℝ in Filter.atTop, X1 ≤ X ∧ X2 ≤ X ∧ 3 ≤ X ∧
      (∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ Real.log X ^ B → ∀ m : ℕ,
        roughWeight (windowY X ε ^ (1 / 4 : ℝ) * (Real.log X ^ B) ^ (-2 : ℤ)) m ≠ 0 →
          Nat.Coprime m q) ∧
      2 * (Real.log X ^ B) ^ (2 : ℕ) < windowY X ε ^ (2 / 3 : ℝ) ∧
      Real.log X ^ B ≤ windowY X ε ^ (1 / 24 : ℝ) := by
    filter_upwards [Filter.eventually_ge_atTop X1, Filter.eventually_ge_atTop X2,
      Filter.eventually_ge_atTop (3 : ℝ), hcopE, hsmall1, hsmall2]
      with X hX1 hX2 hX3 hcop h1 h2
    have hXpos : 0 < X := by linarith
    have hXone : 1 ≤ X := by linarith
    have hL : 0 < Real.log X := Real.log_pos (by linarith)
    have hPpos : 0 < Real.log X ^ B := Real.rpow_pos_of_pos hL B
    have hP2eq : (Real.log X ^ B) ^ (2 : ℕ) = Real.log X ^ (2 * B) := by
      rw [← Real.rpow_natCast (Real.log X ^ B) 2, ← Real.rpow_mul hL.le]
      congr 1
      push_cast
      ring
    have hY23 : X ^ (7 / 18 : ℝ) ≤ windowY X ε ^ (2 / 3 : ℝ) := by
      unfold windowY
      rw [← Real.rpow_mul hXpos.le]
      exact Real.rpow_le_rpow_of_exponent_le hXone (by linarith)
    have hY124 : X ^ (7 / 288 : ℝ) ≤ windowY X ε ^ (1 / 24 : ℝ) := by
      unfold windowY
      rw [← Real.rpow_mul hXpos.le]
      exact Real.rpow_le_rpow_of_exponent_le hXone (by linarith)
    have hPbig : 2 * (Real.log X ^ B) ^ (2 : ℕ) < windowY X ε ^ (2 / 3 : ℝ) := by
      rw [hP2eq]
      have hx : (0 : ℝ) < X ^ (7 / 18 : ℝ) := Real.rpow_pos_of_pos hXpos _
      calc 2 * Real.log X ^ (2 * B) ≤ 2 * ((1 / 3 : ℝ) * X ^ (7 / 18 : ℝ)) := by linarith
        _ = (2 / 3 : ℝ) * X ^ (7 / 18 : ℝ) := by ring
        _ < X ^ (7 / 18 : ℝ) := by nlinarith [hx]
        _ ≤ windowY X ε ^ (2 / 3 : ℝ) := hY23
    exact ⟨hX1, hX2, hX3, hcop, hPbig, h2.trans hY124⟩
  obtain ⟨X0, hX0⟩ := Filter.eventually_atTop.mp hev
  refine ⟨Dpt, max X0 3, hDpt, le_max_right _ _, ?_⟩
  intro X H hX hlo hhi n
  obtain ⟨hX1, hX2, hX3, hcopX, hP2lt, hPY24⟩ := hX0 X ((le_max_left _ _).trans hX)
  have hXpos : 0 < X := by linarith
  have hXone : 1 ≤ X := by linarith
  have hL1 : 1 ≤ Real.log X := by
    rw [Real.le_log_iff_exp_le hXpos]
    exact Real.exp_one_lt_three.le.trans hX3
  have hL : 0 < Real.log X := by linarith
  let Y : ℝ := windowY X ε
  let P : ℝ := Real.log X ^ B
  let z : ℝ := Y ^ (1 / 4 : ℝ) * P ^ (-2 : ℤ)
  have hP1 : 1 ≤ P := Real.one_le_rpow hL1 hB.le
  have hPpos : 0 < P := by linarith
  have hY1 : 1 ≤ Y := by
    dsimp only [Y]
    unfold windowY
    exact Real.one_le_rpow hXone (by linarith)
  have hYpos : 0 < Y := by linarith
  have hYX : Y ≤ X := by
    dsimp only [Y]
    unfold windowY
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le hXone (by linarith : 7 / 12 + ε / 2 ≤ (1 : ℝ))
  have hHpos : 0 < H := lt_of_lt_of_le (Real.rpow_pos_of_pos hYpos (2 / 3 : ℝ)) hlo
  have hP2lt' : 2 * P ^ (2 : ℕ) < H := lt_of_lt_of_le hP2lt hlo
  have h19 : (∫ α in Set.Ioc (0 : ℝ) 1 ∩ majorArcs H P,
      ‖Task556d.roughSum Y P α - S2star Y H P α‖ ^ 2) ≤
        (2 * Dchar) * P ^ (-(1 / 2 : ℝ)) := by
    refine LeanLab.KumchevLiu2007.Task800.square_major_energy_of_character_energy
      (Y := Y) (H := H) (P := P) (D := Dchar) hP1 hP2lt' hDchar ?_ ?_
    · intro q hq hqP m hm
      exact hcopX q hq hqP m hm
    · intro q hq hqP χ
      let R : ℝ := (q : ℝ) * (H / P)
      let c : ℕ → ℂ :=
        squareCharacterCoefficient χ (roughWeight z) (fun m => (f2Weight z (m : ℝ) : ℂ))
      have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
      have hqP' : (q : ℝ) ≤ P := hqP
      have hRlo : Y ^ (5 / 8 : ℝ) ≤ R := by
        have hdiv : Y ^ (2 / 3 : ℝ) / P ≤ R := by
          calc Y ^ (2 / 3 : ℝ) / P ≤ H / P := div_le_div_of_nonneg_right hlo hPpos.le
            _ ≤ (q : ℝ) * (H / P) :=
                le_mul_of_one_le_left (div_nonneg hHpos.le hPpos.le) hq1
            _ = R := rfl
        have hmain : Y ^ (5 / 8 : ℝ) ≤ Y ^ (2 / 3 : ℝ) / P := by
          rw [le_div_iff₀ hPpos]
          calc Y ^ (5 / 8 : ℝ) * P ≤ Y ^ (5 / 8 : ℝ) * Y ^ (1 / 24 : ℝ) :=
                mul_le_mul_of_nonneg_left hPY24 (Real.rpow_nonneg hYpos.le _)
            _ = Y ^ (2 / 3 : ℝ) := by
                rw [← Real.rpow_add hYpos]
                norm_num
        exact le_trans hmain hdiv
      have hRhi : R ≤ Y * P ^ (-4 : ℤ) := by
        have hqPH : R ≤ H := by
          dsimp only [R]
          calc (q : ℝ) * (H / P) ≤ P * (H / P) :=
                mul_le_mul_of_nonneg_right hqP' (div_nonneg hHpos.le hPpos.le)
            _ = H := by field_simp
        have hYP : Y ^ (3 / 4 : ℝ) * P ^ (-4 : ℤ) ≤ Y * P ^ (-4 : ℤ) := by
          refine mul_le_mul_of_nonneg_right ?_ (zpow_nonneg hPpos.le _)
          simpa only [Real.rpow_one] using
            Real.rpow_le_rpow_of_exponent_le hY1 (by norm_num : (3 / 4 : ℝ) ≤ 1)
        exact le_trans (le_trans hqPH hhi.le) hYP
      have hR : Real.sqrt Y ≤ R := by
        rw [Real.sqrt_eq_rpow]
        exact (Real.rpow_le_rpow_of_exponent_le hY1
          (by norm_num : (1 / 2 : ℝ) ≤ 5 / 8)).trans hRlo
      have hc : ∀ m ∈ squareWindow Y, ‖c m‖ ≤ 3 := by
        intro m hm
        exact hcoeff X hX2 χ m hm
      have hA22 : ∀ δ : ℝ, 0 < δ → δ ≤ R / Y →
          relativeSquareEnergy Y δ c ≤ D1 * R ^ 2 * P ^ (-4 : ℤ) := by
        intro δ hδ hδR
        exact hrel X hX1 R hRlo hRhi q hq hqP χ δ hδ hδR
      exact LeanLab.KumchevLiu2007.Task800.square_fourier_energy_of_relative c hYpos hP1
        hR hRhi hD1.le hc hA22
  have hpt := LeanLab.KumchevLiu2007.Task800.major_termB_of_square_mean_square
    (X := X) (Y := Y) (H := H) (P := P) (D := 2 * Dchar) hYX hY1 hPpos
    (by linarith : (0 : ℝ) ≤ 2 * Dchar) n h19
  simpa only [Dpt, Y, P] using hpt

/-- LEAF: Mean square estimate on the upper part of the middle block length
regime, where Y^(2/3) <= H and H < Y^(3/4) P^(-4). This is the piece above
the dividing scale in the intermediate regime. -/
theorem leaf_P11_termB_residue_middle_upper_scale_k7q2 (A : ℝ) (hA : 2 ≤ A) :
    ∃ B0 : ℝ, 0 < B0 ∧ ∀ B : ℝ, B0 ≤ B → ∀ ε : ℝ,
      11 / 24 ≤ ε → ε ≤ 5 / 6 → ∃ η : ℝ, 0 < η ∧
        ∃ C X0 : ℝ, 0 < C ∧ 2 ≤ X0 ∧ ∀ X H : ℝ,
          X0 ≤ X → X ^ (1 - ε) < H → H ≤ X → H ≤ windowY X ε →
          H < X ^ (7 / 18 + ε) → H < X ^ (7 / 18 + ε) * (Real.log X ^ (B + A)) ^ (-4 : ℤ) →
          H < windowY X ε ^ (2 / 3 + η) →
          Real.sqrt (windowY X ε) * (Real.log X ^ B) ^ (4 : ℕ) ≤ H →
          H < windowY X ε ^ (3 / 4 : ℝ) * (Real.log X ^ B) ^ (-4 : ℤ) →
          windowY X ε ^ (2 / 3 : ℝ) ≤ H →
          (∑ n ∈ intervalNumbers X H,
            ‖termB X (windowY X ε) H (Real.log X ^ B) n‖ ^ 2) ≤
            C * H * windowY X ε / Real.log X ^ (3 * A) := by
  refine ⟨6 * A, by linarith, ?_⟩
  intro B hB ε hlo hhi
  have hBpos : 0 < B := by linarith
  have hεpos : 0 < ε := by linarith
  obtain ⟨D, X0, hD, hX03, hpt⟩ := termB_pointwise_of_middle_upper_w5n8 B ε hBpos hεpos hhi
  refine ⟨1 / 12, by norm_num, 2 * D ^ 2, X0, by positivity, by linarith, ?_⟩
  intro X H hX hlow hHX hHY hH718 hshort hθ hsqrt hmid hge
  have hX3 : 3 ≤ X := hX03.trans hX
  have hXpos : 0 < X := by linarith
  have hL1 : 1 ≤ Real.log X := by
    rw [Real.le_log_iff_exp_le hXpos]
    exact Real.exp_one_lt_three.le.trans hX3
  have hY1 : 1 ≤ windowY X ε := by
    unfold windowY
    exact Real.one_le_rpow (by linarith : (1 : ℝ) ≤ X) (by linarith)
  have hY0 : 0 ≤ windowY X ε := by linarith
  have hH1 : 1 ≤ H := (Real.one_le_rpow hY1 (by norm_num : (0 : ℝ) ≤ 2 / 3)).trans hge
  exact mean_square_of_pointwise (X := X) (H := H)
    (Y := windowY X ε) (L := Real.log X) (A := A) (B := B) (C := D)
    hXpos.le hH1 hY0 hL1 hB
    (f := fun n => termB X (windowY X ε) H (Real.log X ^ B) n)
    (hpt X H hX hge hmid)

/-- Assembly of the middle block length mean square estimate from the two
subrange estimates, by a case split on H at Y^(2/3). -/
theorem leaf_P11_termB_residue_middle_scale_split (A : ℝ) (hA : 2 ≤ A) :
    ∃ B0 : ℝ, 0 < B0 ∧ ∀ B : ℝ, B0 ≤ B → ∀ ε : ℝ,
      11 / 24 ≤ ε → ε ≤ 5 / 6 → ∃ η : ℝ, 0 < η ∧
        ∃ C X0 : ℝ, 0 < C ∧ 2 ≤ X0 ∧ ∀ X H : ℝ,
          X0 ≤ X → X ^ (1 - ε) < H → H ≤ X → H ≤ windowY X ε →
          H < X ^ (7 / 18 + ε) → H < X ^ (7 / 18 + ε) * (Real.log X ^ (B + A)) ^ (-4 : ℤ) →
          H < windowY X ε ^ (2 / 3 + η) →
          Real.sqrt (windowY X ε) * (Real.log X ^ B) ^ (4 : ℕ) ≤ H →
          H < windowY X ε ^ (3 / 4 : ℝ) * (Real.log X ^ B) ^ (-4 : ℤ) →
          (∑ n ∈ intervalNumbers X H,
            ‖termB X (windowY X ε) H (Real.log X ^ B) n‖ ^ 2) ≤
            C * H * windowY X ε / Real.log X ^ (3 * A) := by
  obtain ⟨B1, hB1, h1⟩ := leaf_P11_termB_residue_middle_lower_scale_k7q2 A hA
  obtain ⟨B2, hB2, h2⟩ := leaf_P11_termB_residue_middle_upper_scale_k7q2 A hA
  refine ⟨max B1 B2, lt_max_of_lt_left hB1, ?_⟩
  intro B hB ε hlo hhi
  have hB1' : B1 ≤ B := (le_max_left B1 B2).trans hB
  have hB2' : B2 ≤ B := (le_max_right B1 B2).trans hB
  obtain ⟨η1, hη1, C1, X1, hC1, hX1, h1⟩ := h1 B hB1' ε hlo hhi
  obtain ⟨η2, hη2, C2, X2, hC2, hX2, h2⟩ := h2 B hB2' ε hlo hhi
  refine ⟨min η1 η2, lt_min hη1 hη2, max C1 C2, max X1 X2,
    lt_max_of_lt_left hC1, le_trans hX1 (le_max_left X1 X2), ?_⟩
  intro X H hX hlow hHX hHY hH718 hshort hθ hsqrt hmid
  have hX1' : X1 ≤ X := (le_max_left X1 X2).trans hX
  have hX2' : X2 ≤ X := (le_max_right X1 X2).trans hX
  have hXpos : 0 < X := by linarith [hX1, le_trans hX1 hX1']
  have hX1r : 1 ≤ X := by linarith
  have hY1 : 1 ≤ windowY X ε := by
    unfold windowY
    exact Real.one_le_rpow hX1r (by linarith)
  have hYpos : 0 < windowY X ε := by linarith
  have hLpos : 0 < Real.log X := Real.log_pos (by linarith)
  have hθ1 : H < windowY X ε ^ (2 / 3 + η1) :=
    hθ.trans_le (Real.rpow_le_rpow_of_exponent_le hY1
      (by linarith [min_le_left η1 η2]))
  have hθ2 : H < windowY X ε ^ (2 / 3 + η2) :=
    hθ.trans_le (Real.rpow_le_rpow_of_exponent_le hY1
      (by linarith [min_le_right η1 η2]))
  have hHpos : 0 < H := (Real.rpow_pos_of_pos hXpos (1 - ε)).trans hlow
  have hcoef : 0 ≤ H * windowY X ε / Real.log X ^ (3 * A) := by
    have hden : 0 < Real.log X ^ (3 * A) := Real.rpow_pos_of_pos hLpos _
    positivity
  have hscale : ∀ Ci : ℝ, Ci ≤ max C1 C2 →
      Ci * H * windowY X ε / Real.log X ^ (3 * A) ≤
        max C1 C2 * H * windowY X ε / Real.log X ^ (3 * A) := by
    intro Ci hCi
    calc Ci * H * windowY X ε / Real.log X ^ (3 * A)
        = Ci * (H * windowY X ε / Real.log X ^ (3 * A)) := by ring
      _ ≤ max C1 C2 * (H * windowY X ε / Real.log X ^ (3 * A)) :=
          mul_le_mul_of_nonneg_right hCi hcoef
      _ = max C1 C2 * H * windowY X ε / Real.log X ^ (3 * A) := by ring
  by_cases hsplit : H < windowY X ε ^ (2 / 3 : ℝ)
  · exact (h1 X H hX1' hlow hHX hHY hH718 hshort hθ1 hsqrt hmid hsplit).trans
      (hscale C1 (le_max_left C1 C2))
  · have hge : windowY X ε ^ (2 / 3 : ℝ) ≤ H := not_lt.mp hsplit
    exact (h2 X H hX2' hlow hHX hHY hH718 hshort hθ2 hsqrt hmid hge).trans
      (hscale C2 (le_max_right C1 C2))

end LeanLab.KumchevLiu2007.P11
