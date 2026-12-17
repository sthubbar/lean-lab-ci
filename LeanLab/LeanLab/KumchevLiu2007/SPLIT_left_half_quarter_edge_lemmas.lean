import LeanLab.KumchevLiu2007.SPLIT_left_half_middle_H_quarters
import LeanLab.KumchevLiu2007.SPLIT_left_half_quarter_edge_case3
import LeanLab.KumchevLiu2007.TypeOneSquareWindowWeighted788
import LeanLab.KumchevLiu2007.Eq33RouteC
/-
Kumchev and Liu 2007, P0088, page 10 Lemmas 3.1 and 3.2, the two exponential sum lemmas
that Case 1 and Case 2 of the proof of Lemma 3.4 on page 11 rest on, in the form needed on
the edge [Y - H/4, Y] where the window is cut at n^2 < Y by I2 of display (5), with
y = H/4 and L = log X. The sum over m near M and k of the paper is written with n = mk, so
the coefficient of e(alpha n^2) is the sum over the divisors m of n. burst-20261212 S1-p3.
AI wrote the Lean code. Goldbach is open.
-/

namespace LeanLab.KumchevLiu2007.Eq33RouteD.SixthQuartersByH1122.SixthSplit

open Real Complex MeasureTheory LeanLab.KumchevLiu2007 Task556a LeanLab.KumchevLiu2007.Eq33RouteD
open scoped BigOperators Topology
attribute [local instance] Classical.propDecidable

/-- LEAF: P0088 page 10 Lemma 3.1, type I, c = 1, for 1 <= M <= L^B, inside the range
M <= x^(1/4) L^(-B) of the lemma for X large, on the edge [Y - H/4, Y] with the window cut at
n^2 < Y by I2 of display (5), y = H/4. Class HARD. CITED-LEFT: the paper omits the proof and
cites Kumchev reference 14, Lemma 3.1, stated there for the uncut window. -/
theorem edge_lemma31 (A : ℝ) (hA : 0 < A) :
    ∃ B0 : ℝ, 0 < B0 ∧ ∀ B : ℝ, B0 ≤ B → ∀ ε : ℝ, 0 < ε →
      ∃ C X0 : ℝ, 0 < C ∧ 2 ≤ X0 ∧ ∀ X H : ℝ,
        X0 ≤ X → X ^ (7 / 18 + ε) ≤ H → H ≤ X ^ (1 - ε) →
        windowY X ε / 4 < H → H < windowY X ε →
        ∀ α : ℝ, ∀ q : ℕ, ∀ a : ℤ, IsCoprime a (q : ℤ) →
        Real.log X ^ B < (q : ℝ) → (q : ℝ) ≤ H / Real.log X ^ B →
        |(q : ℝ) * α - a| < (H / Real.log X ^ B)⁻¹ →
        ∀ M : ℝ, 1 ≤ M → M ≤ Real.log X ^ B →
        ∀ am : ℕ → ℂ, (∀ m : ℕ, ‖am m‖ ≤ (m.divisors.card : ℝ)) →
        (∀ m : ℕ, am m ≠ 0 → M ≤ (m : ℝ) ∧ (m : ℝ) < 2 * M) →
        (∫ s in (windowY X ε - H / 4)..(windowY X ε),
          ‖∑ n ∈ (squareWindow (windowY X ε)).filter
              (fun n : ℕ => s < (n : ℝ) ^ 2 ∧ (n : ℝ) ^ 2 ≤ s + H / 4),
            (∑ m ∈ n.divisors, am m) *
            fourier ((n ^ 2 : ℕ) : ℤ) (α : AddCircle (1 : ℝ))‖ ^ 2) ≤
            C * H ^ 2 / Real.log X ^ A := by
  let B₀ : ℝ := 2 * A + (2 ^ (2 * 5) : ℕ) + 2
  let C : ℝ := 2 * (4 : ℝ) ^ (15 : ℕ) + 8 * Real.sqrt (240 * (2 : ℝ) ^ (2 ^ (2 * 5) : ℕ))
  refine ⟨B₀, by dsimp [B₀]; positivity, ?_⟩
  intro B hB ε hε
  obtain ⟨T, hT⟩ := Filter.eventually_atTop.mp
    (Eq33RouteC.log_rpow_le_eventually (A + 15) (7 / 72) (1 / 4) (by norm_num) (by norm_num))
  obtain ⟨U, hU⟩ := Filter.eventually_atTop.mp
    (Eq33RouteC.log_rpow_le_eventually (2 * B) (7 / 48) (1 / 4) (by norm_num) (by norm_num))
  refine ⟨C, max T (max U (Real.exp 4)), by dsimp [C]; positivity, ?_, ?_⟩
  · exact (by linarith [Real.add_one_le_exp (4 : ℝ)] : (2 : ℝ) ≤ Real.exp 4).trans
      ((le_max_right _ _).trans (le_max_right _ _))
  intro X H hX hlo hhi hHlo hHhi α q a hcop hqlo hqhi hclose M hM1 hM2 w hw hSupp
  let Y := windowY X ε
  let L := Real.log X
  let P := L ^ B
  let P' := L ^ (B - 1)
  have hXT := (le_max_left T _).trans hX
  have hXU := ((le_max_left U _).trans (le_max_right T _)).trans hX
  have hXe := ((le_max_right U (Real.exp 4)).trans (le_max_right T _)).trans hX
  have hX1 : 1 < X := (Real.one_lt_exp_iff.mpr (by norm_num : 0 < (4 : ℝ))).trans_le hXe
  have hXpos : 0 < X := by linarith
  have hL4 : 4 ≤ L := (Real.le_log_iff_exp_le hXpos).mpr hXe
  have hL : 0 < L := by linarith
  have hL1 : 1 ≤ L := by linarith
  have hP : 0 < P := Real.rpow_pos_of_pos hL _
  have hP' : 0 < P' := Real.rpow_pos_of_pos hL _
  have hEqP : P' * L = P := by
    dsimp only [P, P']
    calc
      L ^ (B - 1) * L = L ^ (B - 1) * L ^ (1 : ℝ) := by rw [Real.rpow_one]
      _ = L ^ B := by rw [← Real.rpow_add hL, sub_add_cancel]
  have hB' : 2 * A + (2 ^ (2 * 5) : ℕ) + 1 ≤ B - 1 := by
    norm_num [B₀] at hB ⊢
    linarith
  have hY1 : 1 ≤ Y := Real.one_le_rpow hX1.le (by positivity)
  have hεhi := (Real.rpow_le_rpow_left_iff hX1).mp (hlo.trans hhi)
  have hYX : Y ≤ X := by
    simpa only [Y, windowY, Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le hX1.le (show 7 / 12 + ε / 2 ≤ 1 by linarith)
  have hMargin : Real.sqrt Y * L ^ (A + 15) ≤ H / 4 := by
    have hLog : L ^ (A + 15) ≤ 1 / 4 * X ^ (7 / 72 : ℝ) := hT X hXT
    have hroot : Real.sqrt Y = X ^ (7 / 24 + ε / 4) := by
      rw [Real.sqrt_eq_rpow, show Y = X ^ (7 / 12 + ε / 2) from rfl, ← Real.rpow_mul hXpos.le]
      congr 1
      ring
    have hprod : Real.sqrt Y * X ^ (7 / 72 : ℝ) ≤ H := by
      rw [hroot, ← Real.rpow_add hXpos]
      exact (Real.rpow_le_rpow_of_exponent_le hX1.le (by linarith)).trans hlo
    calc
      _ ≤ Real.sqrt Y * (1 / 4 * X ^ (7 / 72 : ℝ)) :=
        mul_le_mul_of_nonneg_left hLog (Real.sqrt_nonneg _)
      _ = (Real.sqrt Y * X ^ (7 / 72 : ℝ)) / 4 := by ring
      _ ≤ H / 4 := by linarith
  have hPP' : P' ≤ P := Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
  have hPcap : P * P ≤ (Y / 2) ^ (1 / 4 : ℝ) := by
    calc
      _ = L ^ (2 * B) := by dsimp only [P]; rw [← Real.rpow_add hL]; congr 1; ring
      _ ≤ 1 / 4 * X ^ (7 / 48 : ℝ) := hU X hXU
      _ ≤ (1 / 2 : ℝ) ^ (1 / 4 : ℝ) * Y ^ (1 / 4 : ℝ) := by
        apply mul_le_mul
        · calc (1 / 4 : ℝ) ≤ (1 / 2 : ℝ) := by norm_num
            _ = (1 / 2 : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
            _ ≤ _ := Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by norm_num)
        · rw [show Y = X ^ (7 / 12 + ε / 2) from rfl, ← Real.rpow_mul hXpos.le]
          exact Real.rpow_le_rpow_of_exponent_le hX1.le (by linarith)
        · positivity
        · positivity
      _ = _ := by rw [show Y / 2 = (1 / 2 : ℝ) * Y by ring,
          Real.mul_rpow (by norm_num) (by linarith : 0 ≤ Y)]
  have hMcap : M ≤ (Y / 2) ^ (1 / 4 : ℝ) / P' := by
    apply (le_div_iff₀ hP').mpr
    exact (mul_le_mul hM2 hPP' hP'.le hP.le).trans hPcap
  have hq : 0 < q := by exact_mod_cast hP.trans hqlo
  have hq0 : 0 ≤ (q : ℝ) := Nat.cast_nonneg _
  have hqhi' : (q : ℝ) ≤ (H / 4) / P' := by
    have h := (le_div_iff₀ hP).mp hqhi
    rw [← hEqP, ← mul_assoc] at h
    apply (le_div_iff₀ hP').mpr
    linarith [mul_le_mul_of_nonneg_left hL4 (mul_nonneg hq0 hP'.le)]
  have hDir := (display41_of_minor hq hqhi hclose).le
  have hCore := BlockSplit628.type_one_square_window_weighted_energy A (B - 1) X Y (Y / 2)
    (H / 4) α M q a hA.le hB' (by linarith) hY1 hYX (by linarith) hMargin
    (by linarith) hM1 hMcap hcop (hPP'.trans hqlo.le) hqhi' hDir w (fun m _ => hw m)
  have hwEq (n : ℕ) : (∑ m ∈ n.divisors, w m) = BlockSplit628.cofactorTypeIWeight M w n := by
    symm
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro m hm hn
    by_contra hne
    exact hn (Finset.mem_filter.mpr ⟨hm, hSupp m hne⟩)
  let c (n : ℕ) := BlockSplit628.cofactorTypeIWeight M w n *
    fourier ((n ^ 2 : ℕ) : ℤ) (α : AddCircle (1 : ℝ))
  let f (t : ℝ) := ‖∑ n ∈ (squareWindow Y).filter
    (fun n : ℕ => t < (n : ℝ) ^ 2 ∧ (n : ℝ) ^ 2 ≤ t + H / 4), c n‖ ^ 2
  rw [show 2 * (Y / 2) = Y by ring] at hCore
  change (∫ t in Y / 2..Y, f t) ≤ C * (H / 4) ^ 2 / L ^ A at hCore
  simp_rw [hwEq]
  change (∫ t in Y - H / 4..Y, f t) ≤ C * H ^ 2 / L ^ A
  calc
    _ ≤ ∫ t in Y / 2..Y, f t := intervalIntegral.integral_mono_interval (by linarith)
      (by linarith) le_rfl (Filter.Eventually.of_forall fun _ => sq_nonneg _)
      (short_sum_sq_intervalIntegrable (squareWindow Y) c (H / 4) (Y / 2) Y)
    _ ≤ _ := hCore.trans (by
      have hC : 0 ≤ C := by dsimp [C]; positivity
      have hLpow : 0 ≤ L ^ A := Real.rpow_nonneg hL.le _
      have hH0 : 0 ≤ H := by linarith
      gcongr
      linarith)

/-- Formerly a LEAF; PROVED in burst-20261212 S1-p4 from the LEAF edge_lemma32_tau at c = 1.
P0088 page 10 Lemma 3.2, type II, c = 1, for L^B <= M <= y Y^(-1/2) L^(-B), on the
edge [Y - H/4, Y] with the window cut at n^2 < Y by I2 of display (5), y = H/4. Class HARD.
CITED-LEFT: the paper omits the proof and cites Kumchev reference 14, Lemma 3.2, stated
there for the uncut window. -/
theorem edge_lemma32 (A : ℝ) (hA : 0 < A) :
    ∃ B0 : ℝ, 0 < B0 ∧ ∀ B : ℝ, B0 ≤ B → ∀ ε : ℝ, 0 < ε →
      ∃ C X0 : ℝ, 0 < C ∧ 2 ≤ X0 ∧ ∀ X H : ℝ,
        X0 ≤ X → X ^ (7 / 18 + ε) ≤ H → H ≤ X ^ (1 - ε) →
        windowY X ε / 4 < H → H < windowY X ε →
        ∀ α : ℝ, ∀ q : ℕ, ∀ a : ℤ, IsCoprime a (q : ℤ) →
        Real.log X ^ B < (q : ℝ) → (q : ℝ) ≤ H / Real.log X ^ B →
        |(q : ℝ) * α - a| < (H / Real.log X ^ B)⁻¹ →
        ∀ M : ℝ, Real.log X ^ B ≤ M → M ≤ H / 4 / Real.sqrt (windowY X ε) / Real.log X ^ B →
        ∀ am : ℕ → ℂ, (∀ m : ℕ, ‖am m‖ ≤ (m.divisors.card : ℝ)) →
        (∀ m : ℕ, am m ≠ 0 → M ≤ (m : ℝ) ∧ (m : ℝ) < 2 * M) →
        ∀ bk : ℕ → ℂ, (∀ k : ℕ, 1 ≤ k → ‖bk k‖ ≤ (k.divisors.card : ℝ)) →
        (∫ s in (windowY X ε - H / 4)..(windowY X ε),
          ‖∑ n ∈ (squareWindow (windowY X ε)).filter
              (fun n : ℕ => s < (n : ℝ) ^ 2 ∧ (n : ℝ) ^ 2 ≤ s + H / 4),
            (∑ m ∈ n.divisors, am m * bk (n / m)) *
            fourier ((n ^ 2 : ℕ) : ℤ) (α : AddCircle (1 : ℝ))‖ ^ 2) ≤
            C * H ^ 2 / Real.log X ^ A := by
  obtain ⟨B0, hB0, h⟩ := edge_lemma32_tau A 1 hA one_pos
  refine ⟨B0, hB0, fun B hB ε hε => ?_⟩
  obtain ⟨C, X0, hC, hX0, k⟩ := h B hB ε hε
  refine ⟨C, X0, hC, hX0, ?_⟩
  intro X H hX hH hHU hlo hhi α q a hcop hqP hqQ hclose M hM1 hM2 am ham hsupp bk hbk
  exact k X H hX hH hHU hlo hhi α q a hcop hqP hqQ hclose M hM1 hM2 am
    (fun m _ => by rw [Real.rpow_one]; exact ham m) hsupp bk
    (fun k hk => by rw [Real.rpow_one]; exact hbk k (Nat.one_le_iff_ne_zero.mpr hk))

end LeanLab.KumchevLiu2007.Eq33RouteD.SixthQuartersByH1122.SixthSplit

#print axioms LeanLab.KumchevLiu2007.Eq33RouteD.SixthQuartersByH1122.SixthSplit.edge_lemma32
