/-
Split of `leaf_wu_huxley_psi_short` into four one-sided estimates on two
complementary ranges of interval lengths.  For 0 < eta <= 1/12 the lower range
is X^(7/12 + eta) <= H <= X^(2/3) and the upper range is X^(2/3) <= H <= X.
The upper and lower signs of the Chebyshev increment are separated on each
range.  The case eta > 1/12 reduces to eta = 1/12 because the lower endpoint
then dominates X^(2/3).  No new definition; AI wrote the Lean code.
-/
import LeanLab.Cai2002.Split118WuR1Large

open Filter Finset Real
noncomputable section
namespace LeanLab.Cai2002

/-- LEAF: the upper side of the short-interval estimate on the lower range of
interval lengths, X^(7/12 + eta) <= H <= X^(2/3): the Chebyshev increment over
(X, X + H] is at most H plus K H / log^C X for all large X. -/
theorem leaf_wu_huxley_psi_short_low_upper :
    ∀ η C : ℝ, 0 < η → η ≤ 1 / 12 → 0 < C → ∃ K : ℝ, 0 < K ∧ ∃ X0 : ℝ,
      ∀ X : ℝ, X0 ≤ X → ∀ H : ℝ, X ^ (7 / 12 + η) ≤ H → H ≤ X ^ ((2 : ℝ) / 3) →
        Chebyshev.psi (X + H) - Chebyshev.psi X - H ≤ K * H / Real.log X ^ C := by
  sorry

/-- LEAF: the lower side of the short-interval estimate on the lower range of
interval lengths, X^(7/12 + eta) <= H <= X^(2/3): the Chebyshev increment over
(X, X + H] is at least H minus K H / log^C X for all large X. -/
theorem leaf_wu_huxley_psi_short_low_lower :
    ∀ η C : ℝ, 0 < η → η ≤ 1 / 12 → 0 < C → ∃ K : ℝ, 0 < K ∧ ∃ X0 : ℝ,
      ∀ X : ℝ, X0 ≤ X → ∀ H : ℝ, X ^ (7 / 12 + η) ≤ H → H ≤ X ^ ((2 : ℝ) / 3) →
        - (K * H / Real.log X ^ C) ≤ Chebyshev.psi (X + H) - Chebyshev.psi X - H := by
  sorry

/-- LEAF: the upper side of the short-interval estimate on the upper range of
interval lengths, X^(2/3) <= H <= X: the Chebyshev increment over (X, X + H]
is at most H plus K H / log^C X for all large X. -/
theorem leaf_wu_huxley_psi_short_high_upper :
    ∀ η C : ℝ, 0 < η → η ≤ 1 / 12 → 0 < C → ∃ K : ℝ, 0 < K ∧ ∃ X0 : ℝ,
      ∀ X : ℝ, X0 ≤ X → ∀ H : ℝ, X ^ ((2 : ℝ) / 3) ≤ H → H ≤ X →
        Chebyshev.psi (X + H) - Chebyshev.psi X - H ≤ K * H / Real.log X ^ C := by
  sorry

/-- LEAF: the lower side of the short-interval estimate on the upper range of
interval lengths, X^(2/3) <= H <= X: the Chebyshev increment over (X, X + H]
is at least H minus K H / log^C X for all large X. -/
theorem leaf_wu_huxley_psi_short_high_lower :
    ∀ η C : ℝ, 0 < η → η ≤ 1 / 12 → 0 < C → ∃ K : ℝ, 0 < K ∧ ∃ X0 : ℝ,
      ∀ X : ℝ, X0 ≤ X → ∀ H : ℝ, X ^ ((2 : ℝ) / 3) ≤ H → H ≤ X →
        - (K * H / Real.log X ^ C) ≤ Chebyshev.psi (X + H) - Chebyshev.psi X - H := by
  sorry

/-- Private helper: two one-sided bounds with constants at most Kc give the
absolute-value bound with constant Kc, since q is nonnegative. -/
private theorem wuHuxley_abs_le_of_two_sides {x q K1 K2 Kc : ℝ}
    (h1 : K1 ≤ Kc) (h2 : K2 ≤ Kc) (hq : 0 ≤ q)
    (hu : x ≤ K1 * q) (hl : -(K2 * q) ≤ x) :
    |x| ≤ Kc * q := by
  rw [abs_le]
  constructor
  · have h2q : K2 * q ≤ Kc * q := mul_le_mul_of_nonneg_right h2 hq
    linarith
  · exact hu.trans (mul_le_mul_of_nonneg_right h1 hq)

/-- Assembly of the short-interval estimate from the four one-sided range
leaves. -/
theorem leaf_wu_huxley_psi_short_split :
    ∀ η C : ℝ, 0 < η → 0 < C → ∃ K : ℝ, 0 < K ∧ ∃ X0 : ℝ, ∀ X : ℝ, X0 ≤ X →
      ∀ H : ℝ, X ^ (7 / 12 + η) ≤ H → H ≤ X →
        |Chebyshev.psi (X + H) - Chebyshev.psi X - H| ≤ K * H / Real.log X ^ C := by
  intro η C hη hC
  by_cases hηle : η ≤ 1 / 12
  · obtain ⟨K1, hK1, X1, h1⟩ := leaf_wu_huxley_psi_short_low_upper η C hη hηle hC
    obtain ⟨K2, hK2, X2, h2⟩ := leaf_wu_huxley_psi_short_low_lower η C hη hηle hC
    obtain ⟨K3, hK3, X3, h3⟩ := leaf_wu_huxley_psi_short_high_upper η C hη hηle hC
    obtain ⟨K4, hK4, X4, h4⟩ := leaf_wu_huxley_psi_short_high_lower η C hη hηle hC
    refine ⟨K1 + K2 + K3 + K4, by linarith, max (max (max X1 X2) (max X3 X4)) 2, ?_⟩
    intro X hX H hH1 hH2
    have hX1 : X1 ≤ X := by
      have a : X1 ≤ max X1 X2 := le_max_left X1 X2
      have b : max X1 X2 ≤ max (max X1 X2) (max X3 X4) :=
        le_max_left (max X1 X2) (max X3 X4)
      have c : max (max X1 X2) (max X3 X4) ≤ max (max (max X1 X2) (max X3 X4)) 2 :=
        le_max_left (max (max X1 X2) (max X3 X4)) 2
      exact (a.trans b).trans (c.trans hX)
    have hX2 : X2 ≤ X := by
      have a : X2 ≤ max X1 X2 := le_max_right X1 X2
      have b : max X1 X2 ≤ max (max X1 X2) (max X3 X4) :=
        le_max_left (max X1 X2) (max X3 X4)
      have c : max (max X1 X2) (max X3 X4) ≤ max (max (max X1 X2) (max X3 X4)) 2 :=
        le_max_left (max (max X1 X2) (max X3 X4)) 2
      exact (a.trans b).trans (c.trans hX)
    have hX3 : X3 ≤ X := by
      have a : X3 ≤ max X3 X4 := le_max_left X3 X4
      have b : max X3 X4 ≤ max (max X1 X2) (max X3 X4) :=
        le_max_right (max X1 X2) (max X3 X4)
      have c : max (max X1 X2) (max X3 X4) ≤ max (max (max X1 X2) (max X3 X4)) 2 :=
        le_max_left (max (max X1 X2) (max X3 X4)) 2
      exact (a.trans b).trans (c.trans hX)
    have hX4 : X4 ≤ X := by
      have a : X4 ≤ max X3 X4 := le_max_right X3 X4
      have b : max X3 X4 ≤ max (max X1 X2) (max X3 X4) :=
        le_max_right (max X1 X2) (max X3 X4)
      have c : max (max X1 X2) (max X3 X4) ≤ max (max (max X1 X2) (max X3 X4)) 2 :=
        le_max_left (max (max X1 X2) (max X3 X4)) 2
      exact (a.trans b).trans (c.trans hX)
    have hX2ge : (2 : ℝ) ≤ X := (le_max_right _ _).trans hX
    have hXpos : 0 < X := by linarith
    have hXgt1 : 1 < X := by linarith
    have hlog : 0 < Real.log X := Real.log_pos hXgt1
    have hlogC : 0 < Real.log X ^ C := Real.rpow_pos_of_pos hlog C
    have hHnonneg : 0 ≤ H := le_trans (Real.rpow_nonneg hXpos.le _) hH1
    have hq : 0 ≤ H / Real.log X ^ C := div_nonneg hHnonneg hlogC.le
    by_cases hHle : H ≤ X ^ ((2 : ℝ) / 3)
    · have hu := h1 X hX1 H hH1 hHle
      have hl := h2 X hX2 H hH1 hHle
      have hub : Chebyshev.psi (X + H) - Chebyshev.psi X - H ≤ K1 * (H / Real.log X ^ C) := by
        simpa only [mul_div_assoc] using hu
      have hlb : -(K2 * (H / Real.log X ^ C)) ≤ Chebyshev.psi (X + H) - Chebyshev.psi X - H := by
        simpa only [mul_div_assoc] using hl
      have hres := wuHuxley_abs_le_of_two_sides (x := Chebyshev.psi (X + H) - Chebyshev.psi X - H)
        (q := H / Real.log X ^ C) (K1 := K1) (K2 := K2) (Kc := K1 + K2 + K3 + K4)
        (by linarith) (by linarith) hq hub hlb
      simpa only [mul_div_assoc] using hres
    · have hHge : X ^ ((2 : ℝ) / 3) ≤ H := le_of_lt (lt_of_not_ge hHle)
      have hu := h3 X hX3 H hHge hH2
      have hl := h4 X hX4 H hHge hH2
      have hub : Chebyshev.psi (X + H) - Chebyshev.psi X - H ≤ K3 * (H / Real.log X ^ C) := by
        simpa only [mul_div_assoc] using hu
      have hlb : -(K4 * (H / Real.log X ^ C)) ≤ Chebyshev.psi (X + H) - Chebyshev.psi X - H := by
        simpa only [mul_div_assoc] using hl
      have hres := wuHuxley_abs_le_of_two_sides (x := Chebyshev.psi (X + H) - Chebyshev.psi X - H)
        (q := H / Real.log X ^ C) (K1 := K3) (K2 := K4) (Kc := K1 + K2 + K3 + K4)
        (by linarith) (by linarith) hq hub hlb
      simpa only [mul_div_assoc] using hres
  · have h12pos : (0 : ℝ) < 1 / 12 := by norm_num
    have h12le : (1 : ℝ) / 12 ≤ 1 / 12 := le_rfl
    obtain ⟨K3, hK3, X3, h3⟩ := leaf_wu_huxley_psi_short_high_upper (1 / 12) C h12pos h12le hC
    obtain ⟨K4, hK4, X4, h4⟩ := leaf_wu_huxley_psi_short_high_lower (1 / 12) C h12pos h12le hC
    refine ⟨K3 + K4, by linarith, max (max X3 X4) 2, ?_⟩
    intro X hX H hH1 hH2
    have hX3 : X3 ≤ X := by
      have a : X3 ≤ max X3 X4 := le_max_left X3 X4
      have b : max X3 X4 ≤ max (max X3 X4) 2 := le_max_left (max X3 X4) 2
      exact (a.trans b).trans hX
    have hX4 : X4 ≤ X := by
      have a : X4 ≤ max X3 X4 := le_max_right X3 X4
      have b : max X3 X4 ≤ max (max X3 X4) 2 := le_max_left (max X3 X4) 2
      exact (a.trans b).trans hX
    have hX2ge : (2 : ℝ) ≤ X := (le_max_right _ _).trans hX
    have hXpos : 0 < X := by linarith
    have hXgt1 : 1 < X := by linarith
    have hlog : 0 < Real.log X := Real.log_pos hXgt1
    have hlogC : 0 < Real.log X ^ C := Real.rpow_pos_of_pos hlog C
    have hHnonneg : 0 ≤ H := le_trans (Real.rpow_nonneg hXpos.le _) hH1
    have hq : 0 ≤ H / Real.log X ^ C := div_nonneg hHnonneg hlogC.le
    have hpow : X ^ ((2 : ℝ) / 3) ≤ X ^ (7 / 12 + η) :=
      Real.rpow_le_rpow_of_exponent_le hXgt1.le (by linarith)
    have hHge : X ^ ((2 : ℝ) / 3) ≤ H := hpow.trans hH1
    have hu := h3 X hX3 H hHge hH2
    have hl := h4 X hX4 H hHge hH2
    have hub : Chebyshev.psi (X + H) - Chebyshev.psi X - H ≤ K3 * (H / Real.log X ^ C) := by
      simpa only [mul_div_assoc] using hu
    have hlb : -(K4 * (H / Real.log X ^ C)) ≤ Chebyshev.psi (X + H) - Chebyshev.psi X - H := by
      simpa only [mul_div_assoc] using hl
    have hres := wuHuxley_abs_le_of_two_sides (x := Chebyshev.psi (X + H) - Chebyshev.psi X - H)
      (q := H / Real.log X ^ C) (K1 := K3) (K2 := K4) (Kc := K3 + K4)
      (by linarith) (by linarith) hq hub hlb
    simpa only [mul_div_assoc] using hres

end LeanLab.Cai2002
