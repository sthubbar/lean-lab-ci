/-
Split of `leaf_lemma32_tau_right` into elementary parameter leaves and the
analytic quadratic mean-square estimate on the right half window [Y / 2, Y].
The assembly has no sorry of its own.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.KumchevLiu2007.SPLIT_leaf_case3_block_right
import LeanLab.KumchevLiu2007.TypeTwoSquareWindow788

namespace LeanLab.KumchevLiu2007.Eq33RouteD

open Real Complex MeasureTheory LeanLab.KumchevLiu2007 Task556a
open scoped BigOperators Topology ArithmeticFunction
attribute [local instance] Classical.propDecidable

/-- LEAF: the lower and upper power bounds on the interval length force the
exponent parameter ε to be at most 11/36. -/
theorem leaf_lemma32_tau_right_epsilon_upper {X H ε : ℝ} (hX : 1 < X)
    (hlow : X ^ (7 / 18 + ε) ≤ H) (hhigh : H ≤ X ^ (1 - ε)) :
    ε ≤ 11 / 36 := by
  have he := (Real.rpow_le_rpow_left_iff hX).mp (hlow.trans hhigh)
  linarith

/-- LEAF: the upper power bound on the interval length implies H ≤ X. -/
theorem leaf_lemma32_tau_right_H_le_X {X H ε : ℝ} (hX : 1 ≤ X) (hε : 0 < ε)
    (hhigh : H ≤ X ^ (1 - ε)) :
    H ≤ X := by
  calc
    H ≤ X ^ (1 - ε) := hhigh
    _ ≤ X ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hX (by linarith)
    _ = X := Real.rpow_one X

/-- LEAF: the exponent ceiling shows that the square-window scale is at most
the original scale X. -/
theorem leaf_lemma32_tau_right_windowY_le_X {X ε : ℝ} (hX : 1 ≤ X)
    (hε : ε ≤ 11 / 36) :
    windowY X ε ≤ X := by
  simpa only [windowY, Real.rpow_one] using
    (Real.rpow_le_rpow_of_exponent_le hX
      (show 7 / 12 + ε / 2 ≤ (1 : ℝ) by linarith))

/-- LEAF: the square-window scale is at least one. -/
theorem leaf_lemma32_tau_right_one_le_windowY {X ε : ℝ} (hX : 1 ≤ X) (hε : 0 < ε) :
    1 ≤ windowY X ε := by
  exact Real.one_le_rpow (by linarith) (by linarith)

/-- LEAF: division by the positive denominator converts the proximity
|q α - v| < Q⁻¹ into the rational approximation |α - v / q| < 1 / q². -/
theorem leaf_lemma32_tau_right_rational_approx {α Q : ℝ} {q : ℕ} {v : ℤ}
    (hq : 0 < q) (hqQ : (q : ℝ) ≤ Q) (hclose : |(q : ℝ) * α - v| < Q⁻¹) :
    |α - (v : ℝ) / (q : ℝ)| < 1 / (q : ℝ) ^ 2 := by
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have hQ : 0 < Q := lt_of_lt_of_le hq' hqQ
  have h1 : α - (v : ℝ) / (q : ℝ) = ((q : ℝ) * α - v) / q := by
    field_simp
  rw [h1, abs_div, abs_of_pos hq', div_lt_iff₀ hq']
  have h2 : Q⁻¹ ≤ (q : ℝ)⁻¹ := inv_anti₀ hq' hqQ
  have h3 : 1 / (q : ℝ) ^ 2 * q = (q : ℝ)⁻¹ := by
    field_simp
  rw [h3]
  exact lt_of_lt_of_le hclose h2

/-- LEAF: a coefficient bounded by one is bounded by the c-th power of the
divisor count at every nonzero index. -/
theorem leaf_lemma32_tau_right_a_bound {c : ℕ} {a : ℕ → ℂ}
    (ha : ∀ m : ℕ, ‖a m‖ ≤ 1) (n : ℕ) (hn : n ≠ 0) :
    ‖a n‖ ≤ (n.divisors.card : ℝ) ^ c := by
  have hτ : (1 : ℝ) ≤ n.divisors.card := by
    exact_mod_cast (show 1 ≤ n.divisors.card from
      Finset.card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr hn⟩)
  exact (ha n).trans (one_le_pow₀ hτ)

/-- LEAF: the analytic quadratic mean-square estimate on the right half
window [Y / 2, Y] of the square window of scale Y, for divisor-bounded
coefficients. -/
theorem leaf_lemma32_tau_right_energy (A : ℝ) (hA : 0 < A) (c : ℕ) :
    ∃ B0 C : ℝ, 0 < B0 ∧ 0 < C ∧
      ∀ B : ℝ, B0 ≤ B → ∀ X Y H α R : ℝ,
        4 ≤ X → 3 ≤ Real.log X → 1 ≤ Y → Y ≤ X →
        0 ≤ H → H ≤ X →
        ∀ q : ℕ, ∀ v : ℤ, IsCoprime v (q : ℤ) →
        Real.log X ^ B ≤ (q : ℝ) → (q : ℝ) ≤ H / Real.log X ^ B →
        |α - (v : ℝ) / (q : ℝ)| ≤ 1 / (q : ℝ) ^ 2 →
        Real.log X ^ B ≤ R → R ≤ H / Real.sqrt (Y / 2) / Real.log X ^ B →
        ∀ a b : ℕ → ℂ,
          (∀ n : ℕ, n ≠ 0 → ‖a n‖ ≤ (n.divisors.card : ℝ) ^ c) →
          (∀ n : ℕ, n ≠ 0 → ‖b n‖ ≤ (n.divisors.card : ℝ) ^ c) →
          (∫ t in (Y / 2)..Y,
            ‖∑ n ∈ (squareWindow Y).filter
                (fun n : ℕ => t < (n : ℝ) ^ 2 ∧ (n : ℝ) ^ 2 ≤ t + H),
              (∑ m ∈ n.divisors.filter
                  (fun m : ℕ => R ≤ (m : ℝ) ∧ (m : ℝ) < 2 * R),
                a m * b (n / m)) *
              fourier ((n ^ 2 : ℕ) : ℤ) (α : AddCircle (1 : ℝ))‖ ^ 2) ≤
            C * H ^ 2 / Real.log X ^ A := by
  obtain ⟨B0, C, hB0, hC, h⟩ :=
    LeanLab.KumchevLiu2007.BlockSplit628.type_two_square_window_energy c A hA
  refine ⟨B0, C, hB0, hC, ?_⟩
  intro B hB X Y H α R hX hLX hY hYX hH hHX q v hcop hqlo hqhi hα hRlo hRhi a b ha hb
  have hmain := h B hB X Y (Y / 2) H α R hX hLX hY hYX
    (by linarith) (by linarith) hH hHX q v hcop hqlo hqhi hα hRlo hRhi a b ha hb
  simpa only [LeanLab.KumchevLiu2007.BlockSplit628.quadraticEnergy,
    show 2 * (Y / 2) = Y by ring] using hmain

/-- Assembly of `leaf_lemma32_tau_right` from the leaves above. -/
theorem leaf_lemma32_tau_right_split (A : ℝ) (hA : 0 < A) (c : ℕ) :
    ∃ B0 : ℝ, 0 < B0 ∧ ∀ B : ℝ, B0 ≤ B → ∀ ε : ℝ, 0 < ε →
      ∃ C X0 : ℝ, 0 < C ∧ 2 ≤ X0 ∧ ∀ X H : ℝ,
        X0 ≤ X → X ^ (7 / 18 + ε) ≤ H → H ≤ X ^ (1 - ε) →
        ∀ α : ℝ, ∀ q : ℕ, ∀ v : ℤ, IsCoprime v (q : ℤ) →
        Real.log X ^ B < (q : ℝ) → (q : ℝ) ≤ H / Real.log X ^ B →
        |(q : ℝ) * α - v| < (H / Real.log X ^ B)⁻¹ →
        ∀ a b : ℕ → ℂ, (∀ m : ℕ, ‖a m‖ ≤ 1) →
        (∀ k : ℕ, ‖b k‖ ≤ (k.divisors.card : ℝ) ^ c) →
        ∀ M : ℝ, Real.log X ^ B ≤ M →
        M ≤ H / Real.sqrt (windowY X ε / 2) / Real.log X ^ B →
        (∫ t in (windowY X ε / 2)..windowY X ε,
          ‖∑ n ∈ (squareWindow (windowY X ε)).filter
              (fun n : ℕ => t < (n : ℝ) ^ 2 ∧ (n : ℝ) ^ 2 ≤ t + H),
            (∑ m ∈ n.divisors.filter (fun m : ℕ => M ≤ (m : ℝ) ∧ (m : ℝ) < 2 * M),
                a m * b (n / m)) *
              fourier ((n ^ 2 : ℕ) : ℤ) (α : AddCircle (1 : ℝ))‖ ^ 2) ≤
            C * H ^ 2 / Real.log X ^ A := by
  obtain ⟨B0, C, hB0, hC, hE⟩ := leaf_lemma32_tau_right_energy A hA c
  refine ⟨B0, hB0, ?_⟩
  intro B hB ε hε
  refine ⟨C, Real.exp 3, hC, ?_, ?_⟩
  · linarith [Real.add_one_le_exp (3 : ℝ)]
  intro X H hX hlow hhigh α q v hcop hqP hqQ hclose a b ha hb M hMlo hMhi
  have hX4 : 4 ≤ X :=
    (by linarith [Real.add_one_le_exp (3 : ℝ)] : (4 : ℝ) ≤ Real.exp 3).trans hX
  have hX0 : 0 < X := by linarith
  have hLX : 3 ≤ Real.log X := (Real.le_log_iff_exp_le hX0).2 hX
  have hεhi : ε ≤ 11 / 36 :=
    leaf_lemma32_tau_right_epsilon_upper (by linarith) hlow hhigh
  have hY1 : 1 ≤ windowY X ε :=
    leaf_lemma32_tau_right_one_le_windowY (by linarith) hε
  have hYX : windowY X ε ≤ X :=
    leaf_lemma32_tau_right_windowY_le_X (by linarith) hεhi
  have hH0 : 0 ≤ H := (Real.rpow_nonneg hX0.le (7 / 18 + ε)).trans hlow
  have hHX : H ≤ X := leaf_lemma32_tau_right_H_le_X (by linarith) hε hhigh
  have hq : 0 < q := by
    have hpos : 0 < Real.log X ^ B :=
      Real.rpow_pos_of_pos (by linarith : 0 < Real.log X) B
    exact_mod_cast (hpos.trans hqP)
  have hα : |α - (v : ℝ) / (q : ℝ)| ≤ 1 / (q : ℝ) ^ 2 :=
    (leaf_lemma32_tau_right_rational_approx hq hqQ hclose).le
  have ha_div : ∀ n : ℕ, n ≠ 0 → ‖a n‖ ≤ (n.divisors.card : ℝ) ^ c :=
    fun n hn => leaf_lemma32_tau_right_a_bound ha n hn
  have hb_div : ∀ n : ℕ, n ≠ 0 → ‖b n‖ ≤ (n.divisors.card : ℝ) ^ c :=
    fun n _ => hb n
  exact hE B hB X (windowY X ε) H α M hX4 hLX hY1 hYX hH0 hHX
    q v hcop hqP.le hqQ hα hMlo hMhi a b ha_div hb_div

end LeanLab.KumchevLiu2007.Eq33RouteD

#print axioms LeanLab.KumchevLiu2007.Eq33RouteD.leaf_lemma32_tau_right_split
