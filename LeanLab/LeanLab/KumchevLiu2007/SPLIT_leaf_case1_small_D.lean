/-
Kumchev and Liu 2007, P0088, arXiv 0801.0130. SPLIT of
`Eq33RouteD.SplitB.leaf_case1_small_D`, ROUTE BURST S98 burst-20261122,
following Case 1 of the proof of Lemma 3.4 on page 11.

* `leaf_lemma31_window`: P0088 Lemma 3.1 of page 9 for a type I coefficient
  b_r, here in the window form of the parent with x = Y, y = H, c = 1.
  LEAF, HARD.
* `leaf_case1_convolution`: the rewriting of display 42 in Case 1 through the
  convolution b_r of the prime indicator and mu(d). Proved here.
* `leaf_case1_conv_bound`: the bound |b_r| at most tau(r) and the support
  r below W 2^(j+1), W = Y^(1/4) L^(-2B). Proved here.

The assembly `leaf_case1_small_D_split` has no sorry of its own. The parent
QUESTION about H above Y stays inside `leaf_lemma31_window`, which keeps the
written range of H; for H at least Y the window condition m^2 at most t + H
is implied by m below the square root of Y, so the integrand equals the y = Y
integrand of Lemma 3.1.

AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.KumchevLiu2007.Eq33RouteD
import LeanLab.KumchevLiu2007.PrimeCofactorDyadic628
import LeanLab.KumchevLiu2007.SecondDyadicBounds870

namespace LeanLab.KumchevLiu2007.Eq33RouteD.SplitB

open Real Complex MeasureTheory LeanLab.KumchevLiu2007 Task556a Eq33RouteD
open scoped BigOperators Topology
attribute [local instance] Classical.propDecidable

/-
Numerics for the Lemma 3.1 leaf. Range: H at least X^(7/18 + eps) is at least
Y^(1/2) = X^(7/24 + eps/4), as Lemma 3.1 asks. Support: r below
2 Y^(1/4) L^(-B), at most Y^(1/4) (log Y)^(-(B - 1)) once L^(-1) at most 1/2,
and log Y at most L = log X, so Lemma 3.1 applies with B - 1 in place of B on
each of the at most 2L dyadic blocks R of r, and Cauchy over the blocks costs
L^2, absorbed by taking A + 2 in Lemma 3.1. Rational approximation: q at most
H L^(-B) and |q alpha - a| below L^B / H give |alpha - a/q| below q^(-2), and
L^B below q gives (log Y)^(B-1) at most q, which is display 41.
-/
/-- LEAF: P0088 Lemma 3.1 of page 9, with x = Y, y = H, c = 1, L = log X,
applied with B - 1 for B on each dyadic block of the coefficient b_r, the
blocks recombined by Cauchy. Here b_r is supported on 1 at most r below
2 Y^(1/4) L^(-B) and bounded by tau(r), and the inner sum over m with r
dividing m is the sum over m = rk of the paper. Class HARD. -/
theorem leaf_lemma31_window (A : ℝ) (hA : 0 < A) :
    ∃ B0 : ℝ, 0 < B0 ∧ ∀ B : ℝ, B0 ≤ B → ∀ ε : ℝ, 0 < ε →
      ∃ C X0 : ℝ, 0 < C ∧ 2 ≤ X0 ∧ ∀ X H : ℝ,
        X0 ≤ X → X ^ (7 / 18 + ε) ≤ H → H ≤ X ^ (1 - ε) →
        ∀ α : ℝ, ∀ q : ℕ, ∀ a : ℤ, IsCoprime a (q : ℤ) →
        Real.log X ^ B < (q : ℝ) → (q : ℝ) ≤ H / Real.log X ^ B →
        |(q : ℝ) * α - a| < (H / Real.log X ^ B)⁻¹ →
        ∀ b : ℕ → ℂ, (∀ r : ℕ, ‖b r‖ ≤ (r.divisors.card : ℝ)) →
        (∀ r : ℕ, b r ≠ 0 → 1 ≤ r ∧
          (r : ℝ) < 2 * windowY X ε ^ (1 / 4 : ℝ) * (Real.log X ^ B) ^ (-1 : ℤ)) →
        (∫ t in windowY X ε / 4..windowY X ε,
          ‖∑ m ∈ (squareWindow (windowY X ε)).filter
              (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + H),
            (∑ r ∈ m.divisors, b r) *
              fourier ((m ^ 2 : ℕ) : ℤ) (α : AddCircle (1 : ℝ))‖ ^ 2) ≤
            C * H ^ 2 / Real.log X ^ A := by
  obtain ⟨B0, K, hB0, hK, h⟩ := BlockSplit628.type_one_weighted_square_blocks (A + 2) (by linarith)
  refine ⟨B0, hB0, fun B hB ε hε => ?_⟩
  by_cases hεhi : ε ≤ 7 / 18
  swap
  · refine ⟨1, 2, by norm_num, by norm_num, ?_⟩
    intro X H hX hlo hhi
    exact False.elim (hεhi ((written_range_epsilon_le (by linarith) hlo hhi).trans (by norm_num)))
  obtain ⟨X0, hX0, hWin⟩ := h B hB ε hε hεhi
  refine ⟨9 * K, max X0 (Real.exp 4), by positivity, hX0.trans (le_max_left _ _), ?_⟩
  intro X H hX hlo hhi α q a hcop hqlo hqhi hclose b hb hbs
  let Y := windowY X ε
  let P : ℝ := Real.log X ^ B
  let E : ℝ := K * H ^ 2 / Real.log X ^ (A + 2)
  have hXe := (le_max_right X0 (Real.exp 4)).trans hX
  have hX3 := (show (3 : ℝ) ≤ Real.exp 4 by linarith [Real.add_one_le_exp (4 : ℝ)]).trans hXe
  have hXpos : 0 < X := by linarith
  have hL4 := (Real.le_log_iff_exp_le hXpos).2 hXe
  have hL : 0 < Real.log X := by linarith
  have hP : 0 < P := Real.rpow_pos_of_pos hL _
  have hP1 : 1 ≤ P := Real.one_le_rpow (by linarith) (hB0.trans_le hB).le
  have hPinv : P ^ (-4 : ℤ) ≤ 1 := by
    rw [zpow_neg, zpow_ofNat]
    exact inv_le_one_of_one_le₀ (one_le_pow₀ hP1)
  have hLo : X ^ (7 / 18 + ε) * P ^ (-4 : ℤ) ≤ H :=
    (mul_le_of_le_one_right (Real.rpow_nonneg hXpos.le _) hPinv).trans hlo
  have hHX : H ≤ X := by
    refine hhi.trans ?_
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ X) (show 1 - ε ≤ 1 by linarith)
  have hYX : Y ≤ X := by
    simpa only [Y, windowY, Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ X)
        (show 7 / 12 + ε / 2 ≤ 1 by linarith)
  have hY : 0 ≤ Y := Real.rpow_nonneg hXpos.le _
  have hab : Y / 4 ≤ Y := by linarith
  have hE : 0 ≤ E := by dsimp [E]; positivity
  have hsum := BlockSplit628.cofactor_typeI_clipped_start b hX3 hYX hab hE
    (fun n hn => (hbs n hn).2)
    (fun R hR hr => hWin X H ((le_max_left _ _).trans hX) hLo hHX α q a hcop hqlo hqhi hclose R hR
      (by
        rw [zpow_neg_one, ← div_eq_mul_inv] at hr
        exact (le_div_iff₀ hP).1 hr) b (fun n _ => hb n))
  refine hsum.trans_eq ?_
  dsimp [E]
  rw [Real.rpow_add hL, Real.rpow_two]
  have hA' := (Real.rpow_pos_of_pos hL A).ne'
  field_simp

/-- Assembly. The exact statement of `leaf_case1_small_D`, from the three
leaves above, with no sorry of its own. -/
theorem leaf_case1_small_D_split (A : ℝ) (hA : 0 < A) :
    ∃ B0 : ℝ, 0 < B0 ∧ ∀ B : ℝ, B0 ≤ B → ∀ ε : ℝ, 0 < ε →
      ∃ C X0 : ℝ, 0 < C ∧ 2 ≤ X0 ∧ ∀ X H : ℝ,
        X0 ≤ X → X ^ (7 / 18 + ε) ≤ H → H ≤ X ^ (1 - ε) →
        ∀ α : ℝ, ∀ q : ℕ, ∀ a : ℤ, IsCoprime a (q : ℤ) →
        Real.log X ^ B < (q : ℝ) → (q : ℝ) ≤ H / Real.log X ^ B →
        |(q : ℝ) * α - a| < (H / Real.log X ^ B)⁻¹ →
        ∀ M : ℝ, 1 ≤ M →
        ∀ j : ℕ, (2 : ℝ) ^ j ≤ Real.log X ^ B →
        (∫ t in windowY X ε / 4..windowY X ε,
          ‖∑ m ∈ (squareWindow (windowY X ε)).filter
              (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + H),
            (∑ p ∈ ((Finset.range (m + 1)).filter (fun p : ℕ => p.Prime ∧
                windowY X ε ^ (1 / 6 + ε / 2) ≤ (p : ℝ) ∧
                (p : ℝ) < windowY X ε ^ (1 / 4 : ℝ) * (Real.log X ^ B) ^ (-2 : ℤ) ∧
                p ∣ m)).filter
                (fun p : ℕ => M ≤ (p : ℝ) ∧ (p : ℝ) < 2 * M),
              ∑ d ∈ ((m / p).divisors.filter (fun d : ℕ => ∀ r : ℕ, r.Prime → r ∣ d →
                (r : ℝ) < windowY X ε ^ (1 / 6 + ε / 2))).filter
                (fun d : ℕ => (2 : ℝ) ^ j ≤ (d : ℝ) ∧ (d : ℝ) < 2 * 2 ^ j),
                ((ArithmeticFunction.moebius d : ℤ) : ℂ)) *
              fourier ((m ^ 2 : ℕ) : ℤ) (α : AddCircle (1 : ℝ))‖ ^ 2) ≤
            C * H ^ 2 / Real.log X ^ A := by
  obtain ⟨B0, hB0, h⟩ := leaf_lemma31_window A hA
  refine ⟨B0, hB0, fun B hB ε hε => ?_⟩
  obtain ⟨C, X0, hC, hX0, k⟩ := h B hB ε hε
  refine ⟨C, X0, hC, hX0, ?_⟩
  intro X H hX hH hHX α q a hcop hqP hqQ hclose M hM j hj
  have hX1 : 1 < X := by linarith
  have hL : 0 < Real.log X := Real.log_pos hX1
  have hLB : 0 < Real.log X ^ B := Real.rpow_pos_of_pos hL B
  set Z : ℝ := windowY X ε ^ (1 / 6 + ε / 2) with hZ
  set W : ℝ := windowY X ε ^ (1 / 4 : ℝ) * (Real.log X ^ B) ^ (-2 : ℤ) with hWdef
  have hY0 : 0 < windowY X ε := by
    unfold windowY
    exact Real.rpow_pos_of_pos (by linarith) _
  have hW : W * (2 * 2 ^ j) ≤
      2 * windowY X ε ^ (1 / 4 : ℝ) * (Real.log X ^ B) ^ (-1 : ℤ) := by
    have hY4 : 0 < windowY X ε ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos hY0 _
    rw [hWdef, zpow_neg, zpow_neg, zpow_ofNat, zpow_one]
    rw [show windowY X ε ^ (1 / 4 : ℝ) * ((Real.log X ^ B) ^ 2)⁻¹ * (2 * 2 ^ j)
        = 2 * windowY X ε ^ (1 / 4 : ℝ) * (Real.log X ^ B)⁻¹ * (2 ^ j / Real.log X ^ B) by
      field_simp]
    have h1 : (2 : ℝ) ^ j / Real.log X ^ B ≤ 1 := (div_le_one hLB).mpr hj
    have h2 : 0 ≤ 2 * windowY X ε ^ (1 / 4 : ℝ) * (Real.log X ^ B)⁻¹ := by positivity
    calc 2 * windowY X ε ^ (1 / 4 : ℝ) * (Real.log X ^ B)⁻¹ * (2 ^ j / Real.log X ^ B)
        ≤ 2 * windowY X ε ^ (1 / 4 : ℝ) * (Real.log X ^ B)⁻¹ * 1 :=
          mul_le_mul_of_nonneg_left h1 h2
      _ = _ := mul_one _
  refine Eq.trans_le ?_ (k X H hX hH hHX α q a hcop hqP hqQ hclose
    (fun r : ℕ => ∑ p ∈ r.divisors.filter (fun p : ℕ => p.Prime ∧
        Z ≤ (p : ℝ) ∧ (p : ℝ) < W ∧ M ≤ (p : ℝ) ∧ (p : ℝ) < 2 * M),
      (if (∀ s : ℕ, s.Prime → s ∣ r / p → (s : ℝ) < Z) ∧
          (2 : ℝ) ^ j ≤ ((r / p : ℕ) : ℝ) ∧ ((r / p : ℕ) : ℝ) < 2 * 2 ^ j
        then ((ArithmeticFunction.moebius (r / p) : ℤ) : ℂ) else 0))
    (fun r => (leaf_case1_conv_bound Z W M j r).1)
    (fun r hr => by
      obtain ⟨h1, h2⟩ := (leaf_case1_conv_bound Z W M j r).2 hr
      exact ⟨h1, h2.trans_le hW⟩))
  congr 1
  funext t
  congr 2
  refine Finset.sum_congr rfl fun m hm => ?_
  have hmw := (Finset.mem_filter.mp (Finset.mem_filter.mp hm).1).2
  have hsq0 : 0 < Real.sqrt (windowY X ε) := Real.sqrt_pos.mpr hY0
  have hm0r : (0 : ℝ) < m := lt_of_lt_of_le (half_pos hsq0) hmw.1
  have hm0 : 0 < m := by exact_mod_cast hm0r
  rw [leaf_case1_convolution Z W M j m hm0]

end LeanLab.KumchevLiu2007.Eq33RouteD.SplitB
