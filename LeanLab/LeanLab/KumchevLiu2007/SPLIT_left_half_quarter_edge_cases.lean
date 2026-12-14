import LeanLab.KumchevLiu2007.SPLIT_left_half_middle_H_quarters
import LeanLab.KumchevLiu2007.Prep1122KLLemma34Cases
import LeanLab.KumchevLiu2007.SPLIT_left_half_quarter_edge_lemmas
import LeanLab.KumchevLiu2007.Lemma34Case3General1122
/-
Kumchev and Liu 2007, P0088. Split of the LEAF quarter_piece_edge, the window cut at
n^2 < Y by I2 of display (5) on [Y - H/4, Y], along the proof of Lemma 3.4 on pages 11
and 12: the Moebius expansion of Phi, the dyadic cut of d, and display 42 in the three
cases. Here x = Y/2 scale, y = H/4, L = log X. burst-20261212 S1-p2.
AI wrote the Lean code. Goldbach is open.
-/

namespace LeanLab.KumchevLiu2007.Eq33RouteD.SixthQuartersByH1122.SixthSplit

open Real Complex MeasureTheory LeanLab.KumchevLiu2007 Task556a LeanLab.KumchevLiu2007.Eq33RouteD
open scoped BigOperators Topology
attribute [local instance] Classical.propDecidable

/-- PROVED. P0088 page 11, Case 1 and Case 2: the sum of mu of d over the admissible divisors
d of n near D is the sum over all divisors m of n of the coefficient a_m equal to mu of m on
the admissible m near D and 0 elsewhere, the a_m of Lemmas 3.1 and 3.2 with M = D. -/
theorem edge_coef_eq (z D : ℝ) (n : ℕ) :
    (∑ d ∈ (n.divisors.filter
        (fun d : ℕ => Squarefree d ∧ ∀ p : ℕ, p.Prime → p ∣ d → (p : ℝ) < z)).filter
        (fun d : ℕ => D ≤ (d : ℝ) ∧ (d : ℝ) < 2 * D),
      ((ArithmeticFunction.moebius d : ℤ) : ℂ)) =
    ∑ m ∈ n.divisors, (if (Squarefree m ∧ ∀ p : ℕ, p.Prime → p ∣ m → (p : ℝ) < z) ∧
        (D ≤ (m : ℝ) ∧ (m : ℝ) < 2 * D)
      then ((ArithmeticFunction.moebius m : ℤ) : ℂ) else 0) := by
  rw [Finset.filter_filter, Finset.sum_filter]

/-- PROVED. The coefficient of edge_coef_eq is bounded by tau(m), as |mu| <= 1 and m is
squarefree, so nonzero, where it is nonzero, and vanishes off M = D <= m < 2D. -/
theorem edge_coef_bound (z D : ℝ) (m : ℕ) :
    ‖(if (Squarefree m ∧ ∀ p : ℕ, p.Prime → p ∣ m → (p : ℝ) < z) ∧
        (D ≤ (m : ℝ) ∧ (m : ℝ) < 2 * D)
      then ((ArithmeticFunction.moebius m : ℤ) : ℂ) else 0)‖ ≤ (m.divisors.card : ℝ) ∧
    ((if (Squarefree m ∧ ∀ p : ℕ, p.Prime → p ∣ m → (p : ℝ) < z) ∧
        (D ≤ (m : ℝ) ∧ (m : ℝ) < 2 * D)
      then ((ArithmeticFunction.moebius m : ℤ) : ℂ) else 0) ≠ 0 →
      D ≤ (m : ℝ) ∧ (m : ℝ) < 2 * D) := by
  constructor
  · split_ifs with h
    · have hm0 : m ≠ 0 := by
        rintro rfl
        exact not_squarefree_zero h.1.1
      have h1 : (1 : ℝ) ≤ (m.divisors.card : ℝ) := by
        have : 0 < m.divisors.card := Finset.card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr hm0⟩
        exact_mod_cast this
      rw [Complex.norm_intCast]
      exact le_trans (by exact_mod_cast ArithmeticFunction.abs_moebius_le_one) h1
    · simp
  · intro hne
    by_contra hc
    exact hne (by rw [if_neg fun h => hc h.2])

/-- Formerly a LEAF; PROVED in burst-20261212 S1-p3 from the LEAF edge_lemma31, the paper's
reduction of Case 1 to Lemma 3.1 with a_m = mu(m) on the admissible m near D. P0088 page 11, display 42 in Case 1, D at most L^B, for M = 1 and a_1 = 1 with
n = kd, on the edge [Y - H/4, Y] where the window is cut at n^2 < Y by I2 of display (5),
y = H/4. The paper derives Case 1 from Lemma 3.1 with the convolution b_r of mu of d over
d near D, d dividing Pi of z. Class HARD. CITED-LEFT on Lemma 3.1, Kumchev reference 14. -/
theorem edge_case_one (A : ℝ) (hA : 0 < A) :
    ∃ B0 : ℝ, 0 < B0 ∧ ∀ B : ℝ, B0 ≤ B → ∀ ε : ℝ, 0 < ε →
      ∃ C X0 : ℝ, 0 < C ∧ 2 ≤ X0 ∧ ∀ X H : ℝ,
        X0 ≤ X → X ^ (7 / 18 + ε) ≤ H → H ≤ X ^ (1 - ε) →
        windowY X ε / 4 < H → H < windowY X ε →
        ∀ α : ℝ, ∀ q : ℕ, ∀ a : ℤ, IsCoprime a (q : ℤ) →
        Real.log X ^ B < (q : ℝ) → (q : ℝ) ≤ H / Real.log X ^ B →
        |(q : ℝ) * α - a| < (H / Real.log X ^ B)⁻¹ →
        ∀ z : ℝ, 2 < z → z ≤ windowY X ε ^ (1 / 6 + ε / 2) →
        ∀ D : ℝ, 1 ≤ D → D ≤ Real.log X ^ B →
        (∫ s in (windowY X ε - H / 4)..(windowY X ε),
          ‖∑ n ∈ (squareWindow (windowY X ε)).filter
              (fun n : ℕ => s < (n : ℝ) ^ 2 ∧ (n : ℝ) ^ 2 ≤ s + H / 4),
            (∑ d ∈ (n.divisors.filter
                (fun d : ℕ => Squarefree d ∧ ∀ p : ℕ, p.Prime → p ∣ d → (p : ℝ) < z)).filter
                (fun d : ℕ => D ≤ (d : ℝ) ∧ (d : ℝ) < 2 * D),
              ((ArithmeticFunction.moebius d : ℤ) : ℂ)) *
            fourier ((n ^ 2 : ℕ) : ℤ) (α : AddCircle (1 : ℝ))‖ ^ 2) ≤
            C * H ^ 2 / Real.log X ^ A := by
  obtain ⟨B0, hB0, h⟩ := edge_lemma31 A hA
  refine ⟨B0, hB0, fun B hB ε hε => ?_⟩
  obtain ⟨C, X0, hC, hX0, k⟩ := h B hB ε hε
  refine ⟨C, X0, hC, hX0, ?_⟩
  intro X H hX hH hHU hlo hhi α q a hcop hqP hqQ hclose z hz2 hz D hD1 hD2
  have hk := k X H hX hH hHU hlo hhi α q a hcop hqP hqQ hclose D hD1 hD2
    (fun m => if (Squarefree m ∧ ∀ p : ℕ, p.Prime → p ∣ m → (p : ℝ) < z) ∧
        (D ≤ (m : ℝ) ∧ (m : ℝ) < 2 * D)
      then ((ArithmeticFunction.moebius m : ℤ) : ℂ) else 0)
    (fun m => (edge_coef_bound z D m).1) (fun m => (edge_coef_bound z D m).2)
  refine le_trans (le_of_eq ?_) hk
  refine intervalIntegral.integral_congr fun s _ => ?_
  rw [Finset.sum_congr rfl fun n _ => by rw [edge_coef_eq z D n]]

/-- Formerly a LEAF; PROVED in burst-20261212 S1-p3 from the LEAF edge_lemma32, the paper's
reduction of Case 2 to Lemma 3.2 with a_m = mu(m) on the admissible m near D and b_k = 1. P0088 page 11, display 42 in Case 2, D from L^B to y Y^(-1/2) L^(-B), for M = 1
and a_1 = 1 with n = kd, on the edge [Y - H/4, Y] where the window is cut at n^2 < Y by I2
of display (5), y = H/4. The paper derives Case 2 from Lemma 3.2 with coefficients mu of d
on d near D, d dividing Pi of z, and b_r = 1. Class HARD. CITED-LEFT on Lemma 3.2,
Kumchev reference 14. -/
theorem edge_case_two (A : ℝ) (hA : 0 < A) :
    ∃ B0 : ℝ, 0 < B0 ∧ ∀ B : ℝ, B0 ≤ B → ∀ ε : ℝ, 0 < ε →
      ∃ C X0 : ℝ, 0 < C ∧ 2 ≤ X0 ∧ ∀ X H : ℝ,
        X0 ≤ X → X ^ (7 / 18 + ε) ≤ H → H ≤ X ^ (1 - ε) →
        windowY X ε / 4 < H → H < windowY X ε →
        ∀ α : ℝ, ∀ q : ℕ, ∀ a : ℤ, IsCoprime a (q : ℤ) →
        Real.log X ^ B < (q : ℝ) → (q : ℝ) ≤ H / Real.log X ^ B →
        |(q : ℝ) * α - a| < (H / Real.log X ^ B)⁻¹ →
        ∀ z : ℝ, 2 < z → z ≤ windowY X ε ^ (1 / 6 + ε / 2) →
        ∀ D : ℝ, Real.log X ^ B ≤ D → D ≤ H / 4 / Real.sqrt (windowY X ε) / Real.log X ^ B →
        (∫ s in (windowY X ε - H / 4)..(windowY X ε),
          ‖∑ n ∈ (squareWindow (windowY X ε)).filter
              (fun n : ℕ => s < (n : ℝ) ^ 2 ∧ (n : ℝ) ^ 2 ≤ s + H / 4),
            (∑ d ∈ (n.divisors.filter
                (fun d : ℕ => Squarefree d ∧ ∀ p : ℕ, p.Prime → p ∣ d → (p : ℝ) < z)).filter
                (fun d : ℕ => D ≤ (d : ℝ) ∧ (d : ℝ) < 2 * D),
              ((ArithmeticFunction.moebius d : ℤ) : ℂ)) *
            fourier ((n ^ 2 : ℕ) : ℤ) (α : AddCircle (1 : ℝ))‖ ^ 2) ≤
            C * H ^ 2 / Real.log X ^ A := by
  obtain ⟨B0, hB0, h⟩ := edge_lemma32 A hA
  refine ⟨B0, hB0, fun B hB ε hε => ?_⟩
  obtain ⟨C, X0, hC, hX0, k⟩ := h B hB ε hε
  refine ⟨C, X0, hC, hX0, ?_⟩
  intro X H hX hH hHU hlo hhi α q a hcop hqP hqQ hclose z hz2 hz D hD1 hD2
  have hk := k X H hX hH hHU hlo hhi α q a hcop hqP hqQ hclose D hD1 hD2
    (fun m => if (Squarefree m ∧ ∀ p : ℕ, p.Prime → p ∣ m → (p : ℝ) < z) ∧
        (D ≤ (m : ℝ) ∧ (m : ℝ) < 2 * D)
      then ((ArithmeticFunction.moebius m : ℤ) : ℂ) else 0)
    (fun m => (edge_coef_bound z D m).1) (fun m => (edge_coef_bound z D m).2)
    (fun _ => (1 : ℂ)) (fun k hk => by
      have : 0 < k.divisors.card := Finset.card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr (by omega)⟩
      simpa using (show (1 : ℝ) ≤ (k.divisors.card : ℝ) by exact_mod_cast this))
  refine le_trans (le_of_eq ?_) hk
  refine intervalIntegral.integral_congr fun s _ => ?_
  try simp only [mul_one]
  rw [Finset.sum_congr rfl fun n _ => by rw [edge_coef_eq z D n]]

set_option maxHeartbeats 1000000 in
/-- Formerly a LEAF; PROVED in burst-20261212 S1-p4 from the LEAFs edge_case3_lemma33 and
edge_lemma32_tau, with the factorisation of page 12 PROVED as
Lemma34Case3General1122.block_eq_case3, as in Lemma34Case3General1122.case_three_of_leaves.
P0088 pages 11 and 12, display 42 in Case 3, D at least V = y Y^(-1/2) L^(-B),
for M = 1 and a_1 = 1 with n = kd, on the edge [Y - H/4, Y] where the window is cut at
n^2 < Y by I2 of display (5), y = H/4. The paper factors d = p1 ... pr at the unique s with
L^B at most z^(-1) V at most p1 ... ps at most V at most p1 ... ps+1, removes the conditions
by Lemma 3.3 and ends with Lemma 3.2 in u = mkp'd2 and v = pd1. Class HARD. CITED-LEFT on
Lemma 3.3, Kumchev reference 12 Lemma 2.7, and Lemma 3.2, Kumchev reference 14. -/
theorem edge_case_three (A : ℝ) (hA : 0 < A) :
    ∃ B0 : ℝ, 0 < B0 ∧ ∀ B : ℝ, B0 ≤ B → ∀ ε : ℝ, 0 < ε →
      ∃ C X0 : ℝ, 0 < C ∧ 2 ≤ X0 ∧ ∀ X H : ℝ,
        X0 ≤ X → X ^ (7 / 18 + ε) ≤ H → H ≤ X ^ (1 - ε) →
        windowY X ε / 4 < H → H < windowY X ε →
        ∀ α : ℝ, ∀ q : ℕ, ∀ a : ℤ, IsCoprime a (q : ℤ) →
        Real.log X ^ B < (q : ℝ) → (q : ℝ) ≤ H / Real.log X ^ B →
        |(q : ℝ) * α - a| < (H / Real.log X ^ B)⁻¹ →
        ∀ z : ℝ, 2 < z → z ≤ windowY X ε ^ (1 / 6 + ε / 2) →
        ∀ D : ℝ, H / 4 / Real.sqrt (windowY X ε) / Real.log X ^ B ≤ D →
        (∫ s in (windowY X ε - H / 4)..(windowY X ε),
          ‖∑ n ∈ (squareWindow (windowY X ε)).filter
              (fun n : ℕ => s < (n : ℝ) ^ 2 ∧ (n : ℝ) ^ 2 ≤ s + H / 4),
            (∑ d ∈ (n.divisors.filter
                (fun d : ℕ => Squarefree d ∧ ∀ p : ℕ, p.Prime → p ∣ d → (p : ℝ) < z)).filter
                (fun d : ℕ => D ≤ (d : ℝ) ∧ (d : ℝ) < 2 * D),
              ((ArithmeticFunction.moebius d : ℤ) : ℂ)) *
            fourier ((n ^ 2 : ℕ) : ℤ) (α : AddCircle (1 : ℝ))‖ ^ 2) ≤
            C * H ^ 2 / Real.log X ^ A := by
  obtain ⟨c0, hc0, hl⟩ := edge_case3_lemma33
  obtain ⟨B1, hB1, h32⟩ := edge_lemma32_tau (A + c0) c0 (by linarith) hc0
  refine ⟨B1, hB1, fun B hB ε hε => ?_⟩
  have hBpos : 0 < B := hB1.trans_le hB
  obtain ⟨C, X1, hC, hX1, k32⟩ := h32 B hB ε hε
  obtain ⟨X2, hX2, kl⟩ := hl B hBpos ε hε
  obtain ⟨T1, hT1⟩ := Filter.eventually_atTop.mp
    ((isLittleO_log_rpow_rpow_atTop (A + c0) (by norm_num : (0 : ℝ) < 7 / 9)).bound
      (by norm_num : (0 : ℝ) < 1))
  obtain ⟨T2, hT2⟩ := Filter.eventually_atTop.mp
    ((isLittleO_log_rpow_rpow_atTop B (by norm_num : (0 : ℝ) < 7 / 24)).bound
      (by norm_num : (0 : ℝ) < 1 / 16))
  refine ⟨C + 1, max X1 (max X2 (max T1 (max T2 3))), by linarith,
    hX1.trans (le_max_left _ _), ?_⟩
  intro X H hX hH hHU hlo hhi α q a hcop hqP hqQ hclose z hz2 hz D hVD
  have hX1' : X1 ≤ X := (le_max_left _ _).trans hX
  have hX2' : X2 ≤ X := ((le_max_left _ _).trans (le_max_right _ _)).trans hX
  have hXT1 : T1 ≤ X :=
    (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hX
  have hXT2 : T2 ≤ X := ((((le_max_left _ _).trans (le_max_right _ _)).trans
    (le_max_right _ _)).trans (le_max_right _ _)).trans hX
  have hX3 : 3 ≤ X := ((((le_max_right _ _).trans (le_max_right _ _)).trans
    (le_max_right _ _)).trans (le_max_right _ _)).trans hX
  have hX0 : 0 < X := by linarith
  have hX1r : 1 ≤ X := by linarith
  have hL1 : 1 ≤ Real.log X := by
    rw [Real.le_log_iff_exp_le hX0]
    linarith [Real.exp_one_lt_d9]
  have hL : 0 < Real.log X := by linarith
  have hLB : 0 < Real.log X ^ B := Real.rpow_pos_of_pos hL B
  set Y := windowY X ε with hYdef
  have hYeq : Y = X ^ (7 / 12 + ε / 2) := rfl
  have hY0 : 0 < Y := Real.rpow_pos_of_pos hX0 _
  have hH0 : 0 < H := by linarith
  -- V = (H/4) Y^(-1/2) L^(-B) is above 1
  have hsqY : X ^ (7 / 24 : ℝ) ≤ Real.sqrt Y := by
    have h1 : X ^ (7 / 12 : ℝ) ≤ Y := by
      rw [hYeq]; exact Real.rpow_le_rpow_of_exponent_le hX1r (by linarith)
    have h2 : Real.sqrt (X ^ (7 / 12 : ℝ)) = X ^ (7 / 24 : ℝ) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hX0.le]; norm_num
    rw [← h2]; exact Real.sqrt_le_sqrt h1
  have hsY0 : 0 < Real.sqrt Y := Real.sqrt_pos.mpr hY0
  have hLBsmall : 16 * Real.log X ^ B ≤ X ^ (7 / 24 : ℝ) := by
    have h0 := hT2 X hXT2
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hLB,
      abs_of_pos (Real.rpow_pos_of_pos hX0 _)] at h0
    linarith
  have hV1 : 1 < H / 4 / Real.sqrt Y / Real.log X ^ B := by
    rw [lt_div_iff₀ hLB, one_mul, lt_div_iff₀ hsY0]
    have hYY : Real.sqrt Y * Real.sqrt Y = Y := Real.mul_self_sqrt hY0.le
    nlinarith
  have hrw : (∫ s in (Y - H / 4)..Y,
      ‖∑ n ∈ (squareWindow Y).filter
          (fun n : ℕ => s < (n : ℝ) ^ 2 ∧ (n : ℝ) ^ 2 ≤ s + H / 4),
        (∑ d ∈ (n.divisors.filter
            (fun d : ℕ => Squarefree d ∧ ∀ p : ℕ, p.Prime → p ∣ d → (p : ℝ) < z)).filter
            (fun d : ℕ => D ≤ (d : ℝ) ∧ (d : ℝ) < 2 * D),
          ((ArithmeticFunction.moebius d : ℤ) : ℂ)) *
        fourier ((n ^ 2 : ℕ) : ℤ) (α : AddCircle (1 : ℝ))‖ ^ 2) =
      ∫ s in (Y - H / 4)..Y,
      ‖∑ n ∈ (squareWindow Y).filter
          (fun n : ℕ => s < (n : ℝ) ^ 2 ∧ (n : ℝ) ^ 2 ≤ s + H / 4),
        (∑ e ∈ n.divisors, ∑ f ∈ (n / e).divisors,
          if (Squarefree e ∧ Squarefree f ∧
              (∀ p : ℕ, p.Prime → p ∣ e * f → (p : ℝ) < z) ∧
              (∀ p q : ℕ, p.Prime → q.Prime → p ∣ e → q ∣ f → q < p) ∧
              D ≤ ((e * f : ℕ) : ℝ) ∧ ((e * f : ℕ) : ℝ) < 2 * D ∧
              (e : ℝ) < H / 4 / Real.sqrt Y / Real.log X ^ B ∧
              ∃ q : ℕ, q.Prime ∧ q ∣ f ∧ H / 4 / Real.sqrt Y / Real.log X ^ B ≤ (e : ℝ) * q)
          then ((ArithmeticFunction.moebius e : ℤ) : ℂ) *
            ((ArithmeticFunction.moebius f : ℤ) : ℂ)
          else 0) *
        fourier ((n ^ 2 : ℕ) : ℤ) (α : AddCircle (1 : ℝ))‖ ^ 2 := by
    refine intervalIntegral.integral_congr fun s _ => ?_
    rw [Finset.sum_congr rfl fun n _ => by
      rw [Lemma34Case3General1122.block_eq_case3 z _ D hV1 hVD n]]
  rw [hrw]
  obtain ⟨M, hM1, hM2, am, bk, ham, hsupp, hbk, hb⟩ := kl X H hX2' hH hHU hlo hhi α z hz2 hz D hVD
  have h32x := k32 X H hX1' hH hHU hlo hhi α q a hcop hqP hqQ hclose M hM1 hM2 am ham hsupp bk hbk
  have hLc0 : 0 ≤ Real.log X ^ c0 := (Real.rpow_pos_of_pos hL c0).le
  have hLA : 0 < Real.log X ^ A := Real.rpow_pos_of_pos hL A
  have hsplit : Real.log X ^ (A + c0) = Real.log X ^ A * Real.log X ^ c0 :=
    Real.rpow_add hL A c0
  have hbig : Real.log X ^ (A + c0) ≤ X ^ (7 / 9 : ℝ) := by
    have h0 := hT1 X hXT1
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hL _),
      abs_of_pos (Real.rpow_pos_of_pos hX0 _), one_mul] at h0
    exact h0
  have hH2 : X ^ (7 / 9 : ℝ) ≤ H ^ 2 := by
    have h1 : X ^ (7 / 18 : ℝ) ≤ H :=
      (Real.rpow_le_rpow_of_exponent_le hX1r (by linarith)).trans hH
    have h2 : X ^ (7 / 9 : ℝ) = (X ^ (7 / 18 : ℝ)) ^ 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hX0.le]; norm_num
    rw [h2]
    exact pow_le_pow_left₀ (Real.rpow_nonneg hX0.le _) h1 2
  have herr : Real.log X ^ c0 ≤ H ^ 2 / Real.log X ^ A := by
    rw [le_div_iff₀ hLA]
    nlinarith
  have hmain : Real.log X ^ c0 * (C * H ^ 2 / Real.log X ^ (A + c0)) =
      C * H ^ 2 / Real.log X ^ A := by
    rw [hsplit]
    have hc0' : 0 < Real.log X ^ c0 := Real.rpow_pos_of_pos hL c0
    field_simp
  calc _ ≤ _ := hb
    _ ≤ Real.log X ^ c0 * (C * H ^ 2 / Real.log X ^ (A + c0)) + H ^ 2 / Real.log X ^ A :=
        add_le_add (mul_le_mul_of_nonneg_left h32x hLc0) herr
    _ = (C + 1) * H ^ 2 / Real.log X ^ A := by rw [hmain]; ring

end LeanLab.KumchevLiu2007.Eq33RouteD.SixthQuartersByH1122.SixthSplit

#print axioms LeanLab.KumchevLiu2007.Eq33RouteD.SixthQuartersByH1122.SixthSplit.edge_case_one
#print axioms LeanLab.KumchevLiu2007.Eq33RouteD.SixthQuartersByH1122.SixthSplit.edge_case_two
#print axioms LeanLab.KumchevLiu2007.Eq33RouteD.SixthQuartersByH1122.SixthSplit.edge_coef_eq
#print axioms LeanLab.KumchevLiu2007.Eq33RouteD.SixthQuartersByH1122.SixthSplit.edge_coef_bound
#print axioms LeanLab.KumchevLiu2007.Eq33RouteD.SixthQuartersByH1122.SixthSplit.edge_case_three
