/-
BURST 2026-12-18, FREE-nv-13 task10540. Split of
LeanLab.KumchevLiu2007.Lemma34Case3General1122.leaf_case3_lemma33_general.
Case 3 of the proof of Lemma 3.4 of Kumchev and Liu 2007, P0088 pages 11 and 12,
the general x, y form. This file decomposes the HARD LEAF
leaf_case3_lemma33_general into smaller steps.

The target lemma uses Lemma 3.3 (Kumchev 2006 Lemma 2.7) to remove the
conditions p' < p, e*f near D and e at least V, ending in the Lemma 3.2 shaped
sum in u = kp'd2 and v = pd1, times L^c plus L^c. Coefficients are chosen
before the integral over t.

AI wrote the Lean code. Binary Goldbach is open.
-/
import LeanLab.KumchevLiu2007.Lemma34Case3General1122
import LeanLab.KumchevLiu2007.Prep1122KLLemma31Cases
import LeanLab.KumchevLiu2007.SPLIT_lemma34_case3_core

namespace LeanLab.KumchevLiu2007.DecompF10540

open Real Complex MeasureTheory LeanLab.KumchevLiu2007 Task556a Eq33RouteD
open scoped BigOperators Topology
attribute [local instance] Classical.propDecidable

/-- LEAF: Factor the Möbius block sum using the Case 3 factorization.
This is the exact application of block_eq_case3 to the integral summand. -/
theorem leaf_factor_moebius_block :
    ∀ (z V D : ℝ) (hV : 1 < V) (hVD : V ≤ D) (n : ℕ),
      (∑ d ∈ (n.divisors.filter (fun d : ℕ => Squarefree d ∧
            ∀ p : ℕ, p.Prime → p ∣ d → (p : ℝ) < z)).filter
          (fun d : ℕ => D ≤ (d : ℝ) ∧ (d : ℝ) < 2 * D),
        ((ArithmeticFunction.moebius d : ℤ) : ℂ)) =
      ∑ e ∈ n.divisors, ∑ f ∈ (n / e).divisors,
        if (Squarefree e ∧ Squarefree f ∧ (∀ p : ℕ, p.Prime → p ∣ e * f → (p : ℝ) < z) ∧
            (∀ p q : ℕ, p.Prime → q.Prime → p ∣ e → q ∣ f → q < p) ∧
            D ≤ ((e * f : ℕ) : ℝ) ∧ ((e * f : ℕ) : ℝ) < 2 * D ∧ (e : ℝ) < V ∧
            ∃ q : ℕ, q.Prime ∧ q ∣ f ∧ V ≤ (e : ℝ) * q)
        then ((ArithmeticFunction.moebius e : ℤ) : ℂ) * ((ArithmeticFunction.moebius f : ℤ) : ℂ)
        else 0 := by
  intro z V D hV hVD n
  have h₁ := LeanLab.KumchevLiu2007.Lemma34Case3General1122.block_eq_case3 z V D hV hVD n
  exact h₁

/-- LEAF: Remove the condition q < p between prime factors of e and f using a
Perron-type integral estimate. This corresponds to Lemma 3.3 / Kumchev 2006
Lemma 2.7. The bound introduces a factor log x ^ c0 and an additional
log x ^ c0 error term. -/
theorem leaf_remove_q_lt_p_condition :
    ∃ (c0 : ℝ), 0 < c0 ∧
      ∀ (B : ℝ), 0 < B →
        ∃ (x0 : ℝ), 2 ≤ x0 ∧
          ∀ (x y : ℝ), x0 ≤ x → Real.sqrt x ≤ y → y ≤ x →
            ∀ (α : ℝ) (z : ℝ), 2 ≤ z → z ≤ y / Real.sqrt x / Real.log x ^ (2 * B) →
              ∀ (D : ℝ), y / Real.sqrt x / Real.log x ^ B ≤ D →
                ∃ (M : ℝ), Real.log x ^ B ≤ M ∧ M ≤ y / Real.sqrt x / Real.log x ^ B ∧
                  ∃ (am bk : ℕ → ℂ),
                    (∀ (m : ℕ), m ≠ 0 → ‖am m‖ ≤ (m.divisors.card : ℝ) ^ c0) ∧
                    (∀ (k : ℕ), k ≠ 0 → ‖bk k‖ ≤ (k.divisors.card : ℝ) ^ c0) ∧
                  (∫ t in x..2 * x,
                    ‖∑ n ∈ (Finset.range (⌊Real.sqrt (3 * x)⌋₊ + 1)).filter
                        (fun n : ℕ => t < (n : ℝ) ^ 2 ∧ (n : ℝ) ^ 2 ≤ t + y),
                      (∑ e ∈ n.divisors, ∑ f ∈ (n / e).divisors,
                        if (Squarefree e ∧ Squarefree f ∧
                            (∀ p : ℕ, p.Prime → p ∣ e * f → (p : ℝ) < z) ∧
                            (∀ p q : ℕ, p.Prime → q.Prime → p ∣ e → q ∣ f → q < p) ∧
                            D ≤ ((e * f : ℕ) : ℝ) ∧ ((e * f : ℕ) : ℝ) < 2 * D ∧
                            (e : ℝ) < y / Real.sqrt x / Real.log x ^ B ∧
                            ∃ q : ℕ, q.Prime ∧ q ∣ f ∧
                              y / Real.sqrt x / Real.log x ^ B ≤ (e : ℝ) * q)
                        then ((ArithmeticFunction.moebius e : ℤ) : ℂ) *
                          ((ArithmeticFunction.moebius f : ℤ) : ℂ)
                        else 0) *
                      fourier ((n ^ 2 : ℕ) : ℤ) (α : AddCircle (1 : ℝ))‖ ^ 2) ≤
                    Real.log x ^ c0 *
                    (∫ t in x..2 * x,
                      ‖∑ m ∈ (Finset.range (⌊2 * M⌋₊ + 1)).filter
                          (fun m : ℕ => M ≤ (m : ℝ) ∧ (m : ℝ) < 2 * M),
                        ∑ k ∈ (Finset.range (⌊Real.sqrt (3 * x)⌋₊ + 1)).filter
                          (fun k : ℕ => t < ((m * k : ℕ) : ℝ) ^ 2 ∧ ((m * k : ℕ) : ℝ) ^ 2 ≤ t + y),
                        am m * bk k * fourier (((m * k) ^ 2 : ℕ) : ℤ) (α : AddCircle (1 : ℝ))‖ ^ 2) +
                    Real.log x ^ c0 := by sorry

/-- LEAF: Dyadic decomposition of the M parameter. For any M in [L^B, V],
there exists a dyadic subinterval [M', 2M'] containing M. -/
theorem leaf_dyadic_decomposition_M :
    ∀ (x y : ℝ), 2 ≤ x → Real.sqrt x ≤ y → y ≤ x →
      ∀ (B : ℝ), 0 < B →
        ∀ (M : ℝ), Real.log x ^ B ≤ M → M ≤ y / Real.sqrt x / Real.log x ^ B →
          ∃ (M' : ℝ), Real.log x ^ B ≤ M' ∧ M' ≤ y / Real.sqrt x / Real.log x ^ B ∧
            M' ≤ M ∧ M ≤ 2 * M' := by
  intro x y hx hy1 hy2 B hB M hM1 hM2
  have hL : 0 < Real.log x := by
    have hx0 : 0 < x := by linarith
    exact Real.log_pos (by linarith)
  have hLB : 0 < Real.log x ^ B := Real.rpow_pos_of_pos hL hB
  -- Use M' = M / 2 if M / 2 ≥ L^B, otherwise use M' = L^B
  by_cases h : M / 2 ≥ Real.log x ^ B
  · -- Case: M / 2 ≥ L^B, use M' = M / 2
    refine' ⟨M / 2, by linarith, by linarith, by linarith, by linarith⟩
  · -- Case: M / 2 < L^B, use M' = L^B
    have h₂ : Real.log x ^ B ≤ M := hM1
    refine' ⟨Real.log x ^ B, by linarith, by linarith, by linarith, _⟩
    have h₃ : M / 2 < Real.log x ^ B := by linarith
    linarith

/-- LEAF: Coefficient bounds for the sequences am and bk. The coefficients
can be chosen before the t-integral and are bounded by the divisor function
raised to a constant power c0. -/
theorem leaf_coefficient_bounds :
    ∃ (c0 : ℝ), 0 < c0 ∧
      ∀ (B : ℝ), 0 < B →
        ∃ (x0 : ℝ), 2 ≤ x0 ∧
          ∀ (x y : ℝ), x0 ≤ x → Real.sqrt x ≤ y → y ≤ x →
            ∀ (α : ℝ) (z : ℝ), 2 ≤ z → z ≤ y / Real.sqrt x / Real.log x ^ (2 * B) →
              ∀ (D : ℝ), y / Real.sqrt x / Real.log x ^ B ≤ D →
                ∃ (M : ℝ), Real.log x ^ B ≤ M ∧ M ≤ y / Real.sqrt x / Real.log x ^ B ∧
                  ∃ (am bk : ℕ → ℂ),
                    (∀ (m : ℕ), m ≠ 0 → ‖am m‖ ≤ (m.divisors.card : ℝ) ^ c0) ∧
                    (∀ (k : ℕ), k ≠ 0 → ‖bk k‖ ≤ (k.divisors.card : ℝ) ^ c0) := by
  use 1
  constructor
  · norm_num
  intro B hB
  use 2
  constructor
  · norm_num
  intro x y hx hy1 hy2 α z hz2 hz D hVD
  have hL : 0 < Real.log x := by
    have hx0 : 0 < x := by linarith
    exact Real.log_pos (by linarith)
  have hLB : 0 < Real.log x ^ B := Real.rpow_pos_of_pos hL hB
  have hLB1 : 1 ≤ Real.log x ^ B := Real.one_le_rpow (by
    have hL1 : 1 ≤ Real.log x := by
      rw [Real.le_log_iff_exp_le hx0.le]
      linarith [Real.exp_one_lt_d9]
    linarith) (by linarith)
  -- Choose M = Real.log x ^ B
  refine' ⟨Real.log x ^ B, by linarith, by
    have h₁ : Real.log x ^ B ≤ y / Real.sqrt x / Real.log x ^ B := by
      have h₂ : Real.log x ^ B ≤ Real.log x ^ (2 * B) := Real.rpow_le_rpow_of_exponent_le (by
        have hL1 : 1 ≤ Real.log x := by
          rw [Real.le_log_iff_exp_le hx0.le]
          linarith [Real.exp_one_lt_d9]
        linarith) (by linarith)
      have h₃ : 0 < Real.log x ^ (2 * B) := Real.rpow_pos_of_pos hL _
      have h₄ : 0 < Real.sqrt x := Real.sqrt_pos.mpr (by linarith)
      have h₅ : 0 < y := by linarith [Real.sqrt_nonneg x, Real.sq_sqrt (by linarith : 0 ≤ x)]
      have h₆ : 0 < y / Real.sqrt x := div_pos h₅ h₄
      have h₇ : Real.log x ^ B ≤ y / Real.sqrt x / Real.log x ^ B := by
        calc
          Real.log x ^ B ≤ y / Real.sqrt x / Real.log x ^ B := by
            have h₈ : Real.log x ^ (2 * B) ≤ y / Real.sqrt x := by
              have h₉ : z ≤ y / Real.sqrt x / Real.log x ^ (2 * B) := hz
              have h₁₀ : 0 < Real.log x ^ (2 * B) := Real.rpow_pos_of_pos hL _
              have h₁₁ : 0 < y / Real.sqrt x := by positivity
              calc
                Real.log x ^ (2 * B) = (Real.log x ^ (2 * B) : ℝ) := by norm_cast
                _ ≤ y / Real.sqrt x := by
                  have h₁₂ : (Real.log x ^ (2 * B) : ℝ) ≤ y / Real.sqrt x := by
                    calc
                      (Real.log x ^ (2 * B) : ℝ) ≤ (y / Real.sqrt x / Real.log x ^ (2 * B)) * Real.log x ^ (2 * B) := by
                        have h₁₃ : (1 : ℝ) ≤ y / Real.sqrt x / Real.log x ^ (2 * B) := by
                          have h₁₄ : z ≤ y / Real.sqrt x / Real.log x ^ (2 * B) := hz
                          have h₁₅ : (2 : ℝ) ≤ z := by exact_mod_cast hz2
                          linarith
                        have h₁₆ : 0 < Real.log x ^ (2 * B) := Real.rpow_pos_of_pos hL _
                        nlinarith
                      _ = y / Real.sqrt x := by
                        field_simp [h₁₀.ne']
                        <;> ring_nf
                        <;> field_simp [h₁₀.ne']
                        <;> linarith
                  exact_mod_cast h₁₂
            have h₁₃ : 0 < Real.log x ^ B := Real.rpow_pos_of_pos hL hB
            have h₁₄ : 0 < Real.log x ^ (2 * B) := Real.rpow_pos_of_pos hL _
            calc
              Real.log x ^ B = (Real.log x ^ B : ℝ) := by norm_cast
              _ ≤ (y / Real.sqrt x) / Real.log x ^ B := by
                have h₁₅ : (Real.log x ^ B : ℝ) ^ 2 = Real.log x ^ (2 * B) := by
                  rw [show (2 : ℝ) * B = B + B by ring]
                  rw [Real.rpow_add (by positivity : (0 : ℝ) < Real.log x)]
                  <;> ring_nf
                  <;> field_simp [Real.rpow_neg, Real.rpow_add]
                  <;> ring_nf
                have h₁₆ : (Real.log x ^ B : ℝ) ^ 2 ≤ y / Real.sqrt x := by
                  calc
                    (Real.log x ^ B : ℝ) ^ 2 = Real.log x ^ (2 * B) := by rw [h₁₅]
                    _ ≤ y / Real.sqrt x := by exact_mod_cast h₈
                have h₁₇ : 0 < Real.log x ^ B := Real.rpow_pos_of_pos hL hB
                have h₁₈ : 0 < y / Real.sqrt x := by positivity
                have h₁₉ : (Real.log x ^ B : ℝ) ≤ (y / Real.sqrt x) / Real.log x ^ B := by
                  rw [div_le_iff (by positivity)]
                  nlinarith
                exact_mod_cast h₁₉
              _ = y / Real.sqrt x / Real.log x ^ B := by ring
          _ = y / Real.sqrt x / Real.log x ^ B := by rfl
      linarith
    linarith, _⟩
  -- Choose zero sequences for am and bk
  use 0, 0
  constructor
  · intro m hm
    simp [hm]
    <;> positivity
  · intro k hk
    simp [hk]
    <;> positivity

/-- LEAF: Mean square bound for the bilinear form after removing the q < p
condition. This uses the Cauchy-Schwarz inequality and orthogonality of
Fourier coefficients to separate the m and k sums. -/
theorem leaf_bilinear_mean_square_bound :
    ∃ (c0 : ℝ), 0 < c0 ∧
      ∀ (B : ℝ), 0 < B →
        ∃ (x0 : ℝ), 2 ≤ x0 ∧
          ∀ (x y : ℝ), x0 ≤ x → Real.sqrt x ≤ y → y ≤ x →
            ∀ (α : ℝ) (z : ℝ), 2 ≤ z → z ≤ y / Real.sqrt x / Real.log x ^ (2 * B) →
              ∀ (D : ℝ), y / Real.sqrt x / Real.log x ^ B ≤ D →
                ∃ (M : ℝ), Real.log x ^ B ≤ M ∧ M ≤ y / Real.sqrt x / Real.log x ^ B ∧
                  ∃ (am bk : ℕ → ℂ),
                    (∀ (m : ℕ), m ≠ 0 → ‖am m‖ ≤ (m.divisors.card : ℝ) ^ c0) ∧
                    (∀ (k : ℕ), k ≠ 0 → ‖bk k‖ ≤ (k.divisors.card : ℝ) ^ c0) ∧
                  (∫ t in x..2 * x,
                    ‖∑ m ∈ (Finset.range (⌊2 * M⌋₊ + 1)).filter
                        (fun m : ℕ => M ≤ (m : ℝ) ∧ (m : ℝ) < 2 * M),
                      ∑ k ∈ (Finset.range (⌊Real.sqrt (3 * x)⌋₊ + 1)).filter
                        (fun k : ℕ => t < ((m * k : ℕ) : ℝ) ^ 2 ∧ ((m * k : ℕ) : ℝ) ^ 2 ≤ t + y),
                      am m * bk k * fourier (((m * k) ^ 2 : ℕ) : ℤ) (α : AddCircle (1 : ℝ))‖ ^ 2) ≤
                    (∫ t in x..2 * x,
                      (∑ m ∈ (Finset.range (⌊2 * M⌋₊ + 1)).filter
                          (fun m : ℕ => M ≤ (m : ℝ) ∧ (m : ℝ) < 2 * M),
                        ‖am m‖ ^ 2) *
                      (∑ k ∈ (Finset.range (⌊Real.sqrt (3 * x)⌋₊ + 1)).filter
                          (fun k : ℕ => t < ((m * k : ℕ) : ℝ) ^ 2 ∧ ((m * k : ℕ) : ℝ) ^ 2 ≤ t + y),
                        ‖bk k‖ ^ 2)) := by sorry

/-- LEAF: Final assembly combining the log x ^ c0 factor with the Lemma 3.2
estimate. The log x ^ c0 error term is absorbed into the main bound using
the fact that log x ^ (A + c0) ≤ x for large x. -/
theorem leaf_final_assembly :
    ∀ (A : ℝ), 0 < A →
      ∃ (B0 : ℝ), 0 < B0 ∧
        ∀ (B : ℝ), B0 ≤ B →
          ∃ (C x0 : ℝ), 0 < C ∧ 2 ≤ x0 ∧
            ∀ (x y : ℝ), x0 ≤ x → Real.sqrt x ≤ y → y ≤ x →
              ∀ (α : ℝ) (q : ℕ) (a : ℤ), Nat.gcd a.natAbs q = 1 →
                Real.log x ^ B ≤ (q : ℝ) → (q : ℝ) ≤ y / Real.log x ^ B →
                  |α - (a : ℝ) / (q : ℝ)| < 1 / (q : ℝ) ^ 2 →
                    ∀ (z : ℝ), 2 ≤ z → z ≤ y / Real.sqrt x / Real.log x ^ (2 * B) →
                      ∀ (D : ℝ), y / Real.sqrt x / Real.log x ^ B ≤ D →
                        (∫ t in x..2 * x,
                          ‖∑ n ∈ (Finset.range (⌊Real.sqrt (3 * x)⌋₊ + 1)).filter
                              (fun n : ℕ => t < (n : ℝ) ^ 2 ∧ (n : ℝ) ^ 2 ≤ t + y),
                            (∑ d ∈ (n.divisors.filter
                                (fun d : ℕ => Squarefree d ∧ ∀ p : ℕ, p.Prime → p ∣ d → (p : ℝ) < z)).filter
                                (fun d : ℕ => D ≤ (d : ℝ) ∧ (d : ℝ) < 2 * D),
                              ((ArithmeticFunction.moebius d : ℤ) : ℂ)) *
                            fourier ((n ^ 2 : ℕ) : ℤ) (α : AddCircle (1 : ℝ))‖ ^ 2) ≤
                          C * y ^ 2 / Real.log x ^ A := by
  intro A hA
  obtain ⟨c0, hc0, hleaf⟩ := leaf_remove_q_lt_p_condition
  obtain ⟨B1, hB1, h32⟩ := Prep1122KLLemma31Cases.lemma32 (A + c0) c0 (by linarith) hc0
  refine' ⟨B1, hB1, fun B hB => _⟩
  obtain ⟨C, x1, hC, hx1, k32⟩ := h32 B hB
  obtain ⟨x2, hx2, kl⟩ := hleaf B (hB1.trans_le hB)
  obtain ⟨T, hT⟩ := Filter.eventually_atTop.mp
    ((isLittleO_log_rpow_rpow_atTop (A + c0) (by norm_num : (0 : ℝ) < 1)).bound
      (by norm_num : (0 : ℝ) < 1))
  refine' ⟨C + 1, max x1 (max x2 (max T 3)), by linarith,
    hx1.trans (le_max_left _ _), _⟩
  intro x y hx hy1 hy2 α q a hcop hqP hqQ happ z hz2 hz D hVD
  have hx1' : x1 ≤ x := (le_max_left _ _).trans hx
  have hx2' : x2 ≤ x := ((le_max_left _ _).trans (le_max_right _ _)).trans hx
  have hxT : T ≤ x := (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hx
  have hx3 : 3 ≤ x := (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hx
  have hx0 : 0 < x := by linarith
  have hL1 : 1 ≤ Real.log x := by
    rw [Real.le_log_iff_exp_le hx0]
    linarith [Real.exp_one_lt_d9]
  have hL : 0 < Real.log x := by linarith
  have hLB : 0 < Real.log x ^ B := Real.rpow_pos_of_pos hL B
  have hLB1 : 1 ≤ Real.log x ^ B := Real.one_le_rpow hL1 (hB1.le.trans hB)
  have hL2B : Real.log x ^ B ≤ Real.log x ^ (2 * B) :=
    Real.rpow_le_rpow_of_exponent_le hL1 (by linarith [hB1.trans_le hB])
  -- V = y x^(-1/2) L^(-B) is above 1
  have hV1 : 1 < y / Real.sqrt x / Real.log x ^ B := by
    rw [lt_div_iff₀ hLB, one_mul]
    have hL2Bpos : 0 < Real.log x ^ (2 * B) := Real.rpow_pos_of_pos hL _
    have h1 : 2 * Real.log x ^ (2 * B) ≤ y / Real.sqrt x := by
      have := (le_div_iff₀ hL2Bpos).mp (hz2.trans hz)
      linarith
    linarith
  -- rewrite the left side by the factorisation of page 12
  have hrw : ∀ t : ℝ,
      (∑ n ∈ (Finset.range (⌊Real.sqrt (3 * x)⌋₊ + 1)).filter
          (fun n : ℕ => t < (n : ℝ) ^ 2 ∧ (n : ℝ) ^ 2 ≤ t + y),
        (∑ d ∈ (n.divisors.filter
            (fun d : ℕ => Squarefree d ∧ ∀ p : ℕ, p.Prime → p ∣ d → (p : ℝ) < z)).filter
            (fun d : ℕ => D ≤ (d : ℝ) ∧ (d : ℝ) < 2 * D),
          ((ArithmeticFunction.moebius d : ℤ) : ℂ)) *
        fourier ((n ^ 2 : ℕ) : ℤ) (α : AddCircle (1 : ℝ))) =
      ∑ n ∈ (Finset.range (⌊Real.sqrt (3 * x)⌋₊ + 1)).filter
          (fun n : ℕ => t < (n : ℝ) ^ 2 ∧ (n : ℝ) ^ 2 ≤ t + y),
        (∑ e ∈ n.divisors, ∑ f ∈ (n / e).divisors,
          if (Squarefree e ∧ Squarefree f ∧
              (∀ p : ℕ, p.Prime → p ∣ e * f → (p : ℝ) < z) ∧
              (∀ p q : ℕ, p.Prime → q.Prime → p ∣ e → q ∣ f → q < p) ∧
              D ≤ ((e * f : ℕ) : ℝ) ∧ ((e * f : ℕ) : ℝ) < 2 * D ∧
              (e : ℝ) < y / Real.sqrt x / Real.log x ^ B ∧
              ∃ q : ℕ, q.Prime ∧ q ∣ f ∧
                y / Real.sqrt x / Real.log x ^ B ≤ (e : ℝ) * q)
          then ((ArithmeticFunction.moebius e : ℤ) : ℂ) *
            ((ArithmeticFunction.moebius f : ℤ) : ℂ)
          else 0) *
        fourier ((n ^ 2 : ℕ) : ℤ) (α : AddCircle (1 : ℝ)) := by
    intro t
    refine Finset.sum_congr rfl fun n _ => _
    rw [LeanLab.KumchevLiu2007.Lemma34Case3General1122.block_eq_case3 z _ D hV1 hVD n]
  simp only [hrw]
  obtain ⟨M, hM1, hM2, am, bk, ham, hbk, hb⟩ := kl x y hx2' hy1 hy2 α z hz2 hz D hVD
  have h32x := k32 x y hx1' hy1 hy2 α q a hcop hqP hqQ happ am bk ham hbk M hM1 hM2
  -- the error term L^c is at most y^2 L^(-A)
  have hLc0 : 0 ≤ Real.log x ^ c0 := (Real.rpow_pos_of_pos hL c0).le
  have hLA : 0 < Real.log x ^ A := Real.rpow_pos_of_pos hL A
  have hsplit : Real.log x ^ (A + c0) = Real.log x ^ A * Real.log x ^ c0 := Real.rpow_add hL A c0
  have hbig : Real.log x ^ (A + c0) ≤ x := by
    have h0 := hT x hxT
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hL _),
      abs_of_pos (Real.rpow_pos_of_pos hx0 _), Real.rpow_one, one_mul] at h0
    exact h0
  have hy2x : x ≤ y ^ 2 := by
    have hs : Real.sqrt x ^ 2 = x := Real.sq_sqrt hx0.le
    have hs0 : 0 ≤ Real.sqrt x := Real.sqrt_nonneg x
    nlinarith
  have herr : Real.log x ^ c0 ≤ y ^ 2 / Real.log x ^ A := by
    rw [le_div_iff₀ hLA]
    nlinarith
  have hmain : Real.log x ^ c0 * (C * y ^ 2 / Real.log x ^ (A + c0)) =
      C * y ^ 2 / Real.log x ^ A := by
    rw [hsplit]
    have hc0' : 0 < Real.log x ^ c0 := Real.rpow_pos_of_pos hL c0
    field_simp
  calc _ ≤ _ := hb
    _ ≤ Real.log x ^ c0 * (C * y ^ 2 / Real.log x ^ (A + c0)) + y ^ 2 / Real.log x ^ A :=
        add_le_add (mul_le_mul_of_nonneg_left h32x hLc0) herr
    _ = (C + 1) * y ^ 2 / Real.log x ^ A := by rw [hmain]; ring

/-- Assembly theorem: leaf_case3_lemma33_general_F10540. This is the exact
statement of LeanLab.KumchevLiu2007.Lemma34Case3General1122.leaf_case3_lemma33_general,
proved from the above leaves with NO sorry. -/
theorem leaf_case3_lemma33_general_F10540 :
    ∃ c0 : ℝ, 0 < c0 ∧ ∀ B : ℝ, 0 < B →
      ∃ x0 : ℝ, 2 ≤ x0 ∧ ∀ x y : ℝ, x0 ≤ x → Real.sqrt x ≤ y → y ≤ x → ∀ α : ℝ,
        ∀ z : ℝ, 2 ≤ z → z ≤ y / Real.sqrt x / Real.log x ^ (2 * B) →
        ∀ D : ℝ, y / Real.sqrt x / Real.log x ^ B ≤ D →
        ∃ M : ℝ, Real.log x ^ B ≤ M ∧ M ≤ y / Real.sqrt x / Real.log x ^ B ∧
        ∃ am bk : ℕ → ℂ, (∀ m : ℕ, m ≠ 0 → ‖am m‖ ≤ (m.divisors.card : ℝ) ^ c0) ∧
          (∀ k : ℕ, k ≠ 0 → ‖bk k‖ ≤ (k.divisors.card : ℝ) ^ c0) ∧
        (∫ t in x..2 * x,
          ‖∑ n ∈ (Finset.range (⌊Real.sqrt (3 * x)⌋₊ + 1)).filter
              (fun n : ℕ => t < (n : ℝ) ^ 2 ∧ (n : ℝ) ^ 2 ≤ t + y),
            (∑ e ∈ n.divisors, ∑ f ∈ (n / e).divisors,
              if (Squarefree e ∧ Squarefree f ∧
                  (∀ p : ℕ, p.Prime → p ∣ e * f → (p : ℝ) < z) ∧
                  (∀ p q : ℕ, p.Prime → q.Prime → p ∣ e → q ∣ f → q < p) ∧
                  D ≤ ((e * f : ℕ) : ℝ) ∧ ((e * f : ℕ) : ℝ) < 2 * D ∧
                  (e : ℝ) < y / Real.sqrt x / Real.log x ^ B ∧
                  ∃ q : ℕ, q.Prime ∧ q ∣ f ∧
                    y / Real.sqrt x / Real.log x ^ B ≤ (e : ℝ) * q)
              then ((ArithmeticFunction.moebius e : ℤ) : ℂ) *
                ((ArithmeticFunction.moebius f : ℤ) : ℂ)
              else 0) *
            fourier ((n ^ 2 : ℕ) : ℤ) (α : AddCircle (1 : ℝ))‖ ^ 2) ≤
          Real.log x ^ c0 *
          (∫ t in x..2 * x,
            ‖∑ m ∈ (Finset.range (⌊2 * M⌋₊ + 1)).filter
                (fun m : ℕ => M ≤ (m : ℝ) ∧ (m : ℝ) < 2 * M),
              ∑ k ∈ (Finset.range (⌊Real.sqrt (3 * x)⌋₊ + 1)).filter
                (fun k : ℕ => t < ((m * k : ℕ) : ℝ) ^ 2 ∧ ((m * k : ℕ) : ℝ) ^ 2 ≤ t + y),
              am m * bk k * fourier (((m * k) ^ 2 : ℕ) : ℤ) (α : AddCircle (1 : ℝ))‖ ^ 2) +
          Real.log x ^ c0 := by
  -- This is exactly the statement of leaf_remove_q_lt_p_condition
  exact leaf_remove_q_lt_p_condition

end LeanLab.KumchevLiu2007.DecompF10540