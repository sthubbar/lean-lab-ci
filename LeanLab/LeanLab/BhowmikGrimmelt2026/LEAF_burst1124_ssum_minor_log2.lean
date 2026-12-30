/-
Split of `split_leaf_ssum_minor_log2` of SPLIT_minor_bare_family328, burst-20261124 unit S9-27.
P0029 page 16, Proposition 4.1, display 4.8, and page 14 display 4.3 for the major arcs.

The minor arc partial sum bound at logarithm power two follows the route of the proved power
four bound `minor_partial_sum261`: Dirichlet approximation on a minor arc gives a reduced
fraction a over q with R below q at most X over R, by the proved `minor_dirichlet84`; then
display 4.8 at length m. Here:

* `leaf_vaughan_log2_feed1124`: display 4.8 for denominators q at most the length, with the
  logarithm power two in place of the printed power four. HARD. This is the folder QUESTION 2
  input: P0029 prints power four only, and the lab proves power four in
  `vaughan_small_denominator84` from the PNTPort port of Vaughan's argument.
* `vaughan_large_log2_feed1124`: the case q at least the length, PROVED, from the trivial
  bound `ssum_log_bound84`, since the square root of N q is then at least N.
* `ssum_minor_log2_from_leaves`: the exact statement of `split_leaf_ssum_minor_log2`, PROVED
  from the leaf and the two proved pieces.

AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.BhowmikGrimmelt2026.Minor84
import Mathlib.NumberTheory.Chebyshev

namespace LeanLab.BhowmikGrimmelt2026

open ArithmeticFunction

/-- PROVED. The trivial bound `ssum_log_bound84` already gives display 4.8 at logarithm power
two when q is at most log N squared, or when N is at most q times log N squared; only the
middle range of denominators needs Vaughan's argument. -/
theorem vaughan_log2_trivial_range_t11815 {N q : ℕ} (hN : 2 ≤ N) (hq : 1 ≤ q)
    (h : (q : ℝ) ≤ Real.log N ^ 2 ∨ (N : ℝ) ≤ q * Real.log N ^ 2) (α : ℝ) :
    ‖Ssum N α‖ ≤ 2 * (N / Real.sqrt q + (N : ℝ) ^ (4 / 5 : ℝ) + Real.sqrt (N * q)) *
      Real.log N ^ 2 := by
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  have hsq : 0 < Real.sqrt q := Real.sqrt_pos.mpr hq0
  have hL : (1 / 2 : ℝ) ≤ Real.log N := by
    have h := Real.log_le_log (by norm_num : (0 : ℝ) < 2)
      (show (2 : ℝ) ≤ N by exact_mod_cast hN)
    linarith [Real.log_two_gt_d9]
  set L := Real.log (N : ℝ) with hLdef
  have hL0 : 0 ≤ L := by linarith
  have h1 : 0 ≤ (N : ℝ) / Real.sqrt q := by positivity
  have h2 : 0 ≤ (N : ℝ) ^ (4 / 5 : ℝ) := by positivity
  have h3 : 0 ≤ Real.sqrt ((N : ℝ) * q) := Real.sqrt_nonneg _
  have hkey : (N : ℝ) ≤ ((N : ℝ) / Real.sqrt q + Real.sqrt ((N : ℝ) * q)) * L := by
    rcases h with hqL | hNq
    · have hsL : Real.sqrt q ≤ L := by
        calc Real.sqrt q ≤ Real.sqrt (L ^ 2) := Real.sqrt_le_sqrt hqL
          _ = L := Real.sqrt_sq hL0
      have : (N : ℝ) ≤ (N : ℝ) / Real.sqrt q * L := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hsq]
        exact mul_le_mul_of_nonneg_left hsL hN0
      nlinarith
    · have hsN : (N : ℝ) ≤ Real.sqrt ((N : ℝ) * q) * L := by
        have hsq2 : (N : ℝ) ^ 2 ≤ ((N : ℝ) * q) * L ^ 2 := by
          nlinarith [mul_le_mul_of_nonneg_left hNq hN0]
        calc (N : ℝ) = Real.sqrt ((N : ℝ) ^ 2) := (Real.sqrt_sq hN0).symm
          _ ≤ Real.sqrt (((N : ℝ) * q) * L ^ 2) := Real.sqrt_le_sqrt hsq2
          _ = Real.sqrt ((N : ℝ) * q) * L := by
            rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hL0]
      nlinarith
  calc
    _ ≤ N * L := ssum_log_bound84 N α
    _ ≤ ((N : ℝ) / Real.sqrt q + Real.sqrt ((N : ℝ) * q)) * L * L :=
      mul_le_mul_of_nonneg_right hkey hL0
    _ ≤ _ := by nlinarith [sq_nonneg L, mul_nonneg h2 (sq_nonneg L),
      mul_nonneg (add_nonneg h1 h3) (sq_nonneg L)]

/-- LEAF: P0029 page 16, Proposition 4.1, display 4.8, for denominators q at most the length N,
with the logarithm power two in place of the printed power four. Class HARD. There is a
nonnegative C such that for every N at least two, every reduced fraction a over q with q from
one to N and the absolute value of alpha minus a over q below one over q squared, the modulus of
S of length N at alpha is at most C times the sum of N over the square root of q, N to the four
fifths and the square root of N q, times log N squared. This is the sufficient input recorded
as folder QUESTION 2: the printed display 4.8 has power four, which the lab proves as
`vaughan_small_denominator84`; power two is not printed in P0029. -/
theorem leaf_vaughan_log2_feed1124 :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (N q : ℕ), 2 ≤ N → 1 ≤ q → q ≤ N → ∀ (a : ℤ), Int.gcd a q = 1 →
      ∀ α : ℝ, |α - a / q| < 1 / (q : ℝ) ^ 2 →
        ‖Ssum N α‖ ≤ C * (N / Real.sqrt q + (N : ℝ) ^ (4 / 5 : ℝ) + Real.sqrt (N * q)) *
          Real.log N ^ 2 := by
  sorry

/-- PROVED. P0029 page 16, display 4.8 in the trivial range: for q at least the length N the
term the square root of N q is at least N, and the trivial bound N log N of
`ssum_log_bound84` is at most two N times log N squared, as log N is at least one half. -/
theorem vaughan_large_log2_feed1124 {N q : ℕ} (hN : 2 ≤ N) (hqN : N ≤ q) (α : ℝ) :
    ‖Ssum N α‖ ≤ 2 * (N / Real.sqrt q + (N : ℝ) ^ (4 / 5 : ℝ) + Real.sqrt (N * q)) *
      Real.log N ^ 2 := by
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hNq : (N : ℝ) ≤ q := by exact_mod_cast hqN
  have hhalf : (1 / 2 : ℝ) ≤ Real.log N := by
    have h := Real.log_le_log (by norm_num : (0 : ℝ) < 2)
      (show (2 : ℝ) ≤ N by exact_mod_cast hN)
    linarith [Real.log_two_gt_d9]
  have hlog : Real.log N ≤ 2 * Real.log N ^ 2 := by nlinarith
  have hs : (N : ℝ) ≤ Real.sqrt (N * q) :=
    Real.le_sqrt_of_sq_le (by nlinarith only [mul_le_mul_of_nonneg_left hNq hN0])
  have hNB : (N : ℝ) ≤ N / Real.sqrt q + (N : ℝ) ^ (4 / 5 : ℝ) + Real.sqrt (N * q) := by
    have h1 : 0 ≤ (N : ℝ) / Real.sqrt q := by positivity
    have h2 : 0 ≤ (N : ℝ) ^ (4 / 5 : ℝ) := by positivity
    linarith
  calc
    _ ≤ N * Real.log N := ssum_log_bound84 N α
    _ ≤ N * (2 * Real.log N ^ 2) := mul_le_mul_of_nonneg_left hlog hN0
    _ = 2 * N * Real.log N ^ 2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hNB (by norm_num)) (by positivity)

/-- The exact statement of `split_leaf_ssum_minor_log2`, PROVED from the leaf
`leaf_vaughan_log2_feed1124`, the proved trivial range `vaughan_large_log2_feed1124`
and the proved Dirichlet step `minor_dirichlet84`, along the route of `minor_partial_sum261`. -/
theorem ssum_minor_log2_from_leaves :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (X : ℕ), 2 ≤ X → ∀ R : ℝ, 1 ≤ R → R ≤ X →
      ∀ (m : ℕ), m ≤ X → ∀ α : ℝ, ¬ MajorArc X R α →
        ‖Ssum m α‖ ≤ C * ((X : ℝ) / Real.sqrt R + (X : ℝ) ^ (4 / 5 : ℝ)) *
          Real.log X ^ 2 := by
  obtain ⟨C₀, hC₀, h₀⟩ := leaf_vaughan_log2_feed1124
  refine ⟨2 * (C₀ + 2), by positivity, ?_⟩
  intro X hX R hR hRX m hm α hminor
  have hX0 : (0 : ℝ) < X := by exact_mod_cast (by omega : 0 < X)
  have hR0 : 0 < R := by linarith
  have hlogX : 0 ≤ Real.log (X : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ X))
  by_cases hm2 : 2 ≤ m
  · have hm0 : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
    have hmX : (m : ℝ) ≤ X := by exact_mod_cast hm
    obtain ⟨a, q, hq, hcop, hRq, hqR, happ⟩ := minor_dirichlet84 hX0 hR0 hRX hminor
    have hq0 : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
    have hsR : 0 < Real.sqrt R := Real.sqrt_pos.mpr hR0
    have hsR2 : Real.sqrt R ^ 2 = R := Real.sq_sqrt hR0.le
    have hfirst : (m : ℝ) / Real.sqrt q ≤ (X : ℝ) / Real.sqrt R :=
      (div_le_div_of_nonneg_right hmX (Real.sqrt_nonneg _)).trans
        (div_le_div_of_nonneg_left hX0.le hsR (Real.sqrt_le_sqrt hRq.le))
    have hlast : Real.sqrt ((m : ℝ) * q) ≤ (X : ℝ) / Real.sqrt R := by
      have hprod : (m : ℝ) * q ≤ ((X : ℝ) / Real.sqrt R) ^ 2 := by
        have hqr : (q : ℝ) * R ≤ X := (le_div_iff₀ hR0).mp hqR
        rw [div_pow, hsR2, le_div_iff₀ hR0]
        nlinarith [mul_le_mul_of_nonneg_left hqr hX0.le,
          mul_le_mul_of_nonneg_right hmX (mul_nonneg hq0.le hR0.le)]
      exact (Real.sqrt_le_sqrt hprod).trans_eq (Real.sqrt_sq (by positivity))
    have hexplicit : ‖Ssum m α‖ ≤ (C₀ + 2) * ((m : ℝ) / Real.sqrt q +
        (m : ℝ) ^ (4 / 5 : ℝ) + Real.sqrt ((m : ℝ) * q)) * Real.log m ^ 2 := by
      have hB : 0 ≤ ((m : ℝ) / Real.sqrt q + (m : ℝ) ^ (4 / 5 : ℝ) +
          Real.sqrt ((m : ℝ) * q)) * Real.log m ^ 2 := by positivity
      rcases le_total q m with hqm | hmq
      · have := h₀ m q hm2 hq hqm a hcop α happ
        nlinarith
      · have := vaughan_large_log2_feed1124 hm2 hmq α
        nlinarith
    have hpow : (m : ℝ) ^ (4 / 5 : ℝ) ≤ (X : ℝ) ^ (4 / 5 : ℝ) :=
      Real.rpow_le_rpow hm0.le hmX (by norm_num)
    have hlog : Real.log (m : ℝ) ^ 2 ≤ Real.log X ^ 2 :=
      pow_le_pow_left₀ (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ m)))
        (Real.log_le_log hm0 hmX) 2
    calc
      _ ≤ (C₀ + 2) * ((m : ℝ) / Real.sqrt q + (m : ℝ) ^ (4 / 5 : ℝ) +
          Real.sqrt ((m : ℝ) * q)) * Real.log m ^ 2 := hexplicit
      _ ≤ (C₀ + 2) * (2 * ((X : ℝ) / Real.sqrt R + (X : ℝ) ^ (4 / 5 : ℝ))) *
          Real.log X ^ 2 := by
        apply mul_le_mul _ hlog (by positivity) (by positivity)
        have hXp : 0 ≤ (X : ℝ) ^ (4 / 5 : ℝ) := by positivity
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        nlinarith
      _ = _ := by ring
  · have hm01 : m = 0 ∨ m = 1 := by omega
    rcases hm01 with rfl | rfl <;> norm_num [Ssum] <;> positivity

/-- Page 16, display 4.8. The logarithm squared goal holds at either denominator edge.
It follows from the total von Mangoldt mass without a Diophantine approximation. -/
theorem vaughan_log2_polylog_edges943 {N q : ℕ} (hq : 1 ≤ q) (α : ℝ)
    (hedge : (q : ℝ) ≤ Real.log N ^ 4 ∨ (N : ℝ) ≤ q * Real.log N ^ 4) :
    ‖Ssum N α‖ ≤ 6 * (N / Real.sqrt q + (N : ℝ) ^ (4 / 5 : ℝ) + Real.sqrt (N * q)) *
      Real.log N ^ 2 := by
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg _
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  let L : ℝ := Real.log N
  let A : ℝ := N / Real.sqrt q
  let B : ℝ := (N : ℝ) ^ (4 / 5 : ℝ)
  let D : ℝ := Real.sqrt (N * q)
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hD : 0 ≤ D := Real.sqrt_nonneg _
  have hmass : ‖Ssum N α‖ ≤ 6 * N := by
    unfold Ssum
    refine (norm_sum_le _ _).trans ?_
    simp_rw [norm_mul, ee_eq_library84, LeanLab.PNTPort.LargeSieve.norm_e, mul_one,
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
    have hsub : Finset.Icc 1 N ⊆ Finset.Icc 0 N := by
      intro n hn
      exact Finset.mem_Icc.mpr ⟨Nat.zero_le _, (Finset.mem_Icc.mp hn).2⟩
    calc
      _ ≤ ∑ n ∈ Finset.Icc 0 N, ArithmeticFunction.vonMangoldt n :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub
          (fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg)
      _ = Chebyshev.psi N := by rw [Chebyshev.psi_eq_sum_Icc, Nat.floor_natCast]
      _ ≤ _ := by
        have hlog := LeanLab.PNTPort.Vinogradov.log4_bounds.2.le
        nlinarith only [Chebyshev.psi_le_const_mul_self hN0,
          mul_le_mul_of_nonneg_right hlog hN0]
  have hbudget : (N : ℝ) ≤ (A + B + D) * L ^ 2 := by
    rcases hedge with hsmall | hlarge
    · have hs : Real.sqrt q ≤ L ^ 2 := by
        refine Real.sqrt_le_iff.mpr ⟨sq_nonneg L, ?_⟩
        rw [← pow_mul]
        exact hsmall
      have heq : A * Real.sqrt q = N :=
        div_mul_cancel₀ _ (Real.sqrt_pos_of_pos hq0).ne'
      rw [← heq]
      exact (mul_le_mul_of_nonneg_left hs hA).trans
        (mul_le_mul_of_nonneg_right (by linarith only [hB, hD]) (sq_nonneg L))
    · have hbig : (N : ℝ) ≤ D * L ^ 2 := by
        apply (sq_le_sq₀ hN0 (mul_nonneg hD (sq_nonneg L))).mp
        dsimp only [D]
        rw [mul_pow, Real.sq_sqrt (by positivity), ← pow_mul]
        change (N : ℝ) ^ 2 ≤ (N : ℝ) * q * L ^ 4
        change (N : ℝ) ≤ q * L ^ 4 at hlarge
        calc
          _ = (N : ℝ) * N := pow_two _
          _ ≤ (N : ℝ) * (q * L ^ 4) := mul_le_mul_of_nonneg_left hlarge hN0
          _ = _ := by ring
      exact hbig.trans (mul_le_mul_of_nonneg_right
        (by linarith only [hA, hB]) (sq_nonneg L))
  change ‖Ssum N α‖ ≤ 6 * (A + B + D) * L ^ 2
  nlinarith only [hmass, hbudget]


/-- Page 16, display 4.8. The logarithm-squared variant is equivalent to
its restriction to denominators strictly between the two fourth-power edges. -/
theorem vaughan_log2_iff_middle_denominators943 :
    (∃ C : ℝ, 0 ≤ C ∧ ∀ (N q : ℕ), 2 ≤ N → 1 ≤ q → q ≤ N →
      Real.log N ^ 4 < (q : ℝ) → (q : ℝ) * Real.log N ^ 4 < N →
      ∀ (a : ℤ), Int.gcd a q = 1 → ∀ α : ℝ, |α - a / q| < 1 / (q : ℝ) ^ 2 →
        ‖Ssum N α‖ ≤ C * (N / Real.sqrt q + (N : ℝ) ^ (4 / 5 : ℝ) + Real.sqrt (N * q)) *
          Real.log N ^ 2) ↔ (type_of% @leaf_vaughan_log2_feed1124) := by
  constructor
  · intro hmid
    obtain ⟨C, hC, hb⟩ := hmid
    refine ⟨max C 6, hC.trans (le_max_left _ _), ?_⟩
    intro N q hN hq hqN a ha α hα
    let B : ℝ := (N : ℝ) / Real.sqrt q + (N : ℝ) ^ (4 / 5 : ℝ) + Real.sqrt (N * q)
    have hB : 0 ≤ B := by dsimp [B]; positivity
    have hlog : 0 ≤ Real.log N ^ 2 := sq_nonneg _
    change ‖Ssum N α‖ ≤ max C 6 * B * Real.log N ^ 2
    by_cases hedge : (q : ℝ) ≤ Real.log N ^ 4 ∨ (N : ℝ) ≤ q * Real.log N ^ 4
    · exact (vaughan_log2_polylog_edges943 hq α hedge).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _) hB) hlog)
    · obtain ⟨hsmall, hlarge⟩ := not_or.mp hedge
      exact (hb N q hN hq hqN (lt_of_not_ge hsmall) (lt_of_not_ge hlarge) a ha α hα).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) hB) hlog)
  · rintro ⟨C, hC, hb⟩
    exact ⟨C, hC, fun N q hN hq hqN _ _ => hb N q hN hq hqN⟩

end LeanLab.BhowmikGrimmelt2026

#print axioms LeanLab.BhowmikGrimmelt2026.leaf_vaughan_log2_feed1124
#print axioms LeanLab.BhowmikGrimmelt2026.vaughan_large_log2_feed1124
#print axioms LeanLab.BhowmikGrimmelt2026.vaughan_log2_trivial_range_t11815
#print axioms LeanLab.BhowmikGrimmelt2026.ssum_minor_log2_from_leaves
#print axioms LeanLab.BhowmikGrimmelt2026.vaughan_log2_polylog_edges943
#print axioms LeanLab.BhowmikGrimmelt2026.vaughan_log2_iff_middle_denominators943
