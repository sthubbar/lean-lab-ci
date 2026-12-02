/-
Kumchev and Liu 2007, arXiv 0801.0130.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.KumchevLiu2007.PrimeCofactorDyadic628

namespace LeanLab.KumchevLiu2007.BlockSplit628

open MeasureTheory Task556a Eq33RouteD
open scoped BigOperators
attribute [local instance] Classical.propDecidable

/-- P0088 page 2 display 5 and page 10 Lemmas 3.1 and 3.2. Away from the
upper endpoint the short square condition already enforces the window.
The upper cutoff for the unrestricted sum comes from t plus H at most 3x. -/
theorem cofactor_window_filter_eq {Y x H t : ℝ}
    (hY : 0 < Y) (ht : Y / 4 ≤ t) (hYt : t + H < Y) (hxt : t + H ≤ 3 * x) :
    (squareWindow Y).filter (fun n : ℕ => t < (n : ℝ) ^ 2 ∧ (n : ℝ) ^ 2 ≤ t + H) =
      (Finset.range (⌊Real.sqrt (3 * x)⌋₊ + 1)).filter
        (fun n : ℕ => t < (n : ℝ) ^ 2 ∧ (n : ℝ) ^ 2 ≤ t + H) := by
  ext n
  simp only [Finset.mem_filter, squareWindow, Finset.mem_range]
  have hmem (hn : t < (n : ℝ) ^ 2 ∧ (n : ℝ) ^ 2 ≤ t + H) :
      Real.sqrt Y / 2 ≤ (n : ℝ) ∧ (n : ℝ) < Real.sqrt Y ∧
      n < ⌊Real.sqrt Y⌋₊ + 1 ∧ n < ⌊Real.sqrt (3 * x)⌋₊ + 1 := by
    have hn0 : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
    have hs := Real.sq_sqrt hY.le
    have hbelow : (n : ℝ) < Real.sqrt Y := by
      by_contra! h
      nlinarith [pow_le_pow_left₀ (Real.sqrt_nonneg Y) h 2]
    have hlow : Real.sqrt Y / 2 ≤ (n : ℝ) := by
      by_contra! h
      nlinarith [pow_le_pow_left₀ hn0 h.le 2]
    have hxoff : (n : ℝ) ≤ Real.sqrt (3 * x) :=
      (Real.le_sqrt hn0 (by nlinarith [hn.2, hxt])).2 (hn.2.trans hxt)
    exact ⟨hlow, hbelow,
      Nat.lt_succ_of_le ((Nat.le_floor_iff (Real.sqrt_nonneg _)).2 hbelow.le),
      Nat.lt_succ_of_le ((Nat.le_floor_iff (Real.sqrt_nonneg _)).2 hxoff)⟩
  constructor
  · rintro ⟨_, hn⟩
    exact ⟨(hmem hn).2.2.2, hn⟩
  · rintro ⟨_, hn⟩
    obtain ⟨hl, hu, hb, _⟩ := hmem hn
    exact ⟨⟨hb, hl, hu⟩, hn⟩

/-- P0088 page 10 Lemmas 3.1 and 3.2 and page 15 display 52.
Apply the unrestricted estimate at x equal to Y over four and Y over two.
The integral stops before the upper square window cuts the short sum. -/
theorem cofactorEnergy_of_halves {Y H α E1 E2 : ℝ} (c : ℕ → ℂ)
    (hY : 0 < Y) (hH : 0 ≤ H) (hH4 : H ≤ Y / 4)
    (hleft : quadraticEnergy (Finset.range (⌊Real.sqrt (3 * (Y / 4))⌋₊ + 1)) H α
      (Y / 4) (2 * (Y / 4)) c ≤ E1)
    (hright : quadraticEnergy (Finset.range (⌊Real.sqrt (3 * (Y / 2))⌋₊ + 1)) H α
      (Y / 2) (2 * (Y / 2)) c ≤ E2) :
    cofactorEnergy Y H α (Y / 4) (Y - H) c ≤ E1 + E2 := by
  have half (x b : ℝ) (hx : Y / 4 ≤ x) (hxb : x ≤ b)
      (hb : b ≤ Y - H) (hb2 : b ≤ 2 * x) (hHx : H ≤ x) :
      cofactorEnergy Y H α x b c ≤
        quadraticEnergy (Finset.range (⌊Real.sqrt (3 * x)⌋₊ + 1)) H α x (2 * x) c := by
    unfold cofactorEnergy quadraticEnergy
    refine Eq.trans_le ?_ (intervalIntegral.integral_mono_interval le_rfl hxb hb2
      (Filter.Eventually.of_forall fun _ => sq_nonneg _) (short_sum_sq_intervalIntegrable _ _ _ _ _))
    apply intervalIntegral.integral_congr_Ioo_of_le hxb
    intro t ht
    dsimp only
    rw [cofactor_window_filter_eq (H := H) (x := x) hY (hx.trans ht.1.le)
      (by linarith [ht.2]) (by linarith [ht.2])]
  have e1 := (half (Y / 4) (Y / 2) le_rfl (by linarith) (by linarith)
    (by linarith) hH4).trans hleft
  have e2 := (half (Y / 2) (Y - H) (by linarith) (by linarith) le_rfl
    (by linarith) (by linarith)).trans hright
  unfold cofactorEnergy quadraticEnergy at e1 e2 ⊢
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := Y / 2)
    (short_sum_sq_intervalIntegrable _ _ _ _ _) (short_sum_sq_intervalIntegrable _ _ _ _ _)]
  exact add_le_add e1 e2

/-- P0088 page 11 Case 1. Sum the type I bound over dyadic blocks of the
convolution variable. The squared dyadic count costs two logarithmic powers. -/
theorem cofactor_typeI_initial {X Y H α U E : ℝ} (c : ℕ → ℂ)
    (hX : 3 ≤ X) (hYX : Y ≤ X) (hab : Y / 4 ≤ Y - H) (hE : 0 ≤ E)
    (hsupp : ∀ n : ℕ, c n ≠ 0 → (n : ℝ) < U)
    (hI : ∀ R : ℝ, 1 ≤ R → R ≤ U →
      cofactorEnergy Y H α (Y / 4) (Y - H)
        (fun n => ∑ d ∈ n.divisors.filter (fun d : ℕ => R ≤ (d : ℝ) ∧ (d : ℝ) < 2 * R), c d)
        ≤ E) :
    cofactorEnergy Y H α (Y / 4) (Y - H) (fun n => ∑ d ∈ n.divisors, c d) ≤
      9 * Real.log X ^ 2 * E := by
  let w (j n : ℕ) := ∑ d ∈ n.divisors.filter
    (fun d : ℕ => (2 : ℝ) ^ j ≤ (d : ℝ) ∧ (d : ℝ) < 2 * 2 ^ j), c d
  obtain ⟨J, hJ, hJL⟩ := cofactor_dyadic_count hX
  have hs : Real.sqrt Y ≤ X := (Real.sqrt_le_left (by linarith)).2 (by nlinarith)
  have hw (n : ℕ) (hn : n ∈ squareWindow Y) :
      (∑ d ∈ n.divisors, c d) = ∑ j ∈ Finset.range J, w j n := by
    have hn' : (n : ℝ) < (2 : ℝ) ^ J := ((Finset.mem_filter.mp hn).2.2).trans (hs.trans_lt hJ)
    have hnN : n < 2 ^ J := by exact_mod_cast hn'
    refine dyadic_partition _ J _ fun d hd => ?_
    obtain ⟨hdvd, hn0⟩ := Nat.mem_divisors.mp hd
    exact ⟨ne_zero_of_dvd_ne_zero hn0 hdvd, (Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) hdvd).trans_lt hnN⟩
  have hpiece (j : ℕ) : cofactorEnergy Y H α (Y / 4) (Y - H) (w j) ≤ E := by
    by_cases hj : (2 : ℝ) ^ j ≤ U
    · exact hI _ (one_le_pow₀ (by norm_num)) hj
    · have hzero (n : ℕ) : w j n = 0 := by
        apply Finset.sum_eq_zero
        intro d hd
        by_contra h
        exact hj (((Finset.mem_filter.mp hd).2.1.trans_lt (hsupp d h)).le)
      simpa only [cofactorEnergy, quadraticEnergy, hzero, zero_mul, Finset.sum_const_zero,
        norm_zero, zero_pow (show (2 : ℕ) ≠ 0 by norm_num), intervalIntegral.integral_zero] using hE
  have heq : cofactorEnergy Y H α (Y / 4) (Y - H) (fun n => ∑ d ∈ n.divisors, c d) =
      cofactorEnergy Y H α (Y / 4) (Y - H) (fun n => ∑ j ∈ Finset.range J, w j n) := by
    unfold cofactorEnergy quadraticEnergy
    apply intervalIntegral.integral_congr
    intro t _
    apply congrArg (fun z : ℂ => ‖z‖ ^ (2 : ℕ))
    refine Finset.sum_congr rfl fun n hn => ?_
    dsimp only
    rw [hw n (Finset.mem_filter.mp hn).1]
  rw [heq]
  refine (dyadic_mean_square_le (squareWindow Y) J w
    (fun n => fourier ((n ^ 2 : ℕ) : ℤ) (α : AddCircle (1 : ℝ)))
    H (Y / 4) (Y - H) E hab (fun j _ => hpiece j)).trans ?_
  have hpos : (0 : ℝ) ≤ J := Nat.cast_nonneg _
  have hsq := pow_le_pow_left₀ hpos hJL 2
  apply mul_le_mul_of_nonneg_right _ hE
  linarith [show (3 * Real.log X) ^ 2 = 9 * Real.log X ^ 2 by ring]

end LeanLab.KumchevLiu2007.BlockSplit628
