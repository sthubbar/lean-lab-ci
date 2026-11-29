/-
Finite square window identities for the Saffari and Vaughan transfer.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.KumchevLiu2007.WindowAveraging628

namespace LeanLab.KumchevLiu2007.BlockSplit628

open MeasureTheory Real Set Task556a Eq33RouteD
open scoped BigOperators
attribute [local instance] Classical.propDecidable

/-- P0088 page 6 before display 20. The increment of the finite square
prefix is the filtered square sum on the same half open window. -/
private theorem square_prefix_sub (S : Finset ℕ) (c : ℕ → ℂ) {t u : ℝ} (htu : t ≤ u) :
    (∑ m ∈ S.filter (fun m : ℕ => (m : ℝ) ^ 2 ≤ u), c m) -
      (∑ m ∈ S.filter (fun m : ℕ => (m : ℝ) ^ 2 ≤ t), c m) =
      ∑ m ∈ S.filter (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ u), c m := by
  simp only [Finset.sum_filter, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl (fun m _ => ?_)
  by_cases hmt : (m : ℝ) ^ 2 ≤ t
  · simp [hmt, hmt.trans htu, not_lt_of_ge hmt]
  · simp [hmt, lt_of_not_ge hmt]

/-- P0088 page 6 before display 20 and Saffari and Vaughan page 25.
Apply the averaging transfer to the prefix of a finite sum over squares.
All square frequencies lie at or below Y, so its prefix is constant there. -/
theorem finite_square_window_interior_transfer (S : Finset ℕ) (c : ℕ → ℂ)
    {Y R M : ℝ} (hY : 0 < Y) (hR : 0 < R) (hRY : R ≤ Y) (hM : 0 ≤ M)
    (hS : ∀ m ∈ S, (m : ℝ) ^ 2 ≤ Y)
    (hRel : ∀ δ : ℝ, 0 < δ → δ ≤ R / Y →
      (∫ t in Y / 4..Y, ‖∑ m ∈ S.filter
        (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + δ * t), c m‖ ^ 2) ≤ M) :
    (∫ t in Y / 4..Y, ‖∑ m ∈ S.filter
      (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + R / 2), c m‖ ^ 2) ≤ 1728 * M := by
  let F : ℝ → ℂ := fun t => ∑ m ∈ S.filter (fun m : ℕ => (m : ℝ) ^ 2 ≤ t), c m
  have hF : Measurable F := by
    simp only [F, Finset.sum_filter]
    exact Finset.measurable_sum S (fun m _ => measurable_const.piecewise measurableSet_Ici measurable_const)
  have hFK (t : ℝ) : ‖F t‖ ≤ ∑ m ∈ S, ‖c m‖ := by
    apply (norm_sum_le _ _).trans
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => norm_nonneg _)
  have hEnd (t : ℝ) (ht : Y ≤ t) : F t = F Y := by
    have eq1 : S.filter (fun m : ℕ => (m : ℝ) ^ 2 ≤ t) = S :=
      Finset.filter_true_of_mem (fun m hm => (hS m hm).trans ht)
    have eq2 : S.filter (fun m : ℕ => (m : ℝ) ^ 2 ≤ Y) = S :=
      Finset.filter_true_of_mem hS
    simp [F, eq1, eq2]
  have hRel' (δ : ℝ) (hδ : 0 < δ) (hδ' : δ ≤ R / Y) :
      (∫ t in Y / 4..Y, ‖F (t + δ * t) - F t‖ ^ 2) ≤ M := by
    refine le_trans (le_of_eq <| intervalIntegral.integral_congr ?_) (hRel δ hδ hδ')
    intro t ht
    rw [uIcc_of_le (show Y / 4 ≤ Y by linarith)] at ht
    dsimp [F]
    have htu : t ≤ t + δ * t := le_add_of_nonneg_right (mul_nonneg hδ.le (by linarith [ht.1]))
    rw [square_prefix_sub S c htu]
  have h := square_window_interior_transfer hY hR hRY hM F hF hFK hEnd hRel'
  convert h using 1
  exact intervalIntegral.integral_congr fun t _ => by
    rw [square_prefix_sub S c (le_add_of_nonneg_right (by positivity : 0 ≤ R / 2))]

/-- P0088 page 6 before display 20. A lower boundary window contains at
most its length over square root Y plus two square frequencies. -/
private theorem square_card_lower_edge_le (S : Finset ℕ) {Y h t : ℝ}
    (hY : 0 < Y) (hh : 0 ≤ h) (ht : t ≤ Y / 4)
    (hS : ∀ m ∈ S, Real.sqrt Y / 2 ≤ (m : ℝ)) :
    (((S.filter (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + h)).card : ℕ) : ℝ) ≤
      h / Real.sqrt Y + 2 := by
  let a := Real.sqrt Y / 2
  let b := Real.sqrt (Y / 4 + h)
  have ha : 0 < a := by dsimp [a]; positivity
  have hA : a ^ 2 = Y / 4 := by dsimp [a]; rw [div_pow, Real.sq_sqrt hY.le]; ring
  have hB : b ^ 2 = Y / 4 + h := by dsimp [b]; exact Real.sq_sqrt (by linarith)
  have hab : a ≤ b := Real.le_sqrt_of_sq_le (by rw [hA]; linarith)
  have hSub : S.filter (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + h) ⊆
      Finset.Icc ⌊a⌋₊ ⌊b⌋₊ := by
    intro m hm
    obtain ⟨hm, _, hUpper⟩ := Finset.mem_filter.mp hm
    refine Finset.mem_Icc.mpr ⟨?_, ?_⟩
    · exact_mod_cast (Nat.floor_le ha.le).trans (hS m hm)
    · exact Nat.le_floor (Real.le_sqrt_of_sq_le (hUpper.trans (add_le_add_left ht h)))
  have hc := Finset.card_le_card hSub
  rw [Nat.card_Icc] at hc
  have hna : ⌊a⌋₊ ≤ ⌊b⌋₊ + 1 := (Nat.floor_le_floor hab).trans (Nat.le_succ _)
  have hc' : (((S.filter (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + h)).card : ℕ) : ℝ) ≤
      ((⌊b⌋₊ : ℕ) : ℝ) + 1 - ((⌊a⌋₊ : ℕ) : ℝ) := by
    have hcast : ((S.filter (fun m : ℕ => t < (m : ℝ) ^ 2 && (m : ℝ) ^ 2 ≤ t + h)).card : ℝ) ≤
        ((⌊b⌋₊ + 1 - ⌊a⌋₊ : ℕ) : ℝ) := Nat.cast_le.mpr hc
    rwa [Nat.cast_sub hna, Nat.cast_add, Nat.cast_one] at hcast
  have hGap : b - a ≤ h / Real.sqrt Y := by
    rw [le_div_iff₀ (Real.sqrt_pos.mpr hY)]
    have hTwo : Real.sqrt Y = 2 * a := by dsimp [a]; ring
    rw [hTwo]
    calc
      (b - a) * (2 * a) ≤ (b - a) * (b + a) :=
        mul_le_mul_of_nonneg_left (by linarith) (sub_nonneg.mpr hab)
      _ = h := by nlinarith
  have hFloorB := Nat.floor_le (show 0 ≤ b from Real.sqrt_nonneg _)
  have hFloorA := Nat.lt_floor_add_one a
  linarith

/-- P0088 page 6 before display 20. Below Y over four the finite square
window is bounded by its length and the maximal coefficient. -/
theorem square_lower_edge (S : Finset ℕ) (c : ℕ → ℂ) {Y h K : ℝ}
    (hY : 0 < Y) (hh : 0 ≤ h) (hK : 0 ≤ K)
    (hS : ∀ m ∈ S, Real.sqrt Y / 2 ≤ (m : ℝ)) (hc : ∀ m ∈ S, ‖c m‖ ≤ K) :
    (∫ t in (Y / 4 - h)..(Y / 4), ‖∑ m ∈ S.filter
      (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + h), c m‖ ^ 2) ≤
      h * ((h / Real.sqrt Y + 2) * K) ^ 2 := by
  have hInt := short_sum_sq_intervalIntegrable S c h (Y / 4 - h) (Y / 4)
  have hmono := intervalIntegral.integral_mono_on (sub_le_self _ hh) hInt
    (intervalIntegrable_const (c := ((h / Real.sqrt Y + 2) * K) ^ 2))
    (fun t ht => by
      apply pow_le_pow_left₀ (norm_nonneg _)
      refine (norm_sum_le_of_le _ fun m hm => hc m (Finset.mem_filter.mp hm).1).trans ?_
      rw [Finset.sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (square_card_lower_edge_le S hY hh ht.2 hS) hK)
  rwa [intervalIntegral.integral_const, smul_eq_mul, show Y / 4 - (Y / 4 - h) = h by ring] at hmono

#print axioms square_prefix_sub
#print axioms square_card_lower_edge_le

end LeanLab.KumchevLiu2007.BlockSplit628
