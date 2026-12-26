import LeanLab.Cai2002.Wu25Elementary909
import Mathlib.Tactic.Tauto

/-!
Perelli and Pintz 1993 page 45 display 6 supplies the short window input
for the single character estimate used in Wu 1993 Lemma 2.5.
AI wrote the Lean code. Binary Goldbach is open.
-/

namespace LeanLab.Cai2002

open Filter Finset Real

/-- CONDITIONAL ON the short interval Siegel Walfisz estimate of Perelli and
Pintz 1993 page 45 display 6, specialized to nonprincipal characters. This gives the exact single character bound
in the lab split of Wu 1993 Lemma 2.5. -/
theorem wu25_single_char_bound_of_shortSW_909
    (hSW : ∀ R P : ℝ, 0 < R → 0 < P →
      ∃ K N₀ : ℝ, 0 < K ∧ ∀ N H : ℝ, N₀ ≤ N →
        N ^ (7 / 12 + (1 / 120 : ℝ)) ≤ H → H ≤ N →
        ∀ (f : ℕ) (χ : DirichletCharacter ℂ f), 1 ≤ f → (f : ℝ) ≤ log N ^ R →
          χ ≠ 1 →
          ‖∑ n ∈ Ioc ⌊N - H⌋₊ ⌊N⌋₊,
            (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod f)‖ ≤
          K * H * log N ^ (-P)) :
    ∀ ε r A : ℝ, 0 < ε → 0 < r → 0 < A →
      ∃ C : ℝ, 0 < C ∧ ∃ X0 : ℝ, ∀ X : ℝ, X0 ≤ X → ∀ y z u : ℝ,
        X ^ (3 / 5 + ε) ≤ y → y ≤ X → X / 2 < z → z ≤ 3 / 2 * X →
        0 ≤ u - z → u - z ≤ y / 2 →
        ∀ (f : ℕ) (χ : DirichletCharacter ℂ f), 2 ≤ f → χ.IsPrimitive →
          ‖∑ n ∈ (range (⌊u⌋₊ + 1)).filter (fun (n : ℕ) =>
              z < (n : ℝ) ∧ (n : ℝ) ≤ u),
            (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod f)‖ ≤
          C * (f : ℝ) ^ 2 * y / log X ^ (A + 4 * r + 4) := by
  intro ε r A hε hr hA
  let P : ℝ := A + 4 * r + 4
  have hP : 0 < P := by dsimp [P]; positivity
  let θ : ℝ := 7 / 12 + 1 / 120
  have hθ : 0 ≤ θ := by norm_num [θ]
  obtain ⟨K, N₀, hK, hwindow⟩ := hSW (2 * (P + 1)) P (by positivity) hP
  obtain ⟨T, hT⟩ := Filter.eventually_atTop.mp
    ((tendsto_rpow_atTop (show 0 < (1 / 120 : ℝ) by norm_num)).eventually_ge_atTop
      ((7 / 2 : ℝ) ^ θ))
  let C := max 4 (4 * K * (2 : ℝ) ^ P)
  refine ⟨C, (by norm_num : (0 : ℝ) < 4).trans_le (le_max_left _ _),
    max (max 3 T) (2 * max N₀ (exp 2)), ?_⟩
  intro X hX y z u hy hyX hz hz' hw hw' f χ hf hχ
  have hX3 : 3 ≤ X := (le_max_left _ _).trans ((le_max_left _ _).trans hX)
  have hXT : T ≤ X := (le_max_right _ _).trans ((le_max_left _ _).trans hX)
  have hX₁ : 1 ≤ X := by linarith
  have hXp : 0 < X := by linarith
  have hy₁ : 1 ≤ y := (Real.one_le_rpow hX₁ (by linarith)).trans hy
  have hf₁ : (1 : ℝ) ≤ f := by exact_mod_cast (show 1 ≤ f by omega)
  have hf₂ : (f : ℝ) ≤ (f : ℝ) ^ 2 := by nlinarith
  have hL : 0 < log X := Real.log_pos (by linarith)
  change _ ≤ C * (f : ℝ) ^ 2 * y / log X ^ P
  by_cases hlarge : log X ^ (P + 1) ≤ (f : ℝ) ^ 2
  · refine (wu25_single_char_bound_large_conductor_909 χ hX3 hy₁ hyX hz hz' hw hw' hlarge).trans ?_
    dsimp [C]
    gcongr
    exact le_max_left _ _
  let N := z + 2 * y
  have hN₀ : max N₀ (exp 2) ≤ N := by
    have := (le_max_right (max 3 T) (2 * max N₀ (exp 2))).trans hX
    dsimp [N]
    linarith
  have hNp : 0 < N := (exp_pos _).trans_le ((le_max_right _ _).trans hN₀)
  have hLN : 2 ≤ log N :=
    (Real.le_log_iff_exp_le hNp).2 ((le_max_right _ _).trans hN₀)
  have hLNp : 0 < log N := by linarith
  have hratio : log X ≤ 2 * log N := by
    have h2N : X ≤ 2 * N := by dsimp [N]; linarith
    have h2 : (2 : ℝ) ≤ N := by linarith [Real.add_one_le_exp (2 : ℝ),
      (le_max_right N₀ (exp 2)).trans hN₀]
    calc
      log X ≤ log (2 * N) := Real.log_le_log hXp h2N
      _ = log 2 + log N := Real.log_mul (by norm_num) hNp.ne'
      _ ≤ 2 * log N := by linarith [Real.log_le_log (by norm_num : (0 : ℝ) < 2) h2]
  have hfN : (f : ℝ) ≤ log N ^ (2 * (P + 1)) := by
    refine (hf₂.trans (le_of_lt (lt_of_not_ge hlarge))).trans ?_
    calc
      log X ^ (P + 1) ≤ ((log N) ^ (2 : ℝ)) ^ (P + 1) := by
        rw [Real.rpow_two]
        apply Real.rpow_le_rpow hL.le _ (by linarith)
        exact hratio.trans (by nlinarith)
      _ = _ := by rw [← Real.rpow_mul hLNp.le]
  have hY : N ^ θ ≤ y := by
    calc
      N ^ θ ≤ (7 / 2 * X) ^ θ :=
        Real.rpow_le_rpow hNp.le (by dsimp [N]; linarith) hθ
      _ = (7 / 2 : ℝ) ^ θ * X ^ θ := Real.mul_rpow (by norm_num) hXp.le
      _ ≤ X ^ (1 / 120 : ℝ) * X ^ θ :=
        mul_le_mul_of_nonneg_right (hT X hXT) (Real.rpow_nonneg hXp.le _)
      _ = X ^ (3 / 5 : ℝ) := by rw [← Real.rpow_add hXp]; norm_num [θ]
      _ ≤ X ^ (3 / 5 + ε) := Real.rpow_le_rpow_of_exponent_le hX₁ (by linarith)
      _ ≤ y := hy
  have hχ₁ : χ ≠ 1 := by
    have : NeZero f := ⟨by omega⟩
    intro he
    rw [DirichletCharacter.isPrimitive_def, he, DirichletCharacter.conductor_one] at hχ
    omega
  have hzu : z ≤ u := by linarith
  have huN : u ≤ N := by dsimp [N]; linarith
  have hz0 : 0 ≤ z := by linarith
  have hu0 := hz0.trans hzu
  have hNu : y ≤ N - u := by dsimp [N]; linarith
  have hNu' : N - u ≤ 2 * y := by dsimp [N]; linarith
  have hN₀' := (le_max_left _ _).trans hN₀
  have hz_bound := hwindow N (2 * y) hN₀' (hY.trans (by linarith))
    (by dsimp [N]; linarith) f χ (by omega) hfN hχ₁
  have hu_bound := hwindow N (N - u) hN₀' (hY.trans hNu)
    (sub_le_self _ hu0) f χ (by omega) hfN hχ₁
  rw [show N - 2 * y = z by dsimp [N]; ring] at hz_bound
  rw [sub_sub_cancel] at hu_bound
  let F (n : ℕ) : ℂ := (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod f)
  have hsplit : (∑ n ∈ Ioc ⌊z⌋₊ ⌊u⌋₊, F n) + (∑ n ∈ Ioc ⌊u⌋₊ ⌊N⌋₊, F n) =
      ∑ n ∈ Ioc ⌊z⌋₊ ⌊N⌋₊, F n := by
    simp only [← Ico_add_one_add_one_eq_Ioc]
    exact sum_Ico_consecutive F (Nat.succ_le_succ (Nat.floor_le_floor hzu))
      (Nat.succ_le_succ (Nat.floor_le_floor huN))
  have hdiff : (∑ n ∈ Ioc ⌊z⌋₊ ⌊u⌋₊, F n) =
      (∑ n ∈ Ioc ⌊z⌋₊ ⌊N⌋₊, F n) - (∑ n ∈ Ioc ⌊u⌋₊ ⌊N⌋₊, F n) := by
    rw [← hsplit, add_sub_cancel_right]
  have hb : ‖∑ n ∈ Ioc ⌊z⌋₊ ⌊u⌋₊, F n‖ ≤ 4 * K * y * log N ^ (-P) := by
    rw [hdiff]
    refine (norm_sub_le _ _).trans ((add_le_add hz_bound hu_bound).trans ?_)
    calc
      _ ≤ K * (2 * y) * log N ^ (-P) + K * (2 * y) * log N ^ (-P) := by gcongr
      _ = _ := by ring
  have hset : (range (⌊u⌋₊ + 1)).filter (fun (n : ℕ) => z < (n : ℝ) ∧ (n : ℝ) ≤ u) =
      Ioc ⌊z⌋₊ ⌊u⌋₊ := by
    ext n
    simp only [mem_filter, mem_range, mem_Ioc, Nat.lt_succ_iff, Nat.floor_lt hz0,
      Nat.le_floor_iff hu0]
    tauto
  rw [hset]
  refine hb.trans ?_
  have hPlog : (log X) ^ P ≤ (2 : ℝ) ^ P * log N ^ P := by
    rw [← Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hLNp.le]
    exact Real.rpow_le_rpow hL.le hratio hP.le
  rw [Real.rpow_neg hLNp.le, ← div_eq_mul_inv]
  apply (le_div_iff₀ (Real.rpow_pos_of_pos hL _)).2
  calc
    (4 * K * y / log N ^ P) * log X ^ P ≤
        (4 * K * y / log N ^ P) * ((2 : ℝ) ^ P * log N ^ P) := by gcongr
    _ = (4 * K * (2 : ℝ) ^ P) * y := by field_simp
    _ ≤ C * (f : ℝ) ^ 2 * y := by
      have hf_sq : (1 : ℝ) ≤ (f : ℝ) ^ 2 := hf₁.trans hf₂
      calc
        _ ≤ C * y := mul_le_mul_of_nonneg_right (le_max_right _ _) (by linarith)
        _ = C * 1 * y := by ring
        _ ≤ _ := by gcongr

end LeanLab.Cai2002
