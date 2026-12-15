/-
P0068 Zhan 1991, page 268 second line with page 266 display (3.13), read for (3.12) by page 269:
the three steps that branch free-nv-13/task9021 wrote into the body of the leaf
`fj_single_poly_S9` of the existing file `LeanLab/LeanLab/task3912/FreeNvMinimaxS9.lean`, moved
here so that the existing file gains no sorry. The branch chose `M_j = 0`, `N_j = ⌊2 N_v j⌋₊` and
the coefficients `a(n) = a_{j+1}(n)` on `I_j = (N_v j, 2 N_v j]` and `0` off it, and left three
goals open. This file discharges all three: the representation and the coefficient bound are
PROVED, and the window inequality `N_j ≤ N_v j` is refuted. That window inequality is what the
leaf needs, so the leaf `fj_single_poly_S9` is FALSE as cut, which is the in-tree
`fj_single_poly_S9_false` and is why no assembly of the branch's skeleton is landed here. The
re-cut of the leaf is a human decision.
Source: papers/P0068.pdf, journal pages 262, 266 and 268, pdf pages 4, 8 and 10. AI-written Lean
code, Claude, checked only by the Lean kernel. Binary Goldbach is OPEN.
-/
import LeanLab.task3912.FreeNvMinimaxS9

namespace LeanLab.Task9021
open LeanLab.Zhan1991

noncomputable section

/-! ### Bounds carried over from the parent module

The parent module holds these as `private` theorems, so they cannot be named from here; the
statements and proofs are the same ones, copied. -/

/-- `20 log 2 ≤ log N` for `N ≥ 2^21`. -/
private theorem logN_big_9021 (N : ℕ) (hN : (2 : ℝ) ^ 21 ≤ (N : ℝ)) :
    20 * Real.log 2 ≤ Real.log (N : ℝ) := by
  have h1 : Real.log ((2 : ℝ) ^ 21) ≤ Real.log (N : ℝ) := Real.log_le_log (by positivity) hN
  rw [Real.log_pow] at h1
  push_cast at h1
  have h2 : (0 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  linarith

/-- `2 ≤ log N` for `N ≥ 2^21`. -/
private theorem logN_ge_two_9021 (N : ℕ) (hN : (2 : ℝ) ^ 21 ≤ (N : ℝ)) :
    (2 : ℝ) ≤ Real.log (N : ℝ) := by
  have h1 := logN_big_9021 N hN
  have h2 : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
  linarith

/-- `Finset.prod_le_prod` for `ℝ`; this Mathlib has no `MulLeftMono ℝ` instance. -/
private theorem prod_le_prod_real_9021 {ι : Type*} (s : Finset ι) (f g : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (h : ∀ i ∈ s, f i ≤ g i) : ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hfa : 0 ≤ f a := hf a (Finset.mem_insert_self a t)
    have hfg : f a ≤ g a := h a (Finset.mem_insert_self a t)
    have hga : 0 ≤ g a := le_trans hfa hfg
    have hPf : 0 ≤ ∏ i ∈ t, f i :=
      Finset.prod_nonneg (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    have hP : ∏ i ∈ t, f i ≤ ∏ i ∈ t, g i :=
      ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
        (fun i hi => h i (Finset.mem_insert_of_mem hi))
    nlinarith [mul_le_mul hfg hP hPf hga]

/-- Under `Cond35`, every single `N_j` is at most `2^19 N`. -/
private theorem Nv_le_mul_9021 (N : ℕ) (Nv : Fin 20 → ℝ) (hC : Cond35 N Nv) (x : Fin 20) :
    Nv x ≤ (N : ℝ) * 2 ^ 19 := by
  have hsplit : ∏ j : Fin 20, Nv j = Nv x * ∏ j ∈ (Finset.univ.erase x), Nv j :=
    (Finset.mul_prod_erase _ Nv (Finset.mem_univ x)).symm
  have hcard : ((Finset.univ.erase x : Finset (Fin 20))).card = 19 := by
    simp [Finset.card_erase_of_mem, Finset.card_univ]
  have hstep : (1 / 2 : ℝ) ^ 19 ≤ ∏ j ∈ (Finset.univ.erase x : Finset (Fin 20)), Nv j := by
    calc (1 / 2 : ℝ) ^ 19 = ∏ _j ∈ (Finset.univ.erase x : Finset (Fin 20)), (1 / 2 : ℝ) := by
          rw [Finset.prod_const, hcard]
      _ ≤ ∏ j ∈ (Finset.univ.erase x : Finset (Fin 20)), Nv j :=
          prod_le_prod_real_9021 (Finset.univ.erase x) (fun _ => (1 / 2 : ℝ)) Nv
            (fun _ _ => by norm_num) (fun j _ => hC.1 j)
  have hNv0 : (0 : ℝ) ≤ Nv x := by linarith [hC.1 x]
  have h1 : Nv x * (1 / 2 : ℝ) ^ 19 ≤ (N : ℝ) := by
    have h2 : Nv x * (1 / 2 : ℝ) ^ 19 ≤
        Nv x * ∏ j ∈ (Finset.univ.erase x : Finset (Fin 20)), Nv j :=
      mul_le_mul_of_nonneg_left hstep hNv0
    rw [← hsplit] at h2
    exact le_trans h2 hC.2.2.1
  have h3 : (1 / 2 : ℝ) ^ 19 = 1 / 524288 := by norm_num
  rw [h3] at h1
  nlinarith [h1]

/-- `‖a_j(m)‖` is at most `max 1 |log m|`: the three cases are `log m`, `1` and `μ(m)`. -/
private theorem aj_norm_le_max_9021 (j m : ℕ) : ‖aj j m‖ ≤ max 1 |Real.log (m : ℝ)| := by
  unfold aj
  split_ifs with h1 h2
  · rw [Complex.norm_real, Real.norm_eq_abs]
    exact le_max_right _ _
  · rw [norm_one]
    exact le_max_left _ _
  · have hμ : ‖((ArithmeticFunction.moebius m : ℤ) : ℂ)‖ ≤ 1 := by
      rw [Complex.norm_intCast]
      have h := ArithmeticFunction.abs_moebius_le_one (n := m)
      have h2 : ((|ArithmeticFunction.moebius m| : ℤ) : ℝ) ≤ ((1 : ℤ) : ℝ) := by
        exact_mod_cast h
      rwa [Int.cast_abs, Int.cast_one] at h2
    exact le_trans hμ (le_max_left _ _)

/-- `‖a_j(m)‖ ≤ 2 log N` for `j ≥ 1` and `1 ≤ m ≤ 2^20 N`. -/
private theorem aj_norm_le_9021 (N : ℕ) (hN : (2 : ℝ) ^ 21 ≤ (N : ℝ)) {m j : ℕ} (hm : 1 ≤ m)
    (hmN : (m : ℝ) ≤ 2 ^ 20 * (N : ℝ)) (hj : 1 ≤ j) :
    ‖aj j m‖ ≤ 2 * Real.log (N : ℝ) := by
  have hlogN : (2 : ℝ) ≤ Real.log (N : ℝ) := logN_ge_two_9021 N hN
  have hlog20 : 20 * Real.log 2 ≤ Real.log (N : ℝ) := logN_big_9021 N hN
  have hNpos : (0 : ℝ) < (N : ℝ) := by linarith
  have hm0 : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hlogm : |Real.log (m : ℝ)| ≤ 2 * Real.log (N : ℝ) := by
    have hnn : 0 ≤ Real.log (m : ℝ) := Real.log_nonneg (by exact_mod_cast hm)
    have hle : Real.log (m : ℝ) ≤ Real.log (2 ^ 20 * (N : ℝ)) := Real.log_le_log hm0 hmN
    rw [Real.log_mul (by norm_num) (ne_of_gt hNpos), Real.log_pow] at hle
    push_cast at hle
    rw [abs_of_nonneg hnn]
    linarith
  refine le_trans (aj_norm_le_max_9021 j m) (max_le ?_ hlogm)
  linarith

/-- The members of `I_j = (N_j, 2N_j]` are `1 ≤ n ≤ ⌊2N_j⌋`. -/
private theorem mem_dyad_bounds_9021 {x : ℝ} {n : ℕ} (h : n ∈ dyad x) :
    1 ≤ n ∧ n ≤ ⌊2 * x⌋₊ := by
  simp only [dyad, Finset.mem_filter, Finset.mem_Icc] at h
  exact h.1

/-! ### Step 1, page 264 display (3.6): the branch's representation -/

/-- LEAF: page 264 display (3.6), the first of the three steps the branch left open in the body of
`fj_single_poly_S9`: with `M_j = 0`, `N_j = ⌊2 N_v j⌋₊` and `a(n)` the coefficient `a_{j+1}(n)` on
`I_j` and `0` off it, the sum over the window `(0, N_j]` reproduces `f_j`, since
`I_j ⊆ {1, …, ⌊2 N_v j⌋₊}` is exactly the part of the window where `a` does not vanish. -/
theorem fj_single_poly_S9_rep (Nv : Fin 20 → ℝ) (j : Fin 20) (q : ℕ)
    (χ : DirichletCharacter ℂ q) (s : ℂ) :
    fj (j.val + 1) (Nv j) χ s
      = ∑ n ∈ Finset.Icc (0 + 1) (0 + ⌊2 * Nv j⌋₊),
          (if n ∈ dyad (Nv j) then aj (j.val + 1) n else 0) * χ n * (n : ℂ) ^ (-s) := by
  have hset : (Finset.Icc 1 ⌊2 * Nv j⌋₊).filter (fun n => n ∈ dyad (Nv j)) = dyad (Nv j) := by
    ext n
    simp only [Finset.mem_filter, dyad]
    tauto
  have hstep : ∀ n : ℕ, (if n ∈ dyad (Nv j) then aj (j.val + 1) n else 0) * χ n * (n : ℂ) ^ (-s)
      = if n ∈ dyad (Nv j) then aj (j.val + 1) n * χ n * (n : ℂ) ^ (-s) else 0 := by
    intro n
    by_cases h : n ∈ dyad (Nv j) <;> simp [h]
  rw [fj, Nat.zero_add, Nat.zero_add]
  simp only [hstep]
  rw [← Finset.sum_filter, hset]

/-! ### Step 2, page 263: the coefficient bound -/

/-- LEAF: page 263, the second of the three steps the branch left open in the body of
`fj_single_poly_S9`: the coefficients `a(n)` of step 1 are bounded by `(log N)^{40}`. Off `I_j`
they are `0`; on `I_j` they are `a_{j+1}(n)`, which is `log n`, `1` or `μ(n)`, and `n ≤ 2 N_v j ≤
2^20 N` there, so `‖a(n)‖ ≤ 2 log N ≤ (log N)^{40}` once `log N ≥ 2`. -/
theorem fj_single_poly_S9_coeff (N : ℕ) (Nv : Fin 20 → ℝ) (hN : (2 : ℝ) ^ 21 ≤ (N : ℝ))
    (hC : Cond35 N Nv) (j : Fin 20) (n : ℕ) :
    ‖(if n ∈ dyad (Nv j) then aj (j.val + 1) n else 0)‖ ≤ Real.log (N : ℝ) ^ ((40 : ℕ) : ℝ) := by
  have hL2 : (2 : ℝ) ≤ Real.log (N : ℝ) := logN_ge_two_9021 N hN
  have hL0 : (0 : ℝ) ≤ Real.log (N : ℝ) := by linarith
  rw [Real.rpow_natCast]
  by_cases hn : n ∈ dyad (Nv j)
  · rw [if_pos hn]
    have hb : ‖aj (j.val + 1) n‖ ≤ 2 * Real.log (N : ℝ) := by
      have hm := mem_dyad_bounds_9021 hn
      have hx := Nv_le_mul_9021 N Nv hC j
      have hfloor : ((⌊2 * Nv j⌋₊ : ℕ) : ℝ) ≤ 2 * Nv j :=
        Nat.floor_le (by linarith [hC.1 j])
      have hn1 : (n : ℝ) ≤ (⌊2 * Nv j⌋₊ : ℝ) := by exact_mod_cast hm.2
      have hmN : (n : ℝ) ≤ 2 ^ 20 * (N : ℝ) := by nlinarith [hn1, hfloor, hx]
      exact aj_norm_le_9021 N hN hm.1 hmN (by omega)
    have hLL : 2 * Real.log (N : ℝ) ≤ Real.log (N : ℝ) * Real.log (N : ℝ) := by nlinarith
    have hpow : Real.log (N : ℝ) ≤ Real.log (N : ℝ) ^ 39 := by
      have h1 : Real.log (N : ℝ) ^ (1 : ℕ) ≤ Real.log (N : ℝ) ^ 39 :=
        pow_le_pow_right₀ (by linarith : (1 : ℝ) ≤ Real.log (N : ℝ)) (by norm_num)
      simpa using h1
    have hmul : Real.log (N : ℝ) * Real.log (N : ℝ) ≤
        Real.log (N : ℝ) * Real.log (N : ℝ) ^ 39 :=
      mul_le_mul_of_nonneg_left hpow hL0
    have h40 : Real.log (N : ℝ) * Real.log (N : ℝ) ^ 39 = Real.log (N : ℝ) ^ 40 :=
      (pow_succ' (Real.log (N : ℝ)) 39).symm
    linarith
  · rw [if_neg hn, norm_zero]
    positivity

/-! ### Step 3, the window inequality: refuted -/

/-- REFUTED: the third of the three steps the branch left open in the body of
`fj_single_poly_S9`, the window inequality `N_j ≤ N_v j` for its choice `N_j = ⌊2 N_v j⌋₊`
under `1/2 ≤ N_v j`. At `N_v j = 1/2` the floor is `1`, so the step fails at the smallest factor
`Cond35` allows, and there is no smaller window that could have been chosen. -/
theorem fj_single_poly_S9_window_false :
    ¬ ∀ x : ℝ, (1 / 2 : ℝ) ≤ x → ((⌊2 * x⌋₊ : ℕ) : ℝ) ≤ x := by
  intro h
  have h1 : ((⌊2 * (1 / 2 : ℝ)⌋₊ : ℕ) : ℝ) ≤ 1 / 2 := h (1 / 2) (le_refl _)
  have h2 : ⌊2 * (1 / 2 : ℝ)⌋₊ = 1 := by norm_num
  rw [h2] at h1
  have h3 : (1 : ℝ) ≤ 1 / 2 := by simpa using h1
  linarith

/-- LEAF, REFUTED at the source: a window `(M, M + N']` of length `N' ≤ 1/2` contains no positive
integer, so at `N_v j = 1/2`, where `I_j = (1/2, 1] ∩ ℕ = {1}` and `f_j = 1`, no choice of the
branch's window can represent `f_j`. This is the structural reason the leaf `fj_single_poly_S9`
fails, stated without the character and the exponents. -/
theorem no_tiny_window_9021 (M Nn : ℕ) (hNn : (Nn : ℝ) ≤ 1 / 2) :
    ¬ (1 ∈ Finset.Icc (M + 1) (M + Nn)) := by
  intro h
  have h0 : Nn = 0 := by
    have h1 : Nn < 1 := by
      have : (Nn : ℝ) < 1 := by linarith
      exact_mod_cast this
    exact Nat.lt_one_iff.mp h1
  rw [h0, Nat.add_zero] at h
  simp only [Finset.mem_Icc] at h
  omega

/-! ### The assembly the branch's skeleton was aiming at -/

/-- PROVED from the two steps above and the window inequality `hwin`, which
`fj_single_poly_S9_window_false` refutes: this is exactly the leaf `fj_single_poly_S9` with the
branch's choices `c₁ = 40`, `N₀ = 2^21`, `M_j = 0`, `N_j = ⌊2 N_v j⌋₊`. Since `hwin` is false the
hypothesis cannot be discharged, which is why the leaf itself is FALSE as cut, as the in-tree
`fj_single_poly_S9_false` records. -/
theorem fj_single_poly_S9_of_window
    (hwin : ∀ x : ℝ, (1 / 2 : ℝ) ≤ x → ((⌊2 * x⌋₊ : ℕ) : ℝ) ≤ x) :
    ∃ c1 N₀ : ℝ, 0 ≤ c1 ∧ ∀ (N : ℕ) (Nv : Fin 20 → ℝ) (j : Fin 20),
      N₀ ≤ N → Cond35 N Nv →
      ∃ (Mj Nj : ℕ) (a : ℕ → ℂ),
        (∀ (q : ℕ) (χ : DirichletCharacter ℂ q) (s : ℂ),
          fj (j.val + 1) (Nv j) χ s =
            ∑ n ∈ Finset.Icc (Mj + 1) (Mj + Nj), a n * χ n * (n : ℂ) ^ (-s)) ∧
        (∀ n, ‖a n‖ ≤ Real.log N ^ c1) ∧
        (Nj : ℝ) ≤ Nv j ∧ ((Mj + Nj : ℝ) ≤ 2 * Nv j) := by
  refine ⟨40, 2 ^ 21, by norm_num, ?_⟩
  intro N Nv j hN hC
  refine ⟨0, ⌊2 * Nv j⌋₊,
    fun n => if n ∈ dyad (Nv j) then aj (j.val + 1) n else 0, ?_, ?_, ?_, ?_⟩
  · intro q χ s
    exact fj_single_poly_S9_rep Nv j q χ s
  · intro n
    exact fj_single_poly_S9_coeff N Nv hN hC j n
  · exact hwin (Nv j) (hC.1 j)
  · have h : ((⌊2 * Nv j⌋₊ : ℕ) : ℝ) ≤ 2 * Nv j :=
      Nat.floor_le (by linarith [hC.1 j])
    simpa using h

end

end LeanLab.Task9021
