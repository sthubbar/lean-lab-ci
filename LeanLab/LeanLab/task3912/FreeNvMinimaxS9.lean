/-
P0068 Zhan 1991, page 268 second line with page 266 display (3.13), read for (3.12) by page 269:
the three steps that the branch free-nv-minimax/task3912 wrote into the existing file
Zhan1991/SPLIT_mvFJ_312_S9.lean, moved here so that the existing file gains no sorry. Each step
is a LEAF. The branch stopped before assembling the leaf `FJ_dirpoly_312_leaf_S9` of that existing
file from them, and this repair lands the decomposition as it stands and adds no new mathematics.
Source: papers/P0068.pdf, journal pages 262, 266 and 268, pdf pages 4, 8 and 10. AI-written Lean
code, Claude, checked only by the Lean kernel. Binary Goldbach is OPEN.
-/
import LeanLab.Zhan1991.SPLIT_mvFJ_312_S9

namespace LeanLab.Task3912
open LeanLab.Zhan1991

noncomputable section

/-- LEAF: page 264 display (3.6) with page 263: every factor `f_j` of display (3.6) is a finite
Dirichlet polynomial with support in `(N_j, 2N_j]` and coefficients `a_j(n)` bounded by
`(log N)^{c_1}`, since `a_j(n)` is `log n`, `1` or `μ(n)`. -/
theorem fj_single_poly_S9 :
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
  let x : ℝ := Nv j
  let B : ℕ := ⌊2 * x⌋₊
  let a : ℕ → ℂ := fun n =>
    if n ∈ dyad x then aj (j.val + 1) n else 0
  refine ⟨0, B, a, ?_, ?_, ?_, ?_⟩
  · intro q χ s
    sorry
  · intro n
    sorry
  · sorry
  · have hfloor : ((B : ℝ)) ≤ 2 * x := by
      dsimp [B]
      exact Nat.floor_le (by have := hC.1 j; linarith)
    dsimp [B]
    simpa [Nat.zero_add] using hfloor

/-- CHECKED REFUTATION of the LEAF `fj_single_poly_S9`: it is FALSE as stated. A factor with
`N_j ∈ [1/2, 1)` has `I_j = (N_j, 2N_j] ∩ ℕ = {1}`, so `f_j` is the constant `1` when
`2 ≤ j ≤ 10` (`a_j(1) = 1`); but `(N_j : ℝ) ≤ N_v` forces `N' = 0` and then
`Icc (M+1) (M+N') = ∅`, whose sum is `0`. `Cond35` allows `N_j = 1/2` for a single factor
`j` with `j.val ≥ 10` and no upper bound on the factor `j = 0` (`N/2 ^ 20`), so the
counterexample survives for every `N₀`. Take `N ≥ max N₀ 2^19`, `Nv ⟨1⟩ = 1/2`,
`Nv ⟨0⟩ = N/2^20`, `Nv j = 1` otherwise, `j = ⟨1⟩`, `q = 2`, `χ = 1`, `s = 0`. -/
theorem fj_single_poly_S9_false :
    ¬ (∃ c1 N₀ : ℝ, 0 ≤ c1 ∧ ∀ (N : ℕ) (Nv : Fin 20 → ℝ) (j : Fin 20),
      N₀ ≤ N → Cond35 N Nv →
      ∃ (Mj Nj : ℕ) (a : ℕ → ℂ),
        (∀ (q : ℕ) (χ : DirichletCharacter ℂ q) (s : ℂ),
          fj (j.val + 1) (Nv j) χ s =
            ∑ n ∈ Finset.Icc (Mj + 1) (Mj + Nj), a n * χ n * (n : ℂ) ^ (-s)) ∧
        (∀ n, ‖a n‖ ≤ Real.log N ^ c1) ∧
        (Nj : ℝ) ≤ Nv j ∧ ((Mj + Nj : ℝ) ≤ 2 * Nv j)) := by
  rintro ⟨c1, N0, _, H⟩
  obtain ⟨N, hN⟩ := exists_nat_ge (max N0 (2 ^ 19 : ℝ))
  have hN0 : N0 ≤ (N : ℝ) := le_trans (le_max_left _ _) hN
  have hN19 : (2 : ℝ) ^ 19 ≤ (N : ℝ) := le_trans (le_max_right _ _) hN
  have hNpos : (0 : ℝ) < (N : ℝ) := by
    have : (0 : ℝ) < (2 : ℝ) ^ 19 := by positivity
    linarith
  let a1 : Fin 20 := ⟨1, by norm_num⟩
  let a0 : Fin 20 := ⟨0, by norm_num⟩
  have ha01 : a0 ≠ a1 := by
    intro h
    have hv := congrArg Fin.val h
    simp only [a0, a1] at hv
    exact absurd hv (by norm_num)
  let c : ℝ := (N : ℝ) / 2 ^ 20
  have hc : (1 / 2 : ℝ) ≤ c := by
    show (1 : ℝ) / 2 ≤ (N : ℝ) / 2 ^ 20
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 2 ^ 20)]
    nlinarith [hN19]
  let Nv : Fin 20 → ℝ := fun j => if j = a1 then 1 / 2 else if j = a0 then c else 1
  have hva1 : Nv a1 = 1 / 2 := by
    show (if a1 = a1 then (1 : ℝ) / 2 else if a1 = a0 then c else 1) = 1 / 2
    rw [if_pos rfl]
  have hva0 : Nv a0 = c := by
    show (if a0 = a1 then (1 : ℝ) / 2 else if a0 = a0 then c else 1) = c
    rw [if_neg ha01, if_pos rfl]
  have hprod : ∏ j : Fin 20, Nv j = c / 2 := by
    have hmem1 : a1 ∈ (Finset.univ : Finset (Fin 20)) := Finset.mem_univ _
    have hmem0 : a0 ∈ (Finset.univ : Finset (Fin 20)).erase a1 :=
      Finset.mem_erase.mpr ⟨ha01, Finset.mem_univ _⟩
    have hnone : ∀ j ∈ ((Finset.univ : Finset (Fin 20)).erase a1).erase a0, Nv j = 1 := by
      intro j hj
      rw [Finset.mem_erase] at hj
      obtain ⟨hj0, hj1⟩ := hj
      rw [Finset.mem_erase] at hj1
      obtain ⟨hj1, _⟩ := hj1
      show (if j = a1 then (1 : ℝ) / 2 else if j = a0 then c else 1) = 1
      rw [if_neg hj1, if_neg hj0]
    rw [← Finset.mul_prod_erase (Finset.univ : Finset (Fin 20)) Nv hmem1, hva1]
    rw [← Finset.mul_prod_erase ((Finset.univ : Finset (Fin 20)).erase a1) Nv hmem0, hva0]
    rw [Finset.prod_eq_one hnone]
    ring
  have hdiv : c / 2 = (N : ℝ) / 2 ^ 21 := by
    show ((N : ℝ) / 2 ^ 20) / 2 = (N : ℝ) / 2 ^ 21
    rw [div_div]
    norm_num
  have hC : Cond35 N Nv := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro j
      by_cases h1 : j = a1
      · rw [h1, hva1]
      · by_cases h0 : j = a0
        · rw [h0, hva0]; exact hc
        · show (1 : ℝ) / 2 ≤ (if j = a1 then (1 : ℝ) / 2 else if j = a0 then c else 1)
          rw [if_neg h1, if_neg h0]; norm_num
    · rw [hprod, hdiv]
    · rw [hprod, hdiv]
      rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 2 ^ 21)]
      nlinarith [hNpos]
    · intro j hj
      have hj1 : j ≠ a1 := by
        intro h; rw [h] at hj; simp only [a1] at hj; omega
      have hj0 : j ≠ a0 := by
        intro h; rw [h] at hj; simp only [a0] at hj; omega
      show (if j = a1 then (1 : ℝ) / 2 else if j = a0 then c else 1) ≤ (N : ℝ) ^ (1 / 10 : ℝ)
      rw [if_neg hj1, if_neg hj0]
      have hN1 : (1 : ℝ) ≤ (N : ℝ) := by nlinarith [hN19]
      exact Real.one_le_rpow hN1 (by norm_num)
  obtain ⟨Mj, Nj, a, hid, -, hNj, -⟩ := H N Nv a1 hN0 hC
  rw [hva1] at hNj
  have hNj0 : Nj = 0 := by
    have h2 : (Nj : ℝ) < 1 := by linarith
    have h3 : Nj < 1 := by exact_mod_cast h2
    exact Nat.lt_one_iff.mp h3
  have hempty : Finset.Icc (Mj + 1) (Mj + Nj) = ∅ := by
    rw [hNj0, Nat.add_zero]
    exact Finset.Icc_eq_empty_of_lt (Nat.lt_succ_self Mj)
  have hdyad : dyad (1 / 2) = {1} := by
    have h2 : (2 : ℝ) * (1 / 2) = 1 := by norm_num
    ext n
    simp only [dyad, h2, Nat.floor_one, Finset.Icc_self, Finset.mem_filter,
      Finset.mem_singleton]
    constructor
    · rintro ⟨h1, -⟩; exact h1
    · rintro rfl; exact ⟨rfl, by norm_num⟩
  have hL : fj (a1.val + 1) (Nv a1) (1 : DirichletCharacter ℂ 2) 0 = 1 := by
    rw [hva1]
    simp only [fj]
    rw [hdyad, Finset.sum_singleton]
    simp [a1, aj]
  have key := hid 2 (1 : DirichletCharacter ℂ 2) 0
  rw [hL, hempty, Finset.sum_empty] at key
  exact one_ne_zero key


/-! ### Helpers for `prod_fj_poly_S9` -/

/-- The number of functions on `s` with values in a fixed set `u` is `u.card ^ s.card`. -/
private theorem card_pi_const {α : Type*} [DecidableEq α] (s : Finset α) (u : Finset ℕ) :
    (s.pi (fun _ => u)).card = u.card ^ s.card := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.pi_insert ha, Finset.card_biUnion]
    · have hcard : ∀ b ∈ u,
          ((s.pi (fun _ : α => u)).image (Finset.Pi.cons s a b)).card
            = (s.pi (fun _ : α => u)).card :=
        fun b _ => Finset.card_image_of_injective _ (Finset.Pi.cons_injective ha)
      rw [Finset.sum_congr rfl hcard, Finset.sum_const, ih, Finset.card_insert_of_notMem ha,
        smul_eq_mul, pow_succ]
      ring
    · intro b hb b' hb' hne
      show Disjoint ((s.pi (fun _ : α => u)).image (Finset.Pi.cons s a b))
        ((s.pi (fun _ : α => u)).image (Finset.Pi.cons s a b'))
      rw [Finset.disjoint_left]
      intro f hf hf'
      rw [Finset.mem_image] at hf hf'
      obtain ⟨g, -, rfl⟩ := hf
      obtain ⟨g', -, hgg⟩ := hf'
      have h2 := congrArg (fun (h : ∀ a' ∈ insert a s, ℕ) => h a (Finset.mem_insert_self a s)) hgg
      simp only [Finset.Pi.cons_same] at h2
      exact hne h2.symm

/-- `20 log 2 ≤ log N` for `N ≥ 2^21`. -/
private theorem logN_big (N : ℕ) (hN : (2 : ℝ) ^ 21 ≤ (N : ℝ)) :
    20 * Real.log 2 ≤ Real.log (N : ℝ) := by
  have h1 : Real.log ((2 : ℝ) ^ 21) ≤ Real.log (N : ℝ) := Real.log_le_log (by positivity) hN
  rw [Real.log_pow] at h1
  push_cast at h1
  have h2 : (0 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  linarith

/-- `2 ≤ log N` for `N ≥ 2^21`. -/
private theorem logN_ge_two (N : ℕ) (hN : (2 : ℝ) ^ 21 ≤ (N : ℝ)) :
    (2 : ℝ) ≤ Real.log (N : ℝ) := by
  have h1 := logN_big N hN
  have h2 : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
  linarith

/-- `Finset.prod_le_prod` for `ℝ`; this Mathlib has no `MulLeftMono ℝ` instance. -/
private theorem prod_le_prod_real {ι : Type*} (s : Finset ι) (f g : ι → ℝ)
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

/-- `Finset.prod_le_pow_card` for `ℝ`. -/
private theorem prod_le_pow_card_real {ι : Type*} (s : Finset ι) (f : ι → ℝ) {a : ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) (h : ∀ i ∈ s, f i ≤ a) : ∏ i ∈ s, f i ≤ a ^ s.card := by
  classical
  calc ∏ i ∈ s, f i ≤ ∏ _i ∈ s, a :=
        prod_le_prod_real s f (fun _ => a) hf (fun i hi => h i hi)
    _ = a ^ s.card := by rw [Finset.prod_const]

/-- Under `Cond35` and `N ≥ 2^21`, every single `N_j` is at most `2^19 N`. -/
private theorem Nv_le_mul (N : ℕ) (Nv : Fin 20 → ℝ) (hC : Cond35 N Nv) (x : Fin 20) :
    Nv x ≤ (N : ℝ) * 2 ^ 19 := by
  have hsplit : ∏ j : Fin 20, Nv j = Nv x * ∏ j ∈ (Finset.univ.erase x), Nv j :=
    (Finset.mul_prod_erase _ Nv (Finset.mem_univ x)).symm
  have hcard : ((Finset.univ.erase x : Finset (Fin 20))).card = 19 := by
    simp [Finset.card_erase_of_mem, Finset.card_univ]
  have hstep : (1 / 2 : ℝ) ^ 19 ≤ ∏ j ∈ (Finset.univ.erase x : Finset (Fin 20)), Nv j := by
    calc (1 / 2 : ℝ) ^ 19 = ∏ _j ∈ (Finset.univ.erase x : Finset (Fin 20)), (1 / 2 : ℝ) := by
          rw [Finset.prod_const, hcard]
      _ ≤ ∏ j ∈ (Finset.univ.erase x : Finset (Fin 20)), Nv j :=
          prod_le_prod_real (Finset.univ.erase x) (fun _ => (1 / 2 : ℝ)) Nv
            (fun _ _ => by norm_num) (fun j _ => hC.1 j)
  have hNv0 : (0 : ℝ) ≤ Nv x := by linarith [hC.1 x]
  have h1 : Nv x * (1 / 2 : ℝ) ^ 19 ≤ (N : ℝ) := by
    have h2 : Nv x * (1 / 2 : ℝ) ^ 19 ≤ Nv x * ∏ j ∈ (Finset.univ.erase x : Finset (Fin 20)), Nv j :=
      mul_le_mul_of_nonneg_left hstep hNv0
    rw [← hsplit] at h2
    exact le_trans h2 hC.2.2.1
  have h3 : (1 / 2 : ℝ) ^ 19 = 1 / 524288 := by norm_num
  rw [h3] at h1
  nlinarith [h1]

/-- `‖a_j(m)‖` is at most `max 1 |log m|`: the three cases are `log m`, `1` and `μ(m)`. -/
private theorem aj_norm_le_max (j m : ℕ) : ‖aj j m‖ ≤ max 1 |Real.log (m : ℝ)| := by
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
private theorem aj_norm_le (N : ℕ) (hN : (2 : ℝ) ^ 21 ≤ (N : ℝ)) {m j : ℕ} (hm : 1 ≤ m)
    (hmN : (m : ℝ) ≤ 2 ^ 20 * (N : ℝ)) (hj : 1 ≤ j) :
    ‖aj j m‖ ≤ 2 * Real.log (N : ℝ) := by
  have hlogN : (2 : ℝ) ≤ Real.log (N : ℝ) := logN_ge_two N hN
  have hlog20 : 20 * Real.log 2 ≤ Real.log (N : ℝ) := logN_big N hN
  have hNpos : (0 : ℝ) < (N : ℝ) := by linarith
  have hm0 : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hlogm : |Real.log (m : ℝ)| ≤ 2 * Real.log (N : ℝ) := by
    have hnn : 0 ≤ Real.log (m : ℝ) := Real.log_nonneg (by exact_mod_cast hm)
    have hle : Real.log (m : ℝ) ≤ Real.log (2 ^ 20 * (N : ℝ)) := Real.log_le_log hm0 hmN
    rw [Real.log_mul (by norm_num) (ne_of_gt hNpos), Real.log_pow] at hle
    push_cast at hle
    rw [abs_of_nonneg hnn]
    linarith
  refine le_trans (aj_norm_le_max j m) (max_le ?_ hlogm)
  linarith

/-- `(Π f_i)^z = Π f_i^z` for natural numbers `f_i`. -/
private theorem natCast_prod_cpow_S9 {ι : Type*} (s : Finset ι) (f : ι → ℕ) (z : ℂ) :
    ((∏ i ∈ s, f i : ℕ) : ℂ) ^ z = ∏ i ∈ s, ((f i : ℕ) : ℂ) ^ z := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, Nat.cast_mul,
      Complex.natCast_mul_natCast_cpow, ih]

/-- A product of finite Dirichlet series with character `χ` over positive integers `n ≤ B_i` is
the Dirichlet series over `1 ≤ m ≤ Π B_i` with the convolved coefficients. Copied from the proved
`LeanLab.Zhan1991.prod_dirpoly_S9`, which lives in a module this file does not import. -/
private theorem prod_dirpoly_S9 {ι : Type*} [DecidableEq ι] {q : ℕ} (s : Finset ι)
    (t : ι → Finset ℕ) (B : ι → ℕ) (ht : ∀ i, ∀ n ∈ t i, 1 ≤ n ∧ n ≤ B i) (c : ι → ℕ → ℂ)
    (χ : DirichletCharacter ℂ q) (z : ℂ) :
    ∏ i ∈ s, ∑ n ∈ t i, c i n * χ n * (n : ℂ) ^ (-z)
      = ∑ m ∈ Finset.Icc 1 (∏ i ∈ s, B i),
          (∑ p ∈ (s.pi t).filter (fun p => ∏ x ∈ s.attach, p x x.2 = m),
            ∏ x ∈ s.attach, c x (p x x.2)) * χ m * (m : ℂ) ^ (-z) := by
  rw [Finset.prod_sum]
  have hmap : ∀ p ∈ s.pi t, (∏ x ∈ s.attach, p x x.2) ∈ Finset.Icc 1 (∏ i ∈ s, B i) := by
    intro p hp
    rw [Finset.mem_pi] at hp
    rw [Finset.mem_Icc]
    constructor
    · exact Finset.one_le_prod (fun x _ => (ht x (p x x.2) (hp x x.2)).1)
    · rw [← Finset.prod_attach s B]
      exact Finset.prod_le_prod (fun x _ => (ht x (p x x.2) (hp x x.2)).2)
  rw [← Finset.sum_fiberwise_of_maps_to hmap]
  refine Finset.sum_congr rfl (fun m _ => ?_)
  rw [Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl (fun p hp => ?_)
  have hpm := (Finset.mem_filter.mp hp).2
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, ← hpm, natCast_prod_cpow_S9,
    Nat.cast_prod, map_prod]

/-- The members of `I_j = (N_j, 2N_j]` are `1 ≤ n ≤ ⌊2N_j⌋`. -/
private theorem mem_dyad_bounds {x : ℝ} {n : ℕ} (h : n ∈ dyad x) : 1 ≤ n ∧ n ≤ ⌊2 * x⌋₊ := by
  simp only [dyad, Finset.mem_filter, Finset.mem_Icc] at h
  exact h.1

/-- The coefficient of `F_J = Π_{j ∈ J} f_j` is bounded by `(log N)^40 d(n)^{|J|}`. -/
private theorem coeff_bound_S9 (N : ℕ) (Nv : Fin 20 → ℝ) (J : Finset (Fin 20))
    (hN : (2 : ℝ) ^ 21 ≤ (N : ℝ)) (hC : Cond35 N Nv) (n : ℕ) :
    ‖∑ p ∈ (J.pi (fun j => dyad (Nv j))).filter
        (fun p => ∏ x ∈ J.attach, p x x.2 = n),
        ∏ x ∈ J.attach, aj (x.val.val + 1) (p x x.2)‖
      ≤ Real.log (N : ℝ) ^ 40 * (((Nat.divisors n).card : ℝ) ^ J.card) := by
  classical
  have hlogN : (2 : ℝ) ≤ Real.log (N : ℝ) := logN_ge_two N hN
  have hterm : ∀ p ∈ (J.pi (fun j => dyad (Nv j))).filter
      (fun p => ∏ x ∈ J.attach, p x x.2 = n),
      ‖∏ x ∈ J.attach, aj (x.val.val + 1) (p x x.2)‖ ≤ (2 * Real.log (N : ℝ)) ^ J.card := by
    intro p hp
    rw [norm_prod]
    have hp1 := (Finset.mem_filter.mp hp).1
    have hfac : ∀ x ∈ J.attach, ‖aj (x.val.val + 1) (p x.val x.2)‖ ≤ 2 * Real.log (N : ℝ) := by
      intro x _
      have hm := mem_dyad_bounds (Finset.mem_pi.mp hp1 x.val x.2)
      have hx := Nv_le_mul N Nv hC x.val
      have hmN : ((p x.val x.2 : ℕ) : ℝ) ≤ 2 ^ 20 * (N : ℝ) := by
        have h1 : ((p x.val x.2 : ℕ) : ℝ) ≤ (⌊2 * Nv x.val⌋₊ : ℝ) := by exact_mod_cast hm.2
        have h2 : (⌊2 * Nv x.val⌋₊ : ℝ) ≤ 2 * Nv x.val :=
          Nat.floor_le (by linarith [hC.1 x.val])
        nlinarith
      exact aj_norm_le N hN hm.1 hmN (by omega)
    have hmain := prod_le_pow_card_real (J.attach)
      (fun x => ‖aj (x.val.val + 1) (p x.val x.2)‖)
      (a := 2 * Real.log (N : ℝ)) (fun _ _ => by positivity) hfac
    simpa [Finset.card_attach] using hmain
  have hcount : ((J.pi (fun j => dyad (Nv j))).filter
      (fun p => ∏ x ∈ J.attach, p x x.2 = n)).card
      ≤ (Nat.divisors n).card ^ J.card := by
    have hsub : (J.pi (fun j => dyad (Nv j))).filter
        (fun p => ∏ x ∈ J.attach, p x x.2 = n) ⊆ J.pi (fun _ => Nat.divisors n) := by
      intro p hp
      obtain ⟨hp1, hp2⟩ := Finset.mem_filter.mp hp
      rw [Finset.mem_pi] at hp1 ⊢
      have hn0 : n ≠ 0 := by
        rw [← hp2]
        have hF1 : ∀ y : {x : Fin 20 // x ∈ J}, 1 ≤ p y.val y.2 :=
          fun y => (mem_dyad_bounds (hp1 y.val y.2)).1
        have hpos : 1 ≤ ∏ y ∈ J.attach, p y.val y.2 :=
          Finset.one_le_prod (s := J.attach) (f := fun y : {x : Fin 20 // x ∈ J} => p y.val y.2)
            (fun y _ => hF1 y)
        exact ne_of_gt (lt_of_lt_of_le Nat.zero_lt_one hpos)
      intro x hx
      refine Nat.mem_divisors.mpr ⟨?_, hn0⟩
      rw [← hp2]
      exact Finset.dvd_prod_of_mem (s := J.attach)
        (f := fun y : {x : Fin 20 // x ∈ J} => p y.val y.2) (Finset.mem_attach _ ⟨x, hx⟩)
    calc _ ≤ (J.pi (fun _ => Nat.divisors n)).card := Finset.card_le_card hsub
      _ = (Nat.divisors n).card ^ J.card := card_pi_const J _
  have h2log : (2 * Real.log (N : ℝ)) ^ J.card ≤ Real.log (N : ℝ) ^ 40 := by
    have hcard : J.card ≤ 20 := by
      have := Finset.card_le_univ J
      simpa using this
    have hpos : (0 : ℝ) < Real.log (N : ℝ) := by linarith
    have hbase : (1 : ℝ) ≤ 2 * Real.log (N : ℝ) := by linarith
    have h1 : (2 * Real.log (N : ℝ)) ^ J.card ≤ (2 * Real.log (N : ℝ)) ^ 20 :=
      pow_le_pow_right₀ hbase hcard
    have h2 : (2 * Real.log (N : ℝ)) ^ 20 = 2 ^ 20 * Real.log (N : ℝ) ^ 20 := by rw [mul_pow]
    have h3 : (2 : ℝ) ^ 20 ≤ Real.log (N : ℝ) ^ 20 :=
      pow_le_pow_left₀ (by norm_num) hlogN 20
    have h4 : Real.log (N : ℝ) ^ 20 * Real.log (N : ℝ) ^ 20 = Real.log (N : ℝ) ^ 40 := by
      rw [← pow_add]
    nlinarith [h1, h2, h3, h4, hpos]
  calc ‖∑ p ∈ (J.pi (fun j => dyad (Nv j))).filter
          (fun p => ∏ x ∈ J.attach, p x x.2 = n),
          ∏ x ∈ J.attach, aj (x.val.val + 1) (p x x.2)‖
      ≤ ∑ p ∈ (J.pi (fun j => dyad (Nv j))).filter
          (fun p => ∏ x ∈ J.attach, p x x.2 = n),
          ‖∏ x ∈ J.attach, aj (x.val.val + 1) (p x x.2)‖ := norm_sum_le _ _
    _ ≤ ∑ _p ∈ (J.pi (fun j => dyad (Nv j))).filter
          (fun p => ∏ x ∈ J.attach, p x x.2 = n),
          (2 * Real.log (N : ℝ)) ^ J.card := Finset.sum_le_sum hterm
    _ = (((J.pi (fun j => dyad (Nv j))).filter
          (fun p => ∏ x ∈ J.attach, p x x.2 = n)).card : ℝ) *
          (2 * Real.log (N : ℝ)) ^ J.card := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ((Nat.divisors n).card : ℝ) ^ J.card * (2 * Real.log (N : ℝ)) ^ J.card := by
        have hc : ((((J.pi (fun j => dyad (Nv j))).filter
            (fun p => ∏ x ∈ J.attach, p x x.2 = n)).card : ℕ) : ℝ)
            ≤ ((Nat.divisors n).card : ℝ) ^ J.card := by exact_mod_cast hcount
        exact mul_le_mul_of_nonneg_right hc (by positivity)
    _ ≤ ((Nat.divisors n).card : ℝ) ^ J.card * Real.log (N : ℝ) ^ 40 :=
        mul_le_mul_of_nonneg_left h2log (by positivity)
    _ = Real.log (N : ℝ) ^ 40 * (((Nat.divisors n).card : ℝ) ^ J.card) := by ring

/-- LEAF: page 268 second line with page 266 display (3.13): the product over `j ∈ J` of the
single-factor polynomials is again a Dirichlet polynomial, with coefficients `b(n)` bounded by
`d_{|J|}(n) (log N)^{c_1}` and with support inside `(M, M + N']`, `N' ≤ 2^{|J|} Π_{j ∈ J} N_j`.
Class MEDIUM. -/
theorem prod_fj_poly_S9 :
    ∃ c1 N₀ : ℝ, 0 ≤ c1 ∧ ∀ (N : ℕ) (Nv : Fin 20 → ℝ) (J : Finset (Fin 20)),
      N₀ ≤ N → Cond35 N Nv →
      ∃ (M Nn : ℕ) (b : ℕ → ℂ),
        (∀ (q : ℕ) (χ : DirichletCharacter ℂ q) (s : ℂ),
          ∏ j ∈ J, fj (j.val + 1) (Nv j) χ s =
            ∑ n ∈ Finset.Icc (M + 1) (M + Nn), b n * χ n * (n : ℂ) ^ (-s)) ∧
        (∀ n, ‖b n‖ ≤ (Real.log N ^ c1) * (((Nat.divisors n).card : ℝ) ^ J.card)) ∧
        ((M + Nn : ℝ) ≤ (2 : ℝ) ^ J.card * ∏ j ∈ J, Nv j) := by
  refine ⟨40, 2 ^ 21, by norm_num, ?_⟩
  intro N Nv J hN hC
  have hN' : (2 : ℝ) ^ 21 ≤ (N : ℝ) := hN
  refine ⟨0, ∏ j ∈ J, ⌊2 * Nv j⌋₊,
    fun n => ∑ p ∈ (J.pi (fun j => dyad (Nv j))).filter
      (fun p => ∏ x ∈ J.attach, p x x.2 = n),
      ∏ x ∈ J.attach, aj (x.val.val + 1) (p x x.2), ?_, ?_, ?_⟩
  · intro q χ s
    rw [Nat.zero_add, Nat.zero_add]
    exact prod_dirpoly_S9 J (fun j => dyad (Nv j)) (fun j => ⌊2 * Nv j⌋₊)
      (fun j n hn => mem_dyad_bounds hn) (fun j n => aj (j.val + 1) n) χ s
  · intro n
    have heq : Real.log (N : ℝ) ^ (40 : ℝ) = Real.log (N : ℝ) ^ (40 : ℕ) :=
      Real.rpow_natCast _ 40
    rw [heq]
    exact coeff_bound_S9 N Nv J hN' hC n
  · have h0 : ((0 : ℕ) : ℝ) + ((∏ j ∈ J, ⌊2 * Nv j⌋₊ : ℕ) : ℝ)
        = ∏ j ∈ J, ((⌊2 * Nv j⌋₊ : ℕ) : ℝ) := by
      rw [Nat.cast_zero, zero_add, Nat.cast_prod]
    rw [h0]
    calc ∏ j ∈ J, ((⌊2 * Nv j⌋₊ : ℕ) : ℝ) ≤ ∏ j ∈ J, (2 * Nv j) := by
          refine prod_le_prod_real J (fun j => ((⌊2 * Nv j⌋₊ : ℕ) : ℝ)) (fun j => 2 * Nv j)
            (fun j _ => by positivity) (fun j _ => ?_)
          have h0 : (0 : ℝ) ≤ 2 * Nv j := by linarith [hC.1 j]
          have := Nat.floor_le h0
          exact_mod_cast this
      _ = (2 : ℝ) ^ J.card * ∏ j ∈ J, Nv j := by
          rw [Finset.prod_mul_distrib, Finset.prod_const]



/-! ### Helpers for `divisor_moment_S9` -/

private theorem divisors_eq_filter (N n : ℕ) (hn : n ∈ Finset.Icc 1 N) :
    n.divisors = (Finset.Icc 1 N).filter (· ∣ n) := by
  have h1 := (Finset.mem_Icc.mp hn).1
  have h2 := (Finset.mem_Icc.mp hn).2
  ext d
  simp only [Nat.mem_divisors, Finset.mem_filter, Finset.mem_Icc]
  constructor
  · rintro ⟨hd, _⟩
    exact ⟨⟨Nat.pos_of_dvd_of_pos hd (by omega), (Nat.le_of_dvd (by omega) hd).trans h2⟩, hd⟩
  · rintro ⟨_, hd⟩
    exact ⟨hd, by omega⟩

private theorem card_divisors_mul_le (a b : ℕ) :
    (a * b).divisors.card ≤ a.divisors.card * b.divisors.card := by
  rw [Nat.divisors_mul]; exact Finset.card_mul_le

private theorem H_nonneg (N : ℕ) : 0 ≤ ∑ j ∈ Finset.Icc 1 N, (j : ℝ)⁻¹ :=
  Finset.sum_nonneg (fun _ _ => by positivity)

private theorem H_le (N : ℕ) : ∑ j ∈ Finset.Icc 1 N, (j : ℝ)⁻¹ ≤ 1 + Real.log N := by
  have h := harmonic_le_one_add_log N
  simpa [harmonic_eq_sum_Icc] using h

/-- The divisor-moment bootstrap: `Σ_{n ≤ N} d(n)^m / n ≤ H_N ^ (2^m)`, by induction on `m`
through `d(n)^{m+1} = Σ_{a ∣ n} d(n)^m ≤ Σ_{a ∣ n} d(a)^m d(n/a)^m`. -/
private theorem divMoment_sum (m N : ℕ) :
    ∑ n ∈ Finset.Icc 1 N, ((n.divisors.card : ℝ) ^ m) / (n : ℝ)
      ≤ (∑ j ∈ Finset.Icc 1 N, (j : ℝ)⁻¹) ^ (2 ^ m) := by
  classical
  have hH0 : 0 ≤ ∑ j ∈ Finset.Icc 1 N, (j : ℝ)⁻¹ := H_nonneg N
  induction m with
  | zero =>
    have hterm : ∀ n ∈ Finset.Icc 1 N,
        ((n.divisors.card : ℝ) ^ 0) / (n : ℝ) = (n : ℝ)⁻¹ := by
      intro n _
      rw [pow_zero, one_div]
    rw [Finset.sum_congr rfl hterm]
    norm_num
  | succ m ih =>
    have hstep : ∀ n ∈ Finset.Icc 1 N,
        ((n.divisors.card : ℝ) ^ (m + 1)) / (n : ℝ)
          ≤ ∑ a ∈ (Finset.Icc 1 N).filter (· ∣ n),
              (1 / (n : ℝ)) * (((a.divisors.card : ℝ) ^ m) *
                (((n / a).divisors.card : ℝ) ^ m)) := by
      intro n hn
      have hn1 := (Finset.mem_Icc.mp hn).1
      have hbig : ((n.divisors.card : ℝ) ^ (m + 1))
          ≤ ∑ a ∈ (Finset.Icc 1 N).filter (· ∣ n),
              ((a.divisors.card : ℝ) ^ m) * (((n / a).divisors.card : ℝ) ^ m) := by
        have hsum1 : ((n.divisors.card : ℝ)) = ∑ _a ∈ n.divisors, (1 : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_one]
        calc ((n.divisors.card : ℝ) ^ (m + 1))
            = ((n.divisors.card : ℝ) ^ m) * ((n.divisors.card : ℝ)) := by rw [pow_succ]
          _ = ((n.divisors.card : ℝ) ^ m) * ∑ _a ∈ n.divisors, (1 : ℝ) := by rw [hsum1]
          _ = ∑ _a ∈ n.divisors, ((n.divisors.card : ℝ) ^ m) := by
              rw [Finset.mul_sum]
              exact Finset.sum_congr rfl (fun a _ => mul_one _)
          _ ≤ ∑ a ∈ n.divisors,
                ((a.divisors.card : ℝ) ^ m) * (((n / a).divisors.card : ℝ) ^ m) := by
              refine Finset.sum_le_sum (fun a ha => ?_)
              have hadvd : a ∣ n := Nat.dvd_of_mem_divisors ha
              have ham : a * (n / a) = n := Nat.mul_div_cancel' hadvd
              have hle : ((n.divisors.card : ℝ))
                  ≤ ((a.divisors.card : ℝ) * ((n / a).divisors.card : ℝ)) := by
                have h := card_divisors_mul_le a (n / a)
                rw [ham] at h
                exact_mod_cast h
              calc ((n.divisors.card : ℝ) ^ m)
                  ≤ (((a.divisors.card : ℝ) * ((n / a).divisors.card : ℝ)) ^ m) :=
                    pow_le_pow_left₀ (by positivity) hle m
                _ = ((a.divisors.card : ℝ) ^ m) * (((n / a).divisors.card : ℝ) ^ m) :=
                    mul_pow _ _ _
          _ = ∑ a ∈ (Finset.Icc 1 N).filter (· ∣ n),
                ((a.divisors.card : ℝ) ^ m) * (((n / a).divisors.card : ℝ) ^ m) := by
              rw [divisors_eq_filter N n hn]
      calc ((n.divisors.card : ℝ) ^ (m + 1)) / (n : ℝ)
          ≤ (∑ a ∈ (Finset.Icc 1 N).filter (· ∣ n),
              ((a.divisors.card : ℝ) ^ m) * (((n / a).divisors.card : ℝ) ^ m)) / (n : ℝ) :=
            div_le_div_of_nonneg_right hbig (by positivity)
        _ = ∑ a ∈ (Finset.Icc 1 N).filter (· ∣ n),
              (((a.divisors.card : ℝ) ^ m) * (((n / a).divisors.card : ℝ) ^ m)) / (n : ℝ) :=
            Finset.sum_div _ _ _
        _ = ∑ a ∈ (Finset.Icc 1 N).filter (· ∣ n),
              (1 / (n : ℝ)) * (((a.divisors.card : ℝ) ^ m) *
                (((n / a).divisors.card : ℝ) ^ m)) := by
            refine Finset.sum_congr rfl (fun a _ => ?_)
            field_simp
    have himg : ∀ a ∈ Finset.Icc 1 N,
        ∑ n ∈ (Finset.Icc 1 N).filter (fun k => a ∣ k),
            (1 / (n : ℝ)) * (((a.divisors.card : ℝ) ^ m) * (((n / a).divisors.card : ℝ) ^ m))
          ≤ ((a.divisors.card : ℝ) ^ m / (a : ℝ)) *
              (∑ j ∈ Finset.Icc 1 N, (j : ℝ)⁻¹) ^ (2 ^ m) := by
      intro a ha
      have ha1 := (Finset.mem_Icc.mp ha).1
      have hapos : 0 < a := by omega
      have hsub : (Finset.Icc 1 N).filter (fun k => a ∣ k) ⊆
          (Finset.Icc 1 (N / a)).image (fun b => a * b) := by
        intro n hn
        obtain ⟨hnI, hadvd⟩ := Finset.mem_filter.mp hn
        obtain ⟨hn1, hnN⟩ := Finset.mem_Icc.mp hnI
        have ham : a * (n / a) = n := Nat.mul_div_cancel' hadvd
        refine Finset.mem_image.mpr ⟨n / a, Finset.mem_Icc.mpr ⟨?_, Nat.div_le_div_right hnN⟩, ham⟩
        rcases Nat.eq_zero_or_pos (n / a) with h | h
        · rw [h, Nat.mul_zero] at ham; omega
        · omega
      have hinner : ∑ b ∈ Finset.Icc 1 (N / a), (((b.divisors.card : ℝ) ^ m) / (b : ℝ))
          ≤ (∑ j ∈ Finset.Icc 1 N, (j : ℝ)⁻¹) ^ (2 ^ m) := by
        refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)) ih
        intro b hb
        exact Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hb).1,
          (Finset.mem_Icc.mp hb).2.trans (Nat.div_le_self N a)⟩
      calc ∑ n ∈ (Finset.Icc 1 N).filter (fun k => a ∣ k),
            (1 / (n : ℝ)) * (((a.divisors.card : ℝ) ^ m) * (((n / a).divisors.card : ℝ) ^ m))
          ≤ ∑ n ∈ (Finset.Icc 1 (N / a)).image (fun b => a * b),
              (1 / (n : ℝ)) * (((a.divisors.card : ℝ) ^ m) * (((n / a).divisors.card : ℝ) ^ m)) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
        _ = ∑ b ∈ Finset.Icc 1 (N / a),
              (1 / ((a * b : ℕ) : ℝ)) *
                (((a.divisors.card : ℝ) ^ m) * ((((a * b) / a).divisors.card : ℝ) ^ m)) := by
            rw [Finset.sum_image]
            intro x _ y _ hxy
            exact Nat.eq_of_mul_eq_mul_left hapos hxy
        _ = ∑ b ∈ Finset.Icc 1 (N / a),
              ((a.divisors.card : ℝ) ^ m / (a : ℝ)) * (((b.divisors.card : ℝ) ^ m) / (b : ℝ)) := by
            refine Finset.sum_congr rfl (fun b hb => ?_)
            have hb1 := (Finset.mem_Icc.mp hb).1
            have hbpos : (0:ℝ) < (b:ℝ) := by exact_mod_cast hb1
            have hd : (a * b) / a = b := Nat.mul_div_cancel_left b hapos
            rw [hd]
            push_cast
            ring_nf
        _ = ((a.divisors.card : ℝ) ^ m / (a : ℝ)) *
              ∑ b ∈ Finset.Icc 1 (N / a), (((b.divisors.card : ℝ) ^ m) / (b : ℝ)) := by
            rw [Finset.mul_sum]
        _ ≤ ((a.divisors.card : ℝ) ^ m / (a : ℝ)) *
              (∑ j ∈ Finset.Icc 1 N, (j : ℝ)⁻¹) ^ (2 ^ m) :=
            mul_le_mul_of_nonneg_left hinner (by positivity)
    calc ∑ n ∈ Finset.Icc 1 N, ((n.divisors.card : ℝ) ^ (m + 1)) / (n : ℝ)
        ≤ ∑ n ∈ Finset.Icc 1 N, ∑ a ∈ (Finset.Icc 1 N).filter (· ∣ n),
            (1 / (n : ℝ)) * (((a.divisors.card : ℝ) ^ m) *
              (((n / a).divisors.card : ℝ) ^ m)) := Finset.sum_le_sum hstep
      _ = ∑ n ∈ Finset.Icc 1 N, ∑ a ∈ Finset.Icc 1 N,
            if a ∣ n then (1 / (n : ℝ)) * (((a.divisors.card : ℝ) ^ m) *
              (((n / a).divisors.card : ℝ) ^ m)) else 0 := by
          refine Finset.sum_congr rfl (fun n _ => ?_)
          rw [Finset.sum_filter]
      _ = ∑ a ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Icc 1 N,
            if a ∣ n then (1 / (n : ℝ)) * (((a.divisors.card : ℝ) ^ m) *
              (((n / a).divisors.card : ℝ) ^ m)) else 0 := Finset.sum_comm
      _ = ∑ a ∈ Finset.Icc 1 N, ∑ n ∈ (Finset.Icc 1 N).filter (fun k => a ∣ k),
            (1 / (n : ℝ)) * (((a.divisors.card : ℝ) ^ m) *
              (((n / a).divisors.card : ℝ) ^ m)) := by
          refine Finset.sum_congr rfl (fun a _ => ?_)
          rw [Finset.sum_filter]
      _ ≤ ∑ a ∈ Finset.Icc 1 N, ((a.divisors.card : ℝ) ^ m / (a : ℝ)) *
              (∑ j ∈ Finset.Icc 1 N, (j : ℝ)⁻¹) ^ (2 ^ m) := Finset.sum_le_sum himg
      _ = (∑ a ∈ Finset.Icc 1 N, ((a.divisors.card : ℝ) ^ m) / (a : ℝ)) *
              (∑ j ∈ Finset.Icc 1 N, (j : ℝ)⁻¹) ^ (2 ^ m) := by
          rw [Finset.sum_mul]
      _ ≤ (∑ j ∈ Finset.Icc 1 N, (j : ℝ)⁻¹) ^ (2 ^ m) *
              (∑ j ∈ Finset.Icc 1 N, (j : ℝ)⁻¹) ^ (2 ^ m) :=
          mul_le_mul_of_nonneg_right ih (by positivity)
      _ = (∑ j ∈ Finset.Icc 1 N, (j : ℝ)⁻¹) ^ (2 ^ (m + 1)) := by
          rw [← pow_add]
          congr 1
          rw [pow_succ]
          ring

/-- LEAF: page 266 display (3.13): the divisor moment bound `Σ_{n ≤ X} (qT + n) d_k(n)^2 n^{-1}
≤ K (qT + X) (log X)^{c}` for `T ≥ 1`, needed only for `k ≤ 20` and taken from `d(n)^{2k}`. The
exponent of the paper is named `c`. Class MEDIUM. -/
theorem divisor_moment_S9 (k : ℕ) (hk : k ≤ 20) :
    ∃ c K N₀ : ℝ, 0 ≤ c ∧ ∀ (q : ℕ) (T X : ℝ), 1 ≤ T → N₀ ≤ X →
      ∑ n ∈ Finset.Icc 1 (Nat.floor X),
        ((q : ℝ) * T + n) * (((Nat.divisors n).card : ℝ) ^ (2 * k)) *
          (n : ℝ) ^ (-2 * (1 / 2 : ℝ))
      ≤ K * ((q : ℝ) * T + X) * Real.log X ^ c := by
  have hc0 : (0 : ℝ) ≤ (2 : ℝ) ^ (2 * k) := by positivity
  refine ⟨(2 : ℝ) ^ (2 * k), (2 : ℝ) ^ ((2 : ℝ) ^ (2 * k)), 3, hc0, ?_⟩
  intro q T X hT hX
  have hX1 : (1 : ℝ) ≤ X := by linarith
  have hX0 : (0 : ℝ) < X := by linarith
  have hqT : (0 : ℝ) ≤ (q : ℝ) * T := by positivity
  have hscale : (0 : ℝ) ≤ (q : ℝ) * T + X := by linarith
  have hlogX0 : (0 : ℝ) ≤ Real.log X := Real.log_nonneg hX1
  set N : ℕ := Nat.floor X with hN
  have hHnonneg : (0 : ℝ) ≤ ∑ j ∈ Finset.Icc 1 N, ((j : ℝ)⁻¹) := H_nonneg N
  have hHle : ∑ j ∈ Finset.Icc 1 N, ((j : ℝ)⁻¹) ≤ 2 * Real.log X := by
    have h1 : ∑ j ∈ Finset.Icc 1 N, ((j : ℝ)⁻¹) ≤ 1 + Real.log (N : ℝ) := H_le N
    have h2 : Real.log (N : ℝ) ≤ Real.log X := by
      rcases Nat.eq_zero_or_pos N with h | h
      · rw [h]
        simp only [Nat.cast_zero, Real.log_zero]
        linarith
      · exact Real.log_le_log (by exact_mod_cast h) (Nat.floor_le (by linarith))
    have h3 : (1 : ℝ) ≤ Real.log X := by
      rw [Real.le_log_iff_exp_le hX0]
      linarith [Real.exp_one_lt_d9]
    linarith
  have hS := divMoment_sum (2 * k) N
  have hHpow : (0 : ℝ) ≤ (∑ j ∈ Finset.Icc 1 N, ((j : ℝ)⁻¹)) ^ (2 ^ (2 * k)) := by
    positivity
  have hterm : ∀ n ∈ Finset.Icc 1 N,
      ((q : ℝ) * T + n) * (((Nat.divisors n).card : ℝ) ^ (2 * k)) *
          (n : ℝ) ^ (-2 * (1 / 2 : ℝ))
        = (q : ℝ) * T * ((((Nat.divisors n).card : ℝ) ^ (2 * k)) / (n : ℝ))
          + (((Nat.divisors n).card : ℝ) ^ (2 * k)) := by
    intro n hn
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hn).1
    have hn0 : (n : ℝ) ≠ 0 := by linarith
    have hp : ((n : ℝ)) ^ (-2 * (1 / 2 : ℝ)) = ((n : ℝ))⁻¹ := by
      rw [show (-2 * (1 / 2 : ℝ)) = (-1 : ℝ) by norm_num, Real.rpow_neg_one]
    rw [hp]
    field_simp
  have hNsum : ∑ n ∈ Finset.Icc 1 N, (((Nat.divisors n).card : ℝ) ^ (2 * k))
      ≤ (N : ℝ) * (∑ j ∈ Finset.Icc 1 N, ((j : ℝ)⁻¹)) ^ (2 ^ (2 * k)) := by
    have h1 : ∑ n ∈ Finset.Icc 1 N, (((Nat.divisors n).card : ℝ) ^ (2 * k))
        = ∑ n ∈ Finset.Icc 1 N,
            (n : ℝ) * ((((Nat.divisors n).card : ℝ) ^ (2 * k)) / (n : ℝ)) := by
      refine Finset.sum_congr rfl (fun n hn => ?_)
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hn).1
      have hn0 : (n : ℝ) ≠ 0 := by linarith
      field_simp
    rw [h1]
    calc ∑ n ∈ Finset.Icc 1 N, (n : ℝ) * ((((Nat.divisors n).card : ℝ) ^ (2 * k)) / (n : ℝ))
        ≤ ∑ n ∈ Finset.Icc 1 N, (N : ℝ) * ((((Nat.divisors n).card : ℝ) ^ (2 * k)) / (n : ℝ)) := by
          refine Finset.sum_le_sum (fun n hn => ?_)
          have hnN : (n : ℝ) ≤ (N : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hn).2
          exact mul_le_mul_of_nonneg_right hnN (by positivity)
      _ = (N : ℝ) * ∑ n ∈ Finset.Icc 1 N, ((((Nat.divisors n).card : ℝ) ^ (2 * k)) / (n : ℝ)) := by
          rw [Finset.mul_sum]
      _ ≤ (N : ℝ) * (∑ j ∈ Finset.Icc 1 N, ((j : ℝ)⁻¹)) ^ (2 ^ (2 * k)) :=
          mul_le_mul_of_nonneg_left hS (by positivity)
  calc ∑ n ∈ Finset.Icc 1 N,
        ((q : ℝ) * T + n) * (((Nat.divisors n).card : ℝ) ^ (2 * k)) *
          (n : ℝ) ^ (-2 * (1 / 2 : ℝ))
      = ∑ n ∈ Finset.Icc 1 N, ((q : ℝ) * T * ((((Nat.divisors n).card : ℝ) ^ (2 * k)) / (n : ℝ))
          + (((Nat.divisors n).card : ℝ) ^ (2 * k))) := Finset.sum_congr rfl hterm
    _ = (q : ℝ) * T * (∑ n ∈ Finset.Icc 1 N,
          ((((Nat.divisors n).card : ℝ) ^ (2 * k)) / (n : ℝ)))
          + ∑ n ∈ Finset.Icc 1 N, (((Nat.divisors n).card : ℝ) ^ (2 * k)) := by
        rw [Finset.sum_add_distrib, Finset.mul_sum]
    _ ≤ (q : ℝ) * T * (∑ j ∈ Finset.Icc 1 N, ((j : ℝ)⁻¹)) ^ (2 ^ (2 * k))
          + (N : ℝ) * (∑ j ∈ Finset.Icc 1 N, ((j : ℝ)⁻¹)) ^ (2 ^ (2 * k)) := by
        exact add_le_add (mul_le_mul_of_nonneg_left hS hqT) hNsum
    _ = ((q : ℝ) * T + (N : ℝ)) * (∑ j ∈ Finset.Icc 1 N, ((j : ℝ)⁻¹)) ^ (2 ^ (2 * k)) := by
        ring
    _ ≤ ((q : ℝ) * T + X) * (∑ j ∈ Finset.Icc 1 N, ((j : ℝ)⁻¹)) ^ (2 ^ (2 * k)) := by
        apply mul_le_mul_of_nonneg_right _ hHpow
        have hNX : (N : ℝ) ≤ X := Nat.floor_le (by linarith)
        linarith
    _ ≤ ((q : ℝ) * T + X) * (2 * Real.log X) ^ (2 ^ (2 * k)) := by
        apply mul_le_mul_of_nonneg_left _ hscale
        exact pow_le_pow_left₀ hHnonneg hHle (2 ^ (2 * k))
    _ = (2 : ℝ) ^ ((2 : ℝ) ^ (2 * k)) * ((q : ℝ) * T + X) * Real.log X ^ ((2 : ℝ) ^ (2 * k)) := by
        rw [mul_pow]
        have h2c : ((2 : ℝ) ^ (2 ^ (2 * k) : ℕ))
            = (2 : ℝ) ^ ((2 : ℝ) ^ (2 * k)) := by
          rw [← Real.rpow_natCast (2 : ℝ) (2 ^ (2 * k))]
          congr 1
          push_cast
          ring
        have hLc : (Real.log X) ^ (2 ^ (2 * k) : ℕ)
            = Real.log X ^ ((2 : ℝ) ^ (2 * k)) := by
          rw [← Real.rpow_natCast (Real.log X) (2 ^ (2 * k))]
          congr 1
          push_cast
          ring
        rw [h2c, hLc]
        ring

end

end LeanLab.Task3912
