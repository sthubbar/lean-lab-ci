/-
P0068 Zhan 1991, the LEAF `tuple_dyadic_leaf` of DyadicSplit1122d.lean, page 264 top, split
into two finer cited LEAF steps, the dyadic partition over the full grid and the vanishing of
boxes failing condition (3.5), plus a PROVED assembly. Source: papers/P0068.pdf, pdf page 6.
AI-written Lean code, Claude. Checked only by the Lean kernel. Binary Goldbach is OPEN.
-/
import LeanLab.Zhan1991.DyadicSplit1122d

namespace LeanLab.Zhan1991
open Finset Real

noncomputable section

/-! ### Private helper lemmas for the grid partition (transplanted) -/

private lemma dyad_mem (x : ℝ) (n : ℕ) :
    n ∈ dyad x ↔ x < (n : ℝ) ∧ 1 ≤ n ∧ (n : ℝ) ≤ 2 * x := by
  unfold dyad
  rw [Finset.mem_filter, Finset.mem_Icc]
  rcases Nat.eq_zero_or_pos n with h0 | hpos
  · subst h0
    simp
  · rw [show (n ≤ ⌊2 * x⌋₊) ↔ (n : ℝ) ≤ 2 * x from Nat.le_floor_iff' (by omega)]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      exact ⟨h3, h1, h2⟩
    · rintro ⟨h3, h1, h2⟩
      exact ⟨⟨h1, h2⟩, h3⟩

private lemma dyad_half : dyad (1 / 2) = {1} := by
  ext n
  rw [dyad_mem, Finset.mem_singleton]
  constructor
  · rintro ⟨h1, h2, h3⟩
    have h4 : (n : ℝ) < 2 := by linarith
    have h5 : n < 2 := by exact_mod_cast h4
    omega
  · rintro rfl
    norm_num

private lemma grid_dy_not_used {N j : ℕ} {k : Fin 20} (h : ¬ usedPos_dy j k) :
    grid_dy N j k = {1 / 2} := by
  unfold grid_dy
  rw [if_neg h]

private lemma grid_dy_used_mu {N j : ℕ} {k : Fin 20} (h : usedPos_dy j k) (h10 : 10 ≤ k.val) :
    grid_dy N j k = (Finset.range (Nat.log 2 N + 2)).image
      (fun m : ℕ => (N : ℝ) ^ (1 / 10 : ℝ) / 2 ^ (m + 1)) := by
  unfold grid_dy
  rw [if_pos h, if_pos h10]

private lemma grid_dy_used_log {N j : ℕ} {k : Fin 20} (h : usedPos_dy j k) (h10 : ¬ 10 ≤ k.val) :
    grid_dy N j k = (Finset.range (Nat.log 2 N + 2)).image (fun m : ℕ => (2 : ℝ) ^ m / 2) := by
  unfold grid_dy
  rw [if_pos h, if_neg h10]




open Finset Real

/-- For `1 ≤ x ≤ N` there is a grid index `m ≤ log₂N + 1` with `2^m/2 < x ≤ 2^m`. -/

private lemma log_grid_exists {N x : ℕ} (hx : 1 ≤ x) (hxN : x ≤ N) :
    ∃ m ∈ Finset.range (Nat.log 2 N + 2), (2 : ℝ) ^ m / 2 < (x : ℝ) ∧ (x : ℝ) ≤ (2 : ℝ) ^ m := by
  have hxpos : (0 : ℝ) < x := by exact_mod_cast hx
  have hxne : x ≠ 0 := by omega
  have hLx : ((2 : ℝ) ^ Nat.log 2 x) ≤ (x : ℝ) := by
    exact_mod_cast Nat.pow_log_le_self 2 hxne
  have hLx' : x < 2 ^ (Nat.log 2 x).succ := Nat.lt_pow_succ_log_self (by norm_num) x
  have hcast : (x : ℝ) < (2 : ℝ) ^ Nat.log 2 x * 2 := by
    have h1 : (x : ℝ) < (2 : ℝ) ^ (Nat.log 2 x).succ := by exact_mod_cast hLx'
    have h2 : ((2 : ℝ) ^ (Nat.log 2 x).succ) = (2 : ℝ) ^ Nat.log 2 x * 2 := by rw [pow_succ]
    rw [h2] at h1
    exact h1
  have hmN : Nat.log 2 x ≤ Nat.log 2 N := Nat.log_mono_right (b := 2) hxN
  by_cases h : (2 : ℝ) ^ Nat.log 2 x = (x : ℝ)
  · refine ⟨Nat.log 2 x, ?_, ?_, ?_⟩
    · simp only [Finset.mem_range]; omega
    · rw [h]; linarith
    · rw [h]
  · refine ⟨Nat.log 2 x + 1, ?_, ?_, ?_⟩
    · simp only [Finset.mem_range]; omega
    · have hlt : (2 : ℝ) ^ Nat.log 2 x < (x : ℝ) := lt_of_le_of_ne hLx h
      have : ((2 : ℝ) ^ (Nat.log 2 x + 1)) / 2 = (2 : ℝ) ^ Nat.log 2 x := by
        rw [pow_succ]; ring
      rw [this]; exact hlt
    · have h2 : ((2 : ℝ) ^ (Nat.log 2 x + 1)) = (2 : ℝ) ^ Nat.log 2 x * 2 := by rw [pow_succ]
      rw [h2]; linarith

/-- Uniqueness of the grid index in the `log`/`ζ` family. -/
private lemma pow2_le {a b : ℕ} (hab : a ≤ b) : (2 : ℝ) ^ a ≤ (2 : ℝ) ^ b :=
  pow_le_pow_right₀ (by norm_num) hab

private lemma log_grid_unique {x : ℕ} {m m' : ℕ}
    (h1 : (2 : ℝ) ^ m / 2 < (x : ℝ)) (h2 : (x : ℝ) ≤ (2 : ℝ) ^ m)
    (h3 : (2 : ℝ) ^ m' / 2 < (x : ℝ)) (h4 : (x : ℝ) ≤ (2 : ℝ) ^ m') : m = m' := by
  rcases lt_trichotomy m m' with hlt | heq | hgt
  · exfalso
    have hle : (2 : ℝ) ^ m ≤ (2 : ℝ) ^ (m' - 1) := pow2_le (by omega)
    have hsplit : (2 : ℝ) ^ m' / 2 = (2 : ℝ) ^ (m' - 1) := by
      conv_lhs => rw [show m' = (m' - 1) + 1 by omega]
      rw [pow_succ]; ring
    rw [hsplit] at h3
    linarith
  · exact heq
  · exfalso
    have hle : (2 : ℝ) ^ m' ≤ (2 : ℝ) ^ (m - 1) := pow2_le (by omega)
    have hsplit : (2 : ℝ) ^ m / 2 = (2 : ℝ) ^ (m - 1) := by
      conv_lhs => rw [show m = (m - 1) + 1 by omega]
      rw [pow_succ]; ring
    rw [hsplit] at h1
    linarith


/-! ### Batch 3: the `μ` family of grid points -/

/-- For `1 ≤ x ≤ X = N^{1/10}` there is a grid index `m ≤ log₂N + 1` with
`X/2^{m+1} < x ≤ X/2^m`. -/
private lemma mu_grid_exists {N x : ℕ} (hN : 1 ≤ N) (hx : 1 ≤ x)
    (hxX : (x : ℝ) ≤ (N : ℝ) ^ (1 / 10 : ℝ)) :
    ∃ m ∈ Finset.range (Nat.log 2 N + 2),
      (N : ℝ) ^ (1 / 10 : ℝ) / 2 ^ (m + 1) < (x : ℝ) ∧
        (x : ℝ) ≤ (N : ℝ) ^ (1 / 10 : ℝ) / 2 ^ m := by
  set X : ℝ := (N : ℝ) ^ (1 / 10 : ℝ) with hXdef
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hNrpos : (0 : ℝ) < (N : ℝ) := by linarith
  have hXpos : 0 < X := Real.rpow_pos_of_pos hNrpos _
  have hX1 : 1 ≤ X := Real.one_le_rpow hN1 (by norm_num)
  have hXN : X ≤ (N : ℝ) := by
    calc X ≤ (N : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)
      _ = (N : ℝ) := Real.rpow_one _
  have hxpos : (0 : ℝ) < (x : ℝ) := by exact_mod_cast hx
  set K : ℕ := ⌊X / (x : ℝ)⌋₊ with hKdef
  have hXx_nonneg : (0 : ℝ) ≤ X / (x : ℝ) := by positivity
  have hKle : (K : ℝ) ≤ X / (x : ℝ) := Nat.floor_le hXx_nonneg
  have hKlt : X / (x : ℝ) < (K : ℝ) + 1 := Nat.lt_floor_add_one _
  have hK1 : 1 ≤ K := by
    rw [Nat.one_le_floor_iff, le_div_iff₀ hxpos]
    linarith
  have hK0 : K ≠ 0 := by omega
  have hKx : (K : ℝ) ≤ X := le_trans hKle (div_le_self hXpos.le (by exact_mod_cast hx))
  have hKN : K ≤ N := by
    have h2 : (K : ℝ) ≤ (N : ℝ) := le_trans hKx hXN
    exact_mod_cast h2
  have hlogKN : Nat.log 2 K ≤ Nat.log 2 N := Nat.log_mono_right hKN
  refine ⟨Nat.log 2 K, ?_, ?_, ?_⟩
  · simp only [Finset.mem_range]; omega
  · have hpow : (K : ℝ) < (2 : ℝ) ^ (Nat.log 2 K + 1) := by
      have h := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) K
      exact_mod_cast h
    have hstep : (K : ℝ) + 1 ≤ (2 : ℝ) ^ (Nat.log 2 K + 1) := by
      have hK1' : K + 1 ≤ 2 ^ (Nat.log 2 K + 1) := by
        have := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) K
        omega
      exact_mod_cast hK1'
    have hlt : X / (x : ℝ) < (2 : ℝ) ^ (Nat.log 2 K + 1) := lt_of_lt_of_le hKlt hstep
    have hmul : X < (2 : ℝ) ^ (Nat.log 2 K + 1) * (x : ℝ) := (div_lt_iff₀ hxpos).mp hlt
    exact (div_lt_iff₀ (by positivity)).mpr (by linarith)
  · have hpow : (2 : ℝ) ^ Nat.log 2 K ≤ (K : ℝ) := by
      have h := Nat.pow_log_le_self 2 hK0
      exact_mod_cast h
    have hle : (2 : ℝ) ^ Nat.log 2 K ≤ X / (x : ℝ) := le_trans hpow hKle
    have hmul : (2 : ℝ) ^ Nat.log 2 K * (x : ℝ) ≤ X := (le_div_iff₀ hxpos).mp hle
    exact (le_div_iff₀ (by positivity)).mpr (by linarith)

/-- Uniqueness of the dyadic exponent: if `2^a ≤ Y < 2^{a+1}` and the same for `b` then `a = b`. -/
private lemma pow2_exp_unique {Y : ℝ} {a b : ℕ}
    (h1 : (2 : ℝ) ^ a ≤ Y) (h2 : Y < (2 : ℝ) ^ (a + 1))
    (h3 : (2 : ℝ) ^ b ≤ Y) (h4 : Y < (2 : ℝ) ^ (b + 1)) : a = b := by
  rcases lt_trichotomy a b with h | h | h
  · exfalso
    have hle : (2 : ℝ) ^ (a + 1) ≤ (2 : ℝ) ^ b := pow2_le (by omega)
    linarith
  · exact h
  · exfalso
    have hle : (2 : ℝ) ^ (b + 1) ≤ (2 : ℝ) ^ a := pow2_le (by omega)
    linarith

/-- Uniqueness of the grid index in the `μ` family. -/
private lemma mu_grid_unique {X : ℝ} {x : ℕ} (hx : 0 < (x : ℝ)) {m m' : ℕ}
    (h1 : X / 2 ^ (m + 1) < (x : ℝ)) (h2 : (x : ℝ) ≤ X / 2 ^ m)
    (h3 : X / 2 ^ (m' + 1) < (x : ℝ)) (h4 : (x : ℝ) ≤ X / 2 ^ m') : m = m' := by
  have step : ∀ a : ℕ, X / 2 ^ (a + 1) < (x : ℝ) → (x : ℝ) ≤ X / 2 ^ a →
      (2 : ℝ) ^ a ≤ X / x ∧ X / x < (2 : ℝ) ^ (a + 1) := by
    intro a hA hB
    have hpa : (0 : ℝ) < (2 : ℝ) ^ a := by positivity
    have hpb : (0 : ℝ) < (2 : ℝ) ^ (a + 1) := by positivity
    constructor
    · have hmul : (x : ℝ) * (2 : ℝ) ^ a ≤ X := by
        have := (le_div_iff₀ hpa).mp hB
        linarith
      have h2a : (2 : ℝ) ^ a * (x : ℝ) ≤ X := by linarith
      exact (le_div_iff₀ hx).mpr h2a
    · have hmul : X < (x : ℝ) * (2 : ℝ) ^ (a + 1) := by
        have := (div_lt_iff₀ hpb).mp hA
        linarith
      have h2a : X < (2 : ℝ) ^ (a + 1) * (x : ℝ) := by linarith
      exact (div_lt_iff₀ hx).mpr h2a
  exact pow2_exp_unique (step m h1 h2).1 (step m h1 h2).2 (step m' h3 h4).1 (step m' h3 h4).2


/-! ### Batch 4: grid membership helpers and the per-coordinate box point -/


private lemma grid_not_used_val {N j : ℕ} {k : Fin 20} {Nv : ℝ}
    (h : Nv ∈ grid_dy N j k) (hu : ¬ usedPos_dy j k) : Nv = 1 / 2 := by
  rw [grid_dy_not_used hu] at h
  simpa using h

private lemma grid_used_mu_val {N j : ℕ} {k : Fin 20} {Nv : ℝ}
    (h : Nv ∈ grid_dy N j k) (huse : usedPos_dy j k) (h10 : 10 ≤ k.val) :
    ∃ m ∈ Finset.range (Nat.log 2 N + 2), Nv = (N : ℝ) ^ (1 / 10 : ℝ) / 2 ^ (m + 1) := by
  rw [grid_dy_used_mu huse h10] at h
  obtain ⟨a, ha, hae⟩ := Finset.mem_image.mp h
  exact ⟨a, ha, hae.symm⟩

private lemma grid_used_log_val {N j : ℕ} {k : Fin 20} {Nv : ℝ}
    (h : Nv ∈ grid_dy N j k) (huse : usedPos_dy j k) (h10 : ¬ 10 ≤ k.val) :
    ∃ m ∈ Finset.range (Nat.log 2 N + 2), Nv = (2 : ℝ) ^ m / 2 := by
  rw [grid_dy_used_log huse h10] at h
  obtain ⟨a, ha, hae⟩ := Finset.mem_image.mp h
  exact ⟨a, ha, hae.symm⟩

/-- `N^{2/3} ≤ N/2` for `N ≥ 8`. -/

private lemma two_mul_mu_val (X : ℝ) (m : ℕ) :
    2 * (X / 2 ^ (m + 1)) = X / 2 ^ m := by
  have h : (2 : ℝ) ^ (m + 1) = (2 : ℝ) ^ m * 2 := by rw [pow_succ]
  rw [h]
  field_simp

private lemma two_mul_log_val (m : ℕ) : 2 * ((2 : ℝ) ^ m / 2) = (2 : ℝ) ^ m := by ring

private lemma one_le_two_pow (m : ℕ) : (1 : ℝ) ≤ (2 : ℝ) ^ m := one_le_pow₀ (by norm_num)

private lemma div_mu_split (X : ℝ) (m : ℕ) :
    X / 2 ^ (m + 1) = X / 2 ^ m / 2 := by
  have h : (2 : ℝ) ^ (m + 1) = (2 : ℝ) ^ m * 2 := by rw [pow_succ]
  rw [h]
  field_simp

/-- The per-coordinate box point. -/
private lemma coord_exists {N j : ℕ} (hN1 : 1 ≤ N) (k : Fin 20) {x : ℕ} (hx1 : 1 ≤ x)
    (hxN : x ≤ N) (hxX : 10 ≤ k.val → (x : ℝ) ≤ (N : ℝ) ^ (1 / 10 : ℝ))
    (hxun : ¬ usedPos_dy j k → x = 1) :
    ∃ Nv : ℝ, Nv ∈ grid_dy N j k ∧ x ∈ dyad Nv ∧ (1 / 2 : ℝ) ≤ Nv ∧
      (10 ≤ k.val → Nv ≤ (N : ℝ) ^ (1 / 10 : ℝ) ∧
        2 * Nv ≤ (N : ℝ) ^ (1 / 10 : ℝ)) := by
  have hN1' : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1
  have hX1 : (1 : ℝ) ≤ (N : ℝ) ^ (1 / 10 : ℝ) := Real.one_le_rpow hN1' (by norm_num)
  have hXpos : (0 : ℝ) < (N : ℝ) ^ (1 / 10 : ℝ) := by linarith
  have hxpos : (0 : ℝ) < (x : ℝ) := by exact_mod_cast hx1
  by_cases huse : usedPos_dy j k
  · by_cases h10 : 10 ≤ k.val
    · obtain ⟨m, hm, hm1, hm2⟩ := mu_grid_exists hN1 hx1 (hxX h10)
      refine ⟨(N : ℝ) ^ (1 / 10 : ℝ) / 2 ^ (m + 1), ?_, ?_, ?_, fun _ => ⟨?_, ?_⟩⟩
      · rw [grid_dy_used_mu huse h10]
        exact Finset.mem_image.mpr ⟨m, hm, rfl⟩
      · rw [dyad_mem]
        exact ⟨hm1, hx1, by rw [two_mul_mu_val]; exact hm2⟩
      · rw [div_mu_split]
        have hx2 : (1 : ℝ) ≤ (N : ℝ) ^ (1 / 10 : ℝ) / 2 ^ m := le_trans (by exact_mod_cast hx1) hm2
        linarith
      · rw [div_mu_split]
        have hx2 : (1 : ℝ) ≤ (N : ℝ) ^ (1 / 10 : ℝ) / 2 ^ m := le_trans (by exact_mod_cast hx1) hm2
        have hle : (N : ℝ) ^ (1 / 10 : ℝ) / 2 ^ m ≤ (N : ℝ) ^ (1 / 10 : ℝ) :=
          div_le_self hXpos.le (one_le_two_pow m)
        linarith
      · rw [two_mul_mu_val]
        exact div_le_self hXpos.le (one_le_two_pow m)
    · obtain ⟨m, hm, hm1, hm2⟩ := log_grid_exists hx1 hxN
      refine ⟨(2 : ℝ) ^ m / 2, ?_, ?_, ?_, fun h => absurd h h10⟩
      · rw [grid_dy_used_log huse h10]
        exact Finset.mem_image.mpr ⟨m, hm, rfl⟩
      · rw [dyad_mem]
        exact ⟨hm1, hx1, by rw [two_mul_log_val]; exact hm2⟩
      · linarith [one_le_two_pow m]
  · have hx1' : x = 1 := hxun huse
    refine ⟨1 / 2, ?_, ?_, le_rfl, fun _ => ⟨by linarith, by linarith⟩⟩
    · rw [grid_dy_not_used huse]; simp
    · rw [hx1', dyad_half]; simp





/-- LEAF: page 264 top, "splitting the range of each variable into intervals `N_k < n_k ≤ 2N_k`":
every tuple of `Tsum_dy` lies in exactly one box `Π (N_k, 2N_k]` with `N_k` on the grid, and
every tuple of a grid box with `N - A < Π n_k ≤ u ≤ N` is a tuple of `Tsum_dy`, so the tuple sum
is the sum of the dyadic sums over all grid vectors. Class MEDIUM. -/
theorem tuple_grid_partition_leaf (N : ℕ) (hN : 1 ≤ N) (A : ℝ) (j : ℕ)
    (hj : j ∈ Finset.Icc 1 10) (q : ℕ) (χ : DirichletCharacter ℂ q) (u : ℝ) (hu : u ≤ N) :
    haveI := Classical.decEq ℝ
    Tsum_dy j χ N A u = ∑ Nv ∈ Fintype.piFinset (grid_dy N j), Dsum_dy Nv χ N A u := by
  classical
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hN1n : 1 ≤ N := hN
  have hX1 : (1 : ℝ) ≤ (N : ℝ) ^ (1 / 10 : ℝ) := Real.one_le_rpow hN1 (by norm_num)
  have hXpos : (0 : ℝ) < (N : ℝ) ^ (1 / 10 : ℝ) := by linarith
  set S : Finset (Fin 20 → ℕ) :=
    (Fintype.piFinset (fun _ : Fin 20 => Finset.Icc 1 N)).filter (fun x : Fin 20 → ℕ =>
      (N : ℝ) - A < ∏ k, (x k : ℝ) ∧ ∏ k, (x k : ℝ) ≤ u ∧
      (∀ k, ¬ usedPos_dy j k → x k = 1) ∧
      (∀ k : Fin 20, 10 ≤ k.val → (x k : ℝ) ≤ (N : ℝ) ^ (1 / 10 : ℝ))) with hSdef
  set Bs : (Fin 20 → ℝ) → Finset (Fin 20 → ℕ) := fun Nv =>
    (Fintype.piFinset (fun k : Fin 20 => dyad (Nv k))).filter (fun x : Fin 20 → ℕ =>
      (N : ℝ) - A < ∏ k, (x k : ℝ) ∧ ∏ k, (x k : ℝ) ≤ u) with hBdef
  have hTsum : Tsum_dy j χ N A u =
      ∑ x ∈ S, ∏ k : Fin 20, aj (k.val + 1) (x k) * χ (x k) := by
    unfold Tsum_dy
    refine Finset.sum_congr ?_ (fun x _ => rfl)
    apply Finset.ext
    intro y
    simp only [hSdef, Finset.mem_filter]
  have hDsum : ∀ Nv : Fin 20 → ℝ, Dsum_dy Nv χ N A u =
      ∑ x ∈ Bs Nv, ∏ k : Fin 20, aj (k.val + 1) (x k) * χ (x k) := by
    intro Nv
    unfold Dsum_dy
    refine Finset.sum_congr ?_ (fun x _ => rfl)
    apply Finset.ext
    intro y
    simp only [hBdef, Finset.mem_filter]
  have keyI : ∀ Nv ∈ Fintype.piFinset (grid_dy N j), ∀ x ∈ Bs Nv, x ∈ S := by
    intro Nv hNvgrid x hxB
    rw [hBdef] at hxB
    obtain ⟨hxdy, hxQ⟩ := Finset.mem_filter.mp hxB
    obtain ⟨hxQ1, hxQ2⟩ := hxQ
    have hxdy' : ∀ k : Fin 20, x k ∈ dyad (Nv k) := fun k => Fintype.mem_piFinset.mp hxdy k
    have hNvg' : ∀ k : Fin 20, Nv k ∈ grid_dy N j k := fun k => Fintype.mem_piFinset.mp hNvgrid k
    have hx1 : ∀ k, 1 ≤ x k := fun k => ((dyad_mem _ _).mp (hxdy' k)).2.1
    have hxN : ∀ k, x k ≤ N := by
      intro k
      have hge : ∀ i : Fin 20, (1 : ℝ) ≤ (x i : ℝ) := fun i => by exact_mod_cast hx1 i
      have hmem : k ∈ (Finset.univ : Finset (Fin 20)) := Finset.mem_univ k
      have hsplit : (∏ i, (x i : ℝ)) = (x k : ℝ) * ∏ i ∈ Finset.univ.erase k, (x i : ℝ) :=
        (Finset.mul_prod_erase _ _ hmem).symm
      have hone : (1 : ℝ) ≤ ∏ i ∈ Finset.univ.erase k, (x i : ℝ) :=
        Finset.one_le_prod₀ (fun i _ => hge i)
      have hxk0 : (0 : ℝ) ≤ (x k : ℝ) := by positivity
      have hle : (x k : ℝ) ≤ ∏ i, (x i : ℝ) := by rw [hsplit]; nlinarith
      have hle2 : (x k : ℝ) ≤ (N : ℝ) := le_trans hle (le_trans hxQ2 hu)
      exact_mod_cast hle2
    refine Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr (fun k => ?_), ?_⟩
    · exact Finset.mem_Icc.mpr ⟨hx1 k, hxN k⟩
    · refine ⟨hxQ1, hxQ2, fun k hk => ?_, fun k hk10 => ?_⟩
      · have hval : Nv k = 1 / 2 := grid_not_used_val (hNvg' k) hk
        have hmem := hxdy' k
        rw [hval, dyad_half] at hmem
        simpa using hmem
      · by_cases huse : usedPos_dy j k
        · obtain ⟨m, -, hmg⟩ := grid_used_mu_val (hNvg' k) huse hk10
          have hle2 : (x k : ℝ) ≤ 2 * Nv k := ((dyad_mem _ _).mp (hxdy' k)).2.2
          rw [hmg, two_mul_mu_val] at hle2
          exact le_trans hle2 (div_le_self hXpos.le (one_le_two_pow m))
        · have hval : Nv k = 1 / 2 := grid_not_used_val (hNvg' k) huse
          have hmem := hxdy' k
          rw [hval, dyad_half] at hmem
          have hxeq : x k = 1 := by simpa using hmem
          rw [hxeq]
          simpa using hX1
  have keyII : ∀ x ∈ S, ∃ Nv : Fin 20 → ℝ, Nv ∈ Fintype.piFinset (grid_dy N j) ∧ x ∈ Bs Nv ∧
      ∀ Nv' : Fin 20 → ℝ, Nv' ∈ Fintype.piFinset (grid_dy N j) → x ∈ Bs Nv' → Nv' = Nv := by
    intro x hxS
    rw [hSdef] at hxS
    obtain ⟨hxI, hxP⟩ := Finset.mem_filter.mp hxS
    obtain ⟨hxQ1, hxQ2, hxUn, hxMu⟩ := hxP
    have hxAll : ∀ i : Fin 20, 1 ≤ x i ∧ x i ≤ N := by
      have h := hxI
      simp only [Fintype.mem_piFinset, Finset.mem_Icc] at h
      exact h
    have hx1 : ∀ k, 1 ≤ x k := fun k => (hxAll k).1
    have hxN : ∀ k, x k ≤ N := fun k => (hxAll k).2
    have hcoord : ∀ k : Fin 20, ∃ Nv : ℝ, Nv ∈ grid_dy N j k ∧ x k ∈ dyad Nv ∧
        (1 / 2 : ℝ) ≤ Nv ∧ (10 ≤ k.val → Nv ≤ (N : ℝ) ^ (1 / 10 : ℝ) ∧
          2 * Nv ≤ (N : ℝ) ^ (1 / 10 : ℝ)) :=
      fun k => coord_exists hN1n k (hx1 k) (hxN k) (hxMu k) (fun h => hxUn k h)
    let Nv : Fin 20 → ℝ := fun k => Classical.choose (hcoord k)
    have hNv : ∀ k : Fin 20, Nv k ∈ grid_dy N j k ∧ x k ∈ dyad (Nv k) ∧
        (1 / 2 : ℝ) ≤ Nv k ∧ (10 ≤ k.val → Nv k ≤ (N : ℝ) ^ (1 / 10 : ℝ) ∧
          2 * Nv k ≤ (N : ℝ) ^ (1 / 10 : ℝ)) :=
      fun k => Classical.choose_spec (hcoord k)
    have hxNv : ∀ k, Nv k < (x k : ℝ) := fun k => ((dyad_mem _ _).mp (hNv k).2.1).1
    have hxle : ∀ k, (x k : ℝ) ≤ 2 * Nv k := fun k => ((dyad_mem _ _).mp (hNv k).2.1).2.2
    have hNvbox : Nv ∈ Fintype.piFinset (grid_dy N j) :=
      Fintype.mem_piFinset.mpr (fun k => (hNv k).1)
    have hxBs : x ∈ Bs Nv := by
      rw [hBdef]
      exact Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr (fun k => (hNv k).2.1), hxQ1, hxQ2⟩
    refine ⟨Nv, hNvbox, hxBs, fun Nv' hNv'box hxB' => ?_⟩
    funext k
    rw [hBdef] at hxB'
    obtain ⟨hxdy', -⟩ := Finset.mem_filter.mp hxB'
    have hdy' : x k ∈ dyad (Nv' k) := Fintype.mem_piFinset.mp hxdy' k
    have hNv'grid : Nv' ∈ Fintype.piFinset (grid_dy N j) := hNv'box
    have hg' : Nv' k ∈ grid_dy N j k := Fintype.mem_piFinset.mp hNv'grid k
    by_cases huse : usedPos_dy j k
    · by_cases h10 : 10 ≤ k.val
      · obtain ⟨m, -, hm⟩ := grid_used_mu_val (hNv k).1 huse h10
        obtain ⟨m', -, hm'⟩ := grid_used_mu_val hg' huse h10
        have e1 := ((dyad_mem _ _).mp (hNv k).2.1)
        have e2 := ((dyad_mem _ _).mp hdy')
        have e1l : ((N : ℝ) ^ (1 / 10 : ℝ)) / 2 ^ (m + 1) < (x k : ℝ) := hm ▸ e1.1
        have e1u : (x k : ℝ) ≤ (N : ℝ) ^ (1 / 10 : ℝ) / 2 ^ m := by
          rw [← two_mul_mu_val]; exact hm ▸ e1.2.2
        have e2l : ((N : ℝ) ^ (1 / 10 : ℝ)) / 2 ^ (m' + 1) < (x k : ℝ) := hm' ▸ e2.1
        have e2u : (x k : ℝ) ≤ (N : ℝ) ^ (1 / 10 : ℝ) / 2 ^ m' := by
          rw [← two_mul_mu_val]; exact hm' ▸ e2.2.2
        have heq : m = m' := mu_grid_unique (x := x k) (by exact_mod_cast hx1 k) e1l e1u e2l e2u
        rw [hm, hm', heq]
      · obtain ⟨m, -, hm⟩ := grid_used_log_val (hNv k).1 huse h10
        obtain ⟨m', -, hm'⟩ := grid_used_log_val hg' huse h10
        have e1 := ((dyad_mem _ _).mp (hNv k).2.1)
        have e2 := ((dyad_mem _ _).mp hdy')
        have e1l : (2 : ℝ) ^ m / 2 < (x k : ℝ) := hm ▸ e1.1
        have e1u : (x k : ℝ) ≤ (2 : ℝ) ^ m := by
          rw [← two_mul_log_val]; exact hm ▸ e1.2.2
        have e2l : (2 : ℝ) ^ m' / 2 < (x k : ℝ) := hm' ▸ e2.1
        have e2u : (x k : ℝ) ≤ (2 : ℝ) ^ m' := by
          rw [← two_mul_log_val]; exact hm' ▸ e2.2.2
        have heq : m = m' := log_grid_unique e1l e1u e2l e2u
        rw [hm, hm', heq]
    · rw [grid_not_used_val (hNv k).1 huse, grid_not_used_val hg' huse]
  have hstep : (∑ Nv ∈ Fintype.piFinset (grid_dy N j), ∑ x ∈ Bs Nv,
      ∏ k : Fin 20, aj (k.val + 1) (x k) * χ (x k)) =
      ∑ x ∈ S, ∏ k : Fin 20, aj (k.val + 1) (x k) * χ (x k) := by
    have e1 : ∀ Nv ∈ Fintype.piFinset (grid_dy N j), (∑ x ∈ Bs Nv, ∏ k : Fin 20, aj (k.val + 1) (x k) * χ (x k))
        = ∑ x ∈ S, (if x ∈ Bs Nv then ∏ k : Fin 20, aj (k.val + 1) (x k) * χ (x k) else 0) := by
      intro Nv hNv
      have hsub : Bs Nv ⊆ S := fun x hx => keyI Nv hNv x hx
      have hsum := Finset.sum_subset (s₁ := Bs Nv) (s₂ := S)
        (f := fun x => if x ∈ Bs Nv then ∏ k : Fin 20, aj (k.val + 1) (x k) * χ (x k) else 0)
        hsub (fun x _ hxnot => by rw [if_neg hxnot])
      rw [← hsum]
      exact Finset.sum_congr rfl (fun x hx => by rw [if_pos hx])
    calc (∑ Nv ∈ Fintype.piFinset (grid_dy N j), ∑ x ∈ Bs Nv,
          ∏ k : Fin 20, aj (k.val + 1) (x k) * χ (x k))
        = ∑ Nv ∈ Fintype.piFinset (grid_dy N j), ∑ x ∈ S,
            (if x ∈ Bs Nv then ∏ k : Fin 20, aj (k.val + 1) (x k) * χ (x k) else 0) :=
          Finset.sum_congr rfl e1
      _ = ∑ x ∈ S, ∑ Nv ∈ Fintype.piFinset (grid_dy N j),
            (if x ∈ Bs Nv then ∏ k : Fin 20, aj (k.val + 1) (x k) * χ (x k) else 0) :=
          Finset.sum_comm
      _ = ∑ x ∈ S, ∏ k : Fin 20, aj (k.val + 1) (x k) * χ (x k) := by
          refine Finset.sum_congr rfl (fun x hxS => ?_)
          obtain ⟨Nv0, hNv0, hxBs0, huniq⟩ := keyII x hxS
          have hsingle := Finset.sum_eq_single (s := Fintype.piFinset (grid_dy N j))
            (f := fun Nv => if x ∈ Bs Nv then
              ∏ k : Fin 20, aj (k.val + 1) (x k) * χ (x k) else 0)
            Nv0 (fun b hb hne => by
              rw [if_neg]
              intro hxb
              exact hne (huniq b hb hxb)) (fun hnot => absurd hNv0 hnot)
          rw [hsingle, if_pos hxBs0]
  rw [hTsum]
  rw [show (∑ Nv ∈ Fintype.piFinset (grid_dy N j), Dsum_dy Nv χ N A u) =
      ∑ Nv ∈ Fintype.piFinset (grid_dy N j), ∑ x ∈ Bs Nv, ∏ k : Fin 20, aj (k.val + 1) (x k) * χ (x k) from
    Finset.sum_congr rfl (fun Nv _ => hDsum Nv)]
  exact hstep.symm

/-! ### PROVED helpers for the empty boxes -/

theorem rpow23_le_half_td (N : ℕ) (hN : (8 : ℝ) ≤ N) : (N : ℝ) ^ (2 / 3 : ℝ) ≤ (N : ℝ) / 2 := by
  have hN0 : (0 : ℝ) ≤ N := by linarith
  have h3 : (2 : ℝ) ≤ (N : ℝ) ^ (1 / 3 : ℝ) := by
    have h8 : (8 : ℝ) ^ (1 / 3 : ℝ) = 2 := by
      rw [show (8 : ℝ) = 2 ^ (3 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
      norm_num
    rw [← h8]
    exact Real.rpow_le_rpow (by norm_num) hN (by norm_num)
  have hsplit : (N : ℝ) = (N : ℝ) ^ (2 / 3 : ℝ) * (N : ℝ) ^ (1 / 3 : ℝ) := by
    rw [← Real.rpow_add' hN0 (by norm_num)]; norm_num
  have hp : 0 ≤ (N : ℝ) ^ (2 / 3 : ℝ) := Real.rpow_nonneg hN0 _
  nlinarith

theorem dyad_bounds_td (x : ℝ) (n : ℕ) (h : n ∈ dyad x) :
    1 ≤ n ∧ x < n ∧ (n : ℝ) ≤ 2 * x := by
  unfold dyad at h
  obtain ⟨h1, h2⟩ := Finset.mem_filter.mp h
  obtain ⟨ha, hb⟩ := Finset.mem_Icc.mp h1
  refine ⟨ha, h2, ?_⟩
  have hx : 0 ≤ 2 * x := by
    by_contra hneg
    have : ⌊2 * x⌋₊ = 0 := Nat.floor_eq_zero.mpr (by linarith)
    omega
  exact (Nat.le_floor_iff hx).mp hb

theorem grid_le_X_td (N j : ℕ) (hN : 1 ≤ N) (k : Fin 20) (x : ℝ) (hx : x ∈ grid_dy N j k)
    (hk : 10 ≤ k.val) : x ≤ (N : ℝ) ^ (1 / 10 : ℝ) := by
  classical
  have hX : (1 : ℝ) ≤ (N : ℝ) ^ (1 / 10 : ℝ) :=
    Real.one_le_rpow (by exact_mod_cast hN) (by norm_num)
  unfold grid_dy at hx
  by_cases h1 : usedPos_dy j k
  · rw [ite_eq_left_of_eq_true _ _ (eq_true h1), ite_eq_left_of_eq_true _ _ (eq_true hk)] at hx
    obtain ⟨m, _, rfl⟩ := Finset.mem_image.mp hx
    rw [div_le_iff₀ (by positivity)]
    have : (1 : ℝ) ≤ 2 ^ (m + 1) := one_le_pow₀ (by norm_num)
    nlinarith
  · rw [ite_eq_right_of_eq_false _ _ (eq_false h1)] at hx
    rw [Finset.mem_singleton.mp hx]; linarith

/-- PROVED, page 264 top, condition (3.5) is automatic for every box that carries a tuple: a grid
box with `N - A < Π n_k ≤ u ≤ N`, `n_k ∈ (N_k, 2N_k]`, has `Π N_k < Π n_k ≤ N` and
`Π N_k ≥ 2^{-20} Π n_k > 2^{-20} (N - A) ≥ N / 2^{21}` once `A ≤ N^{2/3} ≤ N/2`, and
`N_k ≤ X` at the `μ` positions by the grid, so a grid box failing `Cond35` has empty sum.
Proved here; no LEAF. -/
theorem box_not_cond35_leaf : ∃ N₀ : ℝ, ∀ (N : ℕ) (A : ℝ), N₀ ≤ N → 0 ≤ A →
    A ≤ (N : ℝ) ^ (2 / 3 : ℝ) → ∀ j ∈ Finset.Icc 1 10,
    ∀ Nv ∈ Fintype.piFinset (grid_dy N j), ¬ Cond35 N Nv →
    ∀ (q : ℕ) (χ : DirichletCharacter ℂ q) (u : ℝ), (N : ℝ) - A ≤ u → u ≤ N →
      Dsum_dy Nv χ N A u = 0 := by
  refine ⟨8, ?_⟩
  intro N A hN hA hA' j _ Nv hNv hC q χ u _ hu2
  by_contra hne
  obtain ⟨n, hn, _⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  obtain ⟨hnmem, hlo, hhi⟩ := Finset.mem_filter.mp hn
  have hb : ∀ k, 1 ≤ n k ∧ Nv k < n k ∧ (n k : ℝ) ≤ 2 * Nv k := fun k =>
    dyad_bounds_td (Nv k) (n k) (Fintype.mem_piFinset.mp hnmem k)
  have hN1 : 1 ≤ N := by
    have : (1 : ℝ) ≤ N := by linarith
    exact_mod_cast this
  apply hC
  have hhalf : ∀ k, (1 / 2 : ℝ) ≤ Nv k := by
    intro k
    have h1 : (1 : ℝ) ≤ n k := by exact_mod_cast (hb k).1
    linarith [(hb k).2.2]
  have hNv0 : ∀ k, 0 ≤ Nv k := fun k => by linarith [hhalf k]
  have hle : ∏ k, Nv k ≤ ∏ k, (n k : ℝ) :=
    Finset.prod_le_prod₀ (fun k _ => hNv0 k) (fun k _ => (hb k).2.1.le)
  have hge : ∏ k, (n k : ℝ) ≤ 2 ^ 20 * ∏ k, Nv k := by
    calc ∏ k, (n k : ℝ) ≤ ∏ k, (2 * Nv k) :=
          Finset.prod_le_prod₀ (fun k _ => by positivity) (fun k _ => (hb k).2.2)
      _ = 2 ^ 20 * ∏ k, Nv k := by rw [Finset.prod_mul_distrib]; simp
  have hAh := rpow23_le_half_td N hN
  refine ⟨hhalf, ?_, ?_, ?_⟩
  · have : (N : ℝ) / 2 < ∏ k, (n k : ℝ) := by linarith
    have h2 : (0 : ℝ) < 2 ^ 21 := by positivity
    rw [div_le_iff₀ h2]
    nlinarith
  · linarith
  · intro k hk
    exact grid_le_X_td N j hN1 k (Nv k) (Fintype.mem_piFinset.mp hNv k) hk

/-- PROVED from the two LEAF steps: the statement of `tuple_dyadic_leaf`, page 264 top. -/
theorem tuple_dyadic_split : ∃ N₀ : ℝ, ∀ (N : ℕ) (A : ℝ), N₀ ≤ N → 0 ≤ A →
    A ≤ (N : ℝ) ^ (2 / 3 : ℝ) → ∀ j ∈ Finset.Icc 1 10,
    ∀ (q : ℕ) (χ : DirichletCharacter ℂ q) (u : ℝ), (N : ℝ) - A ≤ u → u ≤ N →
      Tsum_dy j χ N A u = ∑ Nv ∈ boxes_dy N j, Dsum_dy Nv χ N A u := by
  classical
  obtain ⟨N₁, h1⟩ := box_not_cond35_leaf
  refine ⟨max N₁ 1, ?_⟩
  intro N A hN hA hA' j hj q χ u hu1 hu2
  have hN1 : N₁ ≤ N := le_trans (le_max_left _ _) hN
  have hN2 : (1 : ℝ) ≤ N := le_trans (le_max_right _ _) hN
  have hN2' : 1 ≤ N := by exact_mod_cast hN2
  rw [tuple_grid_partition_leaf N hN2' A j hj q χ u hu2]
  unfold boxes_dy
  rw [← Finset.sum_filter_add_sum_filter_not (Fintype.piFinset (grid_dy N j))
    (fun Nv => Cond35 N Nv)]
  have h0 : ∑ Nv ∈ (Fintype.piFinset (grid_dy N j)).filter (fun Nv => ¬ Cond35 N Nv),
      Dsum_dy Nv χ N A u = 0 := by
    refine Finset.sum_eq_zero (fun Nv hNv => ?_)
    have hm := Finset.mem_filter.mp hNv
    exact h1 N A hN1 hA hA' j hj Nv hm.1 hm.2 q χ u hu1 hu2
  rw [h0, add_zero]

end

end LeanLab.Zhan1991
