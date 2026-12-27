/-
FALSE. LEAF_large_modulus_short_shift is refuted, with the proof copied from the WIP
results/BHP1997-DecompF8562-wip.lean and helper names tagged _c4v9m.

The weighted block family with empty exceptional set refutes the bound for large x.

The statement of the leaf is not changed and this file does not use the leaf's proof.
AI wrote the Lean code. Binary Goldbach is open.
-/
import LeanLab.BHP1997.DecompF8562

namespace LeanLab.BHP1997.DecompF8562
open Classical Complex Decomp132 DecompC165b
open scoped BigOperators
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private lemma weight_sum_eq_card_c4v9m (K m : ℕ) :
    (∑ d ∈ Finset.Icc 1 K, if d ∣ m then (1 : ℝ) else 0) =
      (((Finset.Icc 1 K).filter (fun d => d ∣ m)).card : ℝ) := by
  rw [← Finset.sum_filter]
  simp

private lemma weight_nonneg_c4v9m (K m : ℕ) :
    0 ≤ (∑ d ∈ Finset.Icc 1 K, if d ∣ m then (1 : ℝ) else 0) :=
  Finset.sum_nonneg (fun d _ => by split_ifs <;> norm_num)

private lemma weight_le_divisors_c4v9m {K m : ℕ} (hm : m ≠ 0) :
    (∑ d ∈ Finset.Icc 1 K, if d ∣ m then (1 : ℝ) else 0) ≤ (m.divisors.card : ℝ) := by
  rw [weight_sum_eq_card_c4v9m]
  have hsub : (Finset.Icc 1 K).filter (fun d => d ∣ m) ⊆ m.divisors := by
    intro d hd
    rw [Finset.mem_filter] at hd
    exact Nat.mem_divisors.mpr ⟨hd.2, hm⟩
  exact_mod_cast Finset.card_le_card hsub

private lemma weight_le_K_c4v9m (K m : ℕ) :
    (∑ d ∈ Finset.Icc 1 K, if d ∣ m then (1 : ℝ) else 0) ≤ (K : ℝ) := by
  calc
    _ ≤ ∑ _d ∈ Finset.Icc 1 K, (1 : ℝ) :=
      Finset.sum_le_sum (fun d _ => by split_ifs <;> norm_num)
    _ = ((Finset.Icc 1 K).card : ℝ) := by simp
    _ = (K : ℝ) := by simp [Nat.card_Icc]

private lemma odd_succ_iff_not_odd_succ_succ_c4v9m (a : ℕ) : Odd (a + 1) ↔ ¬ Odd (a + 2) := by
  have h := Nat.odd_add_one (n := a + 1)
  have he : a + 2 = a + 1 + 1 := by omega
  rw [he]
  tauto

private lemma card_odd_pair_c4v9m (a : ℕ) :
    (((Finset.Ioc a (a + 2)).filter Odd).card : ℝ) = 1 := by
  have hI : Finset.Ioc a (a + 2) = {a + 1, a + 2} := by
    ext x
    simp only [Finset.mem_Ioc, Finset.mem_insert, Finset.mem_singleton]
    omega
  rw [hI]
  classical
  have hiff := odd_succ_iff_not_odd_succ_succ_c4v9m a
  by_cases h : Odd (a + 1)
  · have h2 : ¬ Odd (a + 2) := hiff.mp h
    have hfilt : (Finset.filter Odd ({a + 1, a + 2} : Finset ℕ)) = {a + 1} := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨hx, ho⟩
        rcases hx with rfl | rfl
        · rfl
        · exact absurd ho h2
      · rintro rfl
        exact ⟨Or.inl rfl, h⟩
    rw [hfilt]
    simp
  · have h2 : Odd (a + 2) := by
      by_contra hn
      exact h (hiff.mpr hn)
    have hfilt : (Finset.filter Odd ({a + 1, a + 2} : Finset ℕ)) = {a + 2} := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨hx, ho⟩
        rcases hx with rfl | rfl
        · exact absurd ho h
        · rfl
      · rintro rfl
        exact ⟨Or.inr rfl, h2⟩
    rw [hfilt]
    simp

private lemma card_odd_Ioc_ge_c4v9m (a M : ℕ) :
    (M : ℝ) / 2 - 1 / 2 ≤ (((Finset.Ioc a (a + M)).filter Odd).card : ℝ) := by
  induction M using Nat.strong_induction_on with
  | h M ih =>
    match M with
    | 0 => simp
    | 1 => norm_num
    | M + 2 =>
        have hprev := ih M (by omega)
        have hsplit : Finset.Ioc a (a + (M + 2)) =
            Finset.Ioc a (a + M) ∪ Finset.Ioc (a + M) (a + M + 2) := by
          ext x
          simp only [Finset.mem_Ioc, Finset.mem_union]
          omega
        have hdisj : Disjoint (Finset.Ioc a (a + M)) (Finset.Ioc (a + M) (a + M + 2)) := by
          rw [Finset.disjoint_left]
          intro x hx hy
          simp only [Finset.mem_Ioc] at hx hy
          omega
        have hpair : (((Finset.Ioc (a + M) (a + M + 2)).filter Odd).card : ℝ) = 1 :=
          card_odd_pair_c4v9m (a + M)
        have hfdisj : Disjoint ((Finset.Ioc a (a + M)).filter Odd)
            ((Finset.Ioc (a + M) (a + M + 2)).filter Odd) := by
          rw [Finset.disjoint_left]
          intro x hx hy
          exact (Finset.disjoint_left.mp hdisj)
            (Finset.mem_filter.mp hx).1 (Finset.mem_filter.mp hy).1
        rw [hsplit, Finset.filter_union, Finset.card_union_of_disjoint hfdisj]
        push_cast
        rw [hpair]
        push_cast at hprev
        have harith : ((M : ℝ) + 2) / 2 - 1 / 2 = (M : ℝ) / 2 - 1 / 2 + 1 := by
          ring
        rw [harith]
        linarith

private lemma sum_Ioc_eq_range_shift_c4v9m (f : ℕ → ℂ) (a b : ℕ) :
    (∑ t ∈ Finset.Ioc a b, f t) =
      ∑ i ∈ Finset.range (b - a), f (a + 1 + i) := by
  have hset : Finset.Ioc a b = (Finset.range (b - a)).image (fun i => a + 1 + i) := by
    ext x
    simp only [Finset.mem_Ioc, Finset.mem_range, Finset.mem_image]
    constructor
    · intro hx
      exact ⟨x - a - 1, by omega, by omega⟩
    · rintro ⟨i, hi, rfl⟩
      omega
  rw [hset, Finset.sum_image]
  intro x _ y _ hxy
  dsimp only at hxy
  omega

private lemma sum_multiples_Ioc_eq_c4v9m {q : ℕ} (d A B : ℕ) (hd : 0 < d)
    (χ : DirichletCharacter ℂ q) :
    (∑ m ∈ (Finset.Ioc A B).filter (fun m => d ∣ m), χ (m : ZMod q)) =
      ∑ t ∈ Finset.Ioc (A / d) (B / d),
        χ (((d * t : ℕ) : ZMod q)) := by
  have hset : (Finset.Ioc A B).filter (fun m => d ∣ m) =
      (Finset.Ioc (A / d) (B / d)).image (fun t => d * t) := by
    ext m
    simp only [Finset.mem_filter, Finset.mem_Ioc, Finset.mem_image]
    constructor
    · rintro ⟨⟨hA, hB⟩, ⟨t, rfl⟩⟩
      refine ⟨t, ⟨?_, ?_⟩, rfl⟩
      · rw [Nat.div_lt_iff_lt_mul hd]
        simpa [Nat.mul_comm] using hA
      · rw [Nat.le_div_iff_mul_le hd]
        simpa [Nat.mul_comm] using hB
    · rintro ⟨t, ⟨hA, hB⟩, rfl⟩
      refine ⟨⟨?_, ?_⟩, ⟨t, rfl⟩⟩
      · have h := (Nat.div_lt_iff_lt_mul hd).mp hA
        simpa [Nat.mul_comm] using h
      · have h := (Nat.le_div_iff_mul_le hd).mp hB
        simpa [Nat.mul_comm] using h
  rw [hset, Finset.sum_image]
  intro a _ b _ hab
  exact Nat.eq_of_mul_eq_mul_left hd hab

private lemma periodic_mul_char_c4v9m {q : ℕ} (d : ℕ) (χ : DirichletCharacter ℂ q) :
    Function.Periodic (fun t : ℕ => χ (((d * t : ℕ) : ZMod q))) q := by
  intro t
  change χ (((d * (t + q) : ℕ) : ZMod q)) = χ (((d * t : ℕ) : ZMod q))
  congr 1
  have he : d * (t + q) = d * t + (d * q) := by ring
  rw [he]
  push_cast
  have hq : (q : ZMod q) = 0 := ZMod.natCast_self q
  simp [hq]

private lemma periodic_mul_char_norm_c4v9m {q : ℕ} (d : ℕ) (χ : DirichletCharacter ℂ q) :
    ∀ t : ℕ, ‖χ (((d * t : ℕ) : ZMod q))‖ ≤ 1 := fun t => χ.norm_le_one _

private lemma periodic_diff_len_le_one_c4v9m {g : ℕ → ℂ} {q : ℕ} (hq : 0 < q)
    (hg : Function.Periodic g q) (hb : ∀ n, ‖g n‖ ≤ 1)
    {a b N1 N2 : ℕ} (hN1 : N1 ≤ N2) (hN2 : N2 ≤ N1 + 1) :
    ‖(∑ i ∈ Finset.range N1, g (a + i)) - (∑ i ∈ Finset.range N2, g (b + i))‖ ≤
      2 * q + 1 := by
  by_cases heq : N1 = N2
  · subst N2
    refine (LeanLab.BHP1997.DecompC165d.BlockDiagnostic479.periodic_equal_length_difference
      g q hq hg hb a b N1).trans ?_
    have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
    linarith
  · have hlt : N1 < N2 := lt_of_le_of_ne hN1 heq
    have hN2' : N2 = N1 + 1 := by omega
    subst N2
    rw [Finset.sum_range_succ]
    have hpair := LeanLab.BHP1997.DecompC165d.BlockDiagnostic479.periodic_equal_length_difference
      g q hq hg hb a b N1
    have hlast := hb (b + N1)
    have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
    calc
      ‖(∑ i ∈ Finset.range N1, g (a + i)) -
          ((∑ i ∈ Finset.range N1, g (b + i)) + g (b + N1))‖
          = ‖((∑ i ∈ Finset.range N1, g (a + i)) -
              (∑ i ∈ Finset.range N1, g (b + i))) - g (b + N1)‖ := by ring_nf
      _ ≤ ‖(∑ i ∈ Finset.range N1, g (a + i)) -
              (∑ i ∈ Finset.range N1, g (b + i))‖ + ‖g (b + N1)‖ := norm_sub_le _ _
      _ ≤ 2 * q + 1 := by linarith


private lemma div_shift_diff_bounds_c4v9m (A L d : ℕ) (hd : 0 < d) :
    L / d ≤ (A + L) / d - A / d ∧ (A + L) / d - A / d ≤ L / d + 1 := by
  have hle : A / d + L / d ≤ (A + L) / d := Nat.div_add_div_le_add_div
  have hAle : A / d ≤ (A + L) / d := Nat.div_le_div_right (Nat.le_add_right A L)
  constructor
  · omega
  · have hA := Nat.div_add_mod A d
    have hL := Nat.div_add_mod L d
    have hsum : A + L = (A % d + L % d) + d * (A / d + L / d) := by
      rw [Nat.mul_add]
      omega
    have hval : (A + L) / d = (A % d + L % d) / d + (A / d + L / d) := by
      rw [hsum]
      exact Nat.add_mul_div_left _ _ hd
    have hr : (A % d + L % d) / d < 2 := by
      rw [Nat.div_lt_iff_lt_mul hd]
      have h1 := Nat.mod_lt A hd
      have h2 := Nat.mod_lt L hd
      nlinarith
    omega

private lemma multi_sum_diff_le_c4v9m {q d A L : ℕ} (hd : 0 < d) (hq : 0 < q)
    (χ : DirichletCharacter ℂ q) :
    ‖(∑ m ∈ (Finset.Ioc A (A + L)).filter (fun m => d ∣ m), χ (m : ZMod q)) -
      (∑ m ∈ (Finset.Ioc (A + L) (A + 2 * L)).filter (fun m => d ∣ m),
        χ (m : ZMod q))‖ ≤ 2 * q + 2 := by
  let g : ℕ → ℂ := fun t => χ (((d * t : ℕ) : ZMod q))
  have hper := periodic_mul_char_c4v9m d χ
  have hbd := periodic_mul_char_norm_c4v9m d χ
  rw [sum_multiples_Ioc_eq_c4v9m d A (A + L) hd χ,
    sum_multiples_Ioc_eq_c4v9m d (A + L) (A + 2 * L) hd χ,
    sum_Ioc_eq_range_shift_c4v9m g (A / d) ((A + L) / d),
    sum_Ioc_eq_range_shift_c4v9m g ((A + L) / d) ((A + 2 * L) / d)]
  set M1 := (A + L) / d - A / d
  set M2 := (A + 2 * L) / d - (A + L) / d
  have hb1 := div_shift_diff_bounds_c4v9m A L d hd
  have hb2 := div_shift_diff_bounds_c4v9m (A + L) L d hd
  have h21 : M1 ≤ M2 + 1 := by
    dsimp [M1, M2]
    have h2 : (A + L + L) / d - (A + L) / d = (A + 2 * L) / d - (A + L) / d := by
      congr 1; ring
    rw [← h2]
    omega
  have h12 : M2 ≤ M1 + 1 := by
    dsimp [M1, M2]
    have h2 : (A + L + L) / d - (A + L) / d = (A + 2 * L) / d - (A + L) / d := by
      congr 1; ring
    rw [← h2]
    omega
  rcases le_total M1 M2 with hM | hM
  · refine (periodic_diff_len_le_one_c4v9m hq hper hbd hM h12).trans ?_
    have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
    linarith
  · rw [norm_sub_rev]
    refine (periodic_diff_len_le_one_c4v9m hq hper hbd hM h21).trans ?_
    have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
    linarith

private lemma sum_weighted_Ioc_eq_c4v9m {q : ℕ} (K : ℕ) (A B : ℕ)
    (χ : DirichletCharacter ℂ q) :
    (∑ m ∈ Finset.Ioc A B,
        (((∑ d ∈ Finset.Icc 1 K, if d ∣ m then (1 : ℝ) else 0) : ℝ) : ℂ) *
          χ (m : ZMod q)) =
      ∑ d ∈ Finset.Icc 1 K,
        ∑ m ∈ (Finset.Ioc A B).filter (fun m => d ∣ m), χ (m : ZMod q) := by
  calc
    _ = ∑ m ∈ Finset.Ioc A B, ∑ d ∈ Finset.Icc 1 K,
          (((if d ∣ m then (1 : ℝ) else 0 : ℝ) : ℂ) * χ (m : ZMod q)) := by
        apply Finset.sum_congr rfl
        intro m hm
        rw [Complex.ofReal_sum, Finset.sum_mul]
    _ = ∑ d ∈ Finset.Icc 1 K, ∑ m ∈ Finset.Ioc A B,
          (((if d ∣ m then (1 : ℝ) else 0 : ℝ) : ℂ) * χ (m : ZMod q)) := by
        rw [Finset.sum_comm]
    _ = ∑ d ∈ Finset.Icc 1 K,
          ∑ m ∈ (Finset.Ioc A B).filter (fun m => d ∣ m), χ (m : ZMod q) := by
        apply Finset.sum_congr rfl
        intro d hd
        have hcongr : (∑ m ∈ Finset.Ioc A B,
            (((if d ∣ m then (1 : ℝ) else 0 : ℝ) : ℂ) * χ (m : ZMod q))) =
            ∑ m ∈ Finset.Ioc A B, if d ∣ m then χ (m : ZMod q) else 0 := by
          apply Finset.sum_congr rfl
          intro m hm
          by_cases hdm : d ∣ m <;> simp [hdm]
        rw [hcongr, ← Finset.sum_filter]

private lemma nat_arith_a_c4v9m (x : ℕ) (hx : 1 ≤ x) : x - 1 + 1 = x := by omega
private lemma nat_arith_b_c4v9m (x L : ℕ) (hx : 1 ≤ x) : x + L - 1 - (x - 1) = L := by omega
private lemma nat_arith_c_c4v9m (x L : ℕ) (hx : 1 ≤ x) : x - 1 + L = x + L - 1 := by omega
private lemma nat_arith_d_c4v9m (x L : ℕ) (hx : 1 ≤ x) : x - 1 + 2 * L = x + 2 * L - 1 := by omega
private lemma nat_arith_e_c4v9m (x L : ℕ) (hx : 1 ≤ x) : x + 2 * L - 1 - (x + L - 1) = L := by omega
private lemma nat_arith_f_c4v9m (x L : ℕ) (hx : 1 ≤ x) : x + L - 1 + 1 = x + L := by omega

private lemma weighted_chunk_le_c4v9m {q K L j : ℕ} (hq : 0 < q) (hK : 0 < K)
    (hL : 0 < L) (hj : 1 ≤ j) (χ : DirichletCharacter ℂ q) :
    ‖∑ i ∈ Finset.range (2 * L),
        (((LeanLab.BHP1997.DecompC165d.BlockDiagnostic479.blockSign L (2 * L * j + i) *
          (∑ d ∈ Finset.Icc 1 K,
            if d ∣ (2 * L * j + i) then (1 : ℝ) else 0) : ℝ) : ℂ) *
            χ (((2 * L * j + i : ℕ) : ZMod q)))‖ ≤ 4 * (K : ℝ) * (q : ℝ) := by
  have hbs1 : ∀ i ∈ Finset.range L,
      LeanLab.BHP1997.DecompC165d.BlockDiagnostic479.blockSign L (2 * L * j + i) = 1 := by
    intro i hi
    have hilt : i < L := Finset.mem_range.mp hi
    simp only [LeanLab.BHP1997.DecompC165d.BlockDiagnostic479.blockSign]
    have hdiv : (2 * L * j + i) / L = 2 * j := by
      refine Nat.div_eq_of_lt_le (k := 2 * j) (n := L) (m := 2 * L * j + i) ?_ ?_
      · have h : (2 * j) * L = 2 * L * j := by ring
        rw [h]; omega
      · have h : (2 * j + 1) * L = 2 * L * j + L := by ring
        rw [h]; omega
    rw [hdiv]
    have : ((-1 : ℝ)) ^ (2 * j) = 1 := by
      rw [pow_mul]; norm_num
    exact this
  have hbs2 : ∀ i ∈ Finset.range L,
      LeanLab.BHP1997.DecompC165d.BlockDiagnostic479.blockSign L (2 * L * j + L + i) = -1 := by
    intro i hi
    have hilt : i < L := Finset.mem_range.mp hi
    simp only [LeanLab.BHP1997.DecompC165d.BlockDiagnostic479.blockSign]
    have hdiv : (2 * L * j + L + i) / L = 2 * j + 1 := by
      refine Nat.div_eq_of_lt_le (k := 2 * j + 1) (n := L) (m := 2 * L * j + L + i) ?_ ?_
      · have h : (2 * j + 1) * L = 2 * L * j + L := by ring
        rw [h]; omega
      · have h : (2 * j + 2) * L = 2 * L * j + L + L := by ring
        rw [h]; omega
    rw [hdiv]
    have : ((-1 : ℝ)) ^ (2 * j + 1) = -1 := by
      rw [pow_add, pow_mul]; norm_num
    exact this
  have hsplit : (∑ i ∈ Finset.range (2 * L),
        (((LeanLab.BHP1997.DecompC165d.BlockDiagnostic479.blockSign L (2 * L * j + i) *
          (∑ d ∈ Finset.Icc 1 K,
            if d ∣ (2 * L * j + i) then (1 : ℝ) else 0) : ℝ) : ℂ) *
            χ (((2 * L * j + i : ℕ) : ZMod q)))) =
      (∑ i ∈ Finset.range L,
        ((((∑ d ∈ Finset.Icc 1 K,
            if d ∣ (2 * L * j + i) then (1 : ℝ) else 0) : ℝ) : ℂ) *
            χ (((2 * L * j + i : ℕ) : ZMod q)))) -
      (∑ i ∈ Finset.range L,
        ((((∑ d ∈ Finset.Icc 1 K,
            if d ∣ (2 * L * j + L + i) then (1 : ℝ) else 0) : ℝ) : ℂ) *
            χ (((2 * L * j + L + i : ℕ) : ZMod q)))) := by
    have h1 : 2 * L = L + L := by ring
    rw [h1, Finset.sum_range_add, sub_eq_add_neg, ← Finset.sum_neg_distrib]
    congr 1
    · apply Finset.sum_congr rfl
      intro i hi
      rw [← h1]
      rw [hbs1 i hi]
      simp
    · apply Finset.sum_congr rfl
      intro i hi
      rw [← h1]
      have hbs2i := hbs2 i hi
      have heq : 2 * L * j + (L + i) = 2 * L * j + L + i := by ring
      rw [heq, hbs2i]
      simp
  rw [hsplit]
  have hI1 : (∑ i ∈ Finset.range L,
        ((((∑ d ∈ Finset.Icc 1 K,
            if d ∣ (2 * L * j + i) then (1 : ℝ) else 0) : ℝ) : ℂ) *
            χ (((2 * L * j + i : ℕ) : ZMod q)))) =
      ∑ m ∈ Finset.Ioc (2 * L * j - 1) (2 * L * j + L - 1),
        (((∑ d ∈ Finset.Icc 1 K, if d ∣ m then (1 : ℝ) else 0) : ℝ) : ℂ) *
          χ (m : ZMod q) := by
    have hx : 1 ≤ 2 * L * j := by nlinarith [hL, hj]
    have ha := nat_arith_a_c4v9m (2 * L * j) hx
    have hb := nat_arith_b_c4v9m (2 * L * j) L hx
    have hsum := sum_Ioc_eq_range_shift_c4v9m
      (fun m : ℕ => (((∑ d ∈ Finset.Icc 1 K, if d ∣ m then (1 : ℝ) else 0) : ℝ) : ℂ) *
        χ (m : ZMod q)) (2 * L * j - 1) (2 * L * j + L - 1)
    rw [hsum]
    rw [hb]
    apply Finset.sum_congr rfl
    intro i hi
    have heq : 2 * L * j - 1 + 1 + i = 2 * L * j + i := by rw [ha]
    exact congrArg (fun m : ℕ =>
      (((∑ d ∈ Finset.Icc 1 K, if d ∣ m then (1 : ℝ) else 0) : ℝ) : ℂ) *
        χ (m : ZMod q)) heq.symm
  have hI2 : (∑ i ∈ Finset.range L,
        ((((∑ d ∈ Finset.Icc 1 K,
            if d ∣ (2 * L * j + L + i) then (1 : ℝ) else 0) : ℝ) : ℂ) *
            χ (((2 * L * j + L + i : ℕ) : ZMod q)))) =
      ∑ m ∈ Finset.Ioc (2 * L * j + L - 1) (2 * L * j + 2 * L - 1),
        (((∑ d ∈ Finset.Icc 1 K, if d ∣ m then (1 : ℝ) else 0) : ℝ) : ℂ) *
          χ (m : ZMod q) := by
    have hsum := sum_Ioc_eq_range_shift_c4v9m
      (fun m : ℕ => (((∑ d ∈ Finset.Icc 1 K, if d ∣ m then (1 : ℝ) else 0) : ℝ) : ℂ) *
        χ (m : ZMod q)) (2 * L * j + L - 1) (2 * L * j + 2 * L - 1)
    rw [hsum]
    have hx : 1 ≤ 2 * L * j := by nlinarith [hL, hj]
    have hb' := nat_arith_e_c4v9m (2 * L * j) L hx
    rw [hb']
    apply Finset.sum_congr rfl
    intro i hi
    have hf := nat_arith_f_c4v9m (2 * L * j) L hx
    have heq : 2 * L * j + L - 1 + 1 + i = 2 * L * j + L + i := by rw [hf]
    exact congrArg (fun m : ℕ =>
      (((∑ d ∈ Finset.Icc 1 K, if d ∣ m then (1 : ℝ) else 0) : ℝ) : ℂ) *
        χ (m : ZMod q)) heq.symm
  rw [hI1, hI2, sum_weighted_Ioc_eq_c4v9m K (2 * L * j - 1) (2 * L * j + L - 1) χ,
    sum_weighted_Ioc_eq_c4v9m K (2 * L * j + L - 1) (2 * L * j + 2 * L - 1) χ]
  calc
    ‖(∑ d ∈ Finset.Icc 1 K,
          ∑ m ∈ (Finset.Ioc (2 * L * j - 1) (2 * L * j + L - 1)).filter (fun m => d ∣ m),
            χ (m : ZMod q)) -
        (∑ d ∈ Finset.Icc 1 K,
          ∑ m ∈ (Finset.Ioc (2 * L * j + L - 1) (2 * L * j + 2 * L - 1)).filter
            (fun m => d ∣ m), χ (m : ZMod q))‖
        = ‖∑ d ∈ Finset.Icc 1 K,
            ((∑ m ∈ (Finset.Ioc (2 * L * j - 1) (2 * L * j + L - 1)).filter
                (fun m => d ∣ m), χ (m : ZMod q)) -
             (∑ m ∈ (Finset.Ioc (2 * L * j + L - 1) (2 * L * j + 2 * L - 1)).filter
                (fun m => d ∣ m), χ (m : ZMod q)))‖ := by
          rw [← Finset.sum_sub_distrib]
    _ ≤ ∑ d ∈ Finset.Icc 1 K,
          ‖(∑ m ∈ (Finset.Ioc (2 * L * j - 1) (2 * L * j + L - 1)).filter
              (fun m => d ∣ m), χ (m : ZMod q)) -
           (∑ m ∈ (Finset.Ioc (2 * L * j + L - 1) (2 * L * j + 2 * L - 1)).filter
              (fun m => d ∣ m), χ (m : ZMod q))‖ := norm_sum_le _ _
    _ ≤ ∑ _d ∈ Finset.Icc 1 K, (2 * (q : ℝ) + 2) := by
        apply Finset.sum_le_sum
        intro d hd
        by_cases hdpos : 0 < d
        · have h := multi_sum_diff_le_c4v9m (q := q) (d := d) (A := 2 * L * j - 1) (L := L)
            hdpos hq χ
          have hx : 1 ≤ 2 * L * j := by nlinarith [hL, hj]
          have hL2 := nat_arith_c_c4v9m (2 * L * j) L hx
          have hL3 := nat_arith_d_c4v9m (2 * L * j) L hx
          rw [hL2, hL3] at h
          exact h
        · have hd0 : d = 0 := by omega
          subst d
          simp only [Finset.mem_Icc] at hd
          omega
    _ = (K : ℝ) * (2 * (q : ℝ) + 2) := by
        simp only [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
        push_cast
        ring
    _ ≤ 4 * (K : ℝ) * (q : ℝ) := by
        have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
        have hK0 : (0 : ℝ) ≤ K := Nat.cast_nonneg K
        nlinarith

private lemma sum_range_blocks_c4v9m (f : ℕ → ℂ) (L B : ℕ) :
    (∑ m ∈ Finset.range (2 * L * B), f m) =
      ∑ j ∈ Finset.range B, ∑ i ∈ Finset.range (2 * L), f (2 * L * j + i) := by
  induction B with
  | zero => simp
  | succ B ih =>
      have h : 2 * L * (B + 1) = 2 * L * B + 2 * L := by ring
      rw [h, Finset.sum_range_add, ih, Finset.sum_range_succ]

private lemma weighted_term_norm_le_c4v9m {q K L : ℕ} (χ : DirichletCharacter ℂ q) (m : ℕ) :
    ‖(((LeanLab.BHP1997.DecompC165d.BlockDiagnostic479.blockSign L m *
        (∑ d ∈ Finset.Icc 1 K, if d ∣ m then (1 : ℝ) else 0) : ℝ) : ℂ) *
          χ ((m : ℕ) : ZMod q))‖ ≤ (K : ℝ) := by
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  have hbs := LeanLab.BHP1997.DecompC165d.BlockDiagnostic479.blockSign_abs L m
  have hw0 : 0 ≤ (∑ d ∈ Finset.Icc 1 K, if d ∣ m then (1 : ℝ) else 0) := weight_nonneg_c4v9m K m
  have hwK : (∑ d ∈ Finset.Icc 1 K, if d ∣ m then (1 : ℝ) else 0) ≤ (K : ℝ) := weight_le_K_c4v9m K m
  have hχ : ‖χ ((m : ℕ) : ZMod q)‖ ≤ 1 := χ.norm_le_one _
  rw [abs_mul, hbs, one_mul, abs_of_nonneg hw0]
  nlinarith [hw0, hwK, hχ, norm_nonneg (χ ((m : ℕ) : ZMod q))]

private lemma weighted_range_prefix_bound_c4v9m {q K L N : ℕ}
    (hq : 0 < q) (hK : 0 < K) (hL : 0 < L)
    (χ : DirichletCharacter ℂ q) :
    ‖∑ m ∈ Finset.range N,
        (((LeanLab.BHP1997.DecompC165d.BlockDiagnostic479.blockSign L m *
          (∑ d ∈ Finset.Icc 1 K, if d ∣ m then (1 : ℝ) else 0) : ℝ) : ℂ) *
            χ ((m : ℕ) : ZMod q))‖ ≤
      4 * (K : ℝ) * (q : ℝ) * (((N : ℝ) / (2 * (L : ℝ))) + 1) +
        4 * (L : ℝ) * (K : ℝ) := by
  let f : ℕ → ℂ := fun m =>
    (((LeanLab.BHP1997.DecompC165d.BlockDiagnostic479.blockSign L m *
      (∑ d ∈ Finset.Icc 1 K, if d ∣ m then (1 : ℝ) else 0) : ℝ) : ℂ) *
        χ ((m : ℕ) : ZMod q))
  change ‖∑ m ∈ Finset.range N, f m‖ ≤ _
  let B := N / (2 * L)
  let R := N % (2 * L)
  have hNR : 2 * L * B + R = N := by
    dsimp [B, R]
    exact Nat.div_add_mod N (2 * L)
  have hdecomp : (∑ m ∈ Finset.range N, f m) =
      (∑ m ∈ Finset.range (2 * L * B), f m) +
        ∑ i ∈ Finset.range R, f (2 * L * B + i) := by
    rw [← hNR, Finset.sum_range_add]
  rw [hdecomp]
  have htail : ‖∑ i ∈ Finset.range R, f (2 * L * B + i)‖ ≤ 2 * (L : ℝ) * (K : ℝ) := by
    calc
      ‖∑ i ∈ Finset.range R, f (2 * L * B + i)‖
          ≤ ∑ i ∈ Finset.range R, ‖f (2 * L * B + i)‖ := norm_sum_le _ _
      _ ≤ ∑ _i ∈ Finset.range R, (K : ℝ) := by
          apply Finset.sum_le_sum
          intro i hi
          dsimp [f]
          exact weighted_term_norm_le_c4v9m χ (2 * L * B + i)
      _ = (R : ℝ) * (K : ℝ) := by simp
      _ ≤ 2 * (L : ℝ) * (K : ℝ) := by
          have hRlt : (R : ℝ) < 2 * (L : ℝ) := by
            dsimp [R]
            exact_mod_cast Nat.mod_lt N (by positivity : 0 < 2 * L)
          have hK0 : (0 : ℝ) ≤ K := Nat.cast_nonneg K
          nlinarith
  have hchunks : ‖∑ m ∈ Finset.range (2 * L * B), f m‖ ≤
      4 * (K : ℝ) * (q : ℝ) * (B : ℝ) + 2 * (L : ℝ) * (K : ℝ) := by
    rw [sum_range_blocks_c4v9m f L B]
    by_cases hB : B = 0
    · rw [hB]
      simp only [Finset.range_zero, Finset.sum_empty, norm_zero, Nat.cast_zero, mul_zero,
        zero_add]
      positivity
    · have hBpos : 1 ≤ B := Nat.one_le_iff_ne_zero.mpr hB
      have hsplitB : (∑ j ∈ Finset.range B, ∑ i ∈ Finset.range (2 * L), f (2 * L * j + i)) =
          (∑ i ∈ Finset.range (2 * L), f i) +
            ∑ j ∈ Finset.range (B - 1),
              ∑ i ∈ Finset.range (2 * L), f (2 * L * (j + 1) + i) := by
        have hEq : B = (B - 1) + 1 := by omega
        conv_lhs => rw [hEq]
        rw [Finset.sum_range_succ', add_comm]
        congr 1
        apply Finset.sum_congr rfl
        intro i hi
        simp
      rw [hsplitB]
      have hzero : ‖∑ i ∈ Finset.range (2 * L), f i‖ ≤ 2 * (L : ℝ) * (K : ℝ) := by
        calc
          ‖∑ i ∈ Finset.range (2 * L), f i‖
              ≤ ∑ i ∈ Finset.range (2 * L), ‖f i‖ := norm_sum_le _ _
          _ ≤ ∑ _i ∈ Finset.range (2 * L), (K : ℝ) := by
              apply Finset.sum_le_sum
              intro i hi
              dsimp [f]
              exact weighted_term_norm_le_c4v9m χ i
          _ = ((2 * L : ℕ) : ℝ) * (K : ℝ) := by simp
          _ = 2 * (L : ℝ) * (K : ℝ) := by push_cast; ring
      have hrest : ‖∑ j ∈ Finset.range (B - 1),
            ∑ i ∈ Finset.range (2 * L), f (2 * L * (j + 1) + i)‖ ≤
          ((B - 1 : ℕ) : ℝ) * (4 * (K : ℝ) * (q : ℝ)) := by
        calc
          ‖∑ j ∈ Finset.range (B - 1),
              ∑ i ∈ Finset.range (2 * L), f (2 * L * (j + 1) + i)‖
              ≤ ∑ j ∈ Finset.range (B - 1),
                  ‖∑ i ∈ Finset.range (2 * L), f (2 * L * (j + 1) + i)‖ :=
                norm_sum_le _ _
          _ ≤ ∑ _j ∈ Finset.range (B - 1), (4 * (K : ℝ) * (q : ℝ)) := by
              apply Finset.sum_le_sum
              intro j hj
              have hchunk := weighted_chunk_le_c4v9m (q := q) (K := K) (L := L) (j := j + 1)
                hq hK hL (by omega) χ
              have heq : 2 * L * (j + 1) + 0 = 2 * L * (j + 1) := by omega
              simpa [f, heq] using hchunk
          _ = ((B - 1 : ℕ) : ℝ) * (4 * (K : ℝ) * (q : ℝ)) := by simp
      have hBcast : (B : ℝ) = ((B - 1 : ℕ) : ℝ) + 1 := by
        have hEq : B = (B - 1) + 1 := by omega
        rw [hEq]
        push_cast
        ring
      calc
        ‖(∑ i ∈ Finset.range (2 * L), f i) +
            ∑ j ∈ Finset.range (B - 1),
              ∑ i ∈ Finset.range (2 * L), f (2 * L * (j + 1) + i)‖
            ≤ ‖∑ i ∈ Finset.range (2 * L), f i‖ +
                ‖∑ j ∈ Finset.range (B - 1),
                  ∑ i ∈ Finset.range (2 * L), f (2 * L * (j + 1) + i)‖ :=
              norm_add_le _ _
        _ ≤ 2 * (L : ℝ) * (K : ℝ) + ((B - 1 : ℕ) : ℝ) * (4 * (K : ℝ) * (q : ℝ)) :=
              add_le_add hzero hrest
        _ ≤ 4 * (K : ℝ) * (q : ℝ) * (B : ℝ) + 2 * (L : ℝ) * (K : ℝ) := by
              rw [hBcast]
              have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
              have hK0 : (0 : ℝ) ≤ K := Nat.cast_nonneg K
              have hB1 : (0 : ℝ) ≤ ((B - 1 : ℕ) : ℝ) := Nat.cast_nonneg _
              nlinarith
  calc
    ‖(∑ m ∈ Finset.range (2 * L * B), f m) +
        ∑ i ∈ Finset.range R, f (2 * L * B + i)‖
        ≤ ‖∑ m ∈ Finset.range (2 * L * B), f m‖ +
            ‖∑ i ∈ Finset.range R, f (2 * L * B + i)‖ := norm_add_le _ _
    _ ≤ (4 * (K : ℝ) * (q : ℝ) * (B : ℝ) + 2 * (L : ℝ) * (K : ℝ)) +
          2 * (L : ℝ) * (K : ℝ) := add_le_add hchunks htail
    _ = 4 * (K : ℝ) * (q : ℝ) * (B : ℝ) + 4 * (L : ℝ) * (K : ℝ) := by ring
    _ ≤ 4 * (K : ℝ) * (q : ℝ) * (((N : ℝ) / (2 * (L : ℝ))) + 1) +
          4 * (L : ℝ) * (K : ℝ) := by
        have hBle : (B : ℝ) ≤ (N : ℝ) / (2 * (L : ℝ)) + 1 := by
          dsimp [B]
          have h1 : ((N / (2 * L) : ℕ) : ℝ) ≤ (N : ℝ) / ((2 * L : ℕ) : ℝ) :=
            Nat.cast_div_le
          have h2 : ((2 * L : ℕ) : ℝ) = 2 * (L : ℝ) := by push_cast; ring
          rw [h2] at h1
          linarith
        have hfac : 0 ≤ 4 * (K : ℝ) * (q : ℝ) := by positivity
        nlinarith


private lemma harmonic_eq_sum_Icc_real_c4v9m (n : ℕ) :
    (∑ d ∈ Finset.Icc 1 n, (1 : ℝ) / (d : ℝ)) = (harmonic n : ℝ) := by
  rw [harmonic_eq_sum_Icc]
  push_cast
  apply Finset.sum_congr rfl
  intro i hi
  simp [one_div]

private lemma harmonic_odd_ge_c4v9m {K : ℕ} (hK : 16 ≤ K) (hlogK : 4 ≤ Real.log (K : ℝ)) :
    Real.log (K : ℝ) / 4 ≤
      ∑ d ∈ (Finset.Icc 1 K).filter Odd, (1 : ℝ) / (d : ℝ) := by
  have hsplit : (∑ d ∈ Finset.Icc 1 K, (1 : ℝ) / (d : ℝ)) =
      (∑ d ∈ (Finset.Icc 1 K).filter Odd, (1 : ℝ) / (d : ℝ)) +
      (∑ d ∈ (Finset.Icc 1 K).filter (fun d => ¬ Odd d), (1 : ℝ) / (d : ℝ)) :=
    (Finset.sum_filter_add_sum_filter_not (s := Finset.Icc 1 K) (p := fun d => Odd d)
      (f := fun d => (1 : ℝ) / (d : ℝ))).symm
  have hEven : (∑ d ∈ (Finset.Icc 1 K).filter (fun d => ¬ Odd d), (1 : ℝ) / (d : ℝ))
      = (1 / 2 : ℝ) * (∑ e ∈ Finset.Icc 1 (K / 2), (1 : ℝ) / (e : ℝ)) := by
    have hset : (Finset.Icc 1 K).filter (fun d => ¬ Odd d) =
        (Finset.Icc 1 (K / 2)).image (fun e => 2 * e) := by
      ext d
      simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image]
      constructor
      · rintro ⟨⟨h1, hKd⟩, hodd⟩
        have hev : Even d := Nat.not_odd_iff_even.mp hodd
        obtain ⟨e, he⟩ := hev
        refine ⟨e, ⟨?_, ?_⟩, ?_⟩
        · omega
        · rw [Nat.le_div_iff_mul_le (by norm_num : 0 < 2)]
          nlinarith
        · rw [he]
          ring
      · rintro ⟨e, ⟨he1, heK⟩, rfl⟩
        constructor
        · constructor
          · nlinarith
          · rw [Nat.le_div_iff_mul_le (by norm_num : 0 < 2)] at heK
            nlinarith
        · rw [Nat.not_odd_iff_even]
          exact ⟨e, by ring⟩
    rw [hset, Finset.sum_image]
    · rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro e he
      have hepos : (0 : ℝ) < (e : ℝ) := by
        have := (Finset.mem_Icc.mp he).1
        exact_mod_cast (by omega : 0 < e)
      field_simp
      push_cast
      ring
    · intro a _ b _ hab
      simp only at hab
      omega
  have hH1 : Real.log ((K : ℝ) + 1) ≤ ∑ d ∈ Finset.Icc 1 K, (1 : ℝ) / (d : ℝ) := by
    rw [harmonic_eq_sum_Icc_real_c4v9m]
    simpa using log_add_one_le_harmonic K
  have hH2 : (∑ e ∈ Finset.Icc 1 (K / 2), (1 : ℝ) / (e : ℝ)) ≤ 1 + Real.log (K : ℝ) := by
    rw [harmonic_eq_sum_Icc_real_c4v9m]
    have h := harmonic_le_one_add_log (K / 2)
    have hlog : Real.log ((K / 2 : ℕ) : ℝ) ≤ Real.log (K : ℝ) := by
      apply Real.log_le_log
      · have hK16 : 16 ≤ K := hK
        have hpos : 0 < K / 2 := by omega
        exact_mod_cast hpos
      · exact_mod_cast Nat.div_le_self K 2
    have h' : (harmonic (K / 2) : ℝ) ≤ 1 + Real.log ((K / 2 : ℕ) : ℝ) := by
      simpa using h
    linarith
  have hKpos : (1 : ℝ) ≤ K := by
    have hK16 : 16 ≤ K := hK
    exact_mod_cast (by omega : 1 ≤ K)
  have hHle : Real.log (K : ℝ) ≤ Real.log ((K : ℝ) + 1) :=
    Real.log_le_log (by linarith) (by linarith)
  have hodd : (∑ d ∈ (Finset.Icc 1 K).filter Odd, (1 : ℝ) / (d : ℝ)) =
      (∑ d ∈ Finset.Icc 1 K, (1 : ℝ) / (d : ℝ)) -
        (∑ d ∈ (Finset.Icc 1 K).filter (fun d => ¬ Odd d), (1 : ℝ) / (d : ℝ)) := by
    linarith
  rw [hodd, hEven]
  have hevenle : (1 / 2 : ℝ) * (∑ e ∈ Finset.Icc 1 (K / 2), (1 : ℝ) / (e : ℝ)) ≤
      (1 / 2 : ℝ) * (1 + Real.log (K : ℝ)) := by
    nlinarith
  linarith

private lemma odd_multiples_Ioc_card_c4v9m {d A B : ℕ} (hOdd : Odd d) (hd : 0 < d) :
    (((Finset.Ioc A B).filter (fun m => Odd m ∧ d ∣ m)).card : ℝ) =
      (((Finset.Ioc (A / d) (B / d)).filter Odd).card : ℝ) := by
  norm_cast
  symm
  apply Finset.card_bij (fun t _ => d * t)
  · intro t ht
    simp only [Finset.mem_filter, Finset.mem_Ioc] at ht ⊢
    obtain ⟨⟨hA, hB⟩, hOddt⟩ := ht
    refine ⟨⟨?_, ?_⟩, ?_, ⟨t, rfl⟩⟩
    · rw [Nat.div_lt_iff_lt_mul hd] at hA
      simpa [Nat.mul_comm] using hA
    · rw [Nat.le_div_iff_mul_le hd] at hB
      simpa [Nat.mul_comm] using hB
    · exact Odd.mul hOdd hOddt
  · intro t1 _ t2 _ heq
    exact Nat.eq_of_mul_eq_mul_left hd heq
  · intro m hm
    simp only [Finset.mem_filter, Finset.mem_Ioc] at hm
    obtain ⟨⟨hA, hB⟩, hOm, ⟨t, rfl⟩⟩ := hm
    refine ⟨t, ?_, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_Ioc]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · rw [Nat.div_lt_iff_lt_mul hd]
      simpa [Nat.mul_comm] using hA
    · rw [Nat.le_div_iff_mul_le hd]
      simpa [Nat.mul_comm] using hB
    · exact Nat.Odd.of_mul_right hOm

private lemma div_sub_div_gt_c4v9m (B A d : ℕ) (hd : 0 < d) (hAB : A ≤ B) :
    ((B - A : ℕ) : ℝ) / (d : ℝ) - 1 < ((B / d - A / d : ℕ) : ℝ) := by
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hBeq := Nat.div_add_mod B d
  have hAeq := Nat.div_add_mod A d
  have hBmod := Nat.mod_lt B hd
  have hAmod := Nat.mod_lt A hd
  have hBR : (B : ℝ) = (d : ℝ) * ((B / d : ℕ) : ℝ) + ((B % d : ℕ) : ℝ) := by
    exact_mod_cast hBeq.symm
  have hAR : (A : ℝ) = (d : ℝ) * ((A / d : ℕ) : ℝ) + ((A % d : ℕ) : ℝ) := by
    exact_mod_cast hAeq.symm
  have hBge : (B : ℝ) - (d : ℝ) + 1 ≤ (d : ℝ) * ((B / d : ℕ) : ℝ) := by
    have hm : ((B % d : ℕ) : ℝ) ≤ (d : ℝ) - 1 := by
      have hle : B % d ≤ d - 1 := Nat.le_sub_one_of_lt hBmod
      have hcast : ((B % d : ℕ) : ℝ) ≤ ((d - 1 : ℕ) : ℝ) := by exact_mod_cast hle
      rw [Nat.cast_sub hd] at hcast
      simpa using hcast
    linarith
  have hAle : (d : ℝ) * ((A / d : ℕ) : ℝ) ≤ (A : ℝ) := by
    have hAr : 0 ≤ ((A % d : ℕ) : ℝ) := Nat.cast_nonneg _
    linarith
  have hsubcast : ((B / d - A / d : ℕ) : ℝ) =
      ((B / d : ℕ) : ℝ) - ((A / d : ℕ) : ℝ) := by
    rw [Nat.cast_sub (Nat.div_le_div_right hAB)]
  rw [hsubcast]
  have hBA : ((B - A : ℕ) : ℝ) = (B : ℝ) - (A : ℝ) := by
    rw [Nat.cast_sub hAB]
  have ht : (B : ℝ) - (A : ℝ) <
      ((((B / d : ℕ) : ℝ) - ((A / d : ℕ) : ℝ)) + 1) * (d : ℝ) := by
    nlinarith
  have hdiv := (div_lt_iff₀ hdR).mpr ht
  rw [← hBA] at hdiv
  linarith

private lemma odd_weight_Ioc_ge_c4v9m {A B K : ℕ} (hK16 : 16 ≤ K) (hAB : A ≤ B)
    (hlogK : 4 ≤ Real.log (K : ℝ)) :
    ((B - A : ℕ) : ℝ) / 8 * Real.log (K : ℝ) - (K : ℝ) ≤
      ∑ m ∈ (Finset.Ioc A B).filter Odd,
        (∑ d ∈ Finset.Icc 1 K, if d ∣ m then (1 : ℝ) else 0) := by
  have hswap : (∑ m ∈ (Finset.Ioc A B).filter Odd,
        (∑ d ∈ Finset.Icc 1 K, if d ∣ m then (1 : ℝ) else 0)) =
      ∑ d ∈ Finset.Icc 1 K,
        (((Finset.Ioc A B).filter (fun m => Odd m ∧ d ∣ m)).card : ℝ) := by
    calc
      _ = ∑ m ∈ (Finset.Ioc A B).filter Odd,
            ∑ d ∈ Finset.Icc 1 K, if d ∣ m then (1 : ℝ) else 0 := rfl
      _ = ∑ d ∈ Finset.Icc 1 K,
            ∑ m ∈ (Finset.Ioc A B).filter Odd, if d ∣ m then (1 : ℝ) else 0 := by
          rw [Finset.sum_comm]
      _ = ∑ d ∈ Finset.Icc 1 K,
            (((Finset.Ioc A B).filter (fun m => Odd m ∧ d ∣ m)).card : ℝ) := by
          apply Finset.sum_congr rfl
          intro d hd
          have hfilt : ((Finset.Ioc A B).filter Odd).filter (fun m => d ∣ m) =
              (Finset.Ioc A B).filter (fun m => Odd m ∧ d ∣ m) := by
            ext m
            simp only [Finset.mem_filter]
            tauto
          rw [← Finset.sum_filter, hfilt]
          simp
  rw [hswap]
  have hterm : ∀ d ∈ Finset.Icc 1 K,
      (if Odd d then ((B - A : ℕ) : ℝ) / (2 * (d : ℝ)) - 1 else 0) ≤
        (((Finset.Ioc A B).filter (fun m => Odd m ∧ d ∣ m)).card : ℝ) := by
    intro d hd
    by_cases hOdd : Odd d
    · rw [if_pos hOdd]
      have hdpos : 0 < d := by
        have := (Finset.mem_Icc.mp hd).1
        omega
      rw [odd_multiples_Ioc_card_c4v9m hOdd hdpos]
      have hM := card_odd_Ioc_ge_c4v9m (A / d) (B / d - A / d)
      have hadiv : A / d ≤ B / d := Nat.div_le_div_right hAB
      have hlen : A / d + (B / d - A / d) = B / d := Nat.add_sub_cancel' hadiv
      rw [hlen] at hM
      have hgt := div_sub_div_gt_c4v9m B A d hdpos hAB
      have hstep : ((B - A : ℕ) : ℝ) / (2 * (d : ℝ)) - 1 ≤
          ((B / d - A / d : ℕ) : ℝ) / 2 - 1 / 2 := by
        have hdR : (0 : ℝ) < d := by exact_mod_cast hdpos
        have heq : ((B - A : ℕ) : ℝ) / (2 * (d : ℝ)) =
            (((B - A : ℕ) : ℝ) / (d : ℝ)) / 2 := by
          field_simp
        rw [heq]
        linarith
      linarith
    · rw [if_neg hOdd]
      positivity
  have hsum_le := Finset.sum_le_sum hterm
  have hsum_if : (∑ d ∈ Finset.Icc 1 K,
      (if Odd d then ((B - A : ℕ) : ℝ) / (2 * (d : ℝ)) - 1 else 0)) =
      ((B - A : ℕ) : ℝ) / 2 *
          (∑ d ∈ (Finset.Icc 1 K).filter Odd, (1 : ℝ) / (d : ℝ)) -
        (((Finset.Icc 1 K).filter Odd).card : ℝ) := by
    rw [← Finset.sum_filter]
    rw [Finset.sum_sub_distrib]
    congr 1
    · rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro d hd
      have hdpos : (0 : ℝ) < (d : ℝ) := by
        have h1 := (Finset.mem_filter.mp hd).1
        have := (Finset.mem_Icc.mp h1).1
        exact_mod_cast (by omega : 0 < d)
      field_simp
    · simp [Finset.sum_const, nsmul_eq_mul]
  have hK16 : 16 ≤ K := hK16
  have hharm := harmonic_odd_ge_c4v9m hK16 hlogK
  have hcardle : (((Finset.Icc 1 K).filter Odd).card : ℝ) ≤ (K : ℝ) := by
    have h := Finset.card_le_card (Finset.filter_subset (fun d => Odd d) (Finset.Icc 1 K))
    have hcardIcc : (Finset.Icc 1 K).card = K := by
      rw [Nat.card_Icc]
      omega
    rw [hcardIcc] at h
    exact_mod_cast h
  have hA0 : 0 ≤ ((B - A : ℕ) : ℝ) / 2 := by positivity
  have hmul := mul_le_mul_of_nonneg_left hharm hA0
  calc
    ((B - A : ℕ) : ℝ) / 8 * Real.log (K : ℝ) - (K : ℝ)
        = ((B - A : ℕ) : ℝ) / 2 * (Real.log (K : ℝ) / 4) - (K : ℝ) := by ring
    _ ≤ ((B - A : ℕ) : ℝ) / 2 *
          (∑ d ∈ (Finset.Icc 1 K).filter Odd, (1 : ℝ) / (d : ℝ)) - (K : ℝ) := by
        linarith
    _ ≤ ((B - A : ℕ) : ℝ) / 2 *
          (∑ d ∈ (Finset.Icc 1 K).filter Odd, (1 : ℝ) / (d : ℝ)) -
          (((Finset.Icc 1 K).filter Odd).card : ℝ) := by linarith
    _ = (∑ d ∈ Finset.Icc 1 K,
          (if Odd d then ((B - A : ℕ) : ℝ) / (2 * (d : ℝ)) - 1 else 0)) := by
        rw [hsum_if]
    _ ≤ _ := hsum_le


private lemma safe_block_weighted_lower_c4v9m {Y Q : ℝ} {L K j : ℕ}
    (hY : 0 < Y) (hL : 0 < L) (hQ : 8 ≤ Q)
    (hQL : 8 * Q ≤ (L : ℝ)) (hLY : 16 * (L : ℝ) ≤ Y)
    (hK16 : 16 ≤ K) (hlogK : 4 ≤ Real.log (K : ℝ)) (hKQ : (K : ℝ) ≤ Q / 32)
    (hjlo : Y ≤ (j : ℝ) * L)
    (hjhi : (j : ℝ) * L + (L : ℝ) / 2 ≤ 3 * Y / 2)
    {y : ℝ} (hy : y ∈ Set.Icc ((j : ℝ) * L + 1) ((j : ℝ) * L + (L : ℝ) / 2)) :
    Q / 32 * Real.log (K : ℝ) ≤
      ‖∑ m ∈ (Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊).filter
          (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + y * (Q / Y) ∧ Odd m),
        (((LeanLab.BHP1997.DecompC165d.BlockDiagnostic479.blockSign L m *
          (∑ d ∈ Finset.Icc 1 K, if d ∣ m then (1 : ℝ) else 0) : ℝ) : ℂ))‖ := by
  have hL0 : (0 : ℝ) < L := by exact_mod_cast hL
  have hyY : Y < y := by linarith [hy.1]
  have hy0 : 0 ≤ y := by linarith
  have hz0 : 0 ≤ Q / Y := by positivity
  have hyhi : y ≤ 3 * Y / 2 := hy.2.trans hjhi
  have hlenlo : Q ≤ y * (Q / Y) := by
    rw [← mul_div_assoc, le_div_iff₀ hY]
    nlinarith [mul_le_mul_of_nonneg_right hyY.le (show 0 ≤ Q by linarith)]
  have hlenhi : y * (Q / Y) ≤ 2 * Q := by
    rw [← mul_div_assoc, div_le_iff₀ hY]
    nlinarith [mul_le_mul_of_nonneg_right hyhi (show 0 ≤ Q by linarith)]
  have hu0 : 0 ≤ y + y * (Q / Y) := by positivity
  have huY : y + y * (Q / Y) ≤ 2 * Y := by linarith
  have hblock : y + y * (Q / Y) < ((j + 1 : ℕ) : ℝ) * L := by
    push_cast
    nlinarith [hy.2]
  have hsupport : Finset.Icc ⌈y⌉₊ ⌊y + y * (Q / Y)⌋₊ ⊆
      Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊ := by
    intro m hm
    obtain ⟨hmlo, hmhi⟩ := Finset.mem_Icc.mp hm
    have hym : y ≤ (m : ℝ) := Nat.ceil_le.mp hmlo
    have hmu : (m : ℝ) ≤ y + y * (Q / Y) := (Nat.le_floor_iff hu0).mp hmhi
    refine Finset.mem_Ioc.mpr ⟨?_, ?_⟩
    · exact (Nat.floor_lt hY.le).mpr (hyY.trans_le hym)
    · exact (Nat.le_floor_iff (by positivity : 0 ≤ 2 * Y)).mpr (hmu.trans huY)
  have hypos : 0 < y := by linarith
  have hceil : 1 ≤ ⌈y⌉₊ := Nat.ceil_pos.mpr hypos
  let A : ℕ := ⌈y⌉₊ - 1
  let B : ℕ := ⌊y + y * (Q / Y)⌋₊
  have hW : (Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊).filter
        (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + y * (Q / Y) ∧ Odd m) =
      (Finset.Ioc A B).filter Odd := by
    ext m
    simp only [Finset.mem_filter, Finset.mem_Ioc, A, B]
    constructor
    · rintro ⟨hmS, h1, h2, h3⟩
      have hlo : A < m := by
        have hA : A = ⌈y⌉₊ - 1 := rfl
        have hc : ⌈y⌉₊ ≤ m := Nat.ceil_le.mpr h1
        omega
      have hhi : m ≤ B := by
        exact (Nat.le_floor_iff hu0).mpr h2
      exact ⟨⟨hlo, hhi⟩, h3⟩
    · rintro ⟨⟨hlo, hhi⟩, h3⟩
      have h1 : y ≤ (m : ℝ) := by
        have hA : A = ⌈y⌉₊ - 1 := rfl
        have hc : ⌈y⌉₊ ≤ m := by omega
        exact Nat.ceil_le.mp hc
      have h2 : (m : ℝ) ≤ y + y * (Q / Y) := (Nat.le_floor_iff hu0).mp hhi
      have hmS : m ∈ Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊ := hsupport (by
        refine Finset.mem_Icc.mpr ⟨?_, ?_⟩
        · exact Nat.ceil_le.mpr h1
        · exact (Nat.le_floor_iff hu0).mpr h2)
      have hmY := Finset.mem_Ioc.mp hmS
      exact ⟨hmY, h1, h2, h3⟩
  rw [hW]
  have hbs : ∀ m ∈ (Finset.Ioc A B).filter Odd,
      LeanLab.BHP1997.DecompC165d.BlockDiagnostic479.blockSign L m = (-1 : ℝ) ^ j := by
    intro m hm
    rw [Finset.mem_filter, Finset.mem_Ioc] at hm
    obtain ⟨⟨hAm, hmB⟩, hOddm⟩ := hm
    have h1 : y ≤ (m : ℝ) := by
      have : ⌈y⌉₊ ≤ m := by dsimp [A] at hAm; omega
      exact Nat.ceil_le.mp this
    have h2 : (m : ℝ) ≤ y + y * (Q / Y) := by
      exact (Nat.le_floor_iff hu0).mp hmB
    have hnlo : j * L ≤ m := by
      have : ((j * L : ℕ) : ℝ) ≤ y := by
        push_cast
        linarith [hy.1]
      exact_mod_cast (this.trans h1)
    have hnhi : m < (j + 1) * L := by
      have hup' : y + y * (Q / Y) < ((j : ℝ) + 1) * L := by
        have := hblock
        push_cast at this ⊢
        exact this
      have : (m : ℝ) < ((j + 1 : ℕ) : ℝ) * L := by
        push_cast
        exact lt_of_le_of_lt h2 hup'
      exact_mod_cast this
    simp only [LeanLab.BHP1997.DecompC165d.BlockDiagnostic479.blockSign,
      Nat.div_eq_of_lt_le hnlo hnhi]
  have hsum : (∑ m ∈ (Finset.Ioc A B).filter Odd,
        (((LeanLab.BHP1997.DecompC165d.BlockDiagnostic479.blockSign L m *
          (∑ d ∈ Finset.Icc 1 K, if d ∣ m then (1 : ℝ) else 0) : ℝ) : ℂ))) =
      (((-1 : ℝ) ^ j : ℝ) : ℂ) *
        ∑ m ∈ (Finset.Ioc A B).filter Odd,
          (∑ d ∈ Finset.Icc 1 K, if d ∣ m then (1 : ℝ) else 0) := by
    rw [Complex.ofReal_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro m hm
    rw [hbs m hm]
    push_cast
    ring
  have hnn : 0 ≤ ∑ m ∈ (Finset.Ioc A B).filter Odd,
      (∑ d ∈ Finset.Icc 1 K, if d ∣ m then (1 : ℝ) else 0) :=
    Finset.sum_nonneg (fun m _ => weight_nonneg_c4v9m K m)
  rw [hsum, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_pow, abs_neg, abs_one,
    one_pow, one_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hnn]
  have hAB : A ≤ B := by
    have : ⌈y⌉₊ ≤ B := by
      apply Nat.ceil_le.mpr
      have hgt : y + y * (Q / Y) - 1 < (B : ℝ) := by
        dsimp [B]
        have := Nat.lt_floor_add_one (y + y * (Q / Y))
        linarith
      have hyz1 : 1 ≤ y * (Q / Y) := by linarith
      linarith
    have hA : A = ⌈y⌉₊ - 1 := rfl
    omega
  have hcardW : y * (Q / Y) - 1 ≤ ((B - A : ℕ) : ℝ) := by
    have herr := LeanLab.BHP1997.Task387.window_card_length_error
      (S := Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊) (y := y) (z := Q / Y) hy0 hz0 hsupport
    have hfiltereq : (Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊).filter
        (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + y * (Q / Y)) = Finset.Ioc A B := by
      ext m
      simp only [Finset.mem_filter, Finset.mem_Ioc, A, B]
      constructor
      · rintro ⟨⟨hmYlo, hmYhi⟩, h1, h2⟩
        constructor
        · have hc : ⌈y⌉₊ ≤ m := Nat.ceil_le.mpr h1
          have hA : ⌈y⌉₊ - 1 < m := by omega
          exact hA
        · exact (Nat.le_floor_iff hu0).mpr h2
      · rintro ⟨hlo, hhi⟩
        have hA : ⌈y⌉₊ ≤ m := by
          have hc1 : ⌈y⌉₊ - 1 < m := hlo
          have hc2 := hceil
          omega
        have h1 : y ≤ (m : ℝ) := Nat.ceil_le.mp hA
        have h2 : (m : ℝ) ≤ y + y * (Q / Y) := (Nat.le_floor_iff hu0).mp hhi
        have hmS := hsupport (Finset.mem_Icc.mpr ⟨hA, (Nat.le_floor_iff hu0).mpr h2⟩)
        exact ⟨Finset.mem_Ioc.mp hmS, h1, h2⟩
    have hc := herr
    simp only [LeanLab.BHP1997.Task387.window] at hc
    rw [hfiltereq] at hc
    have hcard_eq : ((Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊).filter
        (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + y * (Q / Y))).card =
        (Finset.Ioc A B).card := by rw [hfiltereq]
    have h := (abs_le.mp hc).1
    have hcardIoc : ((Finset.Ioc A B).card : ℝ) = ((B - A : ℕ) : ℝ) := by
      rw [Nat.card_Ioc]
    rw [← hcardIoc]
    linarith
  have hodd := odd_weight_Ioc_ge_c4v9m (A := A) (B := B) (K := K) hK16 hAB hlogK
  have hBA : Q / 2 ≤ ((B - A : ℕ) : ℝ) := by linarith [hcardW, hlenlo]
  have hKle : (K : ℝ) ≤ Q / 32 := hKQ
  have hlogK4 := hlogK
  have hQpos : 0 < Q := by linarith
  have hbound : Q / 32 * Real.log (K : ℝ) ≤
      ((B - A : ℕ) : ℝ) / 8 * Real.log (K : ℝ) - (K : ℝ) := by
    have h1 : ((B - A : ℕ) : ℝ) / 8 ≥ Q / 16 := by linarith
    have hstep1 : Q / 16 * Real.log (K : ℝ) ≤
        ((B - A : ℕ) : ℝ) / 8 * Real.log (K : ℝ) := by
      exact mul_le_mul_of_nonneg_right h1 (by linarith)
    have hstep2 : (K : ℝ) ≤ Q / 32 * Real.log (K : ℝ) := by
      have : Q / 32 * 4 ≤ Q / 32 * Real.log (K : ℝ) := by
        exact mul_le_mul_of_nonneg_left hlogK4 (by positivity)
      linarith [hKle]
    linarith
  exact le_trans hbound hodd


private lemma safe_block_weighted_lowerZ_c4v9m {Y Z : ℝ} {L K j : ℕ}
    (hY : 0 < Y) (hL : 0 < L) (hZ8 : 8 ≤ Z)
    (hZ3 : 3 * Z < (L : ℝ)) (hLY : 16 * (L : ℝ) ≤ Y)
    (hK16 : 16 ≤ K) (hlogK : 4 ≤ Real.log (K : ℝ)) (hKZ : (K : ℝ) ≤ Z / 32)
    (hjlo : Y ≤ (j : ℝ) * L)
    (hjhi : (j : ℝ) * L + (L : ℝ) / 2 ≤ 3 * Y / 2)
    {y : ℝ} (hy : y ∈ Set.Icc ((j : ℝ) * L + 1) ((j : ℝ) * L + (L : ℝ) / 2)) :
    Z / 32 * Real.log (K : ℝ) ≤
      ‖∑ m ∈ (Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊).filter
          (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + y * (Z / Y) ∧ Odd m),
        (((LeanLab.BHP1997.DecompC165d.BlockDiagnostic479.blockSign L m *
          (∑ d ∈ Finset.Icc 1 K, if d ∣ m then (1 : ℝ) else 0) : ℝ) : ℂ))‖ := by
  have hL0 : (0 : ℝ) < L := by exact_mod_cast hL
  have hyY : Y < y := by linarith [hy.1]
  have hy0 : 0 ≤ y := by linarith
  have hz0 : 0 ≤ Z / Y := by positivity
  have hyhi : y ≤ 3 * Y / 2 := hy.2.trans hjhi
  have hlenlo : Z ≤ y * (Z / Y) := by
    rw [← mul_div_assoc, le_div_iff₀ hY]
    nlinarith [mul_le_mul_of_nonneg_right hyY.le (show 0 ≤ Z by linarith)]
  have hlenhi : y * (Z / Y) ≤ 2 * Z := by
    rw [← mul_div_assoc, div_le_iff₀ hY]
    nlinarith [mul_le_mul_of_nonneg_right hyhi (show 0 ≤ Z by linarith)]
  have hu0 : 0 ≤ y + y * (Z / Y) := by positivity
  have huY : y + y * (Z / Y) ≤ 2 * Y := by
    have hy3 : y ≤ 3 * Y / 2 := hy.2.trans hjhi
    have hyz_le : y * (Z / Y) ≤ 3 * Z / 2 := by
      rw [← mul_div_assoc, div_le_iff₀ hY]
      nlinarith [mul_le_mul_of_nonneg_right hy3 (show 0 ≤ Z by linarith)]
    have hZle : 3 * Z / 2 < (L : ℝ) / 2 := by linarith [hZ3]
    have hLle : (L : ℝ) / 2 ≤ Y / 32 := by linarith [hLY]
    linarith
  have hblock : y + y * (Z / Y) < ((j + 1 : ℕ) : ℝ) * L := by
    have hyz_le : y * (Z / Y) ≤ 3 * Z / 2 := by
      rw [← mul_div_assoc, div_le_iff₀ hY]
      have hy3 : y ≤ 3 * Y / 2 := hy.2.trans hjhi
      nlinarith [mul_le_mul_of_nonneg_right hy3 (show 0 ≤ Z by linarith)]
    push_cast
    nlinarith [hy.2, hyz_le, hZ3]
  have hsupport : Finset.Icc ⌈y⌉₊ ⌊y + y * (Z / Y)⌋₊ ⊆
      Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊ := by
    intro m hm
    obtain ⟨hmlo, hmhi⟩ := Finset.mem_Icc.mp hm
    have hym : y ≤ (m : ℝ) := Nat.ceil_le.mp hmlo
    have hmu : (m : ℝ) ≤ y + y * (Z / Y) := (Nat.le_floor_iff hu0).mp hmhi
    refine Finset.mem_Ioc.mpr ⟨?_, ?_⟩
    · exact (Nat.floor_lt hY.le).mpr (hyY.trans_le hym)
    · exact (Nat.le_floor_iff (by positivity : 0 ≤ 2 * Y)).mpr (hmu.trans huY)
  have hypos : 0 < y := by linarith
  have hceil : 1 ≤ ⌈y⌉₊ := Nat.ceil_pos.mpr hypos
  let A : ℕ := ⌈y⌉₊ - 1
  let B : ℕ := ⌊y + y * (Z / Y)⌋₊
  have hW : (Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊).filter
        (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + y * (Z / Y) ∧ Odd m) =
      (Finset.Ioc A B).filter Odd := by
    ext m
    simp only [Finset.mem_filter, Finset.mem_Ioc, A, B]
    constructor
    · rintro ⟨hmS, h1, h2, h3⟩
      have hlo : A < m := by
        have hA : A = ⌈y⌉₊ - 1 := rfl
        have hc : ⌈y⌉₊ ≤ m := Nat.ceil_le.mpr h1
        omega
      have hhi : m ≤ B := by
        exact (Nat.le_floor_iff hu0).mpr h2
      exact ⟨⟨hlo, hhi⟩, h3⟩
    · rintro ⟨⟨hlo, hhi⟩, h3⟩
      have h1 : y ≤ (m : ℝ) := by
        have hA : A = ⌈y⌉₊ - 1 := rfl
        have hc : ⌈y⌉₊ ≤ m := by omega
        exact Nat.ceil_le.mp hc
      have h2 : (m : ℝ) ≤ y + y * (Z / Y) := (Nat.le_floor_iff hu0).mp hhi
      have hmS : m ∈ Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊ := hsupport (by
        refine Finset.mem_Icc.mpr ⟨?_, ?_⟩
        · exact Nat.ceil_le.mpr h1
        · exact (Nat.le_floor_iff hu0).mpr h2)
      have hmY := Finset.mem_Ioc.mp hmS
      exact ⟨hmY, h1, h2, h3⟩
  rw [hW]
  have hbs : ∀ m ∈ (Finset.Ioc A B).filter Odd,
      LeanLab.BHP1997.DecompC165d.BlockDiagnostic479.blockSign L m = (-1 : ℝ) ^ j := by
    intro m hm
    rw [Finset.mem_filter, Finset.mem_Ioc] at hm
    obtain ⟨⟨hAm, hmB⟩, hOddm⟩ := hm
    have h1 : y ≤ (m : ℝ) := by
      have : ⌈y⌉₊ ≤ m := by dsimp [A] at hAm; omega
      exact Nat.ceil_le.mp this
    have h2 : (m : ℝ) ≤ y + y * (Z / Y) := by
      exact (Nat.le_floor_iff hu0).mp hmB
    have hnlo : j * L ≤ m := by
      have : ((j * L : ℕ) : ℝ) ≤ y := by
        push_cast
        linarith [hy.1]
      exact_mod_cast (this.trans h1)
    have hnhi : m < (j + 1) * L := by
      have hup' : y + y * (Z / Y) < ((j : ℝ) + 1) * L := by
        have := hblock
        push_cast at this ⊢
        exact this
      have : (m : ℝ) < ((j + 1 : ℕ) : ℝ) * L := by
        push_cast
        exact lt_of_le_of_lt h2 hup'
      exact_mod_cast this
    simp only [LeanLab.BHP1997.DecompC165d.BlockDiagnostic479.blockSign,
      Nat.div_eq_of_lt_le hnlo hnhi]
  have hsum : (∑ m ∈ (Finset.Ioc A B).filter Odd,
        (((LeanLab.BHP1997.DecompC165d.BlockDiagnostic479.blockSign L m *
          (∑ d ∈ Finset.Icc 1 K, if d ∣ m then (1 : ℝ) else 0) : ℝ) : ℂ))) =
      (((-1 : ℝ) ^ j : ℝ) : ℂ) *
        ∑ m ∈ (Finset.Ioc A B).filter Odd,
          (∑ d ∈ Finset.Icc 1 K, if d ∣ m then (1 : ℝ) else 0) := by
    rw [Complex.ofReal_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro m hm
    rw [hbs m hm]
    push_cast
    ring
  have hnn : 0 ≤ ∑ m ∈ (Finset.Ioc A B).filter Odd,
      (∑ d ∈ Finset.Icc 1 K, if d ∣ m then (1 : ℝ) else 0) :=
    Finset.sum_nonneg (fun m _ => weight_nonneg_c4v9m K m)
  rw [hsum, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_pow, abs_neg, abs_one,
    one_pow, one_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hnn]
  have hAB : A ≤ B := by
    have : ⌈y⌉₊ ≤ B := by
      apply Nat.ceil_le.mpr
      have hgt : y + y * (Z / Y) - 1 < (B : ℝ) := by
        dsimp [B]
        have := Nat.lt_floor_add_one (y + y * (Z / Y))
        linarith
      have hyz1 : 1 ≤ y * (Z / Y) := by linarith
      linarith
    have hA : A = ⌈y⌉₊ - 1 := rfl
    omega
  have hcardW : y * (Z / Y) - 1 ≤ ((B - A : ℕ) : ℝ) := by
    have herr := LeanLab.BHP1997.Task387.window_card_length_error
      (S := Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊) (y := y) (z := Z / Y) hy0 hz0 hsupport
    have hfiltereq : (Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊).filter
        (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + y * (Z / Y)) = Finset.Ioc A B := by
      ext m
      simp only [Finset.mem_filter, Finset.mem_Ioc, A, B]
      constructor
      · rintro ⟨⟨hmYlo, hmYhi⟩, h1, h2⟩
        constructor
        · have hc : ⌈y⌉₊ ≤ m := Nat.ceil_le.mpr h1
          have hA : ⌈y⌉₊ - 1 < m := by omega
          exact hA
        · exact (Nat.le_floor_iff hu0).mpr h2
      · rintro ⟨hlo, hhi⟩
        have hA : ⌈y⌉₊ ≤ m := by
          have hc1 : ⌈y⌉₊ - 1 < m := hlo
          have hc2 := hceil
          omega
        have h1 : y ≤ (m : ℝ) := Nat.ceil_le.mp hA
        have h2 : (m : ℝ) ≤ y + y * (Z / Y) := (Nat.le_floor_iff hu0).mp hhi
        have hmS := hsupport (Finset.mem_Icc.mpr ⟨hA, (Nat.le_floor_iff hu0).mpr h2⟩)
        exact ⟨Finset.mem_Ioc.mp hmS, h1, h2⟩
    have hc := herr
    simp only [LeanLab.BHP1997.Task387.window] at hc
    rw [hfiltereq] at hc
    have hcard_eq : ((Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊).filter
        (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + y * (Z / Y))).card =
        (Finset.Ioc A B).card := by rw [hfiltereq]
    have h := (abs_le.mp hc).1
    have hcardIoc : ((Finset.Ioc A B).card : ℝ) = ((B - A : ℕ) : ℝ) := by
      rw [Nat.card_Ioc]
    rw [← hcardIoc]
    linarith
  have hodd := odd_weight_Ioc_ge_c4v9m (A := A) (B := B) (K := K) hK16 hAB hlogK
  have hBA : Z / 2 ≤ ((B - A : ℕ) : ℝ) := by linarith [hcardW, hlenlo]
  have hKle : (K : ℝ) ≤ Z / 32 := hKZ
  have hlogK4 := hlogK
  have hZpos : 0 < Z := by linarith
  have hbound : Z / 32 * Real.log (K : ℝ) ≤
      ((B - A : ℕ) : ℝ) / 8 * Real.log (K : ℝ) - (K : ℝ) := by
    have h1 : ((B - A : ℕ) : ℝ) / 8 ≥ Z / 16 := by linarith
    have hstep1 : Z / 16 * Real.log (K : ℝ) ≤
        ((B - A : ℕ) : ℝ) / 8 * Real.log (K : ℝ) := by
      exact mul_le_mul_of_nonneg_right h1 (by linarith)
    have hstep2 : (K : ℝ) ≤ Z / 32 * Real.log (K : ℝ) := by
      have : Z / 32 * 4 ≤ Z / 32 * Real.log (K : ℝ) := by
        exact mul_le_mul_of_nonneg_left hlogK4 (by positivity)
      linarith [hKle]
    linarith
  exact le_trans hbound hodd


private lemma sum_filter_odd_ite_c4v9m (S : Finset ℕ) (p : ℕ → Prop) [DecidablePred p]
    (f : ℕ → ℂ) :
    (∑ m ∈ S.filter p, (if Odd m then f m else (0 : ℂ))) =
      ∑ m ∈ S.filter (fun m => p m ∧ Odd m), f m := by
  rw [← Finset.sum_filter]
  have hf : (S.filter p).filter Odd = S.filter (fun m => p m ∧ Odd m) := by
    ext m
    simp only [Finset.mem_filter]
    tauto
  rw [hf]

private lemma weighted_block_moment_lower_c4v9m {Y Q : ℝ} {L K : ℕ}
    (hY : 0 < Y) (hL4 : 4 ≤ L) (hQ8 : 8 ≤ Q)
    (hQL : 8 * Q ≤ (L : ℝ)) (hLY : 16 * (L : ℝ) ≤ Y)
    (hK16 : 16 ≤ K) (hlogK : 4 ≤ Real.log (K : ℝ)) (hKQ : (K : ℝ) ≤ Q / 32) :
    Q ^ 2 * Y * Real.log (K : ℝ) / 32768 ≤
      ∫ y in (Y / 2)..(3 * Y),
        ‖∑ m ∈ (Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊).filter
            (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + y * (Q / Y) ∧ Odd m),
          (((LeanLab.BHP1997.DecompC165d.BlockDiagnostic479.blockSign L m *
            (∑ d ∈ Finset.Icc 1 K, if d ∣ m then (1 : ℝ) else 0) : ℝ) : ℂ))‖ ^ 2 := by
  let A : ℕ := ⌈Y / (L : ℝ)⌉₊
  let k : ℕ := ⌊Y / (4 * (L : ℝ))⌋₊
  let a : ℕ → ℝ := fun i => ((A + i : ℕ) : ℝ) * L + 1
  let b : ℕ → ℝ := fun i => ((A + i : ℕ) : ℝ) * L + (L : ℝ) / 2
  let S := Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊
  let c : ℕ → ℂ := fun m =>
    (((LeanLab.BHP1997.DecompC165d.BlockDiagnostic479.blockSign L m *
      (∑ d ∈ Finset.Icc 1 K, if d ∣ m then (1 : ℝ) else 0) : ℝ) : ℂ))
  let F : ℝ → ℝ := fun y =>
    ‖∑ m ∈ S.filter (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + y * (Q / Y) ∧ Odd m),
        c m‖ ^ 2
  have hL : 0 < L := by omega
  have hLreal : (4 : ℝ) ≤ L := by exact_mod_cast hL4
  have hi (d e : ℝ) : IntervalIntegrable F MeasureTheory.volume d e := by
    have hbase := Task308.window_sum_sq_intervalIntegrable S
      (fun m : ℕ => if Odd m then c m else 0) (Q / Y) d e
    refine hbase.congr ?_
    intro y hy
    dsimp [F]
    rw [sum_filter_odd_ite_c4v9m S (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + y * (Q / Y)) c]
    simp only [and_assoc]
  have hpos (i : ℕ) (hit : i ∈ Finset.range k) :
      Y ≤ ((A + i : ℕ) : ℝ) * L ∧ b i ≤ 3 * Y / 2 := by
    have h := LeanLab.BHP1997.DecompC165d.BlockDiagnostic479.safe_block_positions
      hY hL hLY i (by simpa [k] using hit)
    simpa [A, b] using h
  have hab (i : ℕ) (hit : i ∈ Finset.range k) : a i ≤ b i := by
    dsimp [a, b]
    linarith
  have hsub (i : ℕ) (hit : i ∈ Finset.range k) :
      Set.Ioc (a i) (b i) ⊆ Set.Ioc (Y / 2) (3 * Y) := by
    intro y hy
    have hh := hpos i hit
    have ha : Y + 1 ≤ a i := by dsimp [a]; linarith [hh.1]
    exact ⟨by linarith [hy.1], by linarith [hy.2, hh.2]⟩
  have hlower (i : ℕ) (hit : i ∈ Finset.range k) :
      ((L : ℝ) / 2 - 1) * (Q ^ 2 * (Real.log (K : ℝ)) ^ 2 / 1024) ≤
        ∫ y in (a i)..(b i), F y := by
    have hh := hpos i hit
    have hmono := intervalIntegral.integral_mono_on (hab i hit)
      (intervalIntegrable_const (c := Q ^ 2 * (Real.log (K : ℝ)) ^ 2 / 1024))
      (hi (a i) (b i)) (fun y hy => ?_)
    · calc
        _ = ∫ _y in (a i)..(b i), Q ^ 2 * (Real.log (K : ℝ)) ^ 2 / 1024 := by
          rw [intervalIntegral.integral_const]
          simp only [smul_eq_mul]
          dsimp [a, b]
          ring
        _ ≤ _ := hmono
    · have hyI : y ∈ Set.Icc ((A + i : ℕ) * (L : ℝ) + 1)
          ((A + i : ℕ) * (L : ℝ) + (L : ℝ) / 2) := by
        dsimp [a, b] at hy
        push_cast at hy
        push_cast
        exact hy
      have hn := safe_block_weighted_lower_c4v9m (Y := Y) (Q := Q) (L := L) (K := K) (j := A + i)
        hY hL (by linarith) hQL hLY hK16 hlogK hKQ hh.1 hh.2 hyI
      have hq0 : 0 ≤ Q / 32 * Real.log (K : ℝ) := by positivity
      have hs := pow_le_pow_left₀ hq0 hn 2
      dsimp [F, S, c]
      have he : (Q / 32 * Real.log (K : ℝ)) ^ 2 =
          Q ^ 2 * (Real.log (K : ℝ)) ^ 2 / 1024 := by ring
      linarith [hs, he]
  have hd : (↑(Finset.range k) : Set ℕ).Pairwise
      (Function.onFun Disjoint (fun i => Set.Ioc (a i) (b i))) := by
    intro i _ j _ hij
    exact LeanLab.BHP1997.DecompC165d.BlockDiagnostic479.safe_block_intervals_disjoint A hL hij
  have hupper := LeanLab.BHP1997.DecompC165d.BlockDiagnostic479.disjoint_interval_integrals_le
    (Finset.range k) a b (show Y / 2 ≤ 3 * Y by linarith) F (hi _ _)
    (fun y _ => by dsimp [F]; positivity) hab hsub hd
  have hsum : (k : ℝ) * ((L : ℝ) / 2 - 1) * (Q ^ 2 * (Real.log (K : ℝ)) ^ 2 / 1024) ≤
      ∑ i ∈ Finset.range k, ∫ y in (a i)..(b i), F y := by
    calc
      _ = ∑ _i ∈ Finset.range k,
            ((L : ℝ) / 2 - 1) * (Q ^ 2 * (Real.log (K : ℝ)) ^ 2 / 1024) := by
        simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        ring
      _ ≤ _ := Finset.sum_le_sum (fun i hit => hlower i hit)
  have hm := mul_le_mul_of_nonneg_right
    (LeanLab.BHP1997.DecompC165d.BlockDiagnostic479.safe_block_mass_lower hY hL4 hLY)
    (show 0 ≤ Q ^ 2 * (Real.log (K : ℝ)) ^ 2 / 1024 by positivity)
  have hlogKsq : Real.log (K : ℝ) ≤ (Real.log (K : ℝ)) ^ 2 := by nlinarith [hlogK]
  have hfin : Q ^ 2 * Y * Real.log (K : ℝ) / 32768 ≤ ∫ y in (Y / 2)..(3 * Y), F y := by
    have hY0 : 0 ≤ Y := hY.le
    have hlog0 : 0 ≤ Real.log (K : ℝ) := by linarith
    have hmul : Q ^ 2 * Y * Real.log (K : ℝ) / 32768 ≤
        (Y / 32) * (Q ^ 2 * (Real.log (K : ℝ)) ^ 2 / 1024) := by
      have h1 : (Y / 32) * (Q ^ 2 * (Real.log (K : ℝ)) ^ 2 / 1024) =
          Q ^ 2 * Y * (Real.log (K : ℝ)) ^ 2 / 32768 := by ring
      rw [h1]
      have hsq : Q ^ 2 * Y * Real.log (K : ℝ) ≤
          Q ^ 2 * Y * (Real.log (K : ℝ)) ^ 2 := by
        apply mul_le_mul_of_nonneg_left hlogKsq
        positivity
      linarith
    calc
      Q ^ 2 * Y * Real.log (K : ℝ) / 32768
          ≤ (Y / 32) * (Q ^ 2 * (Real.log (K : ℝ)) ^ 2 / 1024) := hmul
      _ ≤ (k : ℝ) * ((L : ℝ) / 2 - 1) *
            (Q ^ 2 * (Real.log (K : ℝ)) ^ 2 / 1024) := hm
      _ ≤ ∑ i ∈ Finset.range k, ∫ y in (a i)..(b i), F y := hsum
      _ ≤ _ := hupper
  simpa [F, S, c] using hfin

private lemma weighted_block_moment_lowerZ_c4v9m {Y Z : ℝ} {L K : ℕ}
    (hY : 0 < Y) (hL4 : 4 ≤ L) (hZ8 : 8 ≤ Z)
    (hZ3 : 3 * Z < (L : ℝ)) (hLY : 16 * (L : ℝ) ≤ Y)
    (hK16 : 16 ≤ K) (hlogK : 4 ≤ Real.log (K : ℝ)) (hKZ : (K : ℝ) ≤ Z / 32) :
    Z ^ 2 * Y * Real.log (K : ℝ) / 32768 ≤
      ∫ y in (Y / 2)..(3 * Y),
        ‖∑ m ∈ (Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊).filter
            (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + y * (Z / Y) ∧ Odd m),
          (((LeanLab.BHP1997.DecompC165d.BlockDiagnostic479.blockSign L m *
            (∑ d ∈ Finset.Icc 1 K, if d ∣ m then (1 : ℝ) else 0) : ℝ) : ℂ))‖ ^ 2 := by
  let A : ℕ := ⌈Y / (L : ℝ)⌉₊
  let k : ℕ := ⌊Y / (4 * (L : ℝ))⌋₊
  let a : ℕ → ℝ := fun i => ((A + i : ℕ) : ℝ) * L + 1
  let b : ℕ → ℝ := fun i => ((A + i : ℕ) : ℝ) * L + (L : ℝ) / 2
  let S := Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊
  let c : ℕ → ℂ := fun m =>
    (((LeanLab.BHP1997.DecompC165d.BlockDiagnostic479.blockSign L m *
      (∑ d ∈ Finset.Icc 1 K, if d ∣ m then (1 : ℝ) else 0) : ℝ) : ℂ))
  let F : ℝ → ℝ := fun y =>
    ‖∑ m ∈ S.filter (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + y * (Z / Y) ∧ Odd m),
        c m‖ ^ 2
  have hL : 0 < L := by omega
  have hLreal : (4 : ℝ) ≤ L := by exact_mod_cast hL4
  have hi (d e : ℝ) : IntervalIntegrable F MeasureTheory.volume d e := by
    have hbase := Task308.window_sum_sq_intervalIntegrable S
      (fun m : ℕ => if Odd m then c m else 0) (Z / Y) d e
    refine hbase.congr ?_
    intro y hy
    dsimp [F]
    rw [sum_filter_odd_ite_c4v9m S (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + y * (Z / Y)) c]
    simp only [and_assoc]
  have hpos (i : ℕ) (hit : i ∈ Finset.range k) :
      Y ≤ ((A + i : ℕ) : ℝ) * L ∧ b i ≤ 3 * Y / 2 := by
    have h := LeanLab.BHP1997.DecompC165d.BlockDiagnostic479.safe_block_positions
      hY hL hLY i (by simpa [k] using hit)
    simpa [A, b] using h
  have hab (i : ℕ) (hit : i ∈ Finset.range k) : a i ≤ b i := by
    dsimp [a, b]
    linarith
  have hsub (i : ℕ) (hit : i ∈ Finset.range k) :
      Set.Ioc (a i) (b i) ⊆ Set.Ioc (Y / 2) (3 * Y) := by
    intro y hy
    have hh := hpos i hit
    have ha : Y + 1 ≤ a i := by dsimp [a]; linarith [hh.1]
    exact ⟨by linarith [hy.1], by linarith [hy.2, hh.2]⟩
  have hlower (i : ℕ) (hit : i ∈ Finset.range k) :
      ((L : ℝ) / 2 - 1) * (Z ^ 2 * (Real.log (K : ℝ)) ^ 2 / 1024) ≤
        ∫ y in (a i)..(b i), F y := by
    have hh := hpos i hit
    have hmono := intervalIntegral.integral_mono_on (hab i hit)
      (intervalIntegrable_const (c := Z ^ 2 * (Real.log (K : ℝ)) ^ 2 / 1024))
      (hi (a i) (b i)) (fun y hy => ?_)
    · calc
        _ = ∫ _y in (a i)..(b i), Z ^ 2 * (Real.log (K : ℝ)) ^ 2 / 1024 := by
          rw [intervalIntegral.integral_const]
          simp only [smul_eq_mul]
          dsimp [a, b]
          ring
        _ ≤ _ := hmono
    · have hyI : y ∈ Set.Icc ((A + i : ℕ) * (L : ℝ) + 1)
          ((A + i : ℕ) * (L : ℝ) + (L : ℝ) / 2) := by
        dsimp [a, b] at hy
        push_cast at hy
        push_cast
        exact hy
      have hn := safe_block_weighted_lowerZ_c4v9m (Y := Y) (Z := Z) (L := L) (K := K) (j := A + i)
        hY hL hZ8 hZ3 hLY hK16 hlogK hKZ hh.1 hh.2 hyI
      have hq0 : 0 ≤ Z / 32 * Real.log (K : ℝ) := by positivity
      have hs := pow_le_pow_left₀ hq0 hn 2
      dsimp [F, S, c]
      have he : (Z / 32 * Real.log (K : ℝ)) ^ 2 =
          Z ^ 2 * (Real.log (K : ℝ)) ^ 2 / 1024 := by ring
      linarith [hs, he]
  have hd : (↑(Finset.range k) : Set ℕ).Pairwise
      (Function.onFun Disjoint (fun i => Set.Ioc (a i) (b i))) := by
    intro i _ j _ hij
    exact LeanLab.BHP1997.DecompC165d.BlockDiagnostic479.safe_block_intervals_disjoint A hL hij
  have hupper := LeanLab.BHP1997.DecompC165d.BlockDiagnostic479.disjoint_interval_integrals_le
    (Finset.range k) a b (show Y / 2 ≤ 3 * Y by linarith) F (hi _ _)
    (fun y _ => by dsimp [F]; positivity) hab hsub hd
  have hsum : (k : ℝ) * ((L : ℝ) / 2 - 1) * (Z ^ 2 * (Real.log (K : ℝ)) ^ 2 / 1024) ≤
      ∑ i ∈ Finset.range k, ∫ y in (a i)..(b i), F y := by
    calc
      _ = ∑ _i ∈ Finset.range k,
            ((L : ℝ) / 2 - 1) * (Z ^ 2 * (Real.log (K : ℝ)) ^ 2 / 1024) := by
        simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        ring
      _ ≤ _ := Finset.sum_le_sum (fun i hit => hlower i hit)
  have hm := mul_le_mul_of_nonneg_right
    (LeanLab.BHP1997.DecompC165d.BlockDiagnostic479.safe_block_mass_lower hY hL4 hLY)
    (show 0 ≤ Z ^ 2 * (Real.log (K : ℝ)) ^ 2 / 1024 by positivity)
  have hlogKsq : Real.log (K : ℝ) ≤ (Real.log (K : ℝ)) ^ 2 := by nlinarith [hlogK]
  have hfin : Z ^ 2 * Y * Real.log (K : ℝ) / 32768 ≤ ∫ y in (Y / 2)..(3 * Y), F y := by
    have hY0 : 0 ≤ Y := hY.le
    have hlog0 : 0 ≤ Real.log (K : ℝ) := by linarith
    have hmul : Z ^ 2 * Y * Real.log (K : ℝ) / 32768 ≤
        (Y / 32) * (Z ^ 2 * (Real.log (K : ℝ)) ^ 2 / 1024) := by
      have h1 : (Y / 32) * (Z ^ 2 * (Real.log (K : ℝ)) ^ 2 / 1024) =
          Z ^ 2 * Y * (Real.log (K : ℝ)) ^ 2 / 32768 := by ring
      rw [h1]
      have hsq : Z ^ 2 * Y * Real.log (K : ℝ) ≤
          Z ^ 2 * Y * (Real.log (K : ℝ)) ^ 2 := by
        apply mul_le_mul_of_nonneg_left hlogKsq
        positivity
      linarith
    calc
      Z ^ 2 * Y * Real.log (K : ℝ) / 32768
          ≤ (Y / 32) * (Z ^ 2 * (Real.log (K : ℝ)) ^ 2 / 1024) := hmul
      _ ≤ (k : ℝ) * ((L : ℝ) / 2 - 1) *
            (Z ^ 2 * (Real.log (K : ℝ)) ^ 2 / 1024) := hm
      _ ≤ ∑ i ∈ Finset.range k, ∫ y in (a i)..(b i), F y := hsum
      _ ≤ _ := hupper
  simpa [F, S, c] using hfin


private lemma eventually_log_rpow_le_rpow_c4v9m (c r : ℝ) (hr : 0 < r) :
    ∀ᶠ x : ℝ in Filter.atTop, Real.log x ^ c ≤ x ^ r := by
  have h := (isLittleO_log_rpow_rpow_atTop c hr).def (by norm_num : (0 : ℝ) < 1)
  filter_upwards [h, Filter.eventually_ge_atTop (1 : ℝ)] with x hx hx1
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (Real.log_nonneg hx1) _),
    Real.norm_of_nonneg (Real.rpow_nonneg (by linarith) _)] at hx
  simpa using hx

private lemma eventually_const_mul_log_rpow_le_rpow_c4v9m (k c r : ℝ) (hk : 0 < k) (hr : 0 < r) :
    ∀ᶠ x : ℝ in Filter.atTop, k * Real.log x ^ c ≤ x ^ r := by
  have h1 := eventually_log_rpow_le_rpow_c4v9m c (r / 2) (by linarith)
  have h2 : ∀ᶠ x : ℝ in Filter.atTop, k ≤ x ^ (r / 2) :=
    (tendsto_rpow_atTop (by linarith : 0 < r / 2)).eventually (Filter.eventually_ge_atTop k)
  filter_upwards [h1, h2, Filter.eventually_ge_atTop (1 : ℝ)] with x hx1 hx2 hx3
  have hx0 : 0 < x := by linarith
  have hlog0 : 0 ≤ Real.log x ^ c := Real.rpow_nonneg (Real.log_nonneg hx3) _
  calc
    k * Real.log x ^ c ≤ x ^ (r / 2) * x ^ (r / 2) :=
      mul_le_mul hx2 hx1 hlog0 (Real.rpow_nonneg hx0.le _)
    _ = x ^ r := by
      rw [← Real.rpow_add hx0]
      congr 1
      ring

private lemma sieveQ_lower_eventually_c4v9m {ε : ℝ} (hθ : 0 < 11 / 20 + ε) :
    ∀ᶠ x : ℝ in Filter.atTop,
      8 ≤ sieveQ ε x ∧ 4 * Real.sqrt (Real.log x) ≤ (sieveQ ε x : ℝ) ∧
        32 * (⌊x ^ ((11 / 20 + ε) / 64)⌋₊ : ℝ) ≤ (sieveQ ε x : ℝ) := by
  let γ : ℝ := 1 / 16 - 1 / 10 ^ 5
  have hγ : 0 < γ := by dsimp [γ]; norm_num
  let cQ : ℝ := (11 / 20 + ε) * γ
  have hcQ : 0 < cQ := mul_pos hθ hγ
  have hdiff : 0 < cQ - (11 / 20 + ε) / 64 := by
    dsimp [cQ, γ]
    have h64 : (11 / 20 + ε) / 64 = (11 / 20 + ε) * (1 / 64) := by ring
    rw [h64]
    have : 0 < (11 / 20 + ε) * (1 / 16 - 1 / 10 ^ 5 - 1 / 64) := by
      apply mul_pos hθ
      norm_num
    linarith
  have hlog := eventually_const_mul_log_rpow_le_rpow_c4v9m 8 (1 / 2) (cQ / 4) (by norm_num) (by positivity)
  have hpow := tendsto_rpow_atTop hdiff
  have hlarge : ∀ᶠ x : ℝ in Filter.atTop, (128 : ℝ) ≤ x ^ (cQ - (11 / 20 + ε) / 64) :=
    hpow.eventually (Filter.eventually_ge_atTop 128)
  have hpow1 : ∀ᶠ x : ℝ in Filter.atTop, (2 : ℝ) ≤ x ^ ((11 / 20 + ε) / 64) :=
    (tendsto_rpow_atTop (by positivity)).eventually (Filter.eventually_ge_atTop 2)
  have hpow2 : ∀ᶠ x : ℝ in Filter.atTop, (8 : ℝ) ≤ x ^ (cQ / 4) :=
    (tendsto_rpow_atTop (by positivity)).eventually (Filter.eventually_ge_atTop 8)
  filter_upwards [hlog, hlarge, hpow1, hpow2, Filter.eventually_ge_atTop (1 : ℝ)] with x hlogx hlarge hpow1 hpow2 hx1
  have hx0 : 0 < x := by linarith
  have hxe : x ^ cQ = x ^ ((11 / 20 + ε) / 64) * x ^ (cQ - (11 / 20 + ε) / 64) := by
    rw [← Real.rpow_add hx0]
    congr 1
    ring
  have hxQ : x ^ cQ ≥ 100 * x ^ ((11 / 20 + ε) / 64) := by
    rw [hxe]
    nlinarith [Real.rpow_pos_of_pos hx0 ((11 / 20 + ε) / 64)]
  have hxQ2 : x ^ cQ ≥ (128 : ℝ) * (⌊x ^ ((11 / 20 + ε) / 64)⌋₊ : ℝ) := by
    have hfloor : (⌊x ^ ((11 / 20 + ε) / 64)⌋₊ : ℝ) ≤ x ^ ((11 / 20 + ε) / 64) :=
      Nat.floor_le (by positivity)
    rw [hxe]
    have hgd : x ^ ((11 / 20 + ε) / 64) * x ^ (cQ - (11 / 20 + ε) / 64) ≥
        128 * x ^ ((11 / 20 + ε) / 64) := by
      have hxpos := Real.rpow_pos_of_pos hx0 ((11 / 20 + ε) / 64)
      nlinarith [hlarge, hxpos]
    nlinarith [hfloor, hgd]
  have hQeq : (sieveQ ε x : ℝ) = ((⌊((x ^ (11 / 20 + ε)) ^ ((2 : ℝ) * (1 / 16 - 1 / 10 ^ 5))) ^ (1 / 2 : ℝ) / 2⌋₊ : ℕ) : ℝ) := rfl
  have hpowQ : ((x ^ (11 / 20 + ε)) ^ ((2 : ℝ) * (1 / 16 - 1 / 10 ^ 5))) ^ (1 / 2 : ℝ) = x ^ cQ := by
    rw [← Real.rpow_mul (Real.rpow_nonneg hx0.le _), ← Real.rpow_mul hx0.le]
    congr 1
    dsimp [cQ, γ]
    ring
  have hfloorQ : (sieveQ ε x : ℝ) + 1 ≥ (x ^ cQ) / 2 := by
    unfold sieveQ
    rw [hpowQ]
    have hfl := Nat.lt_floor_add_one (x ^ cQ / 2)
    linarith
  have hQge : (x ^ cQ) / 4 ≤ (sieveQ ε x : ℝ) := by linarith
  have hQ8 : (8 : ℝ) ≤ (sieveQ ε x : ℝ) := by
    have : x ^ cQ ≥ 8 := by
      have hxq : x ^ (cQ / 4) ≤ x ^ cQ := by
        apply Real.rpow_le_rpow_of_exponent_le hx1
        nlinarith
      linarith
    linarith
  have hQsqrt : 4 * Real.sqrt (Real.log x) ≤ (sieveQ ε x : ℝ) := by
    have h1 : Real.sqrt (Real.log x) = Real.log x ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow _
    rw [h1]
    have hx4 : x ^ cQ ≥ 8 * x ^ (cQ / 4) := by
      have hsplit : x ^ cQ = x ^ (cQ / 4) * x ^ (3 * cQ / 4) := by
        rw [← Real.rpow_add hx0]
        congr 1
        ring
      have hge : x ^ (cQ / 4) ≤ x ^ (3 * cQ / 4) := by
        apply Real.rpow_le_rpow_of_exponent_le hx1
        nlinarith
      have hpos := Real.rpow_pos_of_pos hx0 (cQ / 4)
      rw [hsplit]
      nlinarith [hge, hpow2, hpos]
    have hQge4 : x ^ (cQ / 4) ≤ (sieveQ ε x : ℝ) := by linarith [hQge]
    linarith [hlogx, hQge4]
  have hQK : 32 * (⌊x ^ ((11 / 20 + ε) / 64)⌋₊ : ℝ) ≤ (sieveQ ε x : ℝ) := by
    linarith [hQge, hxQ2]
  refine ⟨by exact_mod_cast hQ8, hQsqrt, hQK⟩


private lemma weight_zero_c4v9m (K : ℕ) :
    (∑ d ∈ Finset.Icc 1 K, if d ∣ 0 then (1 : ℝ) else 0) = (K : ℝ) := by
  have hdvd : ∀ d ∈ Finset.Icc 1 K, d ∣ 0 := fun d _ => dvd_zero d
  calc
    (∑ d ∈ Finset.Icc 1 K, if d ∣ 0 then (1 : ℝ) else 0)
        = ∑ _d ∈ Finset.Icc 1 K, (1 : ℝ) := by
      apply Finset.sum_congr rfl
      intro d hd
      simp [hdvd d hd]
    _ = ((Finset.Icc 1 K).card : ℝ) := by simp
    _ = (K : ℝ) := by
      rw [Nat.card_Icc]
      norm_num

private lemma actual_prefix_bound_c4v9m {q K L N : ℕ} (hq : 0 < q) (hK : 0 < K) (hL : 0 < L)
    (χ : DirichletCharacter ℂ q) :
    ‖∑ m ∈ Finset.range N,
        (((if m = 0 then (0 : ℝ) else
          LeanLab.BHP1997.DecompC165d.BlockDiagnostic479.blockSign L m *
            (∑ d ∈ Finset.Icc 1 K, if d ∣ m then (1 : ℝ) else 0) : ℝ) : ℂ) *
          χ ((m : ℕ) : ZMod q))‖ ≤
      4 * (K : ℝ) * (q : ℝ) * (((N : ℝ) / (2 * (L : ℝ))) + 1) +
        4 * (L : ℝ) * (K : ℝ) + (K : ℝ) := by
  let f : ℕ → ℂ := fun m =>
    (((LeanLab.BHP1997.DecompC165d.BlockDiagnostic479.blockSign L m *
      (∑ d ∈ Finset.Icc 1 K, if d ∣ m then (1 : ℝ) else 0) : ℝ) : ℂ) *
        χ ((m : ℕ) : ZMod q))
  let g : ℕ → ℂ := fun m =>
    (((if m = 0 then (0 : ℝ) else
      LeanLab.BHP1997.DecompC165d.BlockDiagnostic479.blockSign L m *
        (∑ d ∈ Finset.Icc 1 K, if d ∣ m then (1 : ℝ) else 0) : ℝ) : ℂ) *
      χ ((m : ℕ) : ZMod q))
  change ‖∑ m ∈ Finset.range N, g m‖ ≤ _
  have hf0 : ‖f 0‖ ≤ (K : ℝ) := by
    have hχ : ‖χ ((0 : ℕ) : ZMod q)‖ ≤ 1 := χ.norm_le_one _
    have hf0_eq : ‖f 0‖ = (K : ℝ) * ‖χ ((0 : ℕ) : ZMod q)‖ := by
      change ‖(((LeanLab.BHP1997.DecompC165d.BlockDiagnostic479.blockSign L 0 *
        (∑ d ∈ Finset.Icc 1 K, if d ∣ 0 then (1 : ℝ) else 0) : ℝ) : ℂ) *
          χ ((0 : ℕ) : ZMod q))‖ = _
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have hbs := LeanLab.BHP1997.DecompC165d.BlockDiagnostic479.blockSign_abs L 0
      rw [abs_mul, hbs, one_mul, weight_zero_c4v9m K, abs_of_nonneg (Nat.cast_nonneg K)]
    rw [hf0_eq]
    exact mul_le_of_le_one_right (Nat.cast_nonneg K) hχ
  have hdiff : (∑ m ∈ Finset.range N, g m) =
      (∑ m ∈ Finset.range N, f m) -
        ∑ m ∈ Finset.range N, (if m = 0 then f 0 else (0 : ℂ)) := by
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro m hm
    by_cases hm0 : m = 0
    · subst m
      simp [g, f]
    · simp [g, f, hm0]
  have hzero_sum : ‖∑ m ∈ Finset.range N, (if m = 0 then f 0 else (0 : ℂ))‖ ≤ (K : ℝ) := by
    by_cases hN0 : N = 0
    · subst N; simp
    · have hNpos : 0 < N := Nat.pos_of_ne_zero hN0
      have hsum0 : (∑ m ∈ Finset.range N, (if m = 0 then f 0 else (0 : ℂ))) = f 0 := by
        rw [Finset.sum_eq_single 0]
        · simp
        · intro b hb hb0; simp [hb0]
        · intro hnot; exact absurd (Finset.mem_range.mpr hNpos) hnot
      rw [hsum0]
      exact hf0
  have hpref := weighted_range_prefix_bound_c4v9m (q := q) (K := K) (L := L) (N := N)
    hq hK hL χ
  rw [hdiff]
  calc
    ‖(∑ m ∈ Finset.range N, f m) -
        ∑ m ∈ Finset.range N, (if m = 0 then f 0 else (0 : ℂ))‖
        ≤ ‖∑ m ∈ Finset.range N, f m‖ +
            ‖∑ m ∈ Finset.range N, (if m = 0 then f 0 else (0 : ℂ))‖ := norm_sub_le _ _
    _ ≤ (4 * (K : ℝ) * (q : ℝ) * (((N : ℝ) / (2 * (L : ℝ))) + 1) +
          4 * (L : ℝ) * (K : ℝ)) + (K : ℝ) := add_le_add hpref hzero_sum
    _ = _ := by ring


theorem not_LEAF_large_modulus_short_shift :
    ¬ (type_of% @LEAF_large_modulus_short_shift) := by
  intro hleaf
  have h4 : Thm4.Theorem4Paper := LeanLab.BHP1997.DecompC165b.section3_mean_values
  have h9 : MeanValue132.Lemma9 := LeanLab.BHP1997.DecompC165a.lemma9
  obtain ⟨ω, hω, hz⟩ := LeanLab.BHP1997.DecompC165d.leaf_buchstab_model_exists
  let ε : ℝ := 1 / 200000000
  have hε : 0 < ε := by norm_num [ε]
  have hε8 : ε ≤ 1 / 10 ^ 8 := by norm_num [ε]
  have hθ : 0 < 11 / 20 + ε := by norm_num [ε]
  let Lf : ℝ → ℕ := fun x => ⌊x ^ ((11 / 20 + ε) / 2)⌋₊
  let Kf : ℝ → ℕ := fun x => ⌊x ^ ((11 / 20 + ε) / 64)⌋₊
  let b0 : ℝ → ℕ → ℝ := fun x m =>
    if m = 0 then 0 else
      LeanLab.BHP1997.DecompC165d.BlockDiagnostic479.blockSign (Lf x) m *
        (∑ d ∈ Finset.Icc 1 (Kf x), if d ∣ m then (1 : ℝ) else 0)
  have hcard : ∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ q : ℕ,
      1 ≤ q → q ≤ sieveQ ε x →
      (((fun (_ _ : ℝ) (q : ℕ) => (∅ : Finset (DirichletCharacter ℂ q))) A x q).card : ℝ) ≤
        C * (q : ℝ) ^ (1 / 2 : ℝ) * Real.log x ^ (-2 * A) := by
    intro A _
    exact ⟨0, fun x _ q _ _ => by simp⟩
  have hbd : ∃ C : ℝ, ∀ x k, |b0 x k| ≤ C * ((k.divisors.card : ℕ) : ℝ) ^ (1 : ℝ) := by
    refine ⟨1, fun x k => ?_⟩
    by_cases hk : k = 0
    · subst k
      dsimp [b0]
      simp
    · have hbs := LeanLab.BHP1997.DecompC165d.BlockDiagnostic479.blockSign_abs (Lf x) k
      have hw0 := weight_nonneg_c4v9m (Kf x) k
      have hwle := weight_le_divisors_c4v9m (K := Kf x) hk
      have hb0eq : b0 x k =
          LeanLab.BHP1997.DecompC165d.BlockDiagnostic479.blockSign (Lf x) k *
            (∑ d ∈ Finset.Icc 1 (Kf x), if d ∣ k then (1 : ℝ) else 0) := by
        dsimp [b0]
        rw [if_neg hk]
      rw [hb0eq, abs_mul, hbs, one_mul, abs_of_nonneg hw0, Real.rpow_one, one_mul]
      exact hwle
  have hchar : ∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ q : ℕ,
      1 ≤ q → (q : ℝ) ≤ Real.log x ^ A → ∀ χ : DirichletCharacter ℂ q,
      ∀ t : ℝ, t ≤ 2 * x ^ (11 / 20 + ε) →
        ‖∑ m ∈ (rightInterval ε x).filter (fun m : ℕ => (m : ℝ) ≤ t),
          ((b0 x m : ℂ) * χ (m : ZMod q) -
            Thm2.delta χ * (0 : ℝ) / Real.log (x ^ (11 / 20 + ε)))‖ ≤
              C * x ^ (11 / 20 + ε) * Real.log x ^ (-A) := by
    intro A hA
    have hlogev := eventually_const_mul_log_rpow_le_rpow_c4v9m 200 (2 * A)
      ((11 / 20 + ε) * (31 / 64)) (by norm_num) (by positivity)
    have hpowLlo : ∀ᶠ x : ℝ in Filter.atTop,
        x ^ ((11 / 20 + ε) / 2) / 2 ≤ (Lf x : ℝ) := by
      have hge2 : ∀ᶠ x : ℝ in Filter.atTop,
          (2 : ℝ) ≤ x ^ ((11 / 20 + ε) / 2) :=
        (tendsto_rpow_atTop (by positivity)).eventually (Filter.eventually_ge_atTop 2)
      filter_upwards [hge2, Filter.eventually_ge_atTop (1 : ℝ)] with x h2 hx1
      dsimp [Lf]
      have hx0 : 0 < x := by linarith
      have hfl := Nat.lt_floor_add_one (x ^ ((11 / 20 + ε) / 2))
      linarith
    have hpowLhi : ∀ᶠ x : ℝ in Filter.atTop,
        (Lf x : ℝ) ≤ x ^ ((11 / 20 + ε) / 2) := by
      filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with x hx
      dsimp [Lf]
      exact Nat.floor_le (Real.rpow_nonneg hx _)
    have hKhi : ∀ᶠ x : ℝ in Filter.atTop,
        (Kf x : ℝ) ≤ x ^ ((11 / 20 + ε) / 64) := by
      filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with x hx
      dsimp [Kf]
      exact Nat.floor_le (Real.rpow_nonneg hx _)
    have h1ev : ∀ᶠ x : ℝ in Filter.atTop, (1 : ℝ) ≤ x ∧ 1 ≤ Real.log x := by
      filter_upwards [Filter.eventually_ge_atTop (Real.exp 1)] with x hx
      refine ⟨?_, ?_⟩
      · have : (1 : ℝ) ≤ Real.exp 1 := by
          simpa using Real.exp_le_exp.mpr (show (0 : ℝ) ≤ 1 by norm_num)
        linarith
      · simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hx
    have hev : ∀ᶠ x : ℝ in Filter.atTop,
        1 ≤ x ∧ 1 ≤ Real.log x ∧
        x ^ ((11 / 20 + ε) / 2) / 2 ≤ (Lf x : ℝ) ∧
        (Lf x : ℝ) ≤ x ^ ((11 / 20 + ε) / 2) ∧
        (Kf x : ℝ) ≤ x ^ ((11 / 20 + ε) / 64) ∧
        200 * x ^ ((11 / 20 + ε) * (33 / 64)) * Real.log x ^ (2 * A) ≤
          x ^ (11 / 20 + ε) := by
      filter_upwards [h1ev, hpowLlo, hpowLhi, hKhi, hlogev] with x hx1 hxLlo hxLhi hxK hi
      refine ⟨hx1.1, hx1.2, hxLlo, hxLhi, hxK, ?_⟩
      have hx0 : 0 < x := by linarith [hx1.1]
      have hx33 : 0 ≤ x ^ ((11 / 20 + ε) * (33 / 64)) := Real.rpow_nonneg hx0.le _
      have hcomb : x ^ ((11 / 20 + ε) * (33 / 64)) * x ^ ((11 / 20 + ε) * (31 / 64)) =
          x ^ (11 / 20 + ε) := by
        rw [← Real.rpow_add hx0]
        congr 1
        ring
      calc
        200 * x ^ ((11 / 20 + ε) * (33 / 64)) * Real.log x ^ (2 * A)
            = x ^ ((11 / 20 + ε) * (33 / 64)) *
                (200 * Real.log x ^ (2 * A)) := by ring
        _ ≤ x ^ ((11 / 20 + ε) * (33 / 64)) *
              x ^ ((11 / 20 + ε) * (31 / 64)) :=
              mul_le_mul_of_nonneg_left hi hx33
        _ = x ^ (11 / 20 + ε) := hcomb
    obtain ⟨X, hX⟩ := Filter.eventually_atTop.mp hev
    refine ⟨max X 2, fun x hx q hq hqA χ t ht => ?_⟩
    have hxX : X ≤ x := le_trans (le_max_left _ _) hx
    have hx2 : (2 : ℝ) ≤ x := le_trans (le_max_right _ _) hx
    obtain ⟨hx1, hlog1, hxLlo, hxLhi, hxKhi, hmain⟩ := hX x hxX
    have hx0 : 0 < x := by linarith
    set Y : ℝ := x ^ (11 / 20 + ε)
    set L : ℕ := Lf x
    set K : ℕ := Kf x
    have hLpos : 0 < L := by
      dsimp [L, Lf]
      apply Nat.le_floor
      simpa using Real.one_le_rpow hx1 (by positivity : (0 : ℝ) ≤ (11 / 20 + ε) / 2)
    have hKpos : 0 < K := by
      dsimp [K, Kf]
      apply Nat.le_floor
      simpa using Real.one_le_rpow hx1 (by positivity : (0 : ℝ) ≤ (11 / 20 + ε) / 64)
    have hRpos : 0 ≤ (max X 2 : ℝ) * Y * Real.log x ^ (-A) := by
      apply mul_nonneg (mul_nonneg (le_trans zero_le_two (le_max_right X 2)) ?_) _
      · exact Real.rpow_nonneg hx0.le _
      · exact Real.rpow_nonneg (by linarith) _
    by_cases htf : t ≤ (⌊Y⌋₊ : ℝ)
    · have hempty : (rightInterval ε x).filter (fun m : ℕ => (m : ℝ) ≤ t) = ∅ := by
        apply Finset.filter_eq_empty_iff.mpr
        intro m hm hmt
        rw [rightInterval, Finset.mem_Ioc] at hm
        have hmlo : (⌊Y⌋₊ : ℝ) < (m : ℝ) := by
          exact_mod_cast hm.1
        linarith
      rw [hempty, Finset.sum_empty, norm_zero]
      simpa [Y] using hRpos
    · have htY : (⌊Y⌋₊ : ℝ) < t := lt_of_not_ge htf
      have ht0 : 0 ≤ t := by
        have : (0 : ℝ) ≤ (⌊Y⌋₊ : ℝ) := Nat.cast_nonneg _
        linarith
      let A0 : ℕ := ⌊Y⌋₊
      let B0 : ℕ := ⌊t⌋₊
      have hBge : A0 ≤ B0 := by
        dsimp [A0, B0]
        apply Nat.le_floor
        linarith [htY]
      have hsum_eq : (rightInterval ε x).filter (fun m : ℕ => (m : ℝ) ≤ t) = Finset.Ioc A0 B0 := by
        ext m
        simp only [Finset.mem_filter, rightInterval, Finset.mem_Ioc, A0, B0, Y]
        constructor
        · rintro ⟨⟨h1, h2⟩, h3⟩
          exact ⟨h1, (Nat.le_floor_iff ht0).mpr h3⟩
        · rintro ⟨h1, h2⟩
          refine ⟨⟨h1, ?_⟩, ?_⟩
          · have hle2 : B0 ≤ ⌊2 * x ^ (11 / 20 + ε)⌋₊ := by
              apply Nat.floor_mono
              have hxexp : x ^ (11 / 20 + ε) = Y := rfl
              linarith [ht]
            exact le_trans h2 hle2
          · exact (Nat.le_floor_iff ht0).mp h2
      let g : ℕ → ℂ := fun m => (b0 x m : ℂ) * χ (m : ZMod q)
      have hgoal_sum : (∑ m ∈ (rightInterval ε x).filter (fun m : ℕ => (m : ℝ) ≤ t),
          ((b0 x m : ℂ) * χ (m : ZMod q) -
            Thm2.delta χ * (0 : ℝ) / Real.log (x ^ (11 / 20 + ε)))) =
          ∑ m ∈ Finset.Ioc A0 B0, g m := by
        rw [hsum_eq]
        apply Finset.sum_congr rfl
        intro m hm
        simp [g]
      rw [hgoal_sum]
      have hsubeq : (∑ m ∈ Finset.Ioc A0 B0, g m) =
          (∑ m ∈ Finset.range (B0 + 1), g m) -
            ∑ m ∈ Finset.range (A0 + 1), g m := by
        have hss : Finset.range (A0 + 1) ⊆ Finset.range (B0 + 1) := by
          intro m hm
          simp only [Finset.mem_range] at hm ⊢
          omega
        have hdiff := Finset.sum_sdiff (f := g) hss
        have hset : Finset.range (B0 + 1) \ Finset.range (A0 + 1) = Finset.Ioc A0 B0 := by
          ext m
          simp only [Finset.mem_sdiff, Finset.mem_range, Finset.mem_Ioc]
          omega
        rw [hset] at hdiff
        exact eq_sub_iff_add_eq.mpr hdiff
      have hprefB : ‖∑ m ∈ Finset.range (B0 + 1), g m‖ ≤
          4 * (K : ℝ) * (q : ℝ) * ((((B0 + 1 : ℕ) : ℝ) / (2 * (L : ℝ))) + 1) +
            4 * (L : ℝ) * (K : ℝ) + (K : ℝ) := by
        have h := actual_prefix_bound_c4v9m (q := q) (K := K) (L := L) (N := B0 + 1)
          hq hKpos hLpos χ
        simpa [g, b0, L, K] using h
      have hprefA : ‖∑ m ∈ Finset.range (A0 + 1), g m‖ ≤
          4 * (K : ℝ) * (q : ℝ) * ((((A0 + 1 : ℕ) : ℝ) / (2 * (L : ℝ))) + 1) +
            4 * (L : ℝ) * (K : ℝ) + (K : ℝ) := by
        have h := actual_prefix_bound_c4v9m (q := q) (K := K) (L := L) (N := A0 + 1)
          hq hKpos hLpos χ
        simpa [g, b0, L, K] using h
      have hnormIoc : ‖∑ m ∈ Finset.Ioc A0 B0, g m‖ ≤
          4 * (K : ℝ) * (q : ℝ) * ((((B0 + 1 : ℕ) : ℝ) / (2 * (L : ℝ))) + 1) +
            4 * (L : ℝ) * (K : ℝ) + (K : ℝ) +
          (4 * (K : ℝ) * (q : ℝ) * ((((A0 + 1 : ℕ) : ℝ) / (2 * (L : ℝ))) + 1) +
            4 * (L : ℝ) * (K : ℝ) + (K : ℝ)) := by
        rw [hsubeq]
        exact le_trans (norm_sub_le _ _) (add_le_add hprefB hprefA)
      have hxpos : 0 < x := hx0
      have hxp : x ^ ((11 / 20 + ε) / 2) = Real.sqrt Y := by
        dsimp [Y]
        rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hx0.le]
        congr 1
        ring
      have hYeq : Y = (x ^ ((11 / 20 + ε) / 2)) ^ 2 := by
        dsimp [Y]
        rw [← Real.rpow_natCast, ← Real.rpow_mul hx0.le]
        congr 1
        ring
      have hxp1 : (1 : ℝ) ≤ x ^ ((11 / 20 + ε) / 2) :=
        Real.one_le_rpow hx1 (by positivity)
      have hx33 : (0 : ℝ) < x ^ ((11 / 20 + ε) * (33 / 64)) :=
        Real.rpow_pos_of_pos hx0 _
      have hcomb33 : x ^ ((11 / 20 + ε) / 2) * x ^ ((11 / 20 + ε) / 64) =
          x ^ ((11 / 20 + ε) * (33 / 64)) := by
        rw [← Real.rpow_add hx0]
        congr 1
        ring
      have hLge : x ^ ((11 / 20 + ε) / 2) / 2 ≤ (L : ℝ) := by simpa [L] using hxLlo
      have hLle : (L : ℝ) ≤ x ^ ((11 / 20 + ε) / 2) := by simpa [L] using hxLhi
      have hKle : (K : ℝ) ≤ x ^ ((11 / 20 + ε) / 64) := by simpa [K] using hxKhi
      have hLposR : (0 : ℝ) < L := by exact_mod_cast hLpos
      have hYdivL : Y / (L : ℝ) ≤ 2 * x ^ ((11 / 20 + ε) / 2) := by
        rw [div_le_iff₀ hLposR]
        have h1 : x ^ ((11 / 20 + ε) / 2) / 2 * (2 * x ^ ((11 / 20 + ε) / 2)) = Y := by
          rw [hYeq]
          ring
        nlinarith [hLge, Real.rpow_pos_of_pos hx0 ((11 / 20 + ε) / 2)]
      have hB0le : (B0 : ℝ) ≤ 2 * Y := by
        dsimp [B0]
        have hle := Nat.floor_le ht0
        have h2 : t ≤ 2 * Y := by simpa [Y] using ht
        linarith
      have hA0le : (A0 : ℝ) ≤ Y := by
        dsimp [A0]
        exact Nat.floor_le (Real.rpow_nonneg hx0.le _)
      have hBterm : (((B0 + 1 : ℕ) : ℝ) / (2 * (L : ℝ)) + 1) ≤
          4 * x ^ ((11 / 20 + ε) / 2) := by
        have h1 : (((B0 + 1 : ℕ) : ℝ)) ≤ 2 * Y + 1 := by push_cast; linarith
        have h2 : (((B0 + 1 : ℕ) : ℝ) / (2 * (L : ℝ))) ≤ 3 * x ^ ((11 / 20 + ε) / 2) := by
          rw [div_le_iff₀ (by positivity : 0 < 2 * (L : ℝ))]
          have hxhalfpos : 0 < x ^ ((11 / 20 + ε) / 2) :=
            Real.rpow_pos_of_pos hx0 _
          nlinarith [h1, hB0le, hLge, hLposR, hxp1, hYdivL, hxhalfpos]
        nlinarith [h2, hxp1]
      have hAterm : (((A0 + 1 : ℕ) : ℝ) / (2 * (L : ℝ)) + 1) ≤
          4 * x ^ ((11 / 20 + ε) / 2) := by
        have h1 : (((A0 + 1 : ℕ) : ℝ)) ≤ Y + 1 := by push_cast; linarith
        have h2 : (((A0 + 1 : ℕ) : ℝ) / (2 * (L : ℝ))) ≤ 2 * x ^ ((11 / 20 + ε) / 2) := by
          rw [div_le_iff₀ (by positivity : 0 < 2 * (L : ℝ))]
          have hxhalfpos : 0 < x ^ ((11 / 20 + ε) / 2) :=
            Real.rpow_pos_of_pos hx0 _
          nlinarith [h1, hA0le, hLge, hLposR, hxp1, hYdivL, hxhalfpos]
        nlinarith [h2, hxp1]
      have hKq : (K : ℝ) * (q : ℝ) ≤ x ^ ((11 / 20 + ε) / 64) * Real.log x ^ A := by
        have hq0 : (0 : ℝ) ≤ q := by exact_mod_cast (Nat.zero_le q)
        have h1 := mul_le_mul hKle hqA hq0
          (Real.rpow_nonneg hx0.le _)
        simpa [mul_comm] using h1
      have hKq33 : (K : ℝ) * (q : ℝ) * x ^ ((11 / 20 + ε) / 2) ≤
          x ^ ((11 / 20 + ε) * (33 / 64)) * Real.log x ^ A := by
        have := mul_le_mul_of_nonneg_right hKq
          (Real.rpow_nonneg hx0.le ((11 / 20 + ε) / 2))
        calc
          (K : ℝ) * (q : ℝ) * x ^ ((11 / 20 + ε) / 2)
              ≤ (x ^ ((11 / 20 + ε) / 64) * Real.log x ^ A) *
                  x ^ ((11 / 20 + ε) / 2) := this
          _ = x ^ ((11 / 20 + ε) * (33 / 64)) * Real.log x ^ A := by
              calc
                (x ^ ((11 / 20 + ε) / 64) * Real.log x ^ A) *
                    x ^ ((11 / 20 + ε) / 2)
                    = (x ^ ((11 / 20 + ε) / 64) *
                        x ^ ((11 / 20 + ε) / 2)) * Real.log x ^ A := by ring
                _ = x ^ ((11 / 20 + ε) * (33 / 64)) * Real.log x ^ A := by
                    rw [mul_comm (x ^ ((11 / 20 + ε) / 64))
                      (x ^ ((11 / 20 + ε) / 2)), hcomb33]
      have hLK : (L : ℝ) * (K : ℝ) ≤ x ^ ((11 / 20 + ε) * (33 / 64)) := by
        have h := mul_le_mul hLle hKle (Nat.cast_nonneg K)
          (Real.rpow_nonneg hx0.le _)
        simpa [hcomb33] using h
      have hK33 : (K : ℝ) ≤ x ^ ((11 / 20 + ε) * (33 / 64)) := by
        refine le_trans hKle ?_
        apply Real.rpow_le_rpow_of_exponent_le hx1
        nlinarith
      have hlogA1 : (1 : ℝ) ≤ Real.log x ^ A := Real.one_le_rpow hlog1 hA.le
      have hmaster : ‖∑ m ∈ Finset.Ioc A0 B0, g m‖ ≤
          200 * x ^ ((11 / 20 + ε) * (33 / 64)) * Real.log x ^ A := by
        have hBq : 4 * (K : ℝ) * (q : ℝ) * ((((B0 + 1 : ℕ) : ℝ) / (2 * (L : ℝ))) + 1)
            ≤ 16 * (x ^ ((11 / 20 + ε) * (33 / 64)) * Real.log x ^ A) := by
          have h := mul_le_mul_of_nonneg_left hBterm (by positivity : 0 ≤ 4 * (K:ℝ) * (q:ℝ))
          nlinarith [h, hKq33]
        have hAq : 4 * (K : ℝ) * (q : ℝ) * ((((A0 + 1 : ℕ) : ℝ) / (2 * (L : ℝ))) + 1)
            ≤ 16 * (x ^ ((11 / 20 + ε) * (33 / 64)) * Real.log x ^ A) := by
          have h := mul_le_mul_of_nonneg_left hAterm (by positivity : 0 ≤ 4 * (K:ℝ) * (q:ℝ))
          nlinarith [h, hKq33]
        have h1 : 4 * (L : ℝ) * (K : ℝ) ≤ 4 * x ^ ((11 / 20 + ε) * (33 / 64)) := by
          linarith [hLK]
        have h2 : (K : ℝ) ≤ x ^ ((11 / 20 + ε) * (33 / 64)) := hK33
        have hlogA1' := hlogA1
        have hXpos := le_of_lt hx33
        nlinarith [hnormIoc, hBq, hAq, h1, h2, hlogA1, hXpos]
      have hlogpos : 0 < Real.log x := by linarith
      have hmain' : 200 * x ^ ((11 / 20 + ε) * (33 / 64)) * Real.log x ^ A ≤
          Y * Real.log x ^ (-A) := by
        have hmul := mul_le_mul_of_nonneg_right hmain
          (Real.rpow_nonneg hlogpos.le (-A))
        have heq : 200 * x ^ ((11 / 20 + ε) * (33 / 64)) * Real.log x ^ (2 * A) *
            Real.log x ^ (-A) =
              200 * x ^ ((11 / 20 + ε) * (33 / 64)) * Real.log x ^ A := by
          have h1 : Real.log x ^ (2 * A) * Real.log x ^ (-A) = Real.log x ^ A := by
            rw [← Real.rpow_add hlogpos]
            congr 1
            ring
          calc
            200 * x ^ ((11 / 20 + ε) * (33 / 64)) * Real.log x ^ (2 * A) *
                Real.log x ^ (-A)
                = 200 * x ^ ((11 / 20 + ε) * (33 / 64)) *
                    (Real.log x ^ (2 * A) * Real.log x ^ (-A)) := by ring
            _ = 200 * x ^ ((11 / 20 + ε) * (33 / 64)) * Real.log x ^ A := by rw [h1]
        rwa [heq] at hmul
      have hCge1 : (1 : ℝ) ≤ max X 2 := le_trans (by norm_num : (1:ℝ) ≤ 2) (le_max_right X 2)
      have hYnn : 0 ≤ Y := (Real.rpow_pos_of_pos hx0 _).le
      have hlognn : 0 ≤ Real.log x ^ (-A) := Real.rpow_nonneg hlogpos.le _
      have hfinal : 200 * x ^ ((11 / 20 + ε) * (33 / 64)) * Real.log x ^ A ≤
          (max X 2 : ℝ) * Y * Real.log x ^ (-A) := by
        nlinarith [hmain', hYnn, hlognn, hCge1]
      simpa [Y] using le_trans hmaster hfinal

  obtain ⟨C, hC⟩ := hleaf h4 h9 (ω := ω) hω hz (B := 1) (ε := ε) (v0 := 0) hε hε8
    (b0 := b0) hbd hchar
    (E := fun (_ _ : ℝ) (q : ℕ) => (∅ : Finset (DirichletCharacter ℂ q))) hcard
    (1 / 2) (by norm_num)
  let cL : ℝ := (11 / 20 + ε) / 4194304
  have hcL : 0 < cL := by
    dsimp [cL]
    apply div_pos hθ
    norm_num
  let M : ℝ := |C| / cL + 1
  have hM1 : 1 ≤ M := by
    dsimp [M]
    have : 0 ≤ |C| / cL := by positivity
    linarith
  have hKfloor : ∀ᶠ x : ℝ in Filter.atTop, x ^ ((11 / 20 + ε) / 64) / 2 ≤ (Kf x : ℝ) := by
    have hge2 : ∀ᶠ x : ℝ in Filter.atTop, (2 : ℝ) ≤ x ^ ((11 / 20 + ε) / 64) :=
      (tendsto_rpow_atTop (by positivity)).eventually (Filter.eventually_ge_atTop 2)
    filter_upwards [hge2, Filter.eventually_ge_atTop (1 : ℝ)] with x h2 hx1
    dsimp [Kf]
    have hx0 : 0 < x := by linarith
    have hfl := Nat.lt_floor_add_one (x ^ ((11 / 20 + ε) / 64))
    linarith
  have hlogbig : ∀ᶠ x : ℝ in Filter.atTop, M ^ 2 < Real.log x :=
    Real.tendsto_log_atTop.eventually (Filter.eventually_gt_atTop _)
  have h48 : ∀ᶠ x : ℝ in Filter.atTop,
      48 * Real.sqrt (Real.log x) ≤ x ^ ((11 / 20 + ε) * (3 / 8)) := by
    have hlog := eventually_const_mul_log_rpow_le_rpow_c4v9m 48 (1 / 2)
      ((11 / 20 + ε) * (3 / 8)) (by norm_num) (by positivity)
    filter_upwards [hlog] with x hx
    have hsqrt : Real.sqrt (Real.log x) = Real.log x ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow _
    rw [hsqrt]
    exact hx
  have hKfacts : ∀ᶠ x : ℝ in Filter.atTop,
      16 ≤ Kf x ∧ 4 ≤ Real.log (Kf x : ℝ) ∧
      ((11 / 20 + ε) / 128) * Real.log x ≤ Real.log (Kf x : ℝ) := by
    filter_upwards [hKfloor, Filter.eventually_ge_atTop (1 : ℝ),
      Real.tendsto_log_atTop.eventually (Filter.eventually_ge_atTop (100000 : ℝ))] with x hKlo hx1 hlogT
    have hx0 : 0 < x := by linarith
    have hθlo : (1 / 2 : ℝ) ≤ 11 / 20 + ε := by norm_num [ε]
    have hθhi : 11 / 20 + ε ≤ 1 := by norm_num [ε]
    have hxpow_ge : (32 : ℝ) ≤ x ^ ((11 / 20 + ε) / 64) := by
      rw [Real.rpow_def_of_pos hx0]
      have hlog32 : Real.log 32 ≤ 31 := by
        have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 32)
        linarith
      have harg : Real.log 32 ≤ Real.log x * ((11 / 20 + ε) / 64) := by nlinarith
      have := Real.exp_le_exp.mpr harg
      simpa [Real.exp_log (by norm_num : (0 : ℝ) < 32)] using this
    have hKge : (16 : ℝ) ≤ (Kf x : ℝ) := by linarith
    have hKpos : (0 : ℝ) < (Kf x : ℝ) := by linarith
    have hlog_ge : Real.log (x ^ ((11 / 20 + ε) / 64) / 2) ≤ Real.log (Kf x : ℝ) :=
      Real.log_le_log (by positivity) hKlo
    have hlogexpr : Real.log (x ^ ((11 / 20 + ε) / 64) / 2) =
        ((11 / 20 + ε) / 64) * Real.log x - Real.log 2 := by
      rw [Real.log_div (by positivity) (by norm_num), Real.log_rpow hx0]
    have hlog2 : Real.log 2 ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
      linarith
    refine ⟨by exact_mod_cast hKge, ?_, ?_⟩
    · nlinarith [hlog_ge, hlogexpr, hlog2, hlogT, hθlo, hθhi]
    · nlinarith [hlog_ge, hlogexpr, hlog2, hlogT, hθlo, hθhi]
  have hsqrt2 : ∀ᶠ x : ℝ in Filter.atTop, (2 : ℝ) ≤ Real.sqrt (Real.log x) := by
    have hlog := Real.tendsto_log_atTop.eventually (Filter.eventually_ge_atTop (4 : ℝ))
    filter_upwards [hlog] with x hx
    exact Real.le_sqrt_of_sq_le (by nlinarith)
  have hQsix : ∀ᶠ x : ℝ in Filter.atTop,
      (sieveQ ε x : ℝ) ≤ x ^ ((11 / 20 + ε) / 16) := by
    filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with x hx1
    have hx0 : 0 < x := by linarith
    have hY1 : 1 ≤ x ^ (11 / 20 + ε) := Real.one_le_rpow hx1 (by positivity)
    have h := LeanLab.BHP1997.DecompC165b.sieveQ_le_sixteenth_power (ε := ε) (x := x) hY1
    have he : (x ^ (11 / 20 + ε)) ^ (1 / 16 : ℝ) = x ^ ((11 / 20 + ε) / 16) := by
      rw [← Real.rpow_mul hx0.le]
      congr 1
      ring
    exact h.trans (le_of_eq he)
  have hpowLlo2 : ∀ᶠ x : ℝ in Filter.atTop,
      x ^ ((11 / 20 + ε) / 2) / 2 ≤ (Lf x : ℝ) := by
    have hge2 : ∀ᶠ x : ℝ in Filter.atTop, (2 : ℝ) ≤ x ^ ((11 / 20 + ε) / 2) :=
      (tendsto_rpow_atTop (by positivity)).eventually (Filter.eventually_ge_atTop 2)
    filter_upwards [hge2, Filter.eventually_ge_atTop (1 : ℝ)] with x h2 hx1
    dsimp [Lf]
    have hx0 : 0 < x := by linarith
    have hfl := Nat.lt_floor_add_one (x ^ ((11 / 20 + ε) / 2))
    linarith
  have hEv : ∀ᶠ x : ℝ in Filter.atTop,
      C ≤ x ∧
      (0 < x ∧ 4 ≤ Lf x ∧ 2 ≤ sieveQ ε x ∧
        8 * (sieveQ ε x : ℝ) ≤ (Lf x : ℝ) ∧
        16 * (Lf x : ℝ) ≤ x ^ (11 / 20 + ε)) ∧
      (8 ≤ sieveQ ε x ∧ 4 * Real.sqrt (Real.log x) ≤ (sieveQ ε x : ℝ) ∧
        32 * (Kf x : ℝ) ≤ (sieveQ ε x : ℝ)) ∧
      (16 ≤ Kf x ∧ 4 ≤ Real.log (Kf x : ℝ) ∧
        ((11 / 20 + ε) / 128) * Real.log x ≤ Real.log (Kf x : ℝ)) ∧
      (2 ≤ Real.sqrt (Real.log x)) ∧
      (48 * Real.sqrt (Real.log x) ≤ x ^ ((11 / 20 + ε) * (3 / 8))) ∧
      (sieveQ ε x : ℝ) ≤ x ^ ((11 / 20 + ε) / 16) ∧
      M ^ 2 < Real.log x ∧
      x ^ ((11 / 20 + ε) / 2) / 2 ≤ (Lf x : ℝ) := by
    filter_upwards [Filter.eventually_ge_atTop C,
      LeanLab.BHP1997.DecompC165d.BlockDiagnostic479.block_scales_eventually hθ,
      sieveQ_lower_eventually_c4v9m hθ, hKfacts, hsqrt2, h48, hQsix, hlogbig, hpowLlo2]
      with x hxC hsc hQlow hKf hsq h48x hQsixx hlogb hxLlo
    have hsc' : 0 < x ∧ 4 ≤ Lf x ∧ 2 ≤ sieveQ ε x ∧
        8 * (sieveQ ε x : ℝ) ≤ (Lf x : ℝ) ∧
        16 * (Lf x : ℝ) ≤ x ^ (11 / 20 + ε) := by
      simpa [Lf] using hsc
    exact ⟨hxC, hsc', hQlow, hKf, hsq, h48x, hQsixx, hlogb, hxLlo⟩
  obtain ⟨x, hxall⟩ := Filter.eventually_atTop.mp hEv
  obtain ⟨hxC, hsc, hQlow, hKf, hsq, h48x, hQsix, hlogb, hxLlo⟩ := hxall x le_rfl
  obtain ⟨hx0, hL4, hQ2, hQL, hLY⟩ := hsc
  obtain ⟨hQ8nat, hQsqrt, hQK⟩ := hQlow
  obtain ⟨hK16nat, hlogK4, hlogKlower⟩ := hKf
  let n : ℕ := ⌈Real.sqrt (Real.log x)⌉₊
  let q : ℕ := 2 ^ (Nat.log 2 n).succ
  have hlogx_pos : 0 < Real.log x := by
    have hMsq : 0 ≤ M ^ 2 := sq_nonneg M
    linarith
  have hn2 : 2 ≤ n := by
    have hle : Real.sqrt (Real.log x) ≤ (n : ℝ) := Nat.le_ceil _
    have : (2 : ℝ) ≤ (n : ℝ) := le_trans hsq hle
    exact_mod_cast this
  have hn_lt_q : n < q := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) n
  have hq_gt_sqrt : Real.sqrt (Real.log x) < (q : ℝ) := by
    have hle : Real.sqrt (Real.log x) ≤ (n : ℝ) := Nat.le_ceil _
    exact lt_of_le_of_lt hle (by exact_mod_cast hn_lt_q)
  have hq_le4 : (q : ℝ) ≤ 4 * Real.sqrt (Real.log x) := by
    have hnpos : n ≠ 0 := by omega
    have hpow := Nat.pow_log_le_self 2 hnpos
    have hq_le2n : q ≤ 2 * n := by
      dsimp [q]
      rw [pow_succ]
      nlinarith
    have hceil_lt := Nat.ceil_lt_add_one (show 0 ≤ Real.sqrt (Real.log x) by positivity)
    have hn_le : (n : ℝ) ≤ 2 * Real.sqrt (Real.log x) := by
      linarith [hceil_lt, hsq]
    have hq_le2nR : (q : ℝ) ≤ 2 * (n : ℝ) := by exact_mod_cast hq_le2n
    nlinarith
  have hq3 : 3 ≤ q := by
    have hlog2n : 1 ≤ Nat.log 2 n := by
      apply Nat.le_log_of_pow_le (by norm_num : 1 < 2)
      simpa using hn2
    dsimp [q]
    have hpow : 2 ^ 2 ≤ 2 ^ (Nat.log 2 n).succ :=
      Nat.pow_le_pow_right (by norm_num) (by omega)
    norm_num at hpow
    omega
  have hqQ : q ≤ sieveQ ε x := by
    have hqQr : (q : ℝ) ≤ (sieveQ ε x : ℝ) := le_trans hq_le4 hQsqrt
    exact_mod_cast hqQr
  have hqA' : Real.log x ^ (1 / 2 : ℝ) < (q : ℝ) := by
    rw [Real.sqrt_eq_rpow] at hq_gt_sqrt
    exact hq_gt_sqrt
  let Y : ℝ := x ^ (11 / 20 + ε)
  let Q : ℝ := (sieveQ ε x : ℝ)
  let Z : ℝ := (q : ℝ) * Q
  have hYpos : 0 < Y := Real.rpow_pos_of_pos hx0 _
  have hQpos : 0 < Q := by
    have h8 : (8 : ℝ) ≤ (sieveQ ε x : ℝ) := by exact_mod_cast hQ8nat
    have : (8 : ℝ) ≤ Q := by simpa [Q] using h8
    linarith
  have hQeq : Q = (sieveQ ε x : ℝ) := rfl
  have hZpos : 0 < Z := by
    apply mul_pos
    · exact_mod_cast (by omega : 0 < q)
    · exact hQpos
  have hZ8 : (8 : ℝ) ≤ Z := by
    have hq4 : (4 : ℝ) ≤ q := by exact_mod_cast (by omega : 4 ≤ q)
    have h2 : (2 : ℝ) ≤ (sieveQ ε x : ℝ) := by exact_mod_cast hQ2
    have hQ2' : (2 : ℝ) ≤ Q := by simpa [Q] using h2
    nlinarith
  have hKleX : (Kf x : ℝ) ≤ x ^ ((11 / 20 + ε) / 64) := by
    dsimp [Kf]
    exact Nat.floor_le (Real.rpow_nonneg hx0.le _)
  have hKpos : 0 < Kf x := by omega
  have hKZ : (Kf x : ℝ) ≤ Z / 32 := by
    have h1 : 32 * (Kf x : ℝ) ≤ Q := by simpa [Q] using hQK
    have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast (by omega : 1 ≤ q)
    have hle : (Kf x : ℝ) ≤ Q / 32 := by linarith
    dsimp [Z]
    have heq : (q : ℝ) * Q / 32 = (q : ℝ) * (Q / 32) := by ring
    rw [heq]
    exact le_trans hle (le_mul_of_one_le_left (by positivity) hq1)
  have hZ3 : 3 * Z < (Lf x : ℝ) := by
    have hLlo : x ^ ((11 / 20 + ε) / 2) / 2 ≤ (Lf x : ℝ) := hxLlo
    have hQle : Q ≤ x ^ ((11 / 20 + ε) / 16) := by simpa [Q] using hQsix
    have hZle : Z ≤ 4 * Real.sqrt (Real.log x) * x ^ ((11 / 20 + ε) / 16) := by
      dsimp [Z]
      exact mul_le_mul hq_le4 hQle (le_of_lt hQpos) (by positivity)
    have hx16pos : (0 : ℝ) < x ^ ((11 / 20 + ε) / 16) :=
      Real.rpow_pos_of_pos hx0 _
    have hx64ge : (16 : ℝ) ≤ x ^ ((11 / 20 + ε) / 64) := by
      have h1 : (Kf x : ℝ) ≤ x ^ ((11 / 20 + ε) / 64) := hKleX
      have : (16 : ℝ) ≤ (Kf x : ℝ) := by exact_mod_cast hK16nat
      linarith
    have hx16ge2 : (2 : ℝ) ≤ x ^ ((11 / 20 + ε) / 16) := by
      have he : x ^ ((11 / 20 + ε) / 16) =
          (x ^ ((11 / 20 + ε) / 64)) ^ 4 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hx0.le]
        congr 1
        ring
      rw [he]
      nlinarith
    have h3Z : 3 * Z ≤ 12 * Real.sqrt (Real.log x) * x ^ ((11 / 20 + ε) / 16) := by
      nlinarith [hZle]
    have h12sqrt : 12 * Real.sqrt (Real.log x) ≤
        x ^ ((11 / 20 + ε) * (3 / 8)) := by linarith [h48x]
    have hprod : 12 * Real.sqrt (Real.log x) * x ^ ((11 / 20 + ε) / 16) ≤
        x ^ ((11 / 20 + ε) * (7 / 16)) := by
      calc
        12 * Real.sqrt (Real.log x) * x ^ ((11 / 20 + ε) / 16)
            ≤ x ^ ((11 / 20 + ε) * (3 / 8)) * x ^ ((11 / 20 + ε) / 16) :=
              mul_le_mul_of_nonneg_right h12sqrt hx16pos.le
        _ = x ^ ((11 / 20 + ε) * (7 / 16)) := by
            rw [← Real.rpow_add hx0]
            congr 1
            ring
    have hsmall : x ^ ((11 / 20 + ε) * (7 / 16)) <
        x ^ ((11 / 20 + ε) / 2) / 2 := by
      have he : x ^ ((11 / 20 + ε) / 2) =
          x ^ ((11 / 20 + ε) * (7 / 16)) * x ^ ((11 / 20 + ε) / 16) := by
        rw [← Real.rpow_add hx0]
        congr 1
        ring
      have hpos7 : 0 < x ^ ((11 / 20 + ε) * (7 / 16)) :=
        Real.rpow_pos_of_pos hx0 _
      rw [he]
      nlinarith [hx16ge2, hpos7]
    linarith
  have hzlo : ((q : ℝ) * (sieveQ ε x : ℝ)) / (6 * x ^ (11 / 20 + ε)) ≤ Z / Y := by
    have hxθpos : 0 < x ^ (11 / 20 + ε) := Real.rpow_pos_of_pos hx0 _
    have hbase : 0 ≤ (q : ℝ) * (sieveQ ε x : ℝ) := by positivity
    have hYeq : x ^ (11 / 20 + ε) = Y := rfl
    have heq : ((q : ℝ) * (sieveQ ε x : ℝ)) / (6 * x ^ (11 / 20 + ε)) =
        (1 / 6) * (((q : ℝ) * (sieveQ ε x : ℝ)) / x ^ (11 / 20 + ε)) := by
      field_simp
    have hle : (1 / 6 : ℝ) * (((q : ℝ) * (sieveQ ε x : ℝ)) / x ^ (11 / 20 + ε)) ≤
        ((q : ℝ) * (sieveQ ε x : ℝ)) / x ^ (11 / 20 + ε) := by
      have hnn : 0 ≤ ((q : ℝ) * (sieveQ ε x : ℝ)) / x ^ (11 / 20 + ε) := by positivity
      nlinarith
    have hZY : ((q : ℝ) * (sieveQ ε x : ℝ)) / x ^ (11 / 20 + ε) = Z / Y := rfl
    calc
      ((q : ℝ) * (sieveQ ε x : ℝ)) / (6 * x ^ (11 / 20 + ε))
          = (1 / 6) * (((q : ℝ) * (sieveQ ε x : ℝ)) / x ^ (11 / 20 + ε)) := heq
      _ ≤ ((q : ℝ) * (sieveQ ε x : ℝ)) / x ^ (11 / 20 + ε) := hle
      _ = Z / Y := hZY
  have hzhi : Z / Y ≤ 6 * (q : ℝ) * (sieveQ ε x : ℝ) / x ^ (11 / 20 + ε) := by
    have heq : 6 * (q : ℝ) * (sieveQ ε x : ℝ) / x ^ (11 / 20 + ε) = 6 * (Z / Y) := by
      dsimp [Z, Y]
      ring
    rw [heq]
    have hnn : 0 ≤ Z / Y := by positivity
    nlinarith
  have hzhalf : Z / Y ≤ 1 / 2 := by
    have hLY' : 16 * (Lf x : ℝ) ≤ Y := by simpa [Y] using hLY
    have hZleY : 2 * Z ≤ Y := by linarith [hZ3, hLY']
    rw [div_le_iff₀ hYpos]
    linarith
  have hu := hC x hxC q (by omega) hqQ hqA' (by omega) (Z / Y) hzlo hzhi hzhalf
  let f : DirichletCharacter ℂ q → ℝ := fun χ =>
    ∫ y in (Y / 2)..(3 * Y),
      ‖∑ m ∈ (rightInterval ε x).filter
          (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + y * (Z / Y)),
        (((b0 x m : ℂ) * χ (m : ZMod q) -
          Thm2.delta χ * (0 : ℝ) / Real.log Y))‖ ^ 2
  have hu' : (∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)) \
        (fun (_ : ℝ) (_ : ℝ) (q : ℕ) => (∅ : Finset (DirichletCharacter ℂ q))) (1/2) x q, f χ) ≤
      C * ((q : ℝ) * (sieveQ ε x : ℝ)) ^ 2 * x ^ (11 / 20 + ε) *
        Real.log x ^ (-(1 / 2) : ℝ) := by
    simpa [f, Q, Y] using hu
  have hsum_eq : (∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)) \
        (fun (_ : ℝ) (_ : ℝ) (q : ℕ) => (∅ : Finset (DirichletCharacter ℂ q))) (1/2) x q, f χ) =
      ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)), f χ := by
    simp
  have hnonneg : ∀ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)), 0 ≤ f χ := by
    intro χ _
    apply intervalIntegral.integral_nonneg (by linarith [hYpos])
    intro y hy
    positivity
  have hsingle : f 1 ≤ ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)), f χ :=
    Finset.single_le_sum hnonneg (Finset.mem_univ 1)
  have hunit : ∀ m : ℕ, IsUnit (m : ZMod q) ↔ Odd m := by
    intro m
    rw [ZMod.isUnit_iff_coprime m q]
    have hqpow : q = 2 ^ (Nat.log 2 n).succ := rfl
    rw [hqpow, Nat.coprime_pow_right_iff (Nat.succ_pos _), Nat.coprime_two_right]
  have hone : ∀ m : ℕ, (1 : DirichletCharacter ℂ q) (m : ZMod q) =
      if Odd m then (1 : ℂ) else 0 := by
    intro m
    by_cases h : IsUnit (m : ZMod q)
    · rw [if_pos ((hunit m).mp h)]
      exact MulChar.one_apply h
    · rw [if_neg (mt (hunit m).mpr h)]
      exact MulChar.map_nonunit (1 : DirichletCharacter ℂ q) h
  have hf1 : Z ^ 2 * Y * Real.log (Kf x : ℝ) / 32768 ≤ f 1 := by
    have hint := weighted_block_moment_lowerZ_c4v9m (Y := Y) (Z := Z) (L := Lf x) (K := Kf x)
      hYpos hL4 hZ8 hZ3 (by simpa [Y] using hLY) hK16nat hlogK4 hKZ
    have hf_eq : f 1 =
        ∫ y in (Y / 2)..(3 * Y),
          ‖∑ m ∈ (Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊).filter
              (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + y * (Z / Y) ∧ Odd m),
            (((LeanLab.BHP1997.DecompC165d.BlockDiagnostic479.blockSign (Lf x) m *
              (∑ d ∈ Finset.Icc 1 (Kf x), if d ∣ m then (1 : ℝ) else 0) : ℝ) : ℂ))‖ ^ 2 := by
      dsimp [f]
      apply intervalIntegral.integral_congr
      intro y hy
      dsimp only
      have hS : (rightInterval ε x).filter
          (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + y * (Z / Y)) =
          (Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊).filter
          (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + y * (Z / Y)) := by
        simp [rightInterval, Y]
      rw [hS]
      refine congrArg (fun z : ℂ => ‖z‖ ^ 2) ?_
      have hL : (∑ m ∈ (Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊).filter
            (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + y * (Z / Y)),
          (↑(b0 x m) * (1 : DirichletCharacter ℂ q) (m : ZMod q) -
            Thm2.delta (1 : DirichletCharacter ℂ q) * (0 : ℂ) / (Real.log Y : ℂ))) =
          ∑ m ∈ (Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊).filter
            (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + y * (Z / Y)),
            (if Odd m then
              (((LeanLab.BHP1997.DecompC165d.BlockDiagnostic479.blockSign (Lf x) m *
                (∑ d ∈ Finset.Icc 1 (Kf x), if d ∣ m then (1 : ℝ) else 0) : ℝ) : ℂ))
            else 0) := by
        apply Finset.sum_congr rfl
        intro m hm
        have hm1 : m ≠ 0 := by
          have hmIoc := (Finset.mem_filter.mp hm).1
          have h1 := (Finset.mem_Ioc.mp hmIoc).1
          omega
        have hχ := hone m
        have hd1 : Thm2.delta (1 : DirichletCharacter ℂ q) = 1 := by
          dsimp [Thm2.delta]; simp
        rw [hχ, hd1]
        by_cases hOdd : Odd m
        · have h1 : (1 : DirichletCharacter ℂ q) (m : ZMod q) = 1 := by
            rw [hχ, if_pos hOdd]
          simp [b0, hm1, hOdd, h1]
        · have h1 : (1 : DirichletCharacter ℂ q) (m : ZMod q) = 0 := by
            rw [hχ, if_neg hOdd]
          simp [b0, hm1, hOdd, h1]
      rw [hL]
      rw [sum_filter_odd_ite_c4v9m (S := Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊)
        (p := fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + y * (Z / Y))
        (f := fun m : ℕ =>
          (((LeanLab.BHP1997.DecompC165d.BlockDiagnostic479.blockSign (Lf x) m *
            (∑ d ∈ Finset.Icc 1 (Kf x), if d ∣ m then (1 : ℝ) else 0) : ℝ) : ℂ)))]
      congr 1
      ext m
      simp only [Finset.mem_filter]
      tauto
    rw [hf_eq]
    exact hint
  have h_lower : Z ^ 2 * Y * Real.log (Kf x : ℝ) / 32768 ≤
      ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)), f χ := le_trans hf1 hsingle
  have h_upper : Z ^ 2 * Y * Real.log (Kf x : ℝ) / 32768 ≤
      C * ((q : ℝ) * (sieveQ ε x : ℝ)) ^ 2 * x ^ (11 / 20 + ε) *
        Real.log x ^ (-(1 / 2) : ℝ) := by
    refine le_trans h_lower ?_
    rwa [hsum_eq] at hu'
  have hscale_pos : 0 < Z ^ 2 * Y := by positivity
  have hlogKexpr : Real.log x ^ (-(1 / 2) : ℝ) = (Real.sqrt (Real.log x))⁻¹ := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_neg hlogx_pos.le (1 / 2)
  have hlower2 : cL * (Z ^ 2 * Y) * Real.log x ≤ Z ^ 2 * Y * Real.log (Kf x : ℝ) / 32768 := by
    have h1 := hlogKlower
    have h2 : Real.log (Kf x : ℝ) / 32768 ≥ cL * Real.log x := by
      dsimp [cL]
      have hdiv : (11 / 20 + ε) / 128 / 32768 = (11 / 20 + ε) / 4194304 := by norm_num
      nlinarith [h1]
    have hZ2Y : 0 ≤ Z ^ 2 * Y := by positivity
    nlinarith [mul_le_mul_of_nonneg_left h2 hZ2Y]
  have hZQ : Z ^ 2 * Y = (q : ℝ) ^ 2 * (Q ^ 2 * Y) := by
    dsimp [Z]; ring
  have hupper2 : C * ((q : ℝ) * (sieveQ ε x : ℝ)) ^ 2 * x ^ (11 / 20 + ε) *
        Real.log x ^ (-(1 / 2) : ℝ) ≤
      |C| * (Z ^ 2 * Y) * (Real.sqrt (Real.log x))⁻¹ := by
    have hCabs : C ≤ |C| := le_abs_self C
    have hb : 0 ≤ (Z ^ 2 * Y) * (Real.sqrt (Real.log x))⁻¹ := by positivity
    calc
      C * ((q : ℝ) * (sieveQ ε x : ℝ)) ^ 2 * x ^ (11 / 20 + ε) *
          Real.log x ^ (-(1 / 2) : ℝ)
          = C * ((Z ^ 2 * Y) * (Real.sqrt (Real.log x))⁻¹) := by
            rw [hlogKexpr]
            dsimp [Z, Y]
            ring
      _ ≤ |C| * ((Z ^ 2 * Y) * (Real.sqrt (Real.log x))⁻¹) :=
            mul_le_mul_of_nonneg_right hCabs hb
      _ = |C| * (Z ^ 2 * Y) * (Real.sqrt (Real.log x))⁻¹ := by ring
  have hcomb : cL * (Z ^ 2 * Y) * Real.log x ≤
      |C| * (Z ^ 2 * Y) * (Real.sqrt (Real.log x))⁻¹ := by
    linarith [h_lower, h_upper, hupper2, hlower2]
  have hcancel : cL * Real.log x ≤ |C| * (Real.sqrt (Real.log x))⁻¹ := by
    exact (mul_le_mul_iff_left₀ hscale_pos).mp (by
      convert hcomb using 1 <;> ring)
  have hsqrtsq : Real.sqrt (Real.log x) ^ 2 = Real.log x :=
    Real.sq_sqrt hlogx_pos.le
  have hsqrt_gt_M : M < Real.sqrt (Real.log x) := by
    apply Real.lt_sqrt_of_sq_lt
    exact hlogb
  have hsqrt_pos : 0 < Real.sqrt (Real.log x) :=
    Real.sqrt_pos.mpr hlogx_pos
  have hcontra : |C| < cL * Real.log x * Real.sqrt (Real.log x) := by
    have h3 : |C| < cL * M := by
      dsimp [M]
      have hcl : 0 < cL := hcL
      have : cL * (|C| / cL) = |C| := by field_simp
      nlinarith
    have h4 : cL * M < cL * Real.log x * Real.sqrt (Real.log x) := by
      have hloggtM : M < Real.log x := by
        have hMsq : M ^ 2 < Real.log x := hlogb
        have hMsq_ge : M ≤ M ^ 2 := by nlinarith [hM1]
        linarith
      have hloggt1 : (1 : ℝ) ≤ Real.log x := by linarith [hM1, hloggtM]
      have hsgt1 : (1 : ℝ) ≤ Real.sqrt (Real.log x) := by linarith [hM1, hsqrt_gt_M]
      have hprod_gt : M < Real.log x * Real.sqrt (Real.log x) := by
        have h1 : Real.sqrt (Real.log x) ≤ Real.log x * Real.sqrt (Real.log x) := by
          nlinarith [hloggt1, hsqrt_pos]
        linarith
      nlinarith [hprod_gt, hcL]
    linarith
  have hmain2 : cL * Real.log x * Real.sqrt (Real.log x) ≤ |C| := by
    have h := mul_le_mul_of_nonneg_right hcancel hsqrt_pos.le
    have he : |C| * (Real.sqrt (Real.log x))⁻¹ * Real.sqrt (Real.log x) = |C| := by
      field_simp [hsqrt_pos.ne']
    rwa [he] at h
  linarith [hcontra, hmain2]

end LeanLab.BHP1997.DecompF8562
