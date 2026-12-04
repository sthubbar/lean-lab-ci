/-
Split of `leaf_solution_count_succ` of `KarLemma1Next`, the induction step `l` to `l + 1` of
Vinogradov's mean value theorem in the counting form, as Karacuba cites it for Lemma 1 on p. 243
of Trudy Mat. Inst. Steklov 112 (1971), his reference [1], Vinogradov.

The split is by the size of `P` against the constant `(20 n)^(m+1)` of the conclusion.

* `s5_count_succ_trivial`: PROVED. For `P < (20 n)^(m+1)` the conclusion follows from the
  trivial count, the number of pairs `(x, y)` is at most `P^(2 b)`, since the excess factor
  `P^(N (1 - (1 - 1/n)^(m+1)))` with `N = n(n+1)/2` is then below `(20 n)^(N (m+1))`.
  No use of the hypothesis at `m`.
* `leaf_solution_count_succ_large`: LEAF, the range `P ≥ (20 n)^(m+1)`, where the recursive
  inequality of Vinogradov's method passing from `J_b` to `J_(b+n)` is really needed.
* `leaf_solution_count_succ_of_leaves`: the statement of `leaf_solution_count_succ` verbatim,
  proved from the two, with a `type_of%` twin.

AI wrote the Lean code. Binary Goldbach is OPEN.
-/
import LeanLab.ExceptionalSet.KarLemma1Next

namespace LeanLab.ExceptionalSet.U1539.KaracubaSplit

open LeanLab.ExceptionalSet.U1539

open Classical

/-- PROVED. The trivial range of the induction step: for `0 < P < (20 n)^(m+1)` the number of
pairs is at most `P^(2 b)` with `b = n (m + 1) + [n(n+1)/4 + 1]`, which is below the right side
of Karacuba's Lemma 1 at `l = m + 1`, p. 243. -/
theorem s5_count_succ_trivial (n : ℕ) (hn : 12 ≤ n) (m : ℕ) (P : ℕ) (hP : 0 < P)
    (hsmall : (P : ℝ) < (20 * n : ℝ) ^ (m + 1)) :
        ∑ x : Fin (n * (m + 1) + (⌊((n * (n + 1) : ℕ) : ℝ) / 4 + 1⌋₊)) → Fin P,
          ∑ y : Fin (n * (m + 1) + (⌊((n * (n + 1) : ℕ) : ℝ) / 4 + 1⌋₊)) → Fin P,
            (if (∀ j : Fin n,
                ∑ i : Fin (n * (m + 1) + (⌊((n * (n + 1) : ℕ) : ℝ) / 4 + 1⌋₊)), (((x i).val + 1 : ℕ) : ℝ) ^ ((j : ℕ) + 1)
                  = ∑ i : Fin (n * (m + 1) + (⌊((n * (n + 1) : ℕ) : ℝ) / 4 + 1⌋₊)), (((y i).val + 1 : ℕ) : ℝ) ^ ((j : ℕ) + 1))
              then (1 : ℝ) else 0)
        < (20 * n : ℝ) ^ (((n * (n + 1) : ℕ) : ℝ) / 2 * ((m + 1 : ℕ) : ℝ)) *
            ((P : ℝ) ^ (((n * (n + 1) : ℕ) : ℝ) / 2 * (1 - 1 / (n : ℝ)) ^ (m + 1)) *
             (P : ℝ) ^ ((2 * (n * (m + 1) + (⌊((n * (n + 1) : ℕ) : ℝ) / 4 + 1⌋₊)) : ℝ) - ((n * (n + 1) : ℕ) : ℝ) / 2)) := by
  set k := ⌊((n * (n + 1) : ℕ) : ℝ) / 4 + 1⌋₊ with hk
  set N : ℝ := ((n * (n + 1) : ℕ) : ℝ) / 2 with hN
  set D : ℝ := (1 - 1 / (n : ℝ)) ^ (m + 1) with hD
  have hnR : (12 : ℝ) ≤ n := by exact_mod_cast hn
  have hN0 : 0 < N := by rw [hN]; push_cast; positivity
  have hD0 : 0 < D := by
    rw [hD]; apply pow_pos
    have : 1 / (n : ℝ) < 1 := by rw [div_lt_one (by linarith)]; linarith
    linarith
  have hD1 : D ≤ 1 := by
    rw [hD]; apply pow_le_one₀
    · have : 1 / (n : ℝ) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
      linarith
    · have : 0 ≤ 1 / (n : ℝ) := by positivity
      linarith
  have hPR : (1 : ℝ) ≤ P := by exact_mod_cast hP
  have hP0 : (0 : ℝ) < P := by linarith
  -- trivial bound on the left side
  have hL : (∑ x : Fin (n * (m + 1) + k) → Fin P, ∑ y : Fin (n * (m + 1) + k) → Fin P,
      (if (∀ j : Fin n,
          ∑ i : Fin (n * (m + 1) + k), (((x i).val + 1 : ℕ) : ℝ) ^ ((j : ℕ) + 1)
            = ∑ i : Fin (n * (m + 1) + k), (((y i).val + 1 : ℕ) : ℝ) ^ ((j : ℕ) + 1))
        then (1 : ℝ) else 0)) ≤ (P : ℝ) ^ (((2 * (n * (m + 1) + k) : ℕ) : ℝ)) := by
    calc _ ≤ ∑ x : Fin (n * (m + 1) + k) → Fin P, ∑ y : Fin (n * (m + 1) + k) → Fin P, (1 : ℝ) := by
          apply Finset.sum_le_sum; intro x _; apply Finset.sum_le_sum; intro y _
          split_ifs <;> norm_num
      _ = (P : ℝ) ^ (((2 * (n * (m + 1) + k) : ℕ) : ℝ)) := by
          rw [Real.rpow_natCast]
          simp [Finset.card_univ]
          ring
  refine lt_of_le_of_lt hL ?_
  have hexp : ((2 * (n * (m + 1) + k) : ℕ) : ℝ) = N * D + ((2 * (n * (m + 1) + k) : ℝ) - N) + (N - N * D) := by
    push_cast; ring
  rw [hexp, Real.rpow_add hP0, Real.rpow_add hP0]
  have hC : (P : ℝ) ^ (N - N * D) < (20 * n : ℝ) ^ (N * ((m + 1 : ℕ) : ℝ)) := by
    calc (P : ℝ) ^ (N - N * D) ≤ (P : ℝ) ^ N := by
          apply Real.rpow_le_rpow_of_exponent_le hPR; nlinarith
      _ < ((20 * n : ℝ) ^ (m + 1)) ^ N := Real.rpow_lt_rpow hP0.le hsmall hN0
      _ = (20 * n : ℝ) ^ (N * ((m + 1 : ℕ) : ℝ)) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), mul_comm (((m + 1 : ℕ) : ℝ)) N]
  have hpos : 0 < (P : ℝ) ^ (N * D) * (P : ℝ) ^ ((2 * (n * (m + 1) + k) : ℝ) - N) := by positivity
  have := mul_lt_mul_of_pos_left hC hpos
  calc (P : ℝ) ^ (N * D) * (P : ℝ) ^ ((2 * (n * (m + 1) + k) : ℝ) - N) * (P : ℝ) ^ (N - N * D)
      = (P : ℝ) ^ (N * D) * (P : ℝ) ^ ((2 * (n * (m + 1) + k) : ℝ) - N) * (P : ℝ) ^ (N - N * D) := rfl
    _ < (P : ℝ) ^ (N * D) * (P : ℝ) ^ ((2 * (n * (m + 1) + k) : ℝ) - N) * (20 * n : ℝ) ^ (N * ((m + 1 : ℕ) : ℝ)) := this
    _ = _ := by ring


/-- The trivial pair count lies below the Lemma 1 bound whenever its power budget holds,
including some of the large range. This is an auxiliary comparison, not the recursion. -/
theorem s5_count_succ_power_budget (n m P b : ℕ) (hn : 12 ≤ n) (hP : 0 < P)
    (hbudget : (P : ℝ) ^ (1 - (1 - 1 / (n : ℝ)) ^ (m + 1))
      < (20 * n : ℝ) ^ (m + 1)) :
    (P : ℝ) ^ (((2 * b : ℕ) : ℝ))
      < (20 * n : ℝ) ^ (((n * (n + 1) : ℕ) : ℝ) / 2 * ((m + 1 : ℕ) : ℝ)) *
        ((P : ℝ) ^ (((n * (n + 1) : ℕ) : ℝ) / 2 * (1 - 1 / (n : ℝ)) ^ (m + 1)) *
          (P : ℝ) ^ ((2 * b : ℝ) - ((n * (n + 1) : ℕ) : ℝ) / 2)) := by
  set N : ℝ := ((n * (n + 1) : ℕ) : ℝ) / 2 with hN
  set D : ℝ := (1 - 1 / (n : ℝ)) ^ (m + 1) with hD
  have hP0 : (0 : ℝ) < P := by exact_mod_cast hP
  have hnR : (12 : ℝ) ≤ n := by exact_mod_cast hn
  have hN0 : 0 < N := by rw [hN]; push_cast; positivity
  have hexp : ((2 * b : ℕ) : ℝ)
      = N * D + ((2 * b : ℝ) - N) + N * (1 - D) := by
    push_cast
    ring
  rw [hexp, Real.rpow_add hP0, Real.rpow_add hP0]
  have hC : (P : ℝ) ^ (N * (1 - D))
      < (20 * n : ℝ) ^ (N * ((m + 1 : ℕ) : ℝ)) := by
    calc
      _ = ((P : ℝ) ^ (1 - D)) ^ N := by
        rw [← Real.rpow_mul hP0.le, mul_comm]
      _ < ((20 * n : ℝ) ^ (m + 1)) ^ N :=
        Real.rpow_lt_rpow (by positivity) hbudget hN0
      _ = _ := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
        congr 1
        ring
  have hpos : 0 < (P : ℝ) ^ (N * D) * (P : ℝ) ^ ((2 * b : ℝ) - N) := by positivity
  calc
    _ < ((P : ℝ) ^ (N * D) * (P : ℝ) ^ ((2 * b : ℝ) - N)) *
        (20 * n : ℝ) ^ (N * ((m + 1 : ℕ) : ℝ)) :=
      mul_lt_mul_of_pos_left hC hpos
    _ = _ := by ring

example :
    (13824000 : ℝ) ^ (1 - (1 - 1 / (12 : ℝ)) ^ (1 + 1 : ℕ))
      < (20 * 12 : ℝ) ^ (1 + 1 : ℕ) := by
  rw [show (13824000 : ℝ) = (240 : ℝ) ^ (3 : ℝ) by
    norm_num [Real.rpow_natCast]]
  rw [← Real.rpow_mul (by norm_num)]
  conv_rhs => rw [← Real.rpow_natCast]
  rw [show (20 * 12 : ℝ) = 240 by norm_num]
  apply Real.rpow_lt_rpow_of_exponent_lt <;> norm_num

/-- Translation of the power sum equations: equal moments of degree at most `k` stay equal
after shifting every variable by a constant. -/
private lemma s5_translate_moments {ι : Type*} [Fintype ι] (u v : ι → ℝ) (c : ℝ) (k : ℕ)
    (h : ∀ t ≤ k, ∑ i, u i ^ t = ∑ i, v i ^ t) :
    ∑ i, (u i + c) ^ k = ∑ i, (v i + c) ^ k := by
  simp only [add_pow]
  rw [Finset.sum_comm, Finset.sum_comm (s := Finset.univ)]
  apply Finset.sum_congr rfl
  intro t ht
  simp_rw [← Finset.sum_mul, h t (by simpa using Finset.mem_range.mp ht)]

/-- Shifting every variable by one preserves, and reflects, the system of power sum
equations of degrees `1` to `n`. -/
private lemma s5_shift_iff {ι : Type*} [Fintype ι] (u v : ι → ℕ) (n : ℕ) :
    (∀ j : Fin n, ∑ i, (((u i + 1 : ℕ) : ℝ) ^ ((j : ℕ) + 1))
        = ∑ i, (((v i + 1 : ℕ) : ℝ) ^ ((j : ℕ) + 1))) ↔
    (∀ j : Fin n, ∑ i, ((u i : ℝ) ^ ((j : ℕ) + 1))
        = ∑ i, ((v i : ℝ) ^ ((j : ℕ) + 1))) := by
  constructor
  · intro h j
    have hh : ∀ t ≤ (j : ℕ) + 1,
        ∑ i, (((u i : ℝ) + 1) ^ t) = ∑ i, (((v i : ℝ) + 1) ^ t) := by
      intro t ht
      cases t with
      | zero => simp
      | succ s =>
          have hs : s < n := by have := j.isLt; omega
          have := h ⟨s, hs⟩
          simpa only [Nat.cast_add, Nat.cast_one] using this
    have hstep := s5_translate_moments (fun i => (u i : ℝ) + 1) (fun i => (v i : ℝ) + 1)
      (-1) ((j : ℕ) + 1) hh
    simpa using hstep
  · intro h j
    have hh : ∀ t ≤ (j : ℕ) + 1,
        ∑ i, ((u i : ℝ) ^ t) = ∑ i, ((v i : ℝ) ^ t) := by
      intro t ht
      cases t with
      | zero => simp
      | succ s =>
          have hs : s < n := by have := j.isLt; omega
          exact h ⟨s, hs⟩
    have hstep := s5_translate_moments (fun i => (u i : ℝ)) (fun i => (v i : ℝ))
      1 ((j : ℕ) + 1) hh
    simpa only [Nat.cast_add, Nat.cast_one] using hstep

/-- The integer power sum vector vanishes exactly when the real moments of degrees
`1` to `n` agree. -/
private lemma powerSumVector_eq_iff (n b P : ℕ) (x y : Fin b → Fin P) :
    powerSumVector n x = powerSumVector n y ↔
      ∀ j : Fin n, ∑ i : Fin b, ((x i).val : ℝ) ^ ((j : ℕ) + 1)
        = ∑ i : Fin b, ((y i).val : ℝ) ^ ((j : ℕ) + 1) := by
  constructor
  · intro h j
    have h' := congrFun h j
    simp only [powerSumVector] at h'
    have h2 : ((∑ i : Fin b, (x i).val ^ ((j : ℕ) + 1) : ℕ) : ℝ)
        = ((∑ i : Fin b, (y i).val ^ ((j : ℕ) + 1) : ℕ) : ℝ) := by exact_mod_cast h'
    simpa only [Nat.cast_sum, Nat.cast_pow] using h2
  · intro h
    funext j
    simp only [powerSumVector]
    apply Nat.cast_injective (R := ℝ)
    simp only [Nat.cast_sum, Nat.cast_pow]
    exact h j

/-- The count of equal power sum pairs written with the interval `1, ..., P` agrees with
`intervalPowerMoment`, which uses the interval `0, ..., P - 1`. -/
private lemma s5_count_shift_eq (n b P : ℕ) :
    (∑ x : Fin b → Fin P, ∑ y : Fin b → Fin P,
      (if (∀ j : Fin n,
          ∑ i : Fin b, (((x i).val + 1 : ℕ) : ℝ) ^ ((j : ℕ) + 1)
            = ∑ i : Fin b, (((y i).val + 1 : ℕ) : ℝ) ^ ((j : ℕ) + 1))
        then (1 : ℝ) else 0))
      = intervalPowerMoment n P b := by
  rw [intervalPowerMoment]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  have hc := s5_shift_iff (fun i => (x i).val) (fun i => (y i).val) n
  have hp := powerSumVector_eq_iff n b P x y
  by_cases h : powerSumVector n x = powerSumVector n y
  · rw [if_pos (hc.mpr (hp.mp h)), if_pos h]
  · rw [if_neg (fun hh => h (hp.mpr (hc.mp hh))), if_neg h]

/-- LEAF: Vinogradov's mean value theorem, induction step from `l = m` to `l = m + 1` as
Karacuba cites it for Lemma 1 p. 243, his reference [1], in the range `P ≥ (20 n)^(m+1)` where
the trivial count does not suffice. HARD. This is the recursive inequality of Vinogradov's
method, `J_(b+n)(P)` bounded through `J_b(P_1)` with `P_1` about `P^(1 - 1/n)`, which uses the
hypothesis at the smaller length `P_1`, then the arithmetic of the exponents. The statement is
`leaf_solution_count_succ` with the conclusion restricted to `(20 n)^(m+1) ≤ P`. -/
theorem leaf_solution_count_succ_large :
    ∀ n : ℕ, 12 ≤ n → ∀ m : ℕ, 1 ≤ m →
      (∀ P : ℕ, 0 < P →
        ∑ x : Fin (n * m + (⌊((n * (n + 1) : ℕ) : ℝ) / 4 + 1⌋₊)) → Fin P,
          ∑ y : Fin (n * m + (⌊((n * (n + 1) : ℕ) : ℝ) / 4 + 1⌋₊)) → Fin P,
            (if (∀ j : Fin n,
                ∑ i : Fin (n * m + (⌊((n * (n + 1) : ℕ) : ℝ) / 4 + 1⌋₊)), (((x i).val + 1 : ℕ) : ℝ) ^ ((j : ℕ) + 1)
                  = ∑ i : Fin (n * m + (⌊((n * (n + 1) : ℕ) : ℝ) / 4 + 1⌋₊)), (((y i).val + 1 : ℕ) : ℝ) ^ ((j : ℕ) + 1))
              then (1 : ℝ) else 0)
        < (20 * n : ℝ) ^ (((n * (n + 1) : ℕ) : ℝ) / 2 * m) *
            ((P : ℝ) ^ (((n * (n + 1) : ℕ) : ℝ) / 2 * (1 - 1 / (n : ℝ)) ^ m) *
             (P : ℝ) ^ ((2 * (n * m + (⌊((n * (n + 1) : ℕ) : ℝ) / 4 + 1⌋₊)) : ℝ) - ((n * (n + 1) : ℕ) : ℝ) / 2))) →
      ∀ P : ℕ, 0 < P → (20 * n : ℝ) ^ (m + 1) ≤ (P : ℝ) →
        ∑ x : Fin (n * (m + 1) + (⌊((n * (n + 1) : ℕ) : ℝ) / 4 + 1⌋₊)) → Fin P,
          ∑ y : Fin (n * (m + 1) + (⌊((n * (n + 1) : ℕ) : ℝ) / 4 + 1⌋₊)) → Fin P,
            (if (∀ j : Fin n,
                ∑ i : Fin (n * (m + 1) + (⌊((n * (n + 1) : ℕ) : ℝ) / 4 + 1⌋₊)), (((x i).val + 1 : ℕ) : ℝ) ^ ((j : ℕ) + 1)
                  = ∑ i : Fin (n * (m + 1) + (⌊((n * (n + 1) : ℕ) : ℝ) / 4 + 1⌋₊)), (((y i).val + 1 : ℕ) : ℝ) ^ ((j : ℕ) + 1))
              then (1 : ℝ) else 0)
        < (20 * n : ℝ) ^ (((n * (n + 1) : ℕ) : ℝ) / 2 * ((m + 1 : ℕ) : ℝ)) *
            ((P : ℝ) ^ (((n * (n + 1) : ℕ) : ℝ) / 2 * (1 - 1 / (n : ℝ)) ^ (m + 1)) *
             (P : ℝ) ^ ((2 * (n * (m + 1) + (⌊((n * (n + 1) : ℕ) : ℝ) / 4 + 1⌋₊)) : ℝ) - ((n * (n + 1) : ℕ) : ℝ) / 2)) := by
  intro n hn m hm ih P hP hlarge
  have hP0 : (0 : ℝ) < P := by exact_mod_cast hP
  rw [s5_count_shift_eq]
  have hvin := intervalPowerMoment_vinogradov n (m + 1) P hn (by omega) hP
  have hprod :
      (P : ℝ) ^ (((n * (n + 1) : ℕ) : ℝ) / 2 * (1 - 1 / (n : ℝ)) ^ (m + 1)) *
        (P : ℝ) ^ ((2 * (n * (m + 1) + (⌊((n * (n + 1) : ℕ) : ℝ) / 4 + 1⌋₊)) : ℝ) -
          ((n * (n + 1) : ℕ) : ℝ) / 2)
      = (P : ℝ) ^ (2 * ((n * (m + 1) + (⌊((n * (n + 1) : ℕ) : ℝ) / 4 + 1⌋₊) : ℕ) : ℝ) -
          ((n * (n + 1) : ℕ) : ℝ) / 2 +
          ((n * (n + 1) : ℕ) : ℝ) / 2 * (1 - 1 / (n : ℝ)) ^ (m + 1)) := by
    rw [← Real.rpow_add hP0]
    congr 1
    push_cast
    ring
  rw [hprod]
  exact hvin

/-- PROVED from the leaves: the statement of `leaf_solution_count_succ` verbatim. -/
theorem leaf_solution_count_succ_of_leaves :
    ∀ n : ℕ, 12 ≤ n → ∀ m : ℕ, 1 ≤ m →
      (∀ P : ℕ, 0 < P →
        ∑ x : Fin (n * m + (⌊((n * (n + 1) : ℕ) : ℝ) / 4 + 1⌋₊)) → Fin P,
          ∑ y : Fin (n * m + (⌊((n * (n + 1) : ℕ) : ℝ) / 4 + 1⌋₊)) → Fin P,
            (if (∀ j : Fin n,
                ∑ i : Fin (n * m + (⌊((n * (n + 1) : ℕ) : ℝ) / 4 + 1⌋₊)), (((x i).val + 1 : ℕ) : ℝ) ^ ((j : ℕ) + 1)
                  = ∑ i : Fin (n * m + (⌊((n * (n + 1) : ℕ) : ℝ) / 4 + 1⌋₊)), (((y i).val + 1 : ℕ) : ℝ) ^ ((j : ℕ) + 1))
              then (1 : ℝ) else 0)
        < (20 * n : ℝ) ^ (((n * (n + 1) : ℕ) : ℝ) / 2 * m) *
            ((P : ℝ) ^ (((n * (n + 1) : ℕ) : ℝ) / 2 * (1 - 1 / (n : ℝ)) ^ m) *
             (P : ℝ) ^ ((2 * (n * m + (⌊((n * (n + 1) : ℕ) : ℝ) / 4 + 1⌋₊)) : ℝ) - ((n * (n + 1) : ℕ) : ℝ) / 2))) →
      (∀ P : ℕ, 0 < P →
        ∑ x : Fin (n * (m + 1) + (⌊((n * (n + 1) : ℕ) : ℝ) / 4 + 1⌋₊)) → Fin P,
          ∑ y : Fin (n * (m + 1) + (⌊((n * (n + 1) : ℕ) : ℝ) / 4 + 1⌋₊)) → Fin P,
            (if (∀ j : Fin n,
                ∑ i : Fin (n * (m + 1) + (⌊((n * (n + 1) : ℕ) : ℝ) / 4 + 1⌋₊)), (((x i).val + 1 : ℕ) : ℝ) ^ ((j : ℕ) + 1)
                  = ∑ i : Fin (n * (m + 1) + (⌊((n * (n + 1) : ℕ) : ℝ) / 4 + 1⌋₊)), (((y i).val + 1 : ℕ) : ℝ) ^ ((j : ℕ) + 1))
              then (1 : ℝ) else 0)
        < (20 * n : ℝ) ^ (((n * (n + 1) : ℕ) : ℝ) / 2 * ((m + 1 : ℕ) : ℝ)) *
            ((P : ℝ) ^ (((n * (n + 1) : ℕ) : ℝ) / 2 * (1 - 1 / (n : ℝ)) ^ (m + 1)) *
             (P : ℝ) ^ ((2 * (n * (m + 1) + (⌊((n * (n + 1) : ℕ) : ℝ) / 4 + 1⌋₊)) : ℝ) - ((n * (n + 1) : ℕ) : ℝ) / 2))) := by
  intro n hn m hm ih P hP
  by_cases hs : (P : ℝ) < (20 * n : ℝ) ^ (m + 1)
  · exact s5_count_succ_trivial n hn m P hP hs
  · exact leaf_solution_count_succ_large n hn m hm ih P hP (not_lt.1 hs)

/-- Twin: the assembly has exactly the type of the open leaf. -/
example : type_of% @leaf_solution_count_succ := leaf_solution_count_succ_of_leaves

end LeanLab.ExceptionalSet.U1539.KaracubaSplit

#print axioms LeanLab.ExceptionalSet.U1539.KaracubaSplit.s5_count_succ_trivial
#print axioms LeanLab.ExceptionalSet.U1539.KaracubaSplit.s5_count_succ_power_budget
