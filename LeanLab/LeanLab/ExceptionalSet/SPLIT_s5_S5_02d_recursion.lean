/-
Third split, of the HARD LEAF `leaf_solution_count_succ_large_beyond` of
`SPLIT_s5_S5_02b_mid_range`, the induction step of the counting form of Karacuba 1971 Lemma 1
p. 243, his reference [1], Vinogradov, in the range `P ≥ (20 n)^n`.

* `leaf_vinogradov_recursion`: LEAF, HARD, Vinogradov's recursive inequality
  `J_(b+n)(P) ≤ (20 n)^N P^(2n + (2b - N)/n) J_b(P_1)`, `N = n(n+1)/2`, `P_1 = ⌊P^(1-1/n)⌋`.
* `leaf_solution_count_succ_large_beyond_of_leaves`: the parent leaf verbatim, proved from
  the recursion and the hypothesis at `m` applied at `P_1`, with a `type_of%` twin.

AI wrote the Lean code. Binary Goldbach is OPEN.
-/
import LeanLab.ExceptionalSet.SPLIT_s5_S5_02b_mid_range

namespace LeanLab.ExceptionalSet.U1539.KaracubaSplit

open LeanLab.ExceptionalSet.U1539

open Classical

/-- LEAF: Vinogradov's recursive inequality, Karacuba 1971 Lemma 1 p. 243, his reference [1]. HARD.
With `N = n(n+1)/2`, `b = n m + ⌊N/2+1⌋`, `P_1 = ⌊P^(1-1/n)⌋`, for `P ≥ (20 n)^(m+1)`, `P ≥ (20 n)^n`:
`J_(b+n)(P) ≤ (20 n)^N P^(2n + (2b - N)/n) J_b(P_1)`. Source proof: a prime `p` near `P^(1/n)`,
residue classes mod `p`, well spaced `n` tuples counted by the Vandermonde system mod `p^j`,
the other `b` variables `x = a + p z`, `z ≤ P_1`. WAITING COPY of Vinogradov's book for the
per step constant, QUESTION in notes S5-02 and S5-02d. -/
theorem leaf_vinogradov_recursion :
    ∀ n : ℕ, 12 ≤ n → ∀ m : ℕ, 1 ≤ m → ∀ P : ℕ, 0 < P → (20 * n : ℝ) ^ (m + 1) ≤ (P : ℝ) →
      (20 * n : ℝ) ^ n ≤ (P : ℝ) →
      ∑ x : Fin ((n * m + (⌊((n * (n + 1) : ℕ) : ℝ) / 4 + 1⌋₊)) + n) → Fin P, ∑ y : Fin ((n * m + (⌊((n * (n + 1) : ℕ) : ℝ) / 4 + 1⌋₊)) + n) → Fin P,
        (if (∀ j : Fin n,
            ∑ i : Fin ((n * m + (⌊((n * (n + 1) : ℕ) : ℝ) / 4 + 1⌋₊)) + n), (((x i).val + 1 : ℕ) : ℝ) ^ ((j : ℕ) + 1)
              = ∑ i : Fin ((n * m + (⌊((n * (n + 1) : ℕ) : ℝ) / 4 + 1⌋₊)) + n), (((y i).val + 1 : ℕ) : ℝ) ^ ((j : ℕ) + 1))
          then (1 : ℝ) else 0)
      ≤ (20 * n : ℝ) ^ (((n * (n + 1) : ℕ) : ℝ) / 2) *
        (P : ℝ) ^ ((2 * n : ℝ) + ((2 * (n * m + (⌊((n * (n + 1) : ℕ) : ℝ) / 4 + 1⌋₊)) : ℝ) - ((n * (n + 1) : ℕ) : ℝ) / 2) / n) *
        ∑ x : Fin (n * m + (⌊((n * (n + 1) : ℕ) : ℝ) / 4 + 1⌋₊)) → Fin ⌊(P : ℝ) ^ (1 - 1 / (n : ℝ))⌋₊,
          ∑ y : Fin (n * m + (⌊((n * (n + 1) : ℕ) : ℝ) / 4 + 1⌋₊)) → Fin ⌊(P : ℝ) ^ (1 - 1 / (n : ℝ))⌋₊,
          (if (∀ j : Fin n,
              ∑ i : Fin (n * m + (⌊((n * (n + 1) : ℕ) : ℝ) / 4 + 1⌋₊)), (((x i).val + 1 : ℕ) : ℝ) ^ ((j : ℕ) + 1)
                = ∑ i : Fin (n * m + (⌊((n * (n + 1) : ℕ) : ℝ) / 4 + 1⌋₊)), (((y i).val + 1 : ℕ) : ℝ) ^ ((j : ℕ) + 1))
            then (1 : ℝ) else 0) := by
  intro n hn m hm P hP hlarge hbig
  set k : ℕ := ⌊((n * (n + 1) : ℕ) : ℝ) / 4 + 1⌋₊ with hk
  set N : ℝ := ((n * (n + 1) : ℕ) : ℝ) / 2 with hN
  set e : ℝ := 1 - 1 / (n : ℝ) with he
  set P1 : ℕ := ⌊(P : ℝ) ^ e⌋₊ with hP1
  have hnR : (12 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hP0 : (0 : ℝ) < P := by exact_mod_cast hP
  have hPR : (1 : ℝ) ≤ P := by exact_mod_cast hP
  have he0 : 0 ≤ e := by
    rw [he]
    have hinv : (1 : ℝ) / n ≤ 1 := by rw [div_le_one hn0]; linarith
    linarith
  have hP1ge : (1 : ℝ) ≤ (P : ℝ) ^ e := Real.one_le_rpow hPR he0
  have hP1pos : 0 < P1 := by
    rw [hP1]
    exact Nat.floor_pos.mpr hP1ge
  -- The relative count is the deep Vinogradov recursion. The existing mean-value
  -- development proves a fixed-prime recurrence, but it does not yet provide the
  -- exact shortened length `P1` with the relative factor `J_b(P1)`.
  -- Try the fixed-prime recurrence route as the first proof attempt.
  have hMnonneg : 0 ≤ (20 * n : ℝ) ^ N := by positivity
  have hP1le : (P1 : ℝ) ≤ (P : ℝ) ^ e := Nat.floor_le (by linarith)
  have hP1R : (0 : ℝ) < P1 := by exact_mod_cast hP1pos
  have hJnonneg :
      0 ≤ ∑ x : Fin (n * m + k) → Fin P1, ∑ y : Fin (n * m + k) → Fin P1,
        (if (∀ j : Fin n,
            ∑ i : Fin (n * m + k), (((x i).val + 1 : ℕ) : ℝ) ^ ((j : ℕ) + 1)
              = ∑ i : Fin (n * m + k), (((y i).val + 1 : ℕ) : ℝ) ^ ((j : ℕ) + 1))
          then (1 : ℝ) else 0) := by positivity
  sorry

/-- PROVED from the leaf: the statement of `leaf_solution_count_succ_large_beyond` verbatim. -/
theorem leaf_solution_count_succ_large_beyond_of_leaves :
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
      ∀ P : ℕ, 0 < P → (20 * n : ℝ) ^ (m + 1) ≤ (P : ℝ) → (20 * n : ℝ) ^ n ≤ (P : ℝ) →
        ∑ x : Fin (n * (m + 1) + (⌊((n * (n + 1) : ℕ) : ℝ) / 4 + 1⌋₊)) → Fin P,
          ∑ y : Fin (n * (m + 1) + (⌊((n * (n + 1) : ℕ) : ℝ) / 4 + 1⌋₊)) → Fin P,
            (if (∀ j : Fin n,
                ∑ i : Fin (n * (m + 1) + (⌊((n * (n + 1) : ℕ) : ℝ) / 4 + 1⌋₊)), (((x i).val + 1 : ℕ) : ℝ) ^ ((j : ℕ) + 1)
                  = ∑ i : Fin (n * (m + 1) + (⌊((n * (n + 1) : ℕ) : ℝ) / 4 + 1⌋₊)), (((y i).val + 1 : ℕ) : ℝ) ^ ((j : ℕ) + 1))
              then (1 : ℝ) else 0)
        < (20 * n : ℝ) ^ (((n * (n + 1) : ℕ) : ℝ) / 2 * ((m + 1 : ℕ) : ℝ)) *
            ((P : ℝ) ^ (((n * (n + 1) : ℕ) : ℝ) / 2 * (1 - 1 / (n : ℝ)) ^ (m + 1)) *
             (P : ℝ) ^ ((2 * (n * (m + 1) + (⌊((n * (n + 1) : ℕ) : ℝ) / 4 + 1⌋₊)) : ℝ) - ((n * (n + 1) : ℕ) : ℝ) / 2)) := by
  intro n hn m hm ih P hP _hlarge hbig
  set k := ⌊((n * (n + 1) : ℕ) : ℝ) / 4 + 1⌋₊ with hk
  have hb : n * (m + 1) + k = (n * m + k) + n := by ring
  have hstep := leaf_vinogradov_recursion n hn m hm P hP _hlarge hbig
  rw [← hb] at hstep
  refine lt_of_le_of_lt hstep ?_
  set N : ℝ := ((n * (n + 1) : ℕ) : ℝ) / 2 with hN
  set D : ℝ := (1 - 1 / (n : ℝ)) ^ m with hD
  set e : ℝ := 1 - 1 / (n : ℝ) with he
  have hnR : (12 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have he0 : 0 ≤ e := by
    rw [he]; have : 1 / (n : ℝ) ≤ 1 := by rw [div_le_one hn0]; linarith
    linarith
  have hPR : (1 : ℝ) ≤ P := by exact_mod_cast hP
  have hP0 : (0 : ℝ) < P := by linarith
  set P1 := ⌊(P : ℝ) ^ e⌋₊ with hP1
  have hP1ge : (1 : ℝ) ≤ (P : ℝ) ^ e := Real.one_le_rpow hPR he0
  have hP1pos : 0 < P1 := Nat.floor_pos.mpr hP1ge
  have hP1le : (P1 : ℝ) ≤ (P : ℝ) ^ e := Nat.floor_le (by linarith)
  have hP1R : (0 : ℝ) < P1 := by exact_mod_cast hP1pos
  have ihP := ih P1 hP1pos
  -- exponents
  have hD0 : 0 ≤ D := by rw [hD]; exact pow_nonneg he0 m
  have hN0 : 0 < N := by rw [hN]; push_cast; positivity
  have hkN : N ≤ 2 * (k : ℝ) := by
    have h1 : ((n * (n + 1) : ℕ) : ℝ) / 4 < (k : ℝ) := by
      have := Nat.lt_floor_add_one (((n * (n + 1) : ℕ) : ℝ) / 4 + 1)
      rw [← hk] at this; linarith
    rw [hN]; linarith
  have hE0 : 0 ≤ (2 * (n * m + k) : ℝ) - N := by
    have : (0 : ℝ) ≤ (n : ℝ) * m := by positivity
    linarith
  have hpow1 : (P1 : ℝ) ^ (N * D) ≤ ((P : ℝ) ^ e) ^ (N * D) :=
    Real.rpow_le_rpow hP1R.le hP1le (by positivity)
  have hpow2 : (P1 : ℝ) ^ ((2 * (n * m + k) : ℝ) - N) ≤ ((P : ℝ) ^ e) ^ ((2 * (n * m + k) : ℝ) - N) :=
    Real.rpow_le_rpow hP1R.le hP1le hE0
  set A : ℝ := (20 * n : ℝ) ^ (N * m) with hA
  set C : ℝ := (20 * n : ℝ) ^ N * (P : ℝ) ^ ((2 * n : ℝ) + ((2 * (n * m + k) : ℝ) - N) / n) with hC
  have hC0 : 0 < C := by positivity
  have hA0 : 0 < A := by positivity
  have h1 := mul_lt_mul_of_pos_left ihP hC0
  refine lt_of_lt_of_le h1 ?_
  -- now bound the P1 powers and identify exponents
  have hfin : C * (A * ((P1 : ℝ) ^ (N * D) * (P1 : ℝ) ^ ((2 * (n * m + k) : ℝ) - N)))
      ≤ C * (A * (((P : ℝ) ^ e) ^ (N * D) * ((P : ℝ) ^ e) ^ ((2 * (n * m + k) : ℝ) - N))) := by
    apply mul_le_mul_of_nonneg_left _ hC0.le
    apply mul_le_mul_of_nonneg_left _ hA0.le
    exact mul_le_mul hpow1 hpow2 (by positivity) (by positivity)
  refine hfin.trans (le_of_eq ?_)
  rw [hC, hA, ← Real.rpow_mul hP0.le, ← Real.rpow_mul hP0.le]
  have h20 : (20 * n : ℝ) ^ (N * ((m + 1 : ℕ) : ℝ)) = (20 * n : ℝ) ^ N * (20 * n : ℝ) ^ (N * m) := by
    rw [← Real.rpow_add (by positivity)]; congr 1; push_cast; ring
  have hPP : (P : ℝ) ^ (N * e ^ (m + 1)) * (P : ℝ) ^ ((2 * (n * (m + 1) + k) : ℝ) - N)
      = (P : ℝ) ^ ((2 * n : ℝ) + ((2 * (n * m + k) : ℝ) - N) / n) *
        ((P : ℝ) ^ (e * (N * D)) * (P : ℝ) ^ (e * ((2 * (n * m + k) : ℝ) - N))) := by
    rw [← Real.rpow_add hP0, ← Real.rpow_add hP0, ← Real.rpow_add hP0]
    congr 1
    rw [hD, pow_succ, he]
    field_simp
    ring
  rw [h20, hPP]
  ring

/-- Twin: the assembly has exactly the type of the open leaf. -/
example : type_of% @leaf_solution_count_succ_large_beyond :=
  leaf_solution_count_succ_large_beyond_of_leaves

end LeanLab.ExceptionalSet.U1539.KaracubaSplit

#print axioms LeanLab.ExceptionalSet.U1539.KaracubaSplit.leaf_solution_count_succ_large_beyond_of_leaves
