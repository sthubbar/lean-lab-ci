/-
Split of `leaf_wellspaced_positive_tail_F9661` of
`LeanLab.BHP1997.SPLIT_leaf_lemma34_base_shift_wellspaced_F9661` into three smaller leaves with a
sorry-free assembly. The sealed statement is unchanged; the sealed declaration is neither
imported nor used.

The positive tail bound is cut along the height range. Step 1 is the part of one dyadic shell
at heights at most `x^(1/2)`, step 2 is the part of one dyadic shell at heights at least
`x^(1/2)`, and step 3 is the pure counting step that sums uniform shell bounds at exponent
`A + 1` over the dyadic shells covering a set in `[1, x^(11/20+eps)]`. The assembly splits each
shell subset at `x^(1/2)`, adds the two half bounds with constant twice the maximum, and
applies the counting step at exponent `A + 1`, so the extra logarithm pays for the number of
shells. No step uses the sealed leaf.

AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.BHP1997.SPLIT_leaf_lemma34_base_shift_wellspaced_F9661

namespace LeanLab.BHP1997.Fable1129M1Lemma34
open Classical Complex Decomp132 DecompC165b DecompC165d LowerShortC165 DQLeaf518Split
open Lower52Add1124 Fable1129M1Kept
open scoped BigOperators
open MeasureTheory

/-- LEAF: step 1 of 3, the lower height half of one dyadic shell of the positive tail.
With the same coefficient family, divisor bound and coefficient identity as the target, this is
the positive tail bound for a unit-spaced finite set `S` contained in one dyadic shell
`[T/2, T]` and with all heights at most `x^(1/2)`. Strictly weaker than the target, which has
no shell or half-range restriction. Non-vacuous: at `a = 0` the identity gives `c = 0` for
`0 <= x`, and both sides vanish; `S = empty` gives the zero sum; for large `x` and `T = 2` a
point `t = 1` lies in the shell, so the hypotheses are consistent, and the constant can be
taken positive so the right side is nonnegative. -/
theorem leaf_pos_tail_shell_low_F9661 (h4 : Thm4.Theorem4Paper)
    (h9 : MeanValue132.Lemma9) {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8)
    (a : ℝ → ℕ → ℝ) {B : ℝ}
    (ha : ∃ C : ℝ, ∀ x n, |a x n| ≤ C * ((n.divisors.card : ℕ) : ℝ) ^ B)
    (c : ℝ → ℕ → ℝ)
    (hc : ∀ x : ℝ, 0 ≤ x → ∀ k : ℕ, c x k =
      ∑ n ∈ k.divisors.filter (fun n : ℕ =>
          (n : ℝ) ≤ (x ^ (11 / 20 + ε)) ^
            (1 / 2 + (2 * (1 / 16 - 1 / 10 ^ 5)) / 4 - 2 * ε)),
        a x n * ∑ p ∈ (k / n).primeFactors.filter (fun p : ℕ =>
          (x ^ (11 / 20 + ε)) ^ upperC1 ε ≤ (p : ℝ) ∧
            (p : ℝ) < scaleZ ε x ^ upperC1 ε),
          upperRough (k / n / p) (p : ℝ)) :
    ∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ q : ℕ, 1 ≤ q → q ≤ sieveQ ε x →
      ∀ u v : ℝ, u ≤ v → v - u ≤ x ^ (11 / 20 + ε) / (q * sieveQ ε x) →
      (Real.exp (Real.log x ^ (1 / 3 : ℝ)) ≤ u ∧ v ≤ x ^ (11 / 20 + ε)) →
      ∀ T : ℝ, ∀ S : Finset ℝ, (∀ t ∈ S, u ≤ t ∧ t ≤ v) →
        (∀ t ∈ S, T / 2 ≤ t ∧ t ≤ T) →
        (∀ t ∈ S, t ≤ x ^ (1 / 2 : ℝ)) →
        (∀ t ∈ S, ∀ t' ∈ S, t ≠ t' → 1 ≤ |t - t'|) →
        ∑ t ∈ S, ‖∑ m ∈ rightInterval ε x, (c x m : ℂ) *
            (1 : DirichletCharacter ℂ q) (m : ZMod q) /
              (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 ≤
          C * x ^ (11 / 20 + ε) * Real.log x ^ (-A) := by
  sorry

/-- LEAF: step 2 of 3, the upper height half of one dyadic shell of the positive tail.
With the same coefficient family, divisor bound and coefficient identity as the target, this is
the positive tail bound for a unit-spaced finite set `S` contained in one dyadic shell
`[T/2, T]` and with all heights at least `x^(1/2)`. Strictly weaker than the target, which has
no shell or half-range restriction. Non-vacuous: at `a = 0` the identity gives `c = 0` for
`0 <= x`, and both sides vanish; `S = empty` gives the zero sum; for large `x` a point at
`x^(1/2)` lies in the positive tail, so the hypotheses are consistent. -/
theorem leaf_pos_tail_shell_high_F9661 (h4 : Thm4.Theorem4Paper)
    (h9 : MeanValue132.Lemma9) {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8)
    (a : ℝ → ℕ → ℝ) {B : ℝ}
    (ha : ∃ C : ℝ, ∀ x n, |a x n| ≤ C * ((n.divisors.card : ℕ) : ℝ) ^ B)
    (c : ℝ → ℕ → ℝ)
    (hc : ∀ x : ℝ, 0 ≤ x → ∀ k : ℕ, c x k =
      ∑ n ∈ k.divisors.filter (fun n : ℕ =>
          (n : ℝ) ≤ (x ^ (11 / 20 + ε)) ^
            (1 / 2 + (2 * (1 / 16 - 1 / 10 ^ 5)) / 4 - 2 * ε)),
        a x n * ∑ p ∈ (k / n).primeFactors.filter (fun p : ℕ =>
          (x ^ (11 / 20 + ε)) ^ upperC1 ε ≤ (p : ℝ) ∧
            (p : ℝ) < scaleZ ε x ^ upperC1 ε),
          upperRough (k / n / p) (p : ℝ)) :
    ∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ q : ℕ, 1 ≤ q → q ≤ sieveQ ε x →
      ∀ u v : ℝ, u ≤ v → v - u ≤ x ^ (11 / 20 + ε) / (q * sieveQ ε x) →
      (Real.exp (Real.log x ^ (1 / 3 : ℝ)) ≤ u ∧ v ≤ x ^ (11 / 20 + ε)) →
      ∀ T : ℝ, ∀ S : Finset ℝ, (∀ t ∈ S, u ≤ t ∧ t ≤ v) →
        (∀ t ∈ S, T / 2 ≤ t ∧ t ≤ T) →
        (∀ t ∈ S, x ^ (1 / 2 : ℝ) ≤ t) →
        (∀ t ∈ S, ∀ t' ∈ S, t ≠ t' → 1 ≤ |t - t'|) →
        ∑ t ∈ S, ‖∑ m ∈ rightInterval ε x, (c x m : ℂ) *
            (1 : DirichletCharacter ℂ q) (m : ZMod q) /
              (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 ≤
          C * x ^ (11 / 20 + ε) * Real.log x ^ (-A) := by
  sorry

/-- Dyadic covering of a nonnegative function on `[1, Y]`. If every subset lying in one shell
`[T/2, T]` has `g` sum at most `K`, then the sum over `S` is at most `(logb 2 Y + 2) * K`.
The point `t` lies in the shell with `T = 2^(j+1)`, `j = floor (logb 2 t)`, and `j` takes at
most `logb 2 Y + 1` values. Same counting as the proved section 4 block dyadic glue. -/
theorem pos_tail_dyadic_cover_t13105 (g : ℝ → ℝ) (_hg : ∀ t, 0 ≤ g t) (Y K : ℝ) (hY : 1 ≤ Y)
    (S : Finset ℝ) (hS : ∀ t ∈ S, 1 ≤ t ∧ t ≤ Y)
    (hK : ∀ T : ℝ, ∀ S' ⊆ S, (∀ t ∈ S', T / 2 ≤ t ∧ t ≤ T) → ∑ t ∈ S', g t ≤ K) :
    ∑ t ∈ S, g t ≤ (Real.logb 2 Y + 2) * K := by
  have hK0 : 0 ≤ K := by
    have := hK 1 ∅ (Finset.empty_subset _) (by simp)
    simpa using this
  set J := ⌊Real.logb 2 Y⌋₊ + 1 with hJ
  let j : ℝ → ℕ := fun t => ⌊Real.logb 2 t⌋₊
  have hmaps : ∀ t ∈ S, j t ∈ Finset.range J := by
    intro t ht
    apply Finset.mem_range.mpr
    have h1 : Real.logb 2 t ≤ Real.logb 2 Y :=
      Real.logb_le_logb_of_le (by norm_num) (by linarith [(hS t ht).1]) (hS t ht).2
    have h2 : j t ≤ ⌊Real.logb 2 Y⌋₊ := Nat.floor_mono h1
    omega
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  have hfib : ∀ i ∈ Finset.range J, ∑ t ∈ S with j t = i, g t ≤ K := by
    intro i _
    apply hK ((2 : ℝ) ^ ((i : ℝ) + 1)) _ (Finset.filter_subset _ _)
    intro t ht
    obtain ⟨htS, hti⟩ := Finset.mem_filter.mp ht
    have ht1 := (hS t htS).1
    have ht0 : 0 < t := by linarith
    have hl0 : 0 ≤ Real.logb 2 t := Real.logb_nonneg (by norm_num) ht1
    have hlo : (i : ℝ) ≤ Real.logb 2 t := by
      rw [← hti]; exact Nat.floor_le hl0
    have hhi : Real.logb 2 t < (i : ℝ) + 1 := by
      rw [← hti]; exact Nat.lt_floor_add_one _
    have hrt : (2 : ℝ) ^ Real.logb 2 t = t := Real.rpow_logb (by norm_num) (by norm_num) ht0
    constructor
    · have : (2 : ℝ) ^ ((i : ℝ) + 1) / 2 = (2 : ℝ) ^ (i : ℝ) := by
        rw [Real.rpow_add (by norm_num), Real.rpow_one]
        field_simp
      rw [this]
      calc (2 : ℝ) ^ (i : ℝ) ≤ (2 : ℝ) ^ Real.logb 2 t :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) hlo
        _ = t := hrt
    · calc t = (2 : ℝ) ^ Real.logb 2 t := hrt.symm
        _ ≤ (2 : ℝ) ^ ((i : ℝ) + 1) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) hhi.le
  calc ∑ i ∈ Finset.range J, ∑ t ∈ S with j t = i, g t
      ≤ ∑ _i ∈ Finset.range J, K := Finset.sum_le_sum hfib
    _ = (J : ℝ) * K := by simp
    _ ≤ (Real.logb 2 Y + 2) * K := by
        apply mul_le_mul_of_nonneg_right _ hK0
        have hl0 : 0 ≤ Real.logb 2 Y := Real.logb_nonneg (by norm_num) hY
        have := Nat.floor_le hl0
        rw [hJ]; push_cast
        linarith

/-- For `1 ≤ Y ≤ x` and `1 ≤ log x`, the dyadic shell count `logb 2 Y + 2` is at most
`4 * log x`. Uses `log 2 > 1/2`, so `logb 2 Y ≤ 2 log Y ≤ 2 log x`, and `2 ≤ 2 log x`. -/
theorem logb_two_add_two_le_four_log_t13105 {x Y : ℝ} (hlog1 : 1 ≤ Real.log x)
    (hY1 : 1 ≤ Y) (hYx : Y ≤ x) :
    Real.logb 2 Y + 2 ≤ 4 * Real.log x := by
  have hYpos : 0 < Y := lt_of_lt_of_le zero_lt_one hY1
  have hxpos : 0 < x := lt_of_lt_of_le hYpos hYx
  have hlogY0 : 0 ≤ Real.log Y := Real.log_nonneg hY1
  have hlogYx : Real.log Y ≤ Real.log x := Real.log_le_log hYpos hYx
  have hhalf : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have := Real.log_two_gt_d9
    linarith
  have hlogb : Real.logb 2 Y ≤ 2 * Real.log Y := by
    rw [Real.logb]
    have hdiv : Real.log Y / Real.log 2 ≤ Real.log Y / (1 / 2 : ℝ) :=
      div_le_div_of_nonneg_left hlogY0 (by norm_num) hhalf
    have hhalfdiv : Real.log Y / (1 / 2 : ℝ) = 2 * Real.log Y := by
      field_simp
    exact hdiv.trans_eq hhalfdiv
  have h2 : (2 : ℝ) ≤ 2 * Real.log x := by linarith
  calc Real.logb 2 Y + 2 ≤ 2 * Real.log Y + 2 := by linarith
    _ ≤ 2 * Real.log x + 2 := by linarith
    _ ≤ 2 * Real.log x + 2 * Real.log x := by linarith
    _ = 4 * Real.log x := by ring

/-- LEAF: step 3 of 3, the dyadic covering count for the positive tail. For a nonnegative
function `g` on a finite set `S` of points of `[1, Y]` with `1 <= x`, `1 <= Y <= x` and
`1 <= log x`, if every subset of `S` lying in one dyadic shell `[T/2, T]` has `g` sum at most
`C * Y * (log x)^(-(A + 1))`, then the `g` sum over `S` is at most
`4 * C * Y * (log x)^(-A)`. Strictly weaker than the target: it is a pure counting inequality
with no Dirichlet polynomial and no coefficients. Non-vacuous: `S = empty` gives `0 <= 0`;
`C = 0` forces every shell sum to be zero; `Y = x = 1` and `S` empty or a singleton satisfy
the bounds; in Lean division the quotient `logb 2 Y` is only used with `1 <= Y`. -/
theorem leaf_pos_tail_shell_cover_F9661 (g : ℝ → ℝ) (hg : ∀ t, 0 ≤ g t)
    {x Y C A : ℝ} (hx1 : 1 ≤ x) (hlog1 : 1 ≤ Real.log x)
    (hY1 : 1 ≤ Y) (hYx : Y ≤ x) (hC : 0 ≤ C)
    (S : Finset ℝ) (hS : ∀ t ∈ S, 1 ≤ t ∧ t ≤ Y)
    (hshell : ∀ T : ℝ, ∀ S' ⊆ S, (∀ t ∈ S', T / 2 ≤ t ∧ t ≤ T) →
      ∑ t ∈ S', g t ≤ C * Y * Real.log x ^ (-(A + 1))) :
    ∑ t ∈ S, g t ≤ 4 * C * Y * Real.log x ^ (-A) := by
  have hLpos : 0 < Real.log x := lt_of_lt_of_le zero_lt_one hlog1
  have hY0 : 0 ≤ Y := le_trans zero_le_one hY1
  set K : ℝ := C * Y * Real.log x ^ (-(A + 1)) with hK
  have hK0 : 0 ≤ K := by
    rw [hK]
    exact mul_nonneg (mul_nonneg hC hY0) (Real.rpow_nonneg hLpos.le _)
  have hcover := pos_tail_dyadic_cover_t13105 g hg Y K hY1 S hS hshell
  have hcount := logb_two_add_two_le_four_log_t13105 hlog1 hY1 hYx
  have hrpow : Real.log x * Real.log x ^ (-(A + 1)) = Real.log x ^ (-A) := by
    nth_rw 1 [← Real.rpow_one (Real.log x)]
    rw [← Real.rpow_add hLpos]
    congr 1
    ring
  calc ∑ t ∈ S, g t
      ≤ (Real.logb 2 Y + 2) * K := hcover
    _ ≤ (4 * Real.log x) * K := mul_le_mul_of_nonneg_right hcount hK0
    _ = 4 * C * Y * (Real.log x * Real.log x ^ (-(A + 1))) := by
        rw [hK]; ring
    _ = 4 * C * Y * Real.log x ^ (-A) := by rw [hrpow]

/-- The split statement, assembled from the three leaves with no sorry. The positive tail set
is covered by dyadic shells of the doubling scale, each shell subset is split at `x^(1/2)`
into a lower and an upper piece handled by the two half-range leaves at exponent `A + 1`, and
the dyadic covering leaf sums the shell bounds at exponent `A` at the cost of the logarithm
count. The constant is eight times the maximum of the two leaf constants and `exp 1`, so all
factors are nonnegative and both leaf constants are below the threshold. -/
theorem leaf_wellspaced_positive_tail_F9661_split (h4 : Thm4.Theorem4Paper)
    (h9 : MeanValue132.Lemma9) {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8)
    (a : ℝ → ℕ → ℝ) {B : ℝ}
    (ha : ∃ C : ℝ, ∀ x n, |a x n| ≤ C * ((n.divisors.card : ℕ) : ℝ) ^ B)
    (c : ℝ → ℕ → ℝ)
    (hc : ∀ x : ℝ, 0 ≤ x → ∀ k : ℕ, c x k =
      ∑ n ∈ k.divisors.filter (fun n : ℕ =>
          (n : ℝ) ≤ (x ^ (11 / 20 + ε)) ^
            (1 / 2 + (2 * (1 / 16 - 1 / 10 ^ 5)) / 4 - 2 * ε)),
        a x n * ∑ p ∈ (k / n).primeFactors.filter (fun p : ℕ =>
          (x ^ (11 / 20 + ε)) ^ upperC1 ε ≤ (p : ℝ) ∧
            (p : ℝ) < scaleZ ε x ^ upperC1 ε),
          upperRough (k / n / p) (p : ℝ)) :
    ∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ q : ℕ, 1 ≤ q → q ≤ sieveQ ε x →
      ∀ u v : ℝ, u ≤ v → v - u ≤ x ^ (11 / 20 + ε) / (q * sieveQ ε x) →
      (Real.exp (Real.log x ^ (1 / 3 : ℝ)) ≤ u ∧ v ≤ x ^ (11 / 20 + ε)) →
      ∀ S : Finset ℝ, (∀ t ∈ S, u ≤ t ∧ t ≤ v) →
        (∀ t ∈ S, ∀ t' ∈ S, t ≠ t' → 1 ≤ |t - t'|) →
        ∑ t ∈ S, ‖∑ m ∈ rightInterval ε x, (c x m : ℂ) *
            (1 : DirichletCharacter ℂ q) (m : ZMod q) /
              (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 ≤
          C * x ^ (11 / 20 + ε) * Real.log x ^ (-A) := by
  intro A hA
  obtain ⟨C1, h1⟩ :=
    leaf_pos_tail_shell_low_F9661 h4 h9 hε hε8 a ha c hc (A + 1) (by linarith)
  obtain ⟨C2, h2⟩ :=
    leaf_pos_tail_shell_high_F9661 h4 h9 hε hε8 a ha c hc (A + 1) (by linarith)
  let M : ℝ := max (max C1 C2) (Real.exp 1)
  have hM1 : 1 ≤ M := by
    refine le_trans ?_ (le_max_right (max C1 C2) (Real.exp 1))
    have := Real.one_le_exp (show (0 : ℝ) ≤ 1 by norm_num)
    linarith
  have hM0 : 0 ≤ M := le_trans zero_le_one hM1
  have hMexp : Real.exp 1 ≤ M := le_max_right _ _
  have hC1M : C1 ≤ M :=
    le_trans (le_max_left C1 C2) (le_max_left (max C1 C2) (Real.exp 1))
  have hC2M : C2 ≤ M :=
    le_trans (le_max_right C1 C2) (le_max_left (max C1 C2) (Real.exp 1))
  refine ⟨8 * M, ?_⟩
  intro x hx q hq1 hqQ u v huv hvu hrange S hS hsp
  have hM8 : M ≤ 8 * M := by nlinarith [hM0]
  have hxM : M ≤ x := le_trans hM8 hx
  have hx1 : 1 ≤ x := le_trans hM1 hxM
  have hxexp : Real.exp 1 ≤ x := le_trans hMexp hxM
  have hlog1 : 1 ≤ Real.log x := by
    have hle := Real.log_le_log (Real.exp_pos 1) hxexp
    rwa [Real.log_exp] at hle
  have hlogpos : 0 < Real.log x := lt_of_lt_of_le one_pos hlog1
  have hxC1 : C1 ≤ x := le_trans hC1M hxM
  have hxC2 : C2 ≤ x := le_trans hC2M hxM
  have hY0 : 0 ≤ x ^ (11 / 20 + ε) := Real.rpow_nonneg (le_trans zero_le_one hx1) _
  have hY1 : 1 ≤ x ^ (11 / 20 + ε) := Real.one_le_rpow hx1 (by linarith)
  have hYx : x ^ (11 / 20 + ε) ≤ x := by
    have hexp : 11 / 20 + ε ≤ 1 := by linarith
    calc x ^ (11 / 20 + ε) ≤ x ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx1 hexp
      _ = x := Real.rpow_one x
  have hL0 : 0 ≤ Real.log x ^ (-A) := Real.rpow_nonneg hlogpos.le _
  have hL1 : 0 ≤ Real.log x ^ (-(A + 1)) := Real.rpow_nonneg hlogpos.le _
  have hT01 : 1 ≤ Real.exp (Real.log x ^ (1 / 3 : ℝ)) := by
    apply Real.one_le_exp
    exact Real.rpow_nonneg hlogpos.le _
  have hS1 : ∀ t ∈ S, (1 : ℝ) ≤ t ∧ t ≤ x ^ (11 / 20 + ε) := by
    intro t ht
    have h := hS t ht
    refine ⟨le_trans hT01 (le_trans hrange.1 h.1), le_trans h.2 hrange.2⟩
  have hshell : ∀ T : ℝ, ∀ S' ⊆ S,
      (∀ t ∈ S', T / 2 ≤ t ∧ t ≤ T) →
      ∑ t ∈ S', ‖∑ m ∈ rightInterval ε x, (c x m : ℂ) *
          (1 : DirichletCharacter ℂ q) (m : ZMod q) /
            (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 ≤
        (2 * M) * x ^ (11 / 20 + ε) * Real.log x ^ (-(A + 1)) := by
    intro T S' hS'S hShellT
    let p : ℝ → Prop := fun t => t ≤ x ^ (1 / 2 : ℝ)
    let Slow := S'.filter p
    let Shigh := S'.filter (fun t => ¬ p t)
    have hsplit : (∑ t ∈ Slow, ‖∑ m ∈ rightInterval ε x, (c x m : ℂ) *
          (1 : DirichletCharacter ℂ q) (m : ZMod q) /
            (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2) +
        (∑ t ∈ Shigh, ‖∑ m ∈ rightInterval ε x, (c x m : ℂ) *
          (1 : DirichletCharacter ℂ q) (m : ZMod q) /
            (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2) =
        ∑ t ∈ S', ‖∑ m ∈ rightInterval ε x, (c x m : ℂ) *
          (1 : DirichletCharacter ℂ q) (m : ZMod q) /
            (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 :=
      Finset.sum_filter_add_sum_filter_not S' p
        (fun t => ‖∑ m ∈ rightInterval ε x, (c x m : ℂ) *
          (1 : DirichletCharacter ℂ q) (m : ZMod q) /
            (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2)
    have hlow := h1 x hxC1 q hq1 hqQ u v huv hvu hrange T Slow
      (fun t ht => hS t (hS'S (Finset.mem_filter.mp ht).1))
      (fun t ht => hShellT t (Finset.mem_filter.mp ht).1)
      (fun t ht => (Finset.mem_filter.mp ht).2)
      (fun t ht t' ht' hne => hsp t (hS'S (Finset.mem_filter.mp ht).1)
        t' (hS'S (Finset.mem_filter.mp ht').1) hne)
    have hhigh := h2 x hxC2 q hq1 hqQ u v huv hvu hrange T Shigh
      (fun t ht => hS t (hS'S (Finset.mem_filter.mp ht).1))
      (fun t ht => hShellT t (Finset.mem_filter.mp ht).1)
      (fun t ht => by
        have hnot : ¬ t ≤ x ^ (1 / 2 : ℝ) := (Finset.mem_filter.mp ht).2
        exact le_of_lt (not_le.mp hnot))
      (fun t ht t' ht' hne => hsp t (hS'S (Finset.mem_filter.mp ht).1)
        t' (hS'S (Finset.mem_filter.mp ht').1) hne)
    have hlowM : (∑ t ∈ Slow, ‖∑ m ∈ rightInterval ε x, (c x m : ℂ) *
          (1 : DirichletCharacter ℂ q) (m : ZMod q) /
            (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2) ≤
        M * x ^ (11 / 20 + ε) * Real.log x ^ (-(A + 1)) := by
      refine hlow.trans ?_
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hC1M hY0) hL1
    have hhighM : (∑ t ∈ Shigh, ‖∑ m ∈ rightInterval ε x, (c x m : ℂ) *
          (1 : DirichletCharacter ℂ q) (m : ZMod q) /
            (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2) ≤
        M * x ^ (11 / 20 + ε) * Real.log x ^ (-(A + 1)) := by
      refine hhigh.trans ?_
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hC2M hY0) hL1
    calc (∑ t ∈ S', ‖∑ m ∈ rightInterval ε x, (c x m : ℂ) *
          (1 : DirichletCharacter ℂ q) (m : ZMod q) /
            (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2)
        = (∑ t ∈ Slow, ‖∑ m ∈ rightInterval ε x, (c x m : ℂ) *
            (1 : DirichletCharacter ℂ q) (m : ZMod q) /
              (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2) +
          (∑ t ∈ Shigh, ‖∑ m ∈ rightInterval ε x, (c x m : ℂ) *
            (1 : DirichletCharacter ℂ q) (m : ZMod q) /
              (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2) := hsplit.symm
      _ ≤ M * x ^ (11 / 20 + ε) * Real.log x ^ (-(A + 1)) +
          M * x ^ (11 / 20 + ε) * Real.log x ^ (-(A + 1)) := add_le_add hlowM hhighM
      _ = (2 * M) * x ^ (11 / 20 + ε) * Real.log x ^ (-(A + 1)) := by ring
  have hcov := leaf_pos_tail_shell_cover_F9661
    (fun t => ‖∑ m ∈ rightInterval ε x, (c x m : ℂ) *
      (1 : DirichletCharacter ℂ q) (m : ZMod q) /
        (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2)
    (fun t => sq_nonneg _) hx1 hlog1 hY1 hYx (by nlinarith [hM0] : 0 ≤ 2 * M) S hS1 hshell
  calc (∑ t ∈ S, ‖∑ m ∈ rightInterval ε x, (c x m : ℂ) *
        (1 : DirichletCharacter ℂ q) (m : ZMod q) /
          (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2)
      ≤ 4 * (2 * M) * x ^ (11 / 20 + ε) * Real.log x ^ (-A) := hcov
    _ = 8 * M * x ^ (11 / 20 + ε) * Real.log x ^ (-A) := by ring

end LeanLab.BHP1997.Fable1129M1Lemma34
