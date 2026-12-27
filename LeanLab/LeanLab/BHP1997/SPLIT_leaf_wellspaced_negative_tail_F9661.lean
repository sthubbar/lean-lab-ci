/-
Split of the leaf `leaf_wellspaced_negative_tail_F9661` of
`LeanLab.BHP1997.SPLIT_leaf_lemma34_base_shift_wellspaced_F9661` into five smaller leaves with a
sorry-free assembly. The sealed statement is unchanged.

AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.BHP1997.SPLIT_leaf_lemma34_base_shift_wellspaced_F9661

namespace LeanLab.BHP1997.Fable1129M1Lemma34
open Classical Complex Decomp132 DecompC165b DecompC165d LowerShortC165 DQLeaf518Split
open Lower52Add1124 Fable1129M1Kept
open scoped BigOperators
open MeasureTheory


/-- The principal character has real values. -/
private theorem conj_one_char_r8m3x {q : ℕ} (z : ZMod q) :
    (starRingEnd ℂ) ((1 : DirichletCharacter ℂ q) z) =
      (1 : DirichletCharacter ℂ q) z := by
  by_cases hu : IsUnit z
  · rw [MulChar.one_apply hu, map_one]
  · rw [MulChar.map_nonunit _ hu, map_zero]

/-- For a natural number n the power n^(conj s) is the conjugate of n^s. -/
private theorem natCast_cpow_conj_r8m3x (n : ℕ) (s : ℂ) :
    (n : ℂ) ^ ((starRingEnd ℂ) s) = (starRingEnd ℂ) ((n : ℂ) ^ s) := by
  have h := Complex.cpow_conj (n : ℂ) s
    (by rw [Complex.natCast_arg]; exact Real.pi_ne_zero.symm)
  rw [Complex.conj_natCast] at h
  exact h

/-- LEAF: step 1 of 5, conjugation symmetry of one Dirichlet polynomial in the principal
character. For `1 <= x` and real `t`, the squared norm of the Dirichlet polynomial at `-t`
equals its squared norm at `t`, because the principal character is real valued and the
kernel at `-t` is the complex conjugate of the kernel at `t`. Checked at `x = 1`, `q = 1`,
`t = 0`, `t = -3` and `c = 0`, where both sides agree. -/
theorem leaf_neg_tail_poly_norm_F9661 {ε x : ℝ} (hε : 0 < ε) (hx : 1 ≤ x)
    (c : ℝ → ℕ → ℝ) (q : ℕ) (t : ℝ) :
    ‖∑ m ∈ rightInterval ε x, (c x m : ℂ) *
        (1 : DirichletCharacter ℂ q) (m : ZMod q) /
          (m : ℂ) ^ ((1 / 2 : ℂ) + ((-t : ℝ) : ℂ) * I)‖ ^ 2 =
      ‖∑ m ∈ rightInterval ε x, (c x m : ℂ) *
        (1 : DirichletCharacter ℂ q) (m : ZMod q) /
          (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 := by
  have hterm : ∀ m ∈ rightInterval ε x,
      (c x m : ℂ) * (1 : DirichletCharacter ℂ q) (m : ZMod q) /
          (m : ℂ) ^ ((1 / 2 : ℂ) + ((-t : ℝ) : ℂ) * I)
      = (starRingEnd ℂ) ((c x m : ℂ) * (1 : DirichletCharacter ℂ q) (m : ZMod q) /
          (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)) := by
    intro m _
    rw [map_div₀, map_mul, conj_one_char_r8m3x, Complex.conj_ofReal,
      ← natCast_cpow_conj_r8m3x]
    congr 2
    apply Complex.ext <;> simp
  have hsum : (∑ m ∈ rightInterval ε x, (c x m : ℂ) *
        (1 : DirichletCharacter ℂ q) (m : ZMod q) /
          (m : ℂ) ^ ((1 / 2 : ℂ) + ((-t : ℝ) : ℂ) * I)) =
      (starRingEnd ℂ) (∑ m ∈ rightInterval ε x, (c x m : ℂ) *
        (1 : DirichletCharacter ℂ q) (m : ZMod q) /
          (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)) := by
    rw [map_sum]
    exact Finset.sum_congr rfl hterm
  rw [hsum, Complex.norm_conj]

/-- LEAF: step 2 of 5, reflection reindexing of a finite sum. Replacing `t` by `-t` and
summing over `S` is the same as summing over the image `S.image (fun t => -t)`, since
negation is injective. Checked on the empty set, on a singleton, and on `{1, -1}`, where the
two sums are equal. -/
theorem leaf_neg_tail_sum_image_F9661 (f : ℝ → ℝ) (S : Finset ℝ) :
    (∑ t ∈ S, f (-t)) = ∑ t ∈ S.image (fun t : ℝ => -t), f t := by
  exact (Finset.sum_image (f := f) (g := fun t : ℝ => -t) (s := S)
    (by intro a _ b _ h; exact neg_injective h)).symm

/-- LEAF: step 3 of 5, reflection of the negative tail range into the positive tail range.
From `-x^(11/20+eps) <= u <= v <= -exp((log x)^(1/3))` one gets
`exp((log x)^(1/3)) <= -v` and `-u <= x^(11/20+eps)`. Checked at `x = 1`, where the range
forces `u = v = -1` and both reflected inequalities are equalities. -/
theorem leaf_neg_tail_mirror_range_F9661 {ε x u v : ℝ} (hx : 1 ≤ x) (huv : u ≤ v)
    (hneg : -x ^ (11 / 20 + ε) ≤ u ∧ v ≤ -Real.exp (Real.log x ^ (1 / 3 : ℝ))) :
    Real.exp (Real.log x ^ (1 / 3 : ℝ)) ≤ -v ∧ -u ≤ x ^ (11 / 20 + ε) := by
  constructor
  · linarith [hneg.2]
  · linarith [hneg.1]

/-- LEAF: step 4 of 5, reflection of membership and unit spacing. If the finite set `S` lies
in `[u, v]` with pairwise distances at least one, then `S.image (fun t => -t)` lies in
`[-v, -u]` with pairwise distances at least one. Empty sets and singletons are covered
without exception. -/
theorem leaf_neg_tail_mirror_set_F9661 {u v : ℝ} {S : Finset ℝ}
    (hS : ∀ t ∈ S, u ≤ t ∧ t ≤ v)
    (hsp : ∀ t ∈ S, ∀ t' ∈ S, t ≠ t' → 1 ≤ |t - t'|) :
    (∀ t ∈ S.image (fun t : ℝ => -t), -v ≤ t ∧ t ≤ -u) ∧
      (∀ t ∈ S.image (fun t : ℝ => -t), ∀ t' ∈ S.image (fun t : ℝ => -t),
        t ≠ t' → 1 ≤ |t - t'|) := by
  constructor
  · intro t ht
    rcases Finset.mem_image.mp ht with ⟨s, hs, rfl⟩
    have h := hS s hs
    constructor <;> linarith
  · intro t ht t' ht' hne
    rcases Finset.mem_image.mp ht with ⟨s, hs, rfl⟩
    rcases Finset.mem_image.mp ht' with ⟨s', hs', rfl⟩
    have hsne : s ≠ s' := by
      intro h
      apply hne
      rw [h]
    have h := hsp s hs s' hs' hsne
    have heq : -s - -s' = s' - s := by ring
    rw [heq, abs_sub_comm]
    exact h

/-- LEAF: step 5 of 5, scalar constant replacement. For `1 <= x` and `0 < A`, any real `s`
bounded by `C * x^(11/20+eps) * (log x)^(-A)` is also bounded by
`max C 1 * x^(11/20+eps) * (log x)^(-A)`, because the two factors are nonnegative and
`C <= max C 1`. Checked at `x = 1`, where the log factor vanishes, and for negative `C`. -/
theorem leaf_neg_tail_scale_constant_F9661 {ε x A C s : ℝ} (hx : 1 ≤ x) (hA : 0 < A)
    (h : s ≤ C * x ^ (11 / 20 + ε) * Real.log x ^ (-A)) :
    s ≤ max C 1 * x ^ (11 / 20 + ε) * Real.log x ^ (-A) := by
  have hx0 : 0 < x := lt_of_lt_of_le one_pos hx
  have hxp : 0 ≤ x ^ (11 / 20 + ε) := (Real.rpow_pos_of_pos hx0 _).le
  have hlog : 0 ≤ Real.log x := Real.log_nonneg hx
  have hlpow : 0 ≤ Real.log x ^ (-A) := Real.rpow_nonneg hlog _
  have hP : 0 ≤ x ^ (11 / 20 + ε) * Real.log x ^ (-A) := mul_nonneg hxp hlpow
  have hh : s ≤ C * (x ^ (11 / 20 + ε) * Real.log x ^ (-A)) := by
    calc s ≤ C * x ^ (11 / 20 + ε) * Real.log x ^ (-A) := h
      _ = C * (x ^ (11 / 20 + ε) * Real.log x ^ (-A)) := by ring
  have hmul : C * (x ^ (11 / 20 + ε) * Real.log x ^ (-A)) ≤
      max C 1 * (x ^ (11 / 20 + ε) * Real.log x ^ (-A)) :=
    mul_le_mul_of_nonneg_right (le_max_left C 1) hP
  calc s ≤ C * (x ^ (11 / 20 + ε) * Real.log x ^ (-A)) := hh
    _ ≤ max C 1 * (x ^ (11 / 20 + ε) * Real.log x ^ (-A)) := hmul
    _ = max C 1 * x ^ (11 / 20 + ε) * Real.log x ^ (-A) := by ring

/-- The split statement of the negative tail, assembled from the five leaves above. The
single Dirichlet polynomial is reflected by conjugation, the finite sum is reindexed over
the reflected set, the reflected interval and spacing satisfy the positive tail conditions,
the existing positive tail leaf gives the positive tail bound with the reflected constant,
and the final leaf replaces that constant by its maximum with one. -/
theorem leaf_wellspaced_negative_tail_F9661_split (h4 : Thm4.Theorem4Paper)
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
      (-x ^ (11 / 20 + ε) ≤ u ∧ v ≤ -Real.exp (Real.log x ^ (1 / 3 : ℝ))) →
      ∀ S : Finset ℝ, (∀ t ∈ S, u ≤ t ∧ t ≤ v) →
        (∀ t ∈ S, ∀ t' ∈ S, t ≠ t' → 1 ≤ |t - t'|) →
        ∑ t ∈ S, ‖∑ m ∈ rightInterval ε x, (c x m : ℂ) *
            (1 : DirichletCharacter ℂ q) (m : ZMod q) /
              (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 ≤
          C * x ^ (11 / 20 + ε) * Real.log x ^ (-A) := by
  intro A hA
  obtain ⟨C, hC⟩ :=
    leaf_wellspaced_positive_tail_F9661 h4 h9 hε hε8 a ha c hc A hA
  refine ⟨max C 1, ?_⟩
  intro x hx q hq1 hqQ u v huv hlen hneg S hS hsp
  have hx1 : 1 ≤ x := le_trans (le_max_right C 1) hx
  have hxC : C ≤ x := le_trans (le_max_left C 1) hx
  have hrange := leaf_neg_tail_mirror_range_F9661 (ε := ε) (x := x) hx1 huv hneg
  have hmir := leaf_neg_tail_mirror_set_F9661 (u := u) (v := v) hS hsp
  have hlen' : (-u) - (-v) ≤ x ^ (11 / 20 + ε) / (q * sieveQ ε x) := by
    have heq : (-u) - (-v) = v - u := by ring
    rw [heq]
    exact hlen
  have hpos := hC x hxC q hq1 hqQ (-v) (-u) (by linarith) hlen' hrange
    (S.image (fun t : ℝ => -t)) hmir.1 hmir.2
  have hsum : (∑ t ∈ S, ‖∑ m ∈ rightInterval ε x, (c x m : ℂ) *
        (1 : DirichletCharacter ℂ q) (m : ZMod q) /
          (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2) =
      (∑ t ∈ S.image (fun t : ℝ => -t), ‖∑ m ∈ rightInterval ε x, (c x m : ℂ) *
        (1 : DirichletCharacter ℂ q) (m : ZMod q) /
          (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2) := by
    calc
      (∑ t ∈ S, ‖∑ m ∈ rightInterval ε x, (c x m : ℂ) *
          (1 : DirichletCharacter ℂ q) (m : ZMod q) /
            (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2)
          = ∑ t ∈ S, ‖∑ m ∈ rightInterval ε x, (c x m : ℂ) *
              (1 : DirichletCharacter ℂ q) (m : ZMod q) /
                (m : ℂ) ^ ((1 / 2 : ℂ) + ((-t : ℝ) : ℂ) * I)‖ ^ 2 := by
            refine Finset.sum_congr rfl fun t _ => ?_
            exact (leaf_neg_tail_poly_norm_F9661 (ε := ε) (x := x) hε hx1 c q t).symm
      _ = ∑ t ∈ S.image (fun t : ℝ => -t), ‖∑ m ∈ rightInterval ε x, (c x m : ℂ) *
              (1 : DirichletCharacter ℂ q) (m : ZMod q) /
                (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 :=
            leaf_neg_tail_sum_image_F9661
              (fun t : ℝ => ‖∑ m ∈ rightInterval ε x, (c x m : ℂ) *
                (1 : DirichletCharacter ℂ q) (m : ZMod q) /
                  (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2) S
  have hbound : (∑ t ∈ S, ‖∑ m ∈ rightInterval ε x, (c x m : ℂ) *
        (1 : DirichletCharacter ℂ q) (m : ZMod q) /
          (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2) ≤
      C * x ^ (11 / 20 + ε) * Real.log x ^ (-A) := by
    rw [hsum]
    exact hpos
  exact leaf_neg_tail_scale_constant_F9661 (ε := ε) (x := x) (A := A) (C := C)
    (s := _) hx1 hA hbound

end LeanLab.BHP1997.Fable1129M1Lemma34
