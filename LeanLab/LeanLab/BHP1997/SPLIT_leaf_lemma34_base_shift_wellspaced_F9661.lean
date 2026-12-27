/-
Split of the leaf `leaf_lemma34_base_shift_wellspaced_F9661` of
`LeanLab.BHP1997.DecompF9661` into two tail leaves, with a sorry-free assembly. The sealed
statement is unchanged; the sealed declaration is neither imported nor used.

The target bounds the squared Dirichlet polynomial sum over every unit-spaced finite set in a
short interval lying in either one of the two tails
`exp((log x)^(1/3)) <= |t| <= x^(11/20+eps)`. The split separates the two disjuncts of that
range condition:

* Leaf 1 is the positive tail, where `exp((log x)^(1/3)) <= u <= v <= x^(11/20+eps)`.
* Leaf 2 is the negative tail, where `-x^(11/20+eps) <= u <= v <= -exp((log x)^(1/3))`.

The assembly takes the maximum of the two leaf constants and one, so the power and logarithm
factors are nonnegative above the threshold, and splits on the range disjunction. No step
uses the sealed leaf.

AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.BHP1997.Decomp514a
import LeanLab.BHP1997.PrimeSample905

namespace LeanLab.BHP1997.Fable1129M1Lemma34
open Classical Complex Decomp132 DecompC165b DecompC165d LowerShortC165
open scoped BigOperators
open MeasureTheory

/-- LEAF: 1 of 2, the positive tail of the well-spaced block estimate. With the same
coefficient family, divisor bound and coefficient identity as the target, this is the case
where the short interval `[u, v]` lies in the positive tail
`exp((log x)^(1/3)) <= u <= v <= x^(11/20+eps)`. It isolates the squared Dirichlet
polynomial bound over every unit-spaced finite set in one such interval. Non-vacuous: at
`a = 0` the identity gives `c = 0` for `0 <= x`, and both sides vanish; at `x = 1` the interval
collapses to the singleton `1`, and the empty set `S` makes the sum zero. -/
theorem leaf_wellspaced_positive_tail_F9661 (h4 : Thm4.Theorem4Paper)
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
  sorry

/-- LEAF: 2 of 2, the negative tail of the well-spaced block estimate. With the same
coefficient family, divisor bound and coefficient identity as the target, this is the case
where the short interval `[u, v]` lies in the negative tail
`-x^(11/20+eps) <= u <= v <= -exp((log x)^(1/3))`. It isolates the squared Dirichlet
polynomial bound over every unit-spaced finite set in one such interval. Non-vacuous: at
`a = 0` the identity gives `c = 0` for `0 <= x`, and both sides vanish; at `x = 1` the interval
collapses to the singleton `-1`, and the empty set `S` makes the sum zero.
CONDITIONAL on the positive tail estimate. Reflection preserves unit spacing
and the principal polynomial norms. -/
theorem leaf_wellspaced_negative_tail_F9661 (h4 : Thm4.Theorem4Paper)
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
  obtain ⟨C, hC⟩ := leaf_wellspaced_positive_tail_F9661 h4 h9 hε hε8 a ha c hc A hA
  refine ⟨C, ?_⟩
  intro x hx q hq hqQ u v huv hwidth htail S hS hspace
  let reflect : ℝ ↪ ℝ := ⟨fun t => -t, fun _ _ h => neg_injective h⟩
  have hsample : ∀ t ∈ S.map reflect, -v ≤ t ∧ t ≤ -u := by
    intro t ht
    obtain ⟨s, hs, rfl⟩ := Finset.mem_map.mp ht
    exact ⟨neg_le_neg (hS s hs).2, neg_le_neg (hS s hs).1⟩
  have hgap : ∀ t ∈ S.map reflect, ∀ t' ∈ S.map reflect, t ≠ t' → 1 ≤ |t - t'| := by
    intro t ht t' ht' hne
    obtain ⟨s, hs, rfl⟩ := Finset.mem_map.mp ht
    obtain ⟨s', hs', rfl⟩ := Finset.mem_map.mp ht'
    have hsne : s ≠ s' := fun h => hne (congrArg reflect h)
    change 1 ≤ |(-s) - (-s')|
    rw [show (-s) - (-s') = -(s - s') by ring, abs_neg]
    exact hspace s hs s' hs' hsne
  have hpositive := hC x hx q hq hqQ (-v) (-u) (neg_le_neg huv)
    (by linarith only [hwidth])
    ⟨by simpa only [neg_neg] using neg_le_neg htail.2,
      by simpa only [neg_neg] using neg_le_neg htail.1⟩
    (S.map reflect) hsample hgap
  have hnorm (t : ℝ) :
      ‖∑ m ∈ rightInterval ε x, (c x m : ℂ) * (1 : DirichletCharacter ℂ q) (m : ZMod q) /
          (m : ℂ) ^ ((1 / 2 : ℂ) + ((-t : ℝ) : ℂ) * I)‖ =
        ‖∑ m ∈ rightInterval ε x, (c x m : ℂ) * (1 : DirichletCharacter ℂ q) (m : ZMod q) /
          (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ := by
    simpa only [Thm4.half, star_one] using
      LeanLab.BHP1997.LowerSupply795.Recut888.norm_dirichlet_sum_neg_eq_star
        (c x) (rightInterval ε x) (1 : DirichletCharacter ℂ q) t
  rw [Finset.sum_map] at hpositive
  change (∑ t ∈ S, ‖∑ m ∈ rightInterval ε x, (c x m : ℂ) *
      (1 : DirichletCharacter ℂ q) (m : ZMod q) /
        (m : ℂ) ^ ((1 / 2 : ℂ) + ((-t : ℝ) : ℂ) * I)‖ ^ 2) ≤ _ at hpositive
  simpa only [hnorm] using hpositive

/-- The split statement, assembled from the two tail leaves with no sorry. The positive
tail leaf covers the first disjunct of the range condition, the negative tail leaf covers
the second, and the constant is the maximum of the two leaf constants and one so the power
and logarithm factors are nonnegative above the threshold. -/
theorem leaf_lemma34_base_shift_wellspaced_F9661_split (h4 : Thm4.Theorem4Paper)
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
      ((Real.exp (Real.log x ^ (1 / 3 : ℝ)) ≤ u ∧ v ≤ x ^ (11 / 20 + ε)) ∨
        (-x ^ (11 / 20 + ε) ≤ u ∧ v ≤ -Real.exp (Real.log x ^ (1 / 3 : ℝ)))) →
      ∀ S : Finset ℝ, (∀ t ∈ S, u ≤ t ∧ t ≤ v) →
        (∀ t ∈ S, ∀ t' ∈ S, t ≠ t' → 1 ≤ |t - t'|) →
        ∑ t ∈ S, ‖∑ m ∈ rightInterval ε x, (c x m : ℂ) *
            (1 : DirichletCharacter ℂ q) (m : ZMod q) /
              (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 ≤
          C * x ^ (11 / 20 + ε) * Real.log x ^ (-A) := by
  intro A hA
  obtain ⟨Cpos, hpos⟩ :=
    leaf_wellspaced_positive_tail_F9661 h4 h9 hε hε8 a ha c hc A hA
  obtain ⟨Cneg, hneg⟩ :=
    leaf_wellspaced_negative_tail_F9661 h4 h9 hε hε8 a ha c hc A hA
  refine ⟨max (max Cpos Cneg) 1, ?_⟩
  intro x hx q hq1 hq2 u v huv hvu hcond S hS1 hS2
  have hx1 : 1 ≤ x := le_trans (le_max_right _ _) hx
  have hxpos : Cpos ≤ x :=
    le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hx
  have hxneg : Cneg ≤ x :=
    le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hx
  have hx0 : 0 ≤ x := by linarith
  have hY : 0 ≤ x ^ (11 / 20 + ε) := Real.rpow_nonneg hx0 _
  have hlog : 0 ≤ Real.log x := Real.log_nonneg hx1
  have hL : 0 ≤ Real.log x ^ (-A) := Real.rpow_nonneg hlog _
  have hCpos : Cpos ≤ max (max Cpos Cneg) 1 :=
    le_trans (le_max_left _ _) (le_max_left _ _)
  have hCneg : Cneg ≤ max (max Cpos Cneg) 1 :=
    le_trans (le_max_right _ _) (le_max_left _ _)
  rcases hcond with hp | hn
  · refine (hpos x hxpos q hq1 hq2 u v huv hvu hp S hS1 hS2).trans ?_
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hCpos hY) hL
  · refine (hneg x hxneg q hq1 hq2 u v huv hvu hn S hS1 hS2).trans ?_
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hCneg hY) hL

end LeanLab.BHP1997.Fable1129M1Lemma34
