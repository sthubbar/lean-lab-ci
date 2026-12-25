/-
P0069 Baker Harman Pintz 1997, page 3 display 1.9 for b0, proved on page 52 through displays
5.18 to 5.23. Job P01, split of `LowerShortC165.lower_exceptional_mean_square`.

WHY THIS FILE EXISTS. The target keeps the last direct sorry of `LowerShortC165`. The finer
route files on main, such as `Fable1129RouteFrontier`, import `LowerShortC165`, so the target
cannot call them: that would be an import cycle. This file sits BELOW `LowerShortC165`. It
imports only what `LowerShortC165` imports, states two open leaves, and proves the exact
conclusion of the target from them. `LowerShortC165` then imports this file and its target has
no sorry of its own.

THE SPLIT, along the dichotomy `δχ = 1` or `δχ = 0` of display 1.9:
1. `leaf_P01_principal_window`, OPEN. The principal character. For large `x` every `q ≤ Q`
   lies below `Z ^ c1`, so the principal character is one on the support of b0 and the leaf
   carries no character at all: it is the mean square over `y` of the window sums of
   `b0(m) - v0 / log Y`. Paper: 5.2 and 5.4 give 5.18 for `χ0`, and 5.19 to 5.23 replace
   `W(y, z)` by `z y v0 / log Y`.
2. `leaf_P01_nonprincipal_exceptional`, OPEN. The non-principal characters outside the
   exceptional set, together with the count of the exceptional set. Here `δχ = 0`, so there is
   no main term. Paper: 5.1 with the exceptional set of page 19, then 5.3 of Lemma 29, which
   is 5.18 for `χ ≠ χ0`.

PROVED here, no admitted step: `sieveQ_lt_rpow`, `principal_window_sum_eq`,
`principal_integral_eq`, `sum_le_special_add_rest`. The assembly
`lower_exceptional_mean_square_of_leaves` is CONDITIONAL ON the two leaves and on the cited
Theorem 4 and Lemma 9, which stay explicit hypotheses.

Leaf 1 asks the principal bound for every `q ≤ Q`, also when the exceptional set would contain
the principal character. The paper proves 5.2 for every such `q`, so this matches the printed
route. No new definition. AI wrote the Lean code. Binary Goldbach is open; nothing here proves it.
-/
import LeanLab.BHP1997.Decomp514a
import LeanLab.BHP1997.LowerPrincipal517d

namespace LeanLab.BHP1997.SplitP01
open Classical Complex Decomp132 DecompC165b DecompC165d LowerShortC165
open scoped BigOperators
set_option maxHeartbeats 400000

/-! ### The two open leaves -/

/-- LEAF, OPEN. Class HARD. P0069 Baker Harman Pintz 1997, page 3 display 1.9 for b0 at the
principal character, proved on page 52: 5.18 for `χ0` from 5.2 and 5.4 of Lemma 29 on pages 43
and 44, then 5.19 to 5.23, which replace the Perron term `W(y, z)` by `z y v0 / log Y`.
The character is already removed: for large `x` and `q ≤ Q` the principal character modulo `q`
is one wherever `b0(m) ≠ 0`, see `principal_window_sum_eq`. So `q` enters only through the
window scale `q Q`. CONDITIONAL on the cited Theorem 4 and Lemma 9. -/
theorem leaf_P01_principal_window (h4 : Thm4.Theorem4Paper) (h9 : MeanValue132.Lemma9)
    (ω : ℝ → ℝ)
    (hω : LeanLab.ChenDoubleSieve.Wu04Functional.IsBuchstab ω)
    (hz : LeanLab.ChenDoubleSieve.Wu04Functional.ZeroBelowOne ω)
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1/10^8) :
    ∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ q : ℕ,
      1 ≤ q → q ≤ sieveQ ε x →
      ∀ z : ℝ, (q * sieveQ ε x : ℝ) / (6 * x ^ (11 / 20 + ε)) ≤ z →
        z ≤ 6 * q * sieveQ ε x / x ^ (11 / 20 + ε) →
        ∫ y in (x ^ (11 / 20 + ε) / 2)..(3 * x ^ (11 / 20 + ε)),
          ‖∑ m ∈ (rightInterval ε x).filter
              (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + y * z),
            ((lowerShortWeight ω ε x m : ℂ) -
              lowerV0 ω ε / Real.log (x ^ (11 / 20 + ε)))‖ ^ 2 ≤
                C * ((q : ℝ) * sieveQ ε x) ^ 2 *
                  x ^ (11 / 20 + ε) * Real.log x ^ (-A) := by
  sorry

/-- LEAF, OPEN. Class HARD. P0069 Baker Harman Pintz 1997, page 3 display 1.9 for b0 at the
non-principal characters, where `δχ = 0`: the exceptional set of page 19 with its count
`|E_q| ≪ q^(1/2) L^(-2A)`, display 5.1 on page 43 for b0 through Lemmas 33 to 35 on pages 48 to
50, and 5.3 of Lemma 29 on page 43, which is 5.18 on page 52 for `χ ≠ χ0`.
CONDITIONAL on the cited Theorem 4 and Lemma 9. -/
theorem leaf_P01_nonprincipal_exceptional (h4 : Thm4.Theorem4Paper) (h9 : MeanValue132.Lemma9)
    (ω : ℝ → ℝ)
    (hω : LeanLab.ChenDoubleSieve.Wu04Functional.IsBuchstab ω)
    (hz : LeanLab.ChenDoubleSieve.Wu04Functional.ZeroBelowOne ω)
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1/10^8) :
    ∃ E : ℝ → ℝ → (q : ℕ) → Finset (DirichletCharacter ℂ q),
      ∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ q : ℕ,
        1 ≤ q → q ≤ sieveQ ε x →
        ((E A x q).card : ℝ) ≤ C * (q : ℝ) ^ (1 / 2 : ℝ) * Real.log x ^ (-2 * A) ∧
        ∀ z : ℝ, (q * sieveQ ε x : ℝ) / (6 * x ^ (11 / 20 + ε)) ≤ z →
          z ≤ 6 * q * sieveQ ε x / x ^ (11 / 20 + ε) →
          ∑ χ ∈ ((Finset.univ : Finset (DirichletCharacter ℂ q)) \ E A x q).filter
              (fun χ => χ ≠ 1),
            ∫ y in (x ^ (11 / 20 + ε) / 2)..(3 * x ^ (11 / 20 + ε)),
              ‖∑ m ∈ (rightInterval ε x).filter
                  (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + y * z),
                ((lowerShortWeight ω ε x m : ℂ) * χ (m : ZMod q))‖ ^ 2 ≤
                    C * ((q : ℝ) * sieveQ ε x) ^ 2 *
                      x ^ (11 / 20 + ε) * Real.log x ^ (-A) := by
  sorry

/-! ### Proved elementary steps -/

/-- Page 3, `Q = ⌊H^(1/2) / 2⌋` with `H = Y^(2 (1/16 - 10^-5))`: for `x ≥ 1` this is below
`x ^ (11/200)`, the lower bound of `Z ^ c1` in `scaleZ_rpow_ge`. PROVED. -/
theorem sieveQ_lt_rpow {ε x : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1/10^8) (hx : 1 ≤ x) :
    (sieveQ ε x : ℝ) < x ^ (11 / 200 : ℝ) := by
  have hx0 : 0 < x := by linarith
  have hfl : (sieveQ ε x : ℝ) ≤
      ((x ^ (11 / 20 + ε)) ^ ((2 : ℝ) * (1 / 16 - 1 / 10 ^ 5))) ^ (1 / 2 : ℝ) / 2 := by
    unfold sieveQ
    exact Nat.floor_le (by positivity)
  have e1 : ((x ^ (11 / 20 + ε)) ^ ((2 : ℝ) * (1 / 16 - 1 / 10 ^ 5))) ^ (1 / 2 : ℝ) =
      x ^ ((11 / 20 + ε) * ((2 : ℝ) * (1 / 16 - 1 / 10 ^ 5)) * (1 / 2)) := by
    rw [← Real.rpow_mul hx0.le, ← Real.rpow_mul hx0.le]
  have hexp : (11 / 20 + ε) * ((2 : ℝ) * (1 / 16 - 1 / 10 ^ 5)) * (1 / 2) ≤ 11 / 200 := by
    nlinarith
  have e2 : x ^ ((11 / 20 + ε) * ((2 : ℝ) * (1 / 16 - 1 / 10 ^ 5)) * (1 / 2)) ≤
      x ^ (11 / 200 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx hexp
  have hpos : 0 < x ^ ((11 / 20 + ε) * ((2 : ℝ) * (1 / 16 - 1 / 10 ^ 5)) * (1 / 2)) :=
    Real.rpow_pos_of_pos hx0 _
  rw [e1] at hfl
  linarith

/-- Page 51, the remark after 5.15, used on page 52 for `q ≤ Q`: on any part of J the sum of
`b0(m) χ0(m) - δ(χ0) v0 / log Y` equals the sum of `b0(m) - v0 / log Y`, because the prime
factors of every term of b0 exceed `Z ^ c1 > Q ≥ q`. PROVED. -/
theorem principal_window_sum_eq (ω : ℝ → ℝ) {ε x : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1/10^8)
    (hx : 1 ≤ x) {q : ℕ} (hq : 1 ≤ q) (hqQ : q ≤ sieveQ ε x)
    (p : ℕ → Prop) [DecidablePred p] :
    ∑ m ∈ (rightInterval ε x).filter p,
      ((lowerShortWeight ω ε x m : ℂ) * (1 : DirichletCharacter ℂ q) (m : ZMod q) -
        Thm2.delta (1 : DirichletCharacter ℂ q) * lowerV0 ω ε /
          Real.log (x ^ (11 / 20 + ε))) =
    ∑ m ∈ (rightInterval ε x).filter p,
      ((lowerShortWeight ω ε x m : ℂ) - lowerV0 ω ε / Real.log (x ^ (11 / 20 + ε))) := by
  obtain ⟨hZc, hZ1⟩ := scaleZ_rpow_ge hε hε8 hx
  have hQlt := sieveQ_lt_rpow hε hε8 hx
  have hqr : (q : ℝ) ≤ sieveQ ε x := by exact_mod_cast hqQ
  have hqZ : (q : ℝ) < scaleZ ε x ^ ((1+7*(2*(1/16-1/10^5)))/15-ε) := by linarith
  have hd : Thm2.delta (1 : DirichletCharacter ℂ q) = 1 := by simp [Thm2.delta]
  refine Finset.sum_congr rfl fun m hm => ?_
  rw [hd, one_mul]
  by_cases h0 : rawLower ε x m = 0
  · simp [lowerShortWeight, h0]
  · have hmJ := (Finset.mem_filter.mp hm).1
    unfold rightInterval at hmJ
    have hmY : ⌊x ^ (11 / 20 + ε)⌋₊ < m := (Finset.mem_Ioc.mp hmJ).1
    have hYm : x ^ (11 / 20 + ε) < (m : ℝ) := by
      have := Nat.lt_floor_add_one (x ^ (11 / 20 + ε))
      have h' : ((⌊x ^ (11 / 20 + ε)⌋₊ : ℕ) : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast hmY
      linarith
    have hxY : x ^ (11 / 200 : ℝ) ≤ x ^ (11 / 20 + ε) :=
      Real.rpow_le_rpow_of_exponent_le hx (by linarith)
    have hqm : q < m := by
      have : (q : ℝ) < m := by linarith
      exact_mod_cast this
    have hcop := rawLower_coprime hZ1 hq hqm hqZ h0
    have hu : IsUnit (m : ZMod q) := (ZMod.isUnit_iff_coprime m q).mpr hcop
    rw [MulChar.one_apply hu, mul_one]

/-- Page 3 display 1.9 at the principal character: the `y` integral of the squared window sums
with `χ0` and `δ(χ0)` equals the one with no character. PROVED from
`principal_window_sum_eq`. -/
theorem principal_integral_eq (ω : ℝ → ℝ) {ε x : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1/10^8)
    (hx : 1 ≤ x) {q : ℕ} (hq : 1 ≤ q) (hqQ : q ≤ sieveQ ε x) (z : ℝ) :
    (∫ y in (x ^ (11 / 20 + ε) / 2)..(3 * x ^ (11 / 20 + ε)),
      ‖∑ m ∈ (rightInterval ε x).filter
          (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + y * z),
        ((lowerShortWeight ω ε x m : ℂ) * (1 : DirichletCharacter ℂ q) (m : ZMod q) -
          Thm2.delta (1 : DirichletCharacter ℂ q) * lowerV0 ω ε /
            Real.log (x ^ (11 / 20 + ε)))‖ ^ 2) =
    ∫ y in (x ^ (11 / 20 + ε) / 2)..(3 * x ^ (11 / 20 + ε)),
      ‖∑ m ∈ (rightInterval ε x).filter
          (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + y * z),
        ((lowerShortWeight ω ε x m : ℂ) -
          lowerV0 ω ε / Real.log (x ^ (11 / 20 + ε)))‖ ^ 2 := by
  refine intervalIntegral.integral_congr (fun y _ => ?_)
  rw [principal_window_sum_eq ω hε hε8 hx hq hqQ]

/-- Bookkeeping for the split of a sum of nonnegative terms at one special index: the sum over
`s` is at most the special term plus the sum over the other indices, where the summand may be
replaced by any function that agrees with it off the special index. PROVED. -/
theorem sum_le_special_add_rest {α : Type*} (s : Finset α) (a : α)
    [DecidablePred fun χ : α => χ ≠ a] (f g : α → ℝ)
    (hf : 0 ≤ f a) (hfg : ∀ χ, χ ≠ a → f χ = g χ) :
    ∑ χ ∈ s, f χ ≤ f a + ∑ χ ∈ s.filter (fun χ => χ ≠ a), g χ := by
  rw [← Finset.sum_filter_add_sum_filter_not s (fun χ => χ ≠ a) f]
  have h1 : ∑ χ ∈ s.filter (fun χ => χ ≠ a), f χ =
      ∑ χ ∈ s.filter (fun χ => χ ≠ a), g χ :=
    Finset.sum_congr rfl fun χ hχ => hfg χ (Finset.mem_filter.mp hχ).2
  have h2 : ∑ χ ∈ s.filter (fun χ => ¬ χ ≠ a), f χ ≤ f a := by
    have hall : ∀ χ ∈ s.filter (fun χ => ¬ χ ≠ a), f χ = f a := by
      intro χ hχ
      have := (Finset.mem_filter.mp hχ).2
      rw [not_not.mp this]
    rw [Finset.sum_congr rfl hall, Finset.sum_const, nsmul_eq_mul]
    have hcard : ((s.filter (fun χ => ¬ χ ≠ a)).card : ℝ) ≤ 1 := by
      have : (s.filter (fun χ => ¬ χ ≠ a)).card ≤ 1 := by
        apply Finset.card_le_one.mpr
        intro b hb c hc
        rw [not_not.mp (Finset.mem_filter.mp hb).2, not_not.mp (Finset.mem_filter.mp hc).2]
      exact_mod_cast this
    nlinarith
  linarith

/-! ### The target from the two leaves -/

/-- P0069 Baker Harman Pintz 1997, page 3 display 1.9 for b0, page 52: the exact conclusion of
`LowerShortC165.lower_exceptional_mean_square`, from the two leaves of this file. The sum over
`χ` outside the exceptional set splits into the principal character, where
`principal_integral_eq` removes the character, and the non-principal characters, where
`δχ = 0`. No admitted step of its own. CONDITIONAL ON `leaf_P01_principal_window`,
`leaf_P01_nonprincipal_exceptional` and the cited Theorem 4 and Lemma 9. -/
theorem lower_exceptional_mean_square_of_leaves (h4 : Thm4.Theorem4Paper)
    (h9 : MeanValue132.Lemma9)
    (ω : ℝ → ℝ)
    (hω : LeanLab.ChenDoubleSieve.Wu04Functional.IsBuchstab ω)
    (hz : LeanLab.ChenDoubleSieve.Wu04Functional.ZeroBelowOne ω)
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1/10^8) :
    ∃ E : ℝ → ℝ → (q : ℕ) → Finset (DirichletCharacter ℂ q),
      ∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ q : ℕ,
        1 ≤ q → q ≤ sieveQ ε x →
        ((E A x q).card : ℝ) ≤ C * (q : ℝ) ^ (1 / 2 : ℝ) * Real.log x ^ (-2 * A) ∧
        ∀ z : ℝ, (q * sieveQ ε x : ℝ) / (6 * x ^ (11 / 20 + ε)) ≤ z →
          z ≤ 6 * q * sieveQ ε x / x ^ (11 / 20 + ε) →
          ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)) \ E A x q,
            ∫ y in (x ^ (11 / 20 + ε) / 2)..(3 * x ^ (11 / 20 + ε)),
              ‖∑ m ∈ (rightInterval ε x).filter
                  (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + y * z),
                ((lowerShortWeight ω ε x m : ℂ) * χ (m : ZMod q) -
                  Thm2.delta χ * lowerV0 ω ε / Real.log (x ^ (11 / 20 + ε)))‖ ^ 2 ≤
                    C * ((q : ℝ) * sieveQ ε x) ^ 2 *
                      x ^ (11 / 20 + ε) * Real.log x ^ (-A) := by
  obtain ⟨E, hE⟩ := leaf_P01_nonprincipal_exceptional h4 h9 ω hω hz hε hε8
  refine ⟨E, fun A hA => ?_⟩
  obtain ⟨C1, hC1⟩ := leaf_P01_principal_window h4 h9 ω hω hz hε hε8 A hA
  obtain ⟨C2, hC2⟩ := hE A hA
  have hc1 : C1 ≤ |C1| := le_abs_self C1
  have hc2 : C2 ≤ |C2| := le_abs_self C2
  have ha1 : 0 ≤ |C1| := abs_nonneg C1
  have ha2 : 0 ≤ |C2| := abs_nonneg C2
  refine ⟨|C1| + |C2| + 1, fun x hx q hq hqQ => ?_⟩
  have hx1 : C1 ≤ x := by linarith
  have hx2 : C2 ≤ x := by linarith
  have hxone : 1 ≤ x := by linarith
  have hlog : 0 ≤ Real.log x := Real.log_nonneg hxone
  obtain ⟨hcard, hNP⟩ := hC2 x hx2 q hq hqQ
  refine ⟨?_, fun z hz1 hz2 => ?_⟩
  · have hR : 0 ≤ (q : ℝ) ^ (1 / 2 : ℝ) * Real.log x ^ (-2 * A) :=
      mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg q) _) (Real.rpow_nonneg hlog _)
    calc ((E A x q).card : ℝ) ≤ C2 * (q : ℝ) ^ (1 / 2 : ℝ) * Real.log x ^ (-2 * A) := hcard
      _ ≤ (|C1| + |C2| + 1) * (q : ℝ) ^ (1 / 2 : ℝ) * Real.log x ^ (-2 * A) := by
        rw [mul_assoc, mul_assoc]
        exact mul_le_mul_of_nonneg_right (by linarith) hR
  · have hP := (principal_integral_eq ω hε hε8 hxone hq hqQ z).le.trans
      (hC1 x hx1 q hq hqQ z hz1 hz2)
    have hN := hNP z hz1 hz2
    have hY0 : 0 ≤ x ^ (11 / 20 + ε) := Real.rpow_nonneg (by linarith) _
    have hR : 0 ≤ ((q : ℝ) * sieveQ ε x) ^ 2 * x ^ (11 / 20 + ε) * Real.log x ^ (-A) :=
      mul_nonneg (mul_nonneg (sq_nonneg _) hY0) (Real.rpow_nonneg hlog _)
    refine le_trans (sum_le_special_add_rest _ 1 _
      (fun χ : DirichletCharacter ℂ q =>
        ∫ y in (x ^ (11 / 20 + ε) / 2)..(3 * x ^ (11 / 20 + ε)),
          ‖∑ m ∈ (rightInterval ε x).filter
              (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + y * z),
            ((lowerShortWeight ω ε x m : ℂ) * χ (m : ZMod q))‖ ^ 2) ?_ ?_) ?_
    · exact intervalIntegral.integral_nonneg (by linarith) (fun y _ => by positivity)
    · intro χ hχ
      have hd : Thm2.delta χ = 0 := by simp [Thm2.delta, hχ]
      simp only [hd, zero_mul, zero_div, sub_zero]
    · have hsum : (|C1| + |C2| + 1 - C1 - C2) *
          (((q : ℝ) * sieveQ ε x) ^ 2 * x ^ (11 / 20 + ε) * Real.log x ^ (-A)) ≥ 0 :=
        mul_nonneg (by linarith) hR
      linarith [hP, hN, hsum]

end LeanLab.BHP1997.SplitP01
