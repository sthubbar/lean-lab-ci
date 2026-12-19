/-
P0069 Baker Harman Pintz 1997, page 43 display 5.2. CLOUD S5, burst fable-20261129, step
m1-cut, stacked on Fable1129M1Kept.lean.

The paper proves display 5.2 for FULL sums over J. The lab needs it for every prefix
`{m ∈ J, m ≤ i}`, the definition `Fable1129M1Kept.Prefix52`, because of the lab factor
`lowerFactor`. This file isolates the cost of the sharp cut in one place.

* `Full52 ε κ b`: display 5.2 for the full sum over J, with the lower end of the range of t
  at `exp(κ L^(1/3))`. The paper's display is `κ = 1`.
* `LogBounded52 ε B b`: the pointwise bound `|b(m)| ≤ C L^B` on J.
* LEAF `leaf_cut_inequality`: the truncation inequality for a real coefficient sequence on J,
  one fixed x. Pure harmonic analysis, no number theory.
* PROVED `full52_mono`: a smaller κ is the stronger statement.
* PROVED `log_rpow_exp_absorb` and `cut_arith`, and the assembly
  `prefix52_of_full52 : Full52 ε (1/2) b → LogBounded52 ε B b → Prefix52 ε b`.

The hypothesis is `κ = 1/2`, not the paper's `κ = 1`. With `κ = 1` the implication is FALSE
for bounded families: see the counterexample in notes/fable-20261129/BHP1997-m1-cut.md, a
smooth block around the cut carrying the oscillation `cos((T0 - L^10) log m)`.

AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.BHP1997.Fable1129M1Kept

namespace LeanLab.BHP1997.Fable1129M1Cut
open Classical Complex DecompC165b LowerShortC165 DQLeaf518Split Fable1129M1Split Fable1129M1Kept
open scoped BigOperators
open MeasureTheory

/-- P0069 Baker Harman Pintz 1997, page 43 display 5.2 for the principal character and the
full sum over J: `∫_{T ≤ |t| ≤ Y} |G(1/2+it, χ0)|^2 / (T2^2 + t^2) dt ≪ (Y / T2^2) L^(-A)`
with `T2 = Y / qQ` and lower end `T = exp(κ L^(1/3))`. The paper's display is `κ = 1`, where
`T = T0`. Same shape as `Fable1129M1Kept.Prefix52` without the cut. -/
def Full52 (ε κ : ℝ) (b : ℝ → ℕ → ℝ) : Prop :=
  ∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ q : ℕ, 1 ≤ q → q ≤ sieveQ ε x →
    (∫ t in (-x ^ (11 / 20 + ε))..(-Real.exp (κ * Real.log x ^ (1 / 3 : ℝ))),
        ‖∑ m ∈ rightInterval ε x, (b x m : ℂ) *
            (1 : DirichletCharacter ℂ q) (m : ZMod q) / (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 /
          ((x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2 + t ^ 2)) +
      (∫ t in (Real.exp (κ * Real.log x ^ (1 / 3 : ℝ)))..(x ^ (11 / 20 + ε)),
        ‖∑ m ∈ rightInterval ε x, (b x m : ℂ) *
            (1 : DirichletCharacter ℂ q) (m : ZMod q) / (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 /
          ((x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2 + t ^ 2)) ≤
      C * (x ^ (11 / 20 + ε) / (x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2) *
        Real.log x ^ (-A)

/-- P0069 page 43, the standing size condition on the coefficients of Lemma 29, in the weak
form `|b(m)| ≤ C L^B` for m in J and large x. The kept families of display 5.15 on pages 50
and 51 are bounded by a divisor function; a family bounded by 1, such as an indicator, has
`B = 0`. -/
def LogBounded52 (ε B : ℝ) (b : ℝ → ℕ → ℝ) : Prop :=
  ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ m ∈ rightInterval ε x, |b x m| ≤ C * Real.log x ^ B

/-! ### The truncation LEAF

For real coefficients `c` on J with `|c| ≤ M` and a cut `i`, the 5.2 integral of the prefix
polynomial over `T0 ≤ |t| ≤ Y`, `T0 = exp(L^(1/3))`, is at most
`K L^k (F + sqrt(F M^2 D)) + K M^2 D exp(-L^(1/3)/4)` where `D = Y / T2^2` and `F` is the 5.2
integral of the full polynomial over the LARGER range `exp(L^(1/3)/2) ≤ |t| ≤ Y`.
Proof plan in notes/fable-20261129/BHP1997-m1-cut.md: the truncated Dirichlet integral
writes the prefix polynomial at height t as half the full one plus a truncated Hilbert
transform of the full one in the height; heights below `T0^(1/2)` are at distance at least
`|t|/2` and cost `T0^(-1/2)` by Cauchy's inequality and the mean value theorem; heights in the
range of F cost `L F` near the diagonal and below it, and the square root term above it by
the mean value theorem; heights above Y cost `M^2 L^2 / T2`. Checked by hand there, including
the empty prefix `i = ⌊Y⌋`. -/

/-- LEAF: the truncation step that the lab adds under display 5.2 of P0069 page 43; the
paper's tool for sharp cuts is the truncated Perron formula of its page 22, Titchmarsh
Lemma 3.12. Class HARD, pure harmonic analysis for one fixed x, no number theory: the prefix
integral over `T0 ≤ |t| ≤ Y` is at most `K L^k (F + sqrt(F M^2 D)) + K M^2 D exp(-L^(1/3)/4)`,
with F the full integral over `exp(L^(1/3)/2) ≤ |t| ≤ Y`, `D = Y / T2^2`, `|c| ≤ M` on J.
See the section comment above and notes/fable-20261129/BHP1997-m1-cut.md. -/
theorem leaf_cut_inequality {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) :
    ∃ K k : ℝ, 0 ≤ K ∧ 0 ≤ k ∧ ∀ x : ℝ, K ≤ x → ∀ q : ℕ, 1 ≤ q → q ≤ sieveQ ε x →
      ∀ (c : ℕ → ℝ) (M : ℝ), (∀ m ∈ rightInterval ε x, |c m| ≤ M) →
      ∀ i ∈ Finset.Icc ⌊x ^ (11 / 20 + ε)⌋₊ ⌊2 * x ^ (11 / 20 + ε)⌋₊,
      (∫ t in (-x ^ (11 / 20 + ε))..(-Real.exp (Real.log x ^ (1 / 3 : ℝ))),
          ‖∑ m ∈ (rightInterval ε x).filter (fun m => m ≤ i), (c m : ℂ) *
              (1 : DirichletCharacter ℂ q) (m : ZMod q) / (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 /
            ((x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2 + t ^ 2)) +
        (∫ t in (Real.exp (Real.log x ^ (1 / 3 : ℝ)))..(x ^ (11 / 20 + ε)),
          ‖∑ m ∈ (rightInterval ε x).filter (fun m => m ≤ i), (c m : ℂ) *
              (1 : DirichletCharacter ℂ q) (m : ZMod q) / (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 /
            ((x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2 + t ^ 2)) ≤
        K * Real.log x ^ k *
          (((∫ t in (-x ^ (11 / 20 + ε))..(-Real.exp (1 / 2 * Real.log x ^ (1 / 3 : ℝ))),
              ‖∑ m ∈ rightInterval ε x, (c m : ℂ) *
                  (1 : DirichletCharacter ℂ q) (m : ZMod q) /
                    (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 /
                ((x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2 + t ^ 2)) +
            (∫ t in (Real.exp (1 / 2 * Real.log x ^ (1 / 3 : ℝ)))..(x ^ (11 / 20 + ε)),
              ‖∑ m ∈ rightInterval ε x, (c m : ℂ) *
                  (1 : DirichletCharacter ℂ q) (m : ZMod q) /
                    (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 /
                ((x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2 + t ^ 2))) +
           Real.sqrt (((∫ t in (-x ^ (11 / 20 + ε))..(-Real.exp (1 / 2 * Real.log x ^ (1 / 3 : ℝ))),
              ‖∑ m ∈ rightInterval ε x, (c m : ℂ) *
                  (1 : DirichletCharacter ℂ q) (m : ZMod q) /
                    (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 /
                ((x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2 + t ^ 2)) +
            (∫ t in (Real.exp (1 / 2 * Real.log x ^ (1 / 3 : ℝ)))..(x ^ (11 / 20 + ε)),
              ‖∑ m ∈ rightInterval ε x, (c m : ℂ) *
                  (1 : DirichletCharacter ℂ q) (m : ZMod q) /
                    (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 /
                ((x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2 + t ^ 2))) *
             (M ^ 2 * (x ^ (11 / 20 + ε) / (x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2)))) +
        K * (M ^ 2 * (x ^ (11 / 20 + ε) / (x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2)) *
          Real.exp (-(1 / 4) * Real.log x ^ (1 / 3 : ℝ)) := by
  sorry

/-- Page 43 display 5.2: one range of t shrinks when its lower end grows, because the integrand
is nonnegative. Holds for any order of the three points. -/
theorem range52_mono (S : Finset ℕ) (c : ℕ → ℂ) {T Y a a' : ℝ} (hT : 0 < T) (haa : a ≤ a') :
    (∫ t in (-Y)..(-a'), ‖∑ m ∈ S, c m / (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 /
        (T ^ 2 + t ^ 2)) +
      (∫ t in a'..Y, ‖∑ m ∈ S, c m / (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 /
        (T ^ 2 + t ^ 2)) ≤
    (∫ t in (-Y)..(-a), ‖∑ m ∈ S, c m / (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 /
        (T ^ 2 + t ^ 2)) +
      (∫ t in a..Y, ‖∑ m ∈ S, c m / (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 /
        (T ^ 2 + t ^ 2)) := by
  have hc : Continuous (fun t : ℝ => ‖∑ m ∈ S, c m / (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 /
      (T ^ 2 + t ^ 2)) :=
    Continuous.div ((dirichlet_poly_continuous S c).norm.pow 2) (by fun_prop)
      fun t => by positivity
  have hi : ∀ u v : ℝ, IntervalIntegrable (fun t : ℝ =>
      ‖∑ m ∈ S, c m / (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 / (T ^ 2 + t ^ 2))
      volume u v := fun u v => hc.intervalIntegrable u v
  have h1 := intervalIntegral.integral_add_adjacent_intervals (hi a a') (hi a' Y)
  have h2 := intervalIntegral.integral_add_adjacent_intervals (hi (-Y) (-a')) (hi (-a') (-a))
  have n1 := integral52_nonneg S c T haa
  have n2 := integral52_nonneg S c T (neg_le_neg haa)
  linarith

/-- Page 43 display 5.2 for the full sum: a lower end `exp(κ L^(1/3))` with smaller κ is the
stronger statement. In particular `Full52 ε (1/2) b` implies the paper's `Full52 ε 1 b`. -/
theorem full52_mono {ε κ κ' : ℝ} {b : ℝ → ℕ → ℝ} (hκ : κ ≤ κ') (h : Full52 ε κ b) :
    Full52 ε κ' b := by
  intro A hA
  obtain ⟨C, hC⟩ := h A hA
  refine ⟨max C 1, fun x hx q hq hqs => ?_⟩
  have hx1 : (1 : ℝ) ≤ x := le_trans (le_max_right _ _) hx
  have hY : 0 < x ^ (11 / 20 + ε) := Real.rpow_pos_of_pos (by linarith) _
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have hs : (0 : ℝ) < sieveQ ε x := by exact_mod_cast lt_of_lt_of_le hq hqs
  have hT : 0 < x ^ (11 / 20 + ε) / (q * sieveQ ε x) := div_pos hY (by positivity)
  have hl : 0 ≤ Real.log x ^ (1 / 3 : ℝ) := Real.rpow_nonneg (Real.log_nonneg hx1) _
  have he : Real.exp (κ * Real.log x ^ (1 / 3 : ℝ)) ≤ Real.exp (κ' * Real.log x ^ (1 / 3 : ℝ)) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hκ hl)
  have hm := range52_mono (rightInterval ε x)
    (fun m => (b x m : ℂ) * (1 : DirichletCharacter ℂ q) (m : ZMod q)) (Y := x ^ (11 / 20 + ε))
    hT he
  have h0 := hC x (le_trans (le_max_left _ _) hx) q hq hqs
  have hK0 : 0 ≤ x ^ (11 / 20 + ε) / (x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2 *
      Real.log x ^ (-A) := by
    have := Real.rpow_nonneg (Real.log_nonneg hx1) (-A)
    positivity
  have hCm : C * (x ^ (11 / 20 + ε) / (x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2) *
      Real.log x ^ (-A) ≤ max C 1 * (x ^ (11 / 20 + ε) /
        (x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2) * Real.log x ^ (-A) := by
    rw [mul_assoc, mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) hK0
  exact (hm.trans h0).trans hCm

/-- Standard: any power of `L = log x` is absorbed by `exp(-L^(1/3)/4)` for large x. This is
the size relation `T0^(-1/4) ≪ L^(-E)` behind page 43, `T0 = exp(L^(1/3))`. -/
theorem log_rpow_exp_absorb (E : ℝ) :
    ∃ X : ℝ, ∀ x : ℝ, X ≤ x →
      Real.log x ^ E * Real.exp (-(1 / 4) * Real.log x ^ (1 / 3 : ℝ)) ≤ 1 := by
  have h1 := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (3 * E) (1 / 4) (by norm_num)
  have h2 : Filter.Tendsto (fun x : ℝ => Real.log x ^ (1 / 3 : ℝ)) Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 3)).comp Real.tendsto_log_atTop
  have h3 := (h1.comp h2).eventually_lt_const zero_lt_one
  obtain ⟨X, hX⟩ := Filter.eventually_atTop.mp h3
  refine ⟨max X 1, fun x hx => ?_⟩
  have hx1 : (1 : ℝ) ≤ x := le_trans (le_max_right _ _) hx
  have hl : 0 ≤ Real.log x := Real.log_nonneg hx1
  have h := (hX x (le_trans (le_max_left _ _) hx)).le
  simp only [Function.comp] at h
  rw [← Real.rpow_mul hl] at h
  have e : (1 / 3 : ℝ) * (3 * E) = E := by ring
  rw [e] at h
  exact h

/-- Real arithmetic of the assembly: the three terms of `leaf_cut_inequality` are each at most
a constant times `D L^(-A)` once the full sum bound holds with exponent `2A + 2B + 2k`. -/
theorem cut_arith {K k A B C1 Cb D l e IP IF M : ℝ} (hK : 0 ≤ K) (hk : 0 ≤ k) (hA : 0 < A)
    (hB : 0 ≤ B) (hD : 0 ≤ D) (hl1 : 1 ≤ l) (hM : M = Cb * l ^ B)
    (hl : IP ≤ K * l ^ k * (IF + Real.sqrt (IF * (M ^ 2 * D))) + K * (M ^ 2 * D) * e)
    (hf : IF ≤ C1 * D * l ^ (-(2 * A + 2 * B + 2 * k)))
    (h3 : l ^ (2 * B + A) * e ≤ 1) :
    IP ≤ (K * |C1| + K * Real.sqrt |C1| * |Cb| + K * Cb ^ 2) * D * l ^ (-A) := by
  have l0 : 0 < l := by linarith
  have hA' : l ^ (-(2 * A + 2 * B + 2 * k)) =
      l ^ (-A - k) * l ^ (-A - k) * (l ^ (-B) * l ^ (-B)) := by
    rw [← Real.rpow_add l0, ← Real.rpow_add l0, ← Real.rpow_add l0]; congr 1; ring
  have hva : l ^ (-B) * l ^ B = 1 := by
    rw [← Real.rpow_add l0]; simp
  have hku : l ^ k * l ^ (-A - k) = l ^ (-A) := by
    rw [← Real.rpow_add l0]; congr 1; ring
  have hAw : l ^ (2 * B + A) * l ^ (-A) = l ^ B * l ^ B := by
    rw [← Real.rpow_add l0, ← Real.rpow_add l0]; congr 1; ring
  have hu1 : l ^ (-A - k) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hl1 (by linarith)
  have hv1 : l ^ (-B) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hl1 (by linarith)
  rw [hA'] at hf
  clear hA'
  set u := l ^ (-A - k)
  set v := l ^ (-B)
  set a := l ^ B
  set w := l ^ (-A)
  set lk := l ^ k
  have u0 : 0 < u := Real.rpow_pos_of_pos l0 _
  have v0 : 0 < v := Real.rpow_pos_of_pos l0 _
  have w0 : 0 < w := Real.rpow_pos_of_pos l0 _
  have lk0 : 0 < lk := Real.rpow_pos_of_pos l0 _
  have c0 : 0 ≤ |C1| := abs_nonneg _
  have hF : IF ≤ |C1| * D * (u * u * (v * v)) :=
    hf.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self _) hD)
      (by positivity))
  have hM2 : M ^ 2 * D = Cb ^ 2 * (a * a) * D := by rw [hM]; ring
  have hMD : 0 ≤ M ^ 2 * D := mul_nonneg (sq_nonneg _) hD
  have huvv : u * (v * v) ≤ 1 := by
    have := mul_le_mul hu1 (mul_le_mul hv1 hv1 v0.le zero_le_one) (by positivity) zero_le_one
    simpa using this
  have hs : Real.sqrt |C1| ^ 2 = |C1| := Real.sq_sqrt c0
  have hc : |Cb| ^ 2 = Cb ^ 2 := sq_abs _
  have hy0 : 0 ≤ Real.sqrt |C1| * |Cb| * D * u :=
    mul_nonneg (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (abs_nonneg _)) hD) u0.le
  have hsq : Real.sqrt (IF * (M ^ 2 * D)) ≤ Real.sqrt |C1| * |Cb| * D * u := by
    refine Real.sqrt_le_iff.mpr ⟨hy0, ?_⟩
    calc IF * (M ^ 2 * D) ≤ |C1| * D * (u * u * (v * v)) * (M ^ 2 * D) :=
          mul_le_mul_of_nonneg_right hF hMD
      _ = |C1| * Cb ^ 2 * D ^ 2 * u ^ 2 * (v * a) ^ 2 := by rw [hM2]; ring
      _ = (Real.sqrt |C1| * |Cb| * D * u) ^ 2 := by
          rw [hva, mul_pow, mul_pow, mul_pow, hs, hc]; ring
  have t1 : K * lk * IF ≤ K * |C1| * D * w := by
    calc K * lk * IF ≤ K * lk * (|C1| * D * (u * u * (v * v))) :=
          mul_le_mul_of_nonneg_left hF (mul_nonneg hK lk0.le)
      _ = K * |C1| * D * (lk * u) * (u * (v * v)) := by ring
      _ ≤ K * |C1| * D * (lk * u) * 1 :=
          mul_le_mul_of_nonneg_left huvv
            (mul_nonneg (mul_nonneg (mul_nonneg hK c0) hD) (mul_nonneg lk0.le u0.le))
      _ = K * |C1| * D * w := by rw [hku]; ring
  have t2 : K * lk * Real.sqrt (IF * (M ^ 2 * D)) ≤ K * Real.sqrt |C1| * |Cb| * D * w := by
    calc K * lk * Real.sqrt (IF * (M ^ 2 * D)) ≤ K * lk * (Real.sqrt |C1| * |Cb| * D * u) :=
          mul_le_mul_of_nonneg_left hsq (mul_nonneg hK lk0.le)
      _ = K * Real.sqrt |C1| * |Cb| * D * (lk * u) := by ring
      _ = K * Real.sqrt |C1| * |Cb| * D * w := by rw [hku]
  have hae : a * a * e ≤ w := by
    calc a * a * e = l ^ (2 * B + A) * e * w := by rw [← hAw]; ring
      _ ≤ 1 * w := mul_le_mul_of_nonneg_right h3 w0.le
      _ = w := one_mul _
  have t3 : K * (M ^ 2 * D) * e ≤ K * Cb ^ 2 * D * w := by
    calc K * (M ^ 2 * D) * e = K * Cb ^ 2 * D * (a * a * e) := by rw [hM2]; ring
      _ ≤ K * Cb ^ 2 * D * w :=
          mul_le_mul_of_nonneg_left hae (mul_nonneg (mul_nonneg hK (sq_nonneg _)) hD)
  have e1 : K * lk * (IF + Real.sqrt (IF * (M ^ 2 * D))) =
      K * lk * IF + K * lk * Real.sqrt (IF * (M ^ 2 * D)) := by ring
  have e2 : (K * |C1| + K * Real.sqrt |C1| * |Cb| + K * Cb ^ 2) * D * w =
      K * |C1| * D * w + K * Real.sqrt |C1| * |Cb| * D * w + K * Cb ^ 2 * D * w := by ring
  rw [e2]
  rw [e1] at hl
  linarith

/-- The cost of the sharp cut under display 5.2 of P0069 page 43. If the full sum over J
satisfies display 5.2 on the wider range `exp(L^(1/3)/2) ≤ |t| ≤ Y` and the coefficients are
at most a power of L, then every prefix satisfies display 5.2 on the paper's range
`T0 ≤ |t| ≤ Y`, uniformly in the cut. CONDITIONAL ON the LEAF `leaf_cut_inequality`. With the
paper's own range in the hypothesis, `Full52 ε 1 b`, the implication is false; see the notes. -/
theorem prefix52_of_full52 {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) {b : ℝ → ℕ → ℝ} {B : ℝ}
    (hB : 0 ≤ B) (hfull : Full52 ε (1 / 2) b) (hb : LogBounded52 ε B b) : Prefix52 ε b := by
  intro A hA
  obtain ⟨K, k, hK, hk, hleaf⟩ := leaf_cut_inequality hε hε8
  obtain ⟨Cb, hCb⟩ := hb
  obtain ⟨C1, hC1⟩ := hfull (2 * A + 2 * B + 2 * k) (by linarith)
  obtain ⟨X3, hX3⟩ := log_rpow_exp_absorb (2 * B + A)
  refine ⟨max (max (max K Cb) (max C1 X3))
    (max (Real.exp 1) (K * |C1| + K * Real.sqrt |C1| * |Cb| + K * Cb ^ 2)),
    fun x hx q hq hqs i hi => ?_⟩
  have hxK : K ≤ x :=
    le_trans (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_left _ _)) hx
  have hxb : Cb ≤ x :=
    le_trans (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_left _ _)) hx
  have hx1 : C1 ≤ x :=
    le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_left _ _)) hx
  have hx3 : X3 ≤ x :=
    le_trans (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_left _ _)) hx
  have hxe : Real.exp 1 ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hx
  have hCc : K * |C1| + K * Real.sqrt |C1| * |Cb| + K * Cb ^ 2 ≤
      max (max (max K Cb) (max C1 X3))
        (max (Real.exp 1) (K * |C1| + K * Real.sqrt |C1| * |Cb| + K * Cb ^ 2)) :=
    le_trans (le_max_right _ _) (le_max_right _ _)
  have hx0 : 0 < x := lt_of_lt_of_le (Real.exp_pos 1) hxe
  have hl1 : 1 ≤ Real.log x := by
    rw [Real.le_log_iff_exp_le hx0]; exact hxe
  have hY : 0 < x ^ (11 / 20 + ε) := Real.rpow_pos_of_pos hx0 _
  have hD : 0 ≤ x ^ (11 / 20 + ε) / (x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2 := by positivity
  have hl := hleaf x hxK q hq hqs (b x) (Cb * Real.log x ^ B) (hCb x hxb) i hi
  have hf := hC1 x hx1 q hq hqs
  have h3 := hX3 x hx3
  have hfin := cut_arith hK hk hA hB hD hl1 rfl hl hf h3
  refine hfin.trans ?_
  have hw : 0 ≤ Real.log x ^ (-A) := Real.rpow_nonneg (by linarith) _
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCc hD) hw

end LeanLab.BHP1997.Fable1129M1Cut

namespace LeanLab.BHP1997.Fable1129M1CutSteps
open Classical Complex DecompC165b LowerShortC165 DQLeaf518Split Fable1129M1Split Fable1129M1Kept
open Fable1129M1Cut
open scoped BigOperators
open MeasureTheory

/-- The truncated Dirichlet discontinuous integral, Titchmarsh, The Theory of the Riemann
Zeta Function, Lemma 3.12, and Montgomery Vaughan, Multiplicative Number Theory I, Section
5.1: `(1/π) ∫_0^U sin(u log(N/m)) du/u`, which is `1/2` for `m < N` and `-1/2` for `m > N`
up to an error `2/(π U |log(N/m)|)`. It is the smooth stand in for the cut `1[m ≤ i] - 1/2`
of the lab prefix under P0069 page 43 display 5.2, with `N = i + 1/2`. -/
noncomputable def cutWeight (U N : ℝ) (m : ℕ) : ℝ :=
  (1 / Real.pi) * ∫ u in (0 : ℝ)..U, Real.sin (u * Real.log (N / (m : ℝ))) / u

/-- The two ranges `a ≤ |t| ≤ Y` of display 5.2 of P0069 page 43 for the Dirichlet polynomial
with coefficients `c` over `S` on the line 1/2 and the weight `1/(T^2 + t^2)`. -/
local notation "I52[" S ", " c ", " T ", " a ", " Y "]" =>
  ((∫ t in (-Y)..(-a), ‖∑ m ∈ S, c m / (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 /
      (T ^ 2 + t ^ 2)) +
    (∫ t in a..Y, ‖∑ m ∈ S, c m / (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 /
      (T ^ 2 + t ^ 2)))

open scoped LeanLab.BHP1997.Fable1129M1CutSteps

/-- The two ranges `a ≤ |t| ≤ Y` of display 5.2 of P0069 page 43 for the Dirichlet polynomial
with coefficients `c` over `S` on the line 1/2 and the weight `1/(T^2 + t^2)`. -/
scoped notation "I52[" S ", " c ", " T ", " a ", " Y "]" =>
  ((∫ t in (-Y)..(-a), ‖∑ m ∈ S, c m / (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 /
      (T ^ 2 + t ^ 2)) +
    (∫ t in a..Y, ‖∑ m ∈ S, c m / (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 /
      (T ^ 2 + t ^ 2)))

end LeanLab.BHP1997.Fable1129M1CutSteps
