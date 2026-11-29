/-
P0069 Baker Harman Pintz 1997, page 43 display 5.2 and page 52, "We have proved (5.1) and
(5.2) for b0(m)". CLOUD S5, burst fable-20261129, step m1-split, layer 1.

The lab coefficient is `lowerShortWeight = lowerFactor * rawLower` (Decomp514a.lean, the U-1624
normalization), while the paper proves 5.2 for the raw Buchstab coefficient. The factor is
transferred by partial summation, `Task670Normalization518.lower_factor_mean_square`, which
needs 5.2 for every prefix `{m ∈ J, m ≤ i}` of the raw polynomial. This file

* states the one LEAF `leaf_518_M1_prefix`: display 5.2 for the raw `rawLower`, uniform in the
  prefix cut `i`, class HARD;
* PROVES the glue `leaf_518_M1_of_prefix`, with the exact type of
  `DQLeaf518Split.leaf_518_M1`, from that LEAF. Loss: a factor 8.

No new definition. AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.BHP1997.Task670Normalization518
import LeanLab.BHP1997.DQLeaf518Split

namespace LeanLab.BHP1997.Fable1129M1Split
open Classical Complex DecompC165b LowerShortC165 DQLeaf518Split
open scoped BigOperators
open MeasureTheory

/-! ### The prefix LEAF

P0069 Baker Harman Pintz 1997: the decomposition 5.15 on pages 50 and 51 writes b0 as a signed
sum of kept terms, and Lemmas 30 to 35 on pages 44 to 50 give for each of them
`∫_{T0 ≤ |t| ≤ Y} |G(1/2+it, χ0)|^2 / (T2^2 + t^2) dt ≪ (Y / T2^2) L^(-A)` with
`T2 = Y / qQ`, `T0 = exp(L^(1/3))`. In the LEAF `G` is cut at `m ≤ i` for any `i` between
`⌊Y⌋` and `⌊2Y⌋`. The paper's lemmas are stated for polynomials over `m ≍ Y`; its tool for
sharp cuts is the Perron truncation of page 22, which costs a power of `L` and a main term
peak of size `Y^(1/2) / |t|`, both absorbed since `|t| ≥ T0`. For `T0 > Y` both integrals are
reversed and at most zero.

QUESTION, see notes/fable-20261129/BHP1997-m1-split.md: the exact Buchstab identity for the
lab `rawLower` on J has one kept family that 5.15 as printed does not show, the products
`m = p1 p2` of two primes with `p2 < p1 ≤ Z^(1/2)`. No lemma of the paper covers it, so the
LEAF, like its parent `leaf_518_M1`, is not a consequence of the paper as printed. It is not
refuted. -/

/-- LEAF: page 52 "We have proved (5.1) and (5.2) for b0(m)", display 5.2 of page 43 for the
raw coefficient `rawLower` of page 51, uniformly over the prefix cut `i`. Class HARD. P0069
Baker Harman Pintz 1997, display 5.15 with Lemmas 30 to 35. The cut `i = ⌊2Y⌋` is the full
sum over J and `i = ⌊Y⌋` the empty sum. CONDITIONAL on the cited Theorem 4 and Lemma 9.
QUESTION in the section comment above: the family `m = p1 p2` is covered by no lemma. -/
theorem leaf_518_M1_prefix (h4 : Thm4.Theorem4Paper) (h9 : MeanValue132.Lemma9)
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1/10^8) :
    ∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ q : ℕ, 1 ≤ q → q ≤ sieveQ ε x →
      ∀ i ∈ Finset.Icc ⌊x ^ (11 / 20 + ε)⌋₊ ⌊2 * x ^ (11 / 20 + ε)⌋₊,
      (∫ t in (-x ^ (11 / 20 + ε))..(-Real.exp (Real.log x ^ (1 / 3 : ℝ))),
          ‖∑ m ∈ (rightInterval ε x).filter (fun m => m ≤ i), (rawLower ε x m : ℂ) *
              (1 : DirichletCharacter ℂ q) (m : ZMod q) / (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 /
            ((x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2 + t ^ 2)) +
        (∫ t in (Real.exp (Real.log x ^ (1 / 3 : ℝ)))..(x ^ (11 / 20 + ε)),
          ‖∑ m ∈ (rightInterval ε x).filter (fun m => m ≤ i), (rawLower ε x m : ℂ) *
              (1 : DirichletCharacter ℂ q) (m : ZMod q) / (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 /
            ((x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2 + t ^ 2)) ≤
        C * (x ^ (11 / 20 + ε) / (x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2) *
          Real.log x ^ (-A) := by
  sorry

/-- Page 43, display 5.2: the integrand `|G(1/2+it)|^2 / (T2^2 + t^2)` over any finite set is
nonnegative, so its integral over an ordered range is nonnegative. -/
theorem integral52_nonneg (S : Finset ℕ) (c : ℕ → ℂ) (T : ℝ) {a d : ℝ} (had : a ≤ d) :
    0 ≤ ∫ t in a..d, ‖∑ m ∈ S, c m / (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 /
      (T ^ 2 + t ^ 2) :=
  intervalIntegral.integral_nonneg had fun t _ => by positivity

/-- Pages 43 and 52: one range of `t` of display 5.2 passes from the raw prefix polynomials to
the normalized polynomial with loss four. This is `lower_factor_mean_square` with the kernel
`1 / (T2^2 + t^2)` and the terms `rawLower(m) c(m) m^(-1/2-it)`. -/
theorem range52_transfer (ω : ℝ → ℝ)
    (hω : LeanLab.ChenDoubleSieve.Wu04Functional.IsBuchstab ω)
    (hz : LeanLab.ChenDoubleSieve.Wu04Functional.ZeroBelowOne ω)
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) :
    ∃ X : ℝ, ∀ x : ℝ, X ≤ x → ∀ (c : ℕ → ℂ) (T u v R : ℝ), 0 < T → u ≤ v → 0 ≤ R →
      (∀ i ∈ Finset.Icc ⌊x ^ (11 / 20 + ε)⌋₊ ⌊2 * x ^ (11 / 20 + ε)⌋₊,
        (∫ t in u..v, ‖∑ m ∈ (rightInterval ε x).filter (fun m => m ≤ i),
          (rawLower ε x m : ℂ) * c m / (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 /
            (T ^ 2 + t ^ 2)) ≤ R) →
      (∫ t in u..v, ‖∑ m ∈ rightInterval ε x,
          (lowerShortWeight ω ε x m : ℂ) * c m / (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 /
            (T ^ 2 + t ^ 2)) ≤ 4 * R := by
  obtain ⟨X, hX⟩ := Task670Normalization518.lower_factor_mean_square ω hω hz hε hε8
  refine ⟨X, fun x hx c T u v R hT huv hR hpre => ?_⟩
  have hw : Continuous (fun t : ℝ => (T ^ 2 + t ^ 2)⁻¹) :=
    Continuous.inv₀ (by fun_prop) fun t => by positivity
  have ha : ∀ m ∈ rightInterval ε x, Continuous (fun t : ℝ =>
      (rawLower ε x m : ℂ) * c m / (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)) := by
    intro m _
    simpa using dirichlet_poly_continuous {m} (fun k => (rawLower ε x k : ℂ) * c k)
  have h := hX x hx (fun m t => (rawLower ε x m : ℂ) * c m /
      (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)) (fun t => (T ^ 2 + t ^ 2)⁻¹) u v R huv hR ha hw
    (fun t _ => by positivity) (fun i hi => by simpa only [div_eq_mul_inv] using hpre i hi)
  refine le_of_eq_of_le (intervalIntegral.integral_congr fun t _ => ?_) h
  show _ / _ = _ * _
  rw [div_eq_mul_inv]
  congr 3
  refine Finset.sum_congr rfl fun m _ => ?_
  simp only [lowerShortWeight]
  push_cast
  ring

/-- P0069 Baker Harman Pintz 1997, page 43 display 5.2 for the normalized b0, with the exact
type of `DQLeaf518Split.leaf_518_M1`, from the prefix LEAF `leaf_518_M1_prefix` for the raw
coefficient. Glue only: partial summation through the lab factor, loss 8 in the constant.
CONDITIONAL ON `leaf_518_M1_prefix`. -/
theorem leaf_518_M1_of_prefix (h4 : Thm4.Theorem4Paper) (h9 : MeanValue132.Lemma9) (ω : ℝ → ℝ)
    (hω : LeanLab.ChenDoubleSieve.Wu04Functional.IsBuchstab ω)
    (hz : LeanLab.ChenDoubleSieve.Wu04Functional.ZeroBelowOne ω)
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1/10^8) :
    ∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ q : ℕ, 1 ≤ q → q ≤ sieveQ ε x →
      (∫ t in (-x ^ (11 / 20 + ε))..(-Real.exp (Real.log x ^ (1 / 3 : ℝ))),
          ‖∑ m ∈ rightInterval ε x, (lowerShortWeight ω ε x m : ℂ) *
              (1 : DirichletCharacter ℂ q) (m : ZMod q) / (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 /
            ((x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2 + t ^ 2)) +
        (∫ t in (Real.exp (Real.log x ^ (1 / 3 : ℝ)))..(x ^ (11 / 20 + ε)),
          ‖∑ m ∈ rightInterval ε x, (lowerShortWeight ω ε x m : ℂ) *
              (1 : DirichletCharacter ℂ q) (m : ZMod q) / (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 /
            ((x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2 + t ^ 2)) ≤
        C * (x ^ (11 / 20 + ε) / (x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2) *
          Real.log x ^ (-A) := by
  intro A hA
  obtain ⟨C1, hC1⟩ := leaf_518_M1_prefix h4 h9 hε hε8 A hA
  obtain ⟨X, hX⟩ := range52_transfer ω hω hz hε hε8
  refine ⟨max (max C1 X) (max 1 (8 * |C1|)), fun x hx q hq hqs => ?_⟩
  have hx1 : C1 ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hx
  have hxX : X ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hx
  have hxo : 1 ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hx
  have hCc : 8 * |C1| ≤ max (max C1 X) (max 1 (8 * |C1|)) :=
    le_trans (le_max_right _ _) (le_max_right _ _)
  have hY : 0 < x ^ (11 / 20 + ε) := Real.rpow_pos_of_pos (by linarith) _
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have hs : (0 : ℝ) < sieveQ ε x := by exact_mod_cast lt_of_lt_of_le hq hqs
  have hT : 0 < x ^ (11 / 20 + ε) / (q * sieveQ ε x) := div_pos hY (by positivity)
  have hpre := hC1 x hx1 q hq hqs
  set T := x ^ (11 / 20 + ε) / (q * sieveQ ε x) with hTdef
  set K := x ^ (11 / 20 + ε) / T ^ 2 * Real.log x ^ (-A) with hK
  have hK0 : 0 ≤ K := by
    have := Real.rpow_nonneg (Real.log_nonneg hxo) (-A)
    positivity
  have hmulK : ∀ C : ℝ, C * (x ^ (11 / 20 + ε) / T ^ 2) * Real.log x ^ (-A) = C * K := by
    intro C; rw [hK]; ring
  simp only [hmulK] at hpre
  rw [hmulK]
  set χ := (1 : DirichletCharacter ℂ q)
  have hR : 0 ≤ |C1| * K := mul_nonneg (abs_nonneg _) hK0
  have hCK : C1 * K ≤ |C1| * K := mul_le_mul_of_nonneg_right (le_abs_self _) hK0
  have hfin : 8 * (|C1| * K) ≤ max (max C1 X) (max 1 (8 * |C1|)) * K := by
    nlinarith [mul_le_mul_of_nonneg_right hCc hK0]
  by_cases hTY : Real.exp (Real.log x ^ (1 / 3 : ℝ)) ≤ x ^ (11 / 20 + ε)
  · have hu1 : -x ^ (11 / 20 + ε) ≤ -Real.exp (Real.log x ^ (1 / 3 : ℝ)) := by linarith
    have ia := hX x hxX (fun m => χ (m : ZMod q)) T (-x ^ (11 / 20 + ε))
      (-Real.exp (Real.log x ^ (1 / 3 : ℝ))) (|C1| * K) hT hu1 hR (fun i hi => by
        have h1 := hpre i hi
        have h2 := integral52_nonneg ((rightInterval ε x).filter (fun m => m ≤ i))
          (fun m => (rawLower ε x m : ℂ) * χ (m : ZMod q)) T hTY
        linarith)
    have ib := hX x hxX (fun m => χ (m : ZMod q)) T (Real.exp (Real.log x ^ (1 / 3 : ℝ)))
      (x ^ (11 / 20 + ε)) (|C1| * K) hT hTY hR (fun i hi => by
        have h1 := hpre i hi
        have h2 := integral52_nonneg ((rightInterval ε x).filter (fun m => m ≤ i))
          (fun m => (rawLower ε x m : ℂ) * χ (m : ZMod q)) T hu1
        linarith)
    linarith
  · rw [not_le] at hTY
    have hneg : ∀ (c : ℕ → ℂ) (a d : ℝ), d ≤ a →
        (∫ t in a..d, ‖∑ m ∈ rightInterval ε x, c m / (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 /
          (T ^ 2 + t ^ 2)) ≤ 0 := by
      intro c a d hda
      rw [intervalIntegral.integral_symm]
      have := integral52_nonneg (rightInterval ε x) c T hda
      linarith
    have ha := hneg (fun m => (lowerShortWeight ω ε x m : ℂ) * χ (m : ZMod q))
      (-x ^ (11 / 20 + ε)) (-Real.exp (Real.log x ^ (1 / 3 : ℝ))) (by linarith)
    have hb := hneg (fun m => (lowerShortWeight ω ε x m : ℂ) * χ (m : ZMod q))
      (Real.exp (Real.log x ^ (1 / 3 : ℝ))) (x ^ (11 / 20 + ε)) hTY.le
    linarith

/-- The reduction has exactly the type of the open `DQLeaf518Split.leaf_518_M1`. -/
example : type_of% @leaf_518_M1_of_prefix = type_of% @DQLeaf518Split.leaf_518_M1 := rfl

end LeanLab.BHP1997.Fable1129M1Split
