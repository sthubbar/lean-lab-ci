import LeanLab.ExceptionalSet.SPLIT_feed1122_leaf_arc_energy_offwindow

/-!
Split of `LeanLab.ExceptionalSet.BG2026.Decomp522a.leaf_ofw_high_tail`, the frequencies beyond the
truncation point `X ^ 2` of `F_X` in the off window energy of P0029 Bhowmik and Grimmelt 2026 with
the arc model of P0083 Pintz 2026.

At a frequency `n > X ^ 2` the coefficient of `F_{X,X²}² - V_X` is the coefficient of `F_{X,X²}²`
minus the model coefficient `v_X(n)`, and `‖a - b‖² ≤ 2‖a‖² + 2‖b‖²`.  The two pieces are the two
ingredients the leaf names:

* `leaf_ofw_tail_FX`: the partial convolution `Σ_{u+v=n, u,v ≤ X²} Λ(u)Λ(v) e^{-n/X}` at
  `n > X²`, damped by `e^{-X}`, has energy `O(X^{5/2})`; no zero free input.
* `leaf_ofw_tail_model`: the model coefficient `v_X(n)` at `n > X²`, whose arc truncation part
  decays like `q² X / n`, has energy `O(X^{5/2})`; no primes, no zero free input.

`leaf_ofw_high_tail_of_leaves` proves the statement of `leaf_ofw_high_tail` from them, since
`X^{5/2} ≤ X^{3/2 + 2Θ + ε}` for `X ≥ 1`, `Θ ≥ 1/2`, `ε > 0`.

AI wrote this Lean code. Binary Goldbach is OPEN.
-/

namespace LeanLab.ExceptionalSet.BG2026.Decomp522a.OfwHighTail

open Finset Real MeasureTheory AddCircle
open LeanLab.ExceptionalSet.PintzAlthofer2026Bessel
open LeanLab.ExceptionalSet.PintzAlthofer2026Model
open LeanLab.ExceptionalSet.BG2026.Supply385

noncomputable section

/-- LEAF: the squared generating function beyond its truncation point.  For `n > X ^ 2` the
coefficient of `F_{X,X²}²` is the partial convolution `Σ_{u+v=n, u,v ≤ X²} Λ(u)Λ(v) e^{-n/X}`,
zero for `n > 2X²` and at most `n log² n · e^{-X}` otherwise, so its energy over `n > X²` is
`O(X^6 log⁴ X e^{-2X})`, far below `X^{5/2}`.  This is the damped tail the parent leaf names as a
trivial bound. EASY: a bound on a finite convolution with exponential damping, no zero free input.
The weighted series definition and convolution are in Pintz and Althoefer 2026, arXiv
2610.15559v1, pages 5 and 9. This is a derived estimate for the finite cutoff used by FX. -/
theorem leaf_ofw_tail_FX :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
      (∑' n : ℤ, if ((X ^ 2 : ℕ) : ℤ) < n then
        ‖fourierCoeff (fun t => FX X (X ^ 2) t ^ 2) n‖ ^ 2 else 0)
        ≤ C * (X : ℝ) ^ (5 / 2 : ℝ) := by
  classical
  have henergy (X : ℕ) (hX : 1 ≤ X) :
      (∑' n : ℤ, if ((X ^ 2 : ℕ) : ℤ) < n then
        ‖fourierCoeff (fun t => FX X (X ^ 2) t ^ 2) n‖ ^ 2 else 0)
        ≤ 16 * (X : ℝ) ^ 18 * Real.exp (-2 * (X : ℝ)) := by
    classical
    let M : ℕ := X ^ 2
    let S := range (M + 1) ×ˢ range (M + 1)
    let c : ℤ → ℂ := fourierCoeff (fun t => FX X M t ^ 2)
    have hX0 : (0 : ℝ) < X := by exact_mod_cast (show 0 < X by omega)
    have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast (show 1 ≤ M by dsimp [M]; exact one_le_pow₀ hX)
    have hMR : (M : ℝ) = (X : ℝ) ^ 2 := by simp [M]
    have hcoef (n : ℤ) : c n = ∑ p ∈ S,
        if n = (p.1 : ℤ) + p.2 then aF X p.1 * aF X p.2 else 0 := by
      have heq : (fun t => trig (aF X) M t ^ 2) =
          (fun t => ∑ p ∈ range (M + 1) ×ˢ range (M + 1),
            (aF X p.1 * aF X p.2) * fourier ((p.1 : ℤ) + p.2) t) :=
        funext (trig_sq (aF X) M)
      change fourierCoeff (fun t => trig (aF X) M t ^ 2) n = _
      rw [heq, fourierCoeff_sum_monomial]
    have hzero (n : ℤ) (hn : (2 * M : ℕ) < n) : c n = 0 := by
      rw [hcoef]
      apply sum_eq_zero
      intro p hp
      have hp' : p.1 ≤ M ∧ p.2 ≤ M := by
        simpa only [S, mem_product, mem_range, Nat.lt_succ_iff] using hp
      rw [if_neg (by omega)]
    have hMangoldt (u : ℕ) (hu : u ≤ M) : ArithmeticFunction.vonMangoldt u ≤ (M : ℝ) :=
      ArithmeticFunction.vonMangoldt_le_log.trans
        ((Real.log_le_self (Nat.cast_nonneg u)).trans (by exact_mod_cast hu))
    have hnorm (u : ℕ) : ‖aF X u‖ =
        ArithmeticFunction.vonMangoldt u * Real.exp (-(u : ℝ) / X) := by
      rw [aF, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    let B : ℝ := ((M : ℝ) + 1) ^ 2 * (M : ℝ) ^ 2 * Real.exp (-(X : ℝ))
    have hB : 0 ≤ B := by dsimp [B]; positivity
    have hpoint (n : ℤ) (hn : (M : ℤ) < n) : ‖c n‖ ≤ B := by
      rw [hcoef]
      have hterm : ∀ p ∈ S,
          ‖if n = (p.1 : ℤ) + p.2 then aF X p.1 * aF X p.2 else 0‖ ≤
            (M : ℝ) ^ 2 * Real.exp (-(X : ℝ)) := by
        intro p hp
        have hp' : p.1 ≤ M ∧ p.2 ≤ M := by
          simpa only [S, mem_product, mem_range, Nat.lt_succ_iff] using hp
        split_ifs with he
        · rw [norm_mul, hnorm, hnorm]
          have hnR : (M : ℝ) < (n : ℝ) := by exact_mod_cast hn
          have heR : (n : ℝ) = (p.1 : ℝ) + p.2 := by exact_mod_cast he
          have hdiv : (X : ℝ) ≤ ((p.1 : ℝ) + p.2) / X := by
            rw [le_div_iff₀ hX0]
            rw [hMR] at hnR
            nlinarith
          have hexp : Real.exp (-((p.1 : ℝ) + p.2) / X) ≤ Real.exp (-(X : ℝ)) := by
            apply Real.exp_le_exp.mpr
            rw [neg_div]
            linarith
          have hprod : ArithmeticFunction.vonMangoldt p.1 *
              ArithmeticFunction.vonMangoldt p.2 ≤ (M : ℝ) ^ 2 := by
            simpa only [pow_two] using mul_le_mul (hMangoldt p.1 hp'.1) (hMangoldt p.2 hp'.2)
              ArithmeticFunction.vonMangoldt_nonneg (by positivity : (0 : ℝ) ≤ M)
          calc _ = (ArithmeticFunction.vonMangoldt p.1 * ArithmeticFunction.vonMangoldt p.2) *
              Real.exp (-((p.1 : ℝ) + p.2) / X) := by
                rw [show -((p.1 : ℝ) + p.2) / X = -(p.1 : ℝ) / X + -(p.2 : ℝ) / X by ring,
                  Real.exp_add]
                ring
            _ ≤ _ := mul_le_mul hprod hexp (by positivity) (by positivity)
        · simp only [norm_zero]
          positivity
      calc _ ≤ ∑ p ∈ S, ‖if n = (p.1 : ℤ) + p.2 then aF X p.1 * aF X p.2 else 0‖ :=
          norm_sum_le _ _
        _ ≤ ∑ _p ∈ S, (M : ℝ) ^ 2 * Real.exp (-(X : ℝ)) := sum_le_sum hterm
        _ = B := by simp [S, B, pow_two]; ring
    let T : Finset ℤ := Icc ((M : ℤ) + 1) (2 * M)
    have hsupp : ∀ n : ℤ, n ∉ T →
        (if (M : ℤ) < n then ‖c n‖ ^ 2 else 0) = 0 := by
      intro n hn
      by_cases hmn : (M : ℤ) < n
      · have hhi : (2 * M : ℕ) < n := by
          simp only [T, mem_Icc] at hn
          omega
        simp [hmn, hzero n hhi]
      · simp [hmn]
    have hcard : T.card = M := by
      dsimp [T]
      rw [Int.card_Icc]
      omega
    have htail : (∑' n : ℤ, if (M : ℤ) < n then ‖c n‖ ^ 2 else 0) ≤ (M : ℝ) * B ^ 2 := by
      rw [tsum_eq_sum (s := T) hsupp]
      calc
        _ ≤ ∑ _n ∈ T, B ^ 2 := by
          apply sum_le_sum
          intro n hn
          have hmn : (M : ℤ) < n := by
            have := (mem_Icc.mp hn).1
            omega
          rw [if_pos hmn]
          exact pow_le_pow_left₀ (norm_nonneg _) (hpoint n hmn) 2
        _ = _ := by simp [hcard]
    have hbig : (M : ℝ) * B ^ 2 ≤ 16 * (X : ℝ) ^ 18 * Real.exp (-2 * (X : ℝ)) := by
      have hMadd : (M : ℝ) + 1 ≤ 2 * M := by linarith
      have he2 : Real.exp (-(X : ℝ)) ^ 2 = Real.exp (-2 * (X : ℝ)) := by
        rw [pow_two, ← Real.exp_add]
        congr 1
        ring
      dsimp [B]
      calc
        _ ≤ (M : ℝ) * ((2 * M) ^ 2 * (M : ℝ) ^ 2 * Real.exp (-(X : ℝ))) ^ 2 := by
          gcongr
        _ = 16 * (M : ℝ) ^ 9 * Real.exp (-(X : ℝ)) ^ 2 := by ring
        _ = _ := by rw [he2, hMR]; ring
    exact htail.trans hbig
  have ht : Filter.Tendsto
      (fun X : ℕ => 16 * (X : ℝ) ^ 18 * Real.exp (-2 * (X : ℝ)))
      Filter.atTop (nhds 0) := by
    have h := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero
      ((18 : ℕ) : ℝ) 2 (by norm_num)).comp tendsto_natCast_atTop_atTop
    simpa only [Function.comp_def, Real.rpow_natCast, mul_zero, mul_assoc] using h.const_mul (16 : ℝ)
  obtain ⟨X₀, hX₀⟩ := Filter.eventually_atTop.mp
    (ht.eventually_le_const (by norm_num : (0 : ℝ) < 1))
  refine ⟨1, by norm_num, max X₀ 1, fun X hX => ?_⟩
  have hX1 : 1 ≤ X := (le_max_right X₀ 1).trans hX
  have hb := henergy X hX1
  have hsmall := hX₀ X ((le_max_left X₀ 1).trans hX)
  have hpow : (1 : ℝ) ≤ (X : ℝ) ^ (5 / 2 : ℝ) :=
    Real.one_le_rpow (by exact_mod_cast hX1) (by norm_num)
  simpa only [one_mul] using hb.trans (hsmall.trans hpow)

/-- LEAF: the arc model beyond the truncation point of `F_X`.  For `n > X ^ 2` the model
coefficient is `v_X(n) = Σ_{q ≤ √X} μ(q)² c_q(n)/φ(q)² ∫_{|β| ≤ √X/(qX)} e(-nβ)(X⁻¹ − 2πiβ)⁻² dβ`;
the full line integral is `n e^{-n/X}`, negligible, and the cut tails are `O(q² X / n)` by one
integration by parts, so the energy over `n > X²` is `O(X²)`, below `X^{5/2}`.  This is the
`L²` tail of the cut arcs the parent leaf names.  MEDIUM: an integration by parts on each arc and a
crude sum over `q`, no primes and no zero free input. -/
theorem leaf_ofw_tail_model :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
      (∑' n : ℤ, if ((X ^ 2 : ℕ) : ℤ) < n then
        ‖fourierCoeff (Vfun X (Nat.sqrt X) (Nat.sqrt X)) n‖ ^ 2 else 0)
        ≤ C * (X : ℝ) ^ (5 / 2 : ℝ) := by
  sorry

/-- The coefficient of the difference is the difference of the coefficients. -/
private lemma coeff_diff (X : ℕ) (hX : 0 < X) (n : ℤ) :
    fourierCoeff (fun t => FX X (X ^ 2) t ^ 2 - Vfun X (Nat.sqrt X) (Nat.sqrt X) t) n =
      fourierCoeff (fun t => FX X (X ^ 2) t ^ 2) n -
        fourierCoeff (Vfun X (Nat.sqrt X) (Nat.sqrt X)) n := by
  have hX0 : (0 : ℝ) < X := by exact_mod_cast hX
  set W : AddCircle (1 : ℝ) → ℂ := Vfun X (Nat.sqrt X) (Nat.sqrt X) with hWdef
  have hW : MemLp W 2 haarAddCircle := memLp_Vfun hX0 _ _
  have hFX : MemLp (fun t => FX (X : ℝ) (X ^ 2) t ^ 2) 2 haarAddCircle :=
    memLp_FX_sq (X : ℝ) (X ^ 2)
  have hneg : fourierCoeff (-W) = -fourierCoeff W := by
    ext m
    have h := fourierCoeff.const_smul (T := (1 : ℝ)) W (-1) m
    simpa [neg_smul, one_smul] using h
  have hadd := fourierCoeff.add (T := (1 : ℝ))
    (f := fun t => FX X (X ^ 2) t ^ 2) (g := -W)
    (hFX.integrable one_le_two) (hW.integrable one_le_two).neg
  have heq : (fun t => FX X (X ^ 2) t ^ 2 - Vfun X (Nat.sqrt X) (Nat.sqrt X) t) =
      (fun t => FX X (X ^ 2) t ^ 2) + (-W) := by
    ext t
    simp [hWdef, sub_eq_add_neg]
  rw [heq, hadd, hneg, Pi.add_apply, Pi.neg_apply, ← sub_eq_add_neg]

/-- Squared coefficients of an `L²` function on the circle are summable. -/
private lemma summable_coeff_sq (f : AddCircle (1 : ℝ) → ℂ) (hf : MemLp f 2 haarAddCircle) :
    Summable (fun n : ℤ => ‖fourierCoeff f n‖ ^ 2) := by
  have hh := hasSum_sq_fourierCoeff (hf.toLp f)
  have hcoef : fourierCoeff ((hf.toLp f : Lp ℂ 2 haarAddCircle) : AddCircle (1 : ℝ) → ℂ) =
      fourierCoeff f := fourierCoeff_congr_ae (MemLp.coeFn_toLp hf)
  rw [hcoef] at hh
  exact hh.summable

/-- Assembly: the statement of `leaf_ofw_high_tail` from the two tail leaves. -/
theorem leaf_ofw_high_tail_of_leaves (Θ : ℝ) (hΘ1 : 1 / 2 ≤ Θ) (hΘ2 : Θ < 3 / 4)
    (hZF : ZeroFreeBeyond Θ) (ε : ℝ) (hε : 0 < ε)
    (hsublinear : ε < 3 / 2 - 2 * Θ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
      (∑' n : ℤ, if ((X ^ 2 : ℕ) : ℤ) < n then
        ‖fourierCoeff (fun t => FX X (X ^ 2) t ^ 2 - Vfun X (Nat.sqrt X) (Nat.sqrt X) t) n‖ ^ 2
        else 0)
        ≤ C * (X : ℝ) ^ (3 / 2 + 2 * Θ + ε) := by
  classical
  obtain ⟨C1, hC1, X1, h1⟩ := leaf_ofw_tail_FX
  obtain ⟨C2, hC2, X2, h2⟩ := leaf_ofw_tail_model
  refine ⟨2 * C1 + 2 * C2, by positivity, X1 + X2 + 1, ?_⟩
  intro X hX
  have hXpos : 0 < X := by omega
  have hX1 : (1 : ℝ) ≤ X := by exact_mod_cast hXpos
  set a : ℤ → ℂ := fun n => fourierCoeff (fun t => FX X (X ^ 2) t ^ 2) n with ha
  set b : ℤ → ℂ := fun n => fourierCoeff (Vfun X (Nat.sqrt X) (Nat.sqrt X)) n with hb
  have hsa : Summable (fun n : ℤ => if ((X ^ 2 : ℕ) : ℤ) < n then ‖a n‖ ^ 2 else 0) :=
    Summable.of_nonneg_of_le (fun n => by split_ifs <;> positivity)
      (fun n => by split_ifs <;> first | exact le_rfl | positivity)
      (summable_coeff_sq _ (memLp_FX_sq (X : ℝ) (X ^ 2)))
  have hsb : Summable (fun n : ℤ => if ((X ^ 2 : ℕ) : ℤ) < n then ‖b n‖ ^ 2 else 0) :=
    Summable.of_nonneg_of_le (fun n => by split_ifs <;> positivity)
      (fun n => by split_ifs <;> first | exact le_rfl | positivity)
      (summable_coeff_sq _ (memLp_Vfun (by exact_mod_cast hXpos) _ _))
  have hpt : ∀ n : ℤ, (if ((X ^ 2 : ℕ) : ℤ) < n then
      ‖fourierCoeff (fun t => FX X (X ^ 2) t ^ 2 - Vfun X (Nat.sqrt X) (Nat.sqrt X) t) n‖ ^ 2
      else 0) ≤
      2 * (if ((X ^ 2 : ℕ) : ℤ) < n then ‖a n‖ ^ 2 else 0) +
        2 * (if ((X ^ 2 : ℕ) : ℤ) < n then ‖b n‖ ^ 2 else 0) := by
    intro n
    split_ifs
    · rw [coeff_diff X hXpos n]
      have htri : ‖a n - b n‖ ≤ ‖a n‖ + ‖b n‖ := norm_sub_le _ _
      have h0 : 0 ≤ ‖a n - b n‖ := norm_nonneg _
      nlinarith [sq_nonneg (‖a n‖ - ‖b n‖), norm_nonneg (a n), norm_nonneg (b n)]
    · simp
  have hs : Summable (fun n : ℤ => 2 * (if ((X ^ 2 : ℕ) : ℤ) < n then ‖a n‖ ^ 2 else 0) +
      2 * (if ((X ^ 2 : ℕ) : ℤ) < n then ‖b n‖ ^ 2 else 0)) :=
    (hsa.mul_left 2).add (hsb.mul_left 2)
  have hl := Summable.of_nonneg_of_le (fun n => by split_ifs <;> positivity) hpt hs
  have hpow : (X : ℝ) ^ (5 / 2 : ℝ) ≤ (X : ℝ) ^ (3 / 2 + 2 * Θ + ε) :=
    Real.rpow_le_rpow_of_exponent_le hX1 (by linarith)
  have e1 := h1 X (by omega)
  have e2 := h2 X (by omega)
  calc _ ≤ ∑' n : ℤ, (2 * (if ((X ^ 2 : ℕ) : ℤ) < n then ‖a n‖ ^ 2 else 0) +
        2 * (if ((X ^ 2 : ℕ) : ℤ) < n then ‖b n‖ ^ 2 else 0)) :=
        hl.tsum_le_tsum hpt hs
    _ = 2 * (∑' n : ℤ, if ((X ^ 2 : ℕ) : ℤ) < n then ‖a n‖ ^ 2 else 0) +
        2 * (∑' n : ℤ, if ((X ^ 2 : ℕ) : ℤ) < n then ‖b n‖ ^ 2 else 0) := by
        rw [(hsa.mul_left 2).tsum_add (hsb.mul_left 2), tsum_mul_left, tsum_mul_left]
    _ ≤ 2 * (C1 * (X : ℝ) ^ (5 / 2 : ℝ)) + 2 * (C2 * (X : ℝ) ^ (5 / 2 : ℝ)) := by
        gcongr
    _ ≤ (2 * C1 + 2 * C2) * (X : ℝ) ^ (3 / 2 + 2 * Θ + ε) := by
        have : 0 ≤ 2 * C1 + 2 * C2 := by positivity
        nlinarith [mul_le_mul_of_nonneg_left hpow this]

end

end LeanLab.ExceptionalSet.BG2026.Decomp522a.OfwHighTail
