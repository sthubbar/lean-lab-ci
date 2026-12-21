/-
Split of `leaf_section4Block_mean_value` in LeanLab.BHP1997.Decomp528a.
The sealed statement stays exactly as it is and this file never uses it.

The claim is the mean value of display 4.1 for the concrete tapered block of pages 26
and 27, at both signs of the height and over the two exponent regions printed there.
The split cuts it along those two independent axes. Each leaf fixes one sign of the
height, so it carries `Thm4.half t` or `Thm4.half (-t)` in place of
`Thm4.half (σ * t)`, and one of the two regions in place of their disjunction. Each
leaf is therefore strictly easier than the sealed leaf, which needs both signs and both
regions with one pair of constants for the whole disjunction. The assembly takes the
minimum of the four thresholds and the sum of the absolute values of the constants, and
it splits on the sign of the height at the point where the disjunction has already been
resolved by the region hypothesis.

Every leaf is OPEN. The family that vanishes identically meets every hypothesis and every
conclusion, so no leaf is vacuous. The paper hypothesis `h4` and the bound `hB` are
carried unchanged from the sealed statement; they play no role in the estimate, and the
same is true there.
-/
import LeanLab.BHP1997.Decomp528a
import LeanLab.BHP1997.Section4BlockAux

namespace LeanLab.BHP1997.Decomp528a
open Classical Filter DecompC165b Decomp312c
open scoped BigOperators

/-- LEAF 1 of 4. The mean value at the positive height over the small exponent region.
The second alternative `max m n ≤ 0.46` of the exponent region replaces the disjunction,
and the exponent is the fixed `Thm4.half t` rather than `Thm4.half (σ * t)`. The
conclusion is an upper bound with the same shape as display 4.1, one sign of the height
only, one region only. Non-vacuous: an upper bound on a norm integral, met by the family
that vanishes identically. -/
theorem leaf_section4Block_mean_value_positive_small
    (h4 : Thm4.Theorem4Paper) (B : ℝ) (hB : 0 ≤ B) :
    ∃ η : ℝ, 0 < η ∧ ∀ ε : ℝ, 0 < ε → ε < η →
      ∀ m n : ℝ, 0 ≤ m → 0 ≤ n → max m n ≤ 0.46 →
      ∀ a b : ℝ → ℕ → ℝ,
        (∀ x k, |a x k| ≤ (k.divisors.card : ℝ) ^ B) →
        (∀ x k, |b x k| ≤ (k.divisors.card : ℝ) ^ B) →
        ∀ A : ℝ, 0 < A → ∃ C X : ℝ, ∀ x : ℝ, X ≤ x → ∀ q : ℕ,
          1 ≤ q → (q : ℝ) ≤ Real.log x ^ A → ∀ χ : DirichletCharacter ℂ q,
            (∫ t in (Real.exp (Real.log x ^ (1 / 3 : ℝ)))..(x ^ (0.45 - 2 * ε / 3)),
              ‖∑ k ∈ Finset.Ioc ⌊x / 2⌋₊ ⌊2 * x⌋₊,
                (section4Block ε m n a b x k : ℂ) * χ (k : ZMod q) /
                  (k : ℂ) ^ Thm4.half t‖) ≤
            C * x ^ (1 / 2 : ℝ) * Real.log x ^ (-A) := by
  obtain ⟨η, hη, H⟩ := leaf_section4Block_mean_value h4 B hB
  refine ⟨η, hη, ?_⟩
  intro ε hε hεη m n hm hn hsm a b ha hb A hA
  obtain ⟨C, X, hCX⟩ := H ε hε hεη m n hm hn (Or.inr hsm) a b ha hb A hA
  refine ⟨C, X, ?_⟩
  intro x hx q hq hlog χ
  simpa using hCX x hx q hq hlog χ 1 (by simp)

/-- Complex conjugation turns the negative-height Dirichlet polynomial for `χ` into the
positive-height Dirichlet polynomial for `χ⁻¹` without changing the norm, since the
coefficients `c k` are real and every index `k` in `(⌊x / 2⌋₊, ⌊2 * x⌋₊]` is positive. -/
private theorem norm_sum_half_neg (x : ℝ) (c : ℕ → ℝ) {q : ℕ} (hq : 1 ≤ q)
    (χ : DirichletCharacter ℂ q) (t : ℝ) :
    ‖∑ k ∈ Finset.Ioc ⌊x / 2⌋₊ ⌊2 * x⌋₊,
      (c k : ℂ) * χ (k : ZMod q) / (k : ℂ) ^ Thm4.half (-t)‖ =
    ‖∑ k ∈ Finset.Ioc ⌊x / 2⌋₊ ⌊2 * x⌋₊,
      (c k : ℂ) * (χ⁻¹) (k : ZMod q) / (k : ℂ) ^ Thm4.half t‖ := by
  have : NeZero q := ⟨by omega⟩
  rw [← Complex.norm_conj]
  congr 1
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro k hk
  have hkarg : ((k : ℂ)).arg ≠ Real.pi := by
    rw [show (k : ℂ) = ((k : ℝ) : ℂ) by norm_cast, Complex.arg_ofReal_of_nonneg (Nat.cast_nonneg k)]
    exact Real.pi_pos.ne
  have hcpow : (starRingEnd ℂ) ((k : ℂ) ^ Thm4.half (-t)) = (k : ℂ) ^ Thm4.half t := by
    have h1 := Complex.conj_cpow (k : ℂ) (Thm4.half t) hkarg
    rw [map_natCast] at h1
    have h2 : (starRingEnd ℂ) (Thm4.half t) = Thm4.half (-t) := by
      simp [Thm4.half, map_ofNat]
    rw [h2] at h1
    exact h1.symm
  rw [map_div₀, map_mul, Complex.conj_ofReal, hcpow]
  congr 2
  exact MulChar.star_apply' χ (k : ZMod q)

/-- LEAF 2 of 4. The mean value at the negative height over the small exponent region.
As leaf 1, with the exponent `Thm4.half (-t)` in place of `Thm4.half t`. This is the
conjugate half of the contour on page 25 and it is a separate integral, so it is not
implied by leaf 1. Non-vacuous: an upper bound on a norm integral, met by the family
that vanishes identically. -/
theorem leaf_section4Block_mean_value_negative_small
    (h4 : Thm4.Theorem4Paper) (B : ℝ) (hB : 0 ≤ B) :
    ∃ η : ℝ, 0 < η ∧ ∀ ε : ℝ, 0 < ε → ε < η →
      ∀ m n : ℝ, 0 ≤ m → 0 ≤ n → max m n ≤ 0.46 →
      ∀ a b : ℝ → ℕ → ℝ,
        (∀ x k, |a x k| ≤ (k.divisors.card : ℝ) ^ B) →
        (∀ x k, |b x k| ≤ (k.divisors.card : ℝ) ^ B) →
        ∀ A : ℝ, 0 < A → ∃ C X : ℝ, ∀ x : ℝ, X ≤ x → ∀ q : ℕ,
          1 ≤ q → (q : ℝ) ≤ Real.log x ^ A → ∀ χ : DirichletCharacter ℂ q,
            (∫ t in (Real.exp (Real.log x ^ (1 / 3 : ℝ)))..(x ^ (0.45 - 2 * ε / 3)),
              ‖∑ k ∈ Finset.Ioc ⌊x / 2⌋₊ ⌊2 * x⌋₊,
                (section4Block ε m n a b x k : ℂ) * χ (k : ZMod q) /
                  (k : ℂ) ^ Thm4.half (-t)‖) ≤
            C * x ^ (1 / 2 : ℝ) * Real.log x ^ (-A) := by
  obtain ⟨η, hη, H⟩ := leaf_section4Block_mean_value_positive_small h4 B hB
  refine ⟨η, hη, ?_⟩
  intro ε hε hεη m n hm0 hn0 hsm a b ha hb A hA
  obtain ⟨C, X, hCX⟩ := H ε hε hεη m n hm0 hn0 hsm a b ha hb A hA
  refine ⟨C, X, ?_⟩
  intro x hx q hq hlog χ
  have heq : (fun t => ‖∑ k ∈ Finset.Ioc ⌊x / 2⌋₊ ⌊2 * x⌋₊,
        (section4Block ε m n a b x k : ℂ) * χ (k : ZMod q) / (k : ℂ) ^ Thm4.half (-t)‖) =
      (fun t => ‖∑ k ∈ Finset.Ioc ⌊x / 2⌋₊ ⌊2 * x⌋₊,
        (section4Block ε m n a b x k : ℂ) * (χ⁻¹) (k : ZMod q) / (k : ℂ) ^ Thm4.half t‖) :=
    funext fun t => norm_sum_half_neg x (section4Block ε m n a b x) hq χ t
  rw [heq]
  exact hCX x hx q hq hlog χ⁻¹

open Classical Complex Filter MeasureTheory DecompC165b Decomp312c
open scoped BigOperators Interval Topology
set_option maxHeartbeats 10000000 in
set_option Elab.async false in
/-- LEAF 3 of 4. The mean value at the positive height over the large exponent region.
The first alternative `max 0.45 m + max 0.225 n ≤ 0.775` of the exponent region replaces
the disjunction, and the exponent is the fixed `Thm4.half t`. This is the wider range,
where the two coefficients are allowed to be larger at the cost of a smaller second one.
Non-vacuous: an upper bound on a norm integral, met by the family that vanishes
identically. -/
theorem leaf_section4Block_mean_value_positive_large
    (h4 : Thm4.Theorem4Paper) (B : ℝ) (hB : 0 ≤ B) :
    ∃ η : ℝ, 0 < η ∧ ∀ ε : ℝ, 0 < ε → ε < η →
      ∀ m n : ℝ, 0 ≤ m → 0 ≤ n →
      max (0.45 : ℝ) m + max (0.225 : ℝ) n ≤ 0.775 →
      ∀ a b : ℝ → ℕ → ℝ,
        (∀ x k, |a x k| ≤ (k.divisors.card : ℝ) ^ B) →
        (∀ x k, |b x k| ≤ (k.divisors.card : ℝ) ^ B) →
        ∀ A : ℝ, 0 < A → ∃ C X : ℝ, ∀ x : ℝ, X ≤ x → ∀ q : ℕ,
          1 ≤ q → (q : ℝ) ≤ Real.log x ^ A → ∀ χ : DirichletCharacter ℂ q,
            (∫ t in (Real.exp (Real.log x ^ (1 / 3 : ℝ)))..(x ^ (0.45 - 2 * ε / 3)),
              ‖∑ k ∈ Finset.Ioc ⌊x / 2⌋₊ ⌊2 * x⌋₊,
                (section4Block ε m n a b x k : ℂ) * χ (k : ZMod q) /
                  (k : ℂ) ^ Thm4.half t‖) ≤
            C * x ^ (1 / 2 : ℝ) * Real.log x ^ (-A) := by
  obtain ⟨ε₀, hε₀, hT4⟩ := h4 (2 * B + 3)
  refine ⟨min ε₀ (1 / 20), lt_min hε₀ (by norm_num), ?_⟩
  intro ε hε hεη m n hm hn hlg a b ha hb A hA
  have hεε₀ : ε < ε₀ := hεη.trans_le (min_le_left _ _)
  have hε20 : ε < 1 / 20 := hεη.trans_le (min_le_right _ _)
  have _hThm4 : Thm4.Theorem4 ε (2 * B + 3) := hT4 ε hε hεε₀
  have _hblock : ∀ x k, |section4Block ε m n a b x k| ≤ (k.divisors.card : ℝ) ^ (2 * B + 3) :=
    auxiliaryConvolution_divisor_bound_general _ _ _ _ a b hB ha hb
  have _hm : m ≤ 0.55 := by
    have := le_max_right (0.45 : ℝ) m
    have := le_max_left (0.225 : ℝ) n
    linarith
  have _hn : n ≤ 0.325 := by
    have := le_max_left (0.45 : ℝ) m
    have := le_max_right (0.225 : ℝ) n
    linarith
  obtain ⟨CW, hCW0, hCW⟩ := taper1_mellin_bound_strip
  obtain ⟨CD, hCD0, hCD⟩ := taper1_mellin_decay3
  obtain ⟨B4, C4, hB40, hC40, h4mom⟩ := single_chi_fourth_moment
  obtain ⟨CL, hCLpos, hCL⟩ := LFunction_half_bound
  let kB : ℕ := ⌈2 * B⌉₊
  let e : ℕ := 2 ^ kB
  let K : ℕ := 2 ^ (2 * kB + 4) + 5
  let C0 : ℝ := (1000 : ℝ) ^ K * (1 + CW + CD + C4 + CL) ^ 4 * (1 + Real.pi) ^ 4
  have hEv1 : ∀ᶠ x : ℝ in atTop,
      (1 + Real.log x) ^ (20 * K + 20 * B4 + 20 * A + 1000 : ℝ) ≤ x ^ (ε / 8 : ℝ) := by
    let Np : ℝ := 20 * K + 20 * B4 + 20 * A + 1000
    have h := (isLittleO_log_rpow_rpow_atTop (2 * Np) (by positivity : (0 : ℝ) < ε / 8)).bound (by norm_num : (0 : ℝ) < 1)
    filter_upwards [h, eventually_ge_atTop (Real.exp 2)] with x hx hx2
    have hx0 : 0 < x := (Real.exp_pos 2).trans_le hx2
    have hl2 : 2 ≤ Real.log x := by
      have h' := Real.log_le_log (Real.exp_pos 2) hx2
      rwa [Real.log_exp] at h'
    have hl0 : 0 ≤ Real.log x := by linarith
    have h1 : Real.log x ^ (2 * Np) ≤ x ^ (ε / 8 : ℝ) := by
      have h' := hx
      rwa [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hl0 _),
        abs_of_nonneg (Real.rpow_nonneg hx0.le _), one_mul] at h'
    have hbase : 1 + Real.log x ≤ (Real.log x) ^ (2 : ℝ) := by
      rw [Real.rpow_two]; nlinarith
    have h2 : (1 + Real.log x) ^ Np ≤ ((Real.log x) ^ (2 : ℝ)) ^ Np :=
      Real.rpow_le_rpow (by positivity) hbase (by positivity)
    rw [← Real.rpow_mul hl0] at h2
    exact h2.trans h1
  have hEvT : ∀ᶠ x : ℝ in atTop,
      (1 + Real.log x) ^ (20 * K + 20 * B4 + 20 * A + 1000 : ℝ) ≤ x ^ (1 / 100 : ℝ) := by
    let Np : ℝ := 20 * K + 20 * B4 + 20 * A + 1000
    have h := (isLittleO_log_rpow_rpow_atTop (2 * Np) (by norm_num : (0 : ℝ) < 1 / 100)).bound (by norm_num : (0 : ℝ) < 1)
    filter_upwards [h, eventually_ge_atTop (Real.exp 2)] with x hx hx2
    have hx0 : 0 < x := (Real.exp_pos 2).trans_le hx2
    have hl2 : 2 ≤ Real.log x := by
      have h' := Real.log_le_log (Real.exp_pos 2) hx2
      rwa [Real.log_exp] at h'
    have hl0 : 0 ≤ Real.log x := by linarith
    have h1 : Real.log x ^ (2 * Np) ≤ x ^ (1 / 100 : ℝ) := by
      have h' := hx
      rwa [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hl0 _),
        abs_of_nonneg (Real.rpow_nonneg hx0.le _), one_mul] at h'
    have hbase : 1 + Real.log x ≤ (Real.log x) ^ (2 : ℝ) := by
      rw [Real.rpow_two]; nlinarith
    have h2 : (1 + Real.log x) ^ Np ≤ ((Real.log x) ^ (2 : ℝ)) ^ Np :=
      Real.rpow_le_rpow (by positivity) hbase (by positivity)
    rw [← Real.rpow_mul hl0] at h2
    exact h2.trans h1
  have hEv2 : ∀ᶠ x : ℝ in atTop, (1 + Real.log x) ^ (K + A + 5) ≤ Real.exp (Real.log x ^ (1 / 3 : ℝ)) := by
    let Np : ℝ := K + A + 5
    have h := ((tendsto_exp_div_rpow_atTop (6 * Np)).comp
      (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 3))).comp Real.tendsto_log_atTop
    have hev := h.eventually (eventually_ge_atTop (1 : ℝ))
    filter_upwards [hev, eventually_ge_atTop (Real.exp 2)] with x hx hx2
    have hl2 : 2 ≤ Real.log x := by
      have h' := Real.log_le_log (Real.exp_pos 2) hx2
      rwa [Real.log_exp] at h'
    have hl0 : 0 ≤ Real.log x := by linarith
    have hden : ((Real.log x) ^ (1 / 3 : ℝ)) ^ (6 * Np) = (Real.log x) ^ (2 * Np) := by
      rw [← Real.rpow_mul hl0]; congr 1; ring
    simp only [Function.comp_apply] at hx
    rw [hden] at hx
    have hge : (Real.log x) ^ (2 * Np) ≤ Real.exp (Real.log x ^ (1 / 3 : ℝ)) := by
      have hpos : 0 < (Real.log x) ^ (2 * Np) := Real.rpow_pos_of_pos (by linarith) _
      have hdiv : 1 ≤ Real.exp (Real.log x ^ (1 / 3 : ℝ)) / (Real.log x) ^ (2 * Np) := hx
      have := (le_div_iff₀ hpos).mp hdiv
      simpa only [one_mul] using this
    have hbase : 1 + Real.log x ≤ (Real.log x) ^ (2 : ℝ) := by
      rw [Real.rpow_two]; nlinarith
    have h2 : (1 + Real.log x) ^ Np ≤ ((Real.log x) ^ (2 : ℝ)) ^ Np :=
      Real.rpow_le_rpow (by positivity) hbase (by positivity)
    rw [← Real.rpow_mul hl0] at h2
    exact h2.trans hge
  have hEv3 : ∀ᶠ x : ℝ in atTop, Real.exp 10 ≤ Real.log x := by
    filter_upwards [eventually_ge_atTop (Real.exp (Real.exp 10))] with x hx
    have h' := Real.log_le_log (Real.exp_pos (Real.exp 10)) hx
    rwa [Real.log_exp] at h'
  obtain ⟨X, hX⟩ := eventually_atTop.mp (hEv1.and (hEvT.and (hEv2.and (hEv3.and (eventually_ge_atTop (64 : ℝ))))))
  refine ⟨C0, X, ?_⟩
  intro x hx q hq hqlog χ
  obtain ⟨hxpow, hxpowT, hxlo, hxlog100, hx4⟩ := hX x hx
  haveI : NeZero q := ⟨by omega⟩
  let L : ℝ := Real.log x
  let lo : ℝ := Real.exp (L ^ (1 / 3 : ℝ))
  let hi : ℝ := x ^ (0.45 - 2 * ε / 3)
  let M : ℝ := x ^ m
  let N : ℝ := x ^ n
  let G : ℝ := x ^ (ε / 12)
  let D : Finset ℕ := (Thm2.primorialBelow (Real.exp (L ^ (9 / 10 : ℝ)))).divisors.filter
    (fun d : ℕ => (d : ℝ) ≤ G)
  let Mset : Finset ℕ := Finset.Ioc ⌊M⌋₊ ⌊2 * M⌋₊
  let Nset : Finset ℕ := Finset.Ioc ⌊N⌋₊ ⌊2 * N⌋₊
  let Pset : Finset (ℕ × ℕ × ℕ) := Mset ×ˢ (Nset ×ˢ D)
  let sp : ℕ × ℕ × ℕ → ℕ := fun p => p.1 * p.2.1 * p.2.2
  let cc : ℕ × ℕ × ℕ → ℂ := fun p => (a x p.1 : ℂ) * (b x p.2.1 : ℂ) *
    (ArithmeticFunction.moebius p.2.2 : ℂ)
  let W : ℂ → ℂ := fun u => mellin (fun y : ℝ => (taper 1 y : ℂ)) u
  let Pfun : ℂ → ℂ := fun u => ∑ p ∈ Pset, cc p * χ (sp p : ZMod q) * ((sp p : ℂ) ^ (-u))
  have hx0 : 0 < x := by linarith
  have hL1 : 1 ≤ L := by
    dsimp only [L]
    exact (Real.one_le_exp (by norm_num : (0 : ℝ) ≤ 10)).trans hxlog100
  have hL0 : 0 ≤ L := by linarith
  have hM1 : 1 ≤ M := Real.one_le_rpow (by linarith) hm
  have hMx : M ≤ x := by
    dsimp only [M]
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le (by linarith : (1:ℝ) ≤ x) (show m ≤ 1 by linarith)
  have hN1 : 1 ≤ N := Real.one_le_rpow (by linarith) hn
  have hNx : N ≤ x := by
    dsimp only [N]
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le (by linarith : (1:ℝ) ≤ x) (show n ≤ 1 by linarith)
  have hG1 : 1 ≤ G := Real.one_le_rpow (by linarith) (by positivity)
  have hGx : G ≤ x := by
    dsimp only [G]
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le (by linarith : (1:ℝ) ≤ x)
      (show ε / 12 ≤ 1 by linarith [hε20])
  have hlo1 : 1 ≤ lo := Real.one_le_exp (by positivity)
  have hlo_pos : 0 < lo := Real.exp_pos _
  have hhi_pos : 0 < hi := Real.rpow_pos_of_pos hx0 _
  have hhi1 : 1 ≤ hi := Real.one_le_rpow (by linarith) (by linarith)
  have hc13 : (1 / 3 : ℝ) ≤ 0.45 - 2 * ε / 3 := by linarith
  have horder : lo ≤ hi := by
    dsimp only [lo, hi]
    rw [Real.rpow_def_of_pos hx0]
    apply Real.exp_le_exp.mpr
    have hcpos : 0 < 0.45 - 2 * ε / 3 := by linarith
    have hypos : 0 < L * (0.45 - 2 * ε / 3) := mul_pos (by linarith) hcpos
    rw [Real.rpow_le_iff_le_log (by linarith : 0 < L) hypos]
    rw [Real.log_mul (by linarith) hcpos.ne']
    have hl4 : 4 ≤ Real.log L := by
      have h10 : 10 ≤ Real.log L := by
        have h' := Real.log_le_log (Real.exp_pos 10) hxlog100
        rwa [Real.log_exp] at h'
      linarith
    have hlog3 : Real.log 3 ≤ 2 := by
      have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3)
      linarith
    have hcge : (1 / 3 : ℝ) ≤ 0.45 - 2 * ε / 3 := hc13
    have hlogc : -2 ≤ Real.log (0.45 - 2 * ε / 3) := by
      have h13 : (1 / 3 : ℝ) ≤ 0.45 - 2 * ε / 3 := hcge
      have h := Real.log_le_log (by norm_num : (0 : ℝ) < 1 / 3) h13
      have h13log : Real.log (1 / 3 : ℝ) = - Real.log 3 := by
        rw [show (1 / 3 : ℝ) = 3⁻¹ by norm_num, Real.log_inv]
      rw [h13log] at h
      linarith
    nlinarith
  have hhi_xhalf : hi ≤ x / 2 := by
    have hle : hi ≤ x ^ (1 / 2 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith : 0.45 - 2 * ε / 3 ≤ 1 / 2)
    have hsqrt : x ^ (1 / 2 : ℝ) ≤ x / 2 := by
      rw [← Real.sqrt_eq_rpow, Real.sqrt_le_iff]
      constructor <;> nlinarith
    exact hle.trans hsqrt
  let Bbase : ℝ := 10 * (1 + L)
  have hBbase1 : 1 ≤ Bbase := by dsimp only [Bbase]; nlinarith
  have hfloor_log : ∀ Y : ℝ, 1 ≤ Y → Y ≤ x →
      1 + Real.log (⌊2 * Y⌋₊ : ℝ) ≤ Bbase := by
    intro Y hY1 hYx
    have hYpos : (0 : ℝ) < (⌊2 * Y⌋₊ : ℝ) := by
      have : 1 ≤ ⌊2 * Y⌋₊ := Nat.le_floor (by push_cast; nlinarith)
      exact_mod_cast (by omega : 0 < ⌊2 * Y⌋₊)
    have hle : (⌊2 * Y⌋₊ : ℝ) ≤ x ^ 2 := by
      calc (⌊2 * Y⌋₊ : ℝ) ≤ 2 * Y := Nat.floor_le (by positivity)
        _ ≤ 2 * x := by nlinarith
        _ ≤ x ^ 2 := by nlinarith
    have hl : Real.log (⌊2 * Y⌋₊ : ℝ) ≤ 2 * Real.log x := by
      calc _ ≤ Real.log (x ^ 2) := Real.log_le_log hYpos hle
        _ = 2 * Real.log x := by rw [Real.log_pow]; norm_num
    dsimp only [Bbase, L]; linarith
  have hτ_le : ∀ k : ℕ, 1 ≤ k → ((k.divisors.card : ℕ) : ℝ) ^ B ≤
      ((k.divisors.card : ℕ) : ℝ) ^ kB := by
    intro k hk
    have hτ1 : (1 : ℝ) ≤ ((k.divisors.card : ℕ) : ℝ) := by
      have : 0 < k.divisors.card := Finset.card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr (by omega)⟩
      exact_mod_cast this
    have hBkB : B ≤ (kB : ℝ) := by
      dsimp only [kB]; exact le_trans (by linarith) (Nat.le_ceil (2 * B))
    simpa only [Real.rpow_natCast] using Real.rpow_le_rpow_of_exponent_le hτ1 hBkB
  have hDsum : (∑ d ∈ D, (1 : ℝ) / (d : ℝ)) ≤ Bbase := by
    have hsubD : D ⊆ Finset.Icc 1 ⌊G⌋₊ := by
      intro d hd
      obtain ⟨hddiv, hdle⟩ := Finset.mem_filter.mp hd
      exact Finset.mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hddiv, Nat.le_floor hdle⟩
    have hharm : (∑ d ∈ Finset.Icc 1 ⌊G⌋₊, (1 : ℝ) / (d : ℝ)) ≤ 1 + Real.log x := by
      have h0 := LeanLab.BHP1997.EnergyLogC165.harmonicDivisorMoment_zero_le ⌊G⌋₊
      have heq : LeanLab.BHP1997.EnergyLogC165.harmonicDivisorMoment 0 ⌊G⌋₊ =
          ∑ d ∈ Finset.Icc 1 ⌊G⌋₊, (1 : ℝ) / (d : ℝ) := by
        simp [LeanLab.BHP1997.EnergyLogC165.harmonicDivisorMoment]
      rw [heq] at h0
      have hGpos : (0 : ℝ) < (⌊G⌋₊ : ℝ) := by
        have : 1 ≤ ⌊G⌋₊ := Nat.le_floor (by push_cast; exact hG1)
        exact_mod_cast (by omega : 0 < ⌊G⌋₊)
      have hl : Real.log (⌊G⌋₊ : ℝ) ≤ Real.log x :=
        Real.log_le_log hGpos ((Nat.floor_le (by positivity)).trans hGx)
      linarith
    calc (∑ d ∈ D, (1 : ℝ) / (d : ℝ)) ≤ ∑ d ∈ Finset.Icc 1 ⌊G⌋₊, (1 : ℝ) / (d : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsubD (fun _ _ _ => by positivity)
      _ ≤ 1 + Real.log x := hharm
      _ ≤ Bbase := by dsimp only [Bbase, L]; nlinarith
  have hMsum : (∑ k ∈ Mset, |a x k| / (k : ℝ)) ≤ Bbase ^ e := by
    have hsub : Mset ⊆ Finset.Icc 1 ⌊2 * M⌋₊ := by
      intro k hk; rw [Finset.mem_Ioc] at hk
      exact Finset.mem_Icc.mpr ⟨by have := Nat.le_floor (n := 1) (by simpa using hM1); omega, hk.2⟩
    calc (∑ k ∈ Mset, |a x k| / (k : ℝ))
        ≤ ∑ k ∈ Mset, ((k.divisors.card : ℕ) : ℝ) ^ kB / (k : ℝ) := by
          apply Finset.sum_le_sum; intro k hk
          have hk1 : 1 ≤ k := by
            have := (Finset.mem_Ioc.mp hk).1
            have := Nat.le_floor (n := 1) (by simpa using hM1)
            omega
          exact div_le_div_of_nonneg_right ((ha x k).trans (hτ_le k hk1)) (Nat.cast_nonneg k)
      _ ≤ ∑ k ∈ Finset.Icc 1 ⌊2 * M⌋₊, ((k.divisors.card : ℕ) : ℝ) ^ kB / (k : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
      _ = LeanLab.BHP1997.EnergyLogC165.harmonicDivisorMoment kB ⌊2 * M⌋₊ := by
          simp [LeanLab.BHP1997.EnergyLogC165.harmonicDivisorMoment]
      _ ≤ (1 + Real.log (⌊2 * M⌋₊ : ℝ)) ^ e := by
          simpa only [e] using
            LeanLab.BHP1997.EnergyLogC165.harmonicDivisorMoment_le kB ⌊2 * M⌋₊
      _ ≤ Bbase ^ e := pow_le_pow_left₀ (by positivity) (hfloor_log M hM1 hMx) e
  have hNsum : (∑ k ∈ Nset, |b x k| / (k : ℝ)) ≤ Bbase ^ e := by
    have hsub : Nset ⊆ Finset.Icc 1 ⌊2 * N⌋₊ := by
      intro k hk; rw [Finset.mem_Ioc] at hk
      exact Finset.mem_Icc.mpr ⟨by have := Nat.le_floor (n := 1) (by simpa using hN1); omega, hk.2⟩
    calc (∑ k ∈ Nset, |b x k| / (k : ℝ))
        ≤ ∑ k ∈ Nset, ((k.divisors.card : ℕ) : ℝ) ^ kB / (k : ℝ) := by
          apply Finset.sum_le_sum; intro k hk
          have hk1 : 1 ≤ k := by
            have := (Finset.mem_Ioc.mp hk).1
            have := Nat.le_floor (n := 1) (by simpa using hN1)
            omega
          exact div_le_div_of_nonneg_right ((hb x k).trans (hτ_le k hk1)) (Nat.cast_nonneg k)
      _ ≤ ∑ k ∈ Finset.Icc 1 ⌊2 * N⌋₊, ((k.divisors.card : ℕ) : ℝ) ^ kB / (k : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
      _ = LeanLab.BHP1997.EnergyLogC165.harmonicDivisorMoment kB ⌊2 * N⌋₊ := by
          simp [LeanLab.BHP1997.EnergyLogC165.harmonicDivisorMoment]
      _ ≤ (1 + Real.log (⌊2 * N⌋₊ : ℝ)) ^ e := by
          simpa only [e] using
            LeanLab.BHP1997.EnergyLogC165.harmonicDivisorMoment_le kB ⌊2 * N⌋₊
      _ ≤ Bbase ^ e := pow_le_pow_left₀ (by positivity) (hfloor_log N hN1 hNx) e
  have hP1 : ‖Pfun 1‖ ≤ Bbase ^ (2 * e + 1) := by
    have hfac : (∑ p ∈ Pset, |a x p.1| * |b x p.2.1| / (sp p : ℝ)) =
        (∑ k ∈ Mset, |a x k| / (k : ℝ)) * (∑ k ∈ Nset, |b x k| / (k : ℝ)) *
          (∑ d ∈ D, (1 : ℝ) / (d : ℝ)) := by
      have h1 : (∑ p ∈ Pset, |a x p.1| * |b x p.2.1| / (sp p : ℝ)) =
          ∑ m ∈ Mset, ∑ n ∈ Nset, ∑ d ∈ D, (|a x m| / (m : ℝ)) * (|b x n| / (n : ℝ)) * (1 / (d : ℝ)) := by
        simp only [Pset, sp, Finset.sum_product]
        apply Finset.sum_congr rfl; intro m hm
        apply Finset.sum_congr rfl; intro n hn
        apply Finset.sum_congr rfl; intro d hd
        push_cast; field_simp
      rw [h1]
      symm
      calc ((∑ m ∈ Mset, |a x m| / (m : ℝ)) * (∑ n ∈ Nset, |b x n| / (n : ℝ))) *
              (∑ d ∈ D, (1 : ℝ) / (d : ℝ))
          = (∑ m ∈ Mset, |a x m| / (m : ℝ)) *
              ((∑ n ∈ Nset, |b x n| / (n : ℝ)) * (∑ d ∈ D, (1 : ℝ) / (d : ℝ))) := by ring
        _ = (∑ m ∈ Mset, |a x m| / (m : ℝ)) *
              (∑ n ∈ Nset, ∑ d ∈ D, (|b x n| / (n : ℝ)) * (1 / (d : ℝ))) := by
              rw [Finset.sum_mul_sum]
        _ = ∑ m ∈ Mset, ∑ n ∈ Nset,
              (|a x m| / (m : ℝ)) * (∑ d ∈ D, (|b x n| / (n : ℝ)) * (1 / (d : ℝ))) := by
              rw [Finset.sum_mul_sum]
        _ = ∑ m ∈ Mset, ∑ n ∈ Nset, ∑ d ∈ D,
              (|a x m| / (m : ℝ)) * ((|b x n| / (n : ℝ)) * (1 / (d : ℝ))) := by
              apply Finset.sum_congr rfl; intro m hm
              apply Finset.sum_congr rfl; intro n hn
              rw [Finset.mul_sum]
        _ = ∑ m ∈ Mset, ∑ n ∈ Nset, ∑ d ∈ D,
              (|a x m| / (m : ℝ)) * (|b x n| / (n : ℝ)) * (1 / (d : ℝ)) := by
              apply Finset.sum_congr rfl; intro m hm
              apply Finset.sum_congr rfl; intro n hn
              apply Finset.sum_congr rfl; intro d hd
              ring
    have hspos : ∀ p ∈ Pset, 0 < sp p := by
      intro p hp
      have h1 := (Finset.mem_Ioc.mp (Finset.mem_product.mp hp).1).1
      have h2 := (Finset.mem_Ioc.mp (Finset.mem_product.mp (Finset.mem_product.mp hp).2).1).1
      have h3 := Nat.pos_of_mem_divisors (Finset.mem_filter.mp (Finset.mem_product.mp (Finset.mem_product.mp hp).2).2).1
      exact Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) h3
    calc ‖Pfun 1‖ = ‖∑ p ∈ Pset, cc p * χ (sp p : ZMod q) * ((sp p : ℂ) ^ (-(1 : ℂ)))‖ := by
          simp only [Pfun]
      _ ≤ ∑ p ∈ Pset, |a x p.1| * |b x p.2.1| / (sp p : ℝ) := by
          refine (norm_sum_le _ _).trans ?_
          apply Finset.sum_le_sum
          intro p hp
          have hsp0c : (sp p : ℂ) ≠ 0 := by
            exact_mod_cast (Nat.pos_iff_ne_zero.mp (hspos p hp))
          have hμ : ‖(ArithmeticFunction.moebius p.2.2 : ℂ)‖ ≤ 1 := by
            rw [Complex.norm_intCast]
            exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := p.2.2))
          have hχ : ‖χ (sp p : ZMod q)‖ ≤ 1 := DirichletCharacter.norm_le_one χ _
          dsimp only [cc]
          rw [norm_mul, norm_mul, norm_mul, norm_mul, Complex.cpow_neg_one, norm_inv]
          simp only [Complex.norm_real, Complex.norm_intCast, Complex.norm_natCast, Real.norm_eq_abs]
          have hspR : (0 : ℝ) < (sp p : ℝ) := by exact_mod_cast hspos p hp
          have hμR : |(ArithmeticFunction.moebius p.2.2 : ℝ)| ≤ 1 := by
            exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := p.2.2))
          calc |a x p.1| * |b x p.2.1| * |(ArithmeticFunction.moebius p.2.2 : ℝ)| *
                ‖χ (sp p : ZMod q)‖ * ((sp p : ℝ)⁻¹)
              ≤ |a x p.1| * |b x p.2.1| * 1 * 1 * ((sp p : ℝ)⁻¹) := by gcongr
            _ = |a x p.1| * |b x p.2.1| / (sp p : ℝ) := by ring
      _ = _ := hfac
      _ ≤ Bbase ^ e * Bbase ^ e * Bbase := by gcongr
      _ = Bbase ^ (2 * e + 1) := by
          rw [show 2 * e + 1 = e + e + 1 by ring, pow_add, pow_add, pow_one]
  have hx2 : 2 ≤ x := by linarith
  have hq_le_x : (q : ℝ) ≤ x := by
    have h1 : (q : ℝ) ≤ L ^ A := hqlog
    have h2 : L ^ A ≤ (1 + L) ^ A := Real.rpow_le_rpow (by linarith) (by linarith) (le_of_lt hA)
    have h3 : (1 + L) ^ A ≤ (1 + L) ^ (20 * K + 20 * B4 + 20 * A + 1000 : ℝ) := by
      apply Real.rpow_le_rpow_of_exponent_le (by linarith)
      have hK0 : (0 : ℝ) ≤ (K : ℝ) := Nat.cast_nonneg K
      nlinarith [hK0, hB40]
    have h4 : (1 + L) ^ (20 * K + 20 * B4 + 20 * A + 1000 : ℝ) ≤ x ^ (ε / 8 : ℝ) := hxpow
    have h5 : x ^ (ε / 8 : ℝ) ≤ x := by
      calc x ^ (ε / 8 : ℝ) ≤ x ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith [hε20])
        _ = x := Real.rpow_one x
    exact h1.trans (h2.trans (h3.trans (h4.trans h5)))
  let Ac : ℕ → ℂ := fun k => (a x k : ℂ)
  let Bc : ℕ → ℂ := fun k => (b x k : ℂ)
  let μm : ℕ → ℂ := fun k => (ArithmeticFunction.moebius k : ℂ)
  let Mfun : ℂ → ℂ := fun u => ∑ m ∈ Mset, ∑ d ∈ D,
    Ac m * μm d * χ ((m * d : ℕ) : ZMod q) * (((m * d : ℕ) : ℂ) ^ (-u))
  let Nfun : ℂ → ℂ := fun u => ∑ n ∈ Nset,
    Bc n * χ ((n : ℕ) : ZMod q) * ((n : ℂ) ^ (-u))
  have hMpos : ∀ m ∈ Mset, 0 < m := by
    intro m hm
    have h1 := (Finset.mem_Ioc.mp hm).1
    have hMf : 1 ≤ ⌊M⌋₊ := Nat.le_floor (by simpa using hM1)
    omega
  have hNpos : ∀ n ∈ Nset, 0 < n := by
    intro n hn
    have h1 := (Finset.mem_Ioc.mp hn).1
    have hNf : 1 ≤ ⌊N⌋₊ := Nat.le_floor (by simpa using hN1)
    omega
  have hDpos : ∀ d ∈ D, 0 < d := by
    intro d hd
    exact Nat.pos_of_mem_divisors (Finset.mem_filter.mp hd).1
  have hfac : ∀ u : ℂ, Pfun u = Mfun u * Nfun u := by
    intro u
    have h := Pfun_factor q χ Mset Nset D Ac Bc μm u hMpos hNpos hDpos
    simp only [Pfun, Mfun, Nfun, Pset, cc, sp, Ac, Bc, μm]
    exact h.symm
  have hA_bound : ∀ m ∈ Mset, ‖Ac m‖ ≤ (((m.divisors.card : ℕ) : ℝ) ^ kB) := by
    intro m hm
    have hm1 : 1 ≤ m := by have := hMpos m hm; omega
    have h1 : |a x m| ≤ ((m.divisors.card : ℕ) : ℝ) ^ kB := (ha x m).trans (hτ_le m hm1)
    simpa only [Ac, Complex.norm_real, Real.norm_eq_abs] using h1
  have hB_bound : ∀ n ∈ Nset, ‖Bc n‖ ≤ (((n.divisors.card : ℕ) : ℝ) ^ kB) := by
    intro n hn
    have hn1 : 1 ≤ n := by have := hNpos n hn; omega
    have h1 : |b x n| ≤ ((n.divisors.card : ℕ) : ℝ) ^ kB := (hb x n).trans (hτ_le n hn1)
    simpa only [Bc, Complex.norm_real, Real.norm_eq_abs] using h1
  have hμ_bound : ∀ d ∈ D, ‖μm d‖ ≤ (((d.divisors.card : ℕ) : ℝ) ^ kB) := by
    intro d hd
    have hd1 : 1 ≤ d := by have := hDpos d hd; omega
    have hμR : |(ArithmeticFunction.moebius d : ℝ)| ≤ 1 := by
      exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := d))
    have hτd : (1 : ℝ) ≤ ((d.divisors.card : ℕ) : ℝ) := by
      have hc : 0 < d.divisors.card :=
        Finset.card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr (by omega)⟩
      have hc' : 1 ≤ d.divisors.card := by omega
      exact_mod_cast hc'
    have hpow1 : (1 : ℝ) ≤ (((d.divisors.card : ℕ) : ℝ) ^ kB) := by
      have := one_le_pow₀ hτd (n := kB)
      simpa using this
    calc ‖μm d‖ = |(ArithmeticFunction.moebius d : ℝ)| := by
          simp only [μm, Complex.norm_intCast]
      _ ≤ 1 := hμR
      _ ≤ (((d.divisors.card : ℕ) : ℝ) ^ kB) := hpow1
  have hMsub : ∀ m ∈ Mset, m ∈ Finset.Icc 1 ⌊2 * M⌋₊ := by
    intro m hm
    exact Finset.mem_Icc.mpr ⟨by have := hMpos m hm; omega, (Finset.mem_Ioc.mp hm).2⟩
  have hNsub : ∀ n ∈ Nset, n ∈ Finset.Icc 1 ⌊2 * N⌋₊ := by
    intro n hn
    exact Finset.mem_Icc.mpr ⟨by have := hNpos n hn; omega, (Finset.mem_Ioc.mp hn).2⟩
  have hDsub : ∀ d ∈ D, d ∈ Finset.Icc 1 ⌊G⌋₊ := by
    intro d hd
    obtain ⟨hddiv, hdle⟩ := Finset.mem_filter.mp hd
    exact Finset.mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hddiv, Nat.le_floor hdle⟩
  have hMG0 : 0 ≤ 2 * M * G := by
    have := hM1; have := hG1; positivity
  have hgM : ∀ p ∈ Mset ×ˢ D, p.1 * p.2 ∈ Finset.Icc 1 ⌊2 * M * G⌋₊ := by
    intro p hp
    obtain ⟨hmem, hdmem⟩ := Finset.mem_product.mp hp
    have hp1 : 1 ≤ p.1 := by have := hMpos _ hmem; omega
    have hp2 : 1 ≤ p.2 := by have := hDpos _ hdmem; omega
    refine Finset.mem_Icc.mpr ⟨Nat.mul_pos (by omega) (by omega), ?_⟩
    apply Nat.le_floor
    have h1 : ((p.1 : ℕ) : ℝ) ≤ 2 * M := by
      calc (p.1 : ℝ) ≤ ((⌊2 * M⌋₊ : ℕ) : ℝ) := by exact_mod_cast (Finset.mem_Ioc.mp hmem).2
        _ ≤ 2 * M := Nat.floor_le (by positivity)
    have h2 : ((p.2 : ℕ) : ℝ) ≤ G := (Finset.mem_filter.mp hdmem).2
    have hp1n : (0 : ℝ) ≤ (p.1 : ℕ) := Nat.cast_nonneg _
    have hp2n : (0 : ℝ) ≤ (p.2 : ℕ) := Nat.cast_nonneg _
    have hMposR : 0 ≤ 2 * M := by positivity
    have hprod : ((p.1 * p.2 : ℕ) : ℝ) ≤ 2 * M * G := by
      push_cast
      exact mul_le_mul h1 h2 hp2n hMposR
    exact hprod
  have hgN : ∀ p ∈ Nset ×ˢ Nset, p.1 * p.2 ∈ Finset.Icc 1 ⌊4 * N ^ 2⌋₊ := by
    intro p hp
    obtain ⟨hmem, hdmem⟩ := Finset.mem_product.mp hp
    have hp1 : 1 ≤ p.1 := by have := hNpos _ hmem; omega
    have hp2 : 1 ≤ p.2 := by have := hNpos _ hdmem; omega
    refine Finset.mem_Icc.mpr ⟨Nat.mul_pos (by omega) (by omega), ?_⟩
    apply Nat.le_floor
    have h1 : ((p.1 : ℕ) : ℝ) ≤ 2 * N := by
      calc (p.1 : ℝ) ≤ ((⌊2 * N⌋₊ : ℕ) : ℝ) := by exact_mod_cast (Finset.mem_Ioc.mp hmem).2
        _ ≤ 2 * N := Nat.floor_le (by positivity)
    have h2 : ((p.2 : ℕ) : ℝ) ≤ 2 * N := by
      calc (p.2 : ℝ) ≤ ((⌊2 * N⌋₊ : ℕ) : ℝ) := by exact_mod_cast (Finset.mem_Ioc.mp hdmem).2
        _ ≤ 2 * N := Nat.floor_le (by positivity)
    have hp1n : (0 : ℝ) ≤ (p.1 : ℕ) := Nat.cast_nonneg _
    have hp2n : (0 : ℝ) ≤ (p.2 : ℕ) := Nat.cast_nonneg _
    have h2N : 0 ≤ 2 * N := by positivity
    have hprod : ((p.1 * p.2 : ℕ) : ℝ) ≤ 4 * N ^ 2 := by
      push_cast
      have := mul_le_mul h1 h2 hp2n h2N
      nlinarith
    exact hprod
  have hlogM : 1 + Real.log (⌊2 * M⌋₊ : ℝ) ≤ Bbase := hfloor_log M hM1 hMx
  have hlogN : 1 + Real.log (⌊2 * N⌋₊ : ℝ) ≤ Bbase := hfloor_log N hN1 hNx
  have hlogG : 1 + Real.log (⌊G⌋₊ : ℝ) ≤ Bbase := by
    have hGpos : (0 : ℝ) < (⌊G⌋₊ : ℝ) := by
      have h1 : 1 ≤ ⌊G⌋₊ := Nat.le_floor (by simpa using hG1)
      exact_mod_cast (by omega : 0 < ⌊G⌋₊)
    have hl : Real.log (⌊G⌋₊ : ℝ) ≤ Real.log x :=
      Real.log_le_log hGpos ((Nat.floor_le (by positivity)).trans hGx)
    dsimp only [Bbase, L]
    linarith
  have hlogM0 : 0 ≤ 1 + Real.log (⌊2 * M⌋₊ : ℝ) := by
    have h1 : (1 : ℝ) ≤ (⌊2 * M⌋₊ : ℝ) := by
      have : 1 ≤ ⌊2 * M⌋₊ := Nat.le_floor (by push_cast; linarith)
      exact_mod_cast this
    linarith [Real.log_nonneg h1]
  have hlogN0 : 0 ≤ 1 + Real.log (⌊2 * N⌋₊ : ℝ) := by
    have h1 : (1 : ℝ) ≤ (⌊2 * N⌋₊ : ℝ) := by
      have : 1 ≤ ⌊2 * N⌋₊ := Nat.le_floor (by push_cast; linarith)
      exact_mod_cast this
    linarith [Real.log_nonneg h1]
  have hlogG0 : 0 ≤ 1 + Real.log (⌊G⌋₊ : ℝ) := by
    have h1 : (1 : ℝ) ≤ (⌊G⌋₊ : ℝ) := by
      have : 1 ≤ ⌊G⌋₊ := Nat.le_floor (by simpa using hG1)
      exact_mod_cast this
    linarith [Real.log_nonneg h1]
  have hpow_le : ∀ (a b : ℝ), 0 ≤ a → 0 ≤ b → a ≤ Bbase → b ≤ Bbase →
      a ^ (2 ^ (2 * kB + 1)) * b ^ (2 ^ (2 * kB + 1)) ≤ Bbase ^ K := by
    intro a b ha hb haB hbB
    have h1 : a ^ (2 ^ (2 * kB + 1)) ≤ Bbase ^ (2 ^ (2 * kB + 1)) :=
      pow_le_pow_left₀ ha haB _
    have h2 : b ^ (2 ^ (2 * kB + 1)) ≤ Bbase ^ (2 ^ (2 * kB + 1)) :=
      pow_le_pow_left₀ hb hbB _
    have h3 : Bbase ^ (2 ^ (2 * kB + 1)) * Bbase ^ (2 ^ (2 * kB + 1)) =
        Bbase ^ (2 * 2 ^ (2 * kB + 1)) := by
      rw [← pow_add]; congr 1; ring
    have h4 : 2 * 2 ^ (2 * kB + 1) ≤ K := by
      dsimp only [K]
      have h5 : 2 * 2 ^ (2 * kB + 1) = 2 ^ (2 * kB + 1 + 1) := by
        rw [pow_succ]; ring
      have h6 : 2 ^ (2 * kB + 1 + 1) ≤ 2 ^ (2 * kB + 4) :=
        Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    calc a ^ (2 ^ (2 * kB + 1)) * b ^ (2 ^ (2 * kB + 1))
        ≤ Bbase ^ (2 ^ (2 * kB + 1)) * Bbase ^ (2 ^ (2 * kB + 1)) :=
          mul_le_mul h1 h2 (by positivity) (by positivity)
      _ = Bbase ^ (2 * 2 ^ (2 * kB + 1)) := h3
      _ ≤ Bbase ^ K := pow_le_pow_right₀ hBbase1 h4
  have hML2 : ∀ T : ℝ, 1 ≤ T →
      (∫ τ in (-T)..T, ‖Mfun (Thm4.half τ)‖ ^ 2)
        ≤ 2 * Real.pi ^ 3 * (T + 2 * M * G) * Bbase ^ K := by
    intro T hT
    have h := pair_poly_L2 q χ Mset D Ac μm kB ⌊2 * M⌋₊ ⌊G⌋₊ ⌊2 * M * G⌋₊ hT
      hA_bound hμ_bound hMsub hDsub hgM
    have heq : ∀ τ : ℝ, ‖Mfun (Thm4.half τ)‖ ^ 2 =
        ‖∑ m ∈ Mset, ∑ d ∈ D, Ac m * μm d * χ ((m * d : ℕ) : ZMod q) *
          (((m * d : ℕ) : ℂ) ^ (-(1 / 2 + (τ : ℂ) * I)))‖ ^ 2 := by
      intro τ
      rfl
    calc (∫ τ in (-T)..T, ‖Mfun (Thm4.half τ)‖ ^ 2)
        = ∫ τ in (-T)..T, ‖∑ m ∈ Mset, ∑ d ∈ D, Ac m * μm d * χ ((m * d : ℕ) : ZMod q) *
            (((m * d : ℕ) : ℂ) ^ (-(1 / 2 + (τ : ℂ) * I)))‖ ^ 2 := by
          apply intervalIntegral.integral_congr
          intro τ hτ
          exact heq τ
      _ ≤ 2 * Real.pi ^ 3 * (T + 2 * M * G) * Bbase ^ K := by
          refine h.trans ?_
          have hfloor : ((⌊2 * M * G⌋₊ : ℕ) : ℝ) ≤ 2 * M * G := Nat.floor_le hMG0
          have hpow := hpow_le _ _ hlogM0 hlogG0 hlogM hlogG
          have hT0 : 0 ≤ T := by linarith
          have hfac : 2 * Real.pi ^ 3 * (T + ((⌊2 * M * G⌋₊ : ℕ) : ℝ)) ≤
              2 * Real.pi ^ 3 * (T + 2 * M * G) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            linarith
          exact (mul_le_mul hfac hpow (by positivity) (by positivity))
  have hNL4 : ∀ T : ℝ, 1 ≤ T →
      (∫ τ in (-T)..T, ‖Nfun (Thm4.half τ)‖ ^ 4)
        ≤ 2 * Real.pi ^ 3 * (T + 4 * N ^ 2) * Bbase ^ K := by
    intro T hT
    have h := pair_poly_L2 q χ Nset Nset Bc Bc kB ⌊2 * N⌋₊ ⌊2 * N⌋₊ ⌊4 * N ^ 2⌋₊ hT
      hB_bound hB_bound hNsub hNsub hgN
    have heq : ∀ τ : ℝ, ‖Nfun (Thm4.half τ)‖ ^ 4 =
        ‖∑ n1 ∈ Nset, ∑ n2 ∈ Nset, Bc n1 * Bc n2 * χ ((n1 * n2 : ℕ) : ZMod q) *
          (((n1 * n2 : ℕ) : ℂ) ^ (-(1 / 2 + (τ : ℂ) * I)))‖ ^ 2 := by
      intro τ
      have hsq : (Nfun (Thm4.half τ)) ^ 2 =
          ∑ n1 ∈ Nset, ∑ n2 ∈ Nset, Bc n1 * Bc n2 * χ ((n1 * n2 : ℕ) : ZMod q) *
            (((n1 * n2 : ℕ) : ℂ) ^ (-(1 / 2 + (τ : ℂ) * I))) := by
        simp only [Nfun]
        rw [sq, Finset.sum_mul_sum]
        apply Finset.sum_congr rfl; intro n1 h1
        apply Finset.sum_congr rfl; intro n2 h2
        have hchi : χ ((n1 : ℕ) : ZMod q) * χ ((n2 : ℕ) : ZMod q) =
            χ ((n1 * n2 : ℕ) : ZMod q) := by
          rw [← map_mul]
          congr 1
          push_cast
          ring
        have hpow : ((n1 : ℂ) ^ (-(Thm4.half τ))) * ((n2 : ℂ) ^ (-(Thm4.half τ))) =
            (((n1 * n2 : ℕ) : ℂ) ^ (-(1 / 2 + (τ : ℂ) * I))) := by
          have hn1 : (0 : ℝ) ≤ (n1 : ℝ) := Nat.cast_nonneg n1
          have hn2 : (0 : ℝ) ≤ (n2 : ℝ) := Nat.cast_nonneg n2
          have hco1 : ((n1 : ℕ) : ℂ) = (((n1 : ℝ) : ℂ)) := by push_cast; ring
          have hco2 : ((n2 : ℕ) : ℂ) = (((n2 : ℝ) : ℂ)) := by push_cast; ring
          have hhalf : Thm4.half τ = 1 / 2 + (τ : ℂ) * I := by
            unfold Thm4.half; push_cast; ring
          rw [hco1, hco2, ← Complex.mul_cpow_ofReal_nonneg hn1 hn2 (-(Thm4.half τ))]
          congr 1
          push_cast; ring
        calc (Bc n1 * χ ((n1 : ℕ) : ZMod q) * ((n1 : ℂ) ^ (-(Thm4.half τ)))) *
              (Bc n2 * χ ((n2 : ℕ) : ZMod q) * ((n2 : ℂ) ^ (-(Thm4.half τ))))
            = Bc n1 * Bc n2 * (χ ((n1 : ℕ) : ZMod q) * χ ((n2 : ℕ) : ZMod q)) *
                (((n1 : ℂ) ^ (-(Thm4.half τ))) * ((n2 : ℂ) ^ (-(Thm4.half τ)))) := by ring
          _ = _ := by rw [hchi, hpow]
      rw [← hsq, norm_pow]
      ring
    calc (∫ τ in (-T)..T, ‖Nfun (Thm4.half τ)‖ ^ 4)
        = ∫ τ in (-T)..T, ‖∑ n1 ∈ Nset, ∑ n2 ∈ Nset, Bc n1 * Bc n2 * χ ((n1 * n2 : ℕ) : ZMod q) *
            (((n1 * n2 : ℕ) : ℂ) ^ (-(1 / 2 + (τ : ℂ) * I)))‖ ^ 2 := by
          apply intervalIntegral.integral_congr
          intro τ hτ
          exact heq τ
      _ ≤ 2 * Real.pi ^ 3 * (T + 4 * N ^ 2) * Bbase ^ K := by
          refine h.trans ?_
          have hfloor : ((⌊4 * N ^ 2⌋₊ : ℕ) : ℝ) ≤ 4 * N ^ 2 := Nat.floor_le (by positivity)
          have hpow := hpow_le _ _ hlogN0 hlogN0 hlogN hlogN
          have hT0 : 0 ≤ T := by linarith
          have hfac : 2 * Real.pi ^ 3 * (T + ((⌊4 * N ^ 2⌋₊ : ℕ) : ℝ)) ≤
              2 * Real.pi ^ 3 * (T + 4 * N ^ 2) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            linarith
          exact (mul_le_mul hfac hpow (by positivity) (by positivity))
  have hL4 : ∀ T : ℝ, 1 ≤ T → T ≤ x →
      (∫ τ in (-T)..T, ‖χ.LFunction (Thm4.half τ)‖ ^ 4)
        ≤ C4 * (q : ℝ) * T * (Real.log x) ^ B4 := by
    intro T hT hTx
    exact h4mom x T q χ hx2 (by linarith) hTx hq hq_le_x
  have hN_sup : ∀ τ : ℝ, ‖Nfun (Thm4.half τ)‖ ≤ Bbase ^ K * (2 * N + 1) ^ (1 / 2 : ℝ) := by
    intro τ
    have hterm : ∀ n ∈ Nset, ‖Bc n * χ ((n : ℕ) : ZMod q) * ((n : ℂ) ^ (-(Thm4.half τ)))‖
        ≤ |b x n| / (n : ℝ) ^ (1 / 2 : ℝ) := by
      intro n hn
      have hn1 : 1 ≤ n := by have := hNpos n hn; omega
      have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
      rw [norm_mul, norm_mul]
      have hχn := DirichletCharacter.norm_le_one χ ((n : ℕ) : ZMod q)
      have hpow : ‖(n : ℂ) ^ (-(Thm4.half τ))‖ = (n : ℝ) ^ (-(1 / 2 : ℝ)) := by
        rw [← Complex.ofReal_natCast n, Complex.norm_cpow_eq_rpow_re_of_pos hnpos]
        congr 1
        simp [Thm4.half]
      have hinv : (n : ℝ) ^ (-(1 / 2 : ℝ)) = 1 / (n : ℝ) ^ (1 / 2 : ℝ) := by
        rw [Real.rpow_neg hnpos.le]
        simp [one_div]
      rw [hpow, hinv]
      have hbn : ‖Bc n‖ = |b x n| := by simp [Bc, Complex.norm_real, Real.norm_eq_abs]
      rw [hbn]
      calc |b x n| * ‖χ ((n : ℕ) : ZMod q)‖ * (1 / (n : ℝ) ^ (1 / 2 : ℝ))
          ≤ |b x n| * 1 * (1 / (n : ℝ) ^ (1 / 2 : ℝ)) := by gcongr
        _ = |b x n| / (n : ℝ) ^ (1 / 2 : ℝ) := by ring
    have hsum_le : ‖Nfun (Thm4.half τ)‖ ≤ ∑ n ∈ Nset, |b x n| / (n : ℝ) ^ (1 / 2 : ℝ) := by
      simp only [Nfun]
      exact (norm_sum_le _ _).trans (Finset.sum_le_sum hterm)
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq Nset (fun _ : ℕ => (1 : ℝ))
      (fun n : ℕ => |b x n| / (n : ℝ) ^ (1 / 2 : ℝ))
    simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at hcs
    have hsqsum : (∑ n ∈ Nset, (|b x n| / (n : ℝ) ^ (1 / 2 : ℝ)) ^ 2) ≤ Bbase ^ K := by
      have heq2 : ∀ n ∈ Nset, (|b x n| / (n : ℝ) ^ (1 / 2 : ℝ)) ^ 2 = |b x n| ^ 2 / (n : ℝ) := by
        intro n hn
        have hnpos : (0 : ℝ) < (n : ℝ) := by
          have := hNpos n hn; exact_mod_cast this
        rw [div_pow]
        have hden : ((n : ℝ) ^ (1 / 2 : ℝ)) ^ 2 = (n : ℝ) := by
          rw [← Real.rpow_natCast ((n : ℝ) ^ (1 / 2 : ℝ)) 2, ← Real.rpow_mul hnpos.le]
          norm_num
        rw [hden]
      rw [Finset.sum_congr rfl heq2]
      have hbound2 : ∀ n ∈ Nset, |b x n| ^ 2 / (n : ℝ) ≤
          (((n.divisors.card : ℕ) : ℝ) ^ (2 * kB)) / (n : ℝ) := by
        intro n hn
        have hn1 : 1 ≤ n := by have := hNpos n hn; omega
        have hb1 : |b x n| ≤ ((n.divisors.card : ℕ) : ℝ) ^ kB := (hb x n).trans (hτ_le n hn1)
        have hsqb : |b x n| ^ 2 ≤ (((n.divisors.card : ℕ) : ℝ) ^ kB) ^ 2 :=
          pow_le_pow_left₀ (abs_nonneg _) hb1 2
        have he : (((n.divisors.card : ℕ) : ℝ) ^ kB) ^ 2 = (((n.divisors.card : ℕ) : ℝ) ^ (2 * kB)) := by
          rw [← pow_mul]; congr 1; ring
        rw [← he]
        exact div_le_div_of_nonneg_right hsqb (Nat.cast_nonneg n)
      calc (∑ n ∈ Nset, |b x n| ^ 2 / (n : ℝ))
          ≤ ∑ n ∈ Nset, (((n.divisors.card : ℕ) : ℝ) ^ (2 * kB)) / (n : ℝ) :=
            Finset.sum_le_sum hbound2
        _ ≤ ∑ n ∈ Finset.Icc 1 ⌊2 * N⌋₊, (((n.divisors.card : ℕ) : ℝ) ^ (2 * kB)) / (n : ℝ) :=
            Finset.sum_le_sum_of_subset_of_nonneg hNsub (fun _ _ _ => by positivity)
        _ = LeanLab.BHP1997.EnergyLogC165.harmonicDivisorMoment (2 * kB) ⌊2 * N⌋₊ := by
            simp [LeanLab.BHP1997.EnergyLogC165.harmonicDivisorMoment]
        _ ≤ (1 + Real.log (⌊2 * N⌋₊ : ℝ)) ^ (2 ^ (2 * kB)) :=
            LeanLab.BHP1997.EnergyLogC165.harmonicDivisorMoment_le (2 * kB) ⌊2 * N⌋₊
        _ ≤ Bbase ^ K := by
            have h1 : (1 + Real.log (⌊2 * N⌋₊ : ℝ)) ^ (2 ^ (2 * kB)) ≤ Bbase ^ (2 ^ (2 * kB)) :=
              pow_le_pow_left₀ hlogN0 hlogN _
            have h2 : 2 ^ (2 * kB) ≤ K := by
              dsimp only [K]
              have h3 : 2 ^ (2 * kB) ≤ 2 ^ (2 * kB + 4) :=
                Nat.pow_le_pow_right (by norm_num) (by omega)
              omega
            exact h1.trans (pow_le_pow_right₀ hBbase1 h2)
    have hcard : (Nset.card : ℝ) ≤ 2 * N + 1 := by
      have hcard_le : Nset.card ≤ ⌊2 * N⌋₊ := by
        calc Nset.card ≤ (Finset.Icc 1 ⌊2 * N⌋₊).card := Finset.card_le_card hNsub
          _ = ⌊2 * N⌋₊ := by simp
      have hfloor : ((⌊2 * N⌋₊ : ℕ) : ℝ) ≤ 2 * N := Nat.floor_le (by positivity)
      have : (Nset.card : ℝ) ≤ ((⌊2 * N⌋₊ : ℕ) : ℝ) := by exact_mod_cast hcard_le
      linarith
    have hsqle : (∑ n ∈ Nset, |b x n| / (n : ℝ) ^ (1 / 2 : ℝ)) ^ 2 ≤ (2 * N + 1) * Bbase ^ K := by
      refine hcs.trans ?_
      have hsum0 : 0 ≤ ∑ n ∈ Nset, (|b x n| / (n : ℝ) ^ (1 / 2 : ℝ)) ^ 2 :=
        Finset.sum_nonneg (fun n hn => by positivity)
      have hBK : 0 ≤ Bbase ^ K := by positivity
      exact mul_le_mul hcard hsqsum hsum0 (by positivity)
    have hNsum0 : 0 ≤ ∑ n ∈ Nset, |b x n| / (n : ℝ) ^ (1 / 2 : ℝ) :=
      Finset.sum_nonneg (fun n hn => by positivity)
    have hsqrt : ∑ n ∈ Nset, |b x n| / (n : ℝ) ^ (1 / 2 : ℝ) ≤
        ((2 * N + 1) * Bbase ^ K) ^ (1 / 2 : ℝ) := by
      calc ∑ n ∈ Nset, |b x n| / (n : ℝ) ^ (1 / 2 : ℝ)
          = Real.sqrt ((∑ n ∈ Nset, |b x n| / (n : ℝ) ^ (1 / 2 : ℝ)) ^ 2) := by
            rw [Real.sqrt_sq hNsum0]
        _ ≤ Real.sqrt ((2 * N + 1) * Bbase ^ K) := Real.sqrt_le_sqrt hsqle
        _ = ((2 * N + 1) * Bbase ^ K) ^ (1 / 2 : ℝ) := (Real.sqrt_eq_rpow _)
    have hsplit : ((2 * N + 1) * Bbase ^ K) ^ (1 / 2 : ℝ) =
        (2 * N + 1) ^ (1 / 2 : ℝ) * (Bbase ^ K) ^ (1 / 2 : ℝ) := by
      rw [Real.mul_rpow (by positivity) (by positivity)]
    have hBhalf : (Bbase ^ K) ^ (1 / 2 : ℝ) ≤ Bbase ^ K := by
      have h1 : (1 : ℝ) ≤ Bbase ^ K := one_le_pow₀ hBbase1
      calc (Bbase ^ K) ^ (1 / 2 : ℝ) ≤ (Bbase ^ K) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le h1 (by norm_num)
        _ = Bbase ^ K := Real.rpow_one _
    calc ‖Nfun (Thm4.half τ)‖ ≤ ∑ n ∈ Nset, |b x n| / (n : ℝ) ^ (1 / 2 : ℝ) := hsum_le
      _ ≤ ((2 * N + 1) * Bbase ^ K) ^ (1 / 2 : ℝ) := hsqrt
      _ = (2 * N + 1) ^ (1 / 2 : ℝ) * (Bbase ^ K) ^ (1 / 2 : ℝ) := hsplit
      _ ≤ (2 * N + 1) ^ (1 / 2 : ℝ) * Bbase ^ K :=
            mul_le_mul_of_nonneg_left hBhalf (Real.rpow_nonneg (by positivity) _)
      _ = Bbase ^ K * (2 * N + 1) ^ (1 / 2 : ℝ) := by ring

  have hx0 : 0 < x := by linarith
  have hx1 : 1 < x := by linarith
  let Qf : ℝ → ℂ := fun t => LeanLab.BHP1997.Decomp530a.poleResidue χ * W (1 - Thm4.half t) *
    (x : ℂ) ^ (1 - Thm4.half t) * Pfun 1
  let Gv : ℝ → ℝ → ℂ := fun t v => W ((v : ℂ) * I) * (x : ℂ) ^ ((v : ℂ) * I) *
    χ.LFunction (Thm4.half t + (v : ℂ) * I) * Pfun (Thm4.half t + (v : ℂ) * I)
  have hSrep : ∀ t : ℝ, lo ≤ t → t ≤ hi →
      (∑ k ∈ Finset.Ioc ⌊x / 2⌋₊ ⌊2 * x⌋₊,
          (section4Block ε m n a b x k : ℂ) * χ (k : ZMod q) / (k : ℂ) ^ Thm4.half t)
      = Qf t + (1 / (2 * Real.pi) : ℂ) * ∫ v : ℝ, Gv t v := by
    intro t ht0 ht1
    have hhalf : (Thm4.half t).re = 1 / 2 := by unfold Thm4.half; simp
    have h := block_sum_representation hx1 ε m n a b q χ (Thm4.half t) hhalf
    have hL : (∑ k ∈ Finset.Ioc ⌊x / 2⌋₊ ⌊2 * x⌋₊,
          (section4Block ε m n a b x k : ℂ) * χ (k : ZMod q) * (k : ℂ) ^ (-(Thm4.half t)))
        = ∑ k ∈ Finset.Ioc ⌊x / 2⌋₊ ⌊2 * x⌋₊,
          (section4Block ε m n a b x k : ℂ) * χ (k : ZMod q) / (k : ℂ) ^ Thm4.half t := by
      apply Finset.sum_congr rfl
      intro k hk
      rw [div_eq_mul_inv, Complex.cpow_neg]
    rw [← hL, h]
  have hPole : (∫ t in lo..hi, ‖Qf t‖) ≤ C0 * x ^ (1 / 2 : ℝ) * L ^ (-A) / 2 := by
    have hhalf_cont : Continuous (fun t : ℝ => Thm4.half t) := by
      unfold Thm4.half
      exact continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
    have hWcont : Continuous (fun t : ℝ => W (1 - Thm4.half t)) := by
      have hcont_inner : Continuous (fun t : ℝ => 1 - Thm4.half t) := continuous_const.sub hhalf_cont
      have h := Continuous.comp' (g := fun u : ℂ => mellin (fun y : ℝ => (taper 1 y : ℂ)) u)
        (f := fun t : ℝ => 1 - Thm4.half t)
        taper1_mellin_differentiable.continuous hcont_inner
      exact h
    have hXcont : Continuous (fun t : ℝ => (x : ℂ) ^ (1 - Thm4.half t)) := by
      refine Continuous.const_cpow (continuous_const.sub hhalf_cont) (Or.inl ?_)
      exact Complex.ofReal_ne_zero.mpr hx0.ne'
    have hQcont : Continuous (fun t : ℝ => ‖Qf t‖) := by
      apply Continuous.norm
      simp only [Qf]
      exact (((continuous_const.mul hWcont).mul hXcont).mul continuous_const)
    have hpoint : ∀ t ∈ Set.Icc lo hi, ‖Qf t‖ ≤
        x ^ (1 / 2 : ℝ) * Bbase ^ (2 * e + 1) * (CW / (1 + t ^ 2)) := by
      intro t ht
      have ht1 : 1 ≤ t := le_trans hlo1 ht.1
      have htpos : 0 < t := by linarith
      have hWt : ‖W (1 - Thm4.half t)‖ ≤ CW / (1 + t ^ 2) := by
        have hre0 : 0 ≤ (1 - Thm4.half t).re := by simp [Thm4.half]; norm_num
        have hre1 : (1 - Thm4.half t).re ≤ 1 := by simp [Thm4.half]
        have hb := hCW (1 - Thm4.half t) hre0 hre1
        have him : (1 - Thm4.half t).im = -t := by simp [Thm4.half]
        rw [him, sq_abs] at hb
        simpa using hb
      have hxnorm : ‖(x : ℂ) ^ (1 - Thm4.half t)‖ = x ^ (1 / 2 : ℝ) := by
        rw [Complex.norm_cpow_eq_rpow_re_of_pos hx0]
        congr 1
        simp [Thm4.half]
        norm_num
      have hpole := LeanLab.BHP1997.Decomp530a.poleResidue_norm_le χ
      calc ‖Qf t‖ = ‖LeanLab.BHP1997.Decomp530a.poleResidue χ‖ * ‖W (1 - Thm4.half t)‖ *
            ‖(x : ℂ) ^ (1 - Thm4.half t)‖ * ‖Pfun 1‖ := by simp only [Qf, norm_mul]
        _ ≤ 1 * (CW / (1 + t ^ 2)) * x ^ (1 / 2 : ℝ) * Bbase ^ (2 * e + 1) := by
            rw [hxnorm]
            gcongr
        _ = x ^ (1 / 2 : ℝ) * Bbase ^ (2 * e + 1) * (CW / (1 + t ^ 2)) := by ring
    have hInt1 : (∫ t in lo..hi, ‖Qf t‖) ≤
        x ^ (1 / 2 : ℝ) * Bbase ^ (2 * e + 1) * (∫ t in lo..hi, CW / (1 + t ^ 2)) := by
      have hden : Continuous (fun t : ℝ => (1 + t ^ 2 : ℝ)) := by fun_prop
      have hc1 : Continuous (fun t : ℝ => CW / (1 + t ^ 2)) :=
        continuous_const.div hden (fun t => by positivity)
      have h2cont : Continuous (fun t : ℝ => x ^ (1 / 2 : ℝ) * Bbase ^ (2 * e + 1) * (CW / (1 + t ^ 2))) :=
        continuous_const.mul hc1
      calc (∫ t in lo..hi, ‖Qf t‖)
          ≤ ∫ t in lo..hi, x ^ (1 / 2 : ℝ) * Bbase ^ (2 * e + 1) * (CW / (1 + t ^ 2)) :=
            intervalIntegral.integral_mono_on horder (hQcont.intervalIntegrable lo hi)
              (h2cont.intervalIntegrable lo hi) hpoint
        _ = x ^ (1 / 2 : ℝ) * Bbase ^ (2 * e + 1) * (∫ t in lo..hi, CW / (1 + t ^ 2)) := by
            rw [intervalIntegral.integral_const_mul]
    have hInt2 : (∫ t in lo..hi, CW / (1 + t ^ 2)) ≤ CW * (1 / lo) := by
      have h1 : (∫ t in lo..hi, CW / (1 + t ^ 2)) = CW * ∫ t in lo..hi, (1 : ℝ) / (1 + t ^ 2) := by
        rw [← intervalIntegral.integral_const_mul]
        congr 1
        funext t
        ring
      have hbound : ∀ t ∈ Set.Icc lo hi, (1 : ℝ) / (1 + t ^ 2) ≤ 1 / t ^ 2 := by
        intro t ht
        have ht1 : 1 ≤ t := le_trans hlo1 ht.1
        have htpos : 0 < t := by linarith
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith
      have hden : Continuous (fun t : ℝ => (1 + t ^ 2 : ℝ)) := by fun_prop
      have hc1 : Continuous (fun t : ℝ => (1 : ℝ) / (1 + t ^ 2)) :=
        continuous_const.div hden (fun t => by positivity)
      have hc2 : ContinuousOn (fun t : ℝ => (1 : ℝ) / t ^ 2) (Set.uIcc lo hi) := by
        rw [Set.uIcc_of_le horder]
        apply ContinuousOn.div continuousOn_const (by fun_prop)
        intro t ht
        have htpos : 0 < t := by linarith [hlo1, ht.1]
        exact pow_ne_zero 2 htpos.ne'
      have hstep : (∫ t in lo..hi, (1 : ℝ) / (1 + t ^ 2)) ≤
          ∫ t in lo..hi, (1 : ℝ) / t ^ 2 :=
        intervalIntegral.integral_mono_on horder (hc1.intervalIntegrable lo hi)
          hc2.intervalIntegrable hbound
      have hFTC : (∫ t in lo..hi, (1 : ℝ) / t ^ 2) = 1 / lo - 1 / hi := by
        have hderiv : ∀ t ∈ Set.uIcc lo hi, HasDerivAt (fun s : ℝ => -(1 / s)) ((1 : ℝ) / t ^ 2) t := by
          intro t ht
          rw [Set.uIcc_of_le horder] at ht
          have htpos : 0 < t := by linarith [hlo1, ht.1]
          have h := (hasDerivAt_inv htpos.ne').neg
          convert h using 1
          · funext s
            simp [one_div]
          · field_simp [htpos.ne']
        have hint_f : IntervalIntegrable (fun t : ℝ => (1 : ℝ) / t ^ 2) volume lo hi := by
          apply ContinuousOn.intervalIntegrable
          rw [Set.uIcc_of_le horder]
          apply ContinuousOn.div continuousOn_const (by fun_prop)
          intro t ht
          have htpos : 0 < t := by linarith [hlo1, ht.1]
          exact pow_ne_zero 2 htpos.ne'
        have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint_f
        exact h.trans (by ring)
      have hle : (1 : ℝ) / lo - 1 / hi ≤ 1 / lo := by
        have : 0 ≤ 1 / hi := by positivity
        linarith
      calc (∫ t in lo..hi, CW / (1 + t ^ 2))
          = CW * ∫ t in lo..hi, (1 : ℝ) / (1 + t ^ 2) := h1
        _ ≤ CW * (∫ t in lo..hi, (1 : ℝ) / t ^ 2) :=
            mul_le_mul_of_nonneg_left hstep hCW0
        _ = CW * (1 / lo - 1 / hi) := by rw [hFTC]
        _ ≤ CW * (1 / lo) := mul_le_mul_of_nonneg_left hle hCW0
    have h2e1K : 2 * e + 1 ≤ K := by
      dsimp only [e, K]
      have h1 : 2 ^ kB ≤ 2 ^ (2 * kB + 4) :=
        Nat.pow_le_pow_right (by norm_num) (by omega)
      have h2 : 2 * 2 ^ kB ≤ 2 ^ (2 * kB + 4) := by
        have h2' : 2 * 2 ^ kB = 2 ^ (kB + 1) := by rw [pow_succ]; ring
        rw [h2']
        exact Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    have hBexp : Bbase ^ (2 * e + 1) = (10 : ℝ) ^ (2 * e + 1) * (1 + L) ^ (2 * e + 1) := by
      dsimp only [Bbase]
      rw [mul_pow]
    have h10 : (10 : ℝ) ^ (2 * e + 1) ≤ (1000 : ℝ) ^ K := by
      have h1 : (10 : ℝ) ^ (2 * e + 1) ≤ (10 : ℝ) ^ K :=
        pow_le_pow_right₀ (by norm_num) h2e1K
      have h2 : (10 : ℝ) ^ K ≤ (1000 : ℝ) ^ K :=
        pow_le_pow_left₀ (by norm_num) (by norm_num) K
      exact h1.trans h2
    have hCLle : CW ≤ (1 + CW + CD + C4 + CL) ^ 4 := by
      have hCD0' : 0 ≤ CD := hCD0
      have h1 : (1 : ℝ) ≤ 1 + CW + CD + C4 + CL := by linarith [hCW0, hCD0, hC40, hCLpos.le]
      have h2 : CW ≤ 1 + CW + CD + C4 + CL := by linarith [hCD0, hC40, hCLpos.le]
      have h3 := pow_le_pow_right₀ h1 (show 1 ≤ 4 by norm_num)
      have h4 : (1 + CW + CD + C4 + CL) ≤ (1 + CW + CD + C4 + CL) ^ 4 := by
        simpa using h3
      exact h2.trans h4
    have h1L : (1 + L) ^ (2 * e + 1 : ℝ) / lo ≤ L ^ (-A) := by
      have hbase1 : (1 : ℝ) ≤ 1 + L := by linarith
      have hexp1 : (2 * e + 1 : ℝ) ≤ (K + A + 5 : ℝ) := by
        have : (2 * e + 1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast h2e1K
        linarith [hA]
      have hle1 : (1 + L) ^ (2 * e + 1 : ℝ) ≤ (1 + L) ^ (K + A + 5 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hbase1 hexp1
      have hposK : 0 < (1 + L) ^ (K + A + 5 : ℝ) := Real.rpow_pos_of_pos (by linarith) _
      have hdiv1 : (1 + L) ^ (2 * e + 1 : ℝ) / lo ≤
          (1 + L) ^ (2 * e + 1 : ℝ) / (1 + L) ^ (K + A + 5 : ℝ) :=
        div_le_div_of_nonneg_left (by positivity) hposK hxlo
      have hsub : (1 + L) ^ (2 * e + 1 : ℝ) / (1 + L) ^ (K + A + 5 : ℝ) =
          (1 + L) ^ ((2 * e + 1 : ℝ) - (K + A + 5 : ℝ)) := by
        rw [← Real.rpow_sub (by linarith : (0 : ℝ) < 1 + L)]
      have hexp2 : (2 * e + 1 : ℝ) - (K + A + 5 : ℝ) ≤ -(A + 5) := by
        have : (2 * e + 1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast h2e1K
        linarith
      have hle2 : (1 + L) ^ ((2 * e + 1 : ℝ) - (K + A + 5 : ℝ)) ≤ (1 + L) ^ (-(A + 5) : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hbase1 hexp2
      have hle3 : (1 + L) ^ (-(A + 5) : ℝ) ≤ L ^ (-A) := by
        have hL1 : (1 : ℝ) ≤ L := by linarith
        have h1 : (1 + L) ^ (-(A + 5) : ℝ) ≤ L ^ (-(A + 5) : ℝ) :=
          Real.rpow_le_rpow_of_nonpos (by linarith : (0 : ℝ) < L) (by linarith) (by linarith)
        have h2 : L ^ (-(A + 5) : ℝ) ≤ L ^ (-A) :=
          Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
        exact h1.trans h2
      exact (hdiv1.trans (le_of_eq hsub)).trans (hle2.trans hle3)
    have hfinal : Bbase ^ (2 * e + 1) * CW / lo ≤ C0 * L ^ (-A) / 2 := by
      have hBbase_eq : Bbase = 10 * (1 + L) := rfl
      have hnat : (1 + L) ^ (2 * e + 1) = (1 + L) ^ (2 * (e : ℝ) + 1) := by
        rw [← Real.rpow_natCast (1 + L) (2 * e + 1)]
        congr 1
        push_cast
        ring
      rw [hBbase_eq, mul_pow, hnat]
      have hrearr : (10 ^ (2 * e + 1) * (1 + L) ^ (2 * (e : ℝ) + 1)) * CW / lo =
          (10 ^ (2 * e + 1) * CW) * ((1 + L) ^ (2 * (e : ℝ) + 1) / lo) := by
        rw [div_eq_mul_inv, div_eq_mul_inv]
        ring
      rw [hrearr]
      have hnum : (10 : ℝ) ^ (2 * e + 1) * CW ≤
          (1000 : ℝ) ^ K * (1 + CW + CD + C4 + CL) ^ 4 :=
        mul_le_mul h10 hCLle (by positivity) (by positivity)
      have h2 : ((10 : ℝ) ^ (2 * e + 1) * CW) * ((1 + L) ^ (2 * (e : ℝ) + 1) / lo) ≤
          ((1000 : ℝ) ^ K * (1 + CW + CD + C4 + CL) ^ 4) * L ^ (-A) :=
        mul_le_mul hnum h1L (by positivity) (by positivity)
      have hpi4 : (2 : ℝ) ≤ (1 + Real.pi) ^ 4 := by
        have h2' : (2 : ℝ) ≤ (1 + 1) ^ 4 := by norm_num
        have hle : (1 + 1 : ℝ) ≤ 1 + Real.pi := by linarith [Real.pi_gt_three]
        exact le_trans h2' (pow_le_pow_left₀ (by norm_num) hle 4)
      have hA0 : 0 ≤ (1000 : ℝ) ^ K * (1 + CW + CD + C4 + CL) ^ 4 := by
        have h1 : (0 : ℝ) ≤ 1 + CW + CD + C4 + CL := by linarith [hCW0, hCD0, hC40, hCLpos.le]
        positivity
      have hLA0 : 0 ≤ L ^ (-A) := Real.rpow_nonneg (by linarith) _
      have h3 : ((1000 : ℝ) ^ K * (1 + CW + CD + C4 + CL) ^ 4) * L ^ (-A) ≤
          C0 * L ^ (-A) / 2 := by
        dsimp only [C0]
        have hmul : ((1000 : ℝ) ^ K * (1 + CW + CD + C4 + CL) ^ 4) ≤
            ((1000 : ℝ) ^ K * (1 + CW + CD + C4 + CL) ^ 4 * (1 + Real.pi) ^ 4) / 2 := by
          have h := mul_le_mul_of_nonneg_left hpi4 hA0
          linarith
        calc ((1000 : ℝ) ^ K * (1 + CW + CD + C4 + CL) ^ 4) * L ^ (-A)
            ≤ (((1000 : ℝ) ^ K * (1 + CW + CD + C4 + CL) ^ 4 * (1 + Real.pi) ^ 4) / 2) * L ^ (-A) :=
              mul_le_mul_of_nonneg_right hmul hLA0
          _ = ((1000 : ℝ) ^ K * (1 + CW + CD + C4 + CL) ^ 4 * (1 + Real.pi) ^ 4) * L ^ (-A) / 2 := by
              rw [div_mul_eq_mul_div]
      exact h2.trans h3

    calc (∫ t in lo..hi, ‖Qf t‖)
        ≤ x ^ (1 / 2 : ℝ) * Bbase ^ (2 * e + 1) * (∫ t in lo..hi, CW / (1 + t ^ 2)) := hInt1
      _ ≤ x ^ (1 / 2 : ℝ) * Bbase ^ (2 * e + 1) * (CW * (1 / lo)) :=
          mul_le_mul_of_nonneg_left hInt2 (by positivity)
      _ = x ^ (1 / 2 : ℝ) * (Bbase ^ (2 * e + 1) * CW / lo) := by ring
      _ ≤ x ^ (1 / 2 : ℝ) * (C0 * L ^ (-A) / 2) :=
          mul_le_mul_of_nonneg_left hfinal (by positivity)
      _ = C0 * x ^ (1 / 2 : ℝ) * L ^ (-A) / 2 := by ring

  let Ifun : ℝ → ℝ := fun T => ∫ τ in (-T)..T,
    ‖Pfun (Thm4.half τ)‖ * ‖χ.LFunction (Thm4.half τ)‖
  have hhalf_cont : Continuous (fun t : ℝ => Thm4.half t) := by
    unfold Thm4.half
    exact continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
  have hMfun_cont : Continuous (fun τ : ℝ => Mfun (Thm4.half τ)) := by
    simp only [Mfun]
    apply continuous_finset_sum; intro m hm
    apply continuous_finset_sum; intro d hd
    refine Continuous.mul continuous_const ?_
    refine Continuous.const_cpow (hhalf_cont.neg) ?_
    exact Or.inl (by
      have hmdpos : 0 < m * d := Nat.mul_pos (hMpos m hm) (hDpos d hd)
      exact_mod_cast (Nat.pos_iff_ne_zero.mp hmdpos))
  have hNfun_cont : Continuous (fun τ : ℝ => Nfun (Thm4.half τ)) := by
    simp only [Nfun]
    apply continuous_finset_sum; intro n hn
    refine Continuous.mul continuous_const ?_
    refine Continuous.const_cpow (hhalf_cont.neg) ?_
    exact Or.inl (by
      have hnpos : 0 < n := hNpos n hn
      exact_mod_cast (Nat.pos_iff_ne_zero.mp hnpos))
  have hLfun_cont : Continuous (fun τ : ℝ => χ.LFunction (Thm4.half τ)) := by
    apply continuous_iff_continuousAt.mpr
    intro τ
    have hne : Thm4.half τ ≠ 1 := by
      intro h
      have hre := congrArg Complex.re h
      unfold Thm4.half at hre
      simp at hre
    have hd : DifferentiableAt ℂ (DirichletCharacter.LFunction χ) (Thm4.half τ) :=
      DirichletCharacter.differentiableAt_LFunction χ (Thm4.half τ) (Or.inl hne)
    exact hd.continuousAt.comp (hhalf_cont.continuousAt)
  have hI_main : ∀ T : ℝ, 1 ≤ T → T ≤ 2 * hi →
      Ifun T ≤ 4 * (2 * Real.pi ^ 3) ^ (3 / 4 : ℝ) * C4 ^ (1 / 4 : ℝ) *
        (q : ℝ) ^ (1 / 4 : ℝ) * Bbase ^ (2 * K) * L ^ (B4 / 4) * x ^ (1 / 2 - ε / 8) := by
    intro T hT1 hT2
    have hT0 : 0 ≤ T := by linarith
    have hTx : T ≤ x := le_trans hT2 (by linarith [hhi_xhalf])
    have hab : (-T) ≤ T := by linarith
    have hf : Continuous (fun τ : ℝ => ‖Mfun (Thm4.half τ)‖) := hMfun_cont.norm
    have hg : Continuous (fun τ : ℝ => ‖Nfun (Thm4.half τ)‖) := hNfun_cont.norm
    have hh : Continuous (fun τ : ℝ => ‖χ.LFunction (Thm4.half τ)‖) := hLfun_cont.norm
    have hf0 : ∀ τ, 0 ≤ ‖Mfun (Thm4.half τ)‖ := fun τ => norm_nonneg _
    have hg0 : ∀ τ, 0 ≤ ‖Nfun (Thm4.half τ)‖ := fun τ => norm_nonneg _
    have hh0 : ∀ τ, 0 ≤ ‖χ.LFunction (Thm4.half τ)‖ := fun τ => norm_nonneg _
    have hstep1 : Ifun T ≤ (∫ τ in (-T)..T, ‖Mfun (Thm4.half τ)‖ ^ 2) ^ (1 / 2 : ℝ) *
        (∫ τ in (-T)..T, ‖Nfun (Thm4.half τ)‖ ^ 4) ^ (1 / 4 : ℝ) *
        (∫ τ in (-T)..T, ‖χ.LFunction (Thm4.half τ)‖ ^ 4) ^ (1 / 4 : ℝ) := by
      have heq : ∀ τ : ℝ, ‖Pfun (Thm4.half τ)‖ * ‖χ.LFunction (Thm4.half τ)‖ =
          ‖Mfun (Thm4.half τ)‖ * ‖Nfun (Thm4.half τ)‖ * ‖χ.LFunction (Thm4.half τ)‖ := by
        intro τ
        rw [hfac (Thm4.half τ), norm_mul]
      have h1 : Ifun T = ∫ τ in (-T)..T,
          ‖Mfun (Thm4.half τ)‖ * ‖Nfun (Thm4.half τ)‖ * ‖χ.LFunction (Thm4.half τ)‖ := by
        simp only [Ifun]
        apply intervalIntegral.integral_congr
        intro τ hτ
        exact heq τ
      rw [h1]
      exact interval_244_le hab hf hg hh hf0 hg0 hh0
    have hM := hML2 T hT1
    have hN := hNL4 T hT1
    have hL := hL4 T hT1 hTx
    have hMG_eq : 2 * M * G = 2 * x ^ (m + ε / 12) := by
      dsimp only [M, G]
      rw [mul_assoc, ← Real.rpow_add hx0 m (ε / 12)]
    have hN2_eq : 4 * N ^ 2 = 4 * x ^ (2 * n) := by
      dsimp only [N]
      have h2 : (x ^ n) ^ 2 = x ^ (2 * n) := by
        rw [sq, ← Real.rpow_add hx0 n n]
        congr 1
        ring
      rw [h2]
    have hA := Real.rpow_le_rpow (intervalIntegral.integral_nonneg (by linarith) (fun τ _ => sq_nonneg _)) hM (by norm_num : (0 : ℝ) ≤ 1 / 2)
    have hB := Real.rpow_le_rpow (intervalIntegral.integral_nonneg (by linarith) (fun τ _ => by positivity)) hN (by norm_num : (0 : ℝ) ≤ 1 / 4)
    have hC := Real.rpow_le_rpow (intervalIntegral.integral_nonneg (by linarith) (fun τ _ => by positivity)) hL (by norm_num : (0 : ℝ) ≤ 1 / 4)
    have hprod_le : Ifun T ≤
        (2 * Real.pi ^ 3 * (T + 2 * M * G) * Bbase ^ K) ^ (1 / 2 : ℝ) *
        (2 * Real.pi ^ 3 * (T + 4 * N ^ 2) * Bbase ^ K) ^ (1 / 4 : ℝ) *
        (C4 * (q : ℝ) * T * (Real.log x) ^ B4) ^ (1 / 4 : ℝ) := by
      refine hstep1.trans ?_
      have hI1 : 0 ≤ (∫ τ in (-T)..T, ‖Mfun (Thm4.half τ)‖ ^ 2) ^ (1 / 2 : ℝ) :=
        Real.rpow_nonneg (intervalIntegral.integral_nonneg (by linarith) (fun τ _ => sq_nonneg _)) _
      have hI2 : 0 ≤ (∫ τ in (-T)..T, ‖Nfun (Thm4.half τ)‖ ^ 4) ^ (1 / 4 : ℝ) :=
        Real.rpow_nonneg (intervalIntegral.integral_nonneg (by linarith) (fun τ _ => by positivity)) _
      have hI3 : 0 ≤ (∫ τ in (-T)..T, ‖χ.LFunction (Thm4.half τ)‖ ^ 4) ^ (1 / 4 : ℝ) :=
        Real.rpow_nonneg (intervalIntegral.integral_nonneg (by linarith) (fun τ _ => by positivity)) _
      have hA' : 0 ≤ (2 * Real.pi ^ 3 * (T + 2 * M * G) * Bbase ^ K) ^ (1 / 2 : ℝ) :=
        Real.rpow_nonneg (by positivity) _
      have hB' : 0 ≤ (2 * Real.pi ^ 3 * (T + 4 * N ^ 2) * Bbase ^ K) ^ (1 / 4 : ℝ) :=
        Real.rpow_nonneg (by positivity) _
      exact mul_le_mul (mul_le_mul hA hB hI2 hA') hC hI3 (mul_nonneg hA' hB')
    have hBhalf : (Bbase ^ K) ^ (1 / 2 : ℝ) ≤ Bbase ^ K := by
      have h1 : (1 : ℝ) ≤ Bbase ^ K := one_le_pow₀ hBbase1
      calc (Bbase ^ K) ^ (1 / 2 : ℝ) ≤ (Bbase ^ K) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le h1 (by norm_num)
        _ = Bbase ^ K := Real.rpow_one _
    have hBq : (Bbase ^ K) ^ (1 / 4 : ℝ) ≤ Bbase ^ K := by
      have h1 : (1 : ℝ) ≤ Bbase ^ K := one_le_pow₀ hBbase1
      calc (Bbase ^ K) ^ (1 / 4 : ℝ) ≤ (Bbase ^ K) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le h1 (by norm_num)
        _ = Bbase ^ K := Real.rpow_one _
    have hsplit1 : (2 * Real.pi ^ 3 * (T + 2 * M * G) * Bbase ^ K) ^ (1 / 2 : ℝ) =
        (2 * Real.pi ^ 3) ^ (1 / 2 : ℝ) * (T + 2 * M * G) ^ (1 / 2 : ℝ) * (Bbase ^ K) ^ (1 / 2 : ℝ) := by
      rw [show 2 * Real.pi ^ 3 * (T + 2 * M * G) * Bbase ^ K =
          (2 * Real.pi ^ 3) * (T + 2 * M * G) * Bbase ^ K by ring]
      rw [Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow (by positivity) (by positivity)]
    have hsplit2 : (2 * Real.pi ^ 3 * (T + 4 * N ^ 2) * Bbase ^ K) ^ (1 / 4 : ℝ) =
        (2 * Real.pi ^ 3) ^ (1 / 4 : ℝ) * (T + 4 * N ^ 2) ^ (1 / 4 : ℝ) * (Bbase ^ K) ^ (1 / 4 : ℝ) := by
      rw [show 2 * Real.pi ^ 3 * (T + 4 * N ^ 2) * Bbase ^ K =
          (2 * Real.pi ^ 3) * (T + 4 * N ^ 2) * Bbase ^ K by ring]
      rw [Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow (by positivity) (by positivity)]
    have hsplit3 : (C4 * (q : ℝ) * T * (Real.log x) ^ B4) ^ (1 / 4 : ℝ) =
        C4 ^ (1 / 4 : ℝ) * (q : ℝ) ^ (1 / 4 : ℝ) * T ^ (1 / 4 : ℝ) *
          ((Real.log x) ^ B4) ^ (1 / 4 : ℝ) := by
      rw [show C4 * (q : ℝ) * T * (Real.log x) ^ B4 =
          C4 * (q : ℝ) * T * ((Real.log x) ^ B4) by ring]
      rw [Real.mul_rpow (by positivity) (by positivity),
        Real.mul_rpow (by positivity) (by positivity),
        Real.mul_rpow (by positivity) (by positivity)]
    have hLpow : ((Real.log x) ^ B4) ^ (1 / 4 : ℝ) = (Real.log x) ^ (B4 / 4) := by
      rw [← Real.rpow_mul (by linarith : (0 : ℝ) ≤ Real.log x)]
      congr 1
      ring
    have hexp := plan_exponent_bound x ε m n T (by linarith) hε hε20 hm hn hlg hT0 (by
      show T ≤ 2 * x ^ (0.45 - 2 * ε / 3)
      exact hT2)
    calc Ifun T
        ≤ (2 * Real.pi ^ 3 * (T + 2 * M * G) * Bbase ^ K) ^ (1 / 2 : ℝ) *
          (2 * Real.pi ^ 3 * (T + 4 * N ^ 2) * Bbase ^ K) ^ (1 / 4 : ℝ) *
          (C4 * (q : ℝ) * T * (Real.log x) ^ B4) ^ (1 / 4 : ℝ) := hprod_le
      _ = (2 * Real.pi ^ 3) ^ (1 / 2 : ℝ) * (T + 2 * M * G) ^ (1 / 2 : ℝ) * (Bbase ^ K) ^ (1 / 2 : ℝ) *
          ((2 * Real.pi ^ 3) ^ (1 / 4 : ℝ) * (T + 4 * N ^ 2) ^ (1 / 4 : ℝ) * (Bbase ^ K) ^ (1 / 4 : ℝ)) *
          (C4 ^ (1 / 4 : ℝ) * (q : ℝ) ^ (1 / 4 : ℝ) * T ^ (1 / 4 : ℝ) *
            (((Real.log x) ^ B4) ^ (1 / 4 : ℝ))) := by
          rw [hsplit1, hsplit2, hsplit3]
      _ ≤ (2 * Real.pi ^ 3) ^ (1 / 2 : ℝ) * (T + 2 * M * G) ^ (1 / 2 : ℝ) * Bbase ^ K *
          ((2 * Real.pi ^ 3) ^ (1 / 4 : ℝ) * (T + 4 * N ^ 2) ^ (1 / 4 : ℝ) * Bbase ^ K) *
          (C4 ^ (1 / 4 : ℝ) * (q : ℝ) ^ (1 / 4 : ℝ) * T ^ (1 / 4 : ℝ) *
            (Real.log x) ^ (B4 / 4)) := by
          rw [hLpow]
          gcongr
      _ = (2 * Real.pi ^ 3) ^ (3 / 4 : ℝ) * C4 ^ (1 / 4 : ℝ) * (q : ℝ) ^ (1 / 4 : ℝ) *
          Bbase ^ (2 * K) * (Real.log x) ^ (B4 / 4) *
          ((T + 2 * M * G) ^ (1 / 2 : ℝ) * (T + 4 * N ^ 2) ^ (1 / 4 : ℝ) * T ^ (1 / 4 : ℝ)) := by
          have hpos : (0 : ℝ) < 2 * Real.pi ^ 3 := by positivity
          have e1 : (2 * Real.pi ^ 3) ^ (1 / 2 : ℝ) * (2 * Real.pi ^ 3) ^ (1 / 4 : ℝ) =
              (2 * Real.pi ^ 3) ^ (3 / 4 : ℝ) := by
            rw [← Real.rpow_add hpos]
            congr 1
            norm_num
          have e2 : Bbase ^ K * Bbase ^ K = Bbase ^ (2 * K) := by
            rw [← pow_add]
            congr 1
            ring
          calc (2 * Real.pi ^ 3) ^ (1 / 2 : ℝ) * (T + 2 * M * G) ^ (1 / 2 : ℝ) * Bbase ^ K *
                ((2 * Real.pi ^ 3) ^ (1 / 4 : ℝ) * (T + 4 * N ^ 2) ^ (1 / 4 : ℝ) * Bbase ^ K) *
                (C4 ^ (1 / 4 : ℝ) * (q : ℝ) ^ (1 / 4 : ℝ) * T ^ (1 / 4 : ℝ) *
                  (Real.log x) ^ (B4 / 4))
              = ((2 * Real.pi ^ 3) ^ (1 / 2 : ℝ) * (2 * Real.pi ^ 3) ^ (1 / 4 : ℝ)) * C4 ^ (1 / 4 : ℝ) *
                (q : ℝ) ^ (1 / 4 : ℝ) * (Bbase ^ K * Bbase ^ K) * (Real.log x) ^ (B4 / 4) *
                ((T + 2 * M * G) ^ (1 / 2 : ℝ) * (T + 4 * N ^ 2) ^ (1 / 4 : ℝ) * T ^ (1 / 4 : ℝ)) := by ring
            _ = _ := by rw [e1, e2]
      _ ≤ (2 * Real.pi ^ 3) ^ (3 / 4 : ℝ) * C4 ^ (1 / 4 : ℝ) * (q : ℝ) ^ (1 / 4 : ℝ) *
          Bbase ^ (2 * K) * (Real.log x) ^ (B4 / 4) * (4 * x ^ (1 / 2 - ε / 8)) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          rw [hMG_eq, hN2_eq]
          exact hexp
      _ = 4 * (2 * Real.pi ^ 3) ^ (3 / 4 : ℝ) * C4 ^ (1 / 4 : ℝ) *
          (q : ℝ) ^ (1 / 4 : ℝ) * Bbase ^ (2 * K) * (Real.log x) ^ (B4 / 4) * x ^ (1 / 2 - ε / 8) := by
          ring
      _ = 4 * (2 * Real.pi ^ 3) ^ (3 / 4 : ℝ) * C4 ^ (1 / 4 : ℝ) *
          (q : ℝ) ^ (1 / 4 : ℝ) * Bbase ^ (2 * K) * L ^ (B4 / 4) * x ^ (1 / 2 - ε / 8) := by
          dsimp only [L]
  have hI_tail : ∀ T : ℝ, 1 ≤ T →
      Ifun T ≤ 2 * (2 * Real.pi ^ 3) ^ (1 / 2 : ℝ) * CL * Bbase ^ (2 * K) *
        (q : ℝ) ^ (1 / 2 : ℝ) * T * (T + 2 * M * G) ^ (1 / 2 : ℝ) *
        (2 * N + 1) ^ (1 / 2 : ℝ) := by
    intro T hT1
    have hT0 : 0 ≤ T := by linarith
    have hab : (-T) ≤ T := by linarith
    have hcontP : Continuous (fun τ : ℝ => ‖Pfun (Thm4.half τ)‖) := by
      have hraw : Continuous (fun τ : ℝ => Pfun (Thm4.half τ)) := by
        have h := hMfun_cont.mul hNfun_cont
        have heq : (fun τ : ℝ => Pfun (Thm4.half τ)) = fun τ : ℝ => Mfun (Thm4.half τ) * Nfun (Thm4.half τ) := by
          funext τ
          exact hfac (Thm4.half τ)
        rw [heq]
        exact h
      exact hraw.norm
    have hcontL : Continuous (fun τ : ℝ => ‖χ.LFunction (Thm4.half τ)‖) := hLfun_cont.norm
    have hstep1 : Ifun T ≤ (∫ τ in (-T)..T, ‖Pfun (Thm4.half τ)‖ ^ 2) ^ (1 / 2 : ℝ) *
        (∫ τ in (-T)..T, ‖χ.LFunction (Thm4.half τ)‖ ^ 2) ^ (1 / 2 : ℝ) := by
      have hcs := interval_cs hab hcontP hcontL (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
      have hcs2 : Ifun T ^ 2 ≤ (∫ τ in (-T)..T, ‖Pfun (Thm4.half τ)‖ ^ (2 : ℝ)) *
          (∫ τ in (-T)..T, ‖χ.LFunction (Thm4.half τ)‖ ^ (2 : ℝ)) := by
        simpa only [Ifun] using hcs
      have hP0 : 0 ≤ ∫ τ in (-T)..T, ‖Pfun (Thm4.half τ)‖ ^ 2 :=
        intervalIntegral.integral_nonneg hab (fun τ _ => sq_nonneg _)
      have hL0 : 0 ≤ ∫ τ in (-T)..T, ‖χ.LFunction (Thm4.half τ)‖ ^ 2 :=
        intervalIntegral.integral_nonneg hab (fun τ _ => sq_nonneg _)
      have hI0 : 0 ≤ Ifun T := by
        simp only [Ifun]
        exact intervalIntegral.integral_nonneg hab (fun τ _ => mul_nonneg (norm_nonneg _) (norm_nonneg _))
      have e1 : (∫ τ in (-T)..T, ‖Pfun (Thm4.half τ)‖ ^ (2 : ℝ)) =
          ∫ τ in (-T)..T, ‖Pfun (Thm4.half τ)‖ ^ 2 := by
        congr 1; funext τ; rw [Real.rpow_two]
      have e2 : (∫ τ in (-T)..T, ‖χ.LFunction (Thm4.half τ)‖ ^ (2 : ℝ)) =
          ∫ τ in (-T)..T, ‖χ.LFunction (Thm4.half τ)‖ ^ 2 := by
        congr 1; funext τ; rw [Real.rpow_two]
      rw [e1, e2] at hcs2
      have h1 := Real.sqrt_le_sqrt hcs2
      rw [Real.sqrt_sq hI0] at h1
      have e3 : Real.sqrt ((∫ τ in (-T)..T, ‖Pfun (Thm4.half τ)‖ ^ 2) *
            (∫ τ in (-T)..T, ‖χ.LFunction (Thm4.half τ)‖ ^ 2)) =
          (∫ τ in (-T)..T, ‖Pfun (Thm4.half τ)‖ ^ 2) ^ (1 / 2 : ℝ) *
            (∫ τ in (-T)..T, ‖χ.LFunction (Thm4.half τ)‖ ^ 2) ^ (1 / 2 : ℝ) := by
        rw [Real.sqrt_eq_rpow, Real.mul_rpow hP0 hL0]
      exact h1.trans_eq e3
    have hP2 : (∫ τ in (-T)..T, ‖Pfun (Thm4.half τ)‖ ^ 2) ≤
        2 * Real.pi ^ 3 * (T + 2 * M * G) * (2 * N + 1) * Bbase ^ (3 * K) := by
      have heq : ∀ τ : ℝ, ‖Pfun (Thm4.half τ)‖ ^ 2 =
          ‖Mfun (Thm4.half τ)‖ ^ 2 * ‖Nfun (Thm4.half τ)‖ ^ 2 := by
        intro τ
        rw [hfac (Thm4.half τ), norm_mul]
        ring
      have h1 : (∫ τ in (-T)..T, ‖Pfun (Thm4.half τ)‖ ^ 2) =
          ∫ τ in (-T)..T, ‖Mfun (Thm4.half τ)‖ ^ 2 * ‖Nfun (Thm4.half τ)‖ ^ 2 := by
        apply intervalIntegral.integral_congr
        intro τ hτ
        exact heq τ
      rw [h1]
      have hM := hML2 T hT1
      have hcont : Continuous (fun τ : ℝ => ‖Mfun (Thm4.half τ)‖ ^ 2 * ‖Nfun (Thm4.half τ)‖ ^ 2) :=
        (hMfun_cont.norm.pow 2).mul (hNfun_cont.norm.pow 2)
      have hpoint : ∀ τ ∈ Set.Icc (-T) T,
          ‖Mfun (Thm4.half τ)‖ ^ 2 * ‖Nfun (Thm4.half τ)‖ ^ 2 ≤
            (Bbase ^ K * (2 * N + 1) ^ (1 / 2 : ℝ)) ^ 2 * ‖Mfun (Thm4.half τ)‖ ^ 2 := by
        intro τ hτ
        have hsup := hN_sup τ
        have hsq : ‖Nfun (Thm4.half τ)‖ ^ 2 ≤ (Bbase ^ K * (2 * N + 1) ^ (1 / 2 : ℝ)) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hsup 2
        calc ‖Mfun (Thm4.half τ)‖ ^ 2 * ‖Nfun (Thm4.half τ)‖ ^ 2
            ≤ ‖Mfun (Thm4.half τ)‖ ^ 2 * (Bbase ^ K * (2 * N + 1) ^ (1 / 2 : ℝ)) ^ 2 :=
              mul_le_mul_of_nonneg_left hsq (sq_nonneg _)
          _ = (Bbase ^ K * (2 * N + 1) ^ (1 / 2 : ℝ)) ^ 2 * ‖Mfun (Thm4.half τ)‖ ^ 2 := by ring
      have hcont2 : Continuous (fun τ : ℝ => (Bbase ^ K * (2 * N + 1) ^ (1 / 2 : ℝ)) ^ 2 *
          ‖Mfun (Thm4.half τ)‖ ^ 2) := continuous_const.mul (hMfun_cont.norm.pow 2)
      have hint := intervalIntegral.integral_mono_on hab
        (hcont.intervalIntegrable (μ := volume) (-T) T)
        (hcont2.intervalIntegrable (μ := volume) (-T) T) hpoint
      have hint2 : (∫ τ in (-T)..T, (Bbase ^ K * (2 * N + 1) ^ (1 / 2 : ℝ)) ^ 2 *
          ‖Mfun (Thm4.half τ)‖ ^ 2) =
          (Bbase ^ K * (2 * N + 1) ^ (1 / 2 : ℝ)) ^ 2 *
            (∫ τ in (-T)..T, ‖Mfun (Thm4.half τ)‖ ^ 2) := by
        rw [intervalIntegral.integral_const_mul]
      rw [hint2] at hint
      have hsqsup : (Bbase ^ K * (2 * N + 1) ^ (1 / 2 : ℝ)) ^ 2 =
          Bbase ^ (2 * K) * (2 * N + 1) := by
        rw [mul_pow, ← pow_mul, show K * 2 = 2 * K from mul_comm K 2]
        congr 1
        rw [← Real.rpow_natCast ((2 * N + 1) ^ (1 / 2 : ℝ)) 2,
          ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ 2 * N + 1)]
        norm_num
      rw [hsqsup] at hint
      have hBK0 : 0 ≤ Bbase ^ (2 * K) := by positivity
      have h2N1 : 0 ≤ 2 * N + 1 := by positivity
      calc (∫ τ in (-T)..T, ‖Mfun (Thm4.half τ)‖ ^ 2 * ‖Nfun (Thm4.half τ)‖ ^ 2)
          ≤ Bbase ^ (2 * K) * (2 * N + 1) * (∫ τ in (-T)..T, ‖Mfun (Thm4.half τ)‖ ^ 2) := hint
        _ ≤ Bbase ^ (2 * K) * (2 * N + 1) * (2 * Real.pi ^ 3 * (T + 2 * M * G) * Bbase ^ K) :=
            mul_le_mul_of_nonneg_left hM (by positivity)
        _ = 2 * Real.pi ^ 3 * (T + 2 * M * G) * (2 * N + 1) * Bbase ^ (3 * K) := by
            rw [show 3 * K = 2 * K + K by ring, pow_add]
            ring
    have hL2 : (∫ τ in (-T)..T, ‖χ.LFunction (Thm4.half τ)‖ ^ 2) ≤
        4 * CL ^ 2 * (q : ℝ) * T ^ 2 := by
      have hpoint : ∀ τ ∈ Set.Icc (-T) T, ‖χ.LFunction (Thm4.half τ)‖ ^ 2 ≤
          (CL * ((q : ℝ) * (T + 1)) ^ (1 / 2 : ℝ)) ^ 2 := by
        intro τ hτ
        have hτabs : |τ| ≤ T := abs_le.mpr ⟨by linarith [hτ.1], hτ.2⟩
        have h1 := hCL q χ τ hq
        have hbase : (q : ℝ) * (|τ| + 1) ≤ (q : ℝ) * (T + 1) := by
          apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg q)
          linarith
        have h2 : CL * ((q : ℝ) * (|τ| + 1)) ^ (1 / 2 : ℝ) ≤
            CL * ((q : ℝ) * (T + 1)) ^ (1 / 2 : ℝ) := by
          apply mul_le_mul_of_nonneg_left _ hCLpos.le
          exact Real.rpow_le_rpow (by positivity) hbase (by norm_num)
        exact pow_le_pow_left₀ (norm_nonneg _) (h1.trans h2) 2
      have hcontL2 : Continuous (fun τ : ℝ => ‖χ.LFunction (Thm4.half τ)‖ ^ 2) :=
        hLfun_cont.norm.pow 2
      have hconst : Continuous (fun τ : ℝ => (CL * ((q : ℝ) * (T + 1)) ^ (1 / 2 : ℝ)) ^ 2) :=
        continuous_const
      have hint := intervalIntegral.integral_mono_on hab
        (hcontL2.intervalIntegrable (μ := volume) (-T) T)
        (hconst.intervalIntegrable (μ := volume) (-T) T) hpoint
      have hlen : (∫ τ in (-T)..T, (CL * ((q : ℝ) * (T + 1)) ^ (1 / 2 : ℝ)) ^ 2) =
          2 * T * (CL * ((q : ℝ) * (T + 1)) ^ (1 / 2 : ℝ)) ^ 2 := by
        rw [intervalIntegral.integral_const, smul_eq_mul]
        ring
      rw [hlen] at hint
      have hsq2 : (CL * ((q : ℝ) * (T + 1)) ^ (1 / 2 : ℝ)) ^ 2 =
          CL ^ 2 * ((q : ℝ) * (T + 1)) := by
        rw [mul_pow, ← Real.rpow_natCast (((q : ℝ) * (T + 1)) ^ (1 / 2 : ℝ)) 2,
          ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ (q : ℝ) * (T + 1))]
        norm_num
      rw [hsq2] at hint
      refine hint.trans ?_
      have hT1' : T + 1 ≤ 2 * T := by linarith
      have hq0 : (0 : ℝ) ≤ (q : ℝ) := Nat.cast_nonneg q
      have hCL2 : 0 ≤ CL ^ 2 := sq_nonneg CL
      have h1 : CL ^ 2 * ((q : ℝ) * (T + 1)) ≤ CL ^ 2 * ((q : ℝ) * (2 * T)) := by
        apply mul_le_mul_of_nonneg_left _ hCL2
        exact mul_le_mul_of_nonneg_left (by linarith) hq0
      have h2 : 2 * T * (CL ^ 2 * ((q : ℝ) * (2 * T))) = 4 * CL ^ 2 * (q : ℝ) * T ^ 2 := by ring
      calc 2 * T * (CL ^ 2 * ((q : ℝ) * (T + 1)))
          ≤ 2 * T * (CL ^ 2 * ((q : ℝ) * (2 * T))) := mul_le_mul_of_nonneg_left h1 (by linarith)
        _ = 4 * CL ^ 2 * (q : ℝ) * T ^ 2 := h2
    have hP2sqrt : (∫ τ in (-T)..T, ‖Pfun (Thm4.half τ)‖ ^ 2) ^ (1 / 2 : ℝ) ≤
        (2 * Real.pi ^ 3) ^ (1 / 2 : ℝ) * (T + 2 * M * G) ^ (1 / 2 : ℝ) *
          (2 * N + 1) ^ (1 / 2 : ℝ) * Bbase ^ (2 * K) := by
      refine (Real.rpow_le_rpow (intervalIntegral.integral_nonneg (by linarith)
        (fun τ _ => sq_nonneg _)) hP2 (by norm_num : (0 : ℝ) ≤ 1 / 2)).trans ?_
      have hBK : (Bbase ^ (3 * K)) ^ (1 / 2 : ℝ) ≤ Bbase ^ (2 * K) := by
        have hB0 : (0 : ℝ) ≤ Bbase := by linarith
        calc (Bbase ^ (3 * K)) ^ (1 / 2 : ℝ)
            = Bbase ^ (((3 * K : ℕ) : ℝ) * (1 / 2 : ℝ)) := by
              rw [← Real.rpow_natCast Bbase (3 * K), ← Real.rpow_mul hB0]
          _ ≤ Bbase ^ (((2 * K : ℕ) : ℝ)) := by
              apply Real.rpow_le_rpow_of_exponent_le hBbase1
              push_cast
              have hK : 0 ≤ (K : ℝ) := Nat.cast_nonneg K
              linarith
          _ = Bbase ^ (2 * K) := by rw [Real.rpow_natCast]
      have h1 : (2 * Real.pi ^ 3 * (T + 2 * M * G) * (2 * N + 1) * Bbase ^ (3 * K)) ^ (1 / 2 : ℝ) =
          (2 * Real.pi ^ 3) ^ (1 / 2 : ℝ) * (T + 2 * M * G) ^ (1 / 2 : ℝ) *
            (2 * N + 1) ^ (1 / 2 : ℝ) * (Bbase ^ (3 * K)) ^ (1 / 2 : ℝ) := by
        rw [show 2 * Real.pi ^ 3 * (T + 2 * M * G) * (2 * N + 1) * Bbase ^ (3 * K) =
            (2 * Real.pi ^ 3) * (T + 2 * M * G) * (2 * N + 1) * (Bbase ^ (3 * K)) by ring]
        rw [Real.mul_rpow (by positivity) (by positivity),
          Real.mul_rpow (by positivity) (by positivity),
          Real.mul_rpow (by positivity) (by positivity)]
      rw [h1]
      exact mul_le_mul_of_nonneg_left hBK (by positivity)
    have hL2sqrt : (∫ τ in (-T)..T, ‖χ.LFunction (Thm4.half τ)‖ ^ 2) ^ (1 / 2 : ℝ) ≤
        2 * CL * (q : ℝ) ^ (1 / 2 : ℝ) * T := by
      refine (Real.rpow_le_rpow (intervalIntegral.integral_nonneg (by linarith)
        (fun τ _ => by positivity)) hL2 (by norm_num : (0 : ℝ) ≤ 1 / 2)).trans_eq ?_
      have hsq : 4 * CL ^ 2 * (q : ℝ) * T ^ 2 = (2 * CL * (q : ℝ) ^ (1 / 2 : ℝ) * T) ^ 2 := by
        rw [mul_pow, mul_pow, mul_pow, ← Real.rpow_natCast ((q : ℝ) ^ (1 / 2 : ℝ)) 2,
          ← Real.rpow_mul (Nat.cast_nonneg q)]
        norm_num
      rw [hsq, ← Real.rpow_natCast (2 * CL * (q : ℝ) ^ (1 / 2 : ℝ) * T) 2,
        ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ 2 * CL * (q : ℝ) ^ (1 / 2 : ℝ) * T)]
      norm_num
    calc Ifun T ≤ (∫ τ in (-T)..T, ‖Pfun (Thm4.half τ)‖ ^ 2) ^ (1 / 2 : ℝ) *
          (∫ τ in (-T)..T, ‖χ.LFunction (Thm4.half τ)‖ ^ 2) ^ (1 / 2 : ℝ) := hstep1
      _ ≤ ((2 * Real.pi ^ 3) ^ (1 / 2 : ℝ) * (T + 2 * M * G) ^ (1 / 2 : ℝ) *
            (2 * N + 1) ^ (1 / 2 : ℝ) * Bbase ^ (2 * K)) *
          (2 * CL * (q : ℝ) ^ (1 / 2 : ℝ) * T) := by
          exact mul_le_mul hP2sqrt hL2sqrt
            (Real.rpow_nonneg (intervalIntegral.integral_nonneg (by linarith)
              (fun τ _ => by positivity)) _)
            (mul_nonneg (mul_nonneg (mul_nonneg
              (Real.rpow_nonneg (by positivity : (0 : ℝ) ≤ 2 * Real.pi ^ 3) _)
              (Real.rpow_nonneg (by
                have := one_le_mul_of_one_le_of_one_le hM1 hG1
                linarith [hT0, this]) _))
              (Real.rpow_nonneg (by positivity : (0 : ℝ) ≤ 2 * N + 1) _))
              (pow_nonneg (by linarith [hBbase1]) _))
      _ = 2 * (2 * Real.pi ^ 3) ^ (1 / 2 : ℝ) * CL * Bbase ^ (2 * K) *
          (q : ℝ) ^ (1 / 2 : ℝ) * T * (T + 2 * M * G) ^ (1 / 2 : ℝ) *
          (2 * N + 1) ^ (1 / 2 : ℝ) := by ring
  let BP : ℝ := ∑ p ∈ Pset, ‖cc p‖ / (sp p : ℝ) ^ (1 / 2 : ℝ)
  have hsp_pos : ∀ p ∈ Pset, 0 < sp p := by
    intro p hp
    have hp1 := (Finset.mem_Ioc.mp (Finset.mem_product.mp hp).1).1
    have hp2 := (Finset.mem_Ioc.mp (Finset.mem_product.mp (Finset.mem_product.mp hp).2).1).1
    have hp3 := Nat.pos_of_mem_divisors
      (Finset.mem_filter.mp (Finset.mem_product.mp (Finset.mem_product.mp hp).2).2).1
    exact Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) hp3
  have hPfun_sup : ∀ (u : ℂ), u.re = 1 / 2 → ‖Pfun u‖ ≤ BP := by
    intro u hu
    simp only [Pfun, BP]
    refine (norm_sum_le _ _).trans ?_
    apply Finset.sum_le_sum
    intro p hp
    have hsp := hsp_pos p hp
    have hspR : (0 : ℝ) < (sp p : ℝ) := by exact_mod_cast hsp
    rw [norm_mul, norm_mul]
    have hχ : ‖χ (sp p : ZMod q)‖ ≤ 1 := DirichletCharacter.norm_le_one χ _
    have hpow : ‖((sp p : ℂ) ^ (-u))‖ = (sp p : ℝ) ^ (-(1 / 2 : ℝ)) := by
      rw [← Complex.ofReal_natCast]
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hspR]
      congr 1
      simp [hu]
    rw [hpow]
    have hinv : (sp p : ℝ) ^ (-(1 / 2 : ℝ)) = 1 / (sp p : ℝ) ^ (1 / 2 : ℝ) := by
      rw [Real.rpow_neg hspR.le]
      simp [one_div]
    rw [hinv]
    calc ‖cc p‖ * ‖χ (sp p : ZMod q)‖ * (1 / (sp p : ℝ) ^ (1 / 2 : ℝ))
        ≤ ‖cc p‖ * 1 * (1 / (sp p : ℝ) ^ (1 / 2 : ℝ)) := by gcongr
      _ = ‖cc p‖ / (sp p : ℝ) ^ (1 / 2 : ℝ) := by ring
  have hBP0 : 0 ≤ BP := Finset.sum_nonneg (fun p hp => by positivity)
  let Cdom : ℝ := 2 * CW * CL * (q : ℝ) ^ (1 / 2 : ℝ) * (hi + 2) ^ (1 / 2 : ℝ) * BP
  have hCdom0 : 0 ≤ Cdom := by
    dsimp only [Cdom]
    exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hCW0)
      hCLpos.le) (Real.rpow_nonneg (Nat.cast_nonneg q) _))
      (Real.rpow_nonneg (by linarith [hhi1]) _)) hBP0
  have hGv_bound : ∀ t : ℝ, lo < t → t ≤ hi → ∀ v : ℝ,
      ‖Gv t v‖ ≤ Cdom * (1 + |v|) ^ (-(3 / 2 : ℝ)) := by
    intro t ht0 ht1 v
    have htpos : 0 < t := lt_trans hlo_pos ht0
    have hWv : ‖W ((v : ℂ) * I)‖ ≤ CW / (1 + v ^ 2) := by
      have hb := hCW ((v : ℂ) * I) (by simp) (by simp)
      have him : (((v : ℂ) * I).im) = v := by simp
      rw [him, sq_abs] at hb
      exact hb
    have hxnorm : ‖(x : ℂ) ^ ((v : ℂ) * I)‖ = 1 := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hx0]
      simp
    have hLin : ‖χ.LFunction (Thm4.half t + (v : ℂ) * I)‖ ≤
        CL * ((q : ℝ) * (hi + 2)) ^ (1 / 2 : ℝ) * (1 + |v|) ^ (1 / 2 : ℝ) := by
      have hhalfadd : Thm4.half t + (v : ℂ) * I = Thm4.half (t + v) := by
        unfold Thm4.half
        push_cast
        ring
      rw [hhalfadd]
      have h1 := hCL q χ (t + v) hq
      have hle1 : |t + v| + 1 ≤ (hi + 2) * (1 + |v|) := by
        have htv : |t + v| ≤ hi + |v| := by
          calc |t + v| ≤ |t| + |v| := abs_add_le t v
            _ = t + |v| := by rw [abs_of_pos htpos]
            _ ≤ hi + |v| := by linarith
        have hhi2 : 0 ≤ hi := by linarith [hhi1]
        have hv0 : 0 ≤ |v| := abs_nonneg v
        have hprod : 0 ≤ hi * |v| := mul_nonneg hhi2 hv0
        nlinarith only [htv, hhi1, hv0, hprod]
      have hbase : (q : ℝ) * (|t + v| + 1) ≤ ((q : ℝ) * (hi + 2)) * (1 + |v|) := by
        calc (q : ℝ) * (|t + v| + 1) ≤ (q : ℝ) * ((hi + 2) * (1 + |v|)) :=
              mul_le_mul_of_nonneg_left hle1 (Nat.cast_nonneg q)
          _ = ((q : ℝ) * (hi + 2)) * (1 + |v|) := by ring
      have h2 := Real.rpow_le_rpow (by positivity : (0 : ℝ) ≤ (q : ℝ) * (|t + v| + 1))
        hbase (by norm_num : (0 : ℝ) ≤ 1 / 2)
      have hsplit : (((q : ℝ) * (hi + 2)) * (1 + |v|)) ^ (1 / 2 : ℝ) =
          ((q : ℝ) * (hi + 2)) ^ (1 / 2 : ℝ) * (1 + |v|) ^ (1 / 2 : ℝ) := by
        rw [Real.mul_rpow (by positivity) (by positivity)]
      rw [hsplit] at h2
      calc ‖χ.LFunction (Thm4.half (t + v))‖ ≤ CL * ((q : ℝ) * (|t + v| + 1)) ^ (1 / 2 : ℝ) := h1
        _ ≤ CL * (((q : ℝ) * (hi + 2)) ^ (1 / 2 : ℝ) * (1 + |v|) ^ (1 / 2 : ℝ)) :=
              mul_le_mul_of_nonneg_left h2 hCLpos.le
        _ = CL * ((q : ℝ) * (hi + 2)) ^ (1 / 2 : ℝ) * (1 + |v|) ^ (1 / 2 : ℝ) := by ring
    have hPv : ‖Pfun (Thm4.half t + (v : ℂ) * I)‖ ≤ BP := by
      apply hPfun_sup
      simp [Thm4.half]
    have hker : (1 + |v|) ^ (1 / 2 : ℝ) / (1 + v ^ 2) ≤ 2 * (1 + |v|) ^ (-(3 / 2 : ℝ)) := by
      have hv0 : 0 ≤ |v| := abs_nonneg v
      have hy : 0 < 1 + |v| := by linarith
      have hsq : (1 + |v|) ^ 2 ≤ 2 * (1 + v ^ 2) := by
        have h1 : (1 + |v|) ^ 2 = 1 + 2 * |v| + v ^ 2 := by
          rw [sq, ← sq_abs v]; ring
        have h2 : 2 * (1 + v ^ 2) - (1 + 2 * |v| + v ^ 2) = (|v| - 1) ^ 2 := by
          rw [← sq_abs v]; ring
        have h3 : 0 ≤ (|v| - 1) ^ 2 := sq_nonneg _
        linarith
      have hpos : 0 < (1 + |v|) ^ (3 / 2 : ℝ) := Real.rpow_pos_of_pos hy _
      have h1 : (1 + |v|) ^ (1 / 2 : ℝ) * (1 + |v|) ^ (3 / 2 : ℝ) = (1 + |v|) ^ 2 := by
        rw [← Real.rpow_add hy]
        norm_num
      have h2 : (2 * (1 + |v|) ^ (-(3 / 2 : ℝ)) * (1 + v ^ 2)) * (1 + |v|) ^ (3 / 2 : ℝ) =
          2 * (1 + v ^ 2) := by
        have e : (1 + |v|) ^ (-(3 / 2 : ℝ)) * (1 + |v|) ^ (3 / 2 : ℝ) = 1 := by
          rw [← Real.rpow_add hy]
          have hzero : -(3 / 2 : ℝ) + 3 / 2 = 0 := by ring
          rw [hzero, Real.rpow_zero]
        calc (2 * (1 + |v|) ^ (-(3 / 2 : ℝ)) * (1 + v ^ 2)) * (1 + |v|) ^ (3 / 2 : ℝ)
            = 2 * (1 + v ^ 2) * ((1 + |v|) ^ (-(3 / 2 : ℝ)) * (1 + |v|) ^ (3 / 2 : ℝ)) := by ring
          _ = 2 * (1 + v ^ 2) := by rw [e]; ring
      rw [div_le_iff₀ (by positivity : (0 : ℝ) < 1 + v ^ 2)]
      have hgoal : (1 + |v|) ^ (1 / 2 : ℝ) * (1 + |v|) ^ (3 / 2 : ℝ) ≤
          (2 * (1 + |v|) ^ (-(3 / 2 : ℝ)) * (1 + v ^ 2)) * (1 + |v|) ^ (3 / 2 : ℝ) := by
        rw [h1, h2]
        exact hsq
      exact (mul_le_mul_iff_of_pos_right hpos).mp hgoal
    calc ‖Gv t v‖ = ‖W ((v : ℂ) * I)‖ * ‖(x : ℂ) ^ ((v : ℂ) * I)‖ *
          ‖χ.LFunction (Thm4.half t + (v : ℂ) * I)‖ * ‖Pfun (Thm4.half t + (v : ℂ) * I)‖ := by
            simp only [Gv, norm_mul]
      _ ≤ (CW / (1 + v ^ 2)) * 1 *
            (CL * ((q : ℝ) * (hi + 2)) ^ (1 / 2 : ℝ) * (1 + |v|) ^ (1 / 2 : ℝ)) * BP := by
        apply mul_le_mul
        · apply mul_le_mul
          · apply mul_le_mul
            · exact hWv
            · rw [hxnorm]
            · norm_num
            · positivity
          · exact hLin
          · positivity
          · positivity
        · exact hPv
        · exact norm_nonneg _
        · positivity
      _ ≤ Cdom * (1 + |v|) ^ (-(3 / 2 : ℝ)) := by
        have hreq : (CW / (1 + v ^ 2)) * 1 *
              (CL * ((q : ℝ) * (hi + 2)) ^ (1 / 2 : ℝ) * (1 + |v|) ^ (1 / 2 : ℝ)) * BP =
            (CW * CL * ((q : ℝ) * (hi + 2)) ^ (1 / 2 : ℝ) * BP) *
              ((1 + |v|) ^ (1 / 2 : ℝ) / (1 + v ^ 2)) := by
          field_simp <;> ring
        rw [hreq]
        have hsplitq : ((q : ℝ) * (hi + 2)) ^ (1 / 2 : ℝ) =
            (q : ℝ) ^ (1 / 2 : ℝ) * (hi + 2) ^ (1 / 2 : ℝ) :=
          Real.mul_rpow (Nat.cast_nonneg q) (by linarith [hhi1] : (0 : ℝ) ≤ hi + 2)
        rw [hsplitq]
        have hcoef : 0 ≤ CW * CL * ((q : ℝ) ^ (1 / 2 : ℝ) * (hi + 2) ^ (1 / 2 : ℝ)) * BP := by
          have h1 : 0 ≤ CW := hCW0
          have h2 : 0 ≤ CL := hCLpos.le
          have h3 : 0 ≤ (q : ℝ) ^ (1 / 2 : ℝ) := Real.rpow_nonneg (Nat.cast_nonneg q) _
          have h4 : 0 ≤ (hi + 2) ^ (1 / 2 : ℝ) := Real.rpow_nonneg (by linarith [hhi1]) _
          positivity
        calc (CW * CL * ((q : ℝ) ^ (1 / 2 : ℝ) * (hi + 2) ^ (1 / 2 : ℝ)) * BP) *
              ((1 + |v|) ^ (1 / 2 : ℝ) / (1 + v ^ 2))
            ≤ (CW * CL * ((q : ℝ) ^ (1 / 2 : ℝ) * (hi + 2) ^ (1 / 2 : ℝ)) * BP) *
                (2 * (1 + |v|) ^ (-(3 / 2 : ℝ))) :=
              mul_le_mul_of_nonneg_left hker hcoef
          _ = Cdom * (1 + |v|) ^ (-(3 / 2 : ℝ)) := by
              simp only [Cdom]
              ring
  have hIfun0 : ∀ T : ℝ, 0 ≤ T → 0 ≤ Ifun T := by
    intro T hT
    exact intervalIntegral.integral_nonneg (by linarith) (fun τ _ => by positivity)
  have hsqrt_add : ∀ A B : ℝ, 0 ≤ A → 0 ≤ B →
      (A + B) ^ (1 / 2 : ℝ) ≤ A ^ (1 / 2 : ℝ) + B ^ (1 / 2 : ℝ) := by
    intro A B hA hB
    have hsq : A + B ≤ (A ^ (1 / 2 : ℝ) + B ^ (1 / 2 : ℝ)) ^ 2 := by
      have ha2 : (A ^ (1 / 2 : ℝ)) ^ 2 = A := by
        rw [← Real.rpow_natCast (A ^ (1 / 2 : ℝ)) 2, ← Real.rpow_mul hA]
        norm_num
      have hb2 : (B ^ (1 / 2 : ℝ)) ^ 2 = B := by
        rw [← Real.rpow_natCast (B ^ (1 / 2 : ℝ)) 2, ← Real.rpow_mul hB]
        norm_num
      nlinarith only [Real.rpow_nonneg hA (1 / 2 : ℝ), Real.rpow_nonneg hB (1 / 2 : ℝ), ha2, hb2]
    have hS : 0 ≤ A ^ (1 / 2 : ℝ) + B ^ (1 / 2 : ℝ) := by positivity
    have h := Real.rpow_le_rpow (by linarith) hsq (by norm_num : (0 : ℝ) ≤ 1 / 2)
    have hS2 : ((A ^ (1 / 2 : ℝ) + B ^ (1 / 2 : ℝ)) ^ 2) ^ (1 / 2 : ℝ) =
        A ^ (1 / 2 : ℝ) + B ^ (1 / 2 : ℝ) := by
      rw [← Real.rpow_natCast (A ^ (1 / 2 : ℝ) + B ^ (1 / 2 : ℝ)) 2, ← Real.rpow_mul hS]
      norm_num
    rwa [hS2] at h
  let Bmain : ℝ := 4 * (2 * Real.pi ^ 3) ^ (3 / 4 : ℝ) * C4 ^ (1 / 4 : ℝ) *
    (q : ℝ) ^ (1 / 4 : ℝ) * Bbase ^ (2 * K) * L ^ (B4 / 4) * x ^ (1 / 2 - ε / 8)
  let Ctail : ℝ := 2 * (2 * Real.pi ^ 3) ^ (1 / 2 : ℝ) * CL * Bbase ^ (2 * K) *
    (q : ℝ) ^ (1 / 2 : ℝ) * (2 * N + 1) ^ (1 / 2 : ℝ)
  let Hfun : ℝ → ℝ := fun v =>
    if |v| ≤ hi then (CW / (1 + v ^ 2)) * Bmain
    else (CD / |v| ^ 3) * (Ctail * (hi + |v|) * (hi + |v| + 2 * M * G) ^ (1 / 2 : ℝ))
  have hBmain0 : 0 ≤ Bmain := by
    simp only [Bmain]
    have h1 : (0 : ℝ) ≤ (2 * Real.pi ^ 3) ^ (3 / 4 : ℝ) := Real.rpow_nonneg (by positivity) _
    have h2 : (0 : ℝ) ≤ C4 ^ (1 / 4 : ℝ) := Real.rpow_nonneg hC40.le _
    have h3 : (0 : ℝ) ≤ (q : ℝ) ^ (1 / 4 : ℝ) := Real.rpow_nonneg (Nat.cast_nonneg q) _
    have h4 : (0 : ℝ) ≤ Bbase ^ (2 * K) := by positivity
    have h5 : (0 : ℝ) ≤ L ^ (B4 / 4) := Real.rpow_nonneg (by linarith) _
    have h6 : (0 : ℝ) ≤ x ^ (1 / 2 - ε / 8) := Real.rpow_nonneg hx0.le _
    positivity
  have hCtail0 : 0 ≤ Ctail := by
    simp only [Ctail]
    have h1 : (0 : ℝ) ≤ (2 * Real.pi ^ 3) ^ (1 / 2 : ℝ) := Real.rpow_nonneg (by positivity) _
    have h2 : (0 : ℝ) ≤ Bbase ^ (2 * K) := by positivity
    have h3 : (0 : ℝ) ≤ (q : ℝ) ^ (1 / 2 : ℝ) := Real.rpow_nonneg (Nat.cast_nonneg q) _
    have h4 : (0 : ℝ) ≤ (2 * N + 1) ^ (1 / 2 : ℝ) := Real.rpow_nonneg (by positivity) _
    positivity
  have hHfun0 : ∀ v : ℝ, 0 ≤ Hfun v := by
    intro v
    simp only [Hfun]
    split_ifs with hv
    · exact mul_nonneg (div_nonneg hCW0 (by positivity)) hBmain0
    · apply mul_nonneg (div_nonneg hCD0 (by positivity))
      apply mul_nonneg (mul_nonneg hCtail0 (by positivity))
      exact Real.rpow_nonneg (by positivity) _
  have hHfun_bound : ∀ v : ℝ, ‖W ((v : ℂ) * I)‖ * Ifun (hi + |v|) ≤ Hfun v := by
    intro v
    by_cases hv : |v| ≤ hi
    · have hT1 : 1 ≤ hi + |v| := by linarith [hhi1, abs_nonneg v]
      have hT2 : hi + |v| ≤ 2 * hi := by linarith
      have hWv : ‖W ((v : ℂ) * I)‖ ≤ CW / (1 + v ^ 2) := by
        have hb := hCW ((v : ℂ) * I) (by simp) (by simp)
        have him : (((v : ℂ) * I).im) = v := by simp
        rw [him, sq_abs] at hb
        exact hb
      have hIf : Ifun (hi + |v|) ≤ Bmain := hI_main (hi + |v|) hT1 hT2
      calc ‖W ((v : ℂ) * I)‖ * Ifun (hi + |v|)
          ≤ (CW / (1 + v ^ 2)) * Bmain := by
            apply mul_le_mul hWv hIf (hIfun0 _ (by linarith)) (by positivity)
        _ = Hfun v := by
            simp only [Hfun]
            rw [if_pos hv]
    · push_neg at hv
      have hv1 : 1 ≤ |v| := by linarith [hhi1, hv]
      have hT1 : 1 ≤ hi + |v| := by linarith [hhi1, abs_nonneg v]
      have hWv : ‖W ((v : ℂ) * I)‖ ≤ CD / |v| ^ 3 := by
        have hb := hCD ((v : ℂ) * I) (by simp) (by simp) (by simpa using hv1)
        have him : (((v : ℂ) * I).im) = v := by simp
        rw [him] at hb
        exact hb
      have hIt := hI_tail (hi + |v|) hT1
      have hIf : Ifun (hi + |v|) ≤ Ctail * (hi + |v|) * (hi + |v| + 2 * M * G) ^ (1 / 2 : ℝ) := by
        calc Ifun (hi + |v|) ≤ 2 * (2 * Real.pi ^ 3) ^ (1 / 2 : ℝ) * CL * Bbase ^ (2 * K) *
              (q : ℝ) ^ (1 / 2 : ℝ) * (hi + |v|) * (hi + |v| + 2 * M * G) ^ (1 / 2 : ℝ) *
              (2 * N + 1) ^ (1 / 2 : ℝ) := hIt
          _ = Ctail * (hi + |v|) * (hi + |v| + 2 * M * G) ^ (1 / 2 : ℝ) := by
              simp only [Ctail]
              ring
      calc ‖W ((v : ℂ) * I)‖ * Ifun (hi + |v|)
          ≤ (CD / |v| ^ 3) * (Ctail * (hi + |v|) * (hi + |v| + 2 * M * G) ^ (1 / 2 : ℝ)) := by
            apply mul_le_mul hWv hIf (hIfun0 _ (by linarith)) (by positivity)
        _ = Hfun v := by
            simp only [Hfun]
            rw [if_neg (not_le.mpr hv)]
  have hHmeas : Measurable Hfun := by
    apply Measurable.ite (measurableSet_le measurable_abs measurable_const)
    · measurability
    · measurability
  let Kbig : ℝ := max (CW * Bmain * (1 + hi) ^ (3 / 2 : ℝ))
      (CD * Ctail * 16 * (1 + (M * G) ^ (1 / 2 : ℝ))) + 1
  have hKbig0 : 0 ≤ Kbig := by
    have h1 : 0 ≤ CW * Bmain * (1 + hi) ^ (3 / 2 : ℝ) := by
      have := mul_nonneg hCW0 hBmain0
      positivity
    have h2 : 0 ≤ CD * Ctail * 16 * (1 + (M * G) ^ (1 / 2 : ℝ)) := by
      have := mul_nonneg hCD0 hCtail0
      positivity
    simp only [Kbig]
    linarith [le_max_left (CW * Bmain * (1 + hi) ^ (3 / 2 : ℝ))
      (CD * Ctail * 16 * (1 + (M * G) ^ (1 / 2 : ℝ))),
      le_max_right (CW * Bmain * (1 + hi) ^ (3 / 2 : ℝ))
      (CD * Ctail * 16 * (1 + (M * G) ^ (1 / 2 : ℝ)))]
  have hHmaj : ∀ v : ℝ, Hfun v ≤ Kbig * (1 + |v|) ^ (-(3 / 2 : ℝ)) := by
    intro v
    by_cases hv : |v| ≤ hi
    · have hHv : Hfun v = (CW / (1 + v ^ 2)) * Bmain := by
        simp only [Hfun]; rw [if_pos hv]
      rw [hHv]
      have hy : 0 < 1 + |v| := by linarith [abs_nonneg v]
      have h1 : CW / (1 + v ^ 2) * Bmain ≤ CW * Bmain := by
        have hpos : (0 : ℝ) < 1 + v ^ 2 := by positivity
        have hle : 1 / (1 + v ^ 2) ≤ 1 := by
          rw [div_le_iff₀ hpos]; linarith [sq_nonneg v]
        calc CW / (1 + v ^ 2) * Bmain = (CW * Bmain) * (1 / (1 + v ^ 2)) := by ring
          _ ≤ (CW * Bmain) * 1 := mul_le_mul_of_nonneg_left hle (mul_nonneg hCW0 hBmain0)
          _ = CW * Bmain := by ring
      have hprod1 : 1 ≤ (1 + hi) ^ (3 / 2 : ℝ) * (1 + |v|) ^ (-(3 / 2 : ℝ)) := by
        have hle : 1 + |v| ≤ 1 + hi := by linarith
        have hpow : (1 + |v|) ^ (3 / 2 : ℝ) ≤ (1 + hi) ^ (3 / 2 : ℝ) :=
          Real.rpow_le_rpow (by linarith [abs_nonneg v]) hle (by norm_num)
        have e : (1 + |v|) ^ (3 / 2 : ℝ) * (1 + |v|) ^ (-(3 / 2 : ℝ)) = 1 := by
          rw [← Real.rpow_add hy]
          have hz : (3 / 2 : ℝ) + -(3 / 2) = 0 := by ring
          rw [hz, Real.rpow_zero]
        calc (1 : ℝ) = (1 + |v|) ^ (3 / 2 : ℝ) * (1 + |v|) ^ (-(3 / 2 : ℝ)) := e.symm
          _ ≤ (1 + hi) ^ (3 / 2 : ℝ) * (1 + |v|) ^ (-(3 / 2 : ℝ)) :=
              mul_le_mul_of_nonneg_right hpow (Real.rpow_nonneg hy.le _)
      calc (CW / (1 + v ^ 2)) * Bmain
          ≤ CW * Bmain := h1
        _ = (CW * Bmain) * 1 := by ring
        _ ≤ (CW * Bmain) * ((1 + hi) ^ (3 / 2 : ℝ) * (1 + |v|) ^ (-(3 / 2 : ℝ))) :=
            mul_le_mul_of_nonneg_left hprod1 (mul_nonneg hCW0 hBmain0)
        _ = (CW * Bmain * (1 + hi) ^ (3 / 2 : ℝ)) * (1 + |v|) ^ (-(3 / 2 : ℝ)) := by ring
        _ ≤ Kbig * (1 + |v|) ^ (-(3 / 2 : ℝ)) := by
            apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hy.le _)
            simp only [Kbig]
            linarith [le_max_left (CW * Bmain * (1 + hi) ^ (3 / 2 : ℝ))
              (CD * Ctail * 16 * (1 + (M * G) ^ (1 / 2 : ℝ)))]
    · push_neg at hv
      have hvpos : 0 < |v| := by linarith [hhi1, hv]
      have hv1 : 1 ≤ |v| := by linarith [hhi1, hv]
      have hy : 0 < 1 + |v| := by linarith [abs_nonneg v]
      have hHv : Hfun v = (CD / |v| ^ 3) * (Ctail * (hi + |v|) * (hi + |v| + 2 * M * G) ^ (1 / 2 : ℝ)) := by
        simp only [Hfun]; rw [if_neg (not_le.mpr hv)]
      rw [hHv]
      have hsum : hi + |v| + 2 * M * G ≤ 2 * (|v| + M * G) := by
        have := hhi1
        nlinarith
      have hsq1 : (hi + |v| + 2 * M * G) ^ (1 / 2 : ℝ) ≤
          (2 : ℝ) ^ (1 / 2 : ℝ) * (|v| ^ (1 / 2 : ℝ) + (M * G) ^ (1 / 2 : ℝ)) := by
        have h1 : (hi + |v| + 2 * M * G) ^ (1 / 2 : ℝ) ≤ (2 * (|v| + M * G)) ^ (1 / 2 : ℝ) :=
          Real.rpow_le_rpow (by positivity) hsum (by norm_num)
        have h2 : (2 * (|v| + M * G)) ^ (1 / 2 : ℝ) =
            (2 : ℝ) ^ (1 / 2 : ℝ) * (|v| + M * G) ^ (1 / 2 : ℝ) :=
          Real.mul_rpow (by norm_num) (by positivity)
        have h3 : (|v| + M * G) ^ (1 / 2 : ℝ) ≤ |v| ^ (1 / 2 : ℝ) + (M * G) ^ (1 / 2 : ℝ) :=
          hsqrt_add _ _ (abs_nonneg v) (by positivity)
        rw [h2] at h1
        exact h1.trans (mul_le_mul_of_nonneg_left h3 (Real.rpow_nonneg (by norm_num) _))
      have hlin : hi + |v| ≤ 2 * |v| := by linarith [hhi1, hv]
      have hbound1 : (CD / |v| ^ 3) * (Ctail * (hi + |v|) * (hi + |v| + 2 * M * G) ^ (1 / 2 : ℝ))
          ≤ CD * Ctail * (2 : ℝ) ^ (3 / 2 : ℝ) *
              (|v| ^ (-(3 / 2 : ℝ)) + (M * G) ^ (1 / 2 : ℝ) * |v| ^ (-(2 : ℝ))) := by
        have hprod : Ctail * (hi + |v|) * (hi + |v| + 2 * M * G) ^ (1 / 2 : ℝ) ≤
            Ctail * (2 * |v|) * ((2 : ℝ) ^ (1 / 2 : ℝ) * (|v| ^ (1 / 2 : ℝ) + (M * G) ^ (1 / 2 : ℝ))) := by
          have hX0 : 0 ≤ (hi + |v| + 2 * M * G) ^ (1 / 2 : ℝ) := Real.rpow_nonneg (by positivity) _
          have hv0 : 0 ≤ 2 * |v| := by linarith [abs_nonneg v]
          calc Ctail * (hi + |v|) * (hi + |v| + 2 * M * G) ^ (1 / 2 : ℝ)
              = Ctail * ((hi + |v|) * (hi + |v| + 2 * M * G) ^ (1 / 2 : ℝ)) := by ring
            _ ≤ Ctail * ((2 * |v|) * (hi + |v| + 2 * M * G) ^ (1 / 2 : ℝ)) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hlin hX0) hCtail0
            _ ≤ Ctail * ((2 * |v|) * ((2 : ℝ) ^ (1 / 2 : ℝ) * (|v| ^ (1 / 2 : ℝ) + (M * G) ^ (1 / 2 : ℝ)))) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsq1 hv0) hCtail0
            _ = Ctail * (2 * |v|) * ((2 : ℝ) ^ (1 / 2 : ℝ) * (|v| ^ (1 / 2 : ℝ) + (M * G) ^ (1 / 2 : ℝ))) := by ring
        have hdiv0 : 0 ≤ CD / |v| ^ 3 := div_nonneg hCD0 (by positivity)
        have hvpow1 : |v| ^ (-(3 / 2 : ℝ)) = |v| ^ (1 / 2 : ℝ) / |v| ^ 2 := by
          have h2 : |v| ^ (2 : ℝ) = |v| ^ 2 := by
            rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
          rw [← h2, ← Real.rpow_sub hvpos]
          congr 1
          ring
        have hvpow2 : |v| ^ (-(2 : ℝ)) = (1 : ℝ) / |v| ^ 2 := by
          rw [Real.rpow_neg hvpos.le, ← Real.rpow_natCast |v| 2]
          simp [one_div]
        have heq : (CD / |v| ^ 3) * (Ctail * (2 * |v|) *
              ((2 : ℝ) ^ (1 / 2 : ℝ) * (|v| ^ (1 / 2 : ℝ) + (M * G) ^ (1 / 2 : ℝ))))
            = CD * Ctail * (2 : ℝ) ^ (3 / 2 : ℝ) *
                (|v| ^ (-(3 / 2 : ℝ)) + (M * G) ^ (1 / 2 : ℝ) * |v| ^ (-(2 : ℝ))) := by
          have h232 : (2 : ℝ) ^ (3 / 2 : ℝ) = (2 : ℝ) * (2 : ℝ) ^ (1 / 2 : ℝ) := by
            rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by ring, Real.rpow_add (by norm_num)]
            norm_num
          rw [h232, hvpow1, hvpow2]
          field_simp [hvpos.ne'] <;> ring
        calc (CD / |v| ^ 3) * (Ctail * (hi + |v|) * (hi + |v| + 2 * M * G) ^ (1 / 2 : ℝ))
            ≤ (CD / |v| ^ 3) * (Ctail * (2 * |v|) *
                ((2 : ℝ) ^ (1 / 2 : ℝ) * (|v| ^ (1 / 2 : ℝ) + (M * G) ^ (1 / 2 : ℝ)))) :=
              mul_le_mul_of_nonneg_left hprod hdiv0
          _ = _ := heq
      have hI1 : |v| ^ (-(3 / 2 : ℝ)) ≤ (2 : ℝ) ^ (3 / 2 : ℝ) * (1 + |v|) ^ (-(3 / 2 : ℝ)) := by
        have h2 : (2 * |v|) ^ (-(3 / 2 : ℝ)) ≤ (1 + |v|) ^ (-(3 / 2 : ℝ)) :=
          Real.rpow_le_rpow_of_nonpos hy (by linarith) (by norm_num)
        have hsplit : (2 * |v|) ^ (-(3 / 2 : ℝ)) =
            (2 : ℝ) ^ (-(3 / 2 : ℝ)) * |v| ^ (-(3 / 2 : ℝ)) :=
          Real.mul_rpow (by norm_num) hvpos.le
        rw [hsplit] at h2
        have h23 : (2 : ℝ) ^ (3 / 2 : ℝ) * (2 : ℝ) ^ (-(3 / 2 : ℝ)) = 1 := by
          rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
          have hz : (3 / 2 : ℝ) + -(3 / 2) = 0 := by ring
          rw [hz, Real.rpow_zero]
        calc |v| ^ (-(3 / 2 : ℝ)) =
              ((2 : ℝ) ^ (3 / 2 : ℝ) * (2 : ℝ) ^ (-(3 / 2 : ℝ))) * |v| ^ (-(3 / 2 : ℝ)) := by
              rw [h23, one_mul]
          _ = (2 : ℝ) ^ (3 / 2 : ℝ) *
                ((2 : ℝ) ^ (-(3 / 2 : ℝ)) * |v| ^ (-(3 / 2 : ℝ))) := by ring
          _ ≤ (2 : ℝ) ^ (3 / 2 : ℝ) * (1 + |v|) ^ (-(3 / 2 : ℝ)) :=
              mul_le_mul_of_nonneg_left h2 (Real.rpow_nonneg (by norm_num) _)
      have hI2 : |v| ^ (-(2 : ℝ)) ≤ 4 * (1 + |v|) ^ (-(3 / 2 : ℝ)) := by
        have h1 : |v| ^ (-(2 : ℝ)) ≤ |v| ^ (-(3 / 2 : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le hv1 (by norm_num)
        have h3 : |v| ^ (-(3 / 2 : ℝ)) ≤ (2 : ℝ) ^ (3 / 2 : ℝ) * (1 + |v|) ^ (-(3 / 2 : ℝ)) := hI1
        have h2' : (2 : ℝ) ^ (3 / 2 : ℝ) ≤ 4 := by
          calc (2 : ℝ) ^ (3 / 2 : ℝ) ≤ 2 ^ 2 :=
                Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
                  (by norm_num : (3 / 2 : ℝ) ≤ 2)
            _ = 4 := by norm_num
        have h4 : (2 : ℝ) ^ (3 / 2 : ℝ) * (1 + |v|) ^ (-(3 / 2 : ℝ)) ≤
            4 * (1 + |v|) ^ (-(3 / 2 : ℝ)) :=
          mul_le_mul_of_nonneg_right h2' (Real.rpow_nonneg hy.le _)
        exact h1.trans (h3.trans h4)
      calc (CD / |v| ^ 3) * (Ctail * (hi + |v|) * (hi + |v| + 2 * M * G) ^ (1 / 2 : ℝ))
          ≤ CD * Ctail * (2 : ℝ) ^ (3 / 2 : ℝ) *
              (|v| ^ (-(3 / 2 : ℝ)) + (M * G) ^ (1 / 2 : ℝ) * |v| ^ (-(2 : ℝ))) := hbound1
        _ ≤ CD * Ctail * (2 : ℝ) ^ (3 / 2 : ℝ) *
              ((2 : ℝ) ^ (3 / 2 : ℝ) * (1 + |v|) ^ (-(3 / 2 : ℝ)) +
                (M * G) ^ (1 / 2 : ℝ) * (4 * (1 + |v|) ^ (-(3 / 2 : ℝ)))) := by
            apply mul_le_mul_of_nonneg_left _
              (mul_nonneg (mul_nonneg hCD0 hCtail0) (Real.rpow_nonneg (by norm_num) _))
            apply add_le_add hI1
            apply mul_le_mul_of_nonneg_left hI2 (Real.rpow_nonneg (by positivity) _)
        _ ≤ Kbig * (1 + |v|) ^ (-(3 / 2 : ℝ)) := by
            have hfac : (2 : ℝ) ^ (3 / 2 : ℝ) ≤ 4 := by
              calc (2 : ℝ) ^ (3 / 2 : ℝ) ≤ 2 ^ 2 :=
                    Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
                      (by norm_num : (3 / 2 : ℝ) ≤ 2)
                _ = 4 := by norm_num
            have hcc : (2 : ℝ) ^ (3 / 2 : ℝ) + (M * G) ^ (1 / 2 : ℝ) * 4 ≤
                16 * (1 + (M * G) ^ (1 / 2 : ℝ)) := by
              have hmg : 0 ≤ (M * G) ^ (1 / 2 : ℝ) := Real.rpow_nonneg (by positivity) _
              linarith [hfac, hmg]
            calc CD * Ctail * (2 : ℝ) ^ (3 / 2 : ℝ) *
                  ((2 : ℝ) ^ (3 / 2 : ℝ) * (1 + |v|) ^ (-(3 / 2 : ℝ)) +
                    (M * G) ^ (1 / 2 : ℝ) * (4 * (1 + |v|) ^ (-(3 / 2 : ℝ))))
                = (CD * Ctail * (2 : ℝ) ^ (3 / 2 : ℝ) *
                    ((2 : ℝ) ^ (3 / 2 : ℝ) + (M * G) ^ (1 / 2 : ℝ) * 4)) *
                    (1 + |v|) ^ (-(3 / 2 : ℝ)) := by ring
              _ = (CD * Ctail) * ((2 : ℝ) ^ (3 / 2 : ℝ) *
                    ((2 : ℝ) ^ (3 / 2 : ℝ) + (M * G) ^ (1 / 2 : ℝ) * 4)) *
                    (1 + |v|) ^ (-(3 / 2 : ℝ)) := by ring
              _ ≤ (CD * Ctail) * (16 * (1 + (M * G) ^ (1 / 2 : ℝ))) * (1 + |v|) ^ (-(3 / 2 : ℝ)) := by
                  apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hy.le _)
                  apply mul_le_mul_of_nonneg_left _ (mul_nonneg hCD0 hCtail0)
                  have h2' : (0 : ℝ) ≤ (2 : ℝ) ^ (3 / 2 : ℝ) := Real.rpow_nonneg (by norm_num) _
                  have hs : (0 : ℝ) ≤ (M * G) ^ (1 / 2 : ℝ) :=
                    Real.rpow_nonneg (by positivity : (0 : ℝ) ≤ M * G) _
                  nlinarith only [h2', hfac, hs]
              _ ≤ Kbig * (1 + |v|) ^ (-(3 / 2 : ℝ)) := by
                  apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hy.le _)
                  simp only [Kbig]
                  have h := le_max_right (CW * Bmain * (1 + hi) ^ (3 / 2 : ℝ))
                    (CD * Ctail * 16 * (1 + (M * G) ^ (1 / 2 : ℝ)))
                  linarith
  have hHint : Integrable Hfun := by
    have hmaj : Integrable (fun v : ℝ => Kbig * (1 + |v|) ^ (-(3 / 2 : ℝ))) :=
      integrable_one_add_abs_rpow.const_mul Kbig
    refine hmaj.mono' hHmeas.aestronglyMeasurable ?_
    filter_upwards with v
    rw [Real.norm_eq_abs, abs_of_nonneg (hHfun0 v)]
    exact hHmaj v
  -- K at least 21
  have hK21 : 21 ≤ K := by
    dsimp only [K]
    have h1 : 16 ≤ 2 ^ (2 * kB + 4) := by
      calc 16 = 2 ^ 4 := by norm_num
        _ ≤ 2 ^ (2 * kB + 4) := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  -- main integral bound for Hfun over [-hi, hi]
  have hH_main_int : (∫ v in Set.Icc (-hi) hi, Hfun v) ≤ 4 * CW * Bmain := by
    have hEq1 : (∫ v in Set.Icc (-hi) hi, Hfun v) = ∫ v in (-hi)..hi, Hfun v := by
      rw [MeasureTheory.integral_Icc_eq_integral_Ioc,
        ← intervalIntegral.integral_of_le (by linarith : -hi ≤ hi)]
    rw [hEq1]
    have hEq2 : (∫ v in (-hi)..hi, Hfun v) = ∫ v in (-hi)..hi, (CW / (1 + v ^ 2)) * Bmain := by
      apply intervalIntegral.integral_congr
      intro v hv
      rw [Set.uIcc_of_le (by linarith : -hi ≤ hi)] at hv
      have habs : |v| ≤ hi := abs_le.mpr ⟨by linarith [hv.1], hv.2⟩
      simp only [Hfun]
      rw [if_pos habs]
    rw [hEq2]
    have hEq3 : (∫ v in (-hi)..hi, (CW / (1 + v ^ 2)) * Bmain) =
        (CW * Bmain) * ∫ v in (-hi)..hi, (1 + v ^ 2)⁻¹ := by
      rw [← intervalIntegral.integral_const_mul]
      congr 1
      funext v
      rw [div_eq_mul_inv]
      ring
    rw [hEq3, integral_inv_one_add_sq]
    have hle : Real.arctan hi - Real.arctan (-hi) ≤ 4 := by
      rw [Real.arctan_neg]
      have h1 := Real.arctan_lt_pi_div_two hi
      have h2 := Real.pi_lt_four
      linarith
    have hnonneg : 0 ≤ CW * Bmain := mul_nonneg hCW0 hBmain0
    calc CW * Bmain * (Real.arctan hi - Real.arctan (-hi)) ≤ CW * Bmain * 4 :=
          mul_le_mul_of_nonneg_left hle hnonneg
      _ = 4 * CW * Bmain := by ring
  -- evenness and tail integral bound for Hfun
  have hH_even : ∀ v : ℝ, Hfun (-v) = Hfun v := by
    intro v
    simp only [Hfun, abs_neg]
    have hv2 : (-v) ^ 2 = v ^ 2 := by ring
    rw [hv2]
  have hH_tail_int : (∫ v in (Set.Icc (-hi) hi)ᶜ, Hfun v) ≤
      CD * Ctail * (2 : ℝ) ^ (5 / 2 : ℝ) *
        (2 * hi ^ (-(1 / 2 : ℝ)) + (M * G) ^ (1 / 2 : ℝ) / hi) := by
    have hcomp_sub : (Set.Icc (-hi) hi)ᶜ ⊆ Set.Iic (-hi) ∪ Set.Ioi hi := by
      intro v hv
      simp only [Set.mem_compl_iff, Set.mem_Icc, not_and_or, not_le] at hv
      rcases hv with h | h
      · left
        simp only [Set.mem_Iic]
        linarith
      · right
        exact h
    have hmono : (∫ v in (Set.Icc (-hi) hi)ᶜ, Hfun v) ≤
        ∫ v in (Set.Iic (-hi) ∪ Set.Ioi hi), Hfun v := by
      apply MeasureTheory.setIntegral_mono_set
      · exact hHint.integrableOn
      · exact Filter.Eventually.of_forall hHfun0
      · exact Filter.Eventually.of_forall (fun v hv => hcomp_sub hv)
    have hunion : (∫ v in (Set.Iic (-hi) ∪ Set.Ioi hi), Hfun v) =
        (∫ v in Set.Iic (-hi), Hfun v) + (∫ v in Set.Ioi hi, Hfun v) := by
      apply MeasureTheory.setIntegral_union
      · rw [Set.disjoint_left]
        intro x hx hy
        simp only [Set.mem_Iic] at hx
        simp only [Set.mem_Ioi] at hy
        linarith
      · exact measurableSet_Ioi
      · exact hHint.integrableOn
      · exact hHint.integrableOn
    have hIic_eq : (∫ v in Set.Iic (-hi), Hfun v) = ∫ v in Set.Ioi hi, Hfun v := by
      have h := integral_comp_neg_Ioi hi Hfun
      rw [show (fun x : ℝ => Hfun (-x)) = Hfun from funext hH_even] at h
      exact h.symm
    have hI1int : IntegrableOn (fun v : ℝ => v ^ (-(3 / 2 : ℝ))) (Set.Ioi hi) volume :=
      integrableOn_Ioi_rpow_of_lt (by norm_num) (by linarith [hhi1])
    have hI2int : IntegrableOn (fun v : ℝ => v ^ (-(2 : ℝ))) (Set.Ioi hi) volume :=
      integrableOn_Ioi_rpow_of_lt (by norm_num) (by linarith [hhi1])
    have hIoi_bound : (∫ v in Set.Ioi hi, Hfun v) ≤
        CD * Ctail * (2 : ℝ) ^ (3 / 2 : ℝ) *
          (2 * hi ^ (-(1 / 2 : ℝ)) + (M * G) ^ (1 / 2 : ℝ) * hi ^ (-(1 : ℝ))) := by
      have hmaj : IntegrableOn (fun v : ℝ => CD * Ctail * (2 : ℝ) ^ (3 / 2 : ℝ) *
          (v ^ (-(3 / 2 : ℝ)) + (M * G) ^ (1 / 2 : ℝ) * v ^ (-(2 : ℝ)))) (Set.Ioi hi) volume := by
        have h3 := hI1int.add (hI2int.const_mul ((M * G) ^ (1 / 2 : ℝ)))
        exact h3.const_mul (CD * Ctail * (2 : ℝ) ^ (3 / 2 : ℝ))
      have hpoint : ∀ v ∈ Set.Ioi hi, Hfun v ≤ CD * Ctail * (2 : ℝ) ^ (3 / 2 : ℝ) *
          (v ^ (-(3 / 2 : ℝ)) + (M * G) ^ (1 / 2 : ℝ) * v ^ (-(2 : ℝ))) := by
        intro v hv
        have hv' : hi < v := by simpa using hv
        have hvpos : 0 < v := by linarith [hhi1, hv']
        have hvabs : |v| = v := abs_of_pos hvpos
        have hHv : Hfun v = (CD / v ^ 3) * (Ctail * (hi + v) * (hi + v + 2 * M * G) ^ (1 / 2 : ℝ)) := by
          simp only [Hfun]
          rw [if_neg (not_le.mpr (by rw [hvabs]; exact hv)), hvabs]
        rw [hHv]
        have hsum : hi + v + 2 * M * G ≤ 2 * (v + M * G) := by
          linarith [hv']
        have hsq1 : (hi + v + 2 * M * G) ^ (1 / 2 : ℝ) ≤
            (2 : ℝ) ^ (1 / 2 : ℝ) * (v ^ (1 / 2 : ℝ) + (M * G) ^ (1 / 2 : ℝ)) := by
          have h1 : (hi + v + 2 * M * G) ^ (1 / 2 : ℝ) ≤ (2 * (v + M * G)) ^ (1 / 2 : ℝ) :=
            Real.rpow_le_rpow (by positivity) hsum (by norm_num)
          have h2 : (2 * (v + M * G)) ^ (1 / 2 : ℝ) =
              (2 : ℝ) ^ (1 / 2 : ℝ) * (v + M * G) ^ (1 / 2 : ℝ) :=
            Real.mul_rpow (by norm_num) (by positivity)
          have h3 : (v + M * G) ^ (1 / 2 : ℝ) ≤ v ^ (1 / 2 : ℝ) + (M * G) ^ (1 / 2 : ℝ) :=
            hsqrt_add _ _ hvpos.le (by positivity)
          rw [h2] at h1
          exact h1.trans (mul_le_mul_of_nonneg_left h3 (Real.rpow_nonneg (by norm_num) _))
        have hlin : hi + v ≤ 2 * v := by linarith [hv']
        have hprod : Ctail * (hi + v) * (hi + v + 2 * M * G) ^ (1 / 2 : ℝ) ≤
            Ctail * (2 * v) * ((2 : ℝ) ^ (1 / 2 : ℝ) * (v ^ (1 / 2 : ℝ) + (M * G) ^ (1 / 2 : ℝ))) := by
          have hX0 : 0 ≤ (hi + v + 2 * M * G) ^ (1 / 2 : ℝ) := Real.rpow_nonneg (by positivity) _
          have hv0 : 0 ≤ 2 * v := by linarith [hvpos]
          calc Ctail * (hi + v) * (hi + v + 2 * M * G) ^ (1 / 2 : ℝ)
              = Ctail * ((hi + v) * (hi + v + 2 * M * G) ^ (1 / 2 : ℝ)) := by ring
            _ ≤ Ctail * ((2 * v) * (hi + v + 2 * M * G) ^ (1 / 2 : ℝ)) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hlin hX0) hCtail0
            _ ≤ Ctail * ((2 * v) * ((2 : ℝ) ^ (1 / 2 : ℝ) * (v ^ (1 / 2 : ℝ) + (M * G) ^ (1 / 2 : ℝ)))) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsq1 hv0) hCtail0
            _ = Ctail * (2 * v) * ((2 : ℝ) ^ (1 / 2 : ℝ) * (v ^ (1 / 2 : ℝ) + (M * G) ^ (1 / 2 : ℝ))) := by ring
        have hdiv0 : 0 ≤ CD / v ^ 3 := div_nonneg hCD0 (by positivity)
        have hvpow1 : v ^ (-(3 / 2 : ℝ)) = v ^ (1 / 2 : ℝ) / v ^ 2 := by
          have h2 : v ^ (2 : ℝ) = v ^ 2 := by
            rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
          rw [← h2, ← Real.rpow_sub hvpos]
          congr 1
          ring
        have hvpow2 : v ^ (-(2 : ℝ)) = (1 : ℝ) / v ^ 2 := by
          rw [Real.rpow_neg hvpos.le, ← Real.rpow_natCast v 2]
          simp [one_div]
        have heq : (CD / v ^ 3) * (Ctail * (2 * v) *
              ((2 : ℝ) ^ (1 / 2 : ℝ) * (v ^ (1 / 2 : ℝ) + (M * G) ^ (1 / 2 : ℝ))))
            = CD * Ctail * (2 : ℝ) ^ (3 / 2 : ℝ) *
                (v ^ (-(3 / 2 : ℝ)) + (M * G) ^ (1 / 2 : ℝ) * v ^ (-(2 : ℝ))) := by
          have h232 : (2 : ℝ) ^ (3 / 2 : ℝ) = (2 : ℝ) * (2 : ℝ) ^ (1 / 2 : ℝ) := by
            rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by ring, Real.rpow_add (by norm_num)]
            norm_num
          rw [h232, hvpow1, hvpow2]
          field_simp [hvpos.ne'] <;> ring
        calc (CD / v ^ 3) * (Ctail * (hi + v) * (hi + v + 2 * M * G) ^ (1 / 2 : ℝ))
            ≤ (CD / v ^ 3) * (Ctail * (2 * v) *
                ((2 : ℝ) ^ (1 / 2 : ℝ) * (v ^ (1 / 2 : ℝ) + (M * G) ^ (1 / 2 : ℝ)))) :=
              mul_le_mul_of_nonneg_left hprod hdiv0
          _ = _ := heq
      have hle := MeasureTheory.integral_mono_of_nonneg
        (f := Hfun)
        (g := fun v : ℝ => CD * Ctail * (2 : ℝ) ^ (3 / 2 : ℝ) *
          (v ^ (-(3 / 2 : ℝ)) + (M * G) ^ (1 / 2 : ℝ) * v ^ (-(2 : ℝ))))
        (Filter.Eventually.of_forall hHfun0) hmaj (by
          filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with v hv
          exact hpoint v hv)
      have hint1 : (∫ v in Set.Ioi hi, v ^ (-(3 / 2 : ℝ))) = 2 * hi ^ (-(1 / 2 : ℝ)) := by
        rw [integral_Ioi_rpow_of_lt (by norm_num) (by linarith [hhi1])]
        have hexp : (-(3 / 2 : ℝ) + 1) = -(1 / 2 : ℝ) := by ring
        rw [hexp]
        field_simp <;> ring
      have hint2 : (∫ v in Set.Ioi hi, v ^ (-(2 : ℝ))) = hi ^ (-(1 : ℝ)) := by
        rw [integral_Ioi_rpow_of_lt (by norm_num) (by linarith [hhi1])]
        have hexp : (-(2 : ℝ) + 1) = -(1 : ℝ) := by ring
        rw [hexp]
        ring
      calc (∫ v in Set.Ioi hi, Hfun v)
          ≤ ∫ v in Set.Ioi hi, CD * Ctail * (2 : ℝ) ^ (3 / 2 : ℝ) *
              (v ^ (-(3 / 2 : ℝ)) + (M * G) ^ (1 / 2 : ℝ) * v ^ (-(2 : ℝ))) := hle
        _ = CD * Ctail * (2 : ℝ) ^ (3 / 2 : ℝ) *
              ((∫ v in Set.Ioi hi, v ^ (-(3 / 2 : ℝ))) +
                (M * G) ^ (1 / 2 : ℝ) * ∫ v in Set.Ioi hi, v ^ (-(2 : ℝ))) := by
            rw [MeasureTheory.integral_const_mul]
            congr 1
            rw [MeasureTheory.integral_add hI1int (hI2int.const_mul _),
              MeasureTheory.integral_const_mul]
        _ = CD * Ctail * (2 : ℝ) ^ (3 / 2 : ℝ) *
              (2 * hi ^ (-(1 / 2 : ℝ)) + (M * G) ^ (1 / 2 : ℝ) * hi ^ (-(1 : ℝ))) := by
            rw [hint1, hint2]
    calc (∫ v in (Set.Icc (-hi) hi)ᶜ, Hfun v)
        ≤ ∫ v in (Set.Iic (-hi) ∪ Set.Ioi hi), Hfun v := hmono
      _ = (∫ v in Set.Iic (-hi), Hfun v) + (∫ v in Set.Ioi hi, Hfun v) := hunion
      _ = 2 * ∫ v in Set.Ioi hi, Hfun v := by rw [hIic_eq]; ring
      _ ≤ 2 * (CD * Ctail * (2 : ℝ) ^ (3 / 2 : ℝ) *
            (2 * hi ^ (-(1 / 2 : ℝ)) + (M * G) ^ (1 / 2 : ℝ) * hi ^ (-(1 : ℝ)))) := by
          linarith [hIoi_bound]
      _ = CD * Ctail * (2 : ℝ) ^ (5 / 2 : ℝ) *
            (2 * hi ^ (-(1 / 2 : ℝ)) + (M * G) ^ (1 / 2 : ℝ) / hi) := by
          have hpow : (2 : ℝ) ^ (5 / 2 : ℝ) = 2 * (2 : ℝ) ^ (3 / 2 : ℝ) := by
            rw [show (5 / 2 : ℝ) = 1 + 3 / 2 by ring, Real.rpow_add (by norm_num)]
            norm_num
          have hhi : hi ^ (-(1 : ℝ)) = 1 / hi := by
            rw [Real.rpow_neg (by linarith [hhi1] : (0 : ℝ) ≤ hi), Real.rpow_one, one_div]
          rw [hpow, hhi]
          ring
  have hScont : Continuous (fun t : ℝ => ‖∑ k ∈ Finset.Ioc ⌊x / 2⌋₊ ⌊2 * x⌋₊,
      (section4Block ε m n a b x k : ℂ) * χ (k : ZMod q) / (k : ℂ) ^ Thm4.half t‖) := by
    apply Continuous.norm
    apply continuous_finset_sum
    intro k hk
    have hkpos : 1 ≤ k := by
      have h1 := (Finset.mem_Ioc.mp hk).1
      have h2 : 1 ≤ ⌊x / 2⌋₊ := Nat.le_floor (by push_cast; linarith)
      omega
    have hkC : (k : ℂ) ≠ 0 := by
      have : k ≠ 0 := by omega
      exact_mod_cast this
    have hpow : Continuous (fun t : ℝ => ((k : ℂ) ^ (-(Thm4.half t)))) :=
      Continuous.const_cpow hhalf_cont.neg (Or.inl hkC)
    have heq : (fun t : ℝ => (section4Block ε m n a b x k : ℂ) * χ (k : ZMod q) / (k : ℂ) ^ Thm4.half t)
        = fun t => ((section4Block ε m n a b x k : ℂ) * χ (k : ZMod q)) * ((k : ℂ) ^ (-(Thm4.half t))) := by
      funext t
      rw [div_eq_mul_inv, Complex.cpow_neg]
    rw [heq]
    exact continuous_const.mul hpow
  have hnorm_bound : ∀ t ∈ Set.Icc lo hi,
      ‖∑ k ∈ Finset.Ioc ⌊x / 2⌋₊ ⌊2 * x⌋₊,
          (section4Block ε m n a b x k : ℂ) * χ (k : ZMod q) / (k : ℂ) ^ Thm4.half t‖
      ≤ ‖Qf t‖ + (1 / (2 * Real.pi)) * ∫ v : ℝ, ‖Gv t v‖ := by
    intro t ht
    rw [hSrep t ht.1 ht.2]
    have hpipos : (0 : ℝ) < 1 / (2 * Real.pi) := by positivity
    calc ‖Qf t + (1 / (2 * Real.pi) : ℂ) * ∫ v : ℝ, Gv t v‖
        ≤ ‖Qf t‖ + ‖(1 / (2 * Real.pi) : ℂ) * ∫ v : ℝ, Gv t v‖ := norm_add_le _ _
      _ = ‖Qf t‖ + (1 / (2 * Real.pi)) * ‖∫ v : ℝ, Gv t v‖ := by
          have hc : (1 / (2 * Real.pi) : ℂ) = ((1 / (2 * Real.pi) : ℝ) : ℂ) := by push_cast; ring
          have hm : ‖((1 / (2 * Real.pi) : ℝ) : ℂ) * ∫ v : ℝ, Gv t v‖ =
              ‖((1 / (2 * Real.pi) : ℝ) : ℂ)‖ * ‖∫ v : ℝ, Gv t v‖ := norm_mul _ _
          have hn : ‖((1 / (2 * Real.pi) : ℝ) : ℂ)‖ = 1 / (2 * Real.pi) := by
            rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hpipos]
          rw [hc, hm, hn]
      _ ≤ ‖Qf t‖ + (1 / (2 * Real.pi)) * (∫ v : ℝ, ‖Gv t v‖) := by
          gcongr
          exact MeasureTheory.norm_integral_le_integral_norm (Gv t)
  have hQcont2 : Continuous (fun t : ℝ => ‖Qf t‖) := by
    have hWcont : Continuous (fun t : ℝ => W (1 - Thm4.half t)) := by
      have h : Continuous (fun t : ℝ => mellin (fun y : ℝ => (taper 1 y : ℂ)) (1 - Thm4.half t)) :=
        Continuous.comp' (g := fun u : ℂ => mellin (fun y : ℝ => (taper 1 y : ℂ)) u)
          (f := fun t : ℝ => 1 - Thm4.half t)
          taper1_mellin_differentiable.continuous (continuous_const.sub hhalf_cont)
      simpa [W] using h
    have hXcont : Continuous (fun t : ℝ => (x : ℂ) ^ (1 - Thm4.half t)) := by
      refine Continuous.const_cpow (continuous_const.sub hhalf_cont) (Or.inl ?_)
      exact Complex.ofReal_ne_zero.mpr hx0.ne'
    apply Continuous.norm
    simp only [Qf]
    exact (((continuous_const.mul hWcont).mul hXcont).mul continuous_const)
  have hcont_W2 : Continuous (fun p : ℝ × ℝ => W ((p.2 : ℂ) * I)) := by
    have h : Continuous (fun p : ℝ × ℝ => mellin (fun y : ℝ => (taper 1 y : ℂ)) ((p.2 : ℂ) * I)) :=
      Continuous.comp' (g := fun u : ℂ => mellin (fun y : ℝ => (taper 1 y : ℂ)) u)
        (f := fun p : ℝ × ℝ => (p.2 : ℂ) * I)
        taper1_mellin_differentiable.continuous
        ((Complex.continuous_ofReal.comp continuous_snd).mul continuous_const)
    simpa [W] using h
  have hcont_x2 : Continuous (fun p : ℝ × ℝ => (x : ℂ) ^ ((p.2 : ℂ) * I)) :=
    Continuous.const_cpow ((Complex.continuous_ofReal.comp continuous_snd).mul continuous_const)
      (Or.inl (Complex.ofReal_ne_zero.mpr hx0.ne'))
  have hcont_L2 : Continuous (fun p : ℝ × ℝ => χ.LFunction (Thm4.half p.1 + (p.2 : ℂ) * I)) := by
    apply continuous_iff_continuousAt.mpr
    intro p
    have hne : Thm4.half p.1 + (p.2 : ℂ) * I ≠ 1 := by
      intro h
      have hre := congrArg Complex.re h
      unfold Thm4.half at hre
      simp at hre
    have hd : DifferentiableAt ℂ (DirichletCharacter.LFunction χ) (Thm4.half p.1 + (p.2 : ℂ) * I) :=
      DirichletCharacter.differentiableAt_LFunction χ _ (Or.inl hne)
    have hinner : Continuous (fun p : ℝ × ℝ => Thm4.half p.1 + (p.2 : ℂ) * I) := by
      unfold Thm4.half
      exact (continuous_const.add ((Complex.continuous_ofReal.comp continuous_fst).mul continuous_const)).add
        ((Complex.continuous_ofReal.comp continuous_snd).mul continuous_const)
    exact ContinuousAt.comp (g := DirichletCharacter.LFunction χ)
      (f := fun p : ℝ × ℝ => Thm4.half p.1 + (p.2 : ℂ) * I)
      hd.continuousAt hinner.continuousAt
  have hcont_P2 : Continuous (fun p : ℝ × ℝ => Pfun (Thm4.half p.1 + (p.2 : ℂ) * I)) := by
    have hlin : Continuous (fun p : ℝ × ℝ => -(Thm4.half p.1 + (p.2 : ℂ) * I)) := by
      unfold Thm4.half
      exact ((continuous_const.add ((Complex.continuous_ofReal.comp continuous_fst).mul continuous_const)).add
        ((Complex.continuous_ofReal.comp continuous_snd).mul continuous_const)).neg
    simp only [Pfun]
    apply continuous_finset_sum
    intro p' hp'
    refine Continuous.mul continuous_const ?_
    refine Continuous.const_cpow hlin ?_
    exact Or.inl (by
      have hsp := hsp_pos p' hp'
      exact_mod_cast (Nat.pos_iff_ne_zero.mp hsp))
  have hGv_cont : Continuous (fun p : ℝ × ℝ => ‖Gv p.1 p.2‖) := by
    apply Continuous.norm
    simp only [Gv]
    exact (((hcont_W2.mul hcont_x2).mul hcont_L2).mul hcont_P2)
  let μ : MeasureTheory.Measure ℝ := volume.restrict (Set.Ioc lo hi)
  have hGvInt : Integrable (Function.uncurry (fun t v : ℝ => ‖Gv t v‖)) (μ.prod volume) := by
    have hmeas : AEStronglyMeasurable (Function.uncurry (fun t v : ℝ => ‖Gv t v‖)) (μ.prod volume) :=
      hGv_cont.aestronglyMeasurable
    have hmaj : Integrable (fun p : ℝ × ℝ => Cdom * (1 + |p.2|) ^ (-(3 / 2 : ℝ))) (μ.prod volume) :=
      (MeasureTheory.integrable_const (μ := μ) Cdom).mul_prod integrable_one_add_abs_rpow
    refine hmaj.mono' hmeas ?_
    have hae : ∀ᵐ p ∂(μ.prod (volume : MeasureTheory.Measure ℝ)), p.1 ∈ Set.Ioc lo hi := by
      rw [MeasureTheory.ae_iff]
      have h0 : μ (Set.Ioc lo hi)ᶜ = 0 := by
        rw [show μ = volume.restrict (Set.Ioc lo hi) from rfl,
          MeasureTheory.Measure.restrict_apply measurableSet_Ioc.compl]
        have hne : (Set.Ioc lo hi)ᶜ ∩ Set.Ioc lo hi = (∅ : Set ℝ) := by
          ext x; simp
        rw [hne, measure_empty]
      have hsub : {p : ℝ × ℝ | ¬p.1 ∈ Set.Ioc lo hi} ⊆ (Set.Ioc lo hi)ᶜ ×ˢ Set.univ := by
        intro p hp
        simp only [Set.mem_setOf_eq, Set.mem_compl_iff] at hp
        exact ⟨hp, Set.mem_univ _⟩
      have hnull : (μ.prod (volume : MeasureTheory.Measure ℝ)) ((Set.Ioc lo hi)ᶜ ×ˢ Set.univ) = 0 := by
        rw [MeasureTheory.Measure.prod_prod]
        simp [h0]
      exact measure_mono_null hsub hnull
    filter_upwards [hae] with p hp
    have hbd := hGv_bound p.1 hp.1 hp.2 p.2
    simpa [Function.uncurry, Real.norm_eq_abs] using hbd
  have hQfInt : Integrable (fun t : ℝ => ‖Qf t‖) μ := hQcont2.integrableOn_Ioc
  have hJint : Integrable (fun t : ℝ => ∫ v : ℝ, ‖Gv t v‖) μ := hGvInt.integral_prod_left
  have hswap : (∫ t, (∫ v : ℝ, ‖Gv t v‖) ∂μ) = ∫ v : ℝ, (∫ t, ‖Gv t v‖ ∂μ) :=
    MeasureTheory.integral_integral_swap hGvInt
  have hInt_le : (∫ t in lo..hi, ‖∑ k ∈ Finset.Ioc ⌊x / 2⌋₊ ⌊2 * x⌋₊,
        (section4Block ε m n a b x k : ℂ) * χ (k : ZMod q) / (k : ℂ) ^ Thm4.half t‖) ≤
      (∫ t in lo..hi, ‖Qf t‖) + (1 / (2 * Real.pi)) * ∫ v : ℝ, (∫ t, ‖Gv t v‖ ∂μ) := by
    have hgint : Integrable (fun t : ℝ => ‖Qf t‖ + (1 / (2 * Real.pi)) * ∫ v : ℝ, ‖Gv t v‖) μ :=
      hQfInt.add (hJint.const_mul _)
    have hmono : (∫ t, ‖∑ k ∈ Finset.Ioc ⌊x / 2⌋₊ ⌊2 * x⌋₊,
          (section4Block ε m n a b x k : ℂ) * χ (k : ZMod q) / (k : ℂ) ^ Thm4.half t‖ ∂μ) ≤
        ∫ t, (‖Qf t‖ + (1 / (2 * Real.pi)) * ∫ v : ℝ, ‖Gv t v‖) ∂μ := by
      apply MeasureTheory.integral_mono_of_nonneg
      · filter_upwards with t
        exact norm_nonneg _
      · exact hgint
      · filter_upwards [self_mem_ae_restrict measurableSet_Ioc] with t ht
        exact hnorm_bound t ⟨le_of_lt ht.1, ht.2⟩
    rw [MeasureTheory.integral_add hQfInt (hJint.const_mul _), MeasureTheory.integral_const_mul] at hmono
    have hconv : (∫ t in lo..hi, ‖∑ k ∈ Finset.Ioc ⌊x / 2⌋₊ ⌊2 * x⌋₊,
          (section4Block ε m n a b x k : ℂ) * χ (k : ZMod q) / (k : ℂ) ^ Thm4.half t‖) =
        ∫ t, ‖∑ k ∈ Finset.Ioc ⌊x / 2⌋₊ ⌊2 * x⌋₊,
          (section4Block ε m n a b x k : ℂ) * χ (k : ZMod q) / (k : ℂ) ^ Thm4.half t‖ ∂μ := by
      rw [intervalIntegral.integral_of_le horder]
    have hconv2 : (∫ t in lo..hi, ‖Qf t‖) = ∫ t, ‖Qf t‖ ∂μ := by
      rw [intervalIntegral.integral_of_le horder]
    rw [← hconv, ← hconv2, hswap] at hmono
    exact hmono
  have hinner_v : ∀ v : ℝ, (∫ t, ‖Gv t v‖ ∂μ) ≤ ‖W ((v : ℂ) * I)‖ * Ifun (hi + |v|) := by
    intro v
    have hPcont : Continuous (fun s : ℝ => Pfun (Thm4.half s)) := by
      have h := hMfun_cont.mul hNfun_cont
      have heq : (fun s : ℝ => Pfun (Thm4.half s)) = fun s : ℝ => Mfun (Thm4.half s) * Nfun (Thm4.half s) := by
        funext s
        exact hfac (Thm4.half s)
      rw [heq]
      exact h
    have hgcont : Continuous (fun s : ℝ => ‖Pfun (Thm4.half s)‖ * ‖χ.LFunction (Thm4.half s)‖) :=
      hPcont.norm.mul hLfun_cont.norm
    have hgnonneg : ∀ s : ℝ, 0 ≤ ‖Pfun (Thm4.half s)‖ * ‖χ.LFunction (Thm4.half s)‖ :=
      fun s => by positivity
    have hrew : (∫ t, ‖Gv t v‖ ∂μ) = ∫ t in lo..hi, ‖Gv t v‖ := by
      rw [intervalIntegral.integral_of_le horder]
    rw [hrew]
    have hpt : ∀ t ∈ Set.Icc lo hi, ‖Gv t v‖ =
        ‖W ((v : ℂ) * I)‖ * (‖Pfun (Thm4.half (t + v))‖ * ‖χ.LFunction (Thm4.half (t + v))‖) := by
      intro t ht
      have hhalfadd : Thm4.half t + (v : ℂ) * I = Thm4.half (t + v) := by
        unfold Thm4.half
        push_cast
        ring
      have hxnorm : ‖(x : ℂ) ^ ((v : ℂ) * I)‖ = 1 := by
        rw [Complex.norm_cpow_eq_rpow_re_of_pos hx0]
        simp
      simp only [Gv]
      rw [hhalfadd, norm_mul, norm_mul, norm_mul, hxnorm]
      ring
    have hstep1 : (∫ t in lo..hi, ‖Gv t v‖) =
        ‖W ((v : ℂ) * I)‖ * ∫ t in lo..hi,
          (‖Pfun (Thm4.half (t + v))‖ * ‖χ.LFunction (Thm4.half (t + v))‖) := by
      calc (∫ t in lo..hi, ‖Gv t v‖)
          = ∫ t in lo..hi, (‖W ((v : ℂ) * I)‖ *
              (‖Pfun (Thm4.half (t + v))‖ * ‖χ.LFunction (Thm4.half (t + v))‖)) := by
              apply intervalIntegral.integral_congr
              intro t ht
              rw [Set.uIcc_of_le horder] at ht
              exact hpt t ht
        _ = _ := by rw [intervalIntegral.integral_const_mul]
    rw [hstep1]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    have hcomp : (∫ t in lo..hi,
          (‖Pfun (Thm4.half (t + v))‖ * ‖χ.LFunction (Thm4.half (t + v))‖)) =
        ∫ s in (lo + v)..(hi + v),
          (‖Pfun (Thm4.half s)‖ * ‖χ.LFunction (Thm4.half s)‖) := by
      rw [intervalIntegral.integral_comp_add_right
        (f := fun s : ℝ => ‖Pfun (Thm4.half s)‖ * ‖χ.LFunction (Thm4.half s)‖) v]
    rw [hcomp]
    have hca : -(hi + |v|) ≤ lo + v := by
      have hv1 : -|v| ≤ v := neg_abs_le v
      linarith [hlo_pos, hhi1, hv1]
    have hbd : hi + v ≤ hi + |v| := by linarith [le_abs_self v]
    have hint_g : IntervalIntegrable (fun s : ℝ => ‖Pfun (Thm4.half s)‖ * ‖χ.LFunction (Thm4.half s)‖)
        volume (-(hi + |v|)) (hi + |v|) := hgcont.intervalIntegrable (μ := volume) _ _
    have hsub := intervalIntegral.integral_mono_interval hca (by linarith [horder]) hbd
      (Filter.Eventually.of_forall hgnonneg) hint_g
    simpa only [Ifun] using hsub
  -- log absorption for the main region
  have hlog_abs_main : x ^ (-(ε / 8) : ℝ) * (1 + L) ^ (2 * K) * L ^ (B4 / 4) * L ^ (A / 4) ≤ L ^ (-A) := by
    have hLA_pos : 0 < L ^ A := Real.rpow_pos_of_pos (by linarith : (0 : ℝ) < L) A
    have hX : x ^ (-(ε / 8) : ℝ) * (1 + L) ^ (2 * K) * L ^ (B4 / 4) * L ^ (A / 4) * L ^ A ≤ 1 := by
      have heq : x ^ (-(ε / 8) : ℝ) * (1 + L) ^ (2 * K) * L ^ (B4 / 4) * L ^ (A / 4) * L ^ A
          = x ^ (-(ε / 8) : ℝ) * ((1 + L) ^ (2 * K) * L ^ (B4 / 4 + 5 * A / 4)) := by
        rw [show B4 / 4 + 5 * A / 4 = (B4 / 4 + A / 4) + A by ring,
          Real.rpow_add (by linarith : (0 : ℝ) < L), Real.rpow_add (by linarith : (0 : ℝ) < L)]
        ring
      rw [heq]
      have hB4A0 : 0 ≤ B4 / 4 + 5 * A / 4 := by linarith [hB40, hA]
      have hNp_le : 2 * (K : ℝ) + (B4 / 4 + 5 * A / 4) ≤ 20 * K + 20 * B4 + 20 * A + 1000 := by
        have hK0 : (0 : ℝ) ≤ (K : ℝ) := Nat.cast_nonneg K
        nlinarith only [hK0, hB40, hA]
      have h2 : L ^ (B4 / 4 + 5 * A / 4) ≤ (1 + L) ^ (B4 / 4 + 5 * A / 4) :=
        Real.rpow_le_rpow (by linarith) (by linarith) hB4A0
      have h3 : (1 + L) ^ (2 * K) * (1 + L) ^ (B4 / 4 + 5 * A / 4) =
          (1 + L) ^ (2 * (K : ℝ) + (B4 / 4 + 5 * A / 4)) := by
        rw [← Real.rpow_natCast (1 + L) (2 * K),
          ← Real.rpow_add (by linarith : (0 : ℝ) < 1 + L)]
        congr 1
        push_cast
        ring
      have h4 : (1 + L) ^ (2 * (K : ℝ) + (B4 / 4 + 5 * A / 4)) ≤
          (1 + L) ^ (20 * K + 20 * B4 + 20 * A + 1000 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith) hNp_le
      have h5 : (1 + L) ^ (2 * K) * L ^ (B4 / 4 + 5 * A / 4) ≤ x ^ (ε / 8 : ℝ) := by
        calc (1 + L) ^ (2 * K) * L ^ (B4 / 4 + 5 * A / 4)
            ≤ (1 + L) ^ (2 * K) * (1 + L) ^ (B4 / 4 + 5 * A / 4) :=
              mul_le_mul_of_nonneg_left h2 (by positivity)
          _ = _ := h3
          _ ≤ _ := h4
          _ ≤ x ^ (ε / 8 : ℝ) := hxpow
      calc x ^ (-(ε / 8) : ℝ) * ((1 + L) ^ (2 * K) * L ^ (B4 / 4 + 5 * A / 4))
          ≤ x ^ (-(ε / 8) : ℝ) * x ^ (ε / 8 : ℝ) :=
            mul_le_mul_of_nonneg_left h5 (Real.rpow_nonneg hx0.le _)
        _ = 1 := by
            rw [← Real.rpow_add hx0]
            have hz : -(ε / 8) + ε / 8 = 0 := by ring
            rw [hz, Real.rpow_zero]
    have hLA_eq : L ^ (-A) = 1 / L ^ A := by
      rw [Real.rpow_neg (by linarith), one_div]
    rw [hLA_eq, le_div_iff₀ hLA_pos]
    exact hX
  -- main region absorption
  have hmain_abs : (1 / (2 * Real.pi)) * (4 * CW * Bmain) ≤ C0 * x ^ (1 / 2 : ℝ) * L ^ (-A) / 4 := by
    have hBbase_pow : Bbase ^ (2 * K) = 10 ^ (2 * K) * (1 + L) ^ (2 * K) := by
      dsimp only [Bbase]
      rw [mul_pow]
    have hq14 : (q : ℝ) ^ (1 / 4 : ℝ) ≤ L ^ (A / 4) := by
      calc (q : ℝ) ^ (1 / 4 : ℝ) ≤ (L ^ A) ^ (1 / 4 : ℝ) :=
            Real.rpow_le_rpow (Nat.cast_nonneg q) hqlog (by norm_num)
        _ = L ^ (A / 4) := by
            rw [← Real.rpow_mul (by linarith)]
            congr 1
            ring
    have hfactor : (1 / (2 * Real.pi)) * (4 * CW * Bmain) =
        ((8 / Real.pi) * (2 * Real.pi ^ 3) ^ (3 / 4 : ℝ) * C4 ^ (1 / 4 : ℝ) * CW * 10 ^ (2 * K)) *
          ((q : ℝ) ^ (1 / 4 : ℝ) * x ^ (1 / 2 - ε / 8 : ℝ) * (1 + L) ^ (2 * K) * L ^ (B4 / 4)) := by
      simp only [Bmain]
      rw [hBbase_pow]
      field_simp <;> ring
    rw [hfactor]
    have hmain_log : (q : ℝ) ^ (1 / 4 : ℝ) * x ^ (1 / 2 - ε / 8 : ℝ) *
        (1 + L) ^ (2 * K) * L ^ (B4 / 4) ≤ x ^ (1 / 2 : ℝ) * L ^ (-A) := by
      have hxsplit : x ^ (1 / 2 - ε / 8 : ℝ) = x ^ (1 / 2 : ℝ) * x ^ (-(ε / 8) : ℝ) := by
        rw [← Real.rpow_add hx0, sub_eq_add_neg]
      calc (q : ℝ) ^ (1 / 4 : ℝ) * x ^ (1 / 2 - ε / 8 : ℝ) * (1 + L) ^ (2 * K) * L ^ (B4 / 4)
          ≤ L ^ (A / 4) * (x ^ (1 / 2 : ℝ) * x ^ (-(ε / 8) : ℝ)) * (1 + L) ^ (2 * K) * L ^ (B4 / 4) := by
            rw [hxsplit]
            gcongr
        _ = x ^ (1 / 2 : ℝ) * (x ^ (-(ε / 8) : ℝ) * (1 + L) ^ (2 * K) * L ^ (B4 / 4) * L ^ (A / 4)) := by ring
        _ ≤ x ^ (1 / 2 : ℝ) * L ^ (-A) :=
            mul_le_mul_of_nonneg_left hlog_abs_main (Real.rpow_nonneg hx0.le _)
    have hconst_le : ((8 / Real.pi) * (2 * Real.pi ^ 3) ^ (3 / 4 : ℝ) * C4 ^ (1 / 4 : ℝ) * CW * 10 ^ (2 * K))
        ≤ C0 / 4 := by
      have hS : 1 ≤ 1 + CW + CD + C4 + CL := by linarith [hCW0, hCD0, hC40, hCLpos.le]
      have hCW_S : CW ≤ 1 + CW + CD + C4 + CL := by linarith [hCD0, hC40, hCLpos.le]
      have hC4_S : C4 ^ (1 / 4 : ℝ) ≤ 1 + CW + CD + C4 + CL := by
        have h1 : C4 ^ (1 / 4 : ℝ) ≤ 1 + C4 := by
          rcases le_total 1 C4 with h | h
          · calc C4 ^ (1 / 4 : ℝ) ≤ C4 ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le h (by norm_num)
              _ = C4 := Real.rpow_one _
              _ ≤ 1 + C4 := by linarith
          · have hle1 : C4 ^ (1 / 4 : ℝ) ≤ 1 := by
              calc C4 ^ (1 / 4 : ℝ) ≤ (1 : ℝ) ^ (1 / 4 : ℝ) := Real.rpow_le_rpow hC40.le h (by norm_num)
                _ = 1 := Real.one_rpow _
            linarith
        linarith [hCD0, hCW0, hCLpos.le]
      have hprod : C4 ^ (1 / 4 : ℝ) * CW ≤ (1 + CW + CD + C4 + CL) ^ 4 := by
        have hS0 : 0 ≤ 1 + CW + CD + C4 + CL := by linarith
        have h2 : C4 ^ (1 / 4 : ℝ) * CW ≤ (1 + CW + CD + C4 + CL) ^ 2 := by
          have := mul_le_mul hC4_S hCW_S (by linarith) hS0
          simpa [sq] using this
        have h3 : (1 + CW + CD + C4 + CL) ^ 2 ≤ (1 + CW + CD + C4 + CL) ^ 4 := by
          have := pow_le_pow_right₀ hS (show 2 ≤ 4 by norm_num)
          simpa using this
        exact h2.trans h3
      have h83 : (8 : ℝ) / Real.pi ≤ 3 := by
        rw [div_le_iff₀ Real.pi_pos]
        linarith [Real.pi_gt_three]
      have h2π3 : 2 * Real.pi ^ 3 ≤ 128 := by
        have h := Real.pi_lt_four
        have h3 : Real.pi ^ 3 ≤ 4 ^ 3 := pow_le_pow_left₀ Real.pi_pos.le h.le 3
        norm_num at h3 ⊢
        linarith
      have hpow64 : (2 * Real.pi ^ 3) ^ (3 / 4 : ℝ) ≤ 64 := by
        have h1 : (2 * Real.pi ^ 3) ^ (3 / 4 : ℝ) ≤ (128 : ℝ) ^ (3 / 4 : ℝ) :=
          Real.rpow_le_rpow (by positivity) h2π3 (by norm_num)
        have h2 : (128 : ℝ) ^ (3 / 4 : ℝ) ≤ ((4 : ℝ) ^ 4) ^ (3 / 4 : ℝ) :=
          Real.rpow_le_rpow (by norm_num) (by norm_num) (by norm_num)
        have h3 : ((4 : ℝ) ^ 4) ^ (3 / 4 : ℝ) = 64 := by
          rw [← Real.rpow_natCast (4 : ℝ) 4, ← Real.rpow_mul (by norm_num)]
          norm_num
        linarith
      have hN0 : (8 / Real.pi) * (2 * Real.pi ^ 3) ^ (3 / 4 : ℝ) ≤ 192 := by
        calc (8 / Real.pi) * (2 * Real.pi ^ 3) ^ (3 / 4 : ℝ)
            ≤ 3 * 64 := mul_le_mul h83 hpow64 (Real.rpow_nonneg (by positivity) _) (by norm_num)
          _ = 192 := by norm_num
      have h10K21 : (10 : ℝ) ^ 21 ≤ (10 : ℝ) ^ K := pow_le_pow_right₀ (by norm_num) hK21
      have hpi4ge : (256 : ℝ) ≤ (1 + Real.pi) ^ 4 := by
        have hpi : (4 : ℝ) ≤ 1 + Real.pi := by linarith [Real.pi_gt_three]
        calc (256 : ℝ) = (4 : ℝ) ^ 4 := by norm_num
          _ ≤ (1 + Real.pi) ^ 4 := pow_le_pow_left₀ (by norm_num) hpi 4
      have h1000 : (10 : ℝ) ^ (3 * K) = (1000 : ℝ) ^ K := by
        rw [show (1000 : ℝ) = 10 ^ 3 by norm_num, ← pow_mul]
      have hnum : (8 / Real.pi) * (2 * Real.pi ^ 3) ^ (3 / 4 : ℝ) * 10 ^ (2 * K) ≤
          (1000 : ℝ) ^ K * (1 + Real.pi) ^ 4 / 4 := by
        have hmul1 : (8 / Real.pi) * (2 * Real.pi ^ 3) ^ (3 / 4 : ℝ) * 10 ^ (2 * K) ≤
            192 * 10 ^ (2 * K) := mul_le_mul_of_nonneg_right hN0 (by positivity)
        have hmul2 : (192 : ℝ) * 10 ^ (2 * K) ≤ (1000 : ℝ) ^ K * (1 + Real.pi) ^ 4 / 4 := by
          have h1 : (192 : ℝ) * 4 ≤ 10 ^ 21 := by norm_num
          have h2 : (10 : ℝ) ^ 21 * 10 ^ (2 * K) ≤ 10 ^ K * 10 ^ (2 * K) :=
            mul_le_mul_of_nonneg_right h10K21 (by positivity)
          have h3 : (10 : ℝ) ^ K * 10 ^ (2 * K) = 10 ^ (3 * K) := by
            rw [← pow_add]
            congr 1
            ring
          have h4 : (192 : ℝ) * 10 ^ (2 * K) * 4 ≤ 10 ^ K * 10 ^ (2 * K) := by
            calc (192 : ℝ) * 10 ^ (2 * K) * 4 = (192 * 4) * 10 ^ (2 * K) := by ring
              _ ≤ 10 ^ 21 * 10 ^ (2 * K) := mul_le_mul_of_nonneg_right h1 (by positivity)
              _ ≤ 10 ^ K * 10 ^ (2 * K) := h2
          have h5 : (192 : ℝ) * 10 ^ (2 * K) ≤ 10 ^ (3 * K) := by
            rw [← h3]
            have hpos : (0 : ℝ) ≤ 192 * 10 ^ (2 * K) := by positivity
            linarith [h4, hpos]
          rw [h1000] at h5
          have h6 : 0 ≤ (1000 : ℝ) ^ K := by positivity
          nlinarith only [h5, h6, hpi4ge]
        exact hmul1.trans hmul2
      calc (8 / Real.pi) * (2 * Real.pi ^ 3) ^ (3 / 4 : ℝ) * C4 ^ (1 / 4 : ℝ) * CW * 10 ^ (2 * K)
          = ((8 / Real.pi) * (2 * Real.pi ^ 3) ^ (3 / 4 : ℝ) * 10 ^ (2 * K)) * (C4 ^ (1 / 4 : ℝ) * CW) := by ring
        _ ≤ ((1000 : ℝ) ^ K * (1 + Real.pi) ^ 4 / 4) * (1 + CW + CD + C4 + CL) ^ 4 := by
            apply mul_le_mul hnum hprod (by positivity) (by positivity)
        _ = C0 / 4 := by
            dsimp only [C0]
            ring
    calc ((8 / Real.pi) * (2 * Real.pi ^ 3) ^ (3 / 4 : ℝ) * C4 ^ (1 / 4 : ℝ) * CW * 10 ^ (2 * K)) *
          ((q : ℝ) ^ (1 / 4 : ℝ) * x ^ (1 / 2 - ε / 8 : ℝ) * (1 + L) ^ (2 * K) * L ^ (B4 / 4))
        ≤ (C0 / 4) * (x ^ (1 / 2 : ℝ) * L ^ (-A)) := by
            have hC00 : 0 ≤ C0 := by
              dsimp only [C0]
              have hS : 0 ≤ 1 + CW + CD + C4 + CL := by linarith [hCW0, hCD0, hC40, hCLpos.le]
              positivity
            apply mul_le_mul hconst_le hmain_log
            · have h1 : 0 ≤ (q : ℝ) ^ (1 / 4 : ℝ) := Real.rpow_nonneg (Nat.cast_nonneg q) _
              have h2 : 0 ≤ x ^ (1 / 2 - ε / 8 : ℝ) := Real.rpow_nonneg hx0.le _
              have h3 : 0 ≤ (1 + L) ^ (2 * K) := by positivity
              have h4 : 0 ≤ L ^ (B4 / 4) := Real.rpow_nonneg (by linarith) _
              positivity
            · exact div_nonneg hC00 (by norm_num)
        _ = C0 * x ^ (1 / 2 : ℝ) * L ^ (-A) / 4 := by ring
  -- log absorption for the tail
  have hlog_abs_tail : x ^ (-(1 / 100) : ℝ) * (1 + L) ^ (2 * K) * L ^ (A / 2) ≤ L ^ (-A) := by
    have hLA_pos : 0 < L ^ A := Real.rpow_pos_of_pos (by linarith : (0 : ℝ) < L) A
    have hX : x ^ (-(1 / 100) : ℝ) * (1 + L) ^ (2 * K) * L ^ (A / 2) * L ^ A ≤ 1 := by
      have heq : x ^ (-(1 / 100) : ℝ) * (1 + L) ^ (2 * K) * L ^ (A / 2) * L ^ A
          = x ^ (-(1 / 100) : ℝ) * ((1 + L) ^ (2 * K) * L ^ (3 * A / 2)) := by
        rw [show 3 * A / 2 = A / 2 + A by ring,
          Real.rpow_add (by linarith : (0 : ℝ) < L)]
        ring
      rw [heq]
      have h3A0 : 0 ≤ 3 * A / 2 := by linarith [hA]
      have hNp_le : 2 * (K : ℝ) + 3 * A / 2 ≤ 20 * K + 20 * B4 + 20 * A + 1000 := by
        have hK0 : (0 : ℝ) ≤ (K : ℝ) := Nat.cast_nonneg K
        nlinarith only [hK0, hB40, hA]
      have h2 : L ^ (3 * A / 2) ≤ (1 + L) ^ (3 * A / 2) :=
        Real.rpow_le_rpow (by linarith) (by linarith) h3A0
      have h3 : (1 + L) ^ (2 * K) * (1 + L) ^ (3 * A / 2) =
          (1 + L) ^ (2 * (K : ℝ) + 3 * A / 2) := by
        rw [← Real.rpow_natCast (1 + L) (2 * K),
          ← Real.rpow_add (by linarith : (0 : ℝ) < 1 + L)]
        congr 1
        push_cast
        ring
      have h4 : (1 + L) ^ (2 * (K : ℝ) + 3 * A / 2) ≤
          (1 + L) ^ (20 * K + 20 * B4 + 20 * A + 1000 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith) hNp_le
      have h5 : (1 + L) ^ (2 * K) * L ^ (3 * A / 2) ≤ x ^ (1 / 100 : ℝ) := by
        calc (1 + L) ^ (2 * K) * L ^ (3 * A / 2)
            ≤ (1 + L) ^ (2 * K) * (1 + L) ^ (3 * A / 2) :=
              mul_le_mul_of_nonneg_left h2 (by positivity)
          _ = _ := h3
          _ ≤ _ := h4
          _ ≤ x ^ (1 / 100 : ℝ) := hxpowT
      calc x ^ (-(1 / 100) : ℝ) * ((1 + L) ^ (2 * K) * L ^ (3 * A / 2))
          ≤ x ^ (-(1 / 100) : ℝ) * x ^ (1 / 100 : ℝ) :=
            mul_le_mul_of_nonneg_left h5 (Real.rpow_nonneg hx0.le _)
        _ = 1 := by
            rw [← Real.rpow_add hx0]
            have hz : (-(1 / 100 : ℝ) + 1 / 100) = 0 := by ring
            rw [hz, Real.rpow_zero]
    have hLA_eq : L ^ (-A) = 1 / L ^ A := by
      rw [Real.rpow_neg (by linarith), one_div]
    rw [hLA_eq, le_div_iff₀ hLA_pos]
    exact hX
  -- tail absorption
  have htail_abs : (1 / (2 * Real.pi)) * (CD * Ctail * (2 : ℝ) ^ (5 / 2 : ℝ) *
        (2 * hi ^ (-(1 / 2 : ℝ)) + (M * G) ^ (1 / 2 : ℝ) / hi))
      ≤ C0 * x ^ (1 / 2 : ℝ) * L ^ (-A) / 4 := by
    have hBbase_pow : Bbase ^ (2 * K) = 10 ^ (2 * K) * (1 + L) ^ (2 * K) := by
      dsimp only [Bbase]
      rw [mul_pow]
    have hq12 : (q : ℝ) ^ (1 / 2 : ℝ) ≤ L ^ (A / 2) := by
      calc (q : ℝ) ^ (1 / 2 : ℝ) ≤ (L ^ A) ^ (1 / 2 : ℝ) :=
            Real.rpow_le_rpow (Nat.cast_nonneg q) hqlog (by norm_num)
        _ = L ^ (A / 2) := by
            rw [← Real.rpow_mul (by linarith)]
            congr 1
            ring
    have hhi_neg : hi ^ (-(1 / 2 : ℝ)) = x ^ (-(0.45 - 2 * ε / 3) / 2) := by
      dsimp only [hi]
      rw [← Real.rpow_mul hx0.le]
      congr 1
      ring
    have hMG_eq' : M * G = x ^ (m + ε / 12) := by
      dsimp only [M, G]
      rw [← Real.rpow_add hx0 m (ε / 12)]
    have hMG_half : (M * G) ^ (1 / 2 : ℝ) = x ^ ((m + ε / 12) / 2) := by
      rw [hMG_eq', ← Real.rpow_mul hx0.le]
      congr 1
      ring
    have hhi_inv : hi⁻¹ = x ^ (-(0.45 - 2 * ε / 3 : ℝ)) := by
      dsimp only [hi]
      rw [← Real.rpow_neg hx0.le]
    have hN_half : (2 * N + 1) ^ (1 / 2 : ℝ) ≤ 2 * x ^ (n / 2 : ℝ) := by
      have hle : 2 * N + 1 ≤ 4 * N := by linarith [hN1]
      have h1 : (2 * N + 1) ^ (1 / 2 : ℝ) ≤ (4 * N) ^ (1 / 2 : ℝ) :=
        Real.rpow_le_rpow (by positivity) hle (by norm_num)
      have h2 : (4 * N) ^ (1 / 2 : ℝ) = (4 : ℝ) ^ (1 / 2 : ℝ) * N ^ (1 / 2 : ℝ) :=
        Real.mul_rpow (by norm_num) (by positivity)
      have h4 : (4 : ℝ) ^ (1 / 2 : ℝ) = 2 := by
        rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, ← Real.rpow_natCast (2 : ℝ) 2,
          ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
        norm_num
      have hNd : N ^ (1 / 2 : ℝ) = x ^ (n / 2 : ℝ) := by
        dsimp only [N]
        rw [← Real.rpow_mul hx0.le]
        congr 1
        ring
      rw [h2, h4, hNd] at h1
      exact h1
    have hterm1 : x ^ (n / 2 : ℝ) * hi ^ (-(1 / 2 : ℝ)) ≤ x ^ (-(1 / 100 : ℝ)) := by
      rw [hhi_neg, ← Real.rpow_add hx0]
      apply Real.rpow_le_rpow_of_exponent_le hx1.le
      linarith [_hn, hε20]
    have hmn : m + n ≤ 0.775 := by
      have h1 : m ≤ max (0.45 : ℝ) m := le_max_right _ _
      have h2 : n ≤ max (0.225 : ℝ) n := le_max_right _ _
      linarith [hlg]
    have hterm2 : x ^ (n / 2 : ℝ) * ((M * G) ^ (1 / 2 : ℝ) / hi) ≤ x ^ (-(1 / 100 : ℝ)) := by
      have hdiv : (M * G) ^ (1 / 2 : ℝ) / hi = x ^ ((m + ε / 12) / 2 : ℝ) * x ^ (-(0.45 - 2 * ε / 3 : ℝ)) := by
        rw [hMG_half, div_eq_mul_inv, hhi_inv]
      rw [hdiv, ← Real.rpow_add hx0, ← Real.rpow_add hx0]
      apply Real.rpow_le_rpow_of_exponent_le hx1.le
      linarith [hmn, hε20]
    have ht1 : (2 * N + 1) ^ (1 / 2 : ℝ) * (2 * hi ^ (-(1 / 2 : ℝ))) ≤ 4 * x ^ (-(1 / 100 : ℝ)) := by
      have h := mul_le_mul hN_half (le_refl (2 * hi ^ (-(1 / 2 : ℝ)))) (by positivity) (by positivity)
      have h2 : (2 * x ^ (n / 2 : ℝ)) * (2 * hi ^ (-(1 / 2 : ℝ))) =
          4 * (x ^ (n / 2 : ℝ) * hi ^ (-(1 / 2 : ℝ))) := by ring
      rw [h2] at h
      have := hterm1
      linarith [h, this]
    have ht2 : (2 * N + 1) ^ (1 / 2 : ℝ) * ((M * G) ^ (1 / 2 : ℝ) / hi) ≤ 2 * x ^ (-(1 / 100 : ℝ)) := by
      have h := mul_le_mul hN_half (le_refl ((M * G) ^ (1 / 2 : ℝ) / hi)) (by positivity) (by positivity)
      have h2 : (2 * x ^ (n / 2 : ℝ)) * ((M * G) ^ (1 / 2 : ℝ) / hi) =
          2 * (x ^ (n / 2 : ℝ) * ((M * G) ^ (1 / 2 : ℝ) / hi)) := by ring
      rw [h2] at h
      have := hterm2
      linarith [h, this]
    have hbracket : (2 * N + 1) ^ (1 / 2 : ℝ) *
        (2 * hi ^ (-(1 / 2 : ℝ)) + (M * G) ^ (1 / 2 : ℝ) / hi) ≤ 6 * x ^ (-(1 / 100 : ℝ)) := by
      calc (2 * N + 1) ^ (1 / 2 : ℝ) * (2 * hi ^ (-(1 / 2 : ℝ)) + (M * G) ^ (1 / 2 : ℝ) / hi)
          = (2 * N + 1) ^ (1 / 2 : ℝ) * (2 * hi ^ (-(1 / 2 : ℝ))) +
              (2 * N + 1) ^ (1 / 2 : ℝ) * ((M * G) ^ (1 / 2 : ℝ) / hi) := by ring
        _ ≤ 4 * x ^ (-(1 / 100 : ℝ)) + 2 * x ^ (-(1 / 100 : ℝ)) := add_le_add ht1 ht2
        _ = 6 * x ^ (-(1 / 100 : ℝ)) := by ring
    have hfac : (1 / (2 * Real.pi)) * (CD * Ctail * (2 : ℝ) ^ (5 / 2 : ℝ) *
          (2 * hi ^ (-(1 / 2 : ℝ)) + (M * G) ^ (1 / 2 : ℝ) / hi))
        = ((1 / (2 * Real.pi)) * (CD * (2 * (2 * Real.pi ^ 3) ^ (1 / 2 : ℝ) * CL * Bbase ^ (2 * K) *
            (q : ℝ) ^ (1 / 2 : ℝ)) * (2 : ℝ) ^ (5 / 2 : ℝ))) *
          ((2 * N + 1) ^ (1 / 2 : ℝ) * (2 * hi ^ (-(1 / 2 : ℝ)) + (M * G) ^ (1 / 2 : ℝ) / hi)) := by
      simp only [Ctail]
      ring
    rw [hfac]
    have hnum : (1 / (2 * Real.pi)) * (CD * (2 * (2 * Real.pi ^ 3) ^ (1 / 2 : ℝ) * CL * Bbase ^ (2 * K) *
        (q : ℝ) ^ (1 / 2 : ℝ)) * (2 : ℝ) ^ (5 / 2 : ℝ)) ≤
        256 * (CD * CL) * 10 ^ (2 * K) * (1 + L) ^ (2 * K) * L ^ (A / 2) := by
      have hnum_pi : (1 / (2 * Real.pi)) * 2 * (2 * Real.pi ^ 3) ^ (1 / 2 : ℝ) * (2 : ℝ) ^ (5 / 2 : ℝ) ≤ 256 := by
        have h1 : (1 / (2 * Real.pi)) ≤ 1 := by
          rw [div_le_one (by positivity)]
          linarith [Real.pi_gt_three]
        have h2 : 2 * Real.pi ^ 3 ≤ 256 := by
          have h := Real.pi_lt_four
          have h3 : Real.pi ^ 3 ≤ 4 ^ 3 := pow_le_pow_left₀ Real.pi_pos.le h.le 3
          norm_num at h3 ⊢
          linarith
        have h3 : (2 * Real.pi ^ 3) ^ (1 / 2 : ℝ) ≤ (256 : ℝ) ^ (1 / 2 : ℝ) :=
          Real.rpow_le_rpow (by positivity) h2 (by norm_num)
        have h4 : (256 : ℝ) ^ (1 / 2 : ℝ) = 16 := by
          rw [show (256 : ℝ) = (16 : ℝ) ^ 2 by norm_num, ← Real.rpow_natCast (16 : ℝ) 2,
            ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 16)]
          norm_num
        have h3' : (2 * Real.pi ^ 3) ^ (1 / 2 : ℝ) ≤ 16 := h3.trans_eq h4
        have h5 : (2 : ℝ) ^ (5 / 2 : ℝ) ≤ 8 := by
          calc (2 : ℝ) ^ (5 / 2 : ℝ) ≤ (2 : ℝ) ^ (3 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
            _ = 8 := by
                rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
                norm_num
        have h1n : 0 ≤ (1 / (2 * Real.pi)) := by positivity
        have h2n : 0 ≤ (2 : ℝ) := by norm_num
        have h3n : 0 ≤ (2 * Real.pi ^ 3) ^ (1 / 2 : ℝ) := Real.rpow_nonneg (by positivity) _
        have h5n : 0 ≤ (2 : ℝ) ^ (5 / 2 : ℝ) := Real.rpow_nonneg (by norm_num) _
        calc (1 / (2 * Real.pi)) * 2 * (2 * Real.pi ^ 3) ^ (1 / 2 : ℝ) * (2 : ℝ) ^ (5 / 2 : ℝ)
            ≤ 1 * 2 * 16 * 8 := by
              apply mul_le_mul _ h5 h5n (by positivity)
              apply mul_le_mul _ h3' h3n (by positivity)
              apply mul_le_mul h1 (le_refl (2 : ℝ)) h2n (by norm_num)
          _ = 256 := by norm_num
      calc (1 / (2 * Real.pi)) * (CD * (2 * (2 * Real.pi ^ 3) ^ (1 / 2 : ℝ) * CL * Bbase ^ (2 * K) *
            (q : ℝ) ^ (1 / 2 : ℝ)) * (2 : ℝ) ^ (5 / 2 : ℝ))
          = ((1 / (2 * Real.pi)) * 2 * (2 * Real.pi ^ 3) ^ (1 / 2 : ℝ) * (2 : ℝ) ^ (5 / 2 : ℝ)) *
              (CD * CL * Bbase ^ (2 * K) * (q : ℝ) ^ (1 / 2 : ℝ)) := by ring
        _ ≤ 256 * (CD * CL * Bbase ^ (2 * K) * (q : ℝ) ^ (1 / 2 : ℝ)) := by
            apply mul_le_mul_of_nonneg_right hnum_pi
            have h1 : 0 ≤ CD := hCD0
            have h2 : 0 ≤ CL := hCLpos.le
            have h3 : 0 ≤ Bbase ^ (2 * K) := by positivity
            have h4 : 0 ≤ (q : ℝ) ^ (1 / 2 : ℝ) := Real.rpow_nonneg (Nat.cast_nonneg q) _
            positivity
        _ ≤ 256 * (CD * CL * (10 ^ (2 * K) * (1 + L) ^ (2 * K)) * L ^ (A / 2)) := by
            rw [hBbase_pow]
            apply mul_le_mul_of_nonneg_left _ (by norm_num)
            have h1 : 0 ≤ CD := hCD0
            have h2 : 0 ≤ CL := hCLpos.le
            have h3 : 0 ≤ (10 : ℝ) ^ (2 * K) := by positivity
            have h4 : 0 ≤ (1 + L) ^ (2 * K) := by positivity
            have h5 : 0 ≤ L ^ (A / 2) := Real.rpow_nonneg (by linarith) _
            calc CD * CL * (10 ^ (2 * K) * (1 + L) ^ (2 * K)) * (q : ℝ) ^ (1 / 2 : ℝ)
                ≤ CD * CL * (10 ^ (2 * K) * (1 + L) ^ (2 * K)) * L ^ (A / 2) := by
                  apply mul_le_mul_of_nonneg_left hq12 (by positivity)
              _ = _ := by ring
        _ = 256 * (CD * CL) * 10 ^ (2 * K) * (1 + L) ^ (2 * K) * L ^ (A / 2) := by ring
    have hconst_le : 256 * (CD * CL) * 10 ^ (2 * K) ≤ C0 / 4 := by
      have hS : 1 ≤ 1 + CW + CD + C4 + CL := by linarith [hCW0, hCD0, hC40, hCLpos.le]
      have hCDCL : CD * CL ≤ (1 + CW + CD + C4 + CL) ^ 4 := by
        have h1 : CD ≤ 1 + CW + CD + C4 + CL := by linarith [hCW0, hC40, hCLpos.le]
        have h2 : CL ≤ 1 + CW + CD + C4 + CL := by linarith [hCW0, hCD0, hC40, hCLpos.le]
        have hS0 : 0 ≤ 1 + CW + CD + C4 + CL := by linarith
        have h3 : CD * CL ≤ (1 + CW + CD + C4 + CL) ^ 2 := by
          have := mul_le_mul h1 h2 hCLpos.le hS0
          simpa [sq] using this
        have h4 : (1 + CW + CD + C4 + CL) ^ 2 ≤ (1 + CW + CD + C4 + CL) ^ 4 := by
          have := pow_le_pow_right₀ hS (show 2 ≤ 4 by norm_num)
          simpa using this
        exact h3.trans h4
      have h10K21 : (10 : ℝ) ^ 21 ≤ (10 : ℝ) ^ K := pow_le_pow_right₀ (by norm_num) hK21
      have h1000 : (10 : ℝ) ^ (3 * K) = (1000 : ℝ) ^ K := by
        rw [show (1000 : ℝ) = 10 ^ 3 by norm_num, ← pow_mul]
      have h1024 : (1024 : ℝ) ≤ 10 ^ 21 := by norm_num
      have h10 : (1024 : ℝ) * 10 ^ (2 * K) ≤ 10 ^ (3 * K) := by
        have h1 : (1024 : ℝ) * 10 ^ (2 * K) ≤ 10 ^ 21 * 10 ^ (2 * K) :=
          mul_le_mul_of_nonneg_right h1024 (by positivity)
        have h2 : (10 : ℝ) ^ 21 * 10 ^ (2 * K) ≤ 10 ^ K * 10 ^ (2 * K) :=
          mul_le_mul_of_nonneg_right h10K21 (by positivity)
        have h3 : (10 : ℝ) ^ K * 10 ^ (2 * K) = 10 ^ (3 * K) := by
          rw [← pow_add]
          congr 1
          ring
        exact (h1.trans h2).trans_eq h3
      have hpi4 : (1 : ℝ) ≤ (1 + Real.pi) ^ 4 := by
        have hpi : (1 : ℝ) ≤ 1 + Real.pi := by linarith [Real.pi_pos]
        calc (1 : ℝ) = 1 ^ 4 := by norm_num
          _ ≤ (1 + Real.pi) ^ 4 := pow_le_pow_left₀ (by norm_num) hpi 4
      have h10' : 256 * 4 * 10 ^ (2 * K) ≤ (1000 : ℝ) ^ K := by
        rw [← h1000]
        have : (256 : ℝ) * 4 = 1024 := by norm_num
        rw [this]
        exact h10
      calc 256 * (CD * CL) * 10 ^ (2 * K)
          ≤ 256 * (1 + CW + CD + C4 + CL) ^ 4 * 10 ^ (2 * K) := by
            apply mul_le_mul_of_nonneg_right _ (by positivity)
            exact mul_le_mul_of_nonneg_left hCDCL (by norm_num)
        _ ≤ C0 / 4 := by
            dsimp only [C0]
            have hS0 : 0 ≤ (1 + CW + CD + C4 + CL) ^ 4 := by positivity
            have h10K0 : 0 ≤ (10 : ℝ) ^ (2 * K) := by positivity
            have h1 : 256 * (1 + CW + CD + C4 + CL) ^ 4 * 10 ^ (2 * K) =
                ((1 + CW + CD + C4 + CL) ^ 4) * (256 * 10 ^ (2 * K)) := by ring
            rw [h1]
            have h2 : 256 * (10 : ℝ) ^ (2 * K) ≤ (1000 : ℝ) ^ K / 4 := by
              have := h10'
              linarith
            have h3 : ((1 + CW + CD + C4 + CL) ^ 4) * (256 * (10 : ℝ) ^ (2 * K)) ≤
                ((1 + CW + CD + C4 + CL) ^ 4) * ((1000 : ℝ) ^ K / 4) :=
              mul_le_mul_of_nonneg_left h2 hS0
            have h4 : ((1 + CW + CD + C4 + CL) ^ 4) * ((1000 : ℝ) ^ K / 4) ≤
                C0 / 4 := by
              dsimp only [C0]
              have hpi4' : (1 : ℝ) ≤ (1 + Real.pi) ^ 4 := hpi4
              have hK0 : 0 ≤ (1000 : ℝ) ^ K := by positivity
              have hS1 : 0 ≤ (1 + CW + CD + C4 + CL) ^ 4 := by positivity
              have hmul : 0 ≤ (1000 : ℝ) ^ K * (1 + CW + CD + C4 + CL) ^ 4 :=
                mul_nonneg hK0 hS1
              have hge1 : (1 : ℝ) ≤ (1 + Real.pi) ^ 4 := hpi4'
              nlinarith only [hmul, hge1]
            exact (mul_le_mul_of_nonneg_left h2 hS0).trans h4
    calc ((1 / (2 * Real.pi)) * (CD * (2 * (2 * Real.pi ^ 3) ^ (1 / 2 : ℝ) * CL * Bbase ^ (2 * K) *
            (q : ℝ) ^ (1 / 2 : ℝ)) * (2 : ℝ) ^ (5 / 2 : ℝ))) *
          ((2 * N + 1) ^ (1 / 2 : ℝ) * (2 * hi ^ (-(1 / 2 : ℝ)) + (M * G) ^ (1 / 2 : ℝ) / hi))
        ≤ (256 * (CD * CL) * 10 ^ (2 * K) * (1 + L) ^ (2 * K) * L ^ (A / 2)) *
            (6 * x ^ (-(1 / 100 : ℝ))) := by
            have hB0 : 0 ≤ (2 * N + 1) ^ (1 / 2 : ℝ) *
                (2 * hi ^ (-(1 / 2 : ℝ)) + (M * G) ^ (1 / 2 : ℝ) / hi) := by
              apply mul_nonneg (Real.rpow_nonneg (by positivity) _)
              apply add_nonneg (mul_nonneg (by norm_num) (Real.rpow_nonneg (by linarith [hhi1]) _))
              exact div_nonneg (Real.rpow_nonneg (by positivity) _) (by linarith [hhi1])
            have hCh0 : 0 ≤ 256 * (CD * CL) * 10 ^ (2 * K) * (1 + L) ^ (2 * K) * L ^ (A / 2) :=
              mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (mul_nonneg hCD0 hCLpos.le))
                (by positivity)) (by positivity)) (Real.rpow_nonneg (by linarith) _)
            exact mul_le_mul hnum hbracket hB0 hCh0
        _ = 6 * (256 * (CD * CL) * 10 ^ (2 * K)) *
              (x ^ (-(1 / 100 : ℝ)) * (1 + L) ^ (2 * K) * L ^ (A / 2)) := by ring
        _ ≤ 6 * (C0 / 4) * L ^ (-A) := by
            have hC00 : 0 ≤ C0 := by
              dsimp only [C0]
              have hS : 0 ≤ 1 + CW + CD + C4 + CL := by linarith [hCW0, hCD0, hC40, hCLpos.le]
              positivity
            apply mul_le_mul
            · apply mul_le_mul_of_nonneg_left hconst_le (by norm_num)
            · exact hlog_abs_tail
            · exact mul_nonneg (mul_nonneg (Real.rpow_nonneg hx0.le _) (by positivity))
                (Real.rpow_nonneg (by linarith) _)
            · exact mul_nonneg (by norm_num) (div_nonneg hC00 (by norm_num))
        _ ≤ C0 * x ^ (1 / 2 : ℝ) * L ^ (-A) / 4 := by
            have hLA0 : 0 ≤ L ^ (-A) := Real.rpow_nonneg (by linarith) _
            have hC0 : 0 ≤ C0 := by
              dsimp only [C0]
              have hS : 0 ≤ 1 + CW + CD + C4 + CL := by linarith [hCW0, hCD0, hC40, hCLpos.le]
              positivity
            have hab : 0 ≤ C0 * L ^ (-A) := mul_nonneg hC0 hLA0
            have hx6 : (6 : ℝ) ≤ x ^ (1 / 2 : ℝ) := by
              have h36 : (36 : ℝ) ≤ x := by linarith [hx4]
              have h := Real.rpow_le_rpow (by norm_num : (0 : ℝ) ≤ 36) h36 (by norm_num : (0 : ℝ) ≤ 1 / 2)
              have h36eq : (36 : ℝ) ^ (1 / 2 : ℝ) = 6 := by
                rw [show (36 : ℝ) = 6 ^ 2 by norm_num, ← Real.rpow_natCast (6 : ℝ) 2,
                  ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 6)]
                norm_num
              rwa [h36eq] at h
            have h1 : (6 : ℝ) * (C0 / 4) * L ^ (-A) = (6 / 4) * (C0 * L ^ (-A)) := by ring
            have h2 : C0 * x ^ (1 / 2 : ℝ) * L ^ (-A) / 4 =
                (x ^ (1 / 2 : ℝ) / 4) * (C0 * L ^ (-A)) := by ring
            rw [h1, h2]
            exact mul_le_mul_of_nonneg_right (by linarith) hab
  -- final combination
  have htot1 : (∫ t in lo..hi, ‖∑ k ∈ Finset.Ioc ⌊x / 2⌋₊ ⌊2 * x⌋₊,
        (section4Block ε m n a b x k : ℂ) * χ (k : ZMod q) / (k : ℂ) ^ Thm4.half t‖) ≤
      C0 * x ^ (1 / 2 : ℝ) * L ^ (-A) / 2 + (1 / (2 * Real.pi)) * ∫ v : ℝ, Hfun v := by
    refine hInt_le.trans ?_
    apply add_le_add hPole
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply MeasureTheory.integral_mono_of_nonneg
    · filter_upwards with v
      exact integral_nonneg (fun t => norm_nonneg _)
    · exact hHint
    · filter_upwards with v
      exact (hinner_v v).trans (hHfun_bound v)
  have hHsplit : (∫ v : ℝ, Hfun v) = (∫ v in Set.Icc (-hi) hi, Hfun v) +
      (∫ v in (Set.Icc (-hi) hi)ᶜ, Hfun v) :=
    (MeasureTheory.integral_add_compl measurableSet_Icc hHint).symm
  have htot2 : (∫ t in lo..hi, ‖∑ k ∈ Finset.Ioc ⌊x / 2⌋₊ ⌊2 * x⌋₊,
        (section4Block ε m n a b x k : ℂ) * χ (k : ZMod q) / (k : ℂ) ^ Thm4.half t‖) ≤
      C0 * x ^ (1 / 2 : ℝ) * L ^ (-A) / 2 +
        (1 / (2 * Real.pi)) * (4 * CW * Bmain + CD * Ctail * (2 : ℝ) ^ (5 / 2 : ℝ) *
          (2 * hi ^ (-(1 / 2 : ℝ)) + (M * G) ^ (1 / 2 : ℝ) / hi)) := by
    refine htot1.trans ?_
    rw [hHsplit]
    have hsum := add_le_add hH_main_int hH_tail_int
    have := mul_le_mul_of_nonneg_left hsum (by positivity : (0 : ℝ) ≤ 1 / (2 * Real.pi))
    linarith only [this]
  have hAabs := hmain_abs
  have hBabs := htail_abs
  have hexpand : (1 / (2 * Real.pi)) *
      (4 * CW * Bmain + CD * Ctail * (2 : ℝ) ^ (5 / 2 : ℝ) *
        (2 * hi ^ (-(1 / 2 : ℝ)) + (M * G) ^ (1 / 2 : ℝ) / hi)) =
      (1 / (2 * Real.pi)) * (4 * CW * Bmain) +
        (1 / (2 * Real.pi)) * (CD * Ctail * (2 : ℝ) ^ (5 / 2 : ℝ) *
          (2 * hi ^ (-(1 / 2 : ℝ)) + (M * G) ^ (1 / 2 : ℝ) / hi)) := by ring
  rw [hexpand] at htot2
  have hQ : (1 / (2 * Real.pi)) * (4 * CW * Bmain) +
      (1 / (2 * Real.pi)) * (CD * Ctail * (2 : ℝ) ^ (5 / 2 : ℝ) *
        (2 * hi ^ (-(1 / 2 : ℝ)) + (M * G) ^ (1 / 2 : ℝ) / hi)) ≤
      C0 * x ^ (1 / 2 : ℝ) * L ^ (-A) / 2 := by
    linarith only [hAabs, hBabs]
  calc (∫ t in lo..hi, ‖∑ k ∈ Finset.Ioc ⌊x / 2⌋₊ ⌊2 * x⌋₊,
        (section4Block ε m n a b x k : ℂ) * χ (k : ZMod q) / (k : ℂ) ^ Thm4.half t‖)
      ≤ C0 * x ^ (1 / 2 : ℝ) * L ^ (-A) / 2 +
          ((1 / (2 * Real.pi)) * (4 * CW * Bmain) +
            (1 / (2 * Real.pi)) * (CD * Ctail * (2 : ℝ) ^ (5 / 2 : ℝ) *
              (2 * hi ^ (-(1 / 2 : ℝ)) + (M * G) ^ (1 / 2 : ℝ) / hi))) := by
        simpa only [add_assoc] using htot2
    _ ≤ C0 * x ^ (1 / 2 : ℝ) * L ^ (-A) / 2 + C0 * x ^ (1 / 2 : ℝ) * L ^ (-A) / 2 := by
        linarith only [hQ]
    _ = C0 * x ^ (1 / 2 : ℝ) * L ^ (-A) := by ring



/-- LEAF 4 of 4. The mean value at the negative height over the large exponent region.
As leaf 3, with the exponent `Thm4.half (-t)` in place of `Thm4.half t`. This is the
last of the four independent faces of the claim: the other sign of the height over the
wider exponent range. Non-vacuous: an upper bound on a norm integral, met by the family
that vanishes identically. -/
theorem leaf_section4Block_mean_value_negative_large
    (h4 : Thm4.Theorem4Paper) (B : ℝ) (hB : 0 ≤ B) :
    ∃ η : ℝ, 0 < η ∧ ∀ ε : ℝ, 0 < ε → ε < η →
      ∀ m n : ℝ, 0 ≤ m → 0 ≤ n →
      max (0.45 : ℝ) m + max (0.225 : ℝ) n ≤ 0.775 →
      ∀ a b : ℝ → ℕ → ℝ,
        (∀ x k, |a x k| ≤ (k.divisors.card : ℝ) ^ B) →
        (∀ x k, |b x k| ≤ (k.divisors.card : ℝ) ^ B) →
        ∀ A : ℝ, 0 < A → ∃ C X : ℝ, ∀ x : ℝ, X ≤ x → ∀ q : ℕ,
          1 ≤ q → (q : ℝ) ≤ Real.log x ^ A → ∀ χ : DirichletCharacter ℂ q,
            (∫ t in (Real.exp (Real.log x ^ (1 / 3 : ℝ)))..(x ^ (0.45 - 2 * ε / 3)),
              ‖∑ k ∈ Finset.Ioc ⌊x / 2⌋₊ ⌊2 * x⌋₊,
                (section4Block ε m n a b x k : ℂ) * χ (k : ZMod q) /
                  (k : ℂ) ^ Thm4.half (-t)‖) ≤
            C * x ^ (1 / 2 : ℝ) * Real.log x ^ (-A) := by
  obtain ⟨η, hη, H⟩ := leaf_section4Block_mean_value_positive_large h4 B hB
  refine ⟨η, hη, ?_⟩
  intro ε hε hεη m n hm0 hn0 hlg a b ha hb A hA
  obtain ⟨C, X, hCX⟩ := H ε hε hεη m n hm0 hn0 hlg a b ha hb A hA
  refine ⟨C, X, ?_⟩
  intro x hx q hq hlog χ
  have heq : (fun t => ‖∑ k ∈ Finset.Ioc ⌊x / 2⌋₊ ⌊2 * x⌋₊,
        (section4Block ε m n a b x k : ℂ) * χ (k : ZMod q) / (k : ℂ) ^ Thm4.half (-t)‖) =
      (fun t => ‖∑ k ∈ Finset.Ioc ⌊x / 2⌋₊ ⌊2 * x⌋₊,
        (section4Block ε m n a b x k : ℂ) * (χ⁻¹) (k : ZMod q) / (k : ℂ) ^ Thm4.half t‖) :=
    funext fun t => norm_sum_half_neg x (section4Block ε m n a b x) hq χ t
  rw [heq]
  exact hCX x hx q hq hlog χ⁻¹

/-- The two heights combined for one fixed block, with a full proof. Given the estimate
at the positive height and the estimate at the negative height for the same block, the
mean value of display 4.1 follows: the two thresholds are compared through `min` at the
caller, the two constants are added in absolute value here, and the height sign is read
off the finite set `{-1, 1}`. Enlarging the constant is legitimate only after `x ≥ 1` is
forced, so every real power that appears is nonnegative. -/
private theorem mean_value_of_two_heights (ε : ℝ) (m n : ℝ) (a b : ℝ → ℕ → ℝ)
    (hp : ∀ A : ℝ, 0 < A → ∃ C X : ℝ, ∀ x : ℝ, X ≤ x → ∀ q : ℕ,
      1 ≤ q → (q : ℝ) ≤ Real.log x ^ A → ∀ χ : DirichletCharacter ℂ q,
        (∫ t in (Real.exp (Real.log x ^ (1 / 3 : ℝ)))..(x ^ (0.45 - 2 * ε / 3)),
          ‖∑ k ∈ Finset.Ioc ⌊x / 2⌋₊ ⌊2 * x⌋₊,
            (section4Block ε m n a b x k : ℂ) * χ (k : ZMod q) /
              (k : ℂ) ^ Thm4.half t‖) ≤
        C * x ^ (1 / 2 : ℝ) * Real.log x ^ (-A))
    (hn : ∀ A : ℝ, 0 < A → ∃ C X : ℝ, ∀ x : ℝ, X ≤ x → ∀ q : ℕ,
      1 ≤ q → (q : ℝ) ≤ Real.log x ^ A → ∀ χ : DirichletCharacter ℂ q,
        (∫ t in (Real.exp (Real.log x ^ (1 / 3 : ℝ)))..(x ^ (0.45 - 2 * ε / 3)),
          ‖∑ k ∈ Finset.Ioc ⌊x / 2⌋₊ ⌊2 * x⌋₊,
            (section4Block ε m n a b x k : ℂ) * χ (k : ZMod q) /
              (k : ℂ) ^ Thm4.half (-t)‖) ≤
        C * x ^ (1 / 2 : ℝ) * Real.log x ^ (-A)) :
    MeanValue41 ε (section4Block ε m n a b) := by
  intro A hA
  obtain ⟨C₁, X₁, h1⟩ := hp A hA
  obtain ⟨C₂, X₂, h2⟩ := hn A hA
  refine ⟨|C₁| + |C₂|, max (max X₁ X₂) 1, ?_⟩
  intro x hx q hq hlog χ σ hσ
  have hx1 : (1 : ℝ) ≤ x := le_trans (le_max_right _ _) hx
  have hxX : max X₁ X₂ ≤ x := le_trans (le_max_left _ _) hx
  have hhalf : 0 ≤ x ^ (1 / 2 : ℝ) := Real.rpow_nonneg (by linarith) _
  have hlogA : 0 ≤ Real.log x ^ (-A) := Real.rpow_nonneg (Real.log_nonneg hx1) _
  have hC₁ : C₁ ≤ |C₁| + |C₂| := by
    have h' := le_abs_self C₁
    have h'' := abs_nonneg C₂
    linarith
  have hC₂ : C₂ ≤ |C₁| + |C₂| := by
    have h' := le_abs_self C₂
    have h'' := abs_nonneg C₁
    linarith
  have hσ' : σ = -1 ∨ σ = 1 := by simpa using hσ
  rcases hσ' with rfl | rfl
  · simpa using
      (h2 x (le_trans (le_max_right _ _) hxX) q hq hlog χ).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC₂ hhalf) hlogA)
  · simpa using
      (h1 x (le_trans (le_max_left _ _) hxX) q hq hlog χ).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC₁ hhalf) hlogA)

/-- The assembly, with nothing open. The same statement as the sealed leaf, proved from
the four leaves above and never from the sealed leaf. The threshold is the minimum of the
four leaves, the region disjunction is resolved by the region hypothesis of the claim, and
the sign of the height is resolved inside `mean_value_of_two_heights`. -/
theorem leaf_section4Block_mean_value_split (h4 : Thm4.Theorem4Paper) (B : ℝ) (hB : 0 ≤ B) :
    ∃ η : ℝ, 0 < η ∧ ∀ ε : ℝ, 0 < ε → ε < η →
      ∀ m n : ℝ, 0 ≤ m → 0 ≤ n →
      (max (0.45 : ℝ) m + max (0.225 : ℝ) n ≤ 0.775 ∨ max m n ≤ 0.46) →
      ∀ a b : ℝ → ℕ → ℝ,
        (∀ x k, |a x k| ≤ (k.divisors.card : ℝ) ^ B) →
        (∀ x k, |b x k| ≤ (k.divisors.card : ℝ) ^ B) →
        MeanValue41 ε (section4Block ε m n a b) := by
  obtain ⟨η₁, hη₁, H₁⟩ := leaf_section4Block_mean_value_positive_small h4 B hB
  obtain ⟨η₂, hη₂, H₂⟩ := leaf_section4Block_mean_value_negative_small h4 B hB
  obtain ⟨η₃, hη₃, H₃⟩ := leaf_section4Block_mean_value_positive_large h4 B hB
  obtain ⟨η₄, hη₄, H₄⟩ := leaf_section4Block_mean_value_negative_large h4 B hB
  refine ⟨min (min η₁ η₂) (min η₃ η₄), lt_min (lt_min hη₁ hη₂) (lt_min hη₃ hη₄), ?_⟩
  intro ε hε hεη m n hm0 hn0 hgrp a b ha hb
  have hε₁ : ε < η₁ := hεη.trans_le (le_trans (min_le_left _ _) (min_le_left _ _))
  have hε₂ : ε < η₂ := hεη.trans_le (le_trans (min_le_left _ _) (min_le_right _ _))
  have hε₃ : ε < η₃ := hεη.trans_le (le_trans (min_le_right _ _) (min_le_left _ _))
  have hε₄ : ε < η₄ := hεη.trans_le (le_trans (min_le_right _ _) (min_le_right _ _))
  by_cases hsm : max m n ≤ 0.46
  · exact mean_value_of_two_heights ε m n a b
      (H₁ ε hε hε₁ m n hm0 hn0 hsm a b ha hb)
      (H₂ ε hε hε₂ m n hm0 hn0 hsm a b ha hb)
  · exact mean_value_of_two_heights ε m n a b
      (H₃ ε hε hε₃ m n hm0 hn0 (hgrp.resolve_right hsm) a b ha hb)
      (H₄ ε hε hε₄ m n hm0 hn0 (hgrp.resolve_right hsm) a b ha hb)

end LeanLab.BHP1997.Decomp528a
