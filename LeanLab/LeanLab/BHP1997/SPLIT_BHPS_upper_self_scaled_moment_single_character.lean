/-
Job BHPS, Opus wave. Refutation of the leaf `upper_self_scaled_moment_single_character`
of LeanLab.BHP1997.SPLIT_upper_self_scaled_mean_square_of_distribution, stated in
namespace LeanLab.BHP1997.Upper312Route.

VERBATIM COPY: the target module has an import closure of 186 modules, too long to build
here. Every name in the statement, `Task308.ShortDistribution`, `sieveQ`, `rightInterval`
and `Thm2.delta`, is defined in a module that Refute_upper_self_scaled_mean_square_210
imports, so this file imports that module and states the exact negation of the leaf,
with the leaf's binders and body copied character for character inside the negation.

The leaf is false as stated. Its two hypotheses, the divisor bound and a prefix
distribution bound with arbitrary log saving, do not control sums over windows of length
about sieveQ, which is about Y to the 1/16. The balanced block family of
Refute_upper_self_scaled_mean_square_210, signs constant on blocks of length about
Y to the 1/2 and set to zero at k = 0, meets both hypotheses at density zero, yet its
window mean square at z = sieveQ / Y is at least sieveQ^2 Y / 128, by
`BlockRefute210.block_moment_lower`, which beats C sieveQ^2 Y / log x for large x.
This reuses the construction of CODEX or lab work in that file; the new part is the
reduction of this leaf, at modulus one, to that lower bound.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.BHP1997.Refute_upper_self_scaled_mean_square_210

namespace LeanLab.BHP1997.OpusBHPS
open Classical Complex LeanLab.BHP1997.Decomp132 LeanLab.BHP1997.DecompC165b
open LeanLab.BHP1997.DecompC165d LeanLab.BHP1997.Upper312Route
open scoped BigOperators

set_option maxHeartbeats 1000000

theorem not_upper_self_scaled_moment_single_character_BHPS :
    ¬ (∀ {ε v : ℝ} {b1 : ℝ → ℕ → ℝ}
    (hdiv : ∃ C : ℝ, ∀ x k, |b1 x k| ≤ C * ((k.divisors.card : ℕ) : ℝ) ^ (2 : ℝ))
    (hdist : Task308.ShortDistribution ε v b1)
    {A : ℝ} (hA : 0 < A),
    ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ q : ℕ, 1 ≤ q → q ≤ 1 → ∀ z : ℝ,
      (q * sieveQ ε x : ℝ) / (6 * x ^ (11 / 20 + ε)) ≤ z →
      z ≤ 6 * q * sieveQ ε x / x ^ (11 / 20 + ε) →
      ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)),
        ∫ y in (x ^ (11 / 20 + ε) / 2)..(3 * x ^ (11 / 20 + ε)),
          ‖∑ m ∈ (rightInterval ε x).filter
              (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + y * z),
            ((b1 x m : ℂ) * χ (m : ZMod q) -
              Thm2.delta χ * v / Real.log (x ^ (11 / 20 + ε)))‖ ^ 2 ≤
          C * ((q : ℝ) * sieveQ ε x) ^ 2 *
            x ^ (11 / 20 + ε) * Real.log x ^ (-A)) := by
  intro hleaf
  let ε : ℝ := 1 / 200000000
  have hθ : 0 < 11 / 20 + ε := by norm_num [ε]
  let b1 : ℝ → ℕ → ℝ := fun x k =>
    if k = 0 then 0 else BlockRefute210.blockFamily ε x k
  have hdiv : ∃ C : ℝ, ∀ x k, |b1 x k| ≤ C * ((k.divisors.card : ℕ) : ℝ) ^ (2 : ℝ) := by
    obtain ⟨C0, hC0⟩ := BlockRefute210.blockFamily_divisor_bound ε
    have hC0nn : 0 ≤ C0 := by
      have h := hC0 0 1
      simp only [Real.rpow_zero, mul_one] at h
      exact (abs_nonneg _).trans h
    refine ⟨C0, fun x k => ?_⟩
    dsimp [b1]
    split_ifs with hk
    · rw [abs_zero]
      exact mul_nonneg hC0nn (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    · have h1 := hC0 x k
      rw [Real.rpow_zero, mul_one] at h1
      have hd1 : (1 : ℝ) ≤ (k.divisors.card : ℝ) := by
        have : 1 ≤ k.divisors.card :=
          Finset.card_pos.mpr ⟨1, Nat.mem_divisors.mpr ⟨one_dvd k, hk⟩⟩
        exact_mod_cast this
      have hd2 : (1 : ℝ) ≤ ((k.divisors.card : ℕ) : ℝ) ^ (2 : ℝ) :=
        Real.one_le_rpow hd1 (by norm_num)
      calc |BlockRefute210.blockFamily ε x k| ≤ C0 := h1
        _ = C0 * 1 := (mul_one C0).symm
        _ ≤ C0 * ((k.divisors.card : ℕ) : ℝ) ^ (2 : ℝ) :=
            mul_le_mul_of_nonneg_left hd2 hC0nn
  have hdist0 : Task308.ShortDistribution ε 0 b1 :=
    shortDistribution_of_eq_pos
      (fun x k hk => (by dsimp [b1]; rw [if_neg (by omega)] : b1 x k = _).symm)
      (BlockRefute210.blockFamily_distribution hθ)
  obtain ⟨C, hC⟩ := hleaf hdiv hdist0 (A := 1) one_pos
  have ht : ∀ᶠ x : ℝ in Filter.atTop, 128 * (|C| + 1) < Real.log x :=
    Real.tendsto_log_atTop.eventually (Filter.eventually_gt_atTop _)
  obtain ⟨x, hxC, hsc, hlogbig⟩ :=
    ((Filter.eventually_ge_atTop C).and
      ((BlockRefute210.block_scales_eventually hθ).and ht)).exists
  obtain ⟨hx0, hL4, hQ2, hQL, hLY⟩ := hsc
  let Y : ℝ := x ^ (11 / 20 + ε)
  let Q : ℝ := sieveQ ε x
  let L : ℕ := ⌊x ^ ((11 / 20 + ε) / 2)⌋₊
  have hY : 0 < Y := Real.rpow_pos_of_pos hx0 _
  have hQ : (2 : ℝ) ≤ Q := by dsimp [Q]; exact_mod_cast hQ2
  have hscale : 0 < Q ^ 2 * Y := by positivity
  have hl := BlockRefute210.block_moment_lower hY hL4 hQ hQL hLY
  have hzl : ((1 : ℕ) * sieveQ ε x : ℝ) / (6 * x ^ (11 / 20 + ε)) ≤
      (sieveQ ε x : ℝ) / x ^ (11 / 20 + ε) := by
    simp only [Nat.cast_one, one_mul]
    apply (div_le_div_iff₀ (by positivity) hY).mpr
    have : (0 : ℝ) ≤ sieveQ ε x := Nat.cast_nonneg _
    have hYx : Y = x ^ (11 / 20 + ε) := rfl
    have hY' : 0 < x ^ (11 / 20 + ε) := hY
    nlinarith [mul_le_mul_of_nonneg_left
      (show x ^ (11 / 20 + ε) ≤ 6 * x ^ (11 / 20 + ε) by linarith) this]
  have hzu : (sieveQ ε x : ℝ) / x ^ (11 / 20 + ε) ≤
      6 * ((1 : ℕ) : ℝ) * sieveQ ε x / x ^ (11 / 20 + ε) := by
    apply div_le_div_of_nonneg_right _ hY.le
    have : (0 : ℝ) ≤ sieveQ ε x := Nat.cast_nonneg _
    simp only [Nat.cast_one, mul_one]
    nlinarith
  have hu := hC x hxC 1 le_rfl le_rfl _ hzl hzu
  have huni : (Finset.univ : Finset (DirichletCharacter ℂ 1)) = {1} := by
    ext χ
    constructor
    · intro _
      apply Finset.mem_singleton.mpr
      apply DFunLike.ext
      intro z
      rw [Subsingleton.elim z (1 : ZMod 1), map_one, map_one]
    · intro _
      exact Finset.mem_univ χ
  have hχ : ∀ m : ℕ, (1 : DirichletCharacter ℂ 1) (m : ZMod 1) = 1 := by
    intro m
    rw [Subsingleton.elim (m : ZMod 1) 1, map_one]
  rw [huni, Finset.sum_singleton] at hu
  simp only [Complex.ofReal_zero, mul_zero, zero_div, sub_zero, hχ, mul_one,
    Nat.cast_one, one_mul] at hu
  have hcongr : ∀ y : ℝ,
      (∑ m ∈ (rightInterval ε x).filter
          (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + y * ((sieveQ ε x : ℝ) / x ^ (11 / 20 + ε))),
        ((b1 x m : ℝ) : ℂ)) =
      Task387.windowSum (Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊)
        (fun m => (BlockRefute210.blockSign L m : ℂ)) (Q / Y) y := by
    intro y
    unfold Task387.windowSum
    refine Finset.sum_congr ?_ fun m hm => ?_
    · rfl
    · have hmI : m ∈ rightInterval ε x := (Finset.mem_filter.mp hm).1
      have hm0 : 0 < m := by
        have h1 := (Finset.mem_Ioc.mp (by simpa [rightInterval] using hmI)).1
        omega
      dsimp [b1]
      rw [if_neg (by omega)]
      rfl
  simp only [hcongr] at hu
  have hh : (Q ^ 2 * Y) * (1 / 128 : ℝ) ≤
      (Q ^ 2 * Y) * (C * Real.log x ^ (-1 : ℝ)) := by
    convert hl.trans hu using 1 <;> ring
  have hc : (1 / 128 : ℝ) ≤ C * Real.log x ^ (-1 : ℝ) :=
    (mul_le_mul_iff_right₀ hscale).mp hh
  have hlog : 0 < Real.log x := by nlinarith [abs_nonneg C]
  rw [Real.rpow_neg hlog.le, Real.rpow_one, ← div_eq_mul_inv] at hc
  have hc' := (le_div_iff₀ hlog).mp hc
  linarith [le_abs_self C]

end LeanLab.BHP1997.OpusBHPS

#print axioms LeanLab.BHP1997.OpusBHPS.not_upper_self_scaled_moment_single_character_BHPS
