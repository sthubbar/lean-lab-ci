import LeanLab.KumchevLiu2007.SPLIT_P10_vonMangoldt_energy
import Mathlib.Algebra.BigOperators.Intervals

namespace LeanLab.KumchevLiu2007.BlockSplit628.P10.Task916

open LeanLab.PerelliPintz1992.Section6 (zeroTruncation mem_zeroTruncation)
open scoped Classical

/-- LEAF CITED. Davenport, Multiplicative Number Theory, chapter 17 page 109
displays 9 and 10 and chapter 19 page 117 displays 4 to 8. Use the full integer
endpoint convention. The unit-height count bounds the zeros on the
height boundary. Absorb the trivial zero terms and the principal floor
correction into the pointwise error. The additive term may depend
on the character and the height but is independent of the endpoint. -/
theorem leaf_fixed_height_centered_prefix :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ.IsPrimitive →
      ∀ T : ℝ, 2 ≤ T → ∀ Z : Finset ℂ, IsZeroSet χ T Z → ∃ b : ℂ,
        ∀ x : ℝ, 2 ≤ x → T ≤ x →
          ‖(∑ m ∈ Finset.Ioc 0 ⌊x⌋₊, coeff χ m) +
            (∑ ρ ∈ Z, (mult χ ρ : ℂ) * ((x : ℂ) ^ ρ / ρ)) - b‖ ≤
          D * (x / T * Real.log ((q : ℝ) * x * T) ^ 2 + Real.log ((q : ℝ) * x)) := by
  obtain ⟨D, hD, hdiff⟩ := leaf_P10_explicit_formula_difference
  refine ⟨D, hD, ?_⟩
  intro q _ χ hχ T hT Z hZ
  obtain ⟨Z0, hZ0, hbd⟩ := hdiff q χ hχ T hT
  have hZeq : Z = Z0 := by
    apply Finset.ext
    intro ρ
    rw [hZ ρ, hZ0 ρ]
  let b : ℂ := (∑ m ∈ Finset.Ioc 0 ⌊T⌋₊, coeff χ m) +
    (∑ ρ ∈ Z0, (mult χ ρ : ℂ) * ((T : ℂ) ^ ρ / ρ))
  refine ⟨b, ?_⟩
  intro x hx hTx
  rw [hZeq]
  have hfloor : ⌊T⌋₊ ≤ ⌊x⌋₊ := Nat.floor_le_floor hTx
  have hsumdiff :
      (∑ m ∈ Finset.Ioc 0 ⌊x⌋₊, coeff χ m) -
        (∑ m ∈ Finset.Ioc 0 ⌊T⌋₊, coeff χ m) =
      ∑ m ∈ Finset.Ioc ⌊T⌋₊ ⌊x⌋₊, coeff χ m := by
    rw [← Finset.sum_Ioc_consecutive (coeff χ) (Nat.zero_le ⌊T⌋₊) hfloor]
    ring
  have hzerodiff :
      (∑ ρ ∈ Z0, (mult χ ρ : ℂ) * ((x : ℂ) ^ ρ / ρ)) -
        (∑ ρ ∈ Z0, (mult χ ρ : ℂ) * ((T : ℂ) ^ ρ / ρ)) =
      ∑ ρ ∈ Z0, (mult χ ρ : ℂ) * (((x : ℂ) ^ ρ - (T : ℂ) ^ ρ) / ρ) := by
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro ρ _
    ring
  have hgoal :
      (∑ m ∈ Finset.Ioc 0 ⌊x⌋₊, coeff χ m) +
          (∑ ρ ∈ Z0, (mult χ ρ : ℂ) * ((x : ℂ) ^ ρ / ρ)) - b =
      (∑ m ∈ Finset.Ioc ⌊T⌋₊ ⌊x⌋₊, coeff χ m) +
          (∑ ρ ∈ Z0, (mult χ ρ : ℂ) * (((x : ℂ) ^ ρ - (T : ℂ) ^ ρ) / ρ)) := by
    dsimp only [b]
    calc
      (∑ m ∈ Finset.Ioc 0 ⌊x⌋₊, coeff χ m) +
          (∑ ρ ∈ Z0, (mult χ ρ : ℂ) * ((x : ℂ) ^ ρ / ρ)) -
          ((∑ m ∈ Finset.Ioc 0 ⌊T⌋₊, coeff χ m) +
            (∑ ρ ∈ Z0, (mult χ ρ : ℂ) * ((T : ℂ) ^ ρ / ρ))) =
        ((∑ m ∈ Finset.Ioc 0 ⌊x⌋₊, coeff χ m) -
          (∑ m ∈ Finset.Ioc 0 ⌊T⌋₊, coeff χ m)) +
          ((∑ ρ ∈ Z0, (mult χ ρ : ℂ) * ((x : ℂ) ^ ρ / ρ)) -
            (∑ ρ ∈ Z0, (mult χ ρ : ℂ) * ((T : ℂ) ^ ρ / ρ))) := by ring
      _ = (∑ m ∈ Finset.Ioc ⌊T⌋₊ ⌊x⌋₊, coeff χ m) +
          (∑ ρ ∈ Z0, (mult χ ρ : ℂ) * (((x : ℂ) ^ ρ - (T : ℂ) ^ ρ) / ρ)) := by
            rw [hsumdiff, hzerodiff]
  rw [hgoal]
  exact hbd T x hT hTx le_rfl

/-- LEAF EASY. The error envelope in Davenport chapter 19 page 117
display 5, with the endpoint term majorized by a logarithm, is nondecreasing. -/
theorem leaf_explicit_error_mono {q T x x' : ℝ}
    (hq : 1 ≤ q) (hT : 2 ≤ T) (hx : 2 ≤ x) (hxx' : x ≤ x') :
    x / T * Real.log (q * x * T) ^ 2 + Real.log (q * x) ≤
      x' / T * Real.log (q * x' * T) ^ 2 + Real.log (q * x') := by
  have hq0 : 0 < q := by linarith
  have hT0 : 0 < T := by linarith
  have hx0 : 0 < x := by linarith
  have hx'0 : 0 < x' := lt_of_lt_of_le hx0 hxx'
  have hqx0 : 0 < q * x := mul_pos hq0 hx0
  have hqx'0 : 0 < q * x' := mul_pos hq0 hx'0
  have hqxT0 : 0 < q * x * T := mul_pos hqx0 hT0
  have hqx'T0 : 0 < q * x' * T := mul_pos hqx'0 hT0
  have hqx2 : (2 : ℝ) ≤ q * x := by
    have h := mul_le_mul hq hx (by norm_num : (0 : ℝ) ≤ 2) (by linarith : (0 : ℝ) ≤ q)
    simpa using h
  have hqxT4 : (4 : ℝ) ≤ q * x * T := by
    have h := mul_le_mul hqx2 hT (by norm_num : (0 : ℝ) ≤ 2) (by linarith : (0 : ℝ) ≤ q * x)
    have hshape : q * x * T = (q * x) * T := by ring
    rw [hshape]
    nlinarith [h]
  have hmul_le : q * x * T ≤ q * x' * T := by
    have h1 : q * x ≤ q * x' := mul_le_mul_of_nonneg_left hxx' hq0.le
    exact mul_le_mul_of_nonneg_right h1 hT0.le
  have hlog_le : Real.log (q * x * T) ≤ Real.log (q * x' * T) :=
    Real.log_le_log hqxT0 hmul_le
  have hlog_nonneg : 0 ≤ Real.log (q * x * T) := Real.log_nonneg (by linarith)
  have hlog2_le : Real.log (q * x * T) ^ 2 ≤ Real.log (q * x' * T) ^ 2 :=
    pow_le_pow_left₀ hlog_nonneg hlog_le 2
  have hdiv_le : x / T ≤ x' / T := div_le_div_of_nonneg_right hxx' hT0.le
  have hterm_le :
      x / T * Real.log (q * x * T) ^ 2 ≤ x' / T * Real.log (q * x' * T) ^ 2 :=
    mul_le_mul hdiv_le hlog2_le (sq_nonneg _) (div_nonneg hx'0.le hT0.le)
  have hqx_le : q * x ≤ q * x' := mul_le_mul_of_nonneg_left hxx' hq0.le
  have hlogq_le : Real.log (q * x) ≤ Real.log (q * x') :=
    Real.log_le_log hqx0 hqx_le
  exact add_le_add hterm_le hlogq_le

/-- CONDITIONAL on the fixed-height prefix formula and the monotonicity of
its error envelope. Subtract the two prefixes at the same height and with
the same zero set and constant. -/
theorem explicit_formula_difference_from_leaves :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ.IsPrimitive →
      ∀ T : ℝ, 2 ≤ T → ∃ Z : Finset ℂ, IsZeroSet χ T Z ∧
        ∀ x x' : ℝ, 2 ≤ x → x ≤ x' → T ≤ x →
          ‖(∑ m ∈ Finset.Ioc ⌊x⌋₊ ⌊x'⌋₊, coeff χ m) +
            ∑ ρ ∈ Z, (mult χ ρ : ℂ) * (((x' : ℂ) ^ ρ - (x : ℂ) ^ ρ) / ρ)‖ ≤
          D * (x' / T * Real.log ((q : ℝ) * x' * T) ^ 2 + Real.log ((q : ℝ) * x')) := by
  obtain ⟨D, hD, hPrefix⟩ := leaf_fixed_height_centered_prefix
  refine ⟨2 * D, by positivity, ?_⟩
  intro q _ χ hχ T hT
  let q' : ℕ+ := ⟨q, Nat.pos_of_ne_zero (NeZero.ne q)⟩
  let Z := zeroTruncation (q := q') χ 0 T
  have hZ : IsZeroSet χ T Z := by
    intro ρ
    constructor
    · intro hρ
      obtain ⟨⟨_, hβ, hβ', hγ⟩, hzero⟩ := (mem_zeroTruncation (q := q') χ 0 T ρ).mp hρ
      exact ⟨hzero, hβ, hβ', hγ⟩
    · rintro ⟨hzero, hβ, hβ', hγ⟩
      exact (mem_zeroTruncation (q := q') χ 0 T ρ).mpr ⟨⟨hβ.le, hβ, hβ', hγ⟩, hzero⟩
  obtain ⟨b, hE⟩ := hPrefix q χ hχ T hT Z hZ
  refine ⟨Z, hZ, ?_⟩
  intro x x' hx hxx' hTx
  let E (u : ℝ) : ℂ := (∑ m ∈ Finset.Ioc 0 ⌊u⌋₊, coeff χ m) +
    (∑ ρ ∈ Z, (mult χ ρ : ℂ) * ((u : ℂ) ^ ρ / ρ)) - b
  have hSplit := Finset.sum_Ioc_consecutive (coeff χ) (Nat.zero_le ⌊x⌋₊) (Nat.floor_le_floor hxx')
  have hDiff : (∑ m ∈ Finset.Ioc ⌊x⌋₊ ⌊x'⌋₊, coeff χ m) +
      (∑ ρ ∈ Z, (mult χ ρ : ℂ) * (((x' : ℂ) ^ ρ - (x : ℂ) ^ ρ) / ρ)) =
      E x' - E x := by
    dsimp only [E]
    simp only [sub_div, mul_sub, Finset.sum_sub_distrib]
    rw [← hSplit]
    ring
  have hq : (1 : ℝ) ≤ q := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
  have hLeft := (hE x hx hTx).trans
    (mul_le_mul_of_nonneg_left (leaf_explicit_error_mono hq hT hx hxx') hD)
  have hRight := hE x' (hx.trans hxx') (hTx.trans hxx')
  rw [hDiff]
  exact (norm_sub_le _ _).trans (by
    calc
      ‖E x'‖ + ‖E x‖ ≤ _ := add_le_add hRight hLeft
      _ = _ := by ring)

end LeanLab.KumchevLiu2007.BlockSplit628.P10.Task916
