import LeanLab.KumchevLiu2007.VonMangoldtWindow870
import LeanLab.KumchevLiu2007.SquareZeroWeighted870
import LeanLab.KumchevLiu2007.SquareZeroDensity870

/-!
Job P10. Kumchev and Liu 2007, P0088 page 5 hypothesis A2.2 and page 15, the
von Mangoldt part of the fixed window prime energy for one primitive
character. This is Liu and Zhan 1997, Archiv der Mathematik 69, Lemma 5.1 on
pages 388 and 389, with the character sum replaced by one primitive term.

The target leaf_block_square_vonMangoldt_primitive_energy of
SPLIT_block_square_prime_vonMangoldt_energy is cut here into four cited
analytic inputs, each a textbook or journal theorem, and an assembly that is
proved. The assembly follows Saffari and Vaughan 1977 as quoted by Liu and Zhan:
a truncated explicit formula at the two real square roots, the Gallagher type
L2 bound on the zero increments already in SquareZeroWeighted870, a unit height
zero count, a Vinogradov Korobov zero free region with Siegel's theorem, for the
real zero, and Huxley's zero density bound at twelve fifths.

The four leaves carry sorry. Every other declaration is proved. AI wrote the
Lean code. Goldbach is open.
-/

namespace LeanLab.KumchevLiu2007.BlockSplit628.P10

open Task556a MeasureTheory Filter
open scoped Classical

/-! ## The zero set and its multiplicities -/

/-- The nontrivial zeros of `L(s, χ)` up to height `T`, as a membership
predicate for a finite set. -/
def IsZeroSet {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (T : ℝ) (Z : Finset ℂ) : Prop :=
  ∀ ρ : ℂ, ρ ∈ Z ↔ χ.LFunction ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧ |ρ.im| ≤ T

/-- The multiplicity of a zero. -/
noncomputable def mult {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (ρ : ℂ) : ℕ :=
  analyticOrderNatAt χ.LFunction ρ

/-- The centered von Mangoldt coefficient of Liu and Zhan 1997 page 389, with
`Λ(m, χ0) = Λ(m) - 1` for the principal character. -/
noncomputable def coeff {q : ℕ} (χ : DirichletCharacter ℂ q) (m : ℕ) : ℂ :=
  (((ArithmeticFunction.vonMangoldt m : ℝ) : ℂ) - (if χ = 1 then 1 else 0)) * χ m

/-! ## The four cited leaves -/

/-- LEAF: HARD, CITED. Davenport, Multiplicative Number Theory, chapter 17
displays 9 to 11 for the zeta function and chapter 19 pages 115 to 118 for a
primitive character; Montgomery and Vaughan, Multiplicative Number Theory I,
Theorems 12.5 and 12.10. The truncated explicit formula at a real point, taken
as a difference between two points, so that the constant `b(χ)`, the low zeros
and the trivial zeros cancel. For the principal character of modulus one the
coefficient is `Λ(m) - 1`, and the main term `x' - x` differs from the
number of integers in the interval by at most one, which the error absorbs.
The zero set exists because the zeros in a rectangle are finitely many. -/
theorem leaf_P10_explicit_formula_difference :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ.IsPrimitive →
      ∀ T : ℝ, 2 ≤ T → ∃ Z : Finset ℂ, IsZeroSet χ T Z ∧
        ∀ x x' : ℝ, 2 ≤ x → x ≤ x' → T ≤ x →
          ‖(∑ m ∈ Finset.Ioc ⌊x⌋₊ ⌊x'⌋₊, coeff χ m) +
            ∑ ρ ∈ Z, (mult χ ρ : ℂ) * (((x' : ℂ) ^ ρ - (x : ℂ) ^ ρ) / ρ)‖ ≤
          D * (x' / T * Real.log ((q : ℝ) * x' * T) ^ 2 + Real.log ((q : ℝ) * x')) := by
  sorry

/-- LEAF: MEDIUM, CITED. Davenport chapter 16 display 3 and the remark after
it on page 102: the number of zeros of `L(s, χ)` with `|γ - τ| ≤ 1` is
`O(log q(|τ| + 2))`, uniformly in the primitive character. Zeros of the set
have height at most `T`, so the bound is stated through `T`. -/
theorem leaf_P10_unit_height_count :
    ∃ K0 : ℝ, 0 ≤ K0 ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ.IsPrimitive →
      ∀ T : ℝ, 2 ≤ T → ∀ Z : Finset ℂ, IsZeroSet χ T Z → ∀ τ : ℝ,
        (∑ ρ ∈ Z.filter (fun ρ => |ρ.im - τ| ≤ 1 / 2), (mult χ ρ : ℝ)) ≤
          K0 * Real.log ((q : ℝ) * (T + 2)) := by
  sorry

/-- LEAF: HARD, CITED. The Vinogradov Korobov zero free region for Dirichlet
L functions, Iwaniec and Kowalski Theorem 8.29 and Montgomery 1971 Topics in
Multiplicative Number Theory chapter 11: no zero with
`σ > 1 - c / (log q + (log (|t| + 3))^(2/3) (log log (|t| + 3))^(1/3))` apart
from one real zero of a real character, and Siegel's theorem, Davenport
chapter 21, for that zero: `1 - β1 ≥ c(δ) q^(-δ)`. With `q ≤ (log y)^(B+1)`
and `|γ| ≤ y` both bounds exceed `c / (log y)^(3/4)` for large `y`. The
threshold on `y` is ineffective through Siegel's constant. -/
theorem leaf_P10_zero_free_log_power (B : ℝ) (hB : 0 < B) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ y : ℝ in atTop, ∀ (q : ℕ) [NeZero q],
      (q : ℝ) ≤ Real.log y ^ (B + 1) → ∀ χ : DirichletCharacter ℂ q, χ.IsPrimitive →
      ∀ ρ : ℂ, χ.LFunction ρ = 0 → 0 < ρ.re → ρ.re < 1 → |ρ.im| ≤ y →
        ρ.re ≤ 1 - c / Real.log y ^ (3 / 4 : ℝ) := by
  sorry

/-- LEAF: HARD, CITED. Huxley 1975, Acta Arithmetica 26, pages 435 to 444,
Large values of Dirichlet polynomials III, and Iwaniec and Kowalski
Theorem 10.4: `N(σ, T, χ) ≪ (q T)^((12/5)(1 - σ)) (log q T)^A` for a single
primitive character, uniformly for `0 ≤ σ ≤ 1` and `T ≥ 2`. Below one half
the bound follows from the zero count of Davenport chapter 16. -/
theorem leaf_P10_huxley_density :
    ∃ D d : ℝ, 0 ≤ D ∧ 0 ≤ d ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
      χ.IsPrimitive → ∀ T : ℝ, 2 ≤ T → ∀ Z : Finset ℂ, IsZeroSet χ T Z →
      ∀ σ : ℝ, σ ∈ Set.Icc (0 : ℝ) 1 →
        (∑ ρ ∈ Z.filter (fun ρ => σ ≤ ρ.re), (mult χ ρ : ℝ)) ≤
          D * Real.log ((q : ℝ) * T) ^ d * ((q : ℝ) * T) ^ ((12 / 5) * (1 - σ)) := by
  sorry

/-! ## Elementary helpers, all proved -/

/-- Liu and Zhan 1997 page 389 below Lemma 5.1: the lab coefficient equals the
centered coefficient for a primitive character, since the primitive principal
character has modulus one. Restated from Recut880. -/
theorem squareCharacterCoefficient_eq_coeff {q : ℕ} (hq : 1 ≤ q)
    (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) :
    squareCharacterCoefficient χ
      (fun m => ((ArithmeticFunction.vonMangoldt m : ℝ) : ℂ)) (fun _ => 1) = coeff χ := by
  have : NeZero q := ⟨by omega⟩
  funext m
  by_cases hp : χ = 1
  · have hq1 : q = 1 := by
      rw [DirichletCharacter.isPrimitive_def, hp, DirichletCharacter.conductor_one] at hχ
      exact hχ.symm
    subst q
    have hm : IsUnit (m : ZMod 1) :=
      (ZMod.isUnit_iff_coprime m 1).2 (Nat.coprime_one_right m)
    simp [squareCharacterCoefficient, coeff, hp, MulChar.one_apply hm]
  · simp [squareCharacterCoefficient, coeff, hp]

/-- Any fixed multiple of a logarithm power is eventually below any fixed
positive power. Restated from PrimeShortIntervalCharacter_Leaves. -/
theorem eventually_logpow_le (δ A c : ℝ) (hδ : 0 < δ) :
    ∀ᶠ y : ℝ in atTop, c * Real.log y ^ A ≤ y ^ δ := by
  have h := (isLittleO_log_rpow_rpow_atTop A hδ).bound
    (show (0 : ℝ) < 1 / (|c| + 1) by positivity)
  filter_upwards [h, eventually_ge_atTop (1 : ℝ)] with y hy hy1
  have hL : 0 ≤ Real.log y := Real.log_nonneg hy1
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hL _),
    Real.norm_of_nonneg (Real.rpow_nonneg (by linarith) _)] at hy
  have h0 : c * Real.log y ^ A ≤ (|c| + 1) * Real.log y ^ A :=
    mul_le_mul_of_nonneg_right (by linarith [le_abs_self c]) (Real.rpow_nonneg hL _)
  calc _ ≤ (|c| + 1) * Real.log y ^ A := h0
    _ ≤ (|c| + 1) * (1 / (|c| + 1) * y ^ δ) := by gcongr
    _ = y ^ δ := by field_simp

/-- The square window between `t` and `t + u` is the integer interval between
the floors of the two square roots, once `t + u ≤ 3 y`. -/
theorem window_eq_Ioc_floor_sqrt {y t u : ℝ} (ht : 0 < t) (hu : 0 ≤ u) (h3 : t + u ≤ 3 * y) :
    (Finset.range (⌊Real.sqrt (3 * y)⌋₊ + 1)).filter
      (fun n : ℕ => t < (n : ℝ) ^ 2 ∧ (n : ℝ) ^ 2 ≤ t + u) =
    Finset.Ioc ⌊Real.sqrt t⌋₊ ⌊Real.sqrt (t + u)⌋₊ := by
  ext n
  simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ioc]
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hsq : Real.sqrt ((n : ℝ) ^ 2) = n := Real.sqrt_sq hn
  have h1 : ⌊Real.sqrt t⌋₊ < n ↔ t < (n : ℝ) ^ 2 := by
    rw [Nat.floor_lt (Real.sqrt_nonneg _), ← Real.sqrt_lt_sqrt_iff ht.le, hsq]
  have h2 : n ≤ ⌊Real.sqrt (t + u)⌋₊ ↔ (n : ℝ) ^ 2 ≤ t + u := by
    rw [Nat.le_floor_iff (Real.sqrt_nonneg _),
      ← Real.sqrt_le_sqrt_iff (by linarith : (0 : ℝ) ≤ t + u), hsq]
  constructor
  · rintro ⟨-, ha, hb⟩
    exact ⟨h1.2 ha, h2.2 hb⟩
  · rintro ⟨ha, hb⟩
    refine ⟨?_, h1.1 ha, h2.1 hb⟩
    rw [Nat.lt_succ_iff, Nat.le_floor_iff (Real.sqrt_nonneg _), ← hsq]
    exact Real.sqrt_le_sqrt (by linarith [h2.1 hb])

/-- The complex power of a square root is the half power. -/
theorem ofReal_sqrt_cpow {t : ℝ} (ht : 0 ≤ t) (ρ : ℂ) :
    ((Real.sqrt t : ℝ) : ℂ) ^ ρ = (t : ℂ) ^ (ρ / 2) := by
  rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow ht, ← Complex.cpow_mul]
  · congr 1
    push_cast
    ring
  · rw [← Complex.ofReal_log ht, ← Complex.ofReal_mul, Complex.ofReal_im]
    exact neg_lt_zero.mpr Real.pi_pos
  · rw [← Complex.ofReal_log ht, ← Complex.ofReal_mul, Complex.ofReal_im]
    exact Real.pi_pos.le


/-- Liu and Zhan 1997 pages 388 and 389: the dyadic square energy is bounded
by the pointwise remainder and the L2 mass of the zero increments. Restated
from VonMangoldtZeroTransfer870, which imports the user of this file, with
the unit height bound renamed `K`. -/
theorem energy_le_zero_moment_and_remainder {y u T K R : ℝ}
    (hy : 0 < y) (hu : 0 ≤ u) (huy : u ≤ y) (hK : 0 ≤ K)
    (c : ℕ → ℂ) (Z : Finset ℂ) (m : ℂ → ℕ)
    (hZ : ∀ ρ ∈ Z, 0 < ρ.re ∧ ρ.re ≤ 1 ∧ |ρ.im| ≤ T)
    (hunit : ∀ τ : ℝ, ∑ ρ ∈ Z.filter (fun ρ => |ρ.im - τ| ≤ 1 / 2), (m ρ : ℝ) ≤ K)
    (happrox : ∀ t ∈ Set.Icc y (2 * y),
      ‖(∑ n ∈ (Finset.range (⌊Real.sqrt (3 * y)⌋₊ + 1)).filter
          (fun n : ℕ => t < (n : ℝ) ^ 2 ∧ (n : ℝ) ^ 2 ≤ t + u), c n) +
        ∑ ρ ∈ Z, (m ρ : ℂ) * ((((t + u : ℝ) : ℂ) ^ (ρ / 2) - (t : ℂ) ^ (ρ / 2)) / ρ)‖ ≤ R) :
    dyadicSquareEnergy y u c ≤ 2 * y * R ^ 2 +
      256 * u ^ 2 * K * (1 + Real.log (⌈2 * T⌉₊ + 1 : ℝ)) *
        ∑ ρ ∈ Z, (m ρ : ℝ) * (2 * y) ^ (ρ.re - 1) := by
  let A (t : ℝ) := ∑ n ∈ (Finset.range (⌊Real.sqrt (3 * y)⌋₊ + 1)).filter
    (fun n : ℕ => t < (n : ℝ) ^ 2 ∧ (n : ℝ) ^ 2 ≤ t + u), c n
  let D (t : ℝ) := ∑ ρ ∈ Z, (m ρ : ℂ) *
    ((((t + u : ℝ) : ℂ) ^ (ρ / 2) - (t : ℂ) ^ (ρ / 2)) / ρ)
  let C := 128 * u ^ 2 * K * (1 + Real.log (⌈2 * T⌉₊ + 1 : ℝ)) *
    ∑ ρ ∈ Z, (m ρ : ℝ) * (2 * y) ^ (ρ.re - 1)
  have hyy : y ≤ 2 * y := by linarith
  have hlo : (2 * y) / 4 ≤ y := by linarith
  have haa : IntervalIntegrable (fun t => ‖A t‖ ^ 2) volume y (2 * y) :=
    Eq33RouteD.short_sum_sq_intervalIntegrable _ c u y (2 * y)
  have hD : ContinuousOn (fun t => ‖D t‖ ^ 2) (Set.uIcc ((2 * y) / 4) (2 * y)) := by
    rw [Set.uIcc_of_le (hlo.trans hyy)]
    have hpow (z : ℂ) : ContinuousOn (fun t : ℝ => (t : ℂ) ^ z) (Set.Ioi 0) :=
      fun t ht => (Complex.continuousAt_ofReal_cpow_const t z (Or.inr ht.ne')).continuousWithinAt
    have hpos : Set.Icc ((2 * y) / 4) (2 * y) ⊆ Set.Ioi 0 :=
      fun t ht => lt_of_lt_of_le (by positivity) ht.1
    have hshift : Set.MapsTo (fun t => t + u) (Set.Icc ((2 * y) / 4) (2 * y)) (Set.Ioi 0) :=
      fun t ht => add_pos_of_pos_of_nonneg (hpos ht) hu
    refine (continuousOn_finsetSum Z fun ρ _ => ?_).norm.pow 2
    exact continuousOn_const.mul
      ((((hpow _).comp (continuousOn_id.add continuousOn_const) hshift).sub
        ((hpow _).mono hpos)).div_const _)
  have hdi : IntervalIntegrable (fun t => ‖D t‖ ^ 2) volume ((2 * y) / 4) (2 * y) :=
    hD.intervalIntegrable
  have hshort : IntervalIntegrable (fun t => ‖D t‖ ^ 2) volume y (2 * y) :=
    hdi.mono_set (by
      rw [Set.uIcc_of_le hyy, Set.uIcc_of_le (hlo.trans hyy)]
      exact Set.Icc_subset_Icc_left hlo)
  have hz : (∫ t in y..2 * y, ‖D t‖ ^ 2) ≤ C := by
    refine (intervalIntegral.integral_mono_interval hlo hyy le_rfl
      (Filter.Eventually.of_forall fun _ => sq_nonneg _) hdi).trans ?_
    exact square_zero_increment_energy_of_unit_count (by positivity) hu (by linarith)
      hK Z m hZ hunit
  have hpt (t : ℝ) (ht : t ∈ Set.Icc y (2 * y)) : ‖A t‖ ^ 2 ≤ 2 * R ^ 2 + 2 * ‖D t‖ ^ 2 := by
    have h := (norm_sub_le (A t + D t) (D t)).trans (add_le_add (happrox t ht) le_rfl)
    rw [add_sub_cancel_right] at h
    exact (pow_le_pow_left₀ (norm_nonneg _) h 2).trans (by nlinarith [sq_nonneg (R - ‖D t‖)])
  change (∫ t in y..2 * y, ‖A t‖ ^ 2) ≤ _
  calc
    _ ≤ ∫ t in y..2 * y, 2 * R ^ 2 + 2 * ‖D t‖ ^ 2 :=
      intervalIntegral.integral_mono_on hyy haa (intervalIntegrable_const.add (hshort.const_mul 2)) hpt
    _ = 2 * y * R ^ 2 + 2 * (∫ t in y..2 * y, ‖D t‖ ^ 2) := by
      rw [intervalIntegral.integral_add intervalIntegrable_const (hshort.const_mul 2),
        intervalIntegral.integral_const, smul_eq_mul, intervalIntegral.integral_const_mul]
      ring
    _ ≤ 2 * y * R ^ 2 + 2 * C := by gcongr
    _ = _ := by dsimp [C]; ring

/-- Saffari and Vaughan 1977 as used by Liu and Zhan 1997 page 389: a Huxley
density bound at height `P` with `P ^ (12/5) ≤ Y ^ (1 - η)` gives the
exponential count hypothesis of the weighted zero sum at the scale `Y`. -/
theorem count_of_density {Y P DH d η : ℝ} (hY : 1 < Y) (hP : 2 ≤ P) (hPY : P ≤ Y)
    (_hDH : 0 ≤ DH) (hDHlog : DH ≤ Real.log Y) (hd : 0 ≤ d) (hη : η ≤ 1)
    (hheight : P ^ (12 / 5 : ℝ) ≤ Y ^ (1 - η)) (Z : Finset ℂ) (m : ℂ → ℕ)
    (hstrip : ∀ ρ ∈ Z, 0 ≤ ρ.re)
    (hcount : ∀ σ : ℝ, σ ∈ Set.Icc (0 : ℝ) 1 →
      (∑ ρ ∈ Z.filter (fun ρ => σ ≤ ρ.re), (m ρ : ℝ)) ≤
        DH * Real.log P ^ d * P ^ ((12 / 5) * (1 - σ))) :
    ∀ v : ℝ, 0 ≤ v →
      (∑ ρ ∈ Z.filter (fun ρ => (1 - ρ.re) * Real.log Y ≤ v), (m ρ : ℝ)) ≤
        Real.log Y ^ (d + 1) * Real.exp ((1 - η) * v) := by
  intro v hv
  set L := Real.log Y with hLdef
  have hY0 : 0 < Y := by linarith
  have hL : 0 < L := Real.log_pos hY
  have hP0 : 0 < P := by linarith
  set σ := max 0 (1 - v / L) with hσdef
  have hσ : σ ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨le_max_left _ _, max_le zero_le_one (by linarith [div_nonneg hv hL.le])⟩
  have hsub : Z.filter (fun ρ => (1 - ρ.re) * L ≤ v) ⊆ Z.filter (fun ρ => σ ≤ ρ.re) := by
    intro ρ hρ
    obtain ⟨hz, he⟩ := Finset.mem_filter.mp hρ
    have h1 : 1 - ρ.re ≤ v / L := (le_div_iff₀ hL).mpr he
    exact Finset.mem_filter.mpr ⟨hz, max_le (hstrip ρ hz) (by linarith)⟩
  have hs : (1 - σ) * L ≤ v := by
    have hs' : 1 - σ ≤ v / L := by linarith [le_max_right 0 (1 - v / L)]
    exact (le_div_iff₀ hL).mp hs'
  have hlogP : Real.log P ≤ L := Real.log_le_log hP0 hPY
  have hlogP0 : 0 ≤ Real.log P := Real.log_nonneg (by linarith)
  calc
    _ ≤ ∑ ρ ∈ Z.filter (fun ρ => σ ≤ ρ.re), (m ρ : ℝ) :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.cast_nonneg _)
    _ ≤ DH * Real.log P ^ d * P ^ ((12 / 5) * (1 - σ)) := hcount σ hσ
    _ ≤ L * L ^ d * Real.exp ((1 - η) * v) := by
      refine mul_le_mul (mul_le_mul hDHlog (Real.rpow_le_rpow hlogP0 hlogP hd)
        (Real.rpow_nonneg hlogP0 _) hL.le) ?_ (Real.rpow_nonneg hP0.le _) (by positivity)
      calc P ^ ((12 / 5) * (1 - σ)) = (P ^ (12 / 5 : ℝ)) ^ (1 - σ) := Real.rpow_mul hP0.le _ _
        _ ≤ (Y ^ (1 - η)) ^ (1 - σ) :=
          Real.rpow_le_rpow (Real.rpow_nonneg hP0.le _) hheight (sub_nonneg.mpr hσ.2)
        _ = Real.exp ((1 - η) * ((1 - σ) * L)) := by
          rw [← Real.rpow_mul hY0.le, Real.rpow_def_of_pos hY0]
          congr 1
          ring
        _ ≤ _ := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hs (sub_nonneg.mpr hη))
    _ = _ := by
      rw [Real.rpow_add_one hL.ne']
      ring

/-! ## The assembly -/

set_option maxHeartbeats 4000000 in
/-- Liu and Zhan 1997 Lemma 5.1, pages 388 and 389, one primitive character,
widths from `y ^ (71/120)` up to `y`, derived from the four leaves. This is the
hypothesis of block_square_vonMangoldt_primitive_energy_of_liu_zhan.
CONDITIONAL ON leaf_P10_explicit_formula_difference,
leaf_P10_unit_height_count, leaf_P10_zero_free_log_power and
leaf_P10_huxley_density. -/
theorem short_dyadic_mean_of_leaves (B : ℝ) (hB : 0 < B) :
    ∃ K y0 : ℝ, 0 < K ∧
      ∀ y : ℝ, y0 ≤ y → ∀ u : ℝ, y ^ (71 / 120 : ℝ) < u → u ≤ y →
        ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ Real.log y ^ (B + 1) →
        ∀ χ : DirichletCharacter ℂ q, χ.IsPrimitive →
          dyadicSquareEnergy y u
            (squareCharacterCoefficient χ
              (fun m => ((ArithmeticFunction.vonMangoldt m : ℝ) : ℂ)) (fun _ => 1)) ≤
            K * u ^ 2 / Real.log y ^ (4 * B) := by
  obtain ⟨D, hD, hEF⟩ := leaf_P10_explicit_formula_difference
  obtain ⟨K0, hK0, hCount⟩ := leaf_P10_unit_height_count
  obtain ⟨c, hc, hZF⟩ := leaf_P10_zero_free_log_power B hB
  obtain ⟨DH, d, hDH, hd, hHux⟩ := leaf_P10_huxley_density
  set R : ℝ := 19 * D + 1 with hRdef
  set M : ℝ := 4 * K0 with hMdef
  have hR : 0 < R := by positivity
  have hM : 0 ≤ M := by positivity
  have hsave := square_zero_weighted_density_log_saving (4 * B + 2) (d + 1) (1 / 100) c
    (by norm_num) hc
  have hsave2 := (tendsto_id.const_mul_atTop two_pos :
    Filter.Tendsto (fun y : ℝ => 2 * y) atTop atTop).eventually hsave
  have main : ∀ᶠ y : ℝ in atTop, ∀ u : ℝ, y ^ (71 / 120 : ℝ) < u → u ≤ y →
      ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ Real.log y ^ (B + 1) →
      ∀ χ : DirichletCharacter ℂ q, χ.IsPrimitive →
        dyadicSquareEnergy y u
          (squareCharacterCoefficient χ
            (fun m => ((ArithmeticFunction.vonMangoldt m : ℝ) : ℂ)) (fun _ => 1)) ≤
          (2 * R ^ 2 + 256 * M) * u ^ 2 / Real.log y ^ (4 * B) := by
    filter_upwards [eventually_ge_atTop (16 : ℝ),
      eventually_logpow_le (11 / 120) (2 * B + 3) 1 (by norm_num),
      eventually_logpow_le (11 / 120) (2 * B + 1) (2 * D) (by norm_num),
      eventually_logpow_le (1 / 100) ((12 / 5) * (3 * B + 4)) 1 (by norm_num),
      eventually_logpow_le (1 / 2) (3 * B + 4) 1 (by norm_num),
      eventually_logpow_le 1 (B + 1) 1 (by norm_num),
      Real.tendsto_log_atTop.eventually_ge_atTop (max 2 DH), hZF, hsave2]
      with y hy16 hE2 hE3 hE4 hE5 hE6 hE7 hZFy hsavey
    intro u hu huy q hq hqL χ hχ
    have : NeZero q := ⟨by omega⟩
    -- basic sizes
    set L := Real.log y with hLdef
    have hL2 : 2 ≤ L := (le_max_left _ _).trans hE7
    have hLDH : DH ≤ L := (le_max_right _ _).trans hE7
    have hL0 : 0 < L := by linarith
    have hL1 : 1 ≤ L := by linarith
    have hy0 : 0 < y := by linarith
    have hy1 : 1 < y := by linarith
    have hu0 : 0 < u := (Real.rpow_pos_of_pos hy0 _).trans hu
    have hsy : Real.sqrt y = y ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow y
    have hsy0 : 0 < Real.sqrt y := Real.sqrt_pos.mpr hy0
    have hsy4 : 4 ≤ Real.sqrt y := (Real.le_sqrt (by norm_num) hy0.le).mpr (by norm_num; linarith)
    have hsyy : Real.sqrt y * Real.sqrt y = y := Real.mul_self_sqrt hy0.le
    have hsy_le : 2 * Real.sqrt y + 2 ≤ y := by
      have := mul_le_mul_of_nonneg_right hsy4 hsy0.le
      linarith
    set P := L ^ (2 * B) with hPdef
    have hP : 0 < P := Real.rpow_pos_of_pos hL0 _
    have hPne : P ≠ 0 := hP.ne'
    have hpow3 : L ^ (2 * B + 3) = P * L ^ 3 := by
      rw [show (2 * B + 3 : ℝ) = 2 * B + ((3 : ℕ) : ℝ) by norm_num, Real.rpow_add hL0,
        Real.rpow_natCast]
    have hpow1 : L ^ (2 * B + 1) = P * L := by
      rw [Real.rpow_add_one hL0.ne']
    have hpow4 : L ^ (4 * B) = P ^ 2 := by
      rw [hPdef, ← Real.rpow_two, ← Real.rpow_mul hL0.le]
      congr 1
      ring
    have hL4 : 0 < L ^ (4 * B) := Real.rpow_pos_of_pos hL0 _
    -- the truncation height
    set T := y / u * L ^ (2 * B + 3) with hTdef
    have hyu1 : 1 ≤ y / u := (one_le_div hu0).mpr huy
    have hLp2 : 2 ≤ L ^ (2 * B + 3) := by
      calc (2 : ℝ) ≤ L := hL2
        _ = L ^ (1 : ℝ) := (Real.rpow_one L).symm
        _ ≤ L ^ (2 * B + 3) := Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
    have hT2 : 2 ≤ T := by
      calc (2 : ℝ) ≤ L ^ (2 * B + 3) := hLp2
        _ ≤ y / u * L ^ (2 * B + 3) := le_mul_of_one_le_left (by positivity) hyu1
    have hT0 : 0 < T := by linarith
    have hyu : y / u ≤ y ^ (49 / 120 : ℝ) := by
      have h1 : y / u ≤ y / y ^ (71 / 120 : ℝ) :=
        div_le_div_of_nonneg_left hy0.le (Real.rpow_pos_of_pos hy0 _) hu.le
      have h2 : y ^ (49 / 120 : ℝ) = y / y ^ (71 / 120 : ℝ) := by
        rw [show (49 / 120 : ℝ) = 1 - 71 / 120 by norm_num, Real.rpow_sub hy0, Real.rpow_one]
      rw [h2]
      exact h1
    have hTle : T ≤ Real.sqrt y := by
      rw [hsy]
      calc T = y / u * L ^ (2 * B + 3) := rfl
        _ ≤ y ^ (49 / 120 : ℝ) * y ^ (11 / 120 : ℝ) := by
          apply mul_le_mul hyu _ (by positivity) (by positivity)
          simpa using hE2
        _ = y ^ (1 / 2 : ℝ) := by
          rw [← Real.rpow_add hy0]
          norm_num
    have hsy_le_y : Real.sqrt y ≤ y := by linarith
    have hTy : T ≤ y := hTle.trans hsy_le_y
    have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
    have hqy : (q : ℝ) ≤ y := hqL.trans (by simpa using hE6)
    have hqT' : (q : ℝ) * T ≤ y ^ (49 / 120 : ℝ) * L ^ (3 * B + 4) := by
      have h1 : (q : ℝ) * T ≤ L ^ (B + 1) * (y ^ (49 / 120 : ℝ) * L ^ (2 * B + 3)) := by
        apply mul_le_mul hqL _ hT0.le (by positivity)
        exact mul_le_mul_of_nonneg_right hyu (by positivity)
      calc (q : ℝ) * T ≤ L ^ (B + 1) * (y ^ (49 / 120 : ℝ) * L ^ (2 * B + 3)) := h1
        _ = y ^ (49 / 120 : ℝ) * (L ^ (B + 1) * L ^ (2 * B + 3)) := by ring
        _ = y ^ (49 / 120 : ℝ) * L ^ (3 * B + 4) := by
          rw [← Real.rpow_add hL0]
          ring_nf
    have hqT : (q : ℝ) * T ≤ y := by
      calc (q : ℝ) * T ≤ y ^ (49 / 120 : ℝ) * L ^ (3 * B + 4) := hqT'
        _ ≤ y ^ (49 / 120 : ℝ) * y ^ (1 / 2 : ℝ) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          simpa using hE5
        _ = y ^ (109 / 120 : ℝ) := by
          rw [← Real.rpow_add hy0]
          norm_num
        _ ≤ y ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hy1.le (by norm_num)
        _ = y := Real.rpow_one y
    have hqT2 : 2 ≤ (q : ℝ) * T := by
      calc (2 : ℝ) = 1 * 2 := by ring
        _ ≤ (q : ℝ) * T := mul_le_mul hq1 hT2 (by norm_num) (by positivity)
    have hheight : ((q : ℝ) * T) ^ (12 / 5 : ℝ) ≤ (2 * y) ^ (1 - 1 / 100 : ℝ) := by
      calc ((q : ℝ) * T) ^ (12 / 5 : ℝ)
          ≤ (y ^ (49 / 120 : ℝ) * L ^ (3 * B + 4)) ^ (12 / 5 : ℝ) :=
            Real.rpow_le_rpow (by positivity) hqT' (by norm_num)
        _ = y ^ (49 / 50 : ℝ) * L ^ ((12 / 5) * (3 * B + 4)) := by
          rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hy0.le,
            ← Real.rpow_mul hL0.le]
          congr 1
          · norm_num
          · congr 1
            ring
        _ ≤ y ^ (49 / 50 : ℝ) * y ^ (1 / 100 : ℝ) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          simpa using hE4
        _ = y ^ (99 / 100 : ℝ) := by
          rw [← Real.rpow_add hy0]
          norm_num
        _ ≤ (2 * y) ^ (1 - 1 / 100 : ℝ) := by
          rw [show (1 - 1 / 100 : ℝ) = 99 / 100 by norm_num]
          exact Real.rpow_le_rpow hy0.le (by linarith) (by norm_num)
    -- the zero set
    obtain ⟨Z, hZ, hformula⟩ := hEF q χ hχ T hT2
    have hZmem : ∀ ρ ∈ Z, 0 < ρ.re ∧ ρ.re ≤ 1 ∧ |ρ.im| ≤ T := fun ρ hρ =>
      ⟨((hZ ρ).1 hρ).2.1, ((hZ ρ).1 hρ).2.2.1.le, ((hZ ρ).1 hρ).2.2.2⟩
    set K := K0 * Real.log ((q : ℝ) * (T + 2)) with hKdef
    have hqT2' : 1 ≤ (q : ℝ) * (T + 2) := one_le_mul_of_one_le_of_one_le hq1 (by linarith)
    have hK : 0 ≤ K := mul_nonneg hK0 (Real.log_nonneg hqT2')
    have hunit : ∀ τ : ℝ,
        ∑ ρ ∈ Z.filter (fun ρ => |ρ.im - τ| ≤ 1 / 2), (mult χ ρ : ℝ) ≤ K :=
      hCount q χ hχ T hT2 Z hZ
    have hKle : K ≤ 2 * K0 * L := by
      have h1 : (q : ℝ) * (T + 2) ≤ y ^ 2 := by
        calc (q : ℝ) * (T + 2) ≤ y * y := mul_le_mul hqy (by linarith) (by linarith) hy0.le
          _ = y ^ 2 := (sq y).symm
      have h2 : Real.log ((q : ℝ) * (T + 2)) ≤ 2 * L := by
        calc _ ≤ Real.log (y ^ 2) := Real.log_le_log (by linarith) h1
          _ = 2 * L := by
            rw [Real.log_pow]
            push_cast
            ring
      calc K = K0 * Real.log ((q : ℝ) * (T + 2)) := rfl
        _ ≤ K0 * (2 * L) := mul_le_mul_of_nonneg_left h2 hK0
        _ = 2 * K0 * L := by ring
    have hlogT : 1 + Real.log (⌈2 * T⌉₊ + 1 : ℝ) ≤ 2 * L := by
      have h1 : (⌈2 * T⌉₊ : ℝ) < 2 * T + 1 := Nat.ceil_lt_add_one (by positivity)
      have h2 : (⌈2 * T⌉₊ + 1 : ℝ) ≤ y := by linarith
      have h3 : Real.log (⌈2 * T⌉₊ + 1 : ℝ) ≤ L := Real.log_le_log (by positivity) h2
      linarith
    have hlog0 : 0 ≤ 1 + Real.log (⌈2 * T⌉₊ + 1 : ℝ) := by
      have : 0 ≤ Real.log (⌈2 * T⌉₊ + 1 : ℝ) :=
        Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) ⌈2 * T⌉₊])
      linarith
    -- the zero mass
    have hlog2y : L ≤ Real.log (2 * y) := Real.log_le_log hy0 (by linarith)
    have hstrip : ∀ ρ ∈ Z, 0 ≤ ρ.re ∧ ρ.re ≤ 1 - c / Real.log (2 * y) ^ (3 / 4 : ℝ) := by
      intro ρ hρ
      obtain ⟨hz, hre0, hre1, him⟩ := (hZ ρ).1 hρ
      refine ⟨hre0.le, ?_⟩
      have h1 := hZFy q hqL χ hχ ρ hz hre0 hre1 (him.trans hTy)
      have h2 : L ^ (3 / 4 : ℝ) ≤ Real.log (2 * y) ^ (3 / 4 : ℝ) :=
        Real.rpow_le_rpow hL0.le hlog2y (by norm_num)
      have h3 : c / Real.log (2 * y) ^ (3 / 4 : ℝ) ≤ c / L ^ (3 / 4 : ℝ) :=
        div_le_div_of_nonneg_left hc.le (by positivity) h2
      linarith
    have hcount2 := count_of_density (Y := 2 * y) (P := (q : ℝ) * T) (by linarith) hqT2
      (by linarith) hDH (hLDH.trans hlog2y) hd (by norm_num) hheight
      Z (mult χ) (fun ρ hρ => (hZmem ρ hρ).1.le) (hHux q χ hχ T hT2 Z hZ)
    have hmass : ∑ ρ ∈ Z, (mult χ ρ : ℝ) * (2 * y) ^ (ρ.re - 1) ≤
        Real.log (2 * y) ^ (-(4 * B + 2)) := hsavey Z (mult χ) hstrip hcount2
    have hmass2 : Real.log (2 * y) ^ (-(4 * B + 2)) ≤ L ^ (-(4 * B + 2)) := by
      rw [Real.rpow_neg (Real.log_nonneg (by linarith)), Real.rpow_neg hL0.le]
      exact inv_anti₀ (by positivity) (Real.rpow_le_rpow hL0.le hlog2y (by positivity))
    have hsum0 : 0 ≤ ∑ ρ ∈ Z, (mult χ ρ : ℝ) * (2 * y) ^ (ρ.re - 1) :=
      Finset.sum_nonneg fun ρ _ =>
        mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg (by positivity) _)
    have hmassK : K * (1 + Real.log (⌈2 * T⌉₊ + 1 : ℝ)) *
        (∑ ρ ∈ Z, (mult χ ρ : ℝ) * (2 * y) ^ (ρ.re - 1)) ≤ M / L ^ (4 * B) := by
      have hpowE : L ^ (4 * B + 2) = L ^ (4 * B) * L ^ 2 := by
        rw [Real.rpow_add hL0, Real.rpow_two]
      calc K * (1 + Real.log (⌈2 * T⌉₊ + 1 : ℝ)) *
            (∑ ρ ∈ Z, (mult χ ρ : ℝ) * (2 * y) ^ (ρ.re - 1))
          ≤ (2 * K0 * L) * (2 * L) * L ^ (-(4 * B + 2)) :=
            mul_le_mul (mul_le_mul hKle hlogT hlog0 (by positivity)) (hmass.trans hmass2)
              hsum0 (by positivity)
        _ = M / L ^ (4 * B) := by
            rw [Real.rpow_neg hL0.le, hpowE, hMdef]
            field_simp
            ring
    -- the pointwise approximation
    rw [squareCharacterCoefficient_eq_coeff hq χ hχ]
    have happrox : ∀ t ∈ Set.Icc y (2 * y),
        ‖(∑ n ∈ (Finset.range (⌊Real.sqrt (3 * y)⌋₊ + 1)).filter
            (fun n : ℕ => t < (n : ℝ) ^ 2 ∧ (n : ℝ) ^ 2 ≤ t + u), coeff χ n) +
          ∑ ρ ∈ Z, (mult χ ρ : ℂ) *
            ((((t + u : ℝ) : ℂ) ^ (ρ / 2) - (t : ℂ) ^ (ρ / 2)) / ρ)‖ ≤
          R * u / (Real.sqrt y * P) := by
      intro t ht
      obtain ⟨hty, ht2y⟩ := ht
      have ht0 : 0 < t := by linarith
      have htu0 : 0 ≤ t + u := by linarith
      have hx : Real.sqrt y ≤ Real.sqrt t := Real.sqrt_le_sqrt hty
      have hxx' : Real.sqrt t ≤ Real.sqrt (t + u) := Real.sqrt_le_sqrt (by linarith)
      have hx'2 : Real.sqrt (t + u) ≤ 2 * Real.sqrt y := by
        rw [Real.sqrt_le_left (by positivity)]
        have : (2 * Real.sqrt y) ^ 2 = 4 * y := by
          rw [mul_pow, Real.sq_sqrt hy0.le]
          norm_num
        linarith
      have hx2 : 2 ≤ Real.sqrt t := by linarith
      have hTx : T ≤ Real.sqrt t := hTle.trans hx
      rw [window_eq_Ioc_floor_sqrt ht0 hu0.le (by linarith)]
      simp_rw [← ofReal_sqrt_cpow ht0.le, ← ofReal_sqrt_cpow htu0]
      refine (hformula (Real.sqrt t) (Real.sqrt (t + u)) hx2 hxx' hTx).trans ?_
      -- bound the two error terms
      have hx'y : Real.sqrt (t + u) ≤ y := by linarith
      have hx'0 : 0 ≤ Real.sqrt (t + u) := Real.sqrt_nonneg _
      have hqxT : (q : ℝ) * Real.sqrt (t + u) * T ≤ y ^ 3 := by
        have : (q : ℝ) * Real.sqrt (t + u) ≤ y * y := mul_le_mul hqy hx'y hx'0 hy0.le
        calc (q : ℝ) * Real.sqrt (t + u) * T ≤ (y * y) * y :=
              mul_le_mul this hTy hT0.le (by positivity)
          _ = y ^ 3 := by ring
      have hqxT1 : 1 ≤ (q : ℝ) * Real.sqrt (t + u) * T :=
        one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hq1 (by linarith)) (by linarith)
      have hlog3 : Real.log ((q : ℝ) * Real.sqrt (t + u) * T) ≤ 3 * L := by
        calc _ ≤ Real.log (y ^ 3) := Real.log_le_log (by linarith) hqxT
          _ = 3 * L := by
            rw [Real.log_pow]
            push_cast
            ring
      have hlog3' : Real.log ((q : ℝ) * Real.sqrt (t + u) * T) ^ 2 ≤ 9 * L ^ 2 := by
        have h0 : 0 ≤ Real.log ((q : ℝ) * Real.sqrt (t + u) * T) := Real.log_nonneg hqxT1
        calc _ ≤ (3 * L) ^ 2 := pow_le_pow_left₀ h0 hlog3 2
          _ = 9 * L ^ 2 := by ring
      have hlogqx : Real.log ((q : ℝ) * Real.sqrt (t + u)) ≤ 2 * L := by
        have h1 : (q : ℝ) * Real.sqrt (t + u) ≤ y ^ 2 := by
          calc (q : ℝ) * Real.sqrt (t + u) ≤ y * y := mul_le_mul hqy hx'y hx'0 hy0.le
            _ = y ^ 2 := (sq y).symm
        calc _ ≤ Real.log (y ^ 2) := Real.log_le_log (by positivity) h1
          _ = 2 * L := by
            rw [Real.log_pow]
            push_cast
            ring
      have hTeq : T = y * (P * L ^ 3) / u := by
        rw [hTdef, hpow3]
        ring
      have hterm1 : Real.sqrt (t + u) / T * Real.log ((q : ℝ) * Real.sqrt (t + u) * T) ^ 2 ≤
          18 * u / (Real.sqrt y * P) := by
        have h1 : Real.sqrt (t + u) / T ≤ 2 * u / (Real.sqrt y * P * L ^ 3) := by
          rw [hTeq, div_div_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
          calc Real.sqrt (t + u) * u * (Real.sqrt y * P * L ^ 3)
              ≤ (2 * Real.sqrt y) * u * (Real.sqrt y * P * L ^ 3) := by gcongr
            _ = 2 * u * (y * (P * L ^ 3)) := by
              linear_combination (2 * u * P * L ^ 3) * hsyy
        calc Real.sqrt (t + u) / T * Real.log ((q : ℝ) * Real.sqrt (t + u) * T) ^ 2
            ≤ 2 * u / (Real.sqrt y * P * L ^ 3) * (9 * L ^ 2) :=
              mul_le_mul h1 hlog3' (sq_nonneg _) (by positivity)
          _ = 18 * u / (Real.sqrt y * P) / L := by
              field_simp
              ring
          _ ≤ 18 * u / (Real.sqrt y * P) := div_le_self (by positivity) hL1
      have hterm2 : D * Real.log ((q : ℝ) * Real.sqrt (t + u)) ≤ u / (Real.sqrt y * P) := by
        rw [le_div_iff₀ (by positivity)]
        have h1 : 2 * D * L ^ (2 * B + 1) * y ^ (1 / 2 : ℝ) ≤ y ^ (71 / 120 : ℝ) := by
          calc 2 * D * L ^ (2 * B + 1) * y ^ (1 / 2 : ℝ)
              ≤ y ^ (11 / 120 : ℝ) * y ^ (1 / 2 : ℝ) :=
                mul_le_mul_of_nonneg_right hE3 (by positivity)
            _ = y ^ (71 / 120 : ℝ) := by
              rw [← Real.rpow_add hy0]
              norm_num
        rw [hpow1, ← hsy] at h1
        calc D * Real.log ((q : ℝ) * Real.sqrt (t + u)) * (Real.sqrt y * P)
            ≤ D * (2 * L) * (Real.sqrt y * P) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlogqx hD) (by positivity)
          _ = 2 * D * (P * L) * Real.sqrt y := by ring
          _ ≤ y ^ (71 / 120 : ℝ) := h1
          _ ≤ u := hu.le
      have hpos : 0 ≤ u / (Real.sqrt y * P) := by positivity
      calc D * (Real.sqrt (t + u) / T * Real.log ((q : ℝ) * Real.sqrt (t + u) * T) ^ 2 +
            Real.log ((q : ℝ) * Real.sqrt (t + u)))
          = D * (Real.sqrt (t + u) / T * Real.log ((q : ℝ) * Real.sqrt (t + u) * T) ^ 2) +
            D * Real.log ((q : ℝ) * Real.sqrt (t + u)) := by ring
        _ ≤ D * (18 * u / (Real.sqrt y * P)) + u / (Real.sqrt y * P) :=
          add_le_add (mul_le_mul_of_nonneg_left hterm1 hD) hterm2
        _ = (18 * D + 1) * (u / (Real.sqrt y * P)) := by ring
        _ ≤ R * (u / (Real.sqrt y * P)) := by
          apply mul_le_mul_of_nonneg_right _ hpos
          rw [hRdef]
          linarith
        _ = R * u / (Real.sqrt y * P) := by ring
    -- assemble
    have hE := energy_le_zero_moment_and_remainder hy0 hu0.le huy hK (coeff χ) Z (mult χ)
      hZmem hunit happrox
    have hscale : 2 * y * (R * u / (Real.sqrt y * P)) ^ 2 =
        2 * R ^ 2 * u ^ 2 / L ^ (4 * B) := by
      rw [hpow4, div_pow, mul_pow, mul_pow, Real.sq_sqrt hy0.le]
      field_simp
    calc dyadicSquareEnergy y u (coeff χ) ≤ _ := hE
      _ = 2 * y * (R * u / (Real.sqrt y * P)) ^ 2 + 256 * u ^ 2 *
          (K * (1 + Real.log (⌈2 * T⌉₊ + 1 : ℝ)) *
            ∑ ρ ∈ Z, (mult χ ρ : ℝ) * (2 * y) ^ (ρ.re - 1)) := by ring
      _ ≤ 2 * R ^ 2 * u ^ 2 / L ^ (4 * B) + 256 * u ^ 2 * (M / L ^ (4 * B)) := by
          rw [hscale]
          exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hmassK (by positivity))
      _ = (2 * R ^ 2 + 256 * M) * u ^ 2 / L ^ (4 * B) := by ring
  obtain ⟨y0, hy0⟩ := eventually_atTop.mp main
  exact ⟨2 * R ^ 2 + 256 * M, y0, by positivity, hy0⟩


/-- P0088 page 5 hypothesis A2.2 and page 15: the statement of
leaf_block_square_vonMangoldt_primitive_energy, derived from the four leaves
through the cutoff transfer of VonMangoldtWindow870. CONDITIONAL ON
leaf_P10_explicit_formula_difference, leaf_P10_unit_height_count,
leaf_P10_zero_free_log_power and leaf_P10_huxley_density. -/
theorem vonMangoldt_primitive_energy_of_leaves (B ε : ℝ)
    (hB : 0 < B) (hε : 0 < ε) (hε' : ε ≤ 7 / 18) :
    ∃ C X0 : ℝ, 0 < C ∧ ∀ X : ℝ, X0 ≤ X →
      ∀ W : ℝ, windowY X ε ^ (5 / 8 : ℝ) ≤ W →
        W ≤ windowY X ε * (Real.log X ^ B) ^ (-4 : ℤ) →
      ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ Real.log X ^ B →
      ∀ χ : DirichletCharacter ℂ q, χ.IsPrimitive →
      ∀ u : ℝ, windowY X ε ^ (3 / 5 : ℝ) ≤ u → u ≤ 3 * W →
        additiveSquareEnergy (windowY X ε) u
          (squareCharacterCoefficient χ
            (fun m => ((ArithmeticFunction.vonMangoldt m : ℝ) : ℂ)) (fun _ => 1)) ≤
          C * u ^ 2 * (Real.log X ^ B) ^ (-4 : ℤ) * Real.log X ^ 2 :=
  block_square_vonMangoldt_primitive_energy_of_liu_zhan B ε hB hε hε'
    (short_dyadic_mean_of_leaves B hB)

end LeanLab.KumchevLiu2007.BlockSplit628.P10
