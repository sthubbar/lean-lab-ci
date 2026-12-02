/-
Pointwise bounds for display 53 with small positive saving exponents.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.KumchevLiu2007.Decomp506a
import LeanLab.KumchevLiu2007.Decomp506bBase
import LeanLab.KumchevLiu2007.SPLIT_block_inner_model_tail
import Mathlib.NumberTheory.Harmonic.Bounds

namespace LeanLab.KumchevLiu2007.Task768

open Real Filter Finset Task556a
open scoped BigOperators Topology
attribute [local instance] Classical.propDecidable

/-- P0088 page 2 display 7 and page 13 display 46. Uniformly in n
the truncated singular series grows more slowly than any fixed positive
power of its cutoff. -/
theorem series2_subpower {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ P : ℝ in atTop, ∀ n : ℕ, ‖series2 n P‖ ≤ C * P ^ δ := by
  let d := δ / 2
  have hd : 0 < d := half_pos hδ
  obtain ⟨K, hK, hk⟩ := Task506aTask342b.localMajorant_power_bound d hd
  refine ⟨2 * K, by positivity, ?_⟩
  have hlog := (isLittleO_log_rpow_rpow_atTop 1 hd).bound one_pos
  filter_upwards [hlog, eventually_ge_atTop (1 : ℝ)] with P hl hP
  have hP0 := zero_lt_one.trans_le hP
  have hl' : Real.log P ≤ P ^ d := by
    simpa only [Real.rpow_one, one_mul, Real.norm_of_nonneg (Real.log_nonneg hP),
      Real.norm_of_nonneg (Real.rpow_nonneg hP0.le _)] using hl
  have h1 := Real.one_le_rpow hP hd.le
  intro n
  have hs := harmonic_floor_le_one_add_log P hP
  simp only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast] at hs
  calc
    ‖series2 n P‖ ≤ ∑ q ∈ Icc 1 ⌊P⌋₊, ‖U1534.A2 n q‖ := norm_sum_le _ _
    _ ≤ ∑ q ∈ Icc 1 ⌊P⌋₊, (K * P ^ d) * (q : ℝ)⁻¹ := by
      apply sum_le_sum
      intro q hq
      have hq' := mem_Icc.mp hq
      have hq0 : 0 < q := hq'.1
      have hqP : (q : ℝ) ≤ P := (Nat.cast_le.mpr hq'.2).trans (Nat.floor_le hP0.le)
      have hb := Task506aTask292a.coefficient_product_bound n q hq0
      rw [div_eq_mul_inv] at hb
      apply hb.trans
      gcongr
      exact (hk q hq0).trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (by positivity) hqP hd.le) hK.le)
    _ = (K * P ^ d) * ∑ q ∈ Icc 1 ⌊P⌋₊, (q : ℝ)⁻¹ := (mul_sum _ _ _).symm
    _ ≤ (K * P ^ d) * (2 * P ^ d) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact hs.trans (by linarith)
    _ = (2 * K) * P ^ δ := by
      rw [show δ = d + d by dsimp [d]; ring, Real.rpow_add hP0]
      ring

/-- P0088 page 2 display 5. For fixed represented n, projection to the
square root is injective on every subset of the representation window. -/
theorem window_card_le_roots {X Y : ℝ} {n : ℕ} (s : Finset (ℕ × ℕ)) (T : Finset ℕ)
    (hs : s ⊆ windowPairs X Y n) (hT : ∀ v ∈ s, v.2 ∈ T) : s.card ≤ T.card := by
  apply Finset.card_le_card_of_injOn Prod.snd (fun _ hv => hT _ hv)
  rintro ⟨a,b⟩ hab ⟨a',b'⟩ hab' hb
  change b = b' at hb
  subst b'
  obtain ⟨_, _, _, _, _, h⟩ := Finset.mem_filter.mp (hs hab)
  obtain ⟨_, _, _, _, _, h'⟩ := Finset.mem_filter.mp (hs hab')
  exact Prod.ext (Nat.add_right_cancel (h.trans h'.symm)) rfl

/-- P0088 page 8 display 34 and page 16 display 57. The prime roots
contribute at most the prime count up to square root Y. Every other
rough root has a least prime factor in I3 and contributes to the count
of multiples of that prime. -/
theorem rough_count_sieve_upper (X B ε : ℝ) (n : ℕ)
    (hY : 4 < Real.sqrt (windowY X ε)) :
    let Y := windowY X ε
    let T := Real.sqrt Y
    (roughCount X Y (Real.log X ^ B) n : ℝ) ≤
      Nat.primeCounting ⌊T⌋₊ + T * ∑ p ∈ Task506b.primeWindow X B ε, (1 : ℝ) / p := by
  let Y := windowY X ε
  let T := Real.sqrt Y
  let I := Task506b.primeWindow X B ε
  let M := fun p : ℕ => (Finset.Ioc 0 ⌊T⌋₊).filter (fun k : ℕ => p ∣ k)
  have hT : 0 ≤ T := Real.sqrt_nonneg _
  have hYpos : 0 < Y := Real.sqrt_pos.mp (by linarith : 0 < Real.sqrt (windowY X ε))
  have hq : (Y ^ (1 / 4 : ℝ)) ^ (2 : ℕ) = T := by
    change (Y ^ (1 / 4 : ℝ)) ^ 2 = Real.sqrt Y
    rw [← Real.rpow_mul_natCast hYpos.le, Real.sqrt_eq_rpow]
    norm_num
  have hc : roughCount X Y (Real.log X ^ B) n ≤
      (Nat.primesLE ⌊T⌋₊ ∪ I.biUnion M).card := by
    apply window_card_le_roots _ _ (Finset.filter_subset _ _)
    intro v hv
    obtain ⟨hw, _, hrough⟩ := Finset.mem_filter.mp hv
    obtain ⟨_, _, _, hlo, hhi, _⟩ := Finset.mem_filter.mp hw
    have hm1 : 1 < v.2 := by exact_mod_cast (show (1 : ℝ) < v.2 by linarith)
    have hmf : v.2 ≤ ⌊T⌋₊ := Nat.le_floor hhi.le
    apply Finset.mem_union.mpr
    by_cases hp : v.2.Prime
    · exact Or.inl (Nat.mem_primesLE.mpr ⟨hmf,hp⟩)
    · let p := v.2.minFac
      have hprime := Nat.minFac_prime (by omega : v.2 ≠ 1)
      have hp2 : (p : ℝ)^2 ≤ v.2 := by exact_mod_cast Nat.minFac_sq_le_self (by omega) hp
      have hpu : (p : ℝ) < Y ^ (1 / 4 : ℝ) :=
        (sq_lt_sq₀ (by positivity) (Real.rpow_nonneg hYpos.le _)).mp
          (hq.symm ▸ hp2.trans_lt hhi)
      have hpI : p ∈ I := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr
        (Nat.lt_succ_of_le (Nat.le_floor hpu.le)), hprime,
        hrough p hprime (Nat.minFac_dvd _), hpu⟩
      exact Or.inr (Finset.mem_biUnion.mpr ⟨p, hpI, Finset.mem_filter.mpr
        ⟨Finset.mem_Ioc.mpr ⟨by omega, hmf⟩, Nat.minFac_dvd _⟩⟩)
  have hu := hc.trans (Finset.card_union_le _ _)
  have hcard := hu.trans (Nat.add_le_add_left (Finset.card_biUnion_le) _)
  rw [Nat.primesLE_card_eq_primeCounting] at hcard
  refine ((Nat.cast_le (α := ℝ)).mpr hcard).trans ?_
  push_cast
  gcongr
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro p hp
  dsimp [M]
  rw [Nat.Ioc_filter_dvd_card_eq_div, one_div, ← div_eq_mul_inv]
  exact Nat.cast_div_le.trans (div_le_div_of_nonneg_right (Nat.floor_le hT) (by positivity))

/-- P0088 pages 2 and 15, displays 5 and 52. The absolute singular integral
is bounded by four times square root Y divided by log two and log z0.
This bound is uniform in the represented integer. -/
theorem singInt_sieve_upper (X Y P : ℝ) (n : ℕ) (hY : 0 < Y)
    (hT : 1 ≤ Real.sqrt Y) (hP : 2 ≤ P)
    (hz : Real.exp 1 ≤ Y ^ (1 / 4 : ℝ) * P ^ (-2 : ℤ)) :
    |singInt X Y P n| ≤ (4 / Real.log 2) * Real.sqrt Y /
      Real.log (Y ^ (1 / 4 : ℝ) * P ^ (-2 : ℤ)) := by
  let z := Y ^ (1 / 4 : ℝ) * P ^ (-2 : ℤ)
  let T := Real.sqrt Y
  have hP0 : 0 < P := by linarith
  have hT0 : 0 ≤ T := Real.sqrt_nonneg _
  have hlog : 0 < Real.log z := Real.log_pos ((Real.one_lt_exp_iff.mpr one_pos).trans_le hz)
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hz0 : 0 < z := (Real.exp_pos 1).trans_le hz
  have hzsq : z ^ 2 ≤ T / 2 := by
    have hz' : z ≤ Y ^ (1 / 4 : ℝ) / 2 := by
      dsimp [z]
      rw [zpow_neg, zpow_ofNat, ← div_eq_mul_inv]
      exact div_le_div_of_nonneg_left (Real.rpow_nonneg hY.le _) (by norm_num)
        (by nlinarith [sq_nonneg (P-1)])
    have hq : (Y ^ (1 / 4 : ℝ)) ^ 2 = T := by
      dsimp [T]; rw [← Real.rpow_mul_natCast hY.le, Real.sqrt_eq_rpow]; norm_num
    have hs : z^2 ≤ (Y ^ (1 / 4 : ℝ) / 2)^2 := by gcongr
    rw [div_pow, hq] at hs
    linarith
  let s := windowPairs X Y n
  have hcard : (s.card : ℝ) ≤ 2 * T := by
    have hc := window_card_le_roots (X := X) (Y := Y) (n := n) s
      (Finset.range (⌊T⌋₊+1)) (fun _ h => h) (by
        intro v hv
        exact (Finset.mem_product.mp (Finset.mem_filter.mp hv).1).2)
    rw [Finset.card_range] at hc
    have hcast : (s.card : ℝ) ≤ (⌊T⌋₊ : ℝ) + 1 := by exact_mod_cast hc
    linarith [Nat.floor_le hT0]
  have hW : 0 ≤ (1 / Real.log 2) * (2 / Real.log z) := by positivity
  change |∑ v ∈ s, (1 / Real.log (v.1 : ℝ)) * f2Weight z v.2| ≤ _
  rw [← Real.norm_eq_abs]
  calc
    _ ≤ ∑ _v ∈ s, (1 / Real.log 2) * (2 / Real.log z) := by
      apply norm_sum_le_of_le
      intro v hv
      have hvlo : T/2 ≤ (v.2 : ℝ) := (Finset.mem_filter.mp hv).2.2.2.1
      have hvz := Real.le_sqrt_of_sq_le (hzsq.trans hvlo)
      have hv0 := Real.sqrt_pos.mp (hz0.trans_le hvz)
      have hzu : z ≤ (v.2 : ℝ) := by
        have hz1 : 1 ≤ z := (Real.one_lt_exp_iff.mpr one_pos).le.trans hz
        have hs := (Real.le_sqrt hz0.le hv0.le).mp hvz
        nlinarith [sq_nonneg (z-1)]
      have hlogu := Real.log_le_log hz0 hzu
      have hf : ‖f2Weight z v.2‖ ≤ 2 / Real.log z := by
        rw [Real.norm_of_nonneg (BlockSplit628.f2Weight_nonneg _ _ hz hvz)]
        unfold f2Weight
        have h := BlockSplit628.f2_integral_le z (v.2 : ℝ) hz hvz
        have hu := one_div_le_one_div_of_le hlog hlogu
        exact (add_le_add hu h).trans_eq (by ring)
      have hfirst : ‖1 / Real.log (v.1 : ℝ)‖ ≤ 1 / Real.log 2 := by
        by_cases hm : 2 ≤ v.1
        · have hl := Real.log_le_log (by norm_num : (0:ℝ)<2) (show (2:ℝ) ≤ v.1 by exact_mod_cast hm)
          rw [Real.norm_of_nonneg (one_div_nonneg.mpr (hl2.le.trans hl))]
          exact one_div_le_one_div_of_le hl2 hl
        · have hsmall : v.1 = 0 ∨ v.1 = 1 := by omega
          rcases hsmall with he | he <;> simp [he, hl2.le]
      rw [norm_mul]
      exact mul_le_mul hfirst hf (norm_nonneg _) (by positivity)
    _ = (s.card : ℝ) * ((1 / Real.log 2) * (2 / Real.log z)) := by simp
    _ ≤ (2 * T) * ((1 / Real.log 2) * (2 / Real.log z)) :=
      mul_le_mul_of_nonneg_right hcard hW
    _ = _ := by change _ = 4 / Real.log 2 * T / Real.log z; ring

/-- P0088 pages 15 to 17, displays 52 to 57. The rough count times log X
is at most a constant times square root Y times one plus log log X. The
absolute singular integral times log X is at most a constant times square
root Y. Both estimates hold pointwise on the full representation window. -/
theorem pointwise_component_bounds {B ε : ℝ} (hB : 0 < B) (hε : 0 < ε) :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ X : ℝ in atTop, ∀ n : ℕ,
      let Y := windowY X ε
      let L := Real.log X
      let P := L ^ B
      (roughCount X Y P n : ℝ) * L ≤ D * Real.sqrt Y * (1 + Real.log L) ∧
        |singInt X Y P n| * L ≤ D * Real.sqrt Y := by
  let θ := 7 / 24 + ε / 4
  have hθ : 0 < θ := by dsimp [θ]; linarith
  let K := 32 * (2 * B + 18)
  let D := 4 * (Real.log 4 + 1) + K + 128 / Real.log 2
  have hK : 0 < K := by dsimp [K]; positivity
  have hl4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hD : 0 < D := by dsimp [D]; positivity
  refine ⟨D, hD, ?_⟩
  have ht := tendsto_rpow_atTop hθ
  have hp := (tendsto_rpow_atTop hB).comp Real.tendsto_log_atTop
  filter_upwards [Task506b.prime_reciprocal_bound B ε hB hε,
    Task506b.prime_window_parameters B ε hB hε,
    ht.eventually (Chebyshev.eventually_primeCounting_le one_pos),
    ht.eventually (eventually_gt_atTop 4), hp.eventually (eventually_ge_atTop 2),
    eventually_gt_atTop (1 : ℝ)] with X hrec hparams hπ hT hP hX
  let Y := windowY X ε
  let L := Real.log X
  let T := Real.sqrt Y
  let z := Task506b.z0 X B ε
  have hX0 := zero_lt_one.trans hX
  have hL : 0 < L := Real.log_pos hX
  have hY : 0 < Y := Real.rpow_pos_of_pos hX0 _
  have hT0 : 0 < T := Real.sqrt_pos.mpr hY
  have he : T = X ^ θ := by
    dsimp [T,Y,windowY,θ]
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hX0.le]
    congr 1
    ring
  change 4 < X ^ θ at hT
  rw [← he] at hT hπ
  have hlT : L / 4 ≤ Real.log T := by
    rw [he, Real.log_rpow hX0]
    dsimp [θ]
    nlinarith [mul_pos hε hL]
  have hlogT : 0 < Real.log T := Real.log_pos (by linarith)
  have hπ' : (Nat.primeCounting ⌊T⌋₊ : ℝ) * L ≤ 4 * (Real.log 4 + 1) * T := by
    have hπL := (le_div_iff₀ hlogT).mp hπ
    have hmono := mul_le_mul_of_nonneg_left hlT
      (Nat.cast_nonneg (α := ℝ) (Nat.primeCounting ⌊T⌋₊))
    nlinarith
  obtain ⟨_, hll, hf2, _, hflog, _⟩ := hparams
  change 2 ≤ ⌊z / 2⌋₊ at hf2
  have hf2' : (2 : ℝ) ≤ ⌊z / 2⌋₊ := by exact_mod_cast hf2
  have hz0 : 0 < z := by dsimp [z,Task506b.z0,Task506b.Y]; positivity
  have hfz := Nat.floor_le (by positivity : 0 ≤ z / 2)
  have hz4 : 4 ≤ z := by linarith
  have hez : Real.exp 1 ≤ z := by linarith [Real.exp_one_lt_d9]
  have hzlog : L/32 ≤ Real.log z :=
    hflog.trans (Real.log_le_log (by linarith : 0 < (⌊z / 2⌋₊ : ℝ)) (by linarith))
  have hlz : 0 < Real.log z := Real.log_pos (by linarith)
  have hrec' : (∑ p ∈ Task506b.primeWindow X B ε, (1 : ℝ)/p) * L ≤ K * Real.log L :=
    (le_div_iff₀ hL).mp hrec.2.2
  intro n
  have hr := rough_count_sieve_upper X B ε n hT
  have hi := singInt_sieve_upper X Y (L^B) n hY (by linarith : 1 ≤ T) hP hez
  change |singInt X Y (L^B) n| ≤ 4 / Real.log 2 * T / Real.log z at hi
  have hi' := (le_div_iff₀ hlz).mp hi
  have him := mul_le_mul_of_nonneg_left hzlog (abs_nonneg (singInt X Y (L^B) n))
  have hDen : 128 / Real.log 2 ≤ D := by dsimp [D]; linarith
  constructor
  · have hconst : 4 * (Real.log 4 + 1) ≤ D := by dsimp [D]; linarith [div_pos (by norm_num : (0:ℝ)<128) hl2]
    have hkD : K ≤ D := by dsimp [D]; linarith [div_pos (by norm_num : (0:ℝ)<128) hl2]
    calc
      _ ≤ ((Nat.primeCounting ⌊T⌋₊ : ℝ) +
            T * ∑ p ∈ Task506b.primeWindow X B ε, (1 : ℝ) / p) * L :=
          mul_le_mul_of_nonneg_right hr hL.le
      _ ≤ 4 * (Real.log 4 + 1) * T + T * (K * Real.log L) := by
        rw [add_mul, mul_assoc]; gcongr
      _ ≤ D * T + T * (D * Real.log L) := by
        have hlogL : 0 ≤ Real.log L := by change 1 ≤ Real.log L at hll; linarith
        gcongr
      _ = _ := by ring
  · change |singInt X Y (L ^ B) n| * L ≤ D * T
    apply le_trans _ (mul_le_mul_of_nonneg_right hDen hT0.le)
    nlinarith [show 128 / Real.log 2 * T = 32 * (4 / Real.log 2 * T) by ring]

/-- P0088 page 16 display 53, a derived small saving case. For every
fixed A strictly between zero and one, B positive and epsilon positive,
the display 53 error is at most its threshold for every integer n once
X is sufficiently large. This estimate uses the two separate sizes of
the terms. -/
theorem small_saving_pointwise {A B ε : ℝ} (_hA : 0 < A) (hA1 : A < 1)
    (hB : 0 < B) (hε : 0 < ε) :
    ∀ᶠ X : ℝ in atTop, ∀ n : ℕ, err53 X ε B n ≤
      Real.sqrt (windowY X ε) * Real.log X ^ (-A) := by
  let d := (1 - A) / 2
  have hd : 0 < d := half_pos (sub_pos.mpr hA1)
  obtain ⟨C, hC, hseries⟩ := series2_subpower (div_pos hd hB)
  obtain ⟨D, hD, hcomp⟩ := pointwise_component_bounds hB hε
  have ht := (tendsto_rpow_atTop hB).comp Real.tendsto_log_atTop
  have ht' := (tendsto_rpow_atTop hd).comp Real.tendsto_log_atTop
  have hlog := (isLittleO_log_rpow_rpow_atTop 1 hd).bound one_pos
  filter_upwards [ht.eventually hseries, hcomp, Real.tendsto_log_atTop.eventually hlog,
    ht'.eventually (eventually_ge_atTop (2 * D + C * D)),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop 1)] with X hs hc hlog hroom hL
  let L := Real.log X
  let Y := windowY X ε
  let T := Real.sqrt Y
  let P := L ^ B
  have hL0 : 0 < L := zero_lt_one.trans_le hL
  have hT : 0 ≤ T := Real.sqrt_nonneg _
  have hd1 : 1 ≤ L ^ d := Real.one_le_rpow hL hd.le
  change ‖Real.log L ^ (1 : ℝ)‖ ≤ 1 * ‖L ^ d‖ at hlog
  have hlogL : Real.log L ≤ L ^ d := by
    simpa only [Real.rpow_one, one_mul, Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg (show 1 ≤ L from hL)),
      abs_of_nonneg (Real.rpow_nonneg hL0.le _)] using hlog
  have hpow : P ^ (d/B) = L ^ d := by
    dsimp [P]; rw [← Real.rpow_mul hL0.le, show B * (d / B) = d by field_simp]
  intro n
  obtain ⟨hr, hi⟩ := hc n
  have hsn : ‖series2 n P‖ ≤ C * L ^ d := (hs n).trans_eq (by rw [← hpow]; rfl)
  have herr : err53 X ε B n ≤ (roughCount X Y P n : ℝ) +
      ‖series2 n P‖ * |singInt X Y P n| := by
    unfold err53
    simpa only [norm_mul, Complex.norm_natCast, Complex.norm_real, Real.norm_eq_abs] using
      (norm_sub_le (roughCount X Y P n : ℂ) (series2 n P * (singInt X Y P n : ℂ)))
  have hmax : err53 X ε B n * L ≤ T * L ^ (d + d) := calc
    _ ≤ ((roughCount X Y P n : ℝ) + ‖series2 n P‖ * |singInt X Y P n|) * L :=
      mul_le_mul_of_nonneg_right herr hL0.le
    _ ≤ D * T * (1 + Real.log L) + (C * L ^ d) * (D * T) := by
      rw [add_mul, mul_assoc]
      exact add_le_add hr (mul_le_mul hsn hi (mul_nonneg (abs_nonneg _) hL0.le) (by positivity))
    _ ≤ D * T * (2 * L ^ d) + (C * L ^ d) * (D * T) := by
      gcongr
      linarith
    _ = T * L ^ d * (2 * D + C * D) := by ring
    _ ≤ T * L ^ d * L ^ d := mul_le_mul_of_nonneg_left hroom (by positivity)
    _ = T * L ^ (d + d) := by rw [Real.rpow_add hL0]; ring
  apply (mul_le_mul_iff_left₀ hL0).mp
  apply hmax.trans_eq
  change T * L ^ (d + d) = T * L ^ (-A) * L
  rw [show d + d = -A + 1 by dsimp [d]; ring, Real.rpow_add hL0, Real.rpow_one]
  ring

/-- P0088 page 16 display 53, a derived case. The strict exceptional
set is empty for all interval lengths when the saving exponent is
strictly between zero and one. -/
theorem small_saving_zero_exceptions {A B ε : ℝ} (hA : 0 < A) (hA1 : A < 1)
    (hB : 0 < B) (hε : 0 < ε) :
    ∀ᶠ X : ℝ in atTop, ∀ H : ℝ, cntIoc (fun n => InH2 n ∧
      Real.sqrt (windowY X ε) * Real.log X ^ (-A) < err53 X ε B n) X H = 0 := by
  filter_upwards [small_saving_pointwise hA hA1 hB hε] with X hx
  intro H
  unfold cntIoc
  apply Finset.card_eq_zero.mpr
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro n hn
  simp only [Finset.mem_filter, Finset.mem_range] at hn
  exact (hx n).not_gt hn.2.2.2

end LeanLab.KumchevLiu2007.Task768

#print axioms LeanLab.KumchevLiu2007.Task768.series2_subpower

#print axioms LeanLab.KumchevLiu2007.Task768.window_card_le_roots

#print axioms LeanLab.KumchevLiu2007.Task768.rough_count_sieve_upper

#print axioms LeanLab.KumchevLiu2007.Task768.singInt_sieve_upper

#print axioms LeanLab.KumchevLiu2007.Task768.pointwise_component_bounds

#print axioms LeanLab.KumchevLiu2007.Task768.small_saving_pointwise

#print axioms LeanLab.KumchevLiu2007.Task768.small_saving_zero_exceptions
