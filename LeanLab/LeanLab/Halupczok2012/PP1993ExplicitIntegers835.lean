import LeanLab.Perelli1996.Character632
import LeanLab.PerelliPintz1992.InducedZeros
import LeanLab.Halupczok2012.Split398aMinor
import LeanLab.Halupczok2012.SPLIT_Split398aMajor_leaves
import LeanLab.Halupczok2012.MinorZeros804

/-!
Perelli and Pintz 1993 page 48 display 22 for nonprincipal characters
at integer endpoints. Source https://doi.org/10.1112/jlms/s2-47.1.41
AI wrote the Lean code. Goldbach is open.
-/

namespace LeanLab.Halupczok2012.PP1993ExplicitIntegers835

open Finset
open scoped Classical ArithmeticFunction.vonMangoldt
open LeanLab.Halupczok2012.Split398aMinor

set_option maxHeartbeats 1000000 in
/-- PP1993 page 48 display 22 in the primitive nonprincipal integer subcase.
CONDITIONAL ON Davenport's half-weight formula at an integer endpoint.
The endpoint and reciprocal zero corrections give the closed height cutoff. -/
theorem explicit_formula_primitive_int_of_half
    (hHalfFormula : ∃ D : ℝ, 0 ≤ D ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
      χ.IsPrimitive → χ ≠ 1 → ∀ T : ℝ, 2 ≤ T → ∀ Z : Finset ℂ,
      (∀ ρ : ℂ, ρ ∈ Z ↔ χ.LFunction ρ = 0 ∧
        0 < ρ.re ∧ ρ.re < 1 ∧ |ρ.im| ≤ T) →
      ∀ n : ℕ, 2 ≤ n →
      ‖((∑ m ∈ range n, (Λ m : ℂ) * χ m) +
          (1 / 2 : ℂ) * (Λ n : ℂ) * χ n) +
        (∑ ρ ∈ Z.filter (fun ρ => |ρ.im| < T),
          (analyticOrderNatAt χ.LFunction ρ : ℂ) * (n : ℂ) ^ ρ / ρ) -
        ∑ ρ ∈ Z.filter (fun ρ => |ρ.im| < 1),
          (analyticOrderNatAt χ.LFunction ρ : ℂ) / ρ‖ ≤
        D * ((n : ℝ) / T * Real.log ((q : ℝ) * n * T) ^ 2 + Real.log q + Real.log n)) :
    ∃ C : ℝ, 0 < C ∧ ∀ (Y : ℝ) (q : ℕ) [NeZero q]
      (χ : DirichletCharacter ℂ q) (n : ℕ),
      χ.IsPrimitive → χ ≠ 1 → 2 ≤ Y → (q : ℝ) ≤ Y → 4 ≤ n → (n : ℝ) ≤ 2 * Y →
      (∀ ρ : ℂ, χ.LFunction ρ = 0 → 0 < ρ.re → ρ.re < 1 → 1 / Real.log Y ≤ ‖ρ‖) →
      ‖(∑ k ∈ kRange 0 n, (Λ k : ℂ) * χ k) - deltaChi χ * n +
        ∑ᶠ ρ ∈ zeroSet χ 0 Y, (analyticOrderNatAt χ.LFunction ρ : ℂ) * (n : ℂ) ^ ρ / ρ‖ ≤
        C * Real.log Y ^ 2 := by
  obtain ⟨D, hD, hDavenport⟩ := hHalfFormula
  obtain ⟨K, hK, hCount⟩ := Task804MinorZeros.full_strip_unit_count
  refine ⟨38 * D + 30 * K + 3, by positivity, ?_⟩
  intro Y q inst χ n hprim hχ hY hqY hn hnY haway
  let L := Real.log Y
  have hYp : 0 < Y := by linarith
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast NeZero.pos q
  have hqp : (0 : ℝ) < q := by linarith
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hnp : (0 : ℝ) < n := by linarith
  have hlog2 : Real.log 2 ≤ L := Real.log_le_log (by norm_num) hY
  have hL : 1 / 2 ≤ L := by linarith [Real.log_two_gt_d9]
  have hLp : 0 < L := by linarith
  have hLsq : L ≤ 2 * L ^ 2 := by nlinarith [mul_nonneg hLp.le (show 0 ≤ 2 * L - 1 by linarith)]
  have hlq := Real.log_le_log hqp hqY
  have hln := Real.log_le_log hnp hnY
  rw [Real.log_mul two_ne_zero hYp.ne'] at hln
  have hln' : Real.log (n : ℝ) ≤ 2 * L := by dsimp [L] at *; linarith
  have hlf : Real.log ((q : ℝ) * n * Y) ≤ 4 * L := by
    rw [Real.log_mul (mul_ne_zero hqp.ne' hnp.ne') hYp.ne',
      Real.log_mul hqp.ne' hnp.ne']
    dsimp [L] at *
    linarith
  have hf : (zeroSet χ 0 Y).Finite :=
    (LeanLab.HelfgottMajor.ZeroCount1623.stripZeros_finite χ Y).subset
      (fun ρ h => ⟨h.1, h.2.2⟩)
  let Z := hf.toFinset
  have hZ (ρ : ℂ) : ρ ∈ Z ↔
      χ.LFunction ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧ |ρ.im| ≤ Y := by
    rw [hf.mem_toFinset]
    exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, h.2.1.le, h.2⟩⟩
  let mult (ρ : ℂ) : ℕ := analyticOrderNatAt χ.LFunction ρ
  let z (ρ : ℂ) : ℂ := (mult ρ : ℂ) * (n : ℂ) ^ ρ / ρ
  let low := Z.filter (fun ρ => |ρ.im| < 1)
  let inside := Z.filter (fun ρ => |ρ.im| < Y)
  let rim := Z.filter (fun ρ => ¬ |ρ.im| < Y)
  let u := (Λ n : ℂ) * χ n
  let S₀ : ℂ := ∑ k ∈ range n, (Λ k : ℂ) * χ k
  let A := S₀ + (1 / 2 : ℂ) * u + (∑ ρ ∈ inside, z ρ) -
    ∑ ρ ∈ low, (mult ρ : ℂ) / ρ
  have hDav := hDavenport q χ hprim hχ Y hY Z hZ n (by omega)
  have hhalfMul : (1 / 2 : ℂ) * (Λ n : ℂ) * χ n = (1 / 2 : ℂ) * u := by
    dsimp [u]
    ring
  rw [hhalfMul] at hDav
  change ‖A‖ ≤ D * ((n : ℝ) / Y * Real.log ((q : ℝ) * n * Y) ^ 2 +
    Real.log q + Real.log n) at hDav
  have hA : ‖A‖ ≤ 38 * D * L ^ 2 := by
    have hLp' : 0 ≤ Real.log ((q : ℝ) * n * Y) :=
      Real.log_nonneg (by nlinarith [mul_le_mul hq1 hn1 (by norm_num : (0 : ℝ) ≤ 1) hqp.le,
        mul_le_mul_of_nonneg_right (show 1 ≤ (q : ℝ) * n by nlinarith) hYp.le])
    have hf' := pow_le_pow_left₀ hLp' hlf 2
    have hdiv : (n : ℝ) / Y ≤ 2 := (div_le_iff₀ hYp).mpr hnY
    have hm := mul_le_mul hdiv hf' (sq_nonneg _) (by norm_num : (0 : ℝ) ≤ 2)
    have hb : (n : ℝ) / Y * Real.log ((q : ℝ) * n * Y) ^ 2 +
        Real.log q + Real.log n ≤ 38 * L ^ 2 := by
      dsimp [L] at *
      nlinarith only [hm, hlq, hln', hLsq]
    exact hDav.trans ((mul_le_mul_of_nonneg_left hb hD).trans_eq (by ring))
  have hcount (s : Finset ℂ) (hs : s ⊆ Z) (t : ℝ)
      (hts : ∀ ρ ∈ s, |ρ.im - t| ≤ 1 / 2) : ∑ ρ ∈ s, (mult ρ : ℝ) ≤ 3 * K * L := by
    let N := Real.exp 1 * Y
    have hNY : Y ≤ N := by dsimp [N]; exact le_mul_of_one_le_left hYp.le (Real.one_le_exp (by norm_num))
    have hNe : Real.exp 1 ≤ N := by dsimp [N]; exact le_mul_of_one_le_right (by positivity) (by linarith)
    have h := hCount N Y q hNe hNY (hqY.trans hNY) χ t s (fun ρ hρ =>
      ⟨((hZ ρ).mp (hs hρ)).1, ((hZ ρ).mp (hs hρ)).2.1,
        ((hZ ρ).mp (hs hρ)).2.2.1, ((hZ ρ).mp (hs hρ)).2.2.2, hts ρ hρ⟩)
    have hlogN : Real.log N ≤ 3 * L := by
      dsimp [N]
      rw [Real.log_mul (Real.exp_ne_zero _) hYp.ne', Real.log_exp]
      dsimp [L] at *
      linarith
    exact h.trans ((mul_le_mul_of_nonneg_left hlogN hK.le).trans_eq (by ring))
  have hLowCount : ∑ ρ ∈ low, (mult ρ : ℝ) ≤ 6 * K * L := by
    rw [← sum_filter_add_sum_filter_not low (fun ρ : ℂ => 0 ≤ ρ.im)]
    have hplus := hcount (low.filter (fun ρ => 0 ≤ ρ.im))
      ((filter_subset _ _).trans (filter_subset _ _)) (1 / 2) (by
        intro ρ hρ
        obtain ⟨hm, hp⟩ := mem_filter.mp hρ
        have ht := abs_lt.mp (mem_filter.mp hm).2
        exact abs_le.mpr ⟨by linarith, by linarith⟩)
    have hminus := hcount (low.filter (fun ρ => ¬ 0 ≤ ρ.im))
      ((filter_subset _ _).trans (filter_subset _ _)) (-1 / 2) (by
        intro ρ hρ
        obtain ⟨hm, hp⟩ := mem_filter.mp hρ
        have ht := abs_lt.mp (mem_filter.mp hm).2
        have hp' := lt_of_not_ge hp
        exact abs_le.mpr ⟨by linarith, by linarith⟩)
    linarith
  have hLow : ‖∑ ρ ∈ low, (mult ρ : ℂ) / ρ‖ ≤ 6 * K * L ^ 2 := by
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ ρ ∈ low, (mult ρ : ℝ) * L := by
        refine sum_le_sum fun ρ hρ => ?_
        obtain ⟨hz, hβ, hβ', _⟩ := (hZ ρ).mp (mem_filter.mp hρ).1
        have hρp : 0 < ‖ρ‖ := (one_div_pos.mpr hLp).trans_le (haway ρ hz hβ hβ')
        rw [norm_div, Complex.norm_natCast, div_le_iff₀ hρp]
        have hh := (div_le_iff₀ hLp).mp (haway ρ hz hβ hβ')
        nlinarith [mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg (α := ℝ) (mult ρ))]
      _ ≤ (6 * K * L) * L := by
        rw [← sum_mul]
        exact mul_le_mul_of_nonneg_right hLowCount hLp.le
      _ = _ := by ring
  have hRim : ‖∑ ρ ∈ rim, z ρ‖ ≤ 24 * K * L ^ 2 := by
    have he (ρ : ℂ) (hρ : ρ ∈ rim) : |ρ.im| = Y :=
      le_antisymm ((hZ ρ).mp (mem_filter.mp hρ).1).2.2.2 (le_of_not_gt (mem_filter.mp hρ).2)
    have hterm (ρ : ℂ) (hρ : ρ ∈ rim) : ‖z ρ‖ ≤ 2 * (mult ρ : ℝ) := by
      have hnorm : Y ≤ ‖ρ‖ := (he ρ hρ).symm ▸ Complex.abs_im_le_norm ρ
      have hp : ‖(n : ℂ) ^ ρ‖ ≤ (n : ℝ) := by
        rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hnp]
        exact (Real.rpow_le_rpow_of_exponent_le hn1
          ((hZ ρ).mp (mem_filter.mp hρ).1).2.2.1.le).trans_eq (Real.rpow_one _)
      dsimp only [z]
      rw [norm_div, norm_mul, Complex.norm_natCast, div_le_iff₀ (hYp.trans_le hnorm)]
      exact mul_le_mul_of_nonneg_left (show ‖(n : ℂ) ^ ρ‖ ≤ 2 * ‖ρ‖ by linarith)
        (Nat.cast_nonneg _)
        |>.trans_eq (by ring)
    have hm : ∑ ρ ∈ rim, (mult ρ : ℝ) ≤ 6 * K * L := by
      rw [← sum_filter_add_sum_filter_not rim (fun ρ : ℂ => 0 ≤ ρ.im)]
      have h1 := hcount (rim.filter (fun ρ => 0 ≤ ρ.im))
        ((filter_subset _ _).trans (filter_subset _ _)) Y (by
          intro ρ hρ
          obtain ⟨hm, hp⟩ := mem_filter.mp hρ
          have hr := he ρ hm
          rw [abs_of_nonneg hp] at hr
          simp [hr])
      have h2 := hcount (rim.filter (fun ρ => ¬ 0 ≤ ρ.im))
        ((filter_subset _ _).trans (filter_subset _ _)) (-Y) (by
          intro ρ hρ
          obtain ⟨hm, hp⟩ := mem_filter.mp hρ
          have hr := he ρ hm
          rw [abs_of_neg (lt_of_not_ge hp)] at hr
          have hi : ρ.im = -Y := by linarith
          simp [hi])
      linarith
    calc
      _ ≤ ∑ ρ ∈ rim, ‖z ρ‖ := norm_sum_le _ _
      _ ≤ 2 * (∑ ρ ∈ rim, (mult ρ : ℝ)) := by rw [mul_sum]; exact sum_le_sum hterm
      _ ≤ 24 * K * L ^ 2 := by
        have hh := mul_le_mul_of_nonneg_left hm (show 0 ≤ (2 : ℝ) by norm_num)
        nlinarith [mul_le_mul_of_nonneg_left hLsq hK.le]
  have hHalf : ‖(1 / 2 : ℂ) * u‖ ≤ 2 * L ^ 2 := by
    rw [norm_mul, show ‖(1 / 2 : ℂ)‖ = 1 / 2 by norm_num [norm_div]]
    have hu : ‖u‖ ≤ Real.log (n : ℝ) := by
      dsimp [u]
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
      exact (mul_le_of_le_one_right ArithmeticFunction.vonMangoldt_nonneg
        (DirichletCharacter.norm_le_one χ _)).trans ArithmeticFunction.vonMangoldt_le_log
    nlinarith only [hu, hln', hLsq]
  have hs : (∑ k ∈ kRange 0 n, (Λ k : ℂ) * χ k) = S₀ + u := by
    rw [Split398aMajorLeaves.kRange_eq_floor_Ioc (by norm_num) (by positivity),
      Nat.floor_zero, zero_add, Nat.floor_natCast]
    have hh : Ioc 0 n = (range (n + 1)).erase 0 := by
      ext k
      simp only [mem_Ioc, mem_erase, mem_range]
      omega
    rw [hh]
    have hs := sum_erase_add (a := 0) (range (n + 1)) (fun k : ℕ => (Λ k : ℂ) * χ k) (by simp)
    have hz0 : (Λ (0 : ℕ) : ℂ) * χ ((0 : ℕ) : ZMod q) = 0 := by simp
    rw [hz0, add_zero] at hs
    rw [hs, sum_range_succ]
  have hZsum : ∑ᶠ ρ ∈ zeroSet χ 0 Y, z ρ =
      (∑ ρ ∈ inside, z ρ) + ∑ ρ ∈ rim, z ρ := by
    rw [finsum_mem_eq_finite_toFinset_sum _ hf, ← sum_filter_add_sum_filter_not Z (fun ρ => |ρ.im| < Y)]
  rw [hs]
  have hδ : deltaChi χ = 0 := ite_eq_right hχ
  rw [hδ, zero_mul, sub_zero]
  change ‖S₀ + u + ∑ᶠ ρ ∈ zeroSet χ 0 Y, z ρ‖ ≤ _
  rw [hZsum]
  have ha : S₀ + u + ((∑ ρ ∈ inside, z ρ) + ∑ ρ ∈ rim, z ρ) =
      A + (1 / 2 : ℂ) * u + (∑ ρ ∈ low, (mult ρ : ℂ) / ρ) + ∑ ρ ∈ rim, z ρ := by
    unfold A
    ring
  rw [ha]
  calc
    _ ≤ ‖A‖ + ‖(1 / 2 : ℂ) * u‖ + ‖∑ ρ ∈ low, (mult ρ : ℂ) / ρ‖ + ‖∑ ρ ∈ rim, z ρ‖ :=
      (norm_add_le _ _).trans
        (add_le_add ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)) le_rfl)
    _ ≤ _ := by
      dsimp [L] at *
      nlinarith [sq_nonneg (Real.log Y)]

/-- PP1993 page 48 display 22 for every nonprincipal character at an
integer endpoint. The inducing character has the same nontrivial zeros
with the same multiplicities. The omitted prime powers cost a logarithmic
square error. CONDITIONAL ON the primitive integer endpoint formula. -/
theorem explicit_formula_nonprincipal_int_of_primitive
    (hPrimitive : ∃ C : ℝ, 0 < C ∧ ∀ (Y : ℝ) (q : ℕ) [NeZero q]
      (χ : DirichletCharacter ℂ q) (n : ℕ),
      χ.IsPrimitive → χ ≠ 1 → 2 ≤ Y → (q : ℝ) ≤ Y → 4 ≤ n → (n : ℝ) ≤ 2 * Y →
      (∀ ρ : ℂ, χ.LFunction ρ = 0 → 0 < ρ.re → ρ.re < 1 → 1 / Real.log Y ≤ ‖ρ‖) →
      ‖(∑ k ∈ kRange 0 n, (Λ k : ℂ) * χ k) - deltaChi χ * n +
        ∑ᶠ ρ ∈ zeroSet χ 0 Y, (analyticOrderNatAt χ.LFunction ρ : ℂ) * (n : ℂ) ^ ρ / ρ‖ ≤
        C * Real.log Y ^ 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ (Y : ℝ) (q : ℕ) [NeZero q]
      (χ : DirichletCharacter ℂ q) (n : ℕ),
      χ ≠ 1 → 2 ≤ Y → (q : ℝ) ≤ Y → 4 ≤ n → (n : ℝ) ≤ 2 * Y →
      (∀ ρ : ℂ, χ.LFunction ρ = 0 → 0 < ρ.re → ρ.re < 1 → 1 / Real.log Y ≤ ‖ρ‖) →
      ‖(∑ k ∈ kRange 0 n, (Λ k : ℂ) * χ k) - deltaChi χ * n +
        ∑ᶠ ρ ∈ zeroSet χ 0 Y, (analyticOrderNatAt χ.LFunction ρ : ℂ) * (n : ℂ) ^ ρ / ρ‖ ≤
        C * Real.log Y ^ 2 := by
  obtain ⟨C, hC, hFormula⟩ := hPrimitive
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨C + 2 / Real.log 2, by positivity, ?_⟩
  intro Y q inst χ n hχ hY hqY hn hnY haway
  let r := χ.conductor
  let ψ := χ.primitiveCharacter
  have hq0 := NeZero.pos q
  have hr0 : 0 < r := Nat.pos_of_ne_zero χ.conductor_ne_zero
  let instR : NeZero r := ⟨hr0.ne'⟩
  have hd : r ∣ q := χ.conductor_dvd_level
  have heq : ψ.changeLevel hd = χ := χ.changeLevel_primitiveCharacter
  have hψ : ψ ≠ 1 := by
    intro h
    rw [h, DirichletCharacter.changeLevel_one] at heq
    exact hχ heq.symm
  have hzero (ρ : ℂ) (hβ : 0 < ρ.re) : χ.LFunction ρ = 0 ↔ ψ.LFunction ρ = 0 := by
    have hfun := DirichletCharacter.LFunction_changeLevel hd ψ (s := ρ) (Or.inl hψ)
    rw [heq] at hfun
    rw [hfun, mul_eq_zero]
    have hp : (∏ p ∈ q.primeFactors, (1 - ψ p * (p : ℂ) ^ (-ρ))) ≠ 0 := by
      apply Finset.prod_ne_zero_iff.mpr
      intro p hp
      exact LeanLab.PerelliPintz1992.Section6.euler_factor_ne_zero
        (q := ⟨r, hr0⟩) ψ (Nat.prime_of_mem_primeFactors hp) hβ
    simp [hp]
  have hzeroSet : zeroSet χ 0 Y = zeroSet ψ 0 Y := by
    ext ρ
    constructor
    · intro h
      exact ⟨(hzero ρ h.2.2.1).mp h.1, h.2⟩
    · intro h
      exact ⟨(hzero ρ h.2.2.1).mpr h.1, h.2⟩
  let S (d : ℕ) (ξ : DirichletCharacter ℂ d) := ∑ k ∈ kRange 0 n, (Λ k : ℂ) * ξ k
  let V (d : ℕ) [NeZero d] (ξ : DirichletCharacter ℂ d) :=
    ∑ᶠ ρ ∈ zeroSet ξ 0 Y, (analyticOrderNatAt ξ.LFunction ρ : ℂ) * (n : ℂ) ^ ρ / ρ
  have hV : V q χ = V r ψ := by
    unfold V
    apply finsum_mem_congr hzeroSet
    intro ρ hρ
    have ho := LeanLab.PerelliPintz1992.Section6.analyticOrderAt_changeLevel
      (r := ⟨r, hr0⟩) (q := ⟨q, hq0⟩) hd ψ hρ.2.2.1 hρ.2.2.2.1
    change analyticOrderAt (ψ.changeLevel hd).LFunction ρ = _ at ho
    rw [heq] at ho
    exact congrArg (fun m : ℕ => (m : ℂ) * (n : ℂ) ^ ρ / ρ) (congrArg ENat.toNat ho)
  have hrq : (r : ℝ) ≤ q := by exact_mod_cast Nat.le_of_dvd hq0 hd
  have hF := hFormula Y r ψ n χ.primitiveCharacter_isPrimitive hψ hY (hrq.trans hqY) hn hnY
    (fun ρ hz hβ hu => haway ρ ((hzero ρ hβ).mpr hz) hβ hu)
  have hδψ : deltaChi ψ = 0 := ite_eq_right hψ
  rw [hδψ, zero_mul, sub_zero] at hF
  change ‖S r ψ + V r ψ‖ ≤ _ at hF
  have hsum (d : ℕ) (ξ : DirichletCharacter ℂ d) :
      S d ξ = ∑ k ∈ range (n + 1), (Λ k : ℂ) * ξ k := by
    unfold S
    rw [Split398aMajorLeaves.kRange_eq_floor_Ioc (by norm_num) (by positivity),
      Nat.floor_zero, zero_add, Nat.floor_natCast]
    have hset : Ioc 0 n = (range (n + 1)).erase 0 := by
      ext k
      simp only [mem_Ioc, mem_erase, mem_range]
      omega
    rw [hset]
    have hs := sum_erase_add (a := 0) (range (n + 1))
      (fun k : ℕ => (Λ k : ℂ) * ξ k) (by simp)
    have hzero : (Λ (0 : ℕ) : ℂ) * ξ ((0 : ℕ) : ZMod d) = 0 := by simp
    rw [hzero, add_zero] at hs
    exact hs
  have hdiff : ‖S q χ - S r ψ‖ ≤ Real.log q / Real.log 2 * Real.log n := by
    rw [hsum, hsum]
    simpa only [mul_zero, Complex.ofReal_zero, Complex.exp_zero, mul_one,
      LeanLab.Perelli1996.Kernel.e, ψ] using
      LeanLab.Perelli1996.Decomp88.twisted_primitive_error_le_log n q (by omega) χ 0
  have hYp : 0 < Y := by linarith
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hL2 := Real.log_le_log (by norm_num : 0 < (2 : ℝ)) hY
  have hlogn := Real.log_le_log hn0 hnY
  rw [Real.log_mul two_ne_zero hYp.ne'] at hlogn
  have hnL : Real.log (n : ℝ) ≤ 2 * Real.log Y := by linarith
  have hlq := Real.log_le_log (show (0 : ℝ) < q by exact_mod_cast hq0) hqY
  have hlogdiff : Real.log q / Real.log 2 * Real.log n ≤ (2 / Real.log 2) * Real.log Y ^ 2 := by
    calc
      _ ≤ Real.log Y / Real.log 2 * (2 * Real.log Y) :=
        mul_le_mul (div_le_div_of_nonneg_right hlq hlog2.le) hnL
          (Real.log_nonneg hn1) (div_nonneg (Real.log_nonneg (by linarith)) hlog2.le)
      _ = _ := by ring
  have hδχ : deltaChi χ = 0 := ite_eq_right hχ
  rw [hδχ, zero_mul, sub_zero]
  change ‖S q χ + V q χ‖ ≤ _
  rw [hV, show S q χ + V r ψ = S r ψ + V r ψ + (S q χ - S r ψ) by abel]
  calc
    _ ≤ ‖S r ψ + V r ψ‖ + ‖S q χ - S r ψ‖ := norm_add_le _ _
    _ ≤ C * Real.log Y ^ 2 + (2 / Real.log 2) * Real.log Y ^ 2 :=
      add_le_add hF (hdiff.trans hlogdiff)
    _ = _ := by ring

end LeanLab.Halupczok2012.PP1993ExplicitIntegers835
