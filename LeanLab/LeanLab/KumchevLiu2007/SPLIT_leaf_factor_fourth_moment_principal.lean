import LeanLab.KumchevLiu2007.SPLIT_leaf_factor_fourth_moment

namespace LeanLab.KumchevLiu2007.BlockSplit628.Recut893

open Filter MeasureTheory Set Task556a
open LeanLab.BHP1997.Gallagher605
open LeanLab.Linnik.U1394Fejer
open LeanLab.PNTPort.LargeSieve (e norm_e)
open scoped BigOperators Topology
attribute [local instance] Classical.propDecidable

noncomputable section

private lemma re_e_mul_star_e_p4t9 (z : ℂ) (hz : ‖z‖ = 1) :
    (z * star z).re = 1 := by
  rw [Complex.star_def, Complex.mul_conj]
  have hns : Complex.normSq z = (1 : ℝ) := by
    rw [Complex.normSq_eq_norm_sq, hz]
    norm_num
  rw [hns]
  simp

/-- LEAF. Step one, the conductor one character is trivial: at modulus one
the ring ZMod one has a single element, so every Dirichlet character at level
one takes the value one on every natural number. This removes the character
from the prime polynomial in the conductor one case. -/
theorem leaf_principal_character_eq_one (q : ℕ) (hq : q = 1)
    (χ : DirichletCharacter ℂ q) : ∀ p : ℕ, χ p = 1 := by
  subst hq
  intro p
  have hχ : χ = 1 := DirichletCharacter.level_one χ
  subst hχ
  change (1 : DirichletCharacter ℂ 1) (p : ZMod 1) = 1
  have hp : (p : ZMod 1) = 1 := Subsingleton.elim _ _
  rw [hp, MulChar.map_one]

/-- LEAF. Step two, the fourth power decomposition: the band integral of the
fourth power of the untwisted prime polynomial equals the band integral of the
diagonal count of ordered prime pairs with equal product plus the band integral
of the real part of the off-diagonal double exponential sum over ordered pairs
of ordered prime pairs with unequal products. -/
theorem leaf_principal_integral_decomposition (X B ε : ℝ) :
    let Y := windowY X ε
    let P := Real.log X ^ B
    let T := highCutoff Y P
    let S := factorSupport (Real.sqrt Y) (Task506b.z0 X B ε)
    (∫ t in {t : ℝ | P ^ (64 : ℕ) / 2 ≤ |t| ∧ |t| ≤ 2 * T},
      ‖logPolynomial S (fun _ => (1 : ℂ)) t‖ ^ 4)
    = (∫ t in {t : ℝ | P ^ (64 : ℕ) / 2 ≤ |t| ∧ |t| ≤ 2 * T},
        (∑ x ∈ S ×ˢ S, ∑ y ∈ S ×ˢ S,
          if x.1 * x.2 = y.1 * y.2 then (1 : ℝ) else 0))
      + (∫ t in {t : ℝ | P ^ (64 : ℕ) / 2 ≤ |t| ∧ |t| ≤ 2 * T},
        (∑ x ∈ S ×ˢ S, ∑ y ∈ S ×ˢ S,
          if x.1 * x.2 = y.1 * y.2 then (0 : ℂ) else
            e (Real.log ((x.1 * x.2 : ℕ) : ℝ) * t) *
              star (e (Real.log ((y.1 * y.2 : ℕ) : ℝ) * t))).re) := by
  dsimp only
  let Y := windowY X ε
  let P := Real.log X ^ B
  let T := highCutoff Y P
  let S := factorSupport (Real.sqrt Y) (Task506b.z0 X B ε)
  have hSprime : ∀ n ∈ S, n.Prime := by
    intro n hn
    dsimp [S, factorSupport] at hn
    exact (Finset.mem_filter.mp hn).2.1
  have hpt : ∀ t : ℝ,
      ‖logPolynomial S (fun _ => (1 : ℂ)) t‖ ^ 4 =
        (∑ x ∈ S ×ˢ S, ∑ y ∈ S ×ˢ S,
          if x.1 * x.2 = y.1 * y.2 then (1 : ℝ) else 0) +
        (∑ x ∈ S ×ˢ S, ∑ y ∈ S ×ˢ S,
          if x.1 * x.2 = y.1 * y.2 then (0 : ℂ) else
            e (Real.log ((x.1 * x.2 : ℕ) : ℝ) * t) *
              star (e (Real.log ((y.1 * y.2 : ℕ) : ℝ) * t))).re := by
    intro t
    let Q := S ×ˢ S
    let A := logPolynomial S (fun _ => (1 : ℂ)) t
    let z : ℕ × ℕ → ℂ := fun x =>
      e (Real.log ((x.1 * x.2 : ℕ) : ℝ) * t)
    have hA2 : A ^ 2 = ∑ x ∈ Q, z x := by
      dsimp [A, logPolynomial, Q, z]
      rw [sq, Finset.sum_mul_sum, Finset.sum_product]
      refine Finset.sum_congr rfl fun p hp => Finset.sum_congr rfl fun r hr => ?_
      have hp0 : (p : ℝ) ≠ 0 := by
        exact_mod_cast (hSprime p hp).pos.ne'
      have hr0 : (r : ℝ) ≠ 0 := by
        exact_mod_cast (hSprime r hr).pos.ne'
      simp only [one_mul]
      rw [Nat.cast_mul, Real.log_mul hp0 hr0, add_mul,
        LeanLab.PNTPort.LargeSieve.e_add]
    have hstarA2 : star (A ^ 2) = ∑ y ∈ Q, star (z y) := by
      rw [hA2, star_sum]
    have hprod : A ^ 2 * star (A ^ 2) =
        ∑ x ∈ Q, ∑ y ∈ Q, z x * star (z y) := by
      rw [hA2, star_sum, Finset.sum_mul_sum]
    have hnorm : ‖A‖ ^ 4 = (A ^ 2 * star (A ^ 2)).re := by
      rw [Complex.star_def, Complex.mul_conj]
      have hns : Complex.normSq (A ^ 2) = ‖A‖ ^ 4 := by
        rw [Complex.normSq_eq_norm_sq, norm_pow]
        ring
      rw [hns]
      rw [Complex.ofReal_re]
    have hterm : ∀ x ∈ Q, ∀ y ∈ Q,
        (z x * star (z y)).re =
          (if x.1 * x.2 = y.1 * y.2 then (1 : ℝ) else 0) +
          (if x.1 * x.2 = y.1 * y.2 then (0 : ℂ) else z x * star (z y)).re := by
      intro x hx y hy
      by_cases hxy : x.1 * x.2 = y.1 * y.2
      · rw [if_pos hxy, if_pos hxy]
        have hzy : z y = z x := by
          dsimp [z]
          rw [hxy]
        rw [hzy]
        have hz1 : ‖z x‖ = 1 := by
          dsimp [z]
          exact LeanLab.PNTPort.LargeSieve.norm_e _
        rw [re_e_mul_star_e_p4t9 (z x) hz1]
        simp
      · rw [if_neg hxy, if_neg hxy]
        simp
    have hsumterm : ∑ x ∈ Q, ∑ y ∈ Q, (z x * star (z y)).re =
        (∑ x ∈ Q, ∑ y ∈ Q,
          (if x.1 * x.2 = y.1 * y.2 then (1 : ℝ) else 0)) +
        (∑ x ∈ Q, ∑ y ∈ Q,
          (if x.1 * x.2 = y.1 * y.2 then (0 : ℂ) else z x * star (z y)).re) := by
      calc
        ∑ x ∈ Q, ∑ y ∈ Q, (z x * star (z y)).re
            = ∑ x ∈ Q, ∑ y ∈ Q,
                ((if x.1 * x.2 = y.1 * y.2 then (1 : ℝ) else 0) +
                 (if x.1 * x.2 = y.1 * y.2 then (0 : ℂ) else z x * star (z y)).re) := by
              refine Finset.sum_congr rfl fun x hx => Finset.sum_congr rfl fun y hy => ?_
              exact hterm x hx y hy
        _ = ∑ x ∈ Q, ((∑ y ∈ Q,
                (if x.1 * x.2 = y.1 * y.2 then (1 : ℝ) else 0)) +
              ∑ y ∈ Q,
                (if x.1 * x.2 = y.1 * y.2 then (0 : ℂ) else z x * star (z y)).re) := by
              refine Finset.sum_congr rfl fun x hx => ?_
              rw [Finset.sum_add_distrib]
        _ = (∑ x ∈ Q, ∑ y ∈ Q,
                (if x.1 * x.2 = y.1 * y.2 then (1 : ℝ) else 0)) +
              (∑ x ∈ Q, ∑ y ∈ Q,
                (if x.1 * x.2 = y.1 * y.2 then (0 : ℂ) else z x * star (z y)).re) := by
              rw [Finset.sum_add_distrib]
    have hreG : (∑ x ∈ Q, ∑ y ∈ Q,
        (if x.1 * x.2 = y.1 * y.2 then (0 : ℂ) else z x * star (z y))).re =
        ∑ x ∈ Q, ∑ y ∈ Q,
          (if x.1 * x.2 = y.1 * y.2 then (0 : ℂ) else z x * star (z y)).re := by
      rw [Complex.re_sum]
      refine Finset.sum_congr rfl fun x hx => ?_
      rw [Complex.re_sum]
    have hreL : (∑ x ∈ Q, ∑ y ∈ Q, z x * star (z y)).re =
        ∑ x ∈ Q, ∑ y ∈ Q, (z x * star (z y)).re := by
      rw [Complex.re_sum]
      refine Finset.sum_congr rfl fun x hx => ?_
      rw [Complex.re_sum]
    rw [hnorm, hprod, hreL, hsumterm]
    change (∑ x ∈ Q, ∑ y ∈ Q,
        (if x.1 * x.2 = y.1 * y.2 then (1 : ℝ) else 0)) +
        (∑ x ∈ Q, ∑ y ∈ Q,
          (if x.1 * x.2 = y.1 * y.2 then (0 : ℂ) else z x * star (z y)).re) =
      (∑ x ∈ Q, ∑ y ∈ Q,
        if x.1 * x.2 = y.1 * y.2 then (1 : ℝ) else 0) +
        (∑ x ∈ Q, ∑ y ∈ Q,
          if x.1 * x.2 = y.1 * y.2 then (0 : ℂ) else z x * star (z y)).re
    rw [hreG]
  let band : Set ℝ := {t : ℝ | P ^ (64 : ℕ) / 2 ≤ |t| ∧ |t| ≤ 2 * T}
  let D : ℝ := ∑ x ∈ S ×ˢ S, ∑ y ∈ S ×ˢ S,
    if x.1 * x.2 = y.1 * y.2 then (1 : ℝ) else 0
  let d : ℝ → ℝ := fun _ => D
  let o : ℝ → ℝ := fun t =>
    (∑ x ∈ S ×ˢ S, ∑ y ∈ S ×ˢ S,
      if x.1 * x.2 = y.1 * y.2 then (0 : ℂ) else
        e (Real.log ((x.1 * x.2 : ℕ) : ℝ) * t) *
          star (e (Real.log ((y.1 * y.2 : ℕ) : ℝ) * t))).re
  have hmeas : MeasurableSet band := by
    dsimp [band]
    measurability
  have hbandsub : band ⊆ Set.Icc (-(2 * T)) (2 * T) := by
    intro t ht
    have h := abs_le.mp ht.2
    exact Set.mem_Icc.mpr h
  have hcont_xy : ∀ x y : ℕ × ℕ, Continuous (fun t : ℝ =>
      (if x.1 * x.2 = y.1 * y.2 then (0 : ℂ) else
        e (Real.log ((x.1 * x.2 : ℕ) : ℝ) * t) *
          star (e (Real.log ((y.1 * y.2 : ℕ) : ℝ) * t)))) := by
    intro x y
    by_cases hxy : x.1 * x.2 = y.1 * y.2
    · simp only [hxy, if_pos]
      exact continuous_const
    · simp only [hxy, if_false]
      rw [Complex.star_def]
      unfold LeanLab.PNTPort.LargeSieve.e
      fun_prop
  have hcont_o : Continuous o := by
    dsimp [o]
    have hC : Continuous (fun t : ℝ =>
        ∑ x ∈ S ×ˢ S, ∑ y ∈ S ×ˢ S,
          (if x.1 * x.2 = y.1 * y.2 then (0 : ℂ) else
            e (Real.log ((x.1 * x.2 : ℕ) : ℝ) * t) *
              star (e (Real.log ((y.1 * y.2 : ℕ) : ℝ) * t)))) := by
      refine continuous_finset_sum _ fun x hx => continuous_finset_sum _ fun y hy => ?_
      exact hcont_xy x y
    exact Complex.continuous_re.comp hC
  have hcont_d : Continuous d := continuous_const
  have hIntD : IntegrableOn d band :=
    (hcont_d.integrableOn_Icc (a := -(2 * T)) (b := 2 * T)).mono_set hbandsub
  have hIntO : IntegrableOn o band :=
    (hcont_o.integrableOn_Icc (a := -(2 * T)) (b := 2 * T)).mono_set hbandsub
  have hcongr : (∫ t in band,
      ‖logPolynomial S (fun _ => (1 : ℂ)) t‖ ^ 4) =
      ∫ t in band, (d t + o t) := by
    refine setIntegral_congr_fun hmeas fun t ht => ?_
    simpa only [d, o] using hpt t
  change (∫ t in band, ‖logPolynomial S (fun _ => (1 : ℂ)) t‖ ^ 4) =
    (∫ t in band, d t) + (∫ t in band, o t)
  rw [hcongr, integral_add hIntD hIntO]

private lemma factorSupport_card_le_p4t9 (M z : ℝ) :
    (factorSupport M z).card ≤ ⌊M / z⌋₊ + 1 := by
  unfold factorSupport
  exact (Finset.card_filter_le _ _).trans (by simp)

private lemma diag_count_le_p4t9 (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) :
    (∑ x ∈ S ×ˢ S, ∑ y ∈ S ×ˢ S,
      if x.1 * x.2 = y.1 * y.2 then (1 : ℝ) else 0)
      ≤ 2 * (S.card : ℝ) ^ 2 := by
  classical
  let Q := S ×ˢ S
  let f : ℕ × ℕ → ℕ := fun x => x.1 * x.2
  have hinner : ∀ x ∈ Q,
      (∑ y ∈ Q, (if x.1 * x.2 = y.1 * y.2 then (1 : ℝ) else 0)) ≤ 2 := by
    intro x hx
    let K := Q.filter (fun y => f y = f x)
    have hsum : (∑ y ∈ Q,
        (if x.1 * x.2 = y.1 * y.2 then (1 : ℝ) else 0)) = (K.card : ℝ) := by
      have hK : (K.card : ℝ) =
          ∑ y ∈ Q, (if f y = f x then (1 : ℝ) else 0) := by
        rw [show K.card = (Q.filter (fun y => f y = f x)).card from rfl,
          Finset.card_filter]
        push_cast
        simp
      rw [hK]
      refine Finset.sum_congr rfl fun y hy => ?_
      have : f y = f x ↔ x.1 * x.2 = y.1 * y.2 := by
        dsimp [f]
        rw [eq_comm]
      by_cases h : x.1 * x.2 = y.1 * y.2 <;> simp [h, this]
    have hfib : K.card ≤ 2 := by
      rcases K.eq_empty_or_nonempty with hK0 | ⟨y, hyK⟩
      · simp [hK0]
      · have hyQ : y ∈ Q := (Finset.mem_filter.mp hyK).1
        have hyeq : f y = f x := (Finset.mem_filter.mp hyK).2
        have hxQ : x ∈ Q := hx
        have hsub : K ⊆ {y, y.swap} := by
          intro w hw
          obtain ⟨hwQ, hweq⟩ := Finset.mem_filter.mp hw
          obtain ⟨hx1, hx2⟩ := Finset.mem_product.mp hxQ
          obtain ⟨hy1, hy2⟩ := Finset.mem_product.mp hyQ
          obtain ⟨hw1, hw2⟩ := Finset.mem_product.mp hwQ
          have hwy : w.1 * w.2 = y.1 * y.2 := by
            have : f w = f y := hweq.trans hyeq.symm
            exact this
          rcases prime_mul_eq_prime_mul_x4f9 (hS w.1 hw1) (hS w.2 hw2)
              (hS y.1 hy1) (hS y.2 hy2) hwy with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact Finset.mem_insert.mpr (Or.inl (Prod.ext h1 h2))
          · exact Finset.mem_insert.mpr
              (Or.inr (Finset.mem_singleton.mpr (Prod.ext h1 h2)))
        exact (Finset.card_le_card hsub).trans Finset.card_le_two
    calc (∑ y ∈ Q, (if x.1 * x.2 = y.1 * y.2 then (1 : ℝ) else 0))
        = (K.card : ℝ) := hsum
      _ ≤ 2 := by exact_mod_cast hfib
  calc (∑ x ∈ S ×ˢ S, ∑ y ∈ S ×ˢ S,
        if x.1 * x.2 = y.1 * y.2 then (1 : ℝ) else 0)
      = ∑ x ∈ Q, ∑ y ∈ Q,
          (if x.1 * x.2 = y.1 * y.2 then (1 : ℝ) else 0) := by rfl
    _ ≤ ∑ x ∈ Q, (2 : ℝ) := Finset.sum_le_sum fun x hx => hinner x hx
    _ = 2 * (Q.card : ℝ) := by
        rw [Finset.sum_const, nsmul_eq_mul]
        ring
    _ = 2 * (S.card : ℝ) ^ 2 := by
        dsimp [Q]
        rw [Finset.card_product]
        push_cast
        ring

/-- LEAF. Step three, the diagonal estimate: pairs of ordered prime pairs with
equal product contribute a constant count, and unique factorization bounds
each such count by twice the square of the number of primes in the factor
support. Since the band has length at most four times the high cutoff,
Chebyshev prime counting puts the diagonal band integral at most half of the
target budget eventually. -/
theorem leaf_principal_diagonal_integral (B ε : ℝ) (_hB : 0 < B) (_hε : 0 < ε) :
    ∀ᶠ X : ℝ in atTop, let Y := windowY X ε
      let P := Real.log X ^ B
      let T := highCutoff Y P
      let S := factorSupport (Real.sqrt Y) (Task506b.z0 X B ε)
      (∫ t in {t : ℝ | P ^ (64 : ℕ) / 2 ≤ |t| ∧ |t| ≤ 2 * T},
        (∑ x ∈ S ×ˢ S, ∑ y ∈ S ×ˢ S,
          if x.1 * x.2 = y.1 * y.2 then (1 : ℝ) else 0))
      ≤ Y * P ^ (-12 : ℤ) / 2 := by
  have hc : 0 < 7 / 12 + ε / 2 := by linarith
  have hqpos : 0 < (7 / 12 + ε / 2) * (1 / 8) := by positivity
  have hlittle := (isLittleO_log_rpow_rpow_atTop (18 * B) hqpos).bound
    (show (0 : ℝ) < 1 / 64 by norm_num)
  have hbig : ∀ᶠ X : ℝ in atTop,
      (0 : ℝ) < X ∧ 1 ≤ X ∧ 1 ≤ Real.log X := by
    filter_upwards [eventually_gt_atTop (0 : ℝ), eventually_ge_atTop (1 : ℝ),
      Real.tendsto_log_atTop.eventually (eventually_ge_atTop (1 : ℝ))] with X h0 h1 h2
    exact ⟨h0, h1, h2⟩
  filter_upwards [hlittle, hbig] with X hXlittle hbigX
  dsimp only
  let Y := windowY X ε
  let P := Real.log X ^ B
  let T := highCutoff Y P
  let S := factorSupport (Real.sqrt Y) (Task506b.z0 X B ε)
  have hXpos : 0 < X := hbigX.1
  have hXge : 1 ≤ X := hbigX.2.1
  have hlogge : 1 ≤ Real.log X := hbigX.2.2
  have hlog0 : 0 ≤ Real.log X := by linarith
  have hLpos : 0 < Real.log X := by linarith
  have hYpos : 0 < Y := by
    dsimp [Y, windowY]
    exact Real.rpow_pos_of_pos hXpos _
  have hYge1 : 1 ≤ Y := by
    dsimp [Y, windowY]
    exact Real.one_le_rpow hXge hc.le
  have hPpos : 0 < P := Real.rpow_pos_of_pos hLpos B
  have hPge1 : 1 ≤ P := Real.one_le_rpow hlogge _hB.le
  have hTeq : T = Y ^ (3 / 8 : ℝ) * P ^ 2 := by
    dsimp [T, highCutoff]
    rw [Real.sqrt_eq_rpow]
    have hYne : Y ≠ 0 := ne_of_gt hYpos
    rw [div_eq_mul_inv, ← Real.rpow_neg hYpos.le]
    rw [mul_right_comm (Y ^ (1 / 2 : ℝ)) (P ^ 2) (Y ^ (-(1 / 8 : ℝ))),
      ← Real.rpow_add hYpos]
    congr 1
    norm_num
  have hTpos : 0 < T := by rw [hTeq]; positivity
  let M := Y ^ (1 / 4 : ℝ) * P ^ 2
  have hMeq : Real.sqrt Y / Task506b.z0 X B ε = M := by
    change Real.sqrt Y / (Y ^ (1 / 4 : ℝ) * P ^ (-2 : ℤ)) = M
    rw [zpow_neg, zpow_ofNat]
    have hYne : Y ≠ 0 := ne_of_gt hYpos
    have hYq : 0 < Y ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos hYpos _
    have hYhalf : Real.sqrt Y = Y ^ (1 / 4 : ℝ) * Y ^ (1 / 4 : ℝ) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add hYpos]
      norm_num
    rw [hYhalf]
    dsimp [M]
    field_simp [ne_of_gt hYq, ne_of_gt hPpos,
      pow_ne_zero 2 (ne_of_gt hPpos)]
  have hMpos : 0 < M := by
    dsimp [M]
    positivity
  have hcard_le : (S.card : ℝ) ≤ 2 * M := by
    have hcardN : S.card ≤ ⌊Real.sqrt Y / Task506b.z0 X B ε⌋₊ + 1 := by
      simpa [S] using factorSupport_card_le_p4t9 (Real.sqrt Y) (Task506b.z0 X B ε)
    have hfloor : (⌊Real.sqrt Y / Task506b.z0 X B ε⌋₊ : ℝ) ≤ M := by
      rw [hMeq]
      exact Nat.floor_le hMpos.le
    have hMge1 : 1 ≤ M := by
      dsimp [M]
      have hY4ge1 : 1 ≤ Y ^ (1 / 4 : ℝ) :=
        Real.one_le_rpow hYge1 (by norm_num)
      have hP2ge1 : 1 ≤ P ^ 2 := one_le_pow₀ hPge1
      have hY4pos : 0 < Y ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos hYpos _
      nlinarith
    have hcardNr : (S.card : ℝ) ≤
        (⌊Real.sqrt Y / Task506b.z0 X B ε⌋₊ : ℝ) + 1 := by
      exact_mod_cast hcardN
    linarith
  have hSprime : ∀ p ∈ S, p.Prime := by
    intro p hp
    dsimp [S, factorSupport] at hp
    exact (Finset.mem_filter.mp hp).2.1
  let D : ℝ := ∑ x ∈ S ×ˢ S, ∑ y ∈ S ×ˢ S,
    if x.1 * x.2 = y.1 * y.2 then (1 : ℝ) else 0
  have hD_le : D ≤ 2 * (S.card : ℝ) ^ 2 := by
    dsimp [D]
    exact diag_count_le_p4t9 S hSprime
  have hM2 : M ^ 2 = Y ^ (1 / 2 : ℝ) * P ^ 4 := by
    dsimp [M]
    have hYq_sq : (Y ^ (1 / 4 : ℝ)) ^ 2 = Y ^ (1 / 2 : ℝ) := by
      rw [← Real.rpow_natCast (Y ^ (1 / 4 : ℝ)) 2,
        ← Real.rpow_mul hYpos.le]
      norm_num
    rw [mul_pow, hYq_sq]
    ring
  have hD_le' : D ≤ 8 * Y ^ (1 / 2 : ℝ) * P ^ 4 := by
    have hcard0 : 0 ≤ (S.card : ℝ) := Nat.cast_nonneg _
    have hsq : (S.card : ℝ) ^ 2 ≤ (2 * M) ^ 2 :=
      pow_le_pow_left₀ hcard0 hcard_le 2
    have hsq2 : 2 * (S.card : ℝ) ^ 2 ≤ 2 * (2 * M) ^ 2 :=
      mul_le_mul_of_nonneg_left hsq zero_le_two
    calc D ≤ 2 * (S.card : ℝ) ^ 2 := hD_le
      _ ≤ 2 * (2 * M) ^ 2 := hsq2
      _ = 8 * M ^ 2 := by ring
      _ = 8 * Y ^ (1 / 2 : ℝ) * P ^ 4 := by rw [hM2]; ring
  have h64 : 64 * P ^ 18 ≤ Y ^ (1 / 8 : ℝ) := by
    have hval : (Real.log X) ^ (18 * B : ℝ) ≤
        (1 / 64) * X ^ ((7 / 12 + ε / 2) * (1 / 8)) := by
      have h := hXlittle
      rw [Real.norm_of_nonneg (Real.rpow_nonneg hlog0 _),
        Real.norm_of_nonneg (Real.rpow_nonneg hXpos.le _)] at h
      linarith
    have hY18 : Y ^ (1 / 8 : ℝ) =
        X ^ ((7 / 12 + ε / 2) * (1 / 8)) := by
      dsimp [Y, windowY]
      rw [Real.rpow_mul hXpos.le]
    have hP18 : P ^ 18 = (Real.log X) ^ (18 * B : ℝ) := by
      change (Real.log X ^ B) ^ 18 = _
      rw [← Real.rpow_mul_natCast hlog0]
      congr 1
      push_cast
      ring
    rw [hY18, hP18]
    nlinarith
  let band : Set ℝ := {t : ℝ | P ^ (64 : ℕ) / 2 ≤ |t| ∧ |t| ≤ 2 * T}
  have hmeas : MeasurableSet band := by
    dsimp [band]
    measurability
  have hbandsub : band ⊆ Set.Icc (-(2 * T)) (2 * T) := by
    intro t ht
    exact Set.mem_Icc.mpr (abs_le.mp ht.2)
  have hDnonneg : 0 ≤ D := by
    dsimp [D]
    refine Finset.sum_nonneg fun x hx => Finset.sum_nonneg fun y hy => ?_
    split_ifs <;> norm_num
  have hIntegral_le : (∫ t in band,
      (∑ x ∈ S ×ˢ S, ∑ y ∈ S ×ˢ S,
        if x.1 * x.2 = y.1 * y.2 then (1 : ℝ) else 0)) ≤ D * (4 * T) := by
    have hcongr : (∫ t in band,
        (∑ x ∈ S ×ˢ S, ∑ y ∈ S ×ˢ S,
          if x.1 * x.2 = y.1 * y.2 then (1 : ℝ) else 0)) =
        ∫ t in band, (D : ℝ) := by
      refine setIntegral_congr_fun hmeas fun t ht => ?_
      rfl
    rw [hcongr]
    calc (∫ t in band, (D : ℝ))
        ≤ ∫ t in Set.Icc (-(2 * T)) (2 * T), (D : ℝ) := by
          refine setIntegral_mono_set
            (continuous_const.integrableOn_Icc (a := -(2 * T)) (b := 2 * T))
            (Filter.Eventually.of_forall fun t => hDnonneg)
            (Filter.Eventually.of_forall fun t ht => hbandsub ht)
      _ = D * (4 * T) := by
          rw [setIntegral_const, smul_eq_mul,
            Real.volume_real_Icc_of_le (by linarith : -(2 * T) ≤ 2 * T)]
          ring
  have hbytes : (8 * Y ^ (1 / 2 : ℝ) * P ^ 4) * (4 * (Y ^ (3 / 8 : ℝ) * P ^ 2)) =
      32 * Y ^ (7 / 8 : ℝ) * P ^ 6 := by
    have hYpow : Y ^ (1 / 2 : ℝ) * Y ^ (3 / 8 : ℝ) = Y ^ (7 / 8 : ℝ) := by
      rw [← Real.rpow_add hYpos]
      norm_num
    calc (8 * Y ^ (1 / 2 : ℝ) * P ^ 4) * (4 * (Y ^ (3 / 8 : ℝ) * P ^ 2))
        = 32 * (Y ^ (1 / 2 : ℝ) * Y ^ (3 / 8 : ℝ)) * (P ^ 4 * P ^ 2) := by ring
      _ = 32 * Y ^ (7 / 8 : ℝ) * P ^ 6 := by rw [hYpow]; ring
  have hfinal : 32 * Y ^ (7 / 8 : ℝ) * P ^ 6 ≤ Y * P ^ (-12 : ℤ) / 2 := by
    have hYsplit : Y = Y ^ (7 / 8 : ℝ) * Y ^ (1 / 8 : ℝ) := by
      rw [← Real.rpow_add hYpos]
      norm_num
    have hP12pos : 0 < P ^ (12 : ℕ) := pow_pos hPpos 12
    rw [zpow_neg, zpow_ofNat]
    rw [show Y * (P ^ (12 : ℕ))⁻¹ / 2 = Y / (2 * P ^ 12) by
      field_simp [ne_of_gt hYpos, ne_of_gt hP12pos]]
    rw [le_div_iff₀ (by positivity)]
    have hY78pos : 0 ≤ Y ^ (7 / 8 : ℝ) := Real.rpow_nonneg hYpos.le _
    calc 32 * Y ^ (7 / 8 : ℝ) * P ^ 6 * (2 * P ^ 12)
        = (Y ^ (7 / 8 : ℝ)) * (64 * P ^ 18) := by ring
      _ ≤ (Y ^ (7 / 8 : ℝ)) * (Y ^ (1 / 8 : ℝ)) :=
          mul_le_mul_of_nonneg_left h64 hY78pos
      _ = Y := hYsplit.symm
  calc (∫ t in band,
        (∑ x ∈ S ×ˢ S, ∑ y ∈ S ×ˢ S,
          if x.1 * x.2 = y.1 * y.2 then (1 : ℝ) else 0))
      ≤ D * (4 * T) := hIntegral_le
    _ ≤ (8 * Y ^ (1 / 2 : ℝ) * P ^ 4) * (4 * T) := by
        have h4T : 0 ≤ 4 * T := by positivity
        exact mul_le_mul_of_nonneg_right hD_le' h4T
    _ = (8 * Y ^ (1 / 2 : ℝ) * P ^ 4) * (4 * (Y ^ (3 / 8 : ℝ) * P ^ 2)) := by
        rw [hTeq]
    _ = 32 * Y ^ (7 / 8 : ℝ) * P ^ 6 := hbytes
    _ ≤ Y * P ^ (-12 : ℤ) / 2 := hfinal

/-- LEAF. Step four, the off-diagonal analytic core: for B at least one tenth
the band integral of the real part of the off-diagonal double exponential sum
is at most half of the target budget eventually. This is the oscillating part:
smooth the prime endpoints on scale P to the minus thirty second, localize the
zero ordinates near the frequency with an explicit formula, and bound the
count in the high strip by a zero free region. -/
theorem leaf_principal_offdiagonal_integral (B ε : ℝ) (_hB : 0 < B) (_hε : 0 < ε)
    (hB10 : 1 / 10 ≤ B) :
    ∀ᶠ X : ℝ in atTop, let Y := windowY X ε
      let P := Real.log X ^ B
      let T := highCutoff Y P
      let S := factorSupport (Real.sqrt Y) (Task506b.z0 X B ε)
      (∫ t in {t : ℝ | P ^ (64 : ℕ) / 2 ≤ |t| ∧ |t| ≤ 2 * T},
        (∑ x ∈ S ×ˢ S, ∑ y ∈ S ×ˢ S,
          if x.1 * x.2 = y.1 * y.2 then (0 : ℂ) else
            e (Real.log ((x.1 * x.2 : ℕ) : ℝ) * t) *
              star (e (Real.log ((y.1 * y.2 : ℕ) : ℝ) * t))).re)
      ≤ Y * P ^ (-12 : ℤ) / 2 := by
  sorry

/-- Assembly of the conductor one fourth-moment bound from the four leaves:
the small B range uses the proved small B estimate, and the large B range
combines the character triviality, the band integral decomposition, and the
diagonal and off-diagonal band bounds. -/
theorem leaf_factor_fourth_moment_principal_split (B ε : ℝ) (_hB : 0 < B) (_hε : 0 < ε) :
    ∀ᶠ X : ℝ in atTop, let Y := windowY X ε
      let P := Real.log X ^ B
      let T := highCutoff Y P
      P ^ (64 : ℕ) / 2 ≤ 2 * T →
      ∀ (q : ℕ), 1 ≤ q → (q : ℝ) ≤ P → q = 1 →
        ∀ χ : DirichletCharacter ℂ q, χ.IsPrimitive →
          (∫ t in {t : ℝ | P ^ (64 : ℕ) / 2 ≤ |t| ∧ |t| ≤ 2 * T},
            ‖logPolynomial (factorSupport (Real.sqrt Y) (Task506b.z0 X B ε))
              (fun p => χ p) t‖ ^ 4) ≤ Y * P ^ (-12 : ℤ) := by
  by_cases hsmall : B < 1 / 10
  · filter_upwards [factor_fourth_moment_small_B_t12874 B ε _hB hsmall _hε] with X hX
    intro Y P T _ q _ _ _ χ _
    exact hX q χ
  · have hB10 : (1 / 10 : ℝ) ≤ B := le_of_not_gt hsmall
    filter_upwards [leaf_principal_diagonal_integral B ε _hB _hε,
      leaf_principal_offdiagonal_integral B ε _hB _hε hB10] with X hdiag hoff
    intro Y P T _ q _ _ hq1 χ _
    have hpoly : (fun p : ℕ => χ p) = fun _ : ℕ => (1 : ℂ) :=
      funext (leaf_principal_character_eq_one q hq1 χ)
    have hdec := leaf_principal_integral_decomposition X B ε
    dsimp only at hdec hdiag hoff
    rw [hpoly, hdec]
    have hhalf : (Y * P ^ (-12 : ℤ)) / 2 + (Y * P ^ (-12 : ℤ)) / 2 = Y * P ^ (-12 : ℤ) := by
      ring
    exact (add_le_add hdiag hoff).trans hhalf.le

end

end LeanLab.KumchevLiu2007.BlockSplit628.Recut893
