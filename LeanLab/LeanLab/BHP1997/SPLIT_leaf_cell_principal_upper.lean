/-
Split of the open upper-envelope leaf `leaf_cell_principal_upper` of
`LeanLab.BHP1997.SPLIT_leaf_cell_principal_asymptotic` into the elementary
zero-dimensional count and mass-zero identities, a mass-zero window upper
bound, and one-prime and multi-prime upper estimates banded by the minimum
exponent sum. The assembly `leaf_cell_principal_upper_split` has the sealed
statement unchanged and uses no sorry beyond the six leaves.
-/
import LeanLab.BHP1997.SPLIT_leaf_cell_principal_asymptotic
import LeanLab.BHP1997.SPLIT_leaf_cell_principal_upper_aux_r4t7z
import Mathlib.Tactic

namespace LeanLab.BHP1997.P02Buchstab.Task915

open Classical Filter MeasureTheory
open Decomp312c
open scoped BigOperators

private theorem I1_k_bounds_v9r3 {x : ℝ} (hx : 3 ≤ x) {k : ℕ}
    (hk : k ∈ Finset.Ioc ⌊x - referenceWidth x⌋₊ ⌊x⌋₊) :
    2 ≤ k ∧ x / 2 < (k : ℝ) ∧ (k : ℝ) ≤ x := by
  have hx0 : 0 ≤ x := by linarith
  have hk' := Finset.mem_Ioc.mp hk
  have hkn : k ≠ 0 := by
    intro hk0
    subst hk0
    exact Nat.not_lt_zero _ hk'.1
  have hlo := (Nat.floor_lt' hkn).mp hk'.1
  have hhi := (Nat.le_floor_iff hx0).mp hk'.2
  have hwidth := referenceWidth_lt_half_x hx
  have hhalf : x / 2 < (k : ℝ) := by linarith
  have hk2 : 2 ≤ k := by
    have hk1 : (1 : ℝ) < (k : ℝ) := by linarith
    have : 1 < k := by exact_mod_cast hk1
    omega
  exact ⟨hk2, hhalf, hhi⟩

/-- A length-one cell count is the indicator of a prime satisfying the cell tests. PROVED. -/
private theorem primeCellCount_one_eq_ite_v9r3
    {δ x : ℝ} (hx : 1 < x) (rows : List ((Fin 1 → ℝ) × ℝ × Bool)) {k : ℕ}
    (hk2 : 2 ≤ k) :
    primeCellCount 1 δ rows x k =
      if k.Prime ∧ δ ≤ Real.log (k : ℝ) / Real.log x ∧
          (∀ row ∈ rows,
            let α := row.1 0 * (Real.log (k : ℝ) / Real.log x)
            if row.2.2 then α < row.2.1 else α ≤ row.2.1) then
        (1 : ℝ) else 0 := by
  have hk0 : k ≠ 0 := by omega
  unfold primeCellCount
  let P :=
    (Fintype.piFinset fun _ : Fin 1 => k.divisors).filter
      (fun p : Fin 1 → ℕ =>
        (∏ i, p i) = k ∧
        (∀ i, (p i).Prime ∧ δ ≤ Real.log (p i) / Real.log x) ∧
        (∀ row ∈ rows,
          let α := ∑ i, row.1 i * (Real.log (p i) / Real.log x)
          if row.2.2 then α < row.2.1 else α ≤ row.2.1))
  have huniq : ∀ p ∈ P, p = fun _ => k := by
    intro p hp
    have hp' := Finset.mem_filter.mp hp
    have hprod : (∏ i, p i) = k := hp'.2.1
    have hp0 : p 0 = k := by simpa [Fin.prod_univ_one] using hprod
    ext i
    have hi : i = 0 := Subsingleton.elim i 0
    simp [hi, hp0]
  by_cases hcond :
      k.Prime ∧ δ ≤ Real.log (k : ℝ) / Real.log x ∧
        (∀ row ∈ rows,
          let α := row.1 0 * (Real.log (k : ℝ) / Real.log x)
          if row.2.2 then α < row.2.1 else α ≤ row.2.1)
  · have hmem : (fun _ : Fin 1 => k) ∈ P := by
      refine Finset.mem_filter.mpr ⟨?_, ?_⟩
      · simp [Fintype.mem_piFinset, Nat.mem_divisors_self k hk0]
      · refine ⟨by simp [Fin.prod_univ_one], ?_, ?_⟩
        · intro i
          simpa using And.intro hcond.1 hcond.2.1
        · intro row hrow
          have hrow' := hcond.2.2 row hrow
          simpa using hrow'
    have hP : P = {fun _ : Fin 1 => k} := by
      ext p
      constructor
      · intro hp
        simp [huniq p hp]
      · intro hp
        have : p = fun _ : Fin 1 => k := by simpa using hp
        subst this
        exact hmem
    change (P.card : ℝ) = _
    rw [hP, Finset.card_singleton, if_pos hcond]
    norm_num
  · have hP : P = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro p hp
      have hpEq := huniq p hp
      have hp' := Finset.mem_filter.mp hp
      apply hcond
      have hp0 : p 0 = k := by
        have := congrArg (fun f : Fin 1 → ℕ => f 0) hpEq
        simpa using this
      refine ⟨?_, ?_, ?_⟩
      · simpa [hp0] using (hp'.2.2.1 0).1
      · simpa [hp0] using (hp'.2.2.1 0).2
      · intro row hrow
        have := hp'.2.2.2 row hrow
        simpa [hp0] using this
    change (P.card : ℝ) = _
    rw [hP, Finset.card_empty, if_neg hcond]
    norm_num

/-- One affine test is constant on a left neighbourhood of 1 that excludes 1. PROVED. -/
private theorem affine_const_left_one_v9r3 (c b : ℝ) (strict : Bool) :
    ∃ η : ℝ, 0 < η ∧
      ∀ t u : ℝ, 1 - η < t → t < 1 → 1 - η < u → u < 1 →
        ((if strict then c * t < b else c * t ≤ b) ↔
          (if strict then c * u < b else c * u ≤ b)) := by
  by_cases hc : c = 0
  · refine ⟨1, by norm_num, ?_⟩
    intro t u _ _ _ _
    simp [hc]
  · let t0 := b / c
    have hmul : c * t0 = b := mul_div_cancel₀ b hc
    by_cases ht0 : t0 < 1
    · refine ⟨(1 - t0) / 2, half_pos (sub_pos.mpr ht0), ?_⟩
      intro t u ht ht1 hu hu1
      have ht0t : t0 < t := by linarith
      have ht0u : t0 < u := by linarith
      rcases lt_or_gt_of_ne hc with hcneg | hcpos
      · have htlt : c * t < b := by
          have := mul_lt_mul_of_neg_left ht0t hcneg
          rwa [hmul] at this
        have hult : c * u < b := by
          have := mul_lt_mul_of_neg_left ht0u hcneg
          rwa [hmul] at this
        cases strict <;> simp [htlt, hult, le_of_lt htlt, le_of_lt hult]
      · have htgt : b < c * t := by
          have := mul_lt_mul_of_pos_left ht0t hcpos
          rwa [hmul] at this
        have hugt : b < c * u := by
          have := mul_lt_mul_of_pos_left ht0u hcpos
          rwa [hmul] at this
        cases strict <;> simp [not_lt_of_gt htgt, not_lt_of_gt hugt,
          not_le_of_gt htgt, not_le_of_gt hugt]
    · have ht0' : 1 ≤ t0 := le_of_not_gt ht0
      refine ⟨(1 : ℝ) / 2, by norm_num, ?_⟩
      intro t u ht ht1 hu hu1
      have htt0 : t < t0 := lt_of_lt_of_le ht1 ht0'
      have hut0 : u < t0 := lt_of_lt_of_le hu1 ht0'
      rcases lt_or_gt_of_ne hc with hcneg | hcpos
      · have htgt : b < c * t := by
          have := mul_lt_mul_of_neg_left htt0 hcneg
          rwa [hmul] at this
        have hugt : b < c * u := by
          have := mul_lt_mul_of_neg_left hut0 hcneg
          rwa [hmul] at this
        cases strict <;> simp [not_lt_of_gt htgt, not_lt_of_gt hugt,
          not_le_of_gt htgt, not_le_of_gt hugt]
      · have htlt : c * t < b := by
          have := mul_lt_mul_of_pos_left htt0 hcpos
          rwa [hmul] at this
        have hult : c * u < b := by
          have := mul_lt_mul_of_pos_left hut0 hcpos
          rwa [hmul] at this
        cases strict <;> simp [htlt, hult, le_of_lt htlt, le_of_lt hult]

/-- All length-one row tests are constant on a left neighbourhood of 1. PROVED. -/
private theorem rows_const_left_one_v9r3
    (rows : List ((Fin 1 → ℝ) × ℝ × Bool)) :
    ∃ η : ℝ, 0 < η ∧
      ∀ t u : ℝ, 1 - η < t → t < 1 → 1 - η < u → u < 1 →
        ((∀ row ∈ rows,
            let α := row.1 0 * t
            if row.2.2 then α < row.2.1 else α ≤ row.2.1) ↔
          (∀ row ∈ rows,
            let α := row.1 0 * u
            if row.2.2 then α < row.2.1 else α ≤ row.2.1)) := by
  induction rows with
  | nil =>
    refine ⟨1, by norm_num, ?_⟩
    intro t u _ _ _ _
    simp
  | cons row rows ih =>
    obtain ⟨ηr, hηr, hr⟩ := affine_const_left_one_v9r3 (row.1 0) row.2.1 row.2.2
    obtain ⟨ηs, hηs, hs⟩ := ih
    refine ⟨min ηr ηs, lt_min hηr hηs, ?_⟩
    intro t u ht ht1 hu hu1
    have hηmin : min ηr ηs ≤ ηr := min_le_left _ _
    have hηmin' : min ηr ηs ≤ ηs := min_le_right _ _
    have htr : 1 - ηr < t := by linarith
    have hur : 1 - ηr < u := by linarith
    have hts : 1 - ηs < t := by linarith
    have hus : 1 - ηs < u := by linarith
    have hhead := hr t u htr ht1 hur hu1
    have htail := hs t u hts ht1 hus hu1
    constructor
    · intro h
      have hhd := h row (by simp)
      have htl : ∀ r ∈ rows,
          let α := r.1 0 * t
          if r.2.2 then α < r.2.1 else α ≤ r.2.1 :=
        fun r hr' => h r (List.mem_cons_of_mem _ hr')
      intro r hr'
      rcases List.mem_cons.mp hr' with hre | hr''
      · subst hre
        exact hhead.mp hhd
      · exact (htail.mp htl) r hr''
    · intro h
      have hhd := h row (by simp)
      have htl : ∀ r ∈ rows,
          let α := r.1 0 * u
          if r.2.2 then α < r.2.1 else α ≤ r.2.1 :=
        fun r hr' => h r (List.mem_cons_of_mem _ hr')
      intro r hr'
      rcases List.mem_cons.mp hr' with hre | hr''
      · subst hre
        exact hhead.mpr hhd
      · exact (htail.mpr htl) r hr''

/-- Eventually every index strictly below `x` in the reference window has exponent
in a prescribed left neighbourhood of 1. PROVED. -/
private theorem eventually_I1_ratio_near_one_v9r3 {η : ℝ} (hη : 0 < η) :
    ∀ᶠ x : ℝ in atTop,
      3 ≤ x ∧ 0 < Real.log x ∧
        ∀ k ∈ Finset.Ioc ⌊x - referenceWidth x⌋₊ ⌊x⌋₊,
          (k : ℝ) < x →
            1 - η < Real.log (k : ℝ) / Real.log x ∧
              Real.log (k : ℝ) / Real.log x < 1 := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  filter_upwards [eventually_ge_atTop (3 : ℝ),
    Real.tendsto_log_atTop.eventually_gt_atTop (Real.log 2 / η),
    Real.tendsto_log_atTop.eventually_gt_atTop (0 : ℝ)] with x hx3 hLη hL0
  refine ⟨hx3, hL0, ?_⟩
  intro k hk hklt
  obtain ⟨hk2, hhalf, _⟩ := I1_k_bounds_v9r3 hx3 hk
  have hk0 : (0 : ℝ) < k := by
    have : (2 : ℝ) ≤ k := by exact_mod_cast hk2
    linarith
  have hx1 : 1 < x := by linarith
  have hratio_lt : Real.log (k : ℝ) / Real.log x < 1 :=
    (div_lt_one hL0).mpr (Real.log_lt_log hk0 hklt)
  have hloghalf : Real.log (x / 2) < Real.log (k : ℝ) :=
    Real.log_lt_log (by linarith) hhalf
  have hxpos : 0 < x := by linarith
  have hlogdiv : Real.log (x / 2) = Real.log x - Real.log 2 :=
    Real.log_div hxpos.ne' (by norm_num)
  have hratio_gt : 1 - Real.log 2 / Real.log x <
      Real.log (k : ℝ) / Real.log x := by
    have hdiv : (Real.log x - Real.log 2) / Real.log x <
        Real.log (k : ℝ) / Real.log x := by
      rw [← hlogdiv]
      exact (div_lt_div_iff_of_pos_right hL0).mpr hloghalf
    have heq : (Real.log x - Real.log 2) / Real.log x =
        1 - Real.log 2 / Real.log x := by
      field_simp [hL0.ne']
    rwa [heq] at hdiv
  have hsmall : Real.log 2 / Real.log x < η := by
    rw [div_lt_iff₀ hL0]
    have := (div_lt_iff₀ hη).mp hLη
    linarith
  exact ⟨by linarith, hratio_lt⟩

/-- On the reference window, a one-prime cell count is eventually the prime indicator
or eventually zero, except possibly at the right endpoint. PROVED. -/
private theorem eventually_dim_one_dichotomy_v9r3 {δ : ℝ} (hδ : 0 < δ)
    (rows : List ((Fin 1 → ℝ) × ℝ × Bool)) :
    (∀ᶠ x : ℝ in atTop, ∀ k ∈ Finset.Ioc ⌊x - referenceWidth x⌋₊ ⌊x⌋₊,
        (k : ℝ) < x → primeCellCount 1 δ rows x k = 0) ∨
      (∀ᶠ x : ℝ in atTop, ∀ k ∈ Finset.Ioc ⌊x - referenceWidth x⌋₊ ⌊x⌋₊,
        (k : ℝ) < x → primeCellCount 1 δ rows x k = Decomp132.primeWeight k) := by
  obtain ⟨η, hη, hrows⟩ := rows_const_left_one_v9r3 rows
  by_cases hδ1 : δ < 1
  · let η' := min η ((1 - δ) / 2)
    have hη' : 0 < η' := lt_min hη (half_pos (sub_pos.mpr hδ1))
    have hη'δ : δ < 1 - η' := by
      have : η' ≤ (1 - δ) / 2 := min_le_right _ _
      linarith
    have hη'η : η' ≤ η := min_le_left _ _
    let tstar := 1 - η' / 2
    have htstar1 : tstar < 1 := by dsimp [tstar]; linarith
    have htstar0 : 1 - η < tstar := by
      dsimp [tstar]
      linarith
    have hlarge := eventually_I1_ratio_near_one_v9r3 hη'
    by_cases hhold :
        δ ≤ tstar ∧
          (∀ row ∈ rows,
            let α := row.1 0 * tstar
            if row.2.2 then α < row.2.1 else α ≤ row.2.1)
    · right
      filter_upwards [hlarge, eventually_ge_atTop (3 : ℝ)] with x hx hx3 k hk hklt
      obtain ⟨_, hL0, hratio⟩ := hx
      obtain ⟨hlo, hhi⟩ := hratio k hk hklt
      have hloη : 1 - η < Real.log (k : ℝ) / Real.log x := by linarith
      obtain ⟨hk2, _, _⟩ := I1_k_bounds_v9r3 hx3 hk
      have hx1 : 1 < x := by linarith
      have hrows_eq := hrows (Real.log (k : ℝ) / Real.log x) tstar hloη hhi htstar0 htstar1
      have hcell := primeCellCount_one_eq_ite_v9r3 (δ := δ) hx1 rows hk2
      by_cases hp : k.Prime
      · have hδk' : δ ≤ Real.log (k : ℝ) / Real.log x := by
          have : δ < 1 - η' := hη'δ
          linarith
        have hrows_k := hrows_eq.mpr hhold.2
        rw [hcell, if_pos ⟨hp, hδk', hrows_k⟩]
        simp [Decomp132.primeWeight, hp]
      · rw [hcell, if_neg]
        · simp [Decomp132.primeWeight, hp]
        · intro h
          exact hp h.1
    · left
      filter_upwards [hlarge, eventually_ge_atTop (3 : ℝ)] with x hx hx3 k hk hklt
      obtain ⟨_, hL0, hratio⟩ := hx
      obtain ⟨hlo, hhi⟩ := hratio k hk hklt
      have hloη : 1 - η < Real.log (k : ℝ) / Real.log x := by linarith
      obtain ⟨hk2, _, _⟩ := I1_k_bounds_v9r3 hx3 hk
      have hx1 : 1 < x := by linarith
      have hrows_eq := hrows (Real.log (k : ℝ) / Real.log x) tstar hloη hhi htstar0 htstar1
      have hcell := primeCellCount_one_eq_ite_v9r3 (δ := δ) hx1 rows hk2
      rw [hcell, if_neg]
      intro h
      apply hhold
      refine ⟨?_, hrows_eq.mp h.2.2⟩
      dsimp [tstar]
      linarith [hη'δ]
  · left
    have hδge : 1 ≤ δ := le_of_not_gt hδ1
    filter_upwards [eventually_ge_atTop (3 : ℝ),
      Real.tendsto_log_atTop.eventually_gt_atTop (0 : ℝ)] with x hx3 hL0 k hk hklt
    obtain ⟨hk2, _, _⟩ := I1_k_bounds_v9r3 hx3 hk
    have hx1 : 1 < x := by linarith
    have hk0 : (0 : ℝ) < k := by
      have : (2 : ℝ) ≤ k := by exact_mod_cast hk2
      linarith
    have hratio_lt : Real.log (k : ℝ) / Real.log x < 1 :=
      (div_lt_one hL0).mpr (Real.log_lt_log hk0 hklt)
    have hcell := primeCellCount_one_eq_ite_v9r3 (δ := δ) hx1 rows hk2
    rw [hcell, if_neg]
    intro h
    linarith [h.2.1, hratio_lt, hδge]

/-- The reciprocal reference width beats every logarithmic power. PROVED. -/
private theorem eventually_inv_width_le_v9r3 {A : ℝ} (_hA : 0 < A) :
    ∀ᶠ x : ℝ in atTop, 1 / referenceWidth x ≤ Real.log x ^ (-A) := by
  have hY : ∀ᶠ x : ℝ in atTop, Real.sqrt x ≤ referenceWidth x := by
    filter_upwards [eventually_ge_atTop (Real.exp 64),
      Real.tendsto_log_atTop.eventually_ge_atTop (64 : ℝ)] with x hx hxL
    have hx0 : 0 < x := lt_of_lt_of_le (Real.exp_pos _) hx
    have hL0 : 0 ≤ Real.log x := by linarith
    have hpow : (6 : ℝ) ≤ Real.log x ^ (2 / 3 : ℝ) := by
      have : (64 : ℝ) ^ (2 / 3 : ℝ) ≤ Real.log x ^ (2 / 3 : ℝ) :=
        Real.rpow_le_rpow (by norm_num) hxL (by norm_num)
      have h64 : (64 : ℝ) ^ (2 / 3 : ℝ) = 16 := by
        rw [show (64 : ℝ) = (4 : ℝ) ^ 3 by norm_num, ← Real.rpow_natCast,
          ← Real.rpow_mul (by norm_num)]
        norm_num
      linarith
    have hsplit : Real.log x = Real.log x ^ (1 / 3 : ℝ) * Real.log x ^ (2 / 3 : ℝ) := by
      rw [← Real.rpow_add (by linarith : 0 < Real.log x)]
      norm_num
    have hcmp : 3 * Real.log x ^ (1 / 3 : ℝ) ≤ Real.log x / 2 := by
      have hpos : 0 ≤ Real.log x ^ (1 / 3 : ℝ) := Real.rpow_nonneg hL0 _
      nlinarith [hpow, hsplit, hpos]
    have hexp : Real.exp (3 * Real.log x ^ (1 / 3 : ℝ)) ≤ Real.sqrt x := by
      have : Real.sqrt x = Real.exp (Real.log x / 2) := by
        rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hx0]
        ring_nf
      rw [this]
      exact Real.exp_le_exp.mpr hcmp
    unfold referenceWidth
    have : Real.sqrt x ≤ x * Real.exp (-3 * Real.log x ^ (1 / 3 : ℝ)) := by
      have hsqrt : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx0
      have hxeq : x = Real.sqrt x * Real.sqrt x := (Real.mul_self_sqrt hx0.le).symm
      rw [show -3 * Real.log x ^ (1 / 3 : ℝ) =
          -(3 * Real.log x ^ (1 / 3 : ℝ)) by ring, Real.exp_neg, ← div_eq_mul_inv]
      refine (le_div_iff₀ (Real.exp_pos _)).mpr ?_
      calc Real.sqrt x * Real.exp (3 * Real.log x ^ (1 / 3 : ℝ))
          ≤ Real.sqrt x * Real.sqrt x :=
            mul_le_mul_of_nonneg_left hexp (Real.sqrt_nonneg _)
        _ = x := hxeq.symm
    exact this
  have hsmall : ∀ᶠ x : ℝ in atTop, Real.log x ^ A ≤ Real.sqrt x := by
    have ho := isLittleO_log_rpow_rpow_atTop A (by norm_num : (0 : ℝ) < 1 / 2)
    have := ho.eventuallyLE
    filter_upwards [this, eventually_gt_atTop (1 : ℝ)] with x hx hx1
    have hsqrt : Real.sqrt x = x ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow x
    have hlog : 0 ≤ Real.log x := Real.log_nonneg hx1.le
    have : |Real.log x ^ A| ≤ |x ^ (1 / 2 : ℝ)| := by
      simpa [Real.norm_eq_abs] using hx
    have hLpow : 0 ≤ Real.log x ^ A := Real.rpow_nonneg hlog _
    have hxpow : 0 ≤ x ^ (1 / 2 : ℝ) := Real.rpow_nonneg (by linarith) _
    rw [abs_of_nonneg hLpow, abs_of_nonneg hxpow] at this
    rwa [hsqrt]
  filter_upwards [hY, hsmall, eventually_gt_atTop (1 : ℝ)] with x hYx hsm hx1
  have hx0 : 0 < x := by linarith
  have hYpos : 0 < referenceWidth x := by
    unfold referenceWidth
    positivity
  have hL0 : 0 < Real.log x := Real.log_pos hx1
  have hsqrtpos : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx0
  have h1 : 1 / referenceWidth x ≤ 1 / Real.sqrt x :=
    one_div_le_one_div_of_le hsqrtpos hYx
  have h2 : 1 / Real.sqrt x ≤ Real.log x ^ (-A) := by
    have hpowpos : 0 < Real.log x ^ A := Real.rpow_pos_of_pos hL0 _
    have : Real.log x ^ A ≤ Real.sqrt x := hsm
    have := one_div_le_one_div_of_le hpowpos this
    rwa [Real.rpow_neg hL0.le, ← one_div]
  exact h1.trans h2

/-- A nonnegative coefficient bounded by a constant on the window has small average
when its sum is small. PROVED. -/
private theorem norm_referenceAverage_le_sum_v9r3
    {a : ℝ → ℕ → ℝ} {x B : ℝ} (hx : 3 ≤ x)
    (hnn : ∀ k ∈ Finset.Ioc ⌊x - referenceWidth x⌋₊ ⌊x⌋₊, 0 ≤ a x k)
    (hsum : (∑ k ∈ Finset.Ioc ⌊x - referenceWidth x⌋₊ ⌊x⌋₊, a x k) ≤ B)
    {q : ℕ} (χ : DirichletCharacter ℂ q) :
    ‖referenceAverage a x χ‖ ≤ B / referenceWidth x := by
  have hx0 : 0 < x := by linarith
  have hYpos : 0 < referenceWidth x := by
    unfold referenceWidth
    positivity
  unfold referenceAverage
  rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hYpos]
  refine div_le_div_of_nonneg_right ?_ hYpos.le
  refine (norm_sum_le _ _).trans ?_
  have hterm : ∀ k ∈ Finset.Ioc ⌊x - referenceWidth x⌋₊ ⌊x⌋₊,
      ‖(a x k : ℂ) * χ (k : ZMod q)‖ ≤ a x k := by
    intro k hk
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hnn k hk)]
    exact mul_le_of_le_one_right (hnn k hk) (DirichletCharacter.norm_le_one χ _)
  exact (Finset.sum_le_sum hterm).trans hsum

/-- Two families that agree below the right endpoint have averages differing by at most
one over the width, if both take values in the unit interval. PROVED. -/
private theorem referenceAverage_diff_le_inv_width_v9r3
    {a b : ℝ → ℕ → ℝ} {x : ℝ} (hx : 3 ≤ x)
    (heq : ∀ k ∈ Finset.Ioc ⌊x - referenceWidth x⌋₊ ⌊x⌋₊,
      (k : ℝ) < x → a x k = b x k)
    (ha : ∀ k ∈ Finset.Ioc ⌊x - referenceWidth x⌋₊ ⌊x⌋₊, 0 ≤ a x k ∧ a x k ≤ 1)
    (hb : ∀ k ∈ Finset.Ioc ⌊x - referenceWidth x⌋₊ ⌊x⌋₊, 0 ≤ b x k ∧ b x k ≤ 1)
    {q : ℕ} (χ : DirichletCharacter ℂ q) :
    ‖referenceAverage a x χ - referenceAverage b x χ‖ ≤ 1 / referenceWidth x := by
  have hx0 : 0 < x := by linarith
  have hYpos : 0 < referenceWidth x := by
    unfold referenceWidth
    positivity
  unfold referenceAverage
  rw [← sub_div, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hYpos]
  refine div_le_div_of_nonneg_right ?_ hYpos.le
  rw [← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  let W := Finset.Ioc ⌊x - referenceWidth x⌋₊ ⌊x⌋₊
  by_cases hxnat : (⌊x⌋₊ : ℝ) = x
  · have hxmem : ⌊x⌋₊ ∈ W := by
      refine Finset.mem_Ioc.mpr ⟨?_, le_rfl⟩
      have hwidth := referenceWidth_lt_half_x hx
      have : x - referenceWidth x < (⌊x⌋₊ : ℝ) := by
        rw [hxnat]
        linarith
      exact (Nat.floor_lt (by
        have : 0 ≤ x - referenceWidth x := by linarith
        exact this)).mpr this
    have h0 : ∀ k ∈ W.erase ⌊x⌋₊,
        ‖(a x k : ℂ) * χ (k : ZMod q) - (b x k : ℂ) * χ (k : ZMod q)‖ = 0 := by
      intro k hk
      have hkW : k ∈ W := Finset.mem_of_mem_erase hk
      have hkne : k ≠ ⌊x⌋₊ := Finset.ne_of_mem_erase hk
      have hklt : (k : ℝ) < x := by
        have hkle : k ≤ ⌊x⌋₊ := (Finset.mem_Ioc.mp hkW).2
        have hklt' : k < ⌊x⌋₊ := Nat.lt_of_le_of_ne hkle hkne
        have : (k : ℝ) < (⌊x⌋₊ : ℝ) := by exact_mod_cast hklt'
        rwa [hxnat] at this
      rw [heq k hkW hklt]
      simp
    have hend :
        ‖(a x ⌊x⌋₊ : ℂ) * χ (⌊x⌋₊ : ZMod q) -
            (b x ⌊x⌋₊ : ℂ) * χ (⌊x⌋₊ : ZMod q)‖ ≤ 1 := by
      have ha' := ha ⌊x⌋₊ hxmem
      have hb' := hb ⌊x⌋₊ hxmem
      have hχ := DirichletCharacter.norm_le_one χ (⌊x⌋₊ : ZMod q)
      have hmul : ‖((a x ⌊x⌋₊ - b x ⌊x⌋₊ : ℝ) : ℂ) * χ (⌊x⌋₊ : ZMod q)‖ ≤
          |a x ⌊x⌋₊ - b x ⌊x⌋₊| := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        exact mul_le_of_le_one_right (abs_nonneg _) hχ
      have habs : |a x ⌊x⌋₊ - b x ⌊x⌋₊| ≤ 1 := by
        rw [abs_le]
        constructor <;> linarith [ha'.1, ha'.2, hb'.1, hb'.2]
      have heqmul :
          (a x ⌊x⌋₊ : ℂ) * χ (⌊x⌋₊ : ZMod q) -
              (b x ⌊x⌋₊ : ℂ) * χ (⌊x⌋₊ : ZMod q) =
            ((a x ⌊x⌋₊ - b x ⌊x⌋₊ : ℝ) : ℂ) * χ (⌊x⌋₊ : ZMod q) := by
        push_cast
        ring
      rw [heqmul]
      exact hmul.trans habs
    have hsplit :
        ∑ k ∈ W, ‖(a x k : ℂ) * χ (k : ZMod q) - (b x k : ℂ) * χ (k : ZMod q)‖ ≤ 1 := by
      rw [← Finset.sum_erase_add _ _ hxmem, Finset.sum_eq_zero h0, zero_add]
      exact hend
    simpa [W] using hsplit
  · have hlt : ∀ k ∈ W, (k : ℝ) < x := by
      intro k hk
      have hkle : k ≤ ⌊x⌋₊ := (Finset.mem_Ioc.mp hk).2
      have : (k : ℝ) ≤ (⌊x⌋₊ : ℝ) := by exact_mod_cast hkle
      have hfloor : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le (by linarith)
      have hne : (⌊x⌋₊ : ℝ) ≠ x := hxnat
      have : (⌊x⌋₊ : ℝ) < x := lt_of_le_of_ne hfloor hne
      linarith
    have h0 : ∀ k ∈ W,
        ‖(a x k : ℂ) * χ (k : ZMod q) - (b x k : ℂ) * χ (k : ZMod q)‖ = 0 := by
      intro k hk
      rw [heq k hk (hlt k hk)]
      simp
    have hsum0 :
        ∑ k ∈ W, ‖(a x k : ℂ) * χ (k : ZMod q) - (b x k : ℂ) * χ (k : ZMod q)‖ = 0 :=
      Finset.sum_eq_zero h0
    simpa [W, hsum0] using (by norm_num : (0 : ℝ) ≤ 1)

/-- A length-one cell count takes values in the unit interval on the window. PROVED. -/
private theorem primeCellCount_one_mem_unit_v9r3
    {δ x : ℝ} (hx : 3 ≤ x) (rows : List ((Fin 1 → ℝ) × ℝ × Bool)) {k : ℕ}
    (hk : k ∈ Finset.Ioc ⌊x - referenceWidth x⌋₊ ⌊x⌋₊) :
    0 ≤ primeCellCount 1 δ rows x k ∧ primeCellCount 1 δ rows x k ≤ 1 := by
  obtain ⟨hk2, _, _⟩ := I1_k_bounds_v9r3 hx hk
  have hx1 : 1 < x := by linarith
  rw [primeCellCount_one_eq_ite_v9r3 hx1 rows hk2]
  split_ifs <;> simp

/-- The prime indicator takes values in the unit interval. PROVED. -/
private theorem primeWeight_mem_unit_v9r3 (k : ℕ) :
    0 ≤ Decomp132.primeWeight k ∧ Decomp132.primeWeight k ≤ 1 := by
  unfold Decomp132.primeWeight
  split_ifs <;> simp

/-- If a one-prime cell vanishes below the right endpoint, the window sum is at most one.
PROVED. -/
private theorem dim_one_sum_le_one_of_vanish_v9r3
    {δ x : ℝ} (hx : 3 ≤ x) (rows : List ((Fin 1 → ℝ) × ℝ × Bool))
    (hvan : ∀ k ∈ Finset.Ioc ⌊x - referenceWidth x⌋₊ ⌊x⌋₊,
      (k : ℝ) < x → primeCellCount 1 δ rows x k = 0) :
    (∑ k ∈ Finset.Ioc ⌊x - referenceWidth x⌋₊ ⌊x⌋₊,
      primeCellCount 1 δ rows x k) ≤ 1 := by
  let W := Finset.Ioc ⌊x - referenceWidth x⌋₊ ⌊x⌋₊
  by_cases hxnat : (⌊x⌋₊ : ℝ) = x
  · have hxmem : ⌊x⌋₊ ∈ W := by
      refine Finset.mem_Ioc.mpr ⟨?_, le_rfl⟩
      have hwidth := referenceWidth_lt_half_x hx
      have hYpos : 0 < referenceWidth x := by
        unfold referenceWidth
        positivity
      have hx0 : 0 ≤ x - referenceWidth x := by linarith
      have : x - referenceWidth x < (⌊x⌋₊ : ℝ) := by
        rw [hxnat]; linarith
      exact (Nat.floor_lt hx0).mpr this
    have hrest : ∀ k ∈ W.erase ⌊x⌋₊, primeCellCount 1 δ rows x k = 0 := by
      intro k hk
      have hkW : k ∈ W := Finset.mem_of_mem_erase hk
      have hkne : k ≠ ⌊x⌋₊ := Finset.ne_of_mem_erase hk
      have hkle : k ≤ ⌊x⌋₊ := (Finset.mem_Ioc.mp hkW).2
      have hkltn : k < ⌊x⌋₊ := Nat.lt_of_le_of_ne hkle hkne
      have hklt : (k : ℝ) < x := by
        have : (k : ℝ) < (⌊x⌋₊ : ℝ) := by exact_mod_cast hkltn
        rwa [hxnat] at this
      exact hvan k hkW hklt
    have hend := (primeCellCount_one_mem_unit_v9r3 (δ := δ) hx rows hxmem).2
    calc
      ∑ k ∈ W, primeCellCount 1 δ rows x k
          = (∑ k ∈ W.erase ⌊x⌋₊, primeCellCount 1 δ rows x k) +
            primeCellCount 1 δ rows x ⌊x⌋₊ := by
            rw [← Finset.sum_erase_add _ _ hxmem]
      _ = 0 + primeCellCount 1 δ rows x ⌊x⌋₊ := by
            rw [Finset.sum_eq_zero hrest]
      _ ≤ 1 := by linarith
  · have h0 : ∀ k ∈ W, primeCellCount 1 δ rows x k = 0 := by
      intro k hk
      have hkle : k ≤ ⌊x⌋₊ := (Finset.mem_Ioc.mp hk).2
      have hfloor : (⌊x⌋₊ : ℝ) < x :=
        lt_of_le_of_ne (Nat.floor_le (by linarith)) hxnat
      have hklt : (k : ℝ) < x :=
        lt_of_le_of_lt (by exact_mod_cast hkle) hfloor
      exact hvan k hk hklt
    simp [W, Finset.sum_eq_zero h0]

/-- LEAF: zero-dimensional cell count identity. For dimension zero the only
divisor tuple is the empty tuple with product one, so the cell count vanishes
at every index other than one. -/
theorem leaf_cell_principal_upper_zero_dim_count
    {δ : ℝ} (rows : List ((Fin 0 → ℝ) × ℝ × Bool)) (x : ℝ)
    {k : ℕ} (hk : k ≠ 1) :
    primeCellCount 0 δ rows x k = 0 := by
  unfold primeCellCount
  have hzero : ((Fintype.piFinset fun _ : Fin 0 => k.divisors).filter
      (fun p : Fin 0 → ℕ =>
        (∏ i, p i) = k ∧
        (∀ i, (p i).Prime ∧ δ ≤ Real.log (p i : ℝ) / Real.log x) ∧
        (∀ row ∈ rows,
          let α := ∑ i, row.1 i * (Real.log (p i : ℝ) / Real.log x)
          if row.2.2 then α < row.2.1 else α ≤ row.2.1))).card = 0 := by
    apply Finset.card_eq_zero.mpr
    apply Finset.filter_eq_empty_iff.mpr
    intro p hp hpass
    apply hk
    have h := hpass.1
    simpa using h.symm
  rw [hzero]
  simp

/-- LEAF: zero-mass identity in the exponent-sum overflow regime. When the sum
of the minimum exponents is at least one, the left-section simplex has no
point, so the cell mass is zero. -/
theorem leaf_cell_principal_upper_mass_zero
    (r : ℕ) {δ : ℝ} (hδ : 0 < δ)
    (rows : List ((Fin r → ℝ) × ℝ × Bool))
    (hprod : 1 ≤ (r : ℝ) * δ) :
    cellMass r δ rows = 0 := by
  cases r with
  | zero => simp [cellMass]
  | succ d =>
    change (∫ a in {a : Fin d → ℝ | ∃ η : ℝ, 0 < η ∧ ∀ u : ℝ, 0 < u → u < η →
        let α := Fin.snoc (α := fun _ => ℝ) a (1 - (∑ i, a i) - u)
        (∀ i, δ ≤ α i) ∧ (∀ row ∈ rows,
          let value := ∑ i, row.1 i * α i
          if row.2.2 then value < row.2.1 else value ≤ row.2.1)},
      max 0 (1 / ((∏ i, a i) * (1 - ∑ i, a i)))) = 0
    have hset : {a : Fin d → ℝ | ∃ η : ℝ, 0 < η ∧ ∀ u : ℝ, 0 < u → u < η →
        let α := Fin.snoc (α := fun _ => ℝ) a (1 - (∑ i, a i) - u)
        (∀ i, δ ≤ α i) ∧ (∀ row ∈ rows,
          let value := ∑ i, row.1 i * α i
          if row.2.2 then value < row.2.1 else value ≤ row.2.1)} = ∅ := by
      ext a
      simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨η, hη, h⟩
      have hc := h (η / 2) (by linarith) (by linarith)
      have hsumδ : (∑ _i : Fin (d + 1), δ) ≤
          ∑ i : Fin (d + 1),
            Fin.snoc (α := fun _ => ℝ) a (1 - (∑ i, a i) - η / 2) i := by
        apply Finset.sum_le_sum
        intro i _
        exact hc.1 i
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsumδ
      have hsumα : (∑ i : Fin (d + 1),
          Fin.snoc (α := fun _ => ℝ) a (1 - (∑ i, a i) - η / 2) i) = 1 - η / 2 := by
        rw [Fin.sum_univ_castSucc]
        simp
        ring
      rw [hsumα] at hsumδ
      have hprod' : (1 : ℝ) ≤ ((d + 1 : ℕ) : ℝ) * δ := by simpa using hprod
      linarith
    rw [hset]
    simp

/-- If the exponent budget is exactly one, a nonzero cell count forces the product
index to equal x. -/
private theorem eq_of_primeCellCount_ne_zero_v9r3
    {r : ℕ} {δ x : ℝ} (hx : 1 < x)
    {rows : List ((Fin r → ℝ) × ℝ × Bool)} {k : ℕ}
    (hEq : (r : ℝ) * δ = 1)
    (hk : k ∈ Finset.Ioc ⌊x - referenceWidth x⌋₊ ⌊x⌋₊)
    (hne : primeCellCount r δ rows x k ≠ 0) : (k : ℝ) = x := by
  have hL : 0 < Real.log x := Real.log_pos hx
  have hx0 : 0 < x := by linarith
  unfold primeCellCount at hne
  set F := (Fintype.piFinset fun _ : Fin r => k.divisors).filter
    (fun p : Fin r → ℕ =>
      (∏ i, p i) = k ∧
      (∀ i, (p i).Prime ∧ δ ≤ Real.log (p i : ℝ) / Real.log x) ∧
      (∀ row ∈ rows,
        let α := ∑ i, row.1 i * (Real.log (p i : ℝ) / Real.log x)
        if row.2.2 then α < row.2.1 else α ≤ row.2.1)) with hFdef
  have hcardpos : 0 < F.card := by
    have hpos : (0 : ℝ) < (F.card : ℝ) := lt_of_le_of_ne (Nat.cast_nonneg _) (Ne.symm hne)
    exact_mod_cast hpos
  obtain ⟨p, hp⟩ := Finset.card_pos.mp hcardpos
  have hpass := (Finset.mem_filter.mp hp).2
  have hprod : (∏ i, p i) = k := hpass.1
  have hpdata := hpass.2.1
  have hkposnat : 0 < k := by
    rw [← hprod]
    exact Finset.prod_pos fun i _ => (hpdata i).1.pos
  have hkpos : 0 < (k : ℝ) := by exact_mod_cast hkposnat
  have hk2 : (k : ℝ) ≤ x := by
    have hkle : k ≤ ⌊x⌋₊ := (Finset.mem_Ioc.mp hk).2
    exact (Nat.cast_le.mpr hkle).trans (Nat.floor_le hx0.le)
  have hlogeq : Real.log (k : ℝ) = ∑ i : Fin r, Real.log (p i : ℝ) := by
    rw [← hprod, Nat.cast_prod, Real.log_prod]
    intro i _
    exact_mod_cast (hpdata i).1.ne_zero
  have hsum_le : (r : ℝ) * δ ≤ Real.log (k : ℝ) / Real.log x := by
    have hs := Finset.sum_le_sum (s := Finset.univ)
      (fun i _ => (hpdata i).2)
    rw [← Finset.sum_div, ← hlogeq] at hs
    simpa [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using hs
  have hratio_ge : 1 ≤ Real.log (k : ℝ) / Real.log x := by
    rwa [hEq] at hsum_le
  have hlogk_ge : Real.log x ≤ Real.log (k : ℝ) := by
    have := (le_div_iff₀ hL).mp hratio_ge
    simpa using this
  have hlogk_le : Real.log (k : ℝ) ≤ Real.log x := Real.log_le_log hkpos hk2
  have hlogk_eq : Real.log (k : ℝ) = Real.log x := le_antisymm hlogk_le hlogk_ge
  by_contra hne'
  have hlt : (k : ℝ) < x := lt_of_le_of_ne hk2 hne'
  have := Real.log_lt_log hkpos hlt
  linarith

/-- Under the exact exponent budget one, a fixed product index has at most one
valid ordered prime tuple. -/
private theorem primeCellCount_le_one_of_cast_eq_v9r3
    {r : ℕ} {δ x : ℝ} (hx : 1 < x)
    {rows : List ((Fin r → ℝ) × ℝ × Bool)} {k : ℕ}
    (hEq : (r : ℝ) * δ = 1) (hkx : (k : ℝ) = x) :
    primeCellCount r δ rows x k ≤ 1 := by
  classical
  have hL : 0 < Real.log x := Real.log_pos hx
  unfold primeCellCount
  set F := (Fintype.piFinset fun _ : Fin r => k.divisors).filter
    (fun p : Fin r → ℕ =>
      (∏ i, p i) = k ∧
      (∀ i, (p i).Prime ∧ δ ≤ Real.log (p i : ℝ) / Real.log x) ∧
      (∀ row ∈ rows,
        let α := ∑ i, row.1 i * (Real.log (p i : ℝ) / Real.log x)
        if row.2.2 then α < row.2.1 else α ≤ row.2.1)) with hFdef
  have hterm_eq : ∀ (q : Fin r → ℕ), (∏ j, q j) = k →
      (∀ j, (q j).Prime ∧ δ ≤ Real.log (q j : ℝ) / Real.log x) →
      ∀ j, Real.log (q j : ℝ) = δ * Real.log x := by
    intro q hprod hq j
    have hlogk : Real.log (k : ℝ) = ∑ t : Fin r, Real.log (q t : ℝ) := by
      rw [← hprod, Nat.cast_prod, Real.log_prod]
      intro t _
      exact_mod_cast (hq t).1.ne_zero
    have hsum_ratio : (∑ t : Fin r, Real.log (q t : ℝ) / Real.log x) = 1 := by
      rw [← Finset.sum_div, ← hlogk, hkx]
      field_simp [hL.ne']
    have hsumδ : (∑ _t : Fin r, δ) = 1 := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      exact hEq
    have hnonneg : ∀ t ∈ (Finset.univ : Finset (Fin r)),
        0 ≤ Real.log (q t : ℝ) / Real.log x - δ := by
      intro t _
      exact sub_nonneg.mpr (hq t).2
    have hsumzero : (∑ t : Fin r,
        (Real.log (q t : ℝ) / Real.log x - δ)) = 0 := by
      rw [Finset.sum_sub_distrib, hsum_ratio, hsumδ]
      ring
    have hz := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hsumzero j (Finset.mem_univ j)
    have hjeq : Real.log (q j : ℝ) / Real.log x = δ := by linarith
    rw [div_eq_iff hL.ne'] at hjeq
    exact hjeq
  by_cases hne : F.Nonempty
  · obtain ⟨p0, hp0⟩ := hne
    have hall : ∀ p ∈ F, p = p0 := by
      intro p hp
      have hpp := (Finset.mem_filter.mp hp).2
      have hp0p := (Finset.mem_filter.mp hp0).2
      funext i
      have hlogp := hterm_eq p hpp.1 hpp.2.1 i
      have hlog0 := hterm_eq p0 hp0p.1 hp0p.2.1 i
      have hposp : 0 < (p i : ℝ) := by exact_mod_cast (hpp.2.1 i).1.pos
      have hpos0 : 0 < (p0 i : ℝ) := by exact_mod_cast (hp0p.2.1 i).1.pos
      have hlogeq : Real.log (p i : ℝ) = Real.log (p0 i : ℝ) := by
        rw [hlogp, hlog0]
      have hcast := Real.log_injOn_pos (Set.mem_Ioi.mpr hposp) (Set.mem_Ioi.mpr hpos0) hlogeq
      exact_mod_cast hcast
    have hsub : F ⊆ {p0} := by
      intro p hp
      simp [hall p hp]
    have hcard : F.card ≤ 1 := by
      calc
        F.card ≤ ({p0} : Finset (Fin r → ℕ)).card := Finset.card_le_card hsub
        _ = 1 := Finset.card_singleton p0
    exact_mod_cast hcard
  · have hempty : F = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
    change (F.card : ℝ) ≤ 1
    rw [hempty, Finset.card_empty]
    norm_num

/-- LEAF: mass-zero overflow window upper estimate. When the sum of the minimum
exponents is at least one, the window average of the affine cell count is at
most a constant times every negative power of log x. -/
theorem leaf_cell_principal_upper_mass_zero_window
    (r : ℕ) {δ : ℝ} (hδ : 0 < δ)
    (rows : List ((Fin r → ℝ) × ℝ × Bool))
    (hprod : 1 ≤ (r : ℝ) * δ) :
    ∀ A : ℝ, 0 < A → ∃ C X : ℝ, ∀ x : ℝ, X ≤ x →
      (∑ k ∈ Finset.Ioc ⌊x - referenceWidth x⌋₊ ⌊x⌋₊,
          primeCellCount r δ rows x k) / referenceWidth x ≤
        C * Real.log x ^ (-A) := by
  intro A hA
  obtain ⟨Xinv, hXinv⟩ := eventually_atTop.mp (eventually_inv_width_le_v9r3 hA)
  refine ⟨1, max Xinv 4, ?_⟩
  intro x hx
  have hx4 : 4 ≤ x := (le_max_right _ _).trans hx
  have hxX : Xinv ≤ x := (le_max_left _ _).trans hx
  have hx1 : 1 < x := by linarith
  have hx0 : 0 < x := by linarith
  have hYpos : 0 < referenceWidth x := referenceWidth_pos hx0
  have hinv : 1 / referenceWidth x ≤ Real.log x ^ (-A) := hXinv x hxX
  let W := Finset.Ioc ⌊x - referenceWidth x⌋₊ ⌊x⌋₊
  suffices hsumle : (∑ k ∈ W, primeCellCount r δ rows x k) ≤ 1 by
    calc
      (∑ k ∈ Finset.Ioc ⌊x - referenceWidth x⌋₊ ⌊x⌋₊,
          primeCellCount r δ rows x k) / referenceWidth x
          = (∑ k ∈ W, primeCellCount r δ rows x k) / referenceWidth x := rfl
      _ ≤ 1 / referenceWidth x := div_le_div_of_nonneg_right hsumle hYpos.le
      _ ≤ Real.log x ^ (-A) := hinv
      _ = 1 * Real.log x ^ (-A) := by ring
  cases r with
  | zero =>
    have hcon : (1 : ℝ) ≤ (0 : ℝ) * δ := by simpa using hprod
    norm_num at hcon
  | succ d =>
    by_cases hstrict : (1 : ℝ) < ((d + 1 : ℕ) : ℝ) * δ
    · have hsum0 : (∑ k ∈ W, primeCellCount (d + 1) δ rows x k) = 0 := by
        apply Finset.sum_eq_zero
        intro k hk
        have hk2 : (k : ℝ) ≤ x := by
          have hkle : k ≤ ⌊x⌋₊ := (Finset.mem_Ioc.mp hk).2
          exact (Nat.cast_le.mpr hkle).trans (Nat.floor_le hx0.le)
        exact primeCellCount_zero_of_exponent_sum_gt_one rows hx1 hstrict hk2
      rw [hsum0]
      norm_num
    · have hEq : (((d + 1 : ℕ) : ℝ) * δ) = 1 :=
        le_antisymm (le_of_not_gt hstrict) (by simpa using hprod)
      let f : ℕ → ℝ := fun k => primeCellCount (d + 1) δ rows x k
      let S := W.filter (fun k => f k ≠ 0)
      have hS_cast : ∀ k ∈ S, (k : ℝ) = x := by
        intro k hk
        have hkW := (Finset.mem_filter.mp hk).1
        have hkf := (Finset.mem_filter.mp hk).2
        exact eq_of_primeCellCount_ne_zero_v9r3 hx1 hEq hkW hkf
      have hterm_le : ∀ k ∈ S, f k ≤ 1 := by
        intro k hk
        have hkf := (Finset.mem_filter.mp hk).2
        exact primeCellCount_le_one_of_cast_eq_v9r3 hx1 hEq (hS_cast k hk)
      have hsum_eq : (∑ k ∈ W, f k) = (∑ k ∈ S, f k) := by
        symm
        apply Finset.sum_subset (Finset.filter_subset _ _)
        intro k hkW hknot
        by_contra hnf
        exact hknot (Finset.mem_filter.mpr ⟨hkW, hnf⟩)
      have hScard : S.card ≤ 1 := by
        by_cases hne : S.Nonempty
        · obtain ⟨k0, hk0⟩ := hne
          have hall : ∀ k ∈ S, k = k0 := by
            intro k hk
            have h1 := hS_cast k hk
            have h2 := hS_cast k0 hk0
            exact_mod_cast (by linarith : (k : ℝ) = (k0 : ℝ))
          have hsub : S ⊆ {k0} := by
            intro k hk
            simp [hall k hk]
          calc
            S.card ≤ ({k0} : Finset ℕ).card := Finset.card_le_card hsub
            _ = 1 := Finset.card_singleton k0
        · have hempty : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
          rw [hempty]
          simp
      have hsumS_le : (∑ k ∈ S, f k) ≤ 1 := by
        calc
          (∑ k ∈ S, f k) ≤ ∑ k ∈ S, (1 : ℝ) := Finset.sum_le_sum hterm_le
          _ = (S.card : ℝ) := by simp
          _ ≤ 1 := by exact_mod_cast hScard
      change (∑ k ∈ W, f k) ≤ 1
      rw [hsum_eq]
      exact hsumS_le

/-- The one-dimensional cell mass is one or zero depending on the left-limit
condition at exponent one. -/
private theorem cellMass_one_eq_ite_of_const_v9r3 (δ : ℝ)
    (rows : List ((Fin 1 → ℝ) × ℝ × Bool)) (η : ℝ) (hη : 0 < η)
    (hconst : ∀ t u : ℝ, 1 - η < t → t < 1 → 1 - η < u → u < 1 →
      ((∀ row ∈ rows,
          let α := row.1 0 * t
          if row.2.2 then α < row.2.1 else α ≤ row.2.1) ↔
        (∀ row ∈ rows,
          let α := row.1 0 * u
          if row.2.2 then α < row.2.1 else α ≤ row.2.1))) :
    cellMass 1 δ rows =
      if δ < 1 ∧ (∀ row ∈ rows,
          let α := row.1 0 * (1 - η / 2)
          if row.2.2 then α < row.2.1 else α ≤ row.2.1)
        then 1 else 0 := by
  let P : Prop := δ < 1 ∧ (∀ row ∈ rows,
          let α := row.1 0 * (1 - η / 2)
          if row.2.2 then α < row.2.1 else α ≤ row.2.1)
  change cellMass 1 δ rows = if P then 1 else 0
  have hSmem : ∀ a : Fin 0 → ℝ,
      (∃ η0 : ℝ, 0 < η0 ∧ ∀ u : ℝ, 0 < u → u < η0 →
        let α := Fin.snoc (α := fun _ => ℝ) a (1 - (∑ i, a i) - u)
        (∀ i, δ ≤ α i) ∧ (∀ row ∈ rows,
          let value := ∑ i, row.1 i * α i
          if row.2.2 then value < row.2.1 else value ≤ row.2.1)) ↔ P := by
    intro a
    have hαfun : ∀ u : ℝ,
        (Fin.snoc (α := fun _ => ℝ) a (1 - (∑ i, a i) - u) : Fin 1 → ℝ) =
          fun _ => 1 - u := by
      intro u
      simp [Fin.snoc_zero]
    constructor
    · rintro ⟨η0, hη0, h⟩
      set u0 := min (η0 / 2) (η / 2) with hu0def
      have hu0pos : 0 < u0 := lt_min (half_pos hη0) (half_pos hη)
      have hu0lt0 : u0 < η0 := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hη0)
      have hu0ltη : u0 < η := lt_of_le_of_lt (min_le_right _ _) (half_lt_self hη)
      have hc := h u0 hu0pos hu0lt0
      have hαeq := hαfun u0
      have hδu : δ ≤ 1 - u0 := by
        have h0 := hc.1 0
        rw [hαeq] at h0
        simpa using h0
      refine ⟨by linarith, ?_⟩
      have hrowsu : ∀ row ∈ rows,
          let α := row.1 0 * (1 - u0)
          if row.2.2 then α < row.2.1 else α ≤ row.2.1 := by
        intro row hrow
        have hr := hc.2 row hrow
        have hsum : (∑ i : Fin 1, row.1 i *
            Fin.snoc (α := fun _ => ℝ) a (1 - (∑ i, a i) - u0) i) =
            row.1 0 * (1 - u0) := by
          rw [Fin.sum_univ_one]
          rw [hαeq]
        dsimp only at hr
        rw [hsum] at hr
        exact hr
      have heq := hconst (1 - u0) (1 - η / 2)
        (by linarith) (by linarith) (by linarith) (by linarith)
      exact heq.mp hrowsu
    · rintro ⟨hδlt, hrowsstar⟩
      refine ⟨min (η / 2) ((1 - δ) / 2),
        lt_min (half_pos hη) (half_pos (by linarith)), ?_⟩
      intro u hu0 huη
      have huη2 : u < η / 2 := lt_of_lt_of_le huη (min_le_left _ _)
      have huδ2 : u < (1 - δ) / 2 := lt_of_lt_of_le huη (min_le_right _ _)
      have hαeq := hαfun u
      constructor
      · intro i
        rw [hαeq]
        simp
        linarith
      · intro row hrow
        have heq := hconst (1 - u) (1 - η / 2)
          (by linarith) (by linarith) (by linarith) (by linarith)
        have hrowsu := heq.mpr hrowsstar
        have hr := hrowsu row hrow
        have hsum : (∑ i : Fin 1, row.1 i *
            Fin.snoc (α := fun _ => ℝ) a (1 - (∑ i, a i) - u) i) =
            row.1 0 * (1 - u) := by
          rw [Fin.sum_univ_one]
          rw [hαeq]
        dsimp only at hr
        simpa [Fin.snoc_zero] using hr
  change (∫ a in {a : Fin 0 → ℝ | ∃ η0 : ℝ, 0 < η0 ∧ ∀ u : ℝ, 0 < u → u < η0 →
        let α := Fin.snoc (α := fun _ => ℝ) a (1 - (∑ i, a i) - u)
        (∀ i, δ ≤ α i) ∧ (∀ row ∈ rows,
          let value := ∑ i, row.1 i * α i
          if row.2.2 then value < row.2.1 else value ≤ row.2.1)},
      max 0 (1 / ((∏ i, a i) * (1 - ∑ i, a i)))) =
    (if P then 1 else 0)
  have hset : {a : Fin 0 → ℝ | ∃ η0 : ℝ, 0 < η0 ∧ ∀ u : ℝ, 0 < u → u < η0 →
        let α := Fin.snoc (α := fun _ => ℝ) a (1 - (∑ i, a i) - u)
        (∀ i, δ ≤ α i) ∧ (∀ row ∈ rows,
          let value := ∑ i, row.1 i * α i
          if row.2.2 then value < row.2.1 else value ≤ row.2.1)} =
      if P then Set.univ else ∅ := by
    ext a
    simp only [Set.mem_setOf_eq]
    rw [hSmem a]
    by_cases hP : P <;> simp [hP]
  rw [hset]
  by_cases hP : P
  · rw [if_pos hP, if_pos hP]
    have hid : ∀ a : Fin 0 → ℝ,
        max 0 (1 / ((∏ i, a i) * (1 - ∑ i, a i))) = (1 : ℝ) := by
      intro a
      simp
    simp_rw [hid]
    simp
    have hvol : (volume : Measure (Fin 0 → ℝ)) Set.univ = 1 := by
      rw [Measure.volume_pi_eq_dirac]
      simp
    rw [Measure.real, hvol]
    simp
  · rw [if_neg hP, if_neg hP]
    simp

/-- The complex reference average at the trivial character of modulus one is the
real window average. -/
private theorem norm_referenceAverage_one_sub_v9r3
    {a : ℝ → ℕ → ℝ} {x v : ℝ} :
    ‖referenceAverage a x (1 : DirichletCharacter ℂ 1) -
        (v : ℂ) / (Real.log x : ℂ)‖ =
      |(∑ k ∈ Finset.Ioc ⌊x - referenceWidth x⌋₊ ⌊x⌋₊, a x k) /
          referenceWidth x - v / Real.log x| := by
  unfold referenceAverage
  have hχ : ∀ k : ℕ, (1 : DirichletCharacter ℂ 1) (k : ZMod 1) = 1 := by
    intro k
    rw [show (k : ZMod 1) = 1 from Subsingleton.elim _ _]
    exact MulChar.map_one _
  have hsum : (∑ k ∈ Finset.Ioc ⌊x - referenceWidth x⌋₊ ⌊x⌋₊,
      (a x k : ℂ) * (1 : DirichletCharacter ℂ 1) (k : ZMod 1)) =
      ((∑ k ∈ Finset.Ioc ⌊x - referenceWidth x⌋₊ ⌊x⌋₊, a x k : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum]
    apply Finset.sum_congr rfl
    intro k hk
    rw [hχ, mul_one]
  rw [hsum]
  have hcast : ((∑ k ∈ Finset.Ioc ⌊x - referenceWidth x⌋₊ ⌊x⌋₊,
        a x k : ℝ) : ℂ) / ((referenceWidth x : ℝ) : ℂ) -
        (v : ℂ) / (Real.log x : ℂ) =
      (((∑ k ∈ Finset.Ioc ⌊x - referenceWidth x⌋₊ ⌊x⌋₊, a x k) /
          referenceWidth x - v / Real.log x : ℝ) : ℂ) := by
    push_cast
    ring
  rw [hcast, Complex.norm_real, Real.norm_eq_abs]

/-- LEAF: one-prime upper envelope estimate. For one prime coordinate the
window average of the affine cell count exceeds the left-section mass divided
by log x by at most a constant times any negative power of log x. -/
theorem leaf_cell_principal_upper_dim_one
    {δ : ℝ} (hδ : 0 < δ)
    (rows : List ((Fin 1 → ℝ) × ℝ × Bool)) :
    ∀ A : ℝ, 0 < A → ∃ C X : ℝ, ∀ x : ℝ, X ≤ x →
      (∑ k ∈ Finset.Ioc ⌊x - referenceWidth x⌋₊ ⌊x⌋₊,
          primeCellCount 1 δ rows x k) / referenceWidth x -
        cellMass 1 δ rows / Real.log x ≤ C * Real.log x ^ (-A) := by
  intro A hA
  obtain ⟨Cp, Xp, hp⟩ :=
    LeanLab.BHP1997.P02PrimeDensity.t131_prime_density_I1 A hA
  obtain ⟨η, hη, hconst⟩ := rows_const_left_one_v9r3 rows
  have hcell := cellMass_one_eq_ite_of_const_v9r3 δ rows η hη hconst
  obtain ⟨Xinv, hXinv⟩ := eventually_atTop.mp (eventually_inv_width_le_v9r3 hA)
  let tstar := 1 - η / 2
  let P : Prop := δ < 1 ∧ (∀ row ∈ rows,
    let α := row.1 0 * tstar
    if row.2.2 then α < row.2.1 else α ≤ row.2.1)
  have hcellP : cellMass 1 δ rows = if P then 1 else 0 := by
    have h := hcell
    dsimp only [P, tstar]
    exact h
  by_cases hP : P
  · have hcell1 : cellMass 1 δ rows = 1 := by
      rw [hcellP, if_pos hP]
    have hPδ : δ < 1 := hP.1
    have hProws := hP.2
    let η' := min η ((1 - δ) / 2)
    have hη'pos : 0 < η' := lt_min hη (half_pos (by linarith))
    have hη'η : η' ≤ η := min_le_left _ _
    have hη'δ : η' ≤ (1 - δ) / 2 := min_le_right _ _
    obtain ⟨Xratio, hXratio⟩ :=
      eventually_atTop.mp (eventually_I1_ratio_near_one_v9r3 hη'pos)
    have hlogev : ∀ᶠ x : ℝ in atTop, (1 : ℝ) ≤ Real.log x ^ A := by
      filter_upwards [Real.tendsto_log_atTop.eventually_ge_atTop (1 : ℝ)] with x hx
      exact Real.one_le_rpow hx hA.le
    obtain ⟨Xlog, hXlog⟩ := eventually_atTop.mp hlogev
    refine ⟨Cp + 1, max (max (max Xp Xratio) Xinv) (max Xlog 3), ?_⟩
    intro x hx
    have hxXp : Xp ≤ x := by
      have h1 : Xp ≤ max Xp Xratio := le_max_left Xp Xratio
      have h2 : max Xp Xratio ≤ max (max Xp Xratio) Xinv :=
        le_max_left (max Xp Xratio) Xinv
      have h3 : max (max Xp Xratio) Xinv ≤
          max (max (max Xp Xratio) Xinv) (max Xlog 3) :=
        le_max_left (max (max Xp Xratio) Xinv) (max Xlog 3)
      exact (h1.trans (h2.trans h3)).trans hx
    have hxRatio : Xratio ≤ x := by
      have h1 : Xratio ≤ max Xp Xratio := le_max_right Xp Xratio
      have h2 : max Xp Xratio ≤ max (max Xp Xratio) Xinv :=
        le_max_left (max Xp Xratio) Xinv
      have h3 : max (max Xp Xratio) Xinv ≤
          max (max (max Xp Xratio) Xinv) (max Xlog 3) :=
        le_max_left (max (max Xp Xratio) Xinv) (max Xlog 3)
      exact (h1.trans (h2.trans h3)).trans hx
    have hxInv : Xinv ≤ x := by
      have h1 : Xinv ≤ max (max Xp Xratio) Xinv :=
        le_max_right (max Xp Xratio) Xinv
      have h2 : max (max Xp Xratio) Xinv ≤
          max (max (max Xp Xratio) Xinv) (max Xlog 3) :=
        le_max_left (max (max Xp Xratio) Xinv) (max Xlog 3)
      exact (h1.trans h2).trans hx
    have hxLog : Xlog ≤ x := by
      have h1 : Xlog ≤ max Xlog 3 := le_max_left Xlog (3 : ℝ)
      have h2 : max Xlog 3 ≤ max (max (max Xp Xratio) Xinv) (max Xlog 3) :=
        le_max_right (max (max Xp Xratio) Xinv) (max Xlog 3)
      exact (h1.trans h2).trans hx
    have hx3 : 3 ≤ x := by
      have h1 : (3 : ℝ) ≤ max Xlog 3 := le_max_right Xlog (3 : ℝ)
      have h2 : max Xlog 3 ≤ max (max (max Xp Xratio) Xinv) (max Xlog 3) :=
        le_max_right (max (max Xp Xratio) Xinv) (max Xlog 3)
      exact (h1.trans h2).trans hx
    have hx1 : 1 < x := by linarith
    have hx0 : 0 < x := by linarith
    have hLpos : 0 < Real.log x := Real.log_pos hx1
    have hYpos : 0 < referenceWidth x := referenceWidth_pos hx0
    have hinv : 1 / referenceWidth x ≤ Real.log x ^ (-A) := hXinv x hxInv
    let W := Finset.Ioc ⌊x - referenceWidth x⌋₊ ⌊x⌋₊
    have heq : ∀ k ∈ W, (k : ℝ) < x →
        primeCellCount 1 δ rows x k = Decomp132.primeWeight k := by
      intro k hk hklt
      obtain ⟨hk2, _, _⟩ := I1_k_bounds_v9r3 hx3 hk
      have hxr := hXratio x hxRatio
      have hratio := hxr.2.2 k hk hklt
      have hlo : 1 - η < Real.log (k : ℝ) / Real.log x := by
        linarith [hratio.1, hη'η]
      have hhi : Real.log (k : ℝ) / Real.log x < 1 := hratio.2
      have htslo : 1 - η < tstar := by dsimp [tstar]; linarith
      have htshi : tstar < 1 := by dsimp [tstar]; linarith
      have hrowsratio : ∀ row ∈ rows,
          let α := row.1 0 * (Real.log (k : ℝ) / Real.log x)
          if row.2.2 then α < row.2.1 else α ≤ row.2.1 := by
        have heqr := hconst (Real.log (k : ℝ) / Real.log x) tstar
          hlo hhi htslo htshi
        exact heqr.mpr hProws
      have hδk : δ ≤ Real.log (k : ℝ) / Real.log x := by
        have : 1 - η' ≤ Real.log (k : ℝ) / Real.log x := le_of_lt (by linarith [hratio.1])
        have hle : δ ≤ 1 - η' := by linarith
        linarith
      have hcellk := primeCellCount_one_eq_ite_v9r3 (δ := δ) hx1 rows hk2
      by_cases hkp : k.Prime
      · rw [hcellk, if_pos ⟨hkp, hδk, hrowsratio⟩]
        simp [Decomp132.primeWeight, hkp]
      · rw [hcellk, if_neg]
        · simp [Decomp132.primeWeight, hkp]
        · intro hcond
          exact hkp hcond.1
    have hunit_cell : ∀ k ∈ W, 0 ≤ primeCellCount 1 δ rows x k ∧
        primeCellCount 1 δ rows x k ≤ 1 := fun k hk =>
      primeCellCount_one_mem_unit_v9r3 hx3 rows hk
    have hunit_pw : ∀ k ∈ W, 0 ≤ Decomp132.primeWeight k ∧ Decomp132.primeWeight k ≤ 1 :=
      fun k _ => primeWeight_mem_unit_v9r3 k
    have hdiff := referenceAverage_diff_le_inv_width_v9r3
      (a := primeCellCount 1 δ rows) (b := fun _ k => Decomp132.primeWeight k) hx3
      heq hunit_cell hunit_pw (1 : DirichletCharacter ℂ 1)
    have hp1 := hp x hxXp 1 le_rfl (by simpa using hXlog x hxLog)
      (1 : DirichletCharacter ℂ 1)
    have hδ1 : Thm2.delta (1 : DirichletCharacter ℂ 1) = 1 := by
      simp [Thm2.delta]
    rw [hδ1] at hp1
    have hB : ‖referenceAverage (fun _ k => Decomp132.primeWeight k) x
          (1 : DirichletCharacter ℂ 1) - (1 : ℂ) / (Real.log x : ℂ)‖ ≤
        Cp * Real.log x ^ (-A) := by
      simpa using hp1
    have htri : ‖referenceAverage (primeCellCount 1 δ rows) x
          (1 : DirichletCharacter ℂ 1) - (1 : ℂ) / (Real.log x : ℂ)‖ ≤
        1 / referenceWidth x + Cp * Real.log x ^ (-A) := by
      have h := norm_add_le
        (referenceAverage (primeCellCount 1 δ rows) x (1 : DirichletCharacter ℂ 1) -
          referenceAverage (fun _ k => Decomp132.primeWeight k) x (1 : DirichletCharacter ℂ 1))
        (referenceAverage (fun _ k => Decomp132.primeWeight k) x (1 : DirichletCharacter ℂ 1) -
          (1 : ℂ) / (Real.log x : ℂ))
      have heqsub :
          (referenceAverage (primeCellCount 1 δ rows) x (1 : DirichletCharacter ℂ 1) -
            referenceAverage (fun _ k => Decomp132.primeWeight k) x (1 : DirichletCharacter ℂ 1)) +
          (referenceAverage (fun _ k => Decomp132.primeWeight k) x (1 : DirichletCharacter ℂ 1) -
            (1 : ℂ) / (Real.log x : ℂ)) =
          referenceAverage (primeCellCount 1 δ rows) x (1 : DirichletCharacter ℂ 1) -
            (1 : ℂ) / (Real.log x : ℂ) := by ring
      rw [heqsub] at h
      exact h.trans (add_le_add hdiff hB)
    have hnorm := norm_referenceAverage_one_sub_v9r3
      (a := primeCellCount 1 δ rows) (x := x) (v := (1 : ℝ))
    have habs : |(∑ k ∈ W, primeCellCount 1 δ rows x k) / referenceWidth x -
        1 / Real.log x| ≤ 1 / referenceWidth x + Cp * Real.log x ^ (-A) := by
      rw [← hnorm]
      exact htri
    have hleabs : (∑ k ∈ W, primeCellCount 1 δ rows x k) / referenceWidth x -
        1 / Real.log x ≤
        1 / referenceWidth x + Cp * Real.log x ^ (-A) :=
      (le_abs_self _).trans habs
    have hR : (0 : ℝ) ≤ Real.log x ^ (-A) := Real.rpow_nonneg hLpos.le _
    calc
      (∑ k ∈ Finset.Ioc ⌊x - referenceWidth x⌋₊ ⌊x⌋₊,
          primeCellCount 1 δ rows x k) / referenceWidth x -
          cellMass 1 δ rows / Real.log x
          = (∑ k ∈ W, primeCellCount 1 δ rows x k) / referenceWidth x -
              1 / Real.log x := by rw [hcell1]
      _ ≤ 1 / referenceWidth x + Cp * Real.log x ^ (-A) := hleabs
      _ ≤ Real.log x ^ (-A) + Cp * Real.log x ^ (-A) := by linarith
      _ = (Cp + 1) * Real.log x ^ (-A) := by ring
  · have hcell0 : cellMass 1 δ rows = 0 := by
      rw [hcellP, if_neg hP]
    have hvan : ∀ᶠ x : ℝ in atTop,
        ∀ k ∈ Finset.Ioc ⌊x - referenceWidth x⌋₊ ⌊x⌋₊,
          (k : ℝ) < x → primeCellCount 1 δ rows x k = 0 := by
      by_cases hδ1 : δ < 1
      · have hnotrow : ¬ (∀ row ∈ rows,
            let α := row.1 0 * tstar
            if row.2.2 then α < row.2.1 else α ≤ row.2.1) := by
          intro hr
          exact hP ⟨hδ1, hr⟩
        let η' := min η ((1 - δ) / 2)
        have hη'pos : 0 < η' := lt_min hη (half_pos (by linarith))
        have hη'η : η' ≤ η := min_le_left _ _
        obtain ⟨Xratio, hXratio⟩ :=
          eventually_atTop.mp (eventually_I1_ratio_near_one_v9r3 hη'pos)
        filter_upwards [eventually_atTop.mpr ⟨Xratio, hXratio⟩,
          eventually_ge_atTop (3 : ℝ)] with x hxr hx3
        intro k hk hklt
        obtain ⟨hk2, _, _⟩ := I1_k_bounds_v9r3 hx3 hk
        have hx1 : 1 < x := by linarith
        have hx0 : 0 < x := by linarith
        have hLpos : 0 < Real.log x := Real.log_pos hx1
        have hratio := hxr.2.2 k hk hklt
        have hlo : 1 - η < Real.log (k : ℝ) / Real.log x := by
          linarith [hratio.1, hη'η]
        have hhi : Real.log (k : ℝ) / Real.log x < 1 := hratio.2
        have htslo : 1 - η < tstar := by dsimp [tstar]; linarith
        have htshi : tstar < 1 := by dsimp [tstar]; linarith
        have hrowsfail : ¬ (∀ row ∈ rows,
            let α := row.1 0 * (Real.log (k : ℝ) / Real.log x)
            if row.2.2 then α < row.2.1 else α ≤ row.2.1) := by
          intro hrows
          have heqr := hconst (Real.log (k : ℝ) / Real.log x) tstar
            hlo hhi htslo htshi
          exact hnotrow (heqr.mp hrows)
        have hcellk := primeCellCount_one_eq_ite_v9r3 (δ := δ) hx1 rows hk2
        rw [hcellk, if_neg]
        intro hcond
        exact hrowsfail hcond.2.2
      · have hδge : 1 ≤ δ := le_of_not_gt hδ1
        filter_upwards [eventually_ge_atTop (3 : ℝ)] with x hx3
        intro k hk hklt
        obtain ⟨hk2, _, _⟩ := I1_k_bounds_v9r3 hx3 hk
        have hx1 : 1 < x := by linarith
        have hx0 : 0 < x := by linarith
        have hLpos : 0 < Real.log x := Real.log_pos hx1
        have hk0 : (0 : ℝ) < k := by
          have : (2 : ℝ) ≤ k := by exact_mod_cast hk2
          linarith
        have hratio_lt : Real.log (k : ℝ) / Real.log x < 1 :=
          (div_lt_one hLpos).mpr (Real.log_lt_log hk0 hklt)
        have hcellk := primeCellCount_one_eq_ite_v9r3 (δ := δ) hx1 rows hk2
        rw [hcellk, if_neg]
        intro hcond
        linarith [hcond.2.1, hratio_lt, hδge]
    obtain ⟨Xvan, hXvan⟩ := eventually_atTop.mp hvan
    refine ⟨1, max (max Xvan Xinv) 3, ?_⟩
    intro x hx
    have hxVan : Xvan ≤ x := by
      have : Xvan ≤ max (max Xvan Xinv) 3 := le_trans (le_max_left _ _) (le_max_left _ _)
      exact this.trans hx
    have hxInv : Xinv ≤ x := by
      have : Xinv ≤ max (max Xvan Xinv) 3 := le_trans (le_max_right _ _) (le_max_left _ _)
      exact this.trans hx
    have hx3 : 3 ≤ x := (le_max_right _ _).trans hx
    have hx1 : 1 < x := by linarith
    have hx0 : 0 < x := by linarith
    have hLpos : 0 < Real.log x := Real.log_pos hx1
    have hYpos : 0 < referenceWidth x := referenceWidth_pos hx0
    have hinv : 1 / referenceWidth x ≤ Real.log x ^ (-A) := hXinv x hxInv
    let W := Finset.Ioc ⌊x - referenceWidth x⌋₊ ⌊x⌋₊
    have hsumle : (∑ k ∈ W, primeCellCount 1 δ rows x k) ≤ 1 :=
      dim_one_sum_le_one_of_vanish_v9r3 hx3 rows (hXvan x hxVan)
    have hnn : ∀ k ∈ W, 0 ≤ primeCellCount 1 δ rows x k :=
      fun k hk => (primeCellCount_one_mem_unit_v9r3 hx3 rows hk).1
    have hnorm := norm_referenceAverage_le_sum_v9r3
      (a := primeCellCount 1 δ rows) hx3 hnn hsumle
      (1 : DirichletCharacter ℂ 1)
    have hnorm2 := norm_referenceAverage_one_sub_v9r3
      (a := primeCellCount 1 δ rows) (x := x) (v := (0 : ℝ))
    have hnonneg_sum : 0 ≤ (∑ k ∈ W, primeCellCount 1 δ rows x k) :=
      Finset.sum_nonneg hnn
    have hreal_norm : ‖referenceAverage (primeCellCount 1 δ rows) x
          (1 : DirichletCharacter ℂ 1)‖ =
        (∑ k ∈ W, primeCellCount 1 δ rows x k) / referenceWidth x := by
      have h2 := hnorm2
      simp only [Complex.ofReal_zero, zero_div, sub_zero] at h2
      rw [h2]
      have hdiv : 0 ≤ (∑ k ∈ W, primeCellCount 1 δ rows x k) / referenceWidth x :=
        div_nonneg hnonneg_sum hYpos.le
      rw [abs_of_nonneg hdiv]
    calc
      (∑ k ∈ Finset.Ioc ⌊x - referenceWidth x⌋₊ ⌊x⌋₊,
          primeCellCount 1 δ rows x k) / referenceWidth x -
          cellMass 1 δ rows / Real.log x
          = (∑ k ∈ W, primeCellCount 1 δ rows x k) / referenceWidth x := by
            rw [hcell0, zero_div, sub_zero]
      _ = ‖referenceAverage (primeCellCount 1 δ rows) x
            (1 : DirichletCharacter ℂ 1)‖ := hreal_norm.symm
      _ ≤ 1 / referenceWidth x := hnorm
      _ ≤ Real.log x ^ (-A) := hinv
      _ = 1 * Real.log x ^ (-A) := by ring

/-- For a fixed product index, the number of ordered prime factorizations is
bounded by the `r`-th power of the number of prime factors with multiplicity. -/
private theorem primeCellCount_le_primeFactorsLength_pow_v9r3
    {r : ℕ} (hr : 0 < r) {δ x : ℝ}
    {rows : List ((Fin r → ℝ) × ℝ × Bool)} {k : ℕ} :
    primeCellCount r δ rows x k ≤
      (k.primeFactorsList.length : ℝ) ^ r := by
  classical
  unfold primeCellCount
  set S := ((Fintype.piFinset fun _ : Fin r => k.divisors).filter
    (fun p : Fin r → ℕ =>
      (∏ i, p i) = k ∧
      (∀ i, (p i).Prime ∧ δ ≤ Real.log (p i : ℝ) / Real.log x) ∧
      (∀ row ∈ rows,
        let α := ∑ i, row.1 i * (Real.log (p i : ℝ) / Real.log x)
        if row.2.2 then α < row.2.1 else α ≤ row.2.1))) with hSdef
  change (S.card : ℝ) ≤ (k.primeFactorsList.length : ℝ) ^ r
  by_cases hne : S.Nonempty
  · obtain ⟨p0, hp0⟩ := hne
    have hp0' := (Finset.mem_filter.mp hp0).2
    have hprod0 : (∏ i, p0 i) = k := hp0'.1
    have hprime0 : ∀ i, (p0 i).Prime := fun i => (hp0'.2.1 i).1
    have hprodpos : 0 < ∏ i, p0 i :=
      Finset.prod_pos fun i _ => (hprime0 i).pos
    have hk0 : k ≠ 0 := by
      intro hk
      rw [hk] at hprod0
      have hcontr : (0 : ℕ) < 0 := by
        simpa [hprod0] using hprodpos
      omega
    have hk2 : 2 ≤ k := by
      have hge2 : 2 ^ r ≤ ∏ i, p0 i := by
        calc
          2 ^ r = ∏ _i : Fin r, (2 : ℕ) := by simp
          _ ≤ ∏ i, p0 i := Finset.prod_le_prod
            (fun i _ => (hprime0 i).two_le)
      rw [hprod0] at hge2
      have hgt : 1 < 2 ^ r := one_lt_pow₀ (by norm_num) hr.ne'
      omega
    have hLpos0 : 0 < k.primeFactorsList.length :=
      List.length_pos_iff.mpr ((Nat.primeFactorsList_ne_nil k).mpr hk2)
    let L := k.primeFactorsList.length
    have hLpos : 0 < L := hLpos0
    have hex : ∀ (p : Fin r → ℕ) (hp : p ∈ S) (i : Fin r),
        ∃ t : Fin L, k.primeFactorsList[t.val]'t.isLt = p i := by
      intro p hp i
      have hpass := (Finset.mem_filter.mp hp).2
      have hpi : (p i).Prime := (hpass.2.1 i).1
      have hdiv : p i ∣ k := by
        rw [← hpass.1]
        exact Finset.dvd_prod_of_mem (fun j => p j) (Finset.mem_univ i)
      have hmem : p i ∈ k.primeFactorsList :=
        (Nat.mem_primeFactorsList hk0).mpr ⟨hpi, hdiv⟩
      obtain ⟨t, ht, hval⟩ := List.mem_iff_getElem.mp hmem
      exact ⟨⟨t, by simpa only [L] using ht⟩, hval⟩
    let f : (Fin r → ℕ) → (Fin r → Fin L) := fun p i =>
      if h : ∃ t : Fin L, k.primeFactorsList[t.val]'t.isLt = p i then
        Classical.choose h
      else ⟨0, hLpos⟩
    have hfval (p : Fin r → ℕ) (hp : p ∈ S) (i : Fin r) :
        k.primeFactorsList[(f p i).val]'(f p i).isLt = p i := by
      have h := hex p hp i
      simp only [f, dif_pos h]
      exact Classical.choose_spec h
    have hinj : Set.InjOn f (S : Set (Fin r → ℕ)) := by
      intro p hp q hq hpq
      have fpq : f p = f q := hpq
      funext i
      have hpval := hfval p hp i
      have hqval := hfval q hq i
      have hcong := congrFun fpq i
      calc
        p i = k.primeFactorsList[(f p i).val]'(f p i).isLt := hpval.symm
        _ = k.primeFactorsList[(f q i).val]'(f q i).isLt := by rw [hcong]
        _ = q i := hqval
    have hcard := Finset.card_le_card_of_injOn f
      (fun p _ => Finset.mem_univ (f p)) hinj
    have huniv : (Finset.univ : Finset (Fin r → Fin L)).card = L ^ r := by
      simp [Fintype.card_fun]
    rw [huniv] at hcard
    exact_mod_cast hcard
  · have hzero : S.card = 0 := by
      rw [Finset.not_nonempty_iff_eq_empty.mp hne]
      simp
    change (S.card : ℝ) ≤ (k.primeFactorsList.length : ℝ) ^ r
    rw [hzero]
    exact_mod_cast Nat.zero_le (k.primeFactorsList.length ^ r)

/-- LEAF: multi-prime upper envelope estimate with small exponent sum. For at
least two prime coordinates whose minimum exponent sum is at most one half, the
window average of the affine cell count exceeds the left-section mass divided
by log x by at most a constant times any negative power of log x. -/
theorem leaf_cell_principal_upper_dim_ge_two_small_exponent
    (r : ℕ) (hr : 2 ≤ r) {δ : ℝ} (hδ : 0 < δ)
    (rows : List ((Fin r → ℝ) × ℝ × Bool))
    (hprod : (r : ℝ) * δ ≤ 1 / 2) :
    ∀ A : ℝ, 0 < A → ∃ C X : ℝ, ∀ x : ℝ, X ≤ x →
      (∑ k ∈ Finset.Ioc ⌊x - referenceWidth x⌋₊ ⌊x⌋₊,
          primeCellCount r δ rows x k) / referenceWidth x -
        cellMass r δ rows / Real.log x ≤ C * Real.log x ^ (-A) := by
  intro A hA
  obtain ⟨n, hn⟩ : ∃ n, r = n + 2 := ⟨r - 2, by omega⟩
  subst r
  obtain ⟨C, X, hC⟩ := cell_principal_ge_two_two_sided_r4t7z n hδ rows A hA
  exact ⟨C, X, fun x hx => (abs_le.mp (hC x hx)).2⟩

/-- LEAF: multi-prime upper envelope estimate with large exponent sum. For at
least two prime coordinates whose minimum exponent sum lies strictly between one
half and one, the window average of the affine cell count exceeds the
left-section mass divided by log x by at most a constant times any negative
power of log x. -/
theorem leaf_cell_principal_upper_dim_ge_two_large_exponent
    (r : ℕ) (hr : 2 ≤ r) {δ : ℝ} (hδ : 0 < δ)
    (rows : List ((Fin r → ℝ) × ℝ × Bool))
    (hlo : 1 / 2 < (r : ℝ) * δ) (hhi : (r : ℝ) * δ < 1) :
    ∀ A : ℝ, 0 < A → ∃ C X : ℝ, ∀ x : ℝ, X ≤ x →
      (∑ k ∈ Finset.Ioc ⌊x - referenceWidth x⌋₊ ⌊x⌋₊,
          primeCellCount r δ rows x k) / referenceWidth x -
        cellMass r δ rows / Real.log x ≤ C * Real.log x ^ (-A) := by
  intro A hA
  obtain ⟨n, hn⟩ : ∃ n, r = n + 2 := ⟨r - 2, by omega⟩
  subst r
  obtain ⟨C, X, hC⟩ := cell_principal_ge_two_two_sided_r4t7z n hδ rows A hA
  exact ⟨C, X, fun x hx => (abs_le.mp (hC x hx)).2⟩

/-- The banded upper leaves and the elementary zero cases assemble the sealed
upper envelope statement unchanged. -/
theorem leaf_cell_principal_upper_split (r : ℕ) {δ : ℝ} (hδ : 0 < δ)
    (rows : List ((Fin r → ℝ) × ℝ × Bool)) :
    ∀ A : ℝ, 0 < A → ∃ C X : ℝ, ∀ x : ℝ, X ≤ x →
      (∑ k ∈ Finset.Ioc ⌊x - referenceWidth x⌋₊ ⌊x⌋₊,
          primeCellCount r δ rows x k) / referenceWidth x -
        cellMass r δ rows / Real.log x ≤ C * Real.log x ^ (-A) := by
  intro A hA
  by_cases hr0 : r = 0
  · subst r
    refine ⟨0, 4, ?_⟩
    intro x hx
    have hx3 : 3 ≤ x := by linarith
    have hx0 : 0 < x := by linarith
    have hwidth := referenceWidth_lt_half_x hx3
    have hxhalf : (2 : ℝ) ≤ x / 2 := by
      rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 2)]
      linarith
    have hdiff : 0 < x / 2 - referenceWidth x := by linarith
    have hlin : x - referenceWidth x = x / 2 + (x / 2 - referenceWidth x) := by ring
    have hfloor : 2 ≤ ⌊x - referenceWidth x⌋₊ := by
      apply Nat.le_floor
      rw [hlin]
      linarith [hdiff]
    have hsum0 : (∑ k ∈ Finset.Ioc ⌊x - referenceWidth x⌋₊ ⌊x⌋₊,
        primeCellCount 0 δ rows x k) = 0 := by
      apply Finset.sum_eq_zero
      intro k hk
      have hkI := Finset.mem_Ioc.mp hk
      have hk1 : k ≠ 1 := by omega
      exact leaf_cell_principal_upper_zero_dim_count rows x hk1
    have hmass0 : cellMass 0 δ rows = 0 := by simp [cellMass]
    rw [hsum0, hmass0]
    simp
  · by_cases hge : 1 ≤ (r : ℝ) * δ
    · have hmass0 := leaf_cell_principal_upper_mass_zero r hδ rows hge
      obtain ⟨C, X, hX⟩ :=
        leaf_cell_principal_upper_mass_zero_window r hδ rows hge A hA
      refine ⟨C, max X 1, ?_⟩
      intro x hx
      have hXle : X ≤ x := (le_max_left _ _).trans hx
      have hzero : cellMass r δ rows / Real.log x = 0 := by
        rw [hmass0, zero_div]
      rw [hzero, sub_zero]
      exact hX x hXle
    · have hlt : (r : ℝ) * δ < 1 := lt_of_not_ge hge
      by_cases hr2 : 2 ≤ r
      · by_cases hsmall : (r : ℝ) * δ ≤ 1 / 2
        · exact leaf_cell_principal_upper_dim_ge_two_small_exponent
            r hr2 hδ rows hsmall A hA
        · exact leaf_cell_principal_upper_dim_ge_two_large_exponent
            r hr2 hδ rows (lt_of_not_ge hsmall) hlt A hA
      · have hr1 : r = 1 := by omega
        subst r
        exact leaf_cell_principal_upper_dim_one hδ rows A hA

end LeanLab.BHP1997.P02Buchstab.Task915
