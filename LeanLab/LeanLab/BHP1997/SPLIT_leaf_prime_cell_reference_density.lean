/-
Split of the prime cell reference density leaf in
`LeanLab.BHP1997.SPLIT_P02_buchstab`. The cell count is split by its number of prime
coordinates and by the principal or nonprincipal character. The zero-coordinate case is
proved directly. Four open leaves cover one prime coordinate and at least two prime
coordinates, each for principal and nonprincipal characters. The assembly combines the
two character bounds by taking the maximum of their constants and uses that the density
factor of a nonprincipal character is zero.
-/
import LeanLab.BHP1997.SPLIT_P02_buchstab

namespace LeanLab.BHP1997.P02Buchstab

open Classical Filter
open Decomp132 Decomp312c DecompC165b MinorantDefs1208 Regions1209
open LeanLab.BHP1997.Task308
open scoped BigOperators

/-- Bounds for an index of the reference window. PROVED. -/
private theorem I1_k_bounds_t12766 {x : ℝ} (hx : 3 ≤ x) {k : ℕ}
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
private theorem primeCellCount_one_eq_ite_t12766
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
private theorem affine_const_left_one_t12766 (c b : ℝ) (strict : Bool) :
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
private theorem rows_const_left_one_t12766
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
    obtain ⟨ηr, hηr, hr⟩ := affine_const_left_one_t12766 (row.1 0) row.2.1 row.2.2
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
private theorem eventually_I1_ratio_near_one_t12766 {η : ℝ} (hη : 0 < η) :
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
  obtain ⟨hk2, hhalf, _⟩ := I1_k_bounds_t12766 hx3 hk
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
private theorem eventually_dim_one_dichotomy_t12766 {δ : ℝ} (hδ : 0 < δ)
    (rows : List ((Fin 1 → ℝ) × ℝ × Bool)) :
    (∀ᶠ x : ℝ in atTop, ∀ k ∈ Finset.Ioc ⌊x - referenceWidth x⌋₊ ⌊x⌋₊,
        (k : ℝ) < x → primeCellCount 1 δ rows x k = 0) ∨
      (∀ᶠ x : ℝ in atTop, ∀ k ∈ Finset.Ioc ⌊x - referenceWidth x⌋₊ ⌊x⌋₊,
        (k : ℝ) < x → primeCellCount 1 δ rows x k = primeWeight k) := by
  obtain ⟨η, hη, hrows⟩ := rows_const_left_one_t12766 rows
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
    have hlarge := eventually_I1_ratio_near_one_t12766 hη'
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
      obtain ⟨hk2, _, _⟩ := I1_k_bounds_t12766 hx3 hk
      have hx1 : 1 < x := by linarith
      have hrows_eq := hrows (Real.log (k : ℝ) / Real.log x) tstar hloη hhi htstar0 htstar1
      have hcell := primeCellCount_one_eq_ite_t12766 (δ := δ) hx1 rows hk2
      by_cases hp : k.Prime
      · have hδk' : δ ≤ Real.log (k : ℝ) / Real.log x := by
          have : δ < 1 - η' := hη'δ
          linarith
        have hrows_k := hrows_eq.mpr hhold.2
        rw [hcell, if_pos ⟨hp, hδk', hrows_k⟩]
        simp [primeWeight, hp]
      · rw [hcell, if_neg]
        · simp [primeWeight, hp]
        · intro h
          exact hp h.1
    · left
      filter_upwards [hlarge, eventually_ge_atTop (3 : ℝ)] with x hx hx3 k hk hklt
      obtain ⟨_, hL0, hratio⟩ := hx
      obtain ⟨hlo, hhi⟩ := hratio k hk hklt
      have hloη : 1 - η < Real.log (k : ℝ) / Real.log x := by linarith
      obtain ⟨hk2, _, _⟩ := I1_k_bounds_t12766 hx3 hk
      have hx1 : 1 < x := by linarith
      have hrows_eq := hrows (Real.log (k : ℝ) / Real.log x) tstar hloη hhi htstar0 htstar1
      have hcell := primeCellCount_one_eq_ite_t12766 (δ := δ) hx1 rows hk2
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
    obtain ⟨hk2, _, _⟩ := I1_k_bounds_t12766 hx3 hk
    have hx1 : 1 < x := by linarith
    have hk0 : (0 : ℝ) < k := by
      have : (2 : ℝ) ≤ k := by exact_mod_cast hk2
      linarith
    have hratio_lt : Real.log (k : ℝ) / Real.log x < 1 :=
      (div_lt_one hL0).mpr (Real.log_lt_log hk0 hklt)
    have hcell := primeCellCount_one_eq_ite_t12766 (δ := δ) hx1 rows hk2
    rw [hcell, if_neg]
    intro h
    linarith [h.2.1, hratio_lt, hδge]

/-- The reciprocal reference width beats every logarithmic power. PROVED. -/
private theorem eventually_inv_width_le_t12766 {A : ℝ} (_hA : 0 < A) :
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
private theorem norm_referenceAverage_le_sum_t12766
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
private theorem referenceAverage_diff_le_inv_width_t12766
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
private theorem primeCellCount_one_mem_unit_t12766
    {δ x : ℝ} (hx : 3 ≤ x) (rows : List ((Fin 1 → ℝ) × ℝ × Bool)) {k : ℕ}
    (hk : k ∈ Finset.Ioc ⌊x - referenceWidth x⌋₊ ⌊x⌋₊) :
    0 ≤ primeCellCount 1 δ rows x k ∧ primeCellCount 1 δ rows x k ≤ 1 := by
  obtain ⟨hk2, _, _⟩ := I1_k_bounds_t12766 hx hk
  have hx1 : 1 < x := by linarith
  rw [primeCellCount_one_eq_ite_t12766 hx1 rows hk2]
  split_ifs <;> simp

/-- The prime indicator takes values in the unit interval. PROVED. -/
private theorem primeWeight_mem_unit_t12766 (k : ℕ) :
    0 ≤ primeWeight k ∧ primeWeight k ≤ 1 := by
  unfold primeWeight
  split_ifs <;> simp

/-- If a one-prime cell vanishes below the right endpoint, the window sum is at most one.
PROVED. -/
private theorem dim_one_sum_le_one_of_vanish_t12766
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
    have hend := (primeCellCount_one_mem_unit_t12766 (δ := δ) hx rows hxmem).2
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

/-- LEAF: Step 1 of 4, the principal character bound in one prime coordinate. For a fixed
positive minimum exponent and finitely many affine row constraints on one prime, there is
a nonnegative density such that the normalized average of the one-prime cell count at the
principal character differs from that density over log x by at most a constant times any
negative power of log x, uniformly over moduli at most a power of log x and over large x. -/
theorem leaf_prime_cell_principal_dim_one
    {δ : ℝ} (hδ : 0 < δ) (rows : List ((Fin 1 → ℝ) × ℝ × Bool)) :
    ∃ v : ℝ, 0 ≤ v ∧
      ∀ A : ℝ, 0 < A → ∃ C X : ℝ, ∀ x : ℝ, X ≤ x → ∀ q : ℕ,
        1 ≤ q → (q : ℝ) ≤ Real.log x ^ A →
        ∀ χ : DirichletCharacter ℂ q, χ = 1 →
          ‖referenceAverage (primeCellCount 1 δ rows) x χ -
            Thm2.delta χ * v / Real.log x‖ ≤ C * Real.log x ^ (-A) := by
  obtain hvan | hpr := eventually_dim_one_dichotomy_t12766 hδ rows
  · refine ⟨0, le_rfl, ?_⟩
    intro A hA
    obtain ⟨X1, hX1⟩ := eventually_atTop.mp hvan
    obtain ⟨X2, hX2⟩ := eventually_atTop.mp (eventually_inv_width_le_t12766 hA)
    refine ⟨1, max (max X1 X2) 3, ?_⟩
    intro x hx q hq hqx χ hχ
    have hx3 : 3 ≤ x := le_trans (le_max_right _ _) hx
    have hx1 : X1 ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hx
    have hx2 : X2 ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hx
    have hsum := dim_one_sum_le_one_of_vanish_t12766 hx3 rows (hX1 x hx1)
    have hnn : ∀ k ∈ Finset.Ioc ⌊x - referenceWidth x⌋₊ ⌊x⌋₊,
        0 ≤ primeCellCount 1 δ rows x k :=
      fun k hk => (primeCellCount_one_mem_unit_t12766 hx3 rows hk).1
    have havg :=
      norm_referenceAverage_le_sum_t12766 (a := primeCellCount 1 δ rows) hx3 hnn hsum χ
    have hδχ : Thm2.delta χ = 1 := by simp [Thm2.delta, hχ]
    have hxpos : 0 < x := by linarith
    have hYpos : 0 < referenceWidth x := by
      unfold referenceWidth
      positivity
    have hlog : 0 < Real.log x := Real.log_pos (by linarith)
    have hrhs : (0 : ℝ) ≤ Real.log x ^ (-A) := Real.rpow_nonneg hlog.le _
    simp [hδχ]
    refine havg.trans ?_
    have : 1 / referenceWidth x ≤ Real.log x ^ (-A) := hX2 x hx2
    simpa [one_mul] using this
  · refine ⟨1, zero_le_one, ?_⟩
    intro A hA
    obtain ⟨Cp, Xp, hpden⟩ := prime_density_I1 A hA
    obtain ⟨X1, hX1⟩ := eventually_atTop.mp hpr
    obtain ⟨X2, hX2⟩ := eventually_atTop.mp (eventually_inv_width_le_t12766 hA)
    refine ⟨Cp + 1, max (max (max Xp X1) X2) 3, ?_⟩
    intro x hx q hq hqx χ hχ
    have hx3 : 3 ≤ x := le_trans (le_max_right _ _) hx
    have hxXp : Xp ≤ x := by
      have : Xp ≤ max (max (max Xp X1) X2) 3 :=
        le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _))
      exact this.trans hx
    have hx1 : X1 ≤ x := by
      have : X1 ≤ max (max (max Xp X1) X2) 3 :=
        le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_left _ _))
      exact this.trans hx
    have hx2 : X2 ≤ x := by
      have : X2 ≤ max (max (max Xp X1) X2) 3 :=
        le_trans (le_max_right _ _) (le_max_left _ _)
      exact this.trans hx
    have hdiff :=
      referenceAverage_diff_le_inv_width_t12766 (a := primeCellCount 1 δ rows)
        (b := fun _ k => primeWeight k) hx3
        (fun k hk hklt => hX1 x hx1 k hk hklt)
        (fun k hk => primeCellCount_one_mem_unit_t12766 hx3 rows hk)
        (fun k _ => primeWeight_mem_unit_t12766 k) χ
    have hpd := hpden x hxXp q hq hqx χ
    have hδχ : Thm2.delta χ = 1 := by simp [Thm2.delta, hχ]
    have hlog : 0 < Real.log x := Real.log_pos (by linarith)
    have hrhs : 0 ≤ Real.log x ^ (-A) := Real.rpow_nonneg hlog.le _
    have htri :
        ‖referenceAverage (primeCellCount 1 δ rows) x χ -
            Thm2.delta χ * (1 : ℝ) / Real.log x‖ ≤
          ‖referenceAverage (primeCellCount 1 δ rows) x χ -
              referenceAverage (fun _ k => primeWeight k) x χ‖ +
            ‖referenceAverage (fun _ k => primeWeight k) x χ -
              Thm2.delta χ * (1 : ℝ) / Real.log x‖ := by
      simpa [sub_eq_add_neg, add_comm, add_left_comm, add_assoc] using
        norm_add_le
          (referenceAverage (primeCellCount 1 δ rows) x χ -
            referenceAverage (fun _ k => primeWeight k) x χ)
          (referenceAverage (fun _ k => primeWeight k) x χ -
            Thm2.delta χ * (1 : ℝ) / Real.log x)
    refine htri.trans ?_
    have hinv : 1 / referenceWidth x ≤ Real.log x ^ (-A) := hX2 x hx2
    have hsumle :
        1 / referenceWidth x + Cp * Real.log x ^ (-A) ≤
          (Cp + 1) * Real.log x ^ (-A) := by
      have : Cp * Real.log x ^ (-A) + 1 * Real.log x ^ (-A) =
          (Cp + 1) * Real.log x ^ (-A) := by ring
      linarith
    have hsumle' :
        Real.log x ^ (-A) + Cp * Real.log x ^ (-A) ≤
          (Cp + 1) * Real.log x ^ (-A) := by
      linarith
    exact (add_le_add (hdiff.trans hinv) hpd).trans hsumle'

/-- LEAF: Step 2 of 4, the nonprincipal character bound in one prime coordinate. For a
fixed positive minimum exponent and finitely many affine row constraints on one prime,
the normalized average of the one-prime cell count at every nonprincipal character is at
most a constant times any negative power of log x, uniformly over moduli at most a power
of log x and over large x. -/
theorem leaf_prime_cell_nonprincipal_dim_one
    {δ : ℝ} (hδ : 0 < δ) (rows : List ((Fin 1 → ℝ) × ℝ × Bool)) :
    ∀ A : ℝ, 0 < A → ∃ C X : ℝ, ∀ x : ℝ, X ≤ x → ∀ q : ℕ,
      1 ≤ q → (q : ℝ) ≤ Real.log x ^ A →
      ∀ χ : DirichletCharacter ℂ q, χ ≠ 1 →
        ‖referenceAverage (primeCellCount 1 δ rows) x χ‖ ≤
          C * Real.log x ^ (-A) := by
  obtain hvan | hpr := eventually_dim_one_dichotomy_t12766 hδ rows
  · intro A hA
    obtain ⟨X1, hX1⟩ := eventually_atTop.mp hvan
    obtain ⟨X2, hX2⟩ := eventually_atTop.mp (eventually_inv_width_le_t12766 hA)
    refine ⟨1, max (max X1 X2) 3, ?_⟩
    intro x hx q hq hqx χ hχ
    have hx3 : 3 ≤ x := le_trans (le_max_right _ _) hx
    have hx1 : X1 ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hx
    have hx2 : X2 ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hx
    have hsum := dim_one_sum_le_one_of_vanish_t12766 hx3 rows (hX1 x hx1)
    have hnn : ∀ k ∈ Finset.Ioc ⌊x - referenceWidth x⌋₊ ⌊x⌋₊,
        0 ≤ primeCellCount 1 δ rows x k :=
      fun k hk => (primeCellCount_one_mem_unit_t12766 hx3 rows hk).1
    have havg :=
      norm_referenceAverage_le_sum_t12766 (a := primeCellCount 1 δ rows) hx3 hnn hsum χ
    have hinv : 1 / referenceWidth x ≤ Real.log x ^ (-A) := hX2 x hx2
    exact havg.trans (by simpa using hinv)
  · intro A hA
    obtain ⟨Cp, Xp, hpden⟩ := prime_density_I1 A hA
    obtain ⟨X1, hX1⟩ := eventually_atTop.mp hpr
    obtain ⟨X2, hX2⟩ := eventually_atTop.mp (eventually_inv_width_le_t12766 hA)
    refine ⟨Cp + 1, max (max (max Xp X1) X2) 3, ?_⟩
    intro x hx q hq hqx χ hχ
    have hx3 : 3 ≤ x := le_trans (le_max_right _ _) hx
    have hxXp : Xp ≤ x := by
      have : Xp ≤ max (max (max Xp X1) X2) 3 :=
        le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _))
      exact this.trans hx
    have hx1 : X1 ≤ x := by
      have : X1 ≤ max (max (max Xp X1) X2) 3 :=
        le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_left _ _))
      exact this.trans hx
    have hx2 : X2 ≤ x := by
      have : X2 ≤ max (max (max Xp X1) X2) 3 :=
        le_trans (le_max_right _ _) (le_max_left _ _)
      exact this.trans hx
    have hdiff :=
      referenceAverage_diff_le_inv_width_t12766 (a := primeCellCount 1 δ rows)
        (b := fun _ k => primeWeight k) hx3
        (fun k hk hklt => hX1 x hx1 k hk hklt)
        (fun k hk => primeCellCount_one_mem_unit_t12766 hx3 rows hk)
        (fun k _ => primeWeight_mem_unit_t12766 k) χ
    have hpd := hpden x hxXp q hq hqx χ
    have hδχ : Thm2.delta χ = 0 := by simp [Thm2.delta, hχ]
    have hpd0 : ‖referenceAverage (fun _ k => primeWeight k) x χ‖ ≤
        Cp * Real.log x ^ (-A) := by
      simpa [hδχ] using hpd
    have htri :
        ‖referenceAverage (primeCellCount 1 δ rows) x χ‖ ≤
          ‖referenceAverage (primeCellCount 1 δ rows) x χ -
              referenceAverage (fun _ k => primeWeight k) x χ‖ +
            ‖referenceAverage (fun _ k => primeWeight k) x χ‖ := by
      simpa [sub_eq_add_neg] using
        norm_add_le
          (referenceAverage (primeCellCount 1 δ rows) x χ -
            referenceAverage (fun _ k => primeWeight k) x χ)
          (referenceAverage (fun _ k => primeWeight k) x χ)
    have hinv : 1 / referenceWidth x ≤ Real.log x ^ (-A) := hX2 x hx2
    have hlog : 0 < Real.log x := Real.log_pos (by linarith)
    refine htri.trans ?_
    have hsumle :
        1 / referenceWidth x + Cp * Real.log x ^ (-A) ≤
          (Cp + 1) * Real.log x ^ (-A) := by
      have : Cp * Real.log x ^ (-A) + Real.log x ^ (-A) =
          (Cp + 1) * Real.log x ^ (-A) := by ring
      linarith
    have hsumle' :
        Real.log x ^ (-A) + Cp * Real.log x ^ (-A) ≤
          (Cp + 1) * Real.log x ^ (-A) := by
      linarith
    exact (add_le_add (hdiff.trans hinv) hpd0).trans hsumle'

/-- LEAF: Step 3 of 4, the principal character bound in at least two prime coordinates.
For at least two prime coordinates, a fixed positive minimum exponent and finitely many
affine row constraints, there is a nonnegative density such that the normalized average
of the multi-prime cell count at the principal character differs from that density over
log x by at most a constant times any negative power of log x, uniformly over moduli at
most a power of log x and over large x. -/
theorem leaf_prime_cell_principal_dim_ge_two
    (r : ℕ) (hr : 2 ≤ r) {δ : ℝ} (hδ : 0 < δ)
    (rows : List ((Fin r → ℝ) × ℝ × Bool)) :
    ∃ v : ℝ, 0 ≤ v ∧
      ∀ A : ℝ, 0 < A → ∃ C X : ℝ, ∀ x : ℝ, X ≤ x → ∀ q : ℕ,
        1 ≤ q → (q : ℝ) ≤ Real.log x ^ A →
        ∀ χ : DirichletCharacter ℂ q, χ = 1 →
          ‖referenceAverage (primeCellCount r δ rows) x χ -
            Thm2.delta χ * v / Real.log x‖ ≤ C * Real.log x ^ (-A) := by
  sorry

/-- LEAF: Step 4 of 4, the nonprincipal character bound in at least two prime
coordinates. For at least two prime coordinates, a fixed positive minimum exponent and
finitely many affine row constraints, the normalized average of the multi-prime cell
count at every nonprincipal character is at most a constant times any negative power of
log x, uniformly over moduli at most a power of log x and over large x. -/
theorem leaf_prime_cell_nonprincipal_dim_ge_two
    (r : ℕ) (hr : 2 ≤ r) {δ : ℝ} (hδ : 0 < δ)
    (rows : List ((Fin r → ℝ) × ℝ × Bool)) :
    ∀ A : ℝ, 0 < A → ∃ C X : ℝ, ∀ x : ℝ, X ≤ x → ∀ q : ℕ,
      1 ≤ q → (q : ℝ) ≤ Real.log x ^ A →
      ∀ χ : DirichletCharacter ℂ q, χ ≠ 1 →
        ‖referenceAverage (primeCellCount r δ rows) x χ‖ ≤
          C * Real.log x ^ (-A) := by
  sorry

/-- A cell with no prime coordinates vanishes away from k equal to one. PROVED. -/
private theorem primeCellCount_zero_dim_zero
    {δ : ℝ} (rows : List ((Fin 0 → ℝ) × ℝ × Bool)) (x : ℝ) {k : ℕ} (hk1 : k ≠ 1) :
    primeCellCount 0 δ rows x k = 0 := by
  unfold primeCellCount
  rw [Nat.cast_eq_zero, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro p hp hcond
  rcases hcond with ⟨hprod, -, -⟩
  have h1 : (∏ i : Fin 0, p i) = 1 := by simp
  rw [h1] at hprod
  exact hk1 hprod.symm

/-- The zero-dimensional cell count has reference density zero. PROVED. -/
private theorem primeCellCount_dim_zero_referenceDensity
    {δ : ℝ} (hδ : 0 < δ) (rows : List ((Fin 0 → ℝ) × ℝ × Bool)) :
    ∃ v : ℝ, 0 ≤ v ∧ ReferenceDensity v (primeCellCount 0 δ rows) := by
  refine ⟨0, le_rfl, ?_⟩
  intro A hA
  refine ⟨0, 3, ?_⟩
  intro x hx q hq hqx χ
  have hterm : ∀ k ∈ Finset.Ioc ⌊x - referenceWidth x⌋₊ ⌊x⌋₊,
      (primeCellCount 0 δ rows x k : ℂ) * χ (k : ZMod q) = 0 := by
    intro k hk
    have hk1 : k ≠ 1 := by
      intro hk1
      have hk0 : k ≠ 0 := by omega
      have hlo := (Nat.floor_lt' hk0).mp (Finset.mem_Ioc.mp hk).1
      have hwh := referenceWidth_lt_half_x hx
      have hkreal : (k : ℝ) = 1 := by exact_mod_cast hk1
      linarith
    rw [primeCellCount_zero_dim_zero (δ := δ) rows x hk1]
    simp
  have hsum : (∑ k ∈ Finset.Ioc ⌊x - referenceWidth x⌋₊ ⌊x⌋₊,
      (primeCellCount 0 δ rows x k : ℂ) * χ (k : ZMod q)) = 0 :=
    Finset.sum_eq_zero hterm
  unfold referenceAverage
  rw [hsum]
  simp

/-- The principal and nonprincipal character bounds combine into the full reference
density estimate by taking the larger constant and using that the density factor of a
nonprincipal character is zero. PROVED. -/
private theorem referenceDensity_of_halves (r : ℕ) {δ : ℝ}
    (rows : List ((Fin r → ℝ) × ℝ × Bool))
    (hprinc : ∃ v : ℝ, 0 ≤ v ∧
      ∀ A : ℝ, 0 < A → ∃ C X : ℝ, ∀ x : ℝ, X ≤ x → ∀ q : ℕ,
        1 ≤ q → (q : ℝ) ≤ Real.log x ^ A →
        ∀ χ : DirichletCharacter ℂ q, χ = 1 →
          ‖referenceAverage (primeCellCount r δ rows) x χ -
            Thm2.delta χ * v / Real.log x‖ ≤ C * Real.log x ^ (-A))
    (hnon : ∀ A : ℝ, 0 < A → ∃ C X : ℝ, ∀ x : ℝ, X ≤ x → ∀ q : ℕ,
      1 ≤ q → (q : ℝ) ≤ Real.log x ^ A →
      ∀ χ : DirichletCharacter ℂ q, χ ≠ 1 →
        ‖referenceAverage (primeCellCount r δ rows) x χ‖ ≤
          C * Real.log x ^ (-A)) :
    ∃ v : ℝ, 0 ≤ v ∧ ReferenceDensity v (primeCellCount r δ rows) := by
  obtain ⟨v, hv0, hpb⟩ := hprinc
  refine ⟨v, hv0, ?_⟩
  intro A hA
  obtain ⟨Cp, Xp, hp⟩ := hpb A hA
  obtain ⟨Cn, Xn, hn⟩ := hnon A hA
  refine ⟨max Cp Cn, max (max Xp Xn) (Real.exp 1), ?_⟩
  intro x hx q hq hqx χ
  have hxe : Real.exp 1 ≤ x := le_trans (le_max_right _ _) hx
  have hx1 : 1 ≤ x := by
    have h := Real.add_one_le_exp (1 : ℝ)
    linarith only [h, hxe]
  have hlog : 0 ≤ Real.log x := Real.log_nonneg hx1
  have hrpow : 0 ≤ Real.log x ^ (-A) := Real.rpow_nonneg hlog (-A)
  have hxXp : Xp ≤ x :=
    le_trans (le_trans (le_max_left Xp Xn) (le_max_left _ _)) hx
  have hxXn : Xn ≤ x :=
    le_trans (le_trans (le_max_right Xp Xn) (le_max_left _ _)) hx
  by_cases hχ : χ = 1
  · have h := hp x hxXp q hq hqx χ hχ
    exact h.trans (mul_le_mul_of_nonneg_right (le_max_left Cp Cn) hrpow)
  · have hdelta : Thm2.delta χ = 0 := by
      simp [Thm2.delta, hχ]
    have he : referenceAverage (primeCellCount r δ rows) x χ -
        Thm2.delta χ * v / Real.log x =
        referenceAverage (primeCellCount r δ rows) x χ := by
      rw [hdelta]
      simp
    rw [he]
    have h := hn x hxXn q hq hqx χ hχ
    exact h.trans (mul_le_mul_of_nonneg_right (le_max_right Cp Cn) hrpow)

/-- The split statement: a prime cell count has a reference density. The cases are the
number of prime coordinates and the character being principal or not. PROVED from the four
open leaves and the zero-coordinate case. -/
theorem leaf_prime_cell_reference_density_split (r : ℕ) {δ : ℝ} (hδ : 0 < δ)
    (rows : List ((Fin r → ℝ) × ℝ × Bool)) :
    ∃ v : ℝ, 0 ≤ v ∧ ReferenceDensity v (primeCellCount r δ rows) := by
  rcases Nat.eq_zero_or_pos r with hr0 | hrpos
  · subst hr0
    exact primeCellCount_dim_zero_referenceDensity hδ rows
  · by_cases hr1 : r = 1
    · subst hr1
      exact referenceDensity_of_halves 1 rows
        (leaf_prime_cell_principal_dim_one hδ rows)
        (leaf_prime_cell_nonprincipal_dim_one hδ rows)
    · have hr2 : 2 ≤ r := by omega
      exact referenceDensity_of_halves r rows
        (leaf_prime_cell_principal_dim_ge_two r hr2 hδ rows)
        (leaf_prime_cell_nonprincipal_dim_ge_two r hr2 hδ rows)

end LeanLab.BHP1997.P02Buchstab
