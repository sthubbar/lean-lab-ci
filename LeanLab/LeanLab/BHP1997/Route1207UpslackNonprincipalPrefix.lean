/-
Burst burst-20261207, session S2, unit S2-01 KEEP GOING, BHP1997, route step
`Prep1121UpslackRoute.upslack_nonprincipal_prefix`, a leaf under
`UpperShortC165Leaves.upper_normalized_raw_conditions_slack`.
P0069 Baker Harman Pintz 1997, page 3 display 1.8 for a non-principal character, page 53 for b1.

The leaf `upslack_nonprincipal_prefix` asks, for the coefficient `(v / D) b1`, that the twisted
prefix sums over J are `O(Y L^-A)` for every character modulo `q <= L^A` other than the principal
one. Its docstring says: by partial summation against the bounded slowly varying factor `v / D`
it reduces to the twisted prefix sums of b1, and those come from the prime number theorem
applied to g, h, j and the kept part of k.

This file does both steps.
* PROVED, `route1207_np_prefix_of_raw`: the partial summation. The complex twisted prefix sums of
  `(v / D) b1` are at most `2 M` times a bound for those of the raw weight, with
  `M = |v| / c + 2 |v| |K| / c^2`. It reuses `upslack_abel_lipschitz` for the real and imaginary
  parts and `upslack_inv_lipschitz`, `upslack_lam_bound` of Prep1121UpslackPrincipal.
* PROVED, `route1207_raw_np_prefix_of_pieces`: the raw weight is `g - h + j - kept`, so its
  twisted prefix sums follow from those of the four pieces by the triangle inequality.
* LEAF, four of them, one per piece: the twisted prefix sums of g, h, j and the kept part of k,
  each `O(Y L^-A)` for a non-principal character modulo `q <= L^A`. Cited: the prime number
  theorem in arithmetic progressions with the Siegel Walfisz bound, as page 53 says "from the
  prime number theorem", with the Buchstab type decomposition of the pieces.
* PROVED, `route1207_nonprincipal_prefix_wired`, with the statement of
  `upslack_nonprincipal_prefix` by `type_of%`, from the four leaves.

New file, no new definition, no existing statement changed.
AI wrote the Lean code. Binary Goldbach is open; nothing here changes that.
-/
import LeanLab.BHP1997.Prep1121UpslackRoute
import LeanLab.BHP1997.Prep1121UpslackPrincipal

namespace LeanLab.BHP1997.DecompC165d
open Classical Complex Decomp132 DecompC165b

/-- LEAF: P0069 page 53 and page 3 display 1.8. HARD. For a non-principal character modulo
`q <= L^A`, the twisted prefix sums over J of g_m = psi(m, Y^c1) are `O(Y L^-A)` for every `A`.
Siegel Walfisz with the Buchstab identity for the sifted indicator. -/
theorem route1207_np_prefix_g
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) {A : ℝ} (hA : 0 < A) :
    ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ Real.log x ^ A →
      ∀ χ : DirichletCharacter ℂ q, χ ≠ 1 → ∀ t : ℝ, t ≤ 2 * x ^ (11 / 20 + ε) →
        ‖∑ m ∈ (rightInterval ε x).filter (fun m : ℕ => (m : ℝ) ≤ t),
          ((upperG ε (x ^ (11 / 20 + ε)) m : ℝ) : ℂ) * χ (m : ZMod q)‖ ≤
            C * x ^ (11 / 20 + ε) * Real.log x ^ (-A) := by
  obtain ⟨C0, hC0, hRCI⟩ :=
    LeanLab.BHP1997.Rough514.rough_character_interval (c := 1 / 100) (by norm_num) A hA
  have hceil : ∀ (n : ℕ), n ≠ 0 → ∀ w : ℝ,
      upperRough n w = LeanLab.BHP1997.Task308.roughIndicator n ⌈w⌉₊ := by
    intro n hn w
    by_cases h : ∀ p ∈ n.primeFactors, w ≤ (p : ℝ)
    · unfold upperRough
      rw [ite_eq_left h]
      symm
      refine (LeanLab.BHP1997.Task308.rough_indicator_support _ _).mpr (fun p hp hpw hpn => ?_)
      exact (not_lt_of_ge (Nat.ceil_le.mpr (h p (Nat.mem_primeFactors.mpr ⟨hp, hpn, hn⟩)))) hpw
    · unfold upperRough
      rw [ite_eq_right h]
      unfold LeanLab.BHP1997.Task308.roughIndicator
      rw [ite_eq_right]
      intro hok
      have h1 : LeanLab.BHP1997.Task308.roughIndicator n ⌈w⌉₊ = 1 := ite_eq_left hok
      apply h
      intro p hp
      obtain ⟨hpp, hpn, _⟩ := Nat.mem_primeFactors.mp hp
      exact Nat.ceil_le.mp (le_of_not_gt (fun hpw =>
        (LeanLab.BHP1997.Task308.rough_indicator_support _ _).mp h1 p hpp hpw hpn))
  have hIoc : ∀ (x t : ℝ),
      (rightInterval ε x).filter (fun m : ℕ => (m : ℝ) ≤ t) =
        Finset.Ioc ⌊x ^ (11 / 20 + ε)⌋₊
          (min ⌊2 * x ^ (11 / 20 + ε)⌋₊ ⌊t⌋₊) := by
    intro x t
    ext m
    simp only [rightInterval, Finset.mem_filter, Finset.mem_Ioc]
    constructor
    · rintro ⟨⟨hA', hC⟩, hmt⟩
      refine ⟨hA', le_min hC ?_⟩
      by_cases ht : 0 ≤ t
      · exact (Nat.le_floor_iff ht).mpr hmt
      · exfalso
        have hfl : ⌊t⌋₊ = 0 := Nat.floor_of_nonpos (le_of_lt (not_le.mp ht))
        have hm0 : 0 < m := by omega
        have hmR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm0
        linarith
    · rintro ⟨hA', hB⟩
      refine ⟨⟨hA', le_trans hB (min_le_left _ _)⟩, ?_⟩
      have hlefloor : m ≤ ⌊t⌋₊ := le_trans hB (min_le_right _ _)
      by_cases ht : 0 ≤ t
      · exact (Nat.le_floor_iff ht).mp hlefloor
      · exfalso
        have hfl : ⌊t⌋₊ = 0 := Nat.floor_of_nonpos (le_of_lt (not_le.mp ht))
        omega
  have htwo : ∀ {x e : ℝ}, 8 ≤ x → e ≤ 3 / 5 → 2 * x ^ e ≤ x := by
    intro x e hx he
    have hx0 : 0 < x := by linarith
    have hx1 : 1 ≤ x := by linarith
    have h8pow : (2 : ℝ) ≤ (8 : ℝ) ^ ((2 : ℝ) / 5) := by
      have hpow : (2 : ℝ) ^ 5 ≤ ((8 : ℝ) ^ ((2 : ℝ) / 5)) ^ 5 := by
        have heq : ((8 : ℝ) ^ ((2 : ℝ) / 5)) ^ 5 = (8 : ℝ) ^ (((2 : ℝ) / 5) * 5) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 8)]
          norm_num
        rw [heq]
        norm_num
      exact (pow_le_pow_iff_left₀ (by norm_num : (0 : ℝ) ≤ 2)
        (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 8) _)
        (by norm_num : (5 : ℕ) ≠ 0)).mp hpow
    have hx25 : (2 : ℝ) ≤ x ^ ((2 : ℝ) / 5) :=
      le_trans h8pow (Real.rpow_le_rpow (by norm_num) hx (by norm_num))
    have hxe : x ^ e ≤ x ^ ((3 : ℝ) / 5) := Real.rpow_le_rpow_of_exponent_le hx1 he
    have hxsplit : x = x ^ ((3 : ℝ) / 5) * x ^ ((2 : ℝ) / 5) := by
      rw [← Real.rpow_add (by linarith : (0 : ℝ) < x)]
      norm_num
    have h1 : 2 * x ^ e ≤ 2 * x ^ ((3 : ℝ) / 5) :=
      mul_le_mul_of_nonneg_left hxe (by norm_num)
    have h2 : 2 * x ^ ((3 : ℝ) / 5) ≤ x ^ ((3 : ℝ) / 5) * x ^ ((2 : ℝ) / 5) := by
      have h35 : 0 ≤ x ^ ((3 : ℝ) / 5) := Real.rpow_nonneg (by linarith) _
      have := mul_le_mul_of_nonneg_left hx25 h35
      nlinarith
    linarith [h1, h2, hxsplit]
  have hc1lower : (1 : ℝ) / 100 ≤ (11 / 20 + ε) * upperC1 ε := by
    have h2 : (1 : ℝ) / 50 ≤ upperC1 ε := by
      unfold upperC1
      have hconst : (1 : ℝ) / 50 ≤
          (1 + 7 * (2 * (1 / 16 - 1 / 10 ^ 5))) / 15 - 1 / 10 ^ 8 := by norm_num
      linarith
    have h1 : (11 : ℝ) / 20 ≤ 11 / 20 + ε := by linarith
    have hprod := mul_le_mul h1 h2 (by norm_num) (by linarith)
    norm_num at hprod ⊢
    linarith
  refine ⟨max (2 * C0) 8, ?_⟩
  intro x hx q hq hqx χ hχ t ht
  have hx8 : 8 ≤ x := le_trans (le_max_right _ _) hx
  have hxC0 : C0 ≤ x := by
    have h1 : 2 * C0 ≤ max (2 * C0) 8 := le_max_left _ _
    have h2 : max (2 * C0) 8 ≤ x := hx
    linarith [hC0]
  have hx1 : (1 : ℝ) ≤ x := by linarith
  have hlog1 : (1 : ℝ) ≤ Real.log x := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    exact (Real.exp_one_lt_three.le).trans (by linarith : (3 : ℝ) ≤ x)
  have hLpos : 0 < Real.log x := by linarith
  have hLA : 0 ≤ Real.log x ^ (-A) := Real.rpow_nonneg (le_of_lt hLpos) _
  set Y : ℝ := x ^ (11 / 20 + ε) with hYdef
  have hYpos : 0 < Y := Real.rpow_pos_of_pos (by linarith) _
  have hY1 : 1 ≤ Y := Real.one_le_rpow hx1 (by linarith)
  set Z : ℕ := ⌈Y ^ upperC1 ε⌉₊ with hZdef
  have hZge : x ^ (1 / 100 : ℝ) ≤ (Z : ℝ) := by
    have hzexpr : Y ^ upperC1 ε = x ^ ((11 / 20 + ε) * upperC1 ε) := by
      rw [hYdef, Real.rpow_mul (by linarith : (0 : ℝ) ≤ x)]
    have h1 : x ^ (1 / 100 : ℝ) ≤ x ^ ((11 / 20 + ε) * upperC1 ε) :=
      Real.rpow_le_rpow_of_exponent_le hx1 hc1lower
    have h2 : Y ^ upperC1 ε ≤ (Z : ℝ) := by
      rw [hZdef]; exact Nat.le_ceil _
    calc x ^ (1 / 100 : ℝ) ≤ x ^ ((11 / 20 + ε) * upperC1 ε) := h1
      _ = Y ^ upperC1 ε := hzexpr.symm
      _ ≤ (Z : ℝ) := h2
  set L : ℕ := ⌊Y⌋₊ with hLdef
  set U : ℕ := min ⌊2 * Y⌋₊ ⌊t⌋₊ with hUdef
  have hL1 : 1 ≤ L := by
    rw [hLdef]
    exact Nat.le_floor (by simpa using hY1)
  have hUle : (U : ℝ) ≤ 2 * Y := by
    have h1 : U ≤ ⌊2 * Y⌋₊ := by rw [hUdef]; exact min_le_left _ _
    have h2 : (⌊2 * Y⌋₊ : ℝ) ≤ 2 * Y := Nat.floor_le (by positivity)
    exact le_trans (by exact_mod_cast h1) h2
  have hUx : (U : ℝ) ≤ x := by
    have he : (11 : ℝ) / 20 + ε ≤ 3 / 5 := by linarith
    have h2Y : 2 * Y ≤ x := by
      have := htwo hx8 he
      simpa [hYdef] using this
    linarith
  have hsum :
      ∑ m ∈ (rightInterval ε x).filter (fun m : ℕ => (m : ℝ) ≤ t),
          ((upperG ε (x ^ (11 / 20 + ε)) m : ℝ) : ℂ) * χ (m : ZMod q)
      = ∑ n ∈ Finset.Ioc L U,
          ((LeanLab.BHP1997.Task308.roughIndicator n Z : ℝ) : ℂ) * χ (n : ZMod q) := by
    rw [hIoc]
    apply Finset.sum_congr rfl
    intro m hm
    have hm0 : m ≠ 0 := by
      have hLm : L < m := (Finset.mem_Ioc.mp hm).1
      omega
    have hG : upperG ε (x ^ (11 / 20 + ε)) m = upperRough m (Y ^ upperC1 ε) := by
      rw [hYdef]; rfl
    rw [hG, hceil m hm0 (Y ^ upperC1 ε)]
  rw [hsum]
  have hbound := hRCI x hxC0 q hq hqx χ hχ Z hZge L U hL1 hUx
  calc ‖∑ n ∈ Finset.Ioc L U,
          ((LeanLab.BHP1997.Task308.roughIndicator n Z : ℝ) : ℂ) * χ (n : ZMod q)‖
      ≤ C0 * (U : ℝ) * Real.log x ^ (-A) := hbound
    _ ≤ C0 * (2 * Y) * Real.log x ^ (-A) := by
        apply mul_le_mul_of_nonneg_right ?_ hLA
        exact mul_le_mul_of_nonneg_left hUle (le_of_lt hC0)
    _ = (2 * C0) * Y * Real.log x ^ (-A) := by ring
    _ ≤ max (2 * C0) 8 * Y * Real.log x ^ (-A) := by
        apply mul_le_mul_of_nonneg_right ?_ hLA
        exact mul_le_mul_of_nonneg_right (le_max_left (2 * C0) (8 : ℝ)) (le_of_lt hYpos)
    _ = max (2 * C0) 8 * x ^ (11 / 20 + ε) * Real.log x ^ (-A) := by rw [hYdef]

/-- LEAF: P0069 page 53 and page 3 display 1.8. HARD. The same for h_m, the sum over primes
`Y^c1 <= p1 < Y^c4` dividing m of psi(m / p1, Y^c1). Siegel Walfisz for the primes p1 and the
twisted sifted sums over the cofactor. -/
theorem route1207_np_prefix_h
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) {A : ℝ} (hA : 0 < A) :
    ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ Real.log x ^ A →
      ∀ χ : DirichletCharacter ℂ q, χ ≠ 1 → ∀ t : ℝ, t ≤ 2 * x ^ (11 / 20 + ε) →
        ‖∑ m ∈ (rightInterval ε x).filter (fun m : ℕ => (m : ℝ) ≤ t),
          ((upperH ε (x ^ (11 / 20 + ε)) m : ℝ) : ℂ) * χ (m : ZMod q)‖ ≤
            C * x ^ (11 / 20 + ε) * Real.log x ^ (-A) := by
  sorry

/-- LEAF: P0069 page 53 and page 3 display 1.8. HARD. The same for j_m, the sum over two primes
`Y^c1 <= p2 < p1 < Y^c4` of psi(m / (p1 p2), Y^c1). -/
theorem route1207_np_prefix_j
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) {A : ℝ} (hA : 0 < A) :
    ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ Real.log x ^ A →
      ∀ χ : DirichletCharacter ℂ q, χ ≠ 1 → ∀ t : ℝ, t ≤ 2 * x ^ (11 / 20 + ε) →
        ‖∑ m ∈ (rightInterval ε x).filter (fun m : ℕ => (m : ℝ) ≤ t),
          ((upperJ ε (x ^ (11 / 20 + ε)) m : ℝ) : ℂ) * χ (m : ZMod q)‖ ≤
            C * x ^ (11 / 20 + ε) * Real.log x ^ (-A) := by
  sorry

/-- LEAF: P0069 page 53 and page 3 display 1.8. HARD. The same for the kept part of k_m, the sum
over three primes in the Lemma 33 region of psi(m / (p1 p2 p3), p3). -/
theorem route1207_np_prefix_kept
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) {A : ℝ} (hA : 0 < A) :
    ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ Real.log x ^ A →
      ∀ χ : DirichletCharacter ℂ q, χ ≠ 1 → ∀ t : ℝ, t ≤ 2 * x ^ (11 / 20 + ε) →
        ‖∑ m ∈ (rightInterval ε x).filter (fun m : ℕ => (m : ℝ) ≤ t),
          ((upperKept ε (x ^ (11 / 20 + ε)) m : ℝ) : ℂ) * χ (m : ZMod q)‖ ≤
            C * x ^ (11 / 20 + ε) * Real.log x ^ (-A) := by
  sorry

/-- P0069 page 53: b1 = g - h + j - kept, so the twisted prefix sums of the raw weight follow
from those of the four pieces. PROVED from the four leaves. -/
theorem route1207_raw_np_prefix_of_pieces
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) {A : ℝ} (hA : 0 < A) :
    ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ Real.log x ^ A →
      ∀ χ : DirichletCharacter ℂ q, χ ≠ 1 → ∀ t : ℝ, t ≤ 2 * x ^ (11 / 20 + ε) →
        ‖∑ m ∈ (rightInterval ε x).filter (fun m : ℕ => (m : ℝ) ≤ t),
          ((upperRawWeight ε (x ^ (11 / 20 + ε)) m : ℝ) : ℂ) * χ (m : ZMod q)‖ ≤
            C * x ^ (11 / 20 + ε) * Real.log x ^ (-A) := by
  obtain ⟨Cg, hg⟩ := route1207_np_prefix_g hε hε8 hA
  obtain ⟨Ch, hh⟩ := route1207_np_prefix_h hε hε8 hA
  obtain ⟨Cj, hj⟩ := route1207_np_prefix_j hε hε8 hA
  obtain ⟨Ck, hk⟩ := route1207_np_prefix_kept hε hε8 hA
  refine ⟨max (max (max Cg Ch) (max Cj Ck)) (max (Cg + Ch + Cj + Ck) 4), ?_⟩
  intro x hx q hq hqx χ hχ t ht
  have hx4 : 4 ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hx
  have hxg : Cg ≤ x := le_trans (le_trans (le_trans (le_max_left _ _) (le_max_left _ _))
    (le_max_left _ _)) hx
  have hxh : Ch ≤ x := le_trans (le_trans (le_trans (le_max_right _ _) (le_max_left _ _))
    (le_max_left _ _)) hx
  have hxj : Cj ≤ x := le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _))
    (le_max_left _ _)) hx
  have hxk : Ck ≤ x := le_trans (le_trans (le_trans (le_max_right _ _) (le_max_right _ _))
    (le_max_left _ _)) hx
  have hxs : Cg + Ch + Cj + Ck ≤ x :=
    le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hx
  have hY0 : 0 ≤ x ^ (11 / 20 + ε) := Real.rpow_nonneg (by linarith) _
  have hR : 0 ≤ x ^ (11 / 20 + ε) * Real.log x ^ (-A) :=
    mul_nonneg hY0 (Real.rpow_nonneg (Real.log_nonneg (by linarith)) _)
  have e : ∀ m : ℕ, ((upperRawWeight ε (x ^ (11 / 20 + ε)) m : ℝ) : ℂ) * χ (m : ZMod q) =
      (((upperG ε (x ^ (11 / 20 + ε)) m : ℝ) : ℂ) * χ (m : ZMod q) -
        ((upperH ε (x ^ (11 / 20 + ε)) m : ℝ) : ℂ) * χ (m : ZMod q)) +
      ((upperJ ε (x ^ (11 / 20 + ε)) m : ℝ) : ℂ) * χ (m : ZMod q) -
        ((upperKept ε (x ^ (11 / 20 + ε)) m : ℝ) : ℂ) * χ (m : ZMod q) := by
    intro m; unfold upperRawWeight; push_cast; ring
  simp only [e, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  have h1 := hg x hxg q hq hqx χ hχ t ht
  have h2 := hh x hxh q hq hqx χ hχ t ht
  have h3 := hj x hxj q hq hqx χ hχ t ht
  have h4' := hk x hxk q hq hqx χ hχ t ht
  have hle : ∀ a b c d : ℂ, ‖a - b + c - d‖ ≤ ‖a‖ + ‖b‖ + ‖c‖ + ‖d‖ := by
    intro a b c d
    calc ‖a - b + c - d‖ ≤ ‖a - b + c‖ + ‖d‖ := norm_sub_le _ _
      _ ≤ ‖a - b‖ + ‖c‖ + ‖d‖ := by gcongr; exact norm_add_le _ _
      _ ≤ ‖a‖ + ‖b‖ + ‖c‖ + ‖d‖ := by gcongr; exact norm_sub_le _ _
  refine le_trans (hle _ _ _ _) ?_
  have hsum : Cg * x ^ (11 / 20 + ε) * Real.log x ^ (-A) +
      Ch * x ^ (11 / 20 + ε) * Real.log x ^ (-A) +
      Cj * x ^ (11 / 20 + ε) * Real.log x ^ (-A) +
      Ck * x ^ (11 / 20 + ε) * Real.log x ^ (-A) ≤
      (max (max (max Cg Ch) (max Cj Ck)) (max (Cg + Ch + Cj + Ck) 4)) *
        x ^ (11 / 20 + ε) * Real.log x ^ (-A) := by
    have hm : Cg + Ch + Cj + Ck ≤ max (max (max Cg Ch) (max Cj Ck)) (max (Cg + Ch + Cj + Ck) 4) :=
      le_trans (le_max_left _ _) (le_max_right _ _)
    have := mul_le_mul_of_nonneg_right hm hR
    nlinarith [this]
  linarith

/-- P0069 page 53: partial summation. If the twisted prefix sums of the raw weight over J are at
most `C Y L^-A`, then those of `(v / D) b1` are at most `2 M C Y L^-A` with
`M = |v| / c + 2 |v| |K| / c^2`, for `D >= c > 0` Lipschitz on J. PROVED, real and imaginary
parts through `upslack_abel_lipschitz`. -/
theorem route1207_np_prefix_of_raw
    {ε : ℝ} (hε : 0 < ε) (v : ℝ) {D : ℝ → ℕ → ℝ} {c K : ℝ}
    (hc : 0 < c) (hDc : ∀ x m, c ≤ D x m)
    (hDLip : ∀ x : ℝ, ∀ m ∈ rightInterval ε x, ∀ m' ∈ rightInterval ε x,
      |D x m - D x m'| ≤ K * |(m : ℝ) - m'| / x ^ (11 / 20 + ε))
    {A : ℝ} (hA : 0 < A)
    (hraw : ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ Real.log x ^ A →
      ∀ χ : DirichletCharacter ℂ q, χ ≠ 1 → ∀ t : ℝ, t ≤ 2 * x ^ (11 / 20 + ε) →
        ‖∑ m ∈ (rightInterval ε x).filter (fun m : ℕ => (m : ℝ) ≤ t),
          ((upperRawWeight ε (x ^ (11 / 20 + ε)) m : ℝ) : ℂ) * χ (m : ZMod q)‖ ≤
            C * x ^ (11 / 20 + ε) * Real.log x ^ (-A)) :
    ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ Real.log x ^ A →
      ∀ χ : DirichletCharacter ℂ q, χ ≠ 1 → ∀ t : ℝ, t ≤ 2 * x ^ (11 / 20 + ε) →
        ‖∑ m ∈ (rightInterval ε x).filter (fun m : ℕ => (m : ℝ) ≤ t),
          ((upperNormCoeff ε (fun x m => v / D x m) x m : ℂ) * χ (m : ZMod q))‖ ≤
            C * x ^ (11 / 20 + ε) * Real.log x ^ (-A) := by
  obtain ⟨Cp, hp⟩ := hraw
  set M := |v| / c + 2 * |v| * |K| / c ^ 2 with hM
  have hM0 : 0 ≤ M := by positivity
  refine ⟨max (max Cp 4) (2 * M * Cp), ?_⟩
  intro x hx q hq hqx χ hχ t ht
  have hx4 : 4 ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hx
  have hxp : Cp ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hx
  have hxM : 2 * M * Cp ≤ x := le_trans (le_max_right _ _) hx
  have hY2 := upper_Y_ge_two hε hx4
  set Y := x ^ (11 / 20 + ε) with hYdef
  have hY0 : 0 < Y := by linarith
  have hB : ∀ t' : ℝ, t' ≤ 2 * Y → ‖∑ m ∈ (rightInterval ε x).filter (fun m : ℕ => (m : ℝ) ≤ t'),
      ((upperRawWeight ε Y m : ℝ) : ℂ) * χ (m : ZMod q)‖ ≤ Cp * Y * Real.log x ^ (-A) :=
    fun t' ht' => hp x hxp q hq hqx χ hχ t' ht'
  have hB0 : 0 ≤ Cp * Y * Real.log x ^ (-A) := le_trans (norm_nonneg _) (hB (2 * Y) le_rfl)
  have hG0 : 0 ≤ |v| * |K| / (c ^ 2 * Y) := by positivity
  have hterm : ∀ m ∈ (rightInterval ε x).filter (fun m : ℕ => (m : ℝ) ≤ t),
      ((upperNormCoeff ε (fun x m => v / D x m) x m : ℝ) : ℂ) * χ (m : ZMod q) =
        ((v / D x m : ℝ) : ℂ) * (((upperRawWeight ε Y m : ℝ) : ℂ) * χ (m : ZMod q)) := by
    intro m hm
    have hmJ := (Finset.mem_filter.mp hm).1
    have hY2' : 2 ≤ x ^ (11 / 20 + ε) := hY2
    unfold upperNormCoeff
    rw [if_pos ⟨hY2', hmJ⟩]
    push_cast; ring
  rw [Finset.sum_congr rfl hterm]
  set a : ℕ → ℂ := fun m => ((upperRawWeight ε Y m : ℝ) : ℂ) * χ (m : ZMod q) with ha
  set f : ℕ → ℝ := fun m => v / D x m with hf
  have hlen : ((⌊2 * Y⌋₊ : ℕ) : ℝ) - (⌊Y⌋₊ : ℕ) ≤ 2 * Y := by
    have h1 : ((⌊2 * Y⌋₊ : ℕ) : ℝ) ≤ 2 * Y := Nat.floor_le (by linarith)
    have h2 : Y - 1 < ((⌊Y⌋₊ : ℕ) : ℝ) := Nat.sub_one_lt_floor Y
    linarith
  have hGlen : |v| * |K| / (c ^ 2 * Y) * (((⌊2 * Y⌋₊ : ℕ) : ℝ) - (⌊Y⌋₊ : ℕ)) ≤
      2 * |v| * |K| / c ^ 2 := by
    calc |v| * |K| / (c ^ 2 * Y) * (((⌊2 * Y⌋₊ : ℕ) : ℝ) - (⌊Y⌋₊ : ℕ))
        ≤ |v| * |K| / (c ^ 2 * Y) * (2 * Y) := mul_le_mul_of_nonneg_left hlen hG0
      _ = 2 * |v| * |K| / c ^ 2 := by field_simp
  have hFG : |v| / c + |v| * |K| / (c ^ 2 * Y) * (((⌊2 * Y⌋₊ : ℕ) : ℝ) - (⌊Y⌋₊ : ℕ)) ≤ M := by
    rw [hM]; linarith
  have habel : ∀ (b : ℕ → ℝ), (∀ t' : ℝ, t' ≤ 2 * Y →
      |∑ m ∈ (rightInterval ε x).filter (fun m : ℕ => (m : ℝ) ≤ t'), b m| ≤
        Cp * Y * Real.log x ^ (-A)) →
      |∑ m ∈ (rightInterval ε x).filter (fun m : ℕ => (m : ℝ) ≤ t), f m * b m| ≤
        M * (Cp * Y * Real.log x ^ (-A)) := by
    intro b hb
    have := upslack_abel_lipschitz (s := rightInterval ε x)
      (u := ⌊Y⌋₊) (w := ⌊2 * Y⌋₊) (Nat.floor_mono (by linarith))
      (by unfold rightInterval; exact Finset.Subset.refl _)
      b f (F := |v| / c) (G := |v| * |K| / (c ^ 2 * Y)) (B := Cp * Y * Real.log x ^ (-A))
      (T := 2 * Y) (by positivity) hG0
      (fun m _ => upslack_lam_bound hc hDc x m)
      (fun m hm m' hm' => upslack_inv_lipschitz hc hDc hY0 (hDLip x) hm hm') hb t ht
    exact le_trans this (mul_le_mul_of_nonneg_right hFG hB0)
  have hre : (∑ m ∈ (rightInterval ε x).filter (fun m : ℕ => (m : ℝ) ≤ t), ((f m : ℝ) : ℂ) * a m).re =
      ∑ m ∈ (rightInterval ε x).filter (fun m : ℕ => (m : ℝ) ≤ t), f m * (a m).re := by
    simp [Complex.re_sum, Complex.re_ofReal_mul]
  have him : (∑ m ∈ (rightInterval ε x).filter (fun m : ℕ => (m : ℝ) ≤ t), ((f m : ℝ) : ℂ) * a m).im =
      ∑ m ∈ (rightInterval ε x).filter (fun m : ℕ => (m : ℝ) ≤ t), f m * (a m).im := by
    simp [Complex.im_sum, Complex.im_ofReal_mul]
  have hbre := habel (fun m => (a m).re) (fun t' ht' => by
    have := hB t' ht'
    refine le_trans ?_ this
    have h2 : (∑ m ∈ (rightInterval ε x).filter (fun m : ℕ => (m : ℝ) ≤ t'), a m).re =
        ∑ m ∈ (rightInterval ε x).filter (fun m : ℕ => (m : ℝ) ≤ t'), (a m).re := by
      simp [Complex.re_sum]
    rw [← h2]; exact Complex.abs_re_le_norm _)
  have hbim := habel (fun m => (a m).im) (fun t' ht' => by
    have := hB t' ht'
    refine le_trans ?_ this
    have h2 : (∑ m ∈ (rightInterval ε x).filter (fun m : ℕ => (m : ℝ) ≤ t'), a m).im =
        ∑ m ∈ (rightInterval ε x).filter (fun m : ℕ => (m : ℝ) ≤ t'), (a m).im := by
      simp [Complex.im_sum]
    rw [← h2]; exact Complex.abs_im_le_norm _)
  have hR0 : 0 ≤ Y * Real.log x ^ (-A) :=
    mul_nonneg hY0.le (Real.rpow_nonneg (Real.log_nonneg (by linarith)) _)
  calc _ ≤ |(∑ m ∈ (rightInterval ε x).filter (fun m : ℕ => (m : ℝ) ≤ t),
          ((f m : ℝ) : ℂ) * a m).re| +
        |(∑ m ∈ (rightInterval ε x).filter (fun m : ℕ => (m : ℝ) ≤ t),
          ((f m : ℝ) : ℂ) * a m).im| := Complex.norm_le_abs_re_add_abs_im _
    _ ≤ M * (Cp * Y * Real.log x ^ (-A)) + M * (Cp * Y * Real.log x ^ (-A)) := by
        rw [hre, him]; exact add_le_add hbre hbim
    _ = (2 * M * Cp) * (Y * Real.log x ^ (-A)) := by ring
    _ ≤ max (max Cp 4) (2 * M * Cp) * (Y * Real.log x ^ (-A)) :=
        mul_le_mul_of_nonneg_right (le_max_right _ _) hR0
    _ = _ := by ring

/-- The statement of `upslack_nonprincipal_prefix`, fed by the partial summation and the four
piece leaves. CONDITIONAL on `route1207_np_prefix_g`, `_h`, `_j` and `_kept`. -/
theorem route1207_nonprincipal_prefix_wired : type_of% @upslack_nonprincipal_prefix := by
  intro ε hε hε8 v D c K hc hDc hDLip A hA
  exact route1207_np_prefix_of_raw hε v hc hDc hDLip hA (route1207_raw_np_prefix_of_pieces hε hε8 hA)

end LeanLab.BHP1997.DecompC165d
