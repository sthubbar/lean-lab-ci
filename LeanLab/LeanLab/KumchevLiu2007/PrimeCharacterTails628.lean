/-
Elementary terms in the character reduction of P0088 page 15.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.KumchevLiu2007.PrimeShortIntervalCharacter_Leaves
import LeanLab.KumchevLiu2007.SPLIT_thetaChi_short

namespace LeanLab.KumchevLiu2007.BlockSplit628

open Real Complex LeanLab.KumchevLiu2007 Task556a Task556d
open scoped BigOperators
attribute [local instance] Classical.propDecidable

/-- P0088 page 15, A1.2. The Chebyshev prime power remainder is eventually
bounded by the window length divided by any positive logarithmic power. -/
private theorem chebyshev_tail_le (A ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ X : ℝ in Filter.atTop,
      2 * Real.sqrt X * Real.log X ≤ windowY X ε * Real.log X ^ (-A) := by
  filter_upwards [psc_tail_log_absorb (A / 5) ε hε,
    Filter.eventually_gt_atTop (1 : ℝ)] with X h hX
  have hL : 0 < Real.log X := Real.log_pos hX
  have hp : (Real.log X ^ (A / 5)) ^ (-5 : ℤ) = Real.log X ^ (-A) := by
    rw [← Real.rpow_intCast, ← Real.rpow_mul hL.le]
    congr 1
    push_cast
    ring
  exact h.trans_eq (congrArg (windowY X ε * ·) hp)

/-- P0088 page 15, A1.2. The squarefree prime part of von Mangoldt gives
the theta sum, with the aggregate prime power remainder bounded by Chebyshev. -/
theorem vonMangoldt_prime_tail_clean : type_of% @Split1122A12Corr.vonMangoldt_prime_tail := by
  intro A hA ε hε hε'
  obtain ⟨X0, hX0⟩ := Filter.eventually_atTop.mp (chebyshev_tail_le A ε hε)
  refine ⟨1, max 512 X0, one_pos, ?_⟩
  intro X hX q hq χ u v hu huv hv
  have hXp : 512 ≤ X := (le_max_left _ _).trans hX
  have hW := Split1122A12Corr.window_start_ge ε hε hε' X hXp
  let S := (Finset.range (⌊X⌋₊ + 1)).filter
    (fun m : ℕ => u ≤ (m : ℝ) ∧ (m : ℝ) < v)
  have hS : S = (primeWindow X (windowY X ε)).filter
      (fun m : ℕ => u ≤ (m : ℝ) ∧ (m : ℝ) < v) := by
    ext m
    simp only [S, primeWindow, Finset.mem_filter]
    exact ⟨fun ⟨hx, hl, hm⟩ => ⟨⟨hx, hu.trans hl, hm.trans_le hv⟩, hl, hm⟩,
      fun ⟨hx, hl, hm⟩ => ⟨hx.1, hl, hm⟩⟩
  have hχ : ∀ m : ℕ, ‖χ m‖ ≤ 1 := fun m => DirichletCharacter.norm_le_one χ m
  have hsplit := psc_vonMangoldt_split S (fun m => χ m)
  rw [Finset.sum_sub_distrib, hsplit, add_sub_cancel_left]
  simp only [one_mul]
  calc
    _ ≤ ∑ m ∈ S, (if m.Prime then 0 else (ArithmeticFunction.vonMangoldt m : ℝ)) :=
      psc_tail_norm_le S (fun m => χ m) hχ
    _ ≤ 2 * Real.sqrt X * Real.log X := by
      rw [hS]
      exact psc_tail_global_bound X (windowY X ε) u v (by linarith) (by linarith)
    _ ≤ _ := hX0 X ((le_max_right _ _).trans hX)

/-- P0088 page 15, A1.2. The coprime error is supported on primes dividing
the modulus and on higher prime powers. A bound by the modulus suffices
to show that the former contribution is a fixed logarithmic power. -/
private theorem supported_character_error_le {X Y u v : ℝ} {q : ℕ}
    (hX : 1 ≤ X) (hXY : 0 < X - Y) (hu : X - Y ≤ u) (hv : v ≤ X)
    (a : ℕ → ℂ) (ha : ∀ m, ‖a m‖ ≤ 2) (hc : ∀ m, m.Coprime q → a m = 0) (hq : 0 < q) :
    ‖∑ m ∈ (Finset.range (⌊X⌋₊ + 1)).filter
        (fun m : ℕ => u ≤ (m : ℝ) ∧ (m : ℝ) < v),
      ((ArithmeticFunction.vonMangoldt m : ℝ) : ℂ) * a m‖ ≤
      2 * ((q : ℝ) * Real.log X + 2 * Real.sqrt X * Real.log X) := by
  let S := (Finset.range (⌊X⌋₊ + 1)).filter
    (fun m : ℕ => u ≤ (m : ℝ) ∧ (m : ℝ) < v)
  let T := S.filter (fun m => ¬m.Coprime q)
  have hsame : (∑ m ∈ T, ((ArithmeticFunction.vonMangoldt m : ℝ) : ℂ) * a m) =
      ∑ m ∈ S, ((ArithmeticFunction.vonMangoldt m : ℝ) : ℂ) * a m := by
    simp only [T, Finset.sum_filter]
    refine Finset.sum_congr rfl fun m _ => ?_
    by_cases hm : m.Coprime q
    · simp [hm, hc m hm]
    · simp [hm]
  have hSp : S = (primeWindow X Y).filter (fun m : ℕ => u ≤ (m : ℝ) ∧ (m : ℝ) < v) := by
    ext m
    simp only [S, primeWindow, Finset.mem_filter]
    exact ⟨fun ⟨hx, hl, hm⟩ => ⟨⟨hx, hu.trans hl, hm.trans_le hv⟩, hl, hm⟩,
      fun ⟨hx, hl, hm⟩ => ⟨hx.1, hl, hm⟩⟩
  have hcard : ((T.filter Nat.Prime).card : ℝ) ≤ q := by
    have hi : T.filter Nat.Prime ⊆ Finset.Ioc 0 q := by
      intro m hm
      obtain ⟨ht, hp⟩ := Finset.mem_filter.mp hm
      have hnc := (Finset.mem_filter.mp ht).2
      exact Finset.mem_Ioc.mpr ⟨hp.pos, Nat.le_of_dvd hq ((hp.coprime_iff_not_dvd).not_left.mp hnc)⟩
    exact_mod_cast (Finset.card_le_card hi).trans_eq (by simp)
  have hprime : ∑ m ∈ T, (if m.Prime then (ArithmeticFunction.vonMangoldt m : ℝ) else 0) ≤
      (q : ℝ) * Real.log X := by
    rw [← Finset.sum_filter]
    calc
      _ ≤ ∑ _m ∈ T.filter Nat.Prime, Real.log X := Finset.sum_le_sum fun m hm => by
        obtain ⟨ht, hp⟩ := Finset.mem_filter.mp hm
        have hmv : (m : ℝ) ≤ X := ((Finset.mem_filter.mp (Finset.mem_filter.mp ht).1).2.2).le.trans hv
        rw [ArithmeticFunction.vonMangoldt_apply_prime hp]
        exact Real.log_le_log (by exact_mod_cast hp.pos) hmv
      _ ≤ _ := by
        rw [Finset.sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right hcard (Real.log_nonneg hX)
  have hother : ∑ m ∈ T, (if m.Prime then 0 else (ArithmeticFunction.vonMangoldt m : ℝ)) ≤
      2 * Real.sqrt X * Real.log X := by
    refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      (fun m _ _ => by split_ifs <;> positivity)).trans ?_
    rw [hSp]
    exact psc_tail_global_bound X Y u v hX hXY
  have hmangoldt : ∑ m ∈ T, (ArithmeticFunction.vonMangoldt m : ℝ) ≤
      (q : ℝ) * Real.log X + 2 * Real.sqrt X * Real.log X := by
    refine le_trans (le_of_eq ?_) (add_le_add hprime hother)
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun m _ => by split_ifs <;> simp)
  change ‖∑ m ∈ S, ((ArithmeticFunction.vonMangoldt m : ℝ) : ℂ) * a m‖ ≤ _
  rw [← hsame]
  calc
    _ ≤ ∑ m ∈ T, (ArithmeticFunction.vonMangoldt m : ℝ) * 2 :=
      norm_sum_le_of_le T (fun m _ => by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
        exact mul_le_mul_of_nonneg_left (ha m) ArithmeticFunction.vonMangoldt_nonneg)
    _ = 2 * ∑ m ∈ T, (ArithmeticFunction.vonMangoldt m : ℝ) := by
      rw [← Finset.sum_mul, mul_comm]
    _ ≤ _ := mul_le_mul_of_nonneg_left hmangoldt (by norm_num)

/-- P0088 page 15, A1.2. An arbitrary character error bounded by two
and supported away from units costs at most four window logarithmic units. -/
private theorem supported_character_tail (A B ε : ℝ) (hε : 0 < ε) (hε' : ε ≤ 7 / 18) :
    ∃ X0 : ℝ, ∀ X : ℝ, X0 ≤ X →
      ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ Real.log X ^ B → ∀ u v : ℝ,
        X - windowY X ε ≤ u → v ≤ X →
        ∀ a : ℕ → ℂ, (∀ m, ‖a m‖ ≤ 2) → (∀ m, m.Coprime q → a m = 0) →
        ‖∑ m ∈ (Finset.range (⌊X⌋₊ + 1)).filter
          (fun m : ℕ => u ≤ (m : ℝ) ∧ (m : ℝ) < v),
          ((ArithmeticFunction.vonMangoldt m : ℝ) : ℂ) * a m‖ ≤
          4 * windowY X ε * Real.log X ^ (-A) := by
  obtain ⟨X1, hX1⟩ := Filter.eventually_atTop.mp (chebyshev_tail_le A ε hε)
  obtain ⟨X2, hX2⟩ := Filter.eventually_atTop.mp
    ((isLittleO_log_rpow_rpow_atTop (A + B + 1) (by norm_num : (0 : ℝ) < 7 / 12)).bound one_pos)
  refine ⟨max 512 (max X1 X2), ?_⟩
  intro X hX q hq hqB u v hu hv a ha hc
  have h512 : 512 ≤ X := (le_max_left _ _).trans hX
  have hXpos : 0 < X := by linarith
  have hL : 0 < Real.log X := Real.log_pos (by linarith)
  have hY := Split1122A12Corr.window_start_ge ε hε hε' X h512
  have hPr := hX2 X ((le_max_right _ _).trans ((le_max_right _ _).trans hX))
  rw [one_mul, Real.norm_of_nonneg (Real.rpow_nonneg hL.le _),
    Real.norm_of_nonneg (Real.rpow_nonneg hXpos.le _)] at hPr
  have hQ : (q : ℝ) * Real.log X ≤ windowY X ε * Real.log X ^ (-A) := by
    calc (q : ℝ) * Real.log X ≤ Real.log X ^ B * Real.log X :=
          mul_le_mul_of_nonneg_right hqB hL.le
      _ = Real.log X ^ B * Real.log X ^ (1 : ℝ) := by rw [Real.rpow_one]
      _ = Real.log X ^ (A + B + 1) * Real.log X ^ (-A) := by
        rw [← Real.rpow_add hL, ← Real.rpow_add hL]
        congr 1
        ring
      _ ≤ X ^ (7 / 12 : ℝ) * Real.log X ^ (-A) := by gcongr
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith : (7 / 12 : ℝ) ≤ 7 / 12 + ε / 2))
        (Real.rpow_nonneg hL.le _)
  exact (supported_character_error_le (by linarith) (by linarith) hu hv a ha hc (by omega)).trans
    (by nlinarith [hX1 X ((le_max_left _ _).trans ((le_max_right _ _).trans hX))])

/-- P0088 page 15, A1.2. Passing from the principal character to the
untwisted von Mangoldt sum costs a negligible coprime error. -/
theorem principal_coprime_tail_clean : type_of% @Split1122A12Corr.principal_coprime_tail := by
  intro A hA B hB ε hε hε'
  obtain ⟨X0, hX0⟩ := supported_character_tail A B ε hε hε'
  refine ⟨4, X0, by norm_num, ?_⟩
  intro X hX q hq hqB u v hu huv hv
  let χ : DirichletCharacter ℂ q := 1
  have h := hX0 X hX q hq hqB u v hu hv (fun m => χ m - 1)
    (fun m => (norm_sub_le _ _).trans (by
      rw [norm_one]
      linarith [DirichletCharacter.norm_le_one χ (m : ZMod q)]))
    (fun m hm => sub_eq_zero.mpr (MulChar.one_apply ((ZMod.isUnit_iff_coprime m q).mpr hm)))
  simpa only [mul_sub, mul_one, χ] using h

/-- P0088 page 15, A1.2. Passing to the primitive character costs the
same negligible error on integers sharing a prime factor with the modulus. -/
theorem primitive_reduction_tail_clean : type_of% @Split1122A12Corr.primitive_reduction_tail := by
  intro A hA B hB ε hε hε'
  obtain ⟨X0, hX0⟩ := supported_character_tail A B ε hε hε'
  refine ⟨4, X0, by norm_num, ?_⟩
  intro X hX q hq hqB χ u v hu huv hv
  exact hX0 X hX q hq hqB u v hu hv (fun m => χ m - χ.primitiveCharacter m)
    (fun m => (norm_sub_le _ _).trans (by
      linarith [DirichletCharacter.norm_le_one χ (m : ZMod q),
        DirichletCharacter.norm_le_one χ.primitiveCharacter (m : ZMod χ.conductor)]))
    (fun m hm => by
      simpa using sub_eq_zero.mpr
        (χ.primitiveCharacter_apply_of_isCoprime (Nat.isCoprime_iff_coprime.mpr hm)).symm)

/-- P0088 page 15, A1.2. Assemble the exact theta estimate from elementary
tails and the two short interval psi estimates. CONDITIONAL ON hHuxley and
hPrimitive. -/
theorem thetaChi_short_of_psi
    (hHuxley : type_of% @Split1122A12Corr.huxley_psi_short)
    (hPrimitive : type_of% @Split1122A12Corr.primitive_psi_short) :
    type_of% @Split1122A12Corr.thetaChi_short := by
  intro A hA B hB ε hε hε'
  obtain ⟨C1, X1, hC1, h1⟩ := vonMangoldt_prime_tail_clean A hA ε hε hε'
  obtain ⟨C2, X2, hC2, h2⟩ := hHuxley A hA ε hε hε'
  obtain ⟨C3, X3, hC3, h3⟩ := principal_coprime_tail_clean A hA B hB ε hε hε'
  obtain ⟨C4, X4, hC4, h4⟩ := primitive_reduction_tail_clean A hA B hB ε hε hε'
  obtain ⟨C5, X5, hC5, h5⟩ := hPrimitive A hA B hB ε hε hε'
  refine ⟨C1 + C2 + C3 + C4 + C5, max 2 (max X1 (max X2 (max X3 (max X4 X5)))),
    by linarith, ?_⟩
  intro X hX q hq hqB χ u v hu huv hv
  simp only [max_le_iff] at hX
  obtain ⟨hX2, hX1, hX2', hX3, hX4, hX5⟩ := hX
  have hXpos : (0 : ℝ) < X := by linarith
  have hY : 0 ≤ windowY X ε := by
    unfold windowY; exact Real.rpow_nonneg hXpos.le _
  have hL : 0 ≤ Real.log X ^ (-A) :=
    Real.rpow_nonneg (Real.log_nonneg (by linarith)) _
  have e1 : 0 ≤ C1 * windowY X ε * Real.log X ^ (-A) := mul_nonneg (mul_nonneg hC1.le hY) hL
  have e2 : 0 ≤ C2 * windowY X ε * Real.log X ^ (-A) := mul_nonneg (mul_nonneg hC2.le hY) hL
  have e3 : 0 ≤ C3 * windowY X ε * Real.log X ^ (-A) := mul_nonneg (mul_nonneg hC3.le hY) hL
  have e4 : 0 ≤ C4 * windowY X ε * Real.log X ^ (-A) := mul_nonneg (mul_nonneg hC4.le hY) hL
  have e5 : 0 ≤ C5 * windowY X ε * Real.log X ^ (-A) := mul_nonneg (mul_nonneg hC5.le hY) hL
  have hsum : (C1 + C2 + C3 + C4 + C5) * windowY X ε * Real.log X ^ (-A) =
      C1 * windowY X ε * Real.log X ^ (-A) + C2 * windowY X ε * Real.log X ^ (-A) +
      C3 * windowY X ε * Real.log X ^ (-A) + C4 * windowY X ε * Real.log X ^ (-A) +
      C5 * windowY X ε * Real.log X ^ (-A) := by ring
  rw [hsum]
  have tri : ∀ a b d : ℂ, ‖a + b - d‖ ≤ ‖a‖ + ‖b‖ + ‖d‖ := fun a b d =>
    by
      have h1 := norm_sub_le (a + b) d
      have h2 := norm_add_le a b
      linarith
  have b1 := h1 X hX1 q hq χ u v hu huv hv
  rcases eq_or_ne χ 1 with rfl | hχ
  · have b2 := h2 X hX2' u v hu huv hv
    have b3 := h3 X hX3 q hq hqB u v hu huv hv
    have key : ∑ m ∈ (Finset.range (⌊X⌋₊ + 1)).filter
          (fun m : ℕ => u ≤ (m : ℝ) ∧ (m : ℝ) < v),
        ((if m.Prime then (1 : DirichletCharacter ℂ q) m * ((Real.log (m : ℝ) : ℝ) : ℂ)
            else 0) - (if (1 : DirichletCharacter ℂ q) = 1 then (1 : ℂ) else 0)) =
        ∑ m ∈ (Finset.range (⌊X⌋₊ + 1)).filter (fun m : ℕ => u ≤ (m : ℝ) ∧ (m : ℝ) < v),
          (((ArithmeticFunction.vonMangoldt m : ℝ) : ℂ) - 1) +
        ∑ m ∈ (Finset.range (⌊X⌋₊ + 1)).filter (fun m : ℕ => u ≤ (m : ℝ) ∧ (m : ℝ) < v),
          (((ArithmeticFunction.vonMangoldt m : ℝ) : ℂ) * (1 : DirichletCharacter ℂ q) m -
            ((ArithmeticFunction.vonMangoldt m : ℝ) : ℂ)) -
        ∑ m ∈ (Finset.range (⌊X⌋₊ + 1)).filter (fun m : ℕ => u ≤ (m : ℝ) ∧ (m : ℝ) < v),
          (((ArithmeticFunction.vonMangoldt m : ℝ) : ℂ) * (1 : DirichletCharacter ℂ q) m -
            (if m.Prime then (1 : DirichletCharacter ℂ q) m * ((Real.log (m : ℝ) : ℝ) : ℂ)
              else 0)) := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl (fun m _ => ?_)
      rw [ite_eq_left rfl]
      ring
    rw [key]
    refine (tri _ _ _).trans ?_
    linarith
  · haveI : NeZero q := ⟨by omega⟩
    have hd1 : 1 ≤ χ.conductor := Nat.one_le_iff_ne_zero.mpr (χ.conductor_ne_zero)
    have hdq : χ.conductor ≤ q := Nat.le_of_dvd (by omega) χ.conductor_dvd_level
    have hdB : (χ.conductor : ℝ) ≤ Real.log X ^ B :=
      le_trans (by exact_mod_cast hdq) hqB
    have b4 := h4 X hX4 q hq hqB χ u v hu huv hv
    have b5 := h5 X hX5 χ.conductor hd1 hdB χ.primitiveCharacter
      χ.primitiveCharacter_isPrimitive (Split1122A12Corr.primitiveCharacter_ne_one χ hχ) u v hu huv hv
    have key : ∑ m ∈ (Finset.range (⌊X⌋₊ + 1)).filter
          (fun m : ℕ => u ≤ (m : ℝ) ∧ (m : ℝ) < v),
        ((if m.Prime then χ m * ((Real.log (m : ℝ) : ℝ) : ℂ) else 0) -
          (if χ = 1 then (1 : ℂ) else 0)) =
        ∑ m ∈ (Finset.range (⌊X⌋₊ + 1)).filter (fun m : ℕ => u ≤ (m : ℝ) ∧ (m : ℝ) < v),
          (((ArithmeticFunction.vonMangoldt m : ℝ) : ℂ) * χ.primitiveCharacter m) +
        ∑ m ∈ (Finset.range (⌊X⌋₊ + 1)).filter (fun m : ℕ => u ≤ (m : ℝ) ∧ (m : ℝ) < v),
          (((ArithmeticFunction.vonMangoldt m : ℝ) : ℂ) * (χ m - χ.primitiveCharacter m)) -
        ∑ m ∈ (Finset.range (⌊X⌋₊ + 1)).filter (fun m : ℕ => u ≤ (m : ℝ) ∧ (m : ℝ) < v),
          (((ArithmeticFunction.vonMangoldt m : ℝ) : ℂ) * χ m -
            (if m.Prime then χ m * ((Real.log (m : ℝ) : ℝ) : ℂ) else 0)) := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl (fun m _ => ?_)
      rw [ite_eq_right hχ]
      ring
    rw [key]
    refine (tri _ _ _).trans ?_
    linarith

#print axioms chebyshev_tail_le
#print axioms supported_character_error_le
#print axioms supported_character_tail

end LeanLab.KumchevLiu2007.BlockSplit628
