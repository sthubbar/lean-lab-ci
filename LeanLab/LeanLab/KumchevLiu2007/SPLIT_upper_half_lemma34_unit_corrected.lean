/-
P0088 pages 10 to 12 and page 15 display 52, on the corrected Type I statement, burst-20261208 S2-01.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.KumchevLiu2007.SPLIT_upper_half_type_one_corrected
import LeanLab.KumchevLiu2007.SPLIT_upper_half_type_two
import LeanLab.KumchevLiu2007.SPLIT_upper_half_case_three_general
import LeanLab.KumchevLiu2007.SPLIT_lemma34_large_right

namespace LeanLab.KumchevLiu2007.BlockSplit628

open Real Complex MeasureTheory LeanLab.KumchevLiu2007 Task556a Eq33RouteD
open scoped BigOperators Topology
attribute [local instance] Classical.propDecidable

/-- P0088 page 11 Lemma 3.4 and page 15 display 52, same statement as upper_half_lemma34_unit.
The existing proof used upper_half_type_one, which is false at y equal to the square root of x.
Here the first case uses upper_half_type_one_corrected, and the extra range hypothesis is the
bound y at least the square root of x times log x to the B, which follows from z at least 2 and
z at most y over the square root of x over log x to the 2 B.
CONDITIONAL ON type_one_offdiagonal and upper_half_type_two. -/
theorem upper_half_lemma34_unit_corrected (A : ℝ) (hA : 0 < A) :
    ∃ B0 : ℝ, 0 < B0 ∧ ∀ B : ℝ, B0 ≤ B →
      ∃ C x0 : ℝ, 0 < C ∧ 2 ≤ x0 ∧ ∀ x y : ℝ, x0 ≤ x → Real.sqrt x ≤ y → y ≤ x →
        ∀ α : ℝ, ∀ q : ℕ, ∀ a : ℤ, IsCoprime a (q : ℤ) →
        Real.log x ^ B ≤ (q : ℝ) → (q : ℝ) ≤ y / Real.log x ^ B →
        |α - (a : ℝ) / (q : ℝ)| < 1 / (q : ℝ) ^ 2 →
        ∀ z : ℝ, 2 ≤ z → z ≤ y / Real.sqrt x / Real.log x ^ (2 * B) →
        (∫ t in x..2 * x,
          ‖∑ n ∈ (Finset.range (⌊Real.sqrt (3 * x)⌋₊ + 1)).filter
            (fun n : ℕ => t < (n : ℝ) ^ 2 ∧ (n : ℝ) ^ 2 ≤ t + y),
            roughWeight z n * fourier ((n ^ 2 : ℕ) : ℤ) (α : AddCircle (1 : ℝ))‖ ^ 2) ≤
          C * y ^ 2 / Real.log x ^ A := by
  obtain ⟨B1, hB1, hTypeI⟩ := upper_half_type_one_corrected (A + 2) (by linarith)
  obtain ⟨B2, hB2, hTypeII⟩ := upper_half_type_two (A + 2 + 20) (by linarith)
  refine ⟨max B1 B2, lt_max_of_lt_left hB1, fun B hB => ?_⟩
  have hBpos : 0 < B := hB1.trans_le ((le_max_left _ _).trans hB)
  obtain ⟨C1, x1, hC1, hx1, hI⟩ := hTypeI B ((le_max_left _ _).trans hB)
  obtain ⟨C2, x2, hC2, _, hII⟩ := hTypeII B ((le_max_right _ _).trans hB)
  obtain ⟨T, hT⟩ := Filter.eventually_atTop.mp
    ((isLittleO_log_rpow_rpow_atTop (2 * B) (by norm_num : (0 : ℝ) < 1 / 4)).bound
      (by norm_num : (0 : ℝ) < 1))
  let C := max C1 C2
  let x0 := max (max x1 x2) (max T (max 6 (Real.exp 3)))
  have hC : 0 < C := hC1.trans_le (le_max_left _ _)
  refine ⟨9 * C, x0, by positivity, hx1.trans ((le_max_left _ _).trans (le_max_left _ _)), ?_⟩
  intro x y hx hyLo hyHi α q a hcop hqLo hqHi hdir z hz2 hz
  have hx1' : x1 ≤ x := ((le_max_left _ _).trans (le_max_left _ _)).trans hx
  have hx2' : x2 ≤ x := ((le_max_right _ _).trans (le_max_left _ _)).trans hx
  have hxT := ((le_max_left T _).trans (le_max_right (max x1 x2) _)).trans hx
  have hxRest : max 6 (Real.exp 3) ≤ x :=
    ((le_max_right T _).trans (le_max_right (max x1 x2) _)).trans hx
  have hx6 : 6 ≤ x := (le_max_left _ _).trans hxRest
  have hxpos : 0 < x := by linarith
  have hL3 : 3 ≤ Real.log x :=
    (Real.le_log_iff_exp_le hxpos).mpr ((le_max_right _ _).trans hxRest)
  have hL1 : 1 ≤ Real.log x := by linarith
  have hL : 0 < Real.log x := by linarith
  let P := Real.log x ^ B
  let V := y / Real.sqrt x / P
  have hP : 1 < P := Real.one_lt_rpow (by linarith) hBpos
  have hP0 : 0 < P := by linarith
  have hPP : Real.log x ^ (2 * B) = P * P := by
    rw [show (2 : ℝ) * B = B + B by ring, Real.rpow_add hL]
  have hPsmall : P ≤ x ^ (1 / 4 : ℝ) / P := by
    have h := hT x hxT
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hL _),
      abs_of_pos (Real.rpow_pos_of_pos hxpos _), one_mul, hPP] at h
    rwa [le_div_iff₀ hP0]
  have hV : 1 < V := by
    have hz' := hz
    rw [hPP, le_div_iff₀ (mul_pos hP0 hP0)] at hz'
    dsimp only [V]
    rw [lt_div_iff₀ hP0, one_mul]
    nlinarith [mul_le_mul_of_nonneg_right hz2 (mul_pos hP0 hP0).le,
      mul_lt_mul_of_pos_right hP hP0]
  let S := Finset.range (⌊Real.sqrt (3 * x)⌋₊ + 1)
  let χ (n : ℕ) : ℂ := fourier ((n ^ 2 : ℕ) : ℤ) (α : AddCircle (1 : ℝ))
  let W (t : ℝ) (n : ℕ) := t < (n : ℝ) ^ 2 ∧ (n : ℝ) ^ 2 ≤ t + y
  let E (w : ℕ → ℂ) := ∫ t in x..2 * x, ‖∑ n ∈ S.filter (W t), w n * χ n‖ ^ 2
  let K := C * y ^ 2 / Real.log x ^ (A + 2)
  have hK : 0 ≤ K := by dsimp [K]; positivity
  let μz (d : ℕ) := if Squarefree d ∧ ∀ p : ℕ, p.Prime → p ∣ d → (p : ℝ) < z
    then ((ArithmeticFunction.moebius d : ℤ) : ℂ) else 0
  have hμz (d : ℕ) : ‖μz d‖ ≤ 1 := by
    simpa [μz] using LargeRight1122.moebius_coeff_norm_le z d
  let block (D : ℝ) (n : ℕ) :=
    ∑ d ∈ (n.divisors.filter (fun d : ℕ => Squarefree d ∧
        ∀ p : ℕ, p.Prime → p ∣ d → (p : ℝ) < z)).filter
      (fun d : ℕ => D ≤ (d : ℝ) ∧ (d : ℝ) < 2 * D),
      ((ArithmeticFunction.moebius d : ℤ) : ℂ)
  have hMul (D : ℝ) (n : ℕ) : block D n =
      ∑ d ∈ n.divisors.filter (fun d : ℕ => D ≤ (d : ℝ) ∧ (d : ℝ) < 2 * D), μz d :=
    LargeRight1122.moebius_block_eq z D n
  have hsmallDen : 0 < Real.log x ^ (A + 2) := Real.rpow_pos_of_pos hL _
  have hleC (c : ℝ) (hc : c ≤ C) : c * y ^ 2 / Real.log x ^ (A + 2) ≤ K :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hc (sq_nonneg _)) hsmallDen.le
  have hTypeIIScale : Real.log x ^ (20 : ℝ) *
      (C2 * y ^ 2 / Real.log x ^ (A + 2 + 20)) = C2 * y ^ 2 / Real.log x ^ (A + 2) := by
    rw [Real.rpow_add hL]
    field_simp
  have hyP : Real.sqrt x * P ≤ y := by
    have h1 : P < y / Real.sqrt x := by
      have := hV
      dsimp only [V] at this
      rwa [lt_div_iff₀ hP0, one_mul] at this
    have hsq : 0 < Real.sqrt x := Real.sqrt_pos.mpr hxpos
    rw [lt_div_iff₀ hsq] at h1
    linarith
  have hEvery (D : ℝ) (hD : 1 ≤ D) : E (block D) ≤ K := by
    by_cases hSmall : D ≤ P
    · rw [funext (hMul D)]
      exact (hI x y hx1' hyP hyHi α q a hcop hqLo hqHi hdir μz hμz D hD
        (hSmall.trans hPsmall)).trans (hleC C1 (le_max_left _ _))
    by_cases hMiddle : D ≤ V
    · let ones (n : ℕ) : ℂ := if n = 0 then 0 else 1
      have hOnes (n : ℕ) : ‖ones n‖ ≤ (n.divisors.card : ℝ) := by
        by_cases hn : n = 0
        · simp [ones, hn]
        · have hpos := Finset.card_pos.mpr ⟨1, Nat.mem_divisors.mpr ⟨one_dvd n, hn⟩⟩
          simp only [ones, hn, ite_false, norm_one]
          exact_mod_cast hpos
      have hEq : block D = fun n => ∑ d ∈ n.divisors.filter
          (fun d : ℕ => D ≤ (d : ℝ) ∧ (d : ℝ) < 2 * D), μz d * ones (n / d) := by
        funext n
        rw [hMul]
        refine Finset.sum_congr rfl fun d hd => ?_
        have hd' := (Finset.mem_filter.mp hd).1
        obtain ⟨hdvd, hn0⟩ := Nat.mem_divisors.mp hd'
        have hdiv := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) hdvd)
          (Nat.pos_of_mem_divisors hd')
        simp [ones, hdiv.ne']
      rw [hEq]
      have hBound := hII x y hx2' hyLo hyHi α q a hcop hqLo hqHi hdir μz ones hμz hOnes
        D (le_of_lt (not_le.mp hSmall)) hMiddle
      refine hBound.trans (le_trans ?_ (hleC C2 (le_max_right _ _)))
      have hBig : 1 ≤ Real.log x ^ (20 : ℝ) := Real.one_le_rpow hL1 (by norm_num)
      have hpos : 0 ≤ C2 * y ^ 2 / Real.log x ^ (A + 2 + 20) := by positivity
      exact (le_mul_of_one_le_left hpos hBig).trans_eq hTypeIIScale
    · obtain ⟨M, hMP, hMV, u, v, hu, hv, hsep⟩ :=
        upper_half_case_three_general B x y z D α hBpos hx6 hL3 hyHi hz2 hz
      have hEq (n : ℕ) : block D n =
          ∑ e ∈ n.divisors, ∑ f ∈ (n / e).divisors,
            if (Squarefree e ∧ Squarefree f ∧
                (∀ p : ℕ, p.Prime → p ∣ e * f → (p : ℝ) < z) ∧
                (∀ p q : ℕ, p.Prime → q.Prime → p ∣ e → q ∣ f → q < p) ∧
                D ≤ ((e * f : ℕ) : ℝ) ∧ ((e * f : ℕ) : ℝ) < 2 * D ∧
                (e : ℝ) < V ∧ ∃ q : ℕ, q.Prime ∧ q ∣ f ∧ V ≤ (e : ℝ) * q)
            then ((ArithmeticFunction.moebius e : ℤ) : ℂ) *
              ((ArithmeticFunction.moebius f : ℤ) : ℂ) else 0 := by
        rcases Nat.eq_zero_or_pos n with rfl | hn
        · simp [block]
        · exact Case3Core1122.moebius_block_case3_factor z V D hV
            (le_of_lt (not_le.mp hMiddle)) n hn.ne'
      rw [funext hEq]
      have hBound := hII x y hx2' hyLo hyHi α q a hcop hqLo hqHi hdir u v hu hv M hMP hMV
      exact hsep.trans ((mul_le_mul_of_nonneg_left hBound (Real.rpow_nonneg hL.le _)).trans
        (hTypeIIScale.le.trans (hleC C2 (le_max_right _ _))))
  obtain ⟨J, hJx, hJlog⟩ := dyadic_count (show 3 ≤ x by linarith)
  have hN : (⌊Real.sqrt (3 * x)⌋₊ : ℝ) ≤ x := by
    refine (Nat.floor_le (Real.sqrt_nonneg _)).trans (Real.sqrt_le_iff.mpr ⟨hxpos.le, ?_⟩)
    nlinarith [mul_nonneg hxpos.le (show 0 ≤ x - 3 by linarith)]
  have hsum : E (roughWeight z) = E (fun n => ∑ j ∈ Finset.range J, block (2 ^ j) n) := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [Set.uIcc_of_le (by linarith)] at ht
    refine congrArg (fun f : ℂ => ‖f‖ ^ 2) (Finset.sum_congr rfl fun n hn => ?_)
    have hn0 : n ≠ 0 := by
      rintro rfl
      have h := (Finset.mem_filter.mp hn).2.1
      norm_num at h
      linarith [ht.1]
    have hnN := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hn).1)
    have hnJ : n < 2 ^ J := by
      exact_mod_cast (show (n : ℝ) < (2 : ℝ) ^ J from
        ((Nat.cast_le.mpr hnN).trans hN).trans_lt hJx)
    rw [LargeRight1122.roughWeight_eq_sum_moebius z n hn0]
    congr 1
    refine dyadic_partition _ J _ fun d hd => ⟨Nat.pos_of_mem_divisors (Finset.mem_filter.mp hd).1 |>.ne',
      (Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) (Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hd).1)).trans_lt hnJ⟩
  change E (roughWeight z) ≤ _
  rw [hsum]
  refine (dyadic_mean_square_le S J (fun j => block (2 ^ j)) χ y x (2 * x) K
    (by linarith) (fun j _ => hEvery _ (one_le_pow₀ (by norm_num)))).trans ?_
  have hJ2 : (J : ℝ) ^ 2 ≤ 9 * Real.log x ^ 2 := by
    calc
      _ ≤ (3 * Real.log x) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg J) hJlog 2
      _ = _ := by ring
  calc
    _ ≤ (9 * Real.log x ^ 2) * K := mul_le_mul_of_nonneg_right hJ2 hK
    _ = _ := by
      dsimp only [K]
      rw [Real.rpow_add hL, Real.rpow_two]
      field_simp

#print axioms upper_half_lemma34_unit_corrected

end LeanLab.KumchevLiu2007.BlockSplit628
