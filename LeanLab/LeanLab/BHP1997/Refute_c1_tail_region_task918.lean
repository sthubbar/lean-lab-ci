/-
P0069 pages 25 to 27, the conditions of retained Buchstab pieces.
The lab statement permits a cancelling pair of arbitrary pieces.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.BHP1997.SPLIT_leaf_c1_tail_supplied
import LeanLab.BHP1997.LowerBuchstab860
import LeanLab.BHP1997.CriticalLine605
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

namespace LeanLab.BHP1997.P02Buchstab

open Classical Filter DecompC165b Decomp312c
open scoped BigOperators

/-- BHP page 26, display 4.11. A cancelling pair of pieces with unit truncation
preserves the exact coefficient identity. The depth-zero piece fails both
alternatives. CONDITIONAL on the cited Theorem 4 input. -/
theorem c1_tail_unrestricted_cutoff_false (ε : ℝ) (hε : 0 < ε) (hε10 : ε < 1 / 10)
    (h4ε : Thm4.Theorem4 ε 8) :
    ¬ (type_of% (leaf_c1_tail_region_cutoff_or_band ε hε hε10 h4ε)) := by
  intro h
  obtain ⟨J, P, hdepth, hgamma, hexact⟩ := leaf_c1_tail_decomposition ε hε hε10 h4ε
  let A : Piece := ⟨0, fun _ _ => True, fun _ _ _ => 2, fun _ => 1⟩
  let B : Piece := ⟨1, fun _ n => n 0 = 1, fun _ _ i => if i = 0 then 0 else 2, fun _ => 1⟩
  have hraw (x : ℝ) {k : ℕ} (hk : k ≠ 0) : B.raw x k = A.raw x k := by
    have hA : A.raw x k = siftedWeight k 2 := by
      change LowerSupply795.buchstabPiece 0 (fun _ _ => True) (fun _ _ _ => 2)
        (fun _ n t => siftedWeight n ⌈t⌉₊) x k = siftedWeight k 2
      rw [LowerSupply795.buchstabPiece_zero_depth _ _ _ hk]
      norm_num
    rw [hA]
    let n : Fin 2 → ℕ := ![1, k]
    simp only [Piece.raw, piece, B]
    rw [Finset.sum_eq_single n]
    · simp [n, siftedWeight,
        show (Fin.last 1 : Fin 2) = 1 by decide, show (1 : Fin 2) ≠ 0 by decide]
    · intro m hm hne
      obtain ⟨_, hmprod, hm0⟩ := Finset.mem_filter.mp hm
      rw [Fin.prod_univ_two, hm0, one_mul] at hmprod
      exact (hne (funext fun i => by fin_cases i <;> simp [n, hm0, hmprod])).elim
    · intro hn
      apply (hn ?_).elim
      refine Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr ?_, ?_⟩
      · intro i
        fin_cases i
        · exact Nat.one_mem_divisors.mpr hk
        · exact Nat.mem_divisors_self k hk
      · simp [n, Fin.prod_univ_two]
  let S : Fin 2 → Piece := ![A, B]
  let P' : Fin (2 + J) → Piece := Fin.addCases S P
  have hdepth' (i : Fin (2 + J)) : (P' i).j ≤ 6 := by
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simp only [P', Fin.addCases_left]
      fin_cases j <;> simp [S, A, B]
    · simpa only [P', Fin.addCases_right] using hdepth j
  have hgamma' (i : Fin (2 + J)) : ∀ᶠ x : ℝ in atTop, 1 ≤ (P' i).γ x := by
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simp only [P', Fin.addCases_left]
      fin_cases j <;> exact Filter.Eventually.of_forall (fun _ => le_rfl)
    · simpa only [P', Fin.addCases_right] using hgamma j
  have hexact' : ∀ᶠ x : ℝ in atTop, ∀ k ∈ Finset.Ioc ⌊x - referenceWidth x⌋₊ ⌊x⌋₊,
      c1Tail x k = ∑ i : Fin (2 + J), (-1 : ℝ) ^ (P' i).j * (P' i).raw x k := by
    filter_upwards [hexact] with x hx k hk
    have hk0 : k ≠ 0 := by
      have hh := (Finset.mem_Ioc.mp hk).1
      omega
    rw [Fin.sum_univ_add]
    simp only [P', Fin.addCases_left, Fin.addCases_right]
    have hsum : (∑ i : Fin 2, (-1 : ℝ) ^ (S i).j * (S i).raw x k) = 0 := by
      rw [Fin.sum_univ_two]
      change (-1 : ℝ) ^ 0 * A.raw x k + (-1 : ℝ) ^ 1 * B.raw x k = 0
      rw [hraw x hk0]
      ring
    rw [hsum, zero_add, hx k hk]
  have hA := h (2 + J) P' hdepth' hgamma' hexact' (Fin.castAdd J (0 : Fin 2))
  have hindex : P' (Fin.castAdd J (0 : Fin 2)) = A := by simp [P', S]
  rw [hindex] at hA
  rcases hA with hcut | hband
  · have hevent : ∀ᶠ x : ℝ in atTop, (1 : ℝ) = x ^ (ε / 12) := hcut.2
    obtain ⟨x, hEq, hx⟩ := (hevent.and (eventually_gt_atTop (1 : ℝ))).exists
    exact (ne_of_gt (Real.one_lt_rpow hx (by positivity : 0 < ε / 12))) hEq.symm
  · apply LowerSupply795.depth_zero_unit_truncation_has_no_short_band_saving hε hε10
      (fun _ => 2) (Filter.Eventually.of_forall fun _ => by norm_num)
    exact hband.1 1 (by norm_num)

open MeasureTheory

/-- BHP page 24, display 4.1, and page 32, display 4.24. An extra piece
supported above x preserves the required coefficient identity on the reference
interval. Its polynomial has a coherent block in the height integral.
CONDITIONAL on the cited Theorem 4 input. -/
theorem c1_tail_unrestricted_mean_value_false (ε : ℝ) (hε : 0 < ε)
    (hε20 : ε < 1 / 20) (h4ε : Thm4.Theorem4 ε 8) :
    ¬ (type_of% (leaf_c1_tail_region_mean_value ε hε (by linarith) h4ε)) := by
  intro h
  have hε10 : ε < 1 / 10 := by linarith
  obtain ⟨J, P, hdepth, hgamma, hexact⟩ := leaf_c1_tail_decomposition ε hε hε10 h4ε
  let window (x : ℝ) : Finset ℕ := Finset.Ioc ⌊x⌋₊ ⌊x + x ^ (3 / 5 : ℝ)⌋₊
  let A : Piece := ⟨0, fun x n => n 0 ∈ window x, fun _ _ _ => 0, fun _ => 1⟩
  have hpiece (R : ℝ → (Fin 1 → ℕ) → Prop) (x : ℝ) (k : ℕ) (hk : k ≠ 0) (w : ℝ → ℕ → ℝ → ℝ) :
      piece 0 R (fun _ _ _ => 0) w x k = if R x (fun _ => k) then w x k 0 else 0 := by
    let n : Fin 1 → ℕ := fun _ => k
    by_cases hwin : R x n
    · rw [ite_eq_left hwin]
      unfold piece
      rw [Finset.sum_eq_single n]
      · simp [n]
      · intro m hm hne
        have hp : m 0 = k := (Fin.prod_univ_one m).symm.trans (Finset.mem_filter.mp hm).2.1
        exact (hne (funext fun i => by fin_cases i; exact hp)).elim
      · intro hn
        apply (hn ?_).elim
        refine Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr ?_, ?_⟩
        · intro i
          exact Nat.mem_divisors.mpr ⟨dvd_rfl, hk⟩
        · exact ⟨Fin.prod_univ_one n, hwin⟩
    · rw [ite_eq_right hwin]
      unfold piece
      apply Finset.sum_eq_zero
      intro m hm
      obtain ⟨_, hprod, hmem⟩ := Finset.mem_filter.mp hm
      have hp : m 0 = k := (Fin.prod_univ_one m).symm.trans hprod
      have hm' : m = n := funext fun i => by fin_cases i; exact hp
      exact (hwin (hm' ▸ hmem)).elim
  let P' : Fin (1 + J) → Piece := Fin.addCases (fun _ => A) P
  have hdepth' (i : Fin (1 + J)) : (P' i).j ≤ 6 := by
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simp [P', A]
    · simpa only [P', Fin.addCases_right] using hdepth j
  have hgamma' (i : Fin (1 + J)) : ∀ᶠ x : ℝ in atTop, 1 ≤ (P' i).γ x := by
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simp [P', A]
    · simpa only [P', Fin.addCases_right] using hgamma j
  have hexact' : ∀ᶠ x : ℝ in atTop, ∀ k ∈ Finset.Ioc ⌊x - referenceWidth x⌋₊ ⌊x⌋₊,
      c1Tail x k = ∑ i : Fin (1 + J), (-1 : ℝ) ^ (P' i).j * (P' i).raw x k := by
    filter_upwards [hexact] with x hx k hk
    have hk0 : k ≠ 0 := by
      have hh := (Finset.mem_Ioc.mp hk).1
      omega
    have hdisjoint : k ∉ window x := by
      intro hwin
      exact (Nat.not_lt_of_ge (Finset.mem_Ioc.mp hk).2) (Finset.mem_Ioc.mp hwin).1
    have hzero : A.raw x k = 0 := by
      unfold Piece.raw
      rw [hpiece _ _ _ hk0]
      exact ite_eq_right hdisjoint
    rw [Fin.sum_univ_add]
    simp [P', hzero, hx k hk]
  have hMean := h (1 + J) P' hdepth' hgamma' hexact' (Fin.castAdd J (0 : Fin 1))
  have hindex : P' (Fin.castAdd J (0 : Fin 1)) = A := by simp [P']
  rw [hindex] at hMean
  have hmv : MeanValue41 ε (Decomp528a.tapered A.trunc) := by
    simpa only [show A.j = 0 from rfl, pow_zero, one_mul] using hMean
  obtain ⟨C, X, hCX⟩ := hmv 1 zero_lt_one

  let E := max (64 : ℝ) (32 * |C| + 1)
  let x := max X (Real.exp E)
  have hEX : Real.exp E ≤ x := le_max_right _ _
  have hE64 : 64 ≤ E := le_max_left _ _
  have hx64 : 64 ≤ x := by linarith [Real.add_one_le_exp E]
  have hx0 : 0 < x := by linarith
  have hx1 : 1 ≤ x := by linarith
  have hL : E ≤ Real.log x := by
    rw [← Real.log_exp E]
    exact Real.log_le_log (Real.exp_pos E) hEX
  have hL64 : 64 ≤ Real.log x := hE64.trans hL
  have hLpos : 0 < Real.log x := by linarith
  have hLlarge : 32 * |C| + 1 ≤ Real.log x := (le_max_right _ _ : _ ≤ E).trans hL
  let W := x ^ (3 / 5 : ℝ)
  let U := x ^ (2 / 5 : ℝ)
  let Y := x ^ (1 / 5 : ℝ)
  let H := Real.exp (Real.log x ^ (1 / 3 : ℝ))
  let T := x ^ (0.45 - 2 * ε / 3)
  have hU0 : 0 < U := Real.rpow_pos_of_pos hx0 _
  have hW0 : 0 < W := Real.rpow_pos_of_pos hx0 _
  have hWU : W * U = x := by
    change x ^ (3 / 5 : ℝ) * x ^ (2 / 5 : ℝ) = x
    rw [← Real.rpow_add hx0]
    norm_num
  have hYsq : Y ^ 2 = U := by
    change (x ^ (1 / 5 : ℝ)) ^ 2 = x ^ (2 / 5 : ℝ)
    rw [pow_two, ← Real.rpow_add hx0]
    norm_num
  have hY2 : 2 ≤ Y := by
    calc
      2 = ((2 : ℝ) ^ (5 : ℝ)) ^ (1 / 5 : ℝ) := by
        rw [← Real.rpow_mul (by norm_num)]
        norm_num
      _ ≤ Y := by
        apply Real.rpow_le_rpow (by positivity) ?_ (by norm_num)
        norm_num
        linarith
  have hW2 : 2 ≤ W := hY2.trans (Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num))
  have hWx : W ≤ x := by
    simpa only [Real.rpow_one] using
      (Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num : (3 / 5 : ℝ) ≤ 1))
  have hHY : H ≤ Y := by
    change Real.exp (Real.log x ^ (1 / 3 : ℝ)) ≤ x ^ (1 / 5 : ℝ)
    rw [Real.rpow_def_of_pos hx0, Real.exp_le_exp]
    calc
      Real.log x ^ (1 / 3 : ℝ) ≤ Real.log x ^ (1 / 2 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
      _ ≤ Real.log x * (1 / 5 : ℝ) := by
        rw [← Real.sqrt_eq_rpow]
        refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
        nlinarith [mul_nonneg (show 0 ≤ Real.log x - 25 by linarith) hLpos.le]
  have hHU : H ≤ U / 2 := hHY.trans (by
    rw [← hYsq]
    nlinarith [mul_nonneg (sub_nonneg.mpr hY2) (by linarith : 0 ≤ Y)])
  have hTU : U ≤ T := Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
  have hUhalf : U / 2 ≤ U := by linarith
  let S := window x
  let I := Finset.Ioc ⌊x / 2⌋₊ ⌊2 * x⌋₊
  have hSsub : S ⊆ I := by
    intro k hk
    obtain ⟨hlo, hhi⟩ := Finset.mem_Ioc.mp hk
    exact Finset.mem_Ioc.mpr
      ⟨(Nat.floor_mono (by linarith : x / 2 ≤ x)).trans_lt hlo,
        hhi.trans (Nat.floor_mono (by linarith : x + W ≤ 2 * x))⟩
  have hkrange {k : ℕ} (hk : k ∈ S) : x < (k : ℝ) ∧ (k : ℝ) ≤ x + W := by
    obtain ⟨hlo, hhi⟩ := Finset.mem_Ioc.mp hk
    have hk0 : k ≠ 0 := by omega
    exact ⟨(Nat.floor_lt' hk0).mp hlo,
      (Nat.cast_le.mpr hhi).trans (Nat.floor_le (by positivity : 0 ≤ x + W))⟩
  have hScard : W / 2 ≤ (S.card : ℝ) := by
    change W / 2 ≤ ((Finset.Ioc ⌊x⌋₊ ⌊x + W⌋₊).card : ℝ)
    rw [Nat.card_Ioc, Nat.cast_sub (Nat.floor_mono (by linarith : x ≤ x + W))]
    linarith [Nat.lt_floor_add_one (x + W), Nat.floor_le hx0.le]

  have hunit (k : ℕ) : (1 : DirichletCharacter ℂ 1) (k : ZMod 1) = 1 :=
    MulChar.one_apply (isUnit_of_subsingleton _)
  let G (t : ℝ) : ℂ := ∑ k ∈ S, (1 : ℂ) / (k : ℂ) ^ Thm4.half t
  have hpolynomial (t : ℝ) :
      (∑ k ∈ I, (Decomp528a.tapered A.trunc x k : ℂ) *
        (1 : DirichletCharacter ℂ 1) (k : ZMod 1) / (k : ℂ) ^ Thm4.half t) = G t := by
    have hk0 {k : ℕ} (hk : k ∈ I) : k ≠ 0 := by
      have hklo := (Finset.mem_Ioc.mp hk).1
      omega
    have htrunc {k : ℕ} (hk : k ∈ I) :
        A.trunc x k = if k ∈ S then 1 else 0 := by
      unfold Piece.trunc
      rw [hpiece _ _ _ (hk0 hk)]
      by_cases hs : k ∈ S
      · simpa [A, S, hs] using Decomp528a.truncatedRough_at_one (hk0 hk) 0
      · simp [A, S, hs]
    unfold G
    calc
      _ = ∑ k ∈ S, (Decomp528a.tapered A.trunc x k : ℂ) *
          (1 : DirichletCharacter ℂ 1) (k : ZMod 1) / (k : ℂ) ^ Thm4.half t := by
        symm
        apply Finset.sum_subset hSsub
        intro k hk hks
        simp [Decomp528a.tapered, htrunc hk, hks]
      _ = _ := by
        apply Finset.sum_congr rfl
        intro k hk
        obtain ⟨hklo, hkhi⟩ := hkrange hk
        have hhix : (k : ℝ) ≤ 3 * x / 2 := by
          have hWsmall : W ≤ x / 2 := by
            have hUt : 2 ≤ U := by
              rw [← hYsq]
              nlinarith [sq_nonneg (Y - 2)]
            nlinarith [mul_nonneg (sub_nonneg.mpr hUt) hW0.le]
          linarith
        have htaper := Decomp528a.taper_one hx0 (by linarith : 3 * x / 4 ≤ k) hhix
        simp [Decomp528a.tapered, htrunc (hSsub hk), hk, htaper, hunit]
  have hcont : Continuous (fun t => ‖G t‖) := by
    apply Continuous.norm
    unfold G
    apply continuous_finsetSum
    intro k hk
    have hkpos : 0 < (k : ℝ) := hx0.trans (hkrange hk).1
    have hk0 : (k : ℂ) ≠ 0 := by exact_mod_cast hkpos.ne'
    simp only [Complex.cpow_def_of_ne_zero hk0, Thm4.half, div_eq_mul_inv, ← Complex.exp_neg]
    fun_prop
  let phase (v : ℝ) : ℂ := Complex.exp ((v : ℂ) * Complex.I)
  have hphase (t : ℝ) {k : ℕ} (hk : k ∈ S) :
      phase (Real.log x * t) * ((1 : ℂ) / (k : ℂ) ^ Thm4.half t) =
        ((1 / Real.sqrt (k : ℝ) : ℝ) : ℂ) * phase ((Real.log x - Real.log k) * t) := by
    have hkpos := hx0.trans (hkrange hk).1
    have hpow : (k : ℂ) ^ (1 / 2 : ℂ) = (Real.sqrt (k : ℝ) : ℂ) := by
      rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow hkpos.le]
      norm_num
    calc
      _ = (1 / (Real.sqrt (k : ℝ) : ℂ)) *
          (phase (Real.log x * t) * Complex.exp (-((Real.log k * t : ℝ) : ℂ) * Complex.I)) := by
        have hterm := Decomp513a.critical_line_term k hkpos 1 1 t
        simp only [mul_one] at hterm
        rw [← hterm, hpow]
        ring
      _ = _ := by
        dsimp [phase]
        rw [← Complex.exp_add]
        push_cast
        congr 2
        ring
  have hnorm (t : ℝ) (ht : t ∈ Set.Icc (U / 2) U) :
      W / (8 * Real.sqrt x) ≤ ‖G t‖ := by
    have ht0 : 0 ≤ t := by linarith [ht.1]
    have hterm {k : ℕ} (hk : k ∈ S) :
        1 / (4 * Real.sqrt x) ≤
          (phase (Real.log x * t) * ((1 : ℂ) / (k : ℂ) ^ Thm4.half t)).re := by
      obtain ⟨hklo, hkhi⟩ := hkrange hk
      have hk0 := hx0.trans hklo
      have hlog0 : 0 ≤ Real.log k - Real.log x :=
        sub_nonneg.mpr (Real.log_le_log hx0 hklo.le)
      have hlog1 : Real.log k - Real.log x ≤ W / x := by
        calc
          _ = Real.log ((k : ℝ) / x) := (Real.log_div hk0.ne' hx0.ne').symm
          _ ≤ (k : ℝ) / x - 1 := Real.log_le_sub_one_of_pos (div_pos hk0 hx0)
          _ = ((k : ℝ) - x) / x := by field_simp
          _ ≤ W / x := by gcongr; linarith
      have hθ0 : 0 ≤ (Real.log k - Real.log x) * t := mul_nonneg hlog0 ht0
      have hθ1 : (Real.log k - Real.log x) * t ≤ 1 := by
        calc
          _ ≤ (W / x) * U := mul_le_mul hlog1 ht.2 ht0 (by positivity)
          _ = 1 := by rw [div_mul_eq_mul_div, hWU, div_self hx0.ne']
      have hcos : 1 / 2 ≤ Real.cos ((Real.log x - Real.log k) * t) := by
        rw [show (Real.log x - Real.log k) * t = -((Real.log k - Real.log x) * t) by ring,
          Real.cos_neg]
        nlinarith [Real.one_sub_sq_div_two_le_cos (x := (Real.log k - Real.log x) * t),
          mul_nonneg hθ0 (sub_nonneg.mpr hθ1)]
      have hsqrt : Real.sqrt (k : ℝ) ≤ 2 * Real.sqrt x := by
        calc
          _ ≤ Real.sqrt (4 * x) := Real.sqrt_le_sqrt (by linarith)
          _ = _ := by rw [Real.sqrt_mul (by norm_num)]; norm_num
      rw [hphase t hk]
      simp only [phase, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
        sub_zero, Complex.exp_ofReal_mul_I_re]
      calc
        _ = (1 / 2 : ℝ) / (2 * Real.sqrt x) := by ring
        _ ≤ (1 / 2 : ℝ) / Real.sqrt k :=
          div_le_div_of_nonneg_left (by norm_num) (Real.sqrt_pos.mpr hk0) hsqrt
        _ ≤ Real.cos ((Real.log x - Real.log k) * t) / Real.sqrt k :=
          div_le_div_of_nonneg_right hcos (Real.sqrt_nonneg _)
        _ = _ := by ring
    calc
      _ = (W / 2) * (1 / (4 * Real.sqrt x)) := by ring
      _ ≤ (S.card : ℝ) * (1 / (4 * Real.sqrt x)) :=
        mul_le_mul_of_nonneg_right hScard (by positivity)
      _ = ∑ k ∈ S, 1 / (4 * Real.sqrt x) := by simp
      _ ≤ ∑ k ∈ S, (phase (Real.log x * t) *
          ((1 : ℂ) / (k : ℂ) ^ Thm4.half t)).re :=
        Finset.sum_le_sum fun k hk => hterm hk
      _ = (phase (Real.log x * t) * G t).re := by
        simp [G, Finset.mul_sum, Complex.re_sum]
      _ ≤ ‖phase (Real.log x * t) * G t‖ := Complex.re_le_norm _
      _ = ‖G t‖ := by
        rw [norm_mul]
        change ‖Complex.exp (((Real.log x * t : ℝ) : ℂ) * Complex.I)‖ * ‖G t‖ = _
        rw [Complex.norm_exp_ofReal_mul_I, one_mul]
  have hlower : Real.sqrt x / 16 ≤ ∫ t in H..T, ‖G t‖ := by
    have hsubint :
        (∫ _ in (U / 2)..U, W / (8 * Real.sqrt x)) ≤ ∫ t in (U / 2)..U, ‖G t‖ :=
      intervalIntegral.integral_mono_on hUhalf
        intervalIntegrable_const (hcont.intervalIntegrable (U / 2) U) hnorm
    have hvalue : (∫ _ in (U / 2)..U, W / (8 * Real.sqrt x)) = Real.sqrt x / 16 := by
      rw [intervalIntegral.integral_const, smul_eq_mul]
      calc
        (U - U / 2) * (W / (8 * Real.sqrt x)) = W * U / (16 * Real.sqrt x) := by ring
        _ = _ := by
          rw [hWU]
          field_simp [ne_of_gt (Real.sqrt_pos.mpr hx0)]
          nlinarith [Real.sq_sqrt hx0.le]
    rw [hvalue] at hsubint
    exact hsubint.trans (intervalIntegral.integral_mono_interval hHU hUhalf hTU
      (Filter.Eventually.of_forall fun t => norm_nonneg (G t)) (hcont.intervalIntegrable H T))
  have hupper := hCX x (le_max_left _ _) 1 le_rfl
    (by simp; linarith : ((1 : ℕ) : ℝ) ≤ Real.log x ^ (1 : ℝ))
    (1 : DirichletCharacter ℂ 1) 1 (by simp)
  simp only [one_mul] at hupper
  change (∫ t in H..T, ‖∑ k ∈ I, (Decomp528a.tapered A.trunc x k : ℂ) *
      (1 : DirichletCharacter ℂ 1) (k : ZMod 1) / (k : ℂ) ^ Thm4.half t‖) ≤ _ at hupper
  simp only [hpolynomial, ← Real.sqrt_eq_rpow, Real.rpow_neg hLpos.le, Real.rpow_one] at hupper
  have hratio := hlower.trans hupper
  have hroot := Real.sqrt_pos.mpr hx0
  have hdiv : 1 / 16 ≤ C / Real.log x := by
    apply (le_of_mul_le_mul_right ?_ hroot)
    calc
      1 / 16 * Real.sqrt x = Real.sqrt x / 16 := by ring
      _ ≤ C * Real.sqrt x * (Real.log x)⁻¹ := hratio
      _ = C / Real.log x * Real.sqrt x := by ring
  have hC := (le_div_iff₀ hLpos).mp hdiv
  linarith [le_abs_self C, abs_nonneg C]

end LeanLab.BHP1997.P02Buchstab
