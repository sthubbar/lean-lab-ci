/-
Route frontier, terminal file, part 3 of 3 after the Window and Lemma29 files:
the terminal the terminal wiring file of the lower exceptional mean square,
P0069 Baker Harman Pintz 1997, page 3 display 1.9 for b0, proved on page 52 through displays
5.18 to 5.23. CLOUD S5 burst fable-20261129, unit route-frontier.

WHY THIS FILE EXISTS. The sealed leaf `LowerShortC165.lower_exceptional_mean_square` keeps an
admitted proof that cannot be filled in place, an import cycle. Its split proof
`DQLowerExceptionalMeanSquare.lower_exceptional_mean_square_split` calls intermediate constants
that keep direct sorries although closed or split twins exist in later files: `leaf_520`,
`DQLeaf518Split.leaf_lemma29`, `sub_519_principal`, `Sub519.leaf_char_principal_z0` and
`Prep1121LowExc.leaf_char_nonprincipal`. Here every such assembly is re-run with the TRUE
frontier as explicit hypotheses, so that
`lower_exceptional_mean_square_of_frontier` depends on no admitted step at all.

THE FRONTIER, nine hypotheses, each the full statement `type_of% @<declaration>` of an existing
declaration, in the order of the paper:
1. `hF51`, 5.1 for b0 with the exceptional set: `DQLeaf518Split.leaf_518_E_M0`.
2. `hF52`, 5.2 for b0: `DQLeaf518Split.leaf_518_M1`.
3. `hF29`, Lemma 29 principal character, 5.4: `Prep1121LowExc.leaf_char_principal`.
4. `hF519perron`, 5.19 Perron step at z0: `DQSub519Principal.leaf_perron_window_z0`.
5. `hF519harman`, 5.19 mean value at z0: `DQSub519Principal.leaf_harman_mean_z0`.
6. `hF519integrable`, 5.19 integrability at z0: `DQSub519Principal.leaf_window_integrable_z0`.
7. `hF517two`, 5.17 E2 main term: `DQ517Window.leaf_two_main_window`.
8. `hF517four`, 5.17 E4 main term: `DQ517Window.leaf_four_main_window`.
9. `hF521`, 5.21: `DQLowerExceptionalMeanSquare.leaf_521`.
A later branch that closes one of these plugs its twin in as one argument.

The nonprincipal case of Lemma 29 is NOT a hypothesis: it is proved outright as
`S64LowExcCharNP.leaf_char_nonprincipal_of_leaves` and is called by name.

The bodies below are copies of the named existing proofs with only the calls to sorried
constants replaced. No admitted step, no new definition, no LEAF.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.BHP1997.Fable1129RouteFrontierWindow
import LeanLab.BHP1997.DQSub519PrincipalSplit
import LeanLab.BHP1997.Fable1129RouteFrontierLemma29

namespace LeanLab.BHP1997.Fable1129RouteFrontier
open Classical Complex Decomp132 DecompC165b DecompC165d LowerShortC165 LowerShortMeanSquare
open LeanLab.BHP1997.DQLowerExceptionalMeanSquare
open scoped BigOperators
open MeasureTheory

/-! ### Displays 5.19 and 5.20 at `z0` -/

section Display519
open LeanLab.BHP1997.DQLowerExceptionalMeanSquare.Sub519
open LeanLab.BHP1997.DQSub519Principal

/-- P0069 page 52, "(5.2) holds a fortiori" with `T2` replaced by `T0^2`: the statement of
`Sub519.fortiori_52`. Body of that theorem. -/
theorem fortiori_52_of_frontier
    (hF52 : type_of% @DQLeaf518Split.leaf_518_M1) :
    type_of% @Sub519.fortiori_52 := by
  intro h4 h9 ω hω hz ε hε hε8 A hA
  obtain ⟨C, hC⟩ := hF52 h4 h9 ω hω hz hε hε8 A hA
  refine ⟨max C (Real.exp 729), fun x hx q hq1 hqQ => ?_⟩
  have hxC : C ≤ x := le_trans (le_max_left _ _) hx
  have hxe : Real.exp 729 ≤ x := le_trans (le_max_right _ _) hx
  have hxpos : 0 < x := lt_of_lt_of_le (Real.exp_pos _) hxe
  have hx1 : 1 ≤ x := le_trans (Real.one_le_exp (by norm_num)) hxe
  have hL : 729 ≤ Real.log x := by
    rw [← Real.log_exp 729]; exact Real.log_le_log (Real.exp_pos _) hxe
  set Y := x ^ (11 / 20 + ε) with hYdef
  have hY0 : 0 < Y := Real.rpow_pos_of_pos hxpos _
  set T := perronT0 x with hTdef
  have hT1 : 1 ≤ T := one_le_perronT0 hx1
  have hT4 : T ^ 4 ≤ x ^ (1 / 20 : ℝ) := perronT0_pow4_le hxpos hL
  have hTT : T ≤ T ^ 4 := by
    calc T = T ^ 1 := (pow_one T).symm
      _ ≤ T ^ 4 := pow_le_pow_right₀ hT1 (by norm_num)
  have hT2 : T ^ 2 ≤ T ^ 4 := pow_le_pow_right₀ hT1 (by norm_num)
  have hx20Y : x ^ (1 / 20 : ℝ) ≤ Y := Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
  have hTY : T ≤ Y := by linarith
  have hQ := sieveQ_le_rpow hε8 hε hx1
  have hq1' : (1 : ℝ) ≤ q := by exact_mod_cast hq1
  have hqQ' : (q : ℝ) ≤ sieveQ ε x := by exact_mod_cast hqQ
  set P : ℝ := (q : ℝ) * sieveQ ε x with hP
  have hP0 : 0 < P := by
    have : (1 : ℝ) ≤ sieveQ ε x := le_trans hq1' hqQ'
    positivity
  set X := x ^ (1 / 20 : ℝ) with hXdef
  have hX0 : 0 ≤ X := Real.rpow_nonneg hxpos.le _
  have hX3 : X * X * X ≤ Y := by
    have e : X * X * X = x ^ (3 / 20 : ℝ) := by
      rw [hXdef, ← Real.rpow_add hxpos, ← Real.rpow_add hxpos]; norm_num
    rw [e]; exact Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
  have hTP : T ^ 2 * P ≤ Y := by
    have h1 : T ^ 2 ≤ X := le_trans hT2 hT4
    have h2 : P ≤ X * X := by
      rw [hP]
      exact mul_le_mul (le_trans hqQ' hQ) hQ (by positivity) hX0
    calc T ^ 2 * P ≤ X * (X * X) := mul_le_mul h1 h2 hP0.le hX0
      _ = X * X * X := by ring
      _ ≤ Y := hX3
  set S : ℝ := Y / P with hS
  have hTS : T ^ 2 ≤ S := by rw [hS, le_div_iff₀ hP0]; exact hTP
  have hT20 : 0 < T ^ 2 := by positivity
  have hS0 : 0 < S := lt_of_lt_of_le hT20 hTS
  set G : ℝ → ℝ := fun t => ‖∑ m ∈ rightInterval ε x, (lowerShortWeight ω ε x m : ℂ) *
      (1 : DirichletCharacter ℂ q) (m : ZMod q) /
      (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 with hG
  have hGc : Continuous G :=
    (DQLeaf518Split.dirichlet_poly_continuous (rightInterval ε x)
      (fun m => (lowerShortWeight ω ε x m : ℂ) * (1 : DirichletCharacter ℂ q) (m : ZMod q))).norm.pow 2
  have hG0 : ∀ t, 0 ≤ G t := fun t => by positivity
  have k1 := kernel_fortiori G hGc hG0 (a := -Y) (b := -T) (by linarith) hT20 hTS
  have k2 := kernel_fortiori G hGc hG0 (a := T) (b := Y) hTY hT20 hTS
  have hM := hC x hxC q hq1 hqQ
  have hTe : T = Real.exp (Real.log x ^ (1 / 3 : ℝ)) := rfl
  rw [← hTe, ← hYdef] at hM
  have hR : 0 ≤ S ^ 2 / (T ^ 2) ^ 2 := by positivity
  have hsum := add_le_add k1 k2
  rw [← mul_add] at hsum
  have hM' := mul_le_mul_of_nonneg_left hM hR
  have hLA : 0 ≤ Real.log x ^ (-A) := Real.rpow_nonneg (Real.log_nonneg hx1) _
  have hid : S ^ 2 / (T ^ 2) ^ 2 * (C * (Y / (Y / P) ^ 2) * Real.log x ^ (-A)) =
      C * (Y / (T ^ 2) ^ 2) * Real.log x ^ (-A) := by
    rw [hS]; field_simp
  rw [hid] at hM'
  have hfin : C * (Y / (T ^ 2) ^ 2) * Real.log x ^ (-A) ≤
      max C (Real.exp 729) * (Y / (T ^ 2) ^ 2) * Real.log x ^ (-A) := by
    apply mul_le_mul_of_nonneg_right _ hLA
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
  exact le_trans hsum (le_trans hM' hfin)

/-- P0069 pages 43, 44 and 52, Lemma 29 for the principal character rerun at `z0`: the
statement of `Sub519.leaf_char_principal_z0`. Body of
`DQSub519Principal.leaf_char_principal_z0_of_leaves`. -/
theorem leaf_char_principal_z0_of_frontier
    (hF519perron : type_of% @DQSub519Principal.leaf_perron_window_z0)
    (hF519harman : type_of% @DQSub519Principal.leaf_harman_mean_z0)
    (hF519integrable : type_of% @DQSub519Principal.leaf_window_integrable_z0) :
    type_of% @Sub519.leaf_char_principal_z0 := by
  intro b ε B hε hb
  obtain ⟨K1, hK1, C1, hC1⟩ := hF519perron b hε hb
  obtain ⟨K2, hK2, C2, hC2⟩ := hF519harman b hε hb
  obtain ⟨C3, hC3⟩ := hF519integrable b hε hb
  refine ⟨2 * (K1 + K2), by positivity, max (max C1 C2) (max C3 (Real.exp 729)), ?_⟩
  intro x hx q hq1 hqQ
  have hx1 : C1 ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hx
  have hx2 : C2 ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hx
  have hx3 : C3 ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hx
  have hx4 : Real.exp 729 ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hx
  have hxpos : 0 < x := lt_of_lt_of_le (Real.exp_pos _) hx4
  have hY : 0 < x ^ (11 / 20 + ε) := Real.rpow_pos_of_pos hxpos _
  have hTY := perronT0_le_window hε hx4
  have hT0 : 0 ≤ perronT0 x := (Real.exp_pos _).le
  have hab : x ^ (11 / 20 + ε) / 2 ≤ 3 * x ^ (11 / 20 + ε) := by linarith
  obtain ⟨hi1, hi2⟩ := hC3 x hx3 q hq1 hqQ
  have e1 := hC1 x hx1 q hq1 hqQ
  have e2 := hC2 x hx2 q hq1 hqQ
  refine (DQLeaf518SplitFeed1122.sq_norm_integral_le hab hi1 hi2).trans ?_
  have hG1 : 0 ≤ ∫ t in (-x ^ (11 / 20 + ε))..(-perronT0 x),
      ‖∑ m ∈ rightInterval ε x, (b x m : ℂ) *
          (1 : DirichletCharacter ℂ q) (m : ZMod q) /
          (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 /
        ((perronT0 x ^ 2) ^ 2 + t ^ 2) :=
    intervalIntegral.integral_nonneg (by linarith) (fun t _ => by positivity)
  have hG2 : 0 ≤ ∫ t in (perronT0 x)..(x ^ (11 / 20 + ε)),
      ‖∑ m ∈ rightInterval ε x, (b x m : ℂ) *
          (1 : DirichletCharacter ℂ q) (m : ZMod q) /
          (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 /
        ((perronT0 x ^ 2) ^ 2 + t ^ 2) :=
    intervalIntegral.integral_nonneg hTY (fun t _ => by positivity)
  have hE : 0 ≤ x ^ (11 / 20 + ε) * (x ^ (11 / 20 + ε)) ^ (1 / 50 : ℝ) := by positivity
  have hYG : 0 ≤ (x ^ (11 / 20 + ε)) ^ 2 * ((∫ t in (-x ^ (11 / 20 + ε))..(-perronT0 x),
      ‖∑ m ∈ rightInterval ε x, (b x m : ℂ) *
          (1 : DirichletCharacter ℂ q) (m : ZMod q) /
          (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 /
        ((perronT0 x ^ 2) ^ 2 + t ^ 2)) +
      (∫ t in (perronT0 x)..(x ^ (11 / 20 + ε)),
      ‖∑ m ∈ rightInterval ε x, (b x m : ℂ) *
          (1 : DirichletCharacter ℂ q) (m : ZMod q) /
          (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 /
        ((perronT0 x ^ 2) ^ 2 + t ^ 2))) := by positivity
  nlinarith [mul_nonneg hK1 hYG, mul_nonneg hK2 hE]

/-- P0069 page 52 display 5.19 at `z0`, principal character: the statement of
`DQLowerExceptionalMeanSquare.sub_519_principal`. Body of
`Sub519.sub_519_principal_of_leaves`. -/
theorem sub_519_principal_of_frontier
    (hF52 : type_of% @DQLeaf518Split.leaf_518_M1)
    (hF519perron : type_of% @DQSub519Principal.leaf_perron_window_z0)
    (hF519harman : type_of% @DQSub519Principal.leaf_harman_mean_z0)
    (hF519integrable : type_of% @DQSub519Principal.leaf_window_integrable_z0) :
    type_of% @DQLowerExceptionalMeanSquare.sub_519_principal := by
  intro h4 h9 ω hω hz ε hε hε8 A hA
  obtain ⟨K, hK, C1, hC1⟩ := leaf_char_principal_z0_of_frontier hF519perron hF519harman hF519integrable (lowerShortWeight ω ε) (B := 4) hε
    (lowerShortWeight_divisor_bound ω ε (le_refl 4))
  obtain ⟨C2, hC2⟩ := fortiori_52_of_frontier hF52 h4 h9 ω hω hz hε hε8 A hA
  obtain ⟨C3, hC3⟩ := error_arith_z0 hε A hA K hK
  set D : ℝ := max (max C1 C2) (max C3 (max (K * C2 + C3) 1)) with hD
  refine ⟨D, fun x hx q hq1 hqQ => ?_⟩
  have hx1 : C1 ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hx
  have hx2 : C2 ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hx
  have hx3 : C3 ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hx
  have hDK : K * C2 + C3 ≤ D :=
    le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
  have hxone : (1 : ℝ) ≤ x :=
    le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hx
  have hδ : Thm2.delta (1 : DirichletCharacter ℂ q) = 1 := by simp [Thm2.delta]
  have hz0 : 0 ≤ perronZ0 x := (perronZ0_pos x).le
  refine ⟨?_, ?_⟩
  · have h := DQLeaf518Split.leaf_lemma29_integrable (lowerShortWeight ω ε) ε x hxone q 1
      (perronZ0 x) hz0
    simp only [hδ, one_mul] at h
    unfold perronW lowerG perronT0
    exact h
  · have hP := hC1 x hx1 q hq1 hqQ
    have hF := hC2 x hx2 q hq1 hqQ
    have hE := hC3 x hx3
    set Y := x ^ (11 / 20 + ε) with hYdef
    have hY0 : 0 < Y := Real.rpow_pos_of_pos (by linarith) _
    set T := perronT0 x with hTdef
    have hT0 : 0 < T := by rw [hTdef]; unfold perronT0; positivity
    have hLA : 0 ≤ Real.log x ^ (-A) := Real.rpow_nonneg (Real.log_nonneg hxone) _
    have hid : Y ^ 2 * (Y / (T ^ 2) ^ 2) = perronZ0 x ^ 2 * Y ^ 3 := by
      unfold perronZ0; rw [← hTdef]; field_simp
    have hPP : 0 ≤ perronZ0 x ^ 2 * Y ^ 3 * Real.log x ^ (-A) := by positivity
    have hFK := mul_le_mul_of_nonneg_left hF (mul_nonneg hK (sq_nonneg Y))
    have e1 : K * Y ^ 2 * (C2 * (Y / (T ^ 2) ^ 2) * Real.log x ^ (-A)) =
        K * C2 * (perronZ0 x ^ 2 * Y ^ 3 * Real.log x ^ (-A)) := by
      rw [← hid]; ring
    rw [e1] at hFK
    have e2 : C3 * perronZ0 x ^ 2 * Y ^ 3 * Real.log x ^ (-A) =
        C3 * (perronZ0 x ^ 2 * Y ^ 3 * Real.log x ^ (-A)) := by ring
    rw [e2] at hE
    have hDP := mul_le_mul_of_nonneg_right hDK hPP
    show ∫ y in (Y / 2)..(3 * Y),
        ‖(∑ m ∈ (rightInterval ε x).filter
            (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + y * perronZ0 x),
            (lowerShortWeight ω ε x m : ℂ) * (1 : DirichletCharacter ℂ q) (m : ZMod q)) -
          perronW ω ε x q y (perronZ0 x)‖ ^ 2 ≤
        D * perronZ0 x ^ 2 * Y ^ 3 * Real.log x ^ (-A)
    unfold perronW lowerG
    rw [← hTdef]
    calc _ ≤ _ := hP
      _ ≤ K * C2 * (perronZ0 x ^ 2 * Y ^ 3 * Real.log x ^ (-A)) +
          C3 * (perronZ0 x ^ 2 * Y ^ 3 * Real.log x ^ (-A)) := add_le_add hFK hE
      _ = (K * C2 + C3) * (perronZ0 x ^ 2 * Y ^ 3 * Real.log x ^ (-A)) := by ring
      _ ≤ D * (perronZ0 x ^ 2 * Y ^ 3 * Real.log x ^ (-A)) := hDP
      _ = D * perronZ0 x ^ 2 * Y ^ 3 * Real.log x ^ (-A) := by ring

end Display519

/-- P0069 page 52 display 5.20, "Combining (5.19), (5.17)": the statement of
`DQLowerExceptionalMeanSquare.leaf_520`. Body of `leaf_520_of_subleaves`. -/
theorem leaf_520_of_frontier
    (hF52 : type_of% @DQLeaf518Split.leaf_518_M1)
    (hF519perron : type_of% @DQSub519Principal.leaf_perron_window_z0)
    (hF519harman : type_of% @DQSub519Principal.leaf_harman_mean_z0)
    (hF519integrable : type_of% @DQSub519Principal.leaf_window_integrable_z0)
    (hF517two : type_of% @DQ517Window.leaf_two_main_window)
    (hF517four : type_of% @DQ517Window.leaf_four_main_window) :
    type_of% @DQLowerExceptionalMeanSquare.leaf_520 := by
  intro h4 h9 ω hω hz ε hε hε8 A hA
  obtain ⟨C1, hC1⟩ := sub_519_principal_of_frontier hF52 hF519perron hF519harman hF519integrable h4 h9 ω hω hz hε hε8 A hA
  obtain ⟨C2, hC2⟩ := sub_517_window_of_frontier hF517two hF517four ω hω hz hε hε8
  obtain ⟨C3, hC3⟩ := sub_principal_coprime ω hε hε8 A hA
  set K : ℝ := ((Nat.ceil (3 * A)).factorial : ℝ) with hK
  have hK0 : 0 ≤ K := by positivity
  set c : ℝ := |C3| + 2 * |C2| * K with hc
  have hc0 : 0 ≤ c := by positivity
  set D : ℝ := 2 * |C1| + 5 * c ^ 2 with hD
  refine ⟨max D (max (max C1 C2) (max C3 (Real.exp 1))), fun x hx q hq1 hqQ => ?_⟩
  have hxD : D ≤ x := le_trans (le_max_left _ _) hx
  have hx1 : C1 ≤ x := le_trans (le_trans (le_max_left _ _)
    (le_trans (le_max_left _ _) (le_max_right _ _))) hx
  have hx2 : C2 ≤ x := le_trans (le_trans (le_max_right _ _)
    (le_trans (le_max_left _ _) (le_max_right _ _))) hx
  have hx3 : C3 ≤ x := le_trans (le_trans (le_max_left _ _)
    (le_trans (le_max_right _ _) (le_max_right _ _))) hx
  have hxe : Real.exp 1 ≤ x := le_trans (le_trans (le_max_right _ _)
    (le_trans (le_max_right _ _) (le_max_right _ _))) hx
  have hxpos : 0 < x := lt_of_lt_of_le (Real.exp_pos 1) hxe
  have hL1 : 1 ≤ Real.log x := by
    rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) hxe
  set L := Real.log x with hLdef
  set Y := x ^ (11 / 20 + ε) with hYdef
  have hY0 : 0 < Y := Real.rpow_pos_of_pos hxpos _
  set z0 := perronZ0 x with hz0def
  have hz00 : 0 < z0 := perronZ0_pos x
  set T := perronT0 x with hTdef
  have hT1 : 1 ≤ T := by
    rw [hTdef]; unfold perronT0
    exact Real.one_le_exp (Real.rpow_nonneg (le_trans zero_le_one hL1) _)
  have hT0 : 0 < T := by linarith
  have hLA0 : 0 < L ^ (-A) := Real.rpow_pos_of_pos (by linarith) _
  have hLA1 : L ^ (-A) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hL1 (by linarith)
  -- `T0⁻¹ ≤ K L^(-A)`
  have hTinv : T⁻¹ ≤ K * L ^ (-A) := by
    have h := log_rpow_le_factorial_mul_T0 (A := A) hL1
    rw [← hLdef, ← hTdef, ← hK] at h
    have hLApos : 0 < L ^ A := Real.rpow_pos_of_pos (by linarith) _
    rw [Real.rpow_neg (by linarith), ← div_eq_mul_inv, le_div_iff₀ hLApos, inv_mul_eq_div,
      div_le_iff₀ hT0]
    exact h
  -- the three pieces
  set Aw : ℝ → ℂ := fun y => ∑ m ∈ (rightInterval ε x).filter
      (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + y * z0),
      (lowerShortWeight ω ε x m : ℂ) * (1 : DirichletCharacter ℂ q) (m : ZMod q) with hAw
  set Mw : ℝ → ℂ := fun y => ∑ m ∈ (rightInterval ε x).filter
      (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + y * z0),
      ((lowerV0 ω ε / Real.log (x ^ (11 / 20 + ε)) : ℝ) : ℂ) with hMw
  set Ww : ℝ → ℂ := fun y => perronW ω ε x q y z0 with hWw
  obtain ⟨hI1, hB1⟩ := hC1 x hx1 q hq1 hqQ
  -- pointwise bound on `A - M`
  have hAM : ∀ y ∈ Set.Icc (Y / 2) (3 * Y), ‖Aw y - Mw y‖ ≤ c * z0 * Y * L ^ (-A) := by
    intro y hy
    have e : Aw y - Mw y =
        (∑ m ∈ (rightInterval ε x).filter
            (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + y * z0),
            (lowerShortWeight ω ε x m : ℂ) *
              ((1 : DirichletCharacter ℂ q) (m : ZMod q) - 1)) +
        ∑ m ∈ (rightInterval ε x).filter
            (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + y * z0),
            ((lowerShortWeight ω ε x m : ℂ) -
              ((lowerV0 ω ε / Real.log (x ^ (11 / 20 + ε)) : ℝ) : ℂ)) := by
      simp only [hAw, hMw]
      rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun m _ => ?_
      ring
    have b3 := hC3 x hx3 q hq1 hqQ y hy
    have b2 := hC2 x hx2 y hy
    have hE := T0_err_le hT1
    rw [← hTdef, ← hz0def] at hE
    have hY0' : 0 ≤ Y := hY0.le
    have hEpos : 0 ≤ (T ^ 5)⁻¹ + z0 ^ 2 := by positivity
    have k2 : C2 * Y * ((T ^ 5)⁻¹ + z0 ^ 2) ≤ |C2| * Y * (2 * z0 * (K * L ^ (-A))) := by
      calc C2 * Y * ((T ^ 5)⁻¹ + z0 ^ 2) ≤ |C2| * Y * ((T ^ 5)⁻¹ + z0 ^ 2) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self _) hY0') hEpos
        _ ≤ |C2| * Y * (2 * z0 * T⁻¹) := mul_le_mul_of_nonneg_left hE (by positivity)
        _ ≤ |C2| * Y * (2 * z0 * (K * L ^ (-A))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hTinv (by positivity))
              (by positivity)
    have hzYL : 0 ≤ z0 * Y * L ^ (-A) := mul_nonneg (by positivity) hLA0.le
    have k3 : C3 * z0 * Y * L ^ (-A) ≤ |C3| * z0 * Y * L ^ (-A) := by
      calc C3 * z0 * Y * L ^ (-A) = C3 * (z0 * Y * L ^ (-A)) := by ring
        _ ≤ |C3| * (z0 * Y * L ^ (-A)) := mul_le_mul_of_nonneg_right (le_abs_self _) hzYL
        _ = |C3| * z0 * Y * L ^ (-A) := by ring
    rw [e]
    calc _ ≤ _ := norm_add_le _ _
      _ ≤ C3 * z0 * Y * L ^ (-A) + C2 * Y * ((T ^ 5)⁻¹ + z0 ^ 2) := add_le_add b3 b2
      _ ≤ |C3| * z0 * Y * L ^ (-A) + |C2| * Y * (2 * z0 * (K * L ^ (-A))) := add_le_add k3 k2
      _ = c * z0 * Y * L ^ (-A) := by rw [hc]; ring
  -- measurability
  have hmeas : Measurable (fun y => ‖Ww y - Mw y‖ ^ 2) := by
    have h1 := perronW_measurable ω ε x q z0
    have h2 := window_measurable ε x z0
      (fun _ => ((lowerV0 ω ε / Real.log (x ^ (11 / 20 + ε)) : ℝ) : ℂ))
    exact ((h1.sub h2).norm).pow_const 2
  have hab : Y / 2 ≤ 3 * Y := by linarith
  have hdom : ∀ y ∈ Set.Icc (Y / 2) (3 * Y), ‖Ww y - Mw y‖ ^ 2 ≤
      2 * ‖Aw y - Ww y‖ ^ 2 + 2 * (c * z0 * Y * L ^ (-A)) ^ 2 := by
    intro y hy
    have h := norm_sub_sq_le_two (Ww y) (Mw y) (Aw y)
    have h2 : ‖Aw y - Mw y‖ ^ 2 ≤ (c * z0 * Y * L ^ (-A)) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (hAM y hy) 2
    linarith
  have hRint : IntervalIntegrable (fun y => 2 * ‖Aw y - Ww y‖ ^ 2 +
      2 * (c * z0 * Y * L ^ (-A)) ^ 2) volume (Y / 2) (3 * Y) :=
    (hI1.const_mul 2).add intervalIntegrable_const
  have hInt : IntervalIntegrable (fun y => ‖Ww y - Mw y‖ ^ 2) volume (Y / 2) (3 * Y) := by
    refine IntervalIntegrable.mono_fun' hRint hmeas.aestronglyMeasurable ?_
    rw [Set.uIoc_of_le hab]
    refine (ae_restrict_iff' measurableSet_Ioc).mpr (Filter.Eventually.of_forall ?_)
    intro y hy
    dsimp only
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact hdom y (Set.Ioc_subset_Icc_self hy)
  refine ⟨hInt, ?_⟩
  have hmono := intervalIntegral.integral_mono_on hab hInt hRint hdom
  rw [intervalIntegral.integral_add (hI1.const_mul 2) intervalIntegrable_const,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const] at hmono
  simp only [smul_eq_mul] at hmono
  have hsq : (c * z0 * Y * L ^ (-A)) ^ 2 ≤ c ^ 2 * z0 ^ 2 * Y ^ 2 * L ^ (-A) := by
    have : (L ^ (-A)) ^ 2 ≤ L ^ (-A) := by nlinarith
    calc (c * z0 * Y * L ^ (-A)) ^ 2 = c ^ 2 * z0 ^ 2 * Y ^ 2 * (L ^ (-A)) ^ 2 := by ring
      _ ≤ c ^ 2 * z0 ^ 2 * Y ^ 2 * L ^ (-A) := by gcongr
  have hP : 0 ≤ z0 ^ 2 * Y ^ 3 * L ^ (-A) := by positivity
  have hB1' : 2 * (∫ y in (Y / 2)..(3 * Y), ‖Aw y - Ww y‖ ^ 2) ≤
      2 * |C1| * (z0 ^ 2 * Y ^ 3 * L ^ (-A)) := by
    have : C1 * z0 ^ 2 * Y ^ 3 * L ^ (-A) ≤ |C1| * (z0 ^ 2 * Y ^ 3 * L ^ (-A)) := by
      rw [show C1 * z0 ^ 2 * Y ^ 3 * L ^ (-A) = C1 * (z0 ^ 2 * Y ^ 3 * L ^ (-A)) by ring]
      exact mul_le_mul_of_nonneg_right (le_abs_self _) hP
    linarith
  have hconst : (3 * Y - Y / 2) * (2 * (c * z0 * Y * L ^ (-A)) ^ 2) ≤
      5 * c ^ 2 * (z0 ^ 2 * Y ^ 3 * L ^ (-A)) := by
    have : (3 * Y - Y / 2) * (2 * (c * z0 * Y * L ^ (-A)) ^ 2) ≤
        (3 * Y - Y / 2) * (2 * (c ^ 2 * z0 ^ 2 * Y ^ 2 * L ^ (-A))) := by
      gcongr
    calc _ ≤ _ := this
      _ = 5 * c ^ 2 * (z0 ^ 2 * Y ^ 3 * L ^ (-A)) := by ring
  have hfin : ∫ y in (Y / 2)..(3 * Y), ‖Ww y - Mw y‖ ^ 2 ≤ D * (z0 ^ 2 * Y ^ 3 * L ^ (-A)) := by
    rw [hD]; nlinarith
  have hmax : D * (z0 ^ 2 * Y ^ 3 * L ^ (-A)) ≤
      max D (max (max C1 C2) (max C3 (Real.exp 1))) * (z0 ^ 2 * Y ^ 3 * L ^ (-A)) :=
    mul_le_mul_of_nonneg_right (le_max_left _ _) hP
  calc _ ≤ _ := hfin
    _ ≤ _ := hmax
    _ = _ := by ring

/-! ### Displays 5.22 and 5.23 -/

/-- P0069 page 52 display 5.23: the statement of `DQLowerExceptionalMeanSquare.step_523`.
Body of that theorem. -/
theorem step_523_of_frontier
    (hF521 : type_of% @DQLowerExceptionalMeanSquare.leaf_521) :
    type_of% @DQLowerExceptionalMeanSquare.step_523 := by
  intro ω hω hz ε hε hε8 A hA
  obtain ⟨C3, hC3⟩ := hF521 ω hω hz hε hε8 (A / 2) (by linarith)
  refine ⟨max (max C3 1) (810 * C3 ^ 2), fun x hx q hq hqQ z hz1 hz2 => ?_⟩
  have hx3 : C3 ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hx
  have hx1 : 1 ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hx
  set Y := x ^ (11 / 20 + ε) with hYdef
  have hY : 0 < Y := Real.rpow_pos_of_pos (by linarith) _
  have hz0 : 0 ≤ z := le_trans (by positivity) hz1
  have hL : 0 ≤ Real.log x := Real.log_nonneg hx1
  have hLr : 0 ≤ Real.log x ^ (-A) := Real.rpow_nonneg hL _
  refine ⟨(leaf_regularity ω ε x hx1 q z hz0).1, ?_⟩
  have hpt := hC3 x hx3 q hq hqQ z (Or.inl ⟨hz1, hz2⟩)
  have hms := mean_square_of_521 hY hz0 (Real.rpow_nonneg hL (-(A / 2)))
    (fun y => perronW ω ε x q y z - z * perronH ω ε x q y) hpt
  rw [rpow_neg_half_sq A hL] at hms
  have hZ := z_sq_Y_cube_le hY hz0 hz2
  have hZ' : z ^ 2 * Y ^ 3 * Real.log x ^ (-A) ≤
      36 * ((q : ℝ) * sieveQ ε x) ^ 2 * Y * Real.log x ^ (-A) :=
    mul_le_mul_of_nonneg_right hZ hLr
  have hP : 0 ≤ ((q : ℝ) * sieveQ ε x) ^ 2 * Y * Real.log x ^ (-A) := by positivity
  have hc : 810 * C3 ^ 2 ≤ max (max C3 1) (810 * C3 ^ 2) := le_max_right _ _
  have hc3 : 0 ≤ C3 ^ 2 := sq_nonneg _
  calc _ ≤ 45 / 2 * C3 ^ 2 * z ^ 2 * Y ^ 3 * Real.log x ^ (-A) := hms
    _ = 45 / 2 * C3 ^ 2 * (z ^ 2 * Y ^ 3 * Real.log x ^ (-A)) := by ring
    _ ≤ 45 / 2 * C3 ^ 2 * (36 * ((q : ℝ) * sieveQ ε x) ^ 2 * Y * Real.log x ^ (-A)) :=
        mul_le_mul_of_nonneg_left hZ' (by positivity)
    _ = 810 * C3 ^ 2 * (((q : ℝ) * sieveQ ε x) ^ 2 * Y * Real.log x ^ (-A)) := by ring
    _ ≤ max (max C3 1) (810 * C3 ^ 2) * (((q : ℝ) * sieveQ ε x) ^ 2 * Y *
          Real.log x ^ (-A)) := mul_le_mul_of_nonneg_right hc hP
    _ = _ := by ring

/-- P0069 page 52 display 5.22: the statement of `DQLowerExceptionalMeanSquare.step_522`.
Body of that theorem. -/
theorem step_522_of_frontier
    (hF52 : type_of% @DQLeaf518Split.leaf_518_M1)
    (hF519perron : type_of% @DQSub519Principal.leaf_perron_window_z0)
    (hF519harman : type_of% @DQSub519Principal.leaf_harman_mean_z0)
    (hF519integrable : type_of% @DQSub519Principal.leaf_window_integrable_z0)
    (hF517two : type_of% @DQ517Window.leaf_two_main_window)
    (hF517four : type_of% @DQ517Window.leaf_four_main_window)
    (hF521 : type_of% @DQLowerExceptionalMeanSquare.leaf_521) :
    type_of% @DQLowerExceptionalMeanSquare.step_522 := by
  intro h4 h9 ω hω hz ε hε hε8 A hA
  obtain ⟨C2, hC2⟩ := leaf_520_of_frontier hF52 hF519perron hF519harman hF519integrable hF517two hF517four h4 h9 ω hω hz hε hε8 A hA
  obtain ⟨C3, hC3⟩ := hF521 ω hω hz hε hε8 (A / 2) (by linarith)
  obtain ⟨C4, hC4⟩ := leaf_count_scale ω hε hε8 A hA
  set M := max (max C2 C3) (max C4 1) with hM
  set K := 3240 * C3 ^ 2 + 144 * |C2| + 2 * |C4| with hK
  have hK0 : 0 ≤ K := by positivity
  have hM1 : 1 ≤ M := le_trans (le_max_right _ _) (le_max_right _ _)
  refine ⟨M + K, fun x hx q hq hqQ z hz1 hz2 => ?_⟩
  have hxM : M ≤ x := by linarith
  have hx2 : C2 ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hxM
  have hx3 : C3 ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hxM
  have hx4 : C4 ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hxM
  have hx1 : 1 ≤ x := le_trans hM1 hxM
  set Y := x ^ (11 / 20 + ε) with hYdef
  have hY : 0 < Y := Real.rpow_pos_of_pos (by linarith) _
  have hz0 : 0 ≤ z := le_trans (by positivity) hz1
  have hL : 0 ≤ Real.log x := Real.log_nonneg hx1
  have hLr : 0 ≤ Real.log x ^ (-A) := Real.rpow_nonneg hL _
  have hZ0pos := perronZ0_pos x
  have hZ0ne : perronZ0 x ≠ 0 := hZ0pos.ne'
  refine ⟨(leaf_regularity ω ε x hx1 q z hz0).2, ?_⟩
  set c : ℂ := ((lowerV0 ω ε / Real.log (x ^ (11 / 20 + ε)) : ℝ) : ℂ) with hc
  set N : ℝ → ℝ → ℂ := fun y w => ∑ m ∈ (rightInterval ε x).filter
    (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + y * w), c with hN
  set z0 := perronZ0 x with hz0def
  set r := z / z0 with hr
  have hz0C : (z0 : ℂ) ≠ 0 := by exact_mod_cast hZ0ne
  have hrz : (r : ℂ) * (z0 : ℂ) = z := by
    rw [hr, Complex.ofReal_div]; exact div_mul_cancel₀ _ hz0C
  obtain ⟨hint2, hb2⟩ := hC2 x hx2 q hq hqQ
  obtain ⟨hint4, hb4⟩ := hC4 x hx4 q hq hqQ z hz1 hz2
  have hint1 := (leaf_regularity ω ε x hx1 q z0 hZ0pos.le).1
  have hpt := hC3 x hx3 q hq hqQ z0 (Or.inr rfl)
  have hms1 := mean_square_of_521 hY hZ0pos.le (Real.rpow_nonneg hL (-(A / 2)))
    (fun y => perronW ω ε x q y z0 - z0 * perronH ω ε x q y) hpt
  rw [rpow_neg_half_sq A hL] at hms1
  have hmain := mean_square_522 (a := Y / 2) (b := 3 * Y) (by linarith) r
    (fun y => (z : ℂ) * perronH ω ε x q y - N y z)
    (fun y => perronW ω ε x q y z0 - z0 * perronH ω ε x q y)
    (fun y => perronW ω ε x q y z0 - N y z0)
    (fun y => (r : ℂ) * N y z0 - N y z)
    (fun y => by
      linear_combination (-(perronH ω ε x q y)) * hrz)
    hint1 hint2 hint4
  have hZ := z_sq_Y_cube_le hY hz0 hz2
  have hZ' : z ^ 2 * Y ^ 3 * Real.log x ^ (-A) ≤
      36 * (((q : ℝ) * sieveQ ε x) ^ 2 * Y * Real.log x ^ (-A)) := by
    have := mul_le_mul_of_nonneg_right hZ hLr
    linarith
  have hP : 0 ≤ ((q : ℝ) * sieveQ ε x) ^ 2 * Y * Real.log x ^ (-A) := by positivity
  have hb4' : ∫ y in (Y / 2)..(3 * Y), ‖(r : ℂ) * N y z0 - N y z‖ ^ 2 ≤
      C4 * (((q : ℝ) * sieveQ ε x) ^ 2 * Y * Real.log x ^ (-A)) := by
    have := hb4; rw [mul_assoc, mul_assoc] at this
    simpa only [mul_assoc] using this
  have hfin := arith_522 (P := ((q : ℝ) * sieveQ ε x) ^ 2 * Y * Real.log x ^ (-A))
    hZ0ne hr hms1 hb2 hb4' (by positivity) hZ'
  calc _ ≤ _ := hmain
    _ ≤ K * (((q : ℝ) * sieveQ ε x) ^ 2 * Y * Real.log x ^ (-A)) := hfin
    _ ≤ (M + K) * (((q : ℝ) * sieveQ ε x) ^ 2 * Y * Real.log x ^ (-A)) :=
        mul_le_mul_of_nonneg_right (by linarith) hP
    _ = _ := by ring

/-! ### The sealed statement from the frontier -/

/-- P0069 Baker Harman Pintz 1997, page 3 display 1.9 for b0, page 52 "Now (1.9) follows from
(5.18), (5.23) and (5.22)": the exact conclusion of the sealed
`LowerShortC165.lower_exceptional_mean_square`, from the nine frontier statements. PROVED:
depends on no admitted step. CONDITIONAL ON nothing but its own nine hypotheses and the cited
`h4`, `h9`. -/
theorem lower_exceptional_mean_square_of_frontier
    -- 5.1, P0069 p. 43 display (5.1) for b0 with the exceptional set of p. 19 and its count
    (hF51 : type_of% @DQLeaf518Split.leaf_518_E_M0)
    -- 5.2, P0069 p. 43 display (5.2) for b0, the principal character off `[-T0, T0]`
    (hF52 : type_of% @DQLeaf518Split.leaf_518_M1)
    -- Lemma 29 principal case, P0069 p. 44 display (5.4), "Similarly (5.2) yields (5.4)"
    (hF29 : type_of% @Prep1121LowExc.leaf_char_principal)
    -- 5.19 at z0, P0069 p. 52: Perron step [30] Lemma 3.19 for the window sum of `b χ0`
    -- 5.19 at z0, P0069 p. 52: the variant of [8] Lemma 2 with the kernel `T0^4 + t^2`
    -- 5.19 at z0, P0069 p. 52: integrability in `y` of the two integrands, tacit in the paper
    (hF519perron : type_of% @DQSub519Principal.leaf_perron_window_z0)
    (hF519harman : type_of% @DQSub519Principal.leaf_harman_mean_z0)
    (hF519integrable : type_of% @DQSub519Principal.leaf_window_integrable_z0)
    -- 5.17, P0069 p. 51: main term of the E2 sum on integer windows, PNT with exp error
    -- 5.17, P0069 p. 51: main term of the E4 sum on integer windows, PNT with exp error
    (hF517two : type_of% @DQ517Window.leaf_two_main_window)
    (hF517four : type_of% @DQ517Window.leaf_four_main_window)
    -- 5.21, P0069 p. 52 display (5.21), `W(y, z) - z H(y)` pointwise in `y`
    (hF521 : type_of% @DQLowerExceptionalMeanSquare.leaf_521) :
    type_of% @LowerShortC165.lower_exceptional_mean_square := by
  intro h4 h9 ω hω hz ε hε hε8
  exact lower_exceptional_mean_square_of_518_522_523 ω (perronW ω ε) (perronH ω ε)
    (leaf_518_of_frontier hF51 hF52 hF29 h4 h9 ω hω hz hε hε8)
    (step_523_of_frontier hF521 ω hω hz hε hε8)
    (step_522_of_frontier hF52 hF519perron hF519harman hF519integrable hF517two hF517four
      hF521 h4 h9 ω hω hz hε hε8)

/-- The sealed statement with no extra hypothesis, by feeding
`lower_exceptional_mean_square_of_frontier` the CURRENT declarations on main. CONDITIONAL ON
exactly the nine frontier declarations listed in the file header; it carries `sorryAx` as long
as any one of them does. -/
theorem lower_exceptional_mean_square_wired :
    type_of% @LowerShortC165.lower_exceptional_mean_square :=
  lower_exceptional_mean_square_of_frontier
    @DQLeaf518Split.leaf_518_E_M0 @DQLeaf518Split.leaf_518_M1
    @Prep1121LowExc.leaf_char_principal
    @DQSub519Principal.leaf_perron_window_z0 @DQSub519Principal.leaf_harman_mean_z0
    @DQSub519Principal.leaf_window_integrable_z0
    @DQ517Window.leaf_two_main_window @DQ517Window.leaf_four_main_window
    @DQLowerExceptionalMeanSquare.leaf_521

example : type_of% @lower_exceptional_mean_square_wired =
    type_of% @LowerShortC165.lower_exceptional_mean_square := rfl

/-! ### The consumer, the lower short weight b0 -/

/-- P0069 pages 43 to 52, the lower short weight b0: the exact conclusion of the sealed route
theorem `DecompC165d.lower_short_weight_analytic`, by its own proof with the sorried
`LowerShortC165.lower_exceptional_mean_square` replaced by
`lower_exceptional_mean_square_of_frontier`. PROVED: depends on no admitted step;
`LowerShortC165.lower_short_distribution`, display 1.8 for b0, has no admitted step on main.
CONDITIONAL ON nothing but the same nine hypotheses and the cited `h4`, `h9`. -/
theorem lower_short_weight_analytic_of_frontier
    -- 5.1, P0069 p. 43 display (5.1) for b0 with the exceptional set of p. 19 and its count
    (hF51 : type_of% @DQLeaf518Split.leaf_518_E_M0)
    -- 5.2, P0069 p. 43 display (5.2) for b0, the principal character off `[-T0, T0]`
    (hF52 : type_of% @DQLeaf518Split.leaf_518_M1)
    -- Lemma 29 principal case, P0069 p. 44 display (5.4), "Similarly (5.2) yields (5.4)"
    (hF29 : type_of% @Prep1121LowExc.leaf_char_principal)
    -- 5.19 at z0, P0069 p. 52: Perron step [30] Lemma 3.19 for the window sum of `b χ0`
    -- 5.19 at z0, P0069 p. 52: the variant of [8] Lemma 2 with the kernel `T0^4 + t^2`
    -- 5.19 at z0, P0069 p. 52: integrability in `y` of the two integrands, tacit in the paper
    (hF519perron : type_of% @DQSub519Principal.leaf_perron_window_z0)
    (hF519harman : type_of% @DQSub519Principal.leaf_harman_mean_z0)
    (hF519integrable : type_of% @DQSub519Principal.leaf_window_integrable_z0)
    -- 5.17, P0069 p. 51: main term of the E2 sum on integer windows, PNT with exp error
    -- 5.17, P0069 p. 51: main term of the E4 sum on integer windows, PNT with exp error
    (hF517two : type_of% @DQ517Window.leaf_two_main_window)
    (hF517four : type_of% @DQ517Window.leaf_four_main_window)
    -- 5.21, P0069 p. 52 display (5.21), `W(y, z) - z H(y)` pointwise in `y`
    (hF521 : type_of% @DQLowerExceptionalMeanSquare.leaf_521) :
    type_of% @DecompC165d.lower_short_weight_analytic := by
  intro h4 h9
  obtain ⟨ω, hω, hz⟩ := Task308.buchstab_model_exists
  refine ⟨ω, hω, hz, 4, 1/10^8, by norm_num, ?_⟩
  intro B ε hB hε hεη
  have hε8 : ε ≤ 1/10^8 := hεη.le
  refine ⟨LowerShortC165.lowerV0 ω ε, LowerShortC165.lowerShortWeight ω ε, le_rfl,
    ⟨LowerShortC165.lowerShortWeight_divisor_bound ω ε hB,
      LowerShortC165.lower_short_distribution ω hω hz hε hε8,
      lower_exceptional_mean_square_of_frontier hF51 hF52 hF29 hF519perron hF519harman
        hF519integrable hF517two hF517four hF521 h4 h9 ω hω hz hε hε8⟩,
    0, fun x _ m _ => LowerShortC165.lowerShortWeight_le_primeWeight ω ε x m⟩

/-- The sealed consumer statement with no extra hypothesis, fed the CURRENT declarations on
main. CONDITIONAL ON exactly the nine frontier declarations of the file header. -/
theorem lower_short_weight_analytic_wired :
    type_of% @DecompC165d.lower_short_weight_analytic :=
  lower_short_weight_analytic_of_frontier
    @DQLeaf518Split.leaf_518_E_M0 @DQLeaf518Split.leaf_518_M1
    @Prep1121LowExc.leaf_char_principal
    @DQSub519Principal.leaf_perron_window_z0 @DQSub519Principal.leaf_harman_mean_z0
    @DQSub519Principal.leaf_window_integrable_z0
    @DQ517Window.leaf_two_main_window @DQ517Window.leaf_four_main_window
    @DQLowerExceptionalMeanSquare.leaf_521

example : type_of% @lower_short_weight_analytic_wired =
    type_of% @DecompC165d.lower_short_weight_analytic := rfl

end LeanLab.BHP1997.Fable1129RouteFrontier
