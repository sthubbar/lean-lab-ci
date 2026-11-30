/-
CLOUD S5, burst fable-20261129, BHP1997, unit em0-frontier. WIRING, no new mathematics.
P0069 Baker Harman Pintz 1997, display 5.1 of page 43 for b0 as asserted on page 52, with the
exceptional set of page 19 and its size 1.9 of page 3: the sealed
`DQLeaf518Split.leaf_518_E_M0` from thirteen named hypotheses, the three cited zero statements
of page 19 and the ten family statements of the decomposition 5.15 on pages 50 and 51.

The proofs below are the bodies of `Fable1129EM0Page19.leaf_page19_zero_count_of_cited`,
`Fable1129EM0Count.excSet_count`, `Fable1129EM0Families.leaf_full51_rawLower_of_families`,
`Fable1129EM0Count.leaf_518_E_M0_prefix_of_count` and
`Fable1129EM0Split.leaf_518_E_M0_of_prefix`, copied with the calls to the sorried constants
replaced by hypotheses, so that `leaf_518_E_M0_of_families` has clean axioms.

WARNING: the hypothesis `hTwoPrime`, the balanced two prime product family
`leaf_full51_two_prime_product`, is covered by no lemma of the paper.

Nothing is left open in this file: no definition, no LEAF. AI wrote the Lean code. Binary Goldbach is open; this file
does not prove it.
-/
import LeanLab.BHP1997.Fable1129EM0Page19
import LeanLab.BHP1997.Fable1129EM0CutClosed
import LeanLab.BHP1997.Fable1129EM0Families

namespace LeanLab.BHP1997.Fable1129EM0Frontier

section page19
open Classical Complex DecompC165b LowerShortC165 Fable1129EM0Count Fable1129EM0Page19
open scoped BigOperators

/-- Copy of `Fable1129EM0Page19.leaf_page19_zero_count_of_cited`, P0069 page 19, with the three
cited statements as hypotheses. -/
theorem page19_count_of_hyps
    (hSiegel : type_of% @Fable1129EM0Page19.leaf_siegel_no_zero)
    (hLandau : type_of% @Fable1129EM0Page19.leaf_landau_page_unique)
    (hMont : type_of% @Fable1129EM0Page19.leaf_montgomery_12_1) :
    type_of% @Fable1129EM0Count.leaf_page19_zero_count := by
  intro ε hε hε8 B hB
  obtain ⟨Ca, ha⟩ := hSiegel hε hε8 B hB
  obtain ⟨Cb, hb⟩ := hLandau hε hε8
  obtain ⟨Cm, hCm, hm⟩ := hMont
  set K : ℝ := 2 ^ 14 * (Nat.factorial 70 : ℝ) / ε ^ 70 with hK
  have hK0 : 0 ≤ K := by positivity
  refine ⟨max (max Ca Cb) (max (Real.exp 1) (Cm * K)), fun x hx q hq1 hq2 => ?_⟩
  have hxa : Ca ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hx
  have hxb : Cb ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hx
  have hxe : Real.exp 1 ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hx
  have hCK : Cm * K ≤ max (max Ca Cb) (max (Real.exp 1) (Cm * K)) :=
    le_trans (le_max_right _ _) (le_max_right _ _)
  have hx0 : 0 < x := lt_of_lt_of_le (Real.exp_pos _) hxe
  have hL1 : (1 : ℝ) ≤ Real.log x := (Real.le_log_iff_exp_le hx0).mpr hxe
  have hx2 : (2 : ℝ) ≤ x := by
    have := Real.add_one_le_exp (1 : ℝ)
    linarith
  have : NeZero q := ⟨by omega⟩
  refine ⟨fun h1 => ?_, fun h2 => ?_, ?_⟩
  · refine Finset.eq_empty_of_forall_notMem (fun χ hχ => ?_)
    obtain ⟨ρ, h0, hr1, hr2, hi⟩ := (mem_excSet χ).mp hχ
    exact ha x hxa q h1 χ ρ h0 hr1 hr2 hi
  · refine Finset.card_le_one.mpr (fun χ₁ h₁ χ₂ h₂ => ?_)
    obtain ⟨ρ₁, a0, a1, a2, a3⟩ := (mem_excSet χ₁).mp h₁
    obtain ⟨ρ₂, b0, b1, b2, b3⟩ := (mem_excSet χ₂).mp h₂
    exact hb x hxb q h2 χ₁ χ₂ ρ₁ ρ₂ a0 a1 a2 a3 b0 b1 b2 b3
  · obtain ⟨Z, hZ, hcard⟩ := card_excSet_le_density (ε := ε) (x := x) (q := q)
    have hq1' : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq1
    have hx1 : (1 : ℝ) ≤ x := by linarith
    have hqx : (q : ℝ) ≤ x := by
      have h20 := LeanLab.BHP1997.DQLowerExceptionalMeanSquare.Sub519.sieveQ_le_rpow hε8 hε hx1
      have hq2' : (q : ℝ) ≤ (sieveQ ε x : ℝ) := by exact_mod_cast hq2
      have : x ^ (1 / 20 : ℝ) ≤ x ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)
      rw [Real.rpow_one] at this
      linarith
    have hδ0 : 0 ≤ ε / Real.log x ^ (4 / 5 : ℝ) :=
      div_nonneg hε.le (Real.rpow_nonneg (by linarith) _)
    have hδ : ε / Real.log x ^ (4 / 5 : ℝ) ≤ 1 / 5 := by
      have h45 : (1 : ℝ) ≤ Real.log x ^ (4 / 5 : ℝ) := Real.one_le_rpow hL1 (by norm_num)
      rw [div_le_iff₀ (by linarith)]
      have : ε ≤ 1 / 5 := le_trans hε8 (by norm_num)
      nlinarith
    have hmont := hm q x (1 - ε / Real.log x ^ (4 / 5 : ℝ)) hx2 (by linarith) (by linarith) Z hZ
    have har := density_arith hε hL1 hx1 hq1' hqx
    calc ((excSet ε x q).card : ℝ) ≤ ∑ χ : DirichletCharacter ℂ q, ((Z χ).card : ℝ) := hcard
      _ ≤ Cm * ((q : ℝ) * x) ^ (3 * (1 - (1 - ε / Real.log x ^ (4 / 5 : ℝ)))) *
            Real.log ((q : ℝ) * x) ^ 14 := hmont
      _ = Cm * (((q : ℝ) * x) ^ (3 * (1 - (1 - ε / Real.log x ^ (4 / 5 : ℝ)))) *
            Real.log ((q : ℝ) * x) ^ 14) := by ring
      _ ≤ Cm * (K * Real.exp (7 * ε * Real.log x ^ (1 / 5 : ℝ))) :=
          mul_le_mul_of_nonneg_left har hCm.le
      _ = Cm * K * Real.exp (7 * ε * Real.log x ^ (1 / 5 : ℝ)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hCK (Real.exp_pos _).le

end page19

section count
open Classical Complex DecompC165b LowerShortC165 Fable1129EM0Count
open scoped BigOperators
open MeasureTheory

/-- Copy of `Fable1129EM0Count.excSet_count`, P0069 page 19 last line and page 3 display 1.9,
with the page 19 count as a hypothesis. -/
theorem excSet_count_of_hyp (hCount : type_of% @Fable1129EM0Count.leaf_page19_zero_count) :
    type_of% @Fable1129EM0Count.excSet_count := by
  intro ε hε hε8 A hA
  obtain ⟨C0, h0⟩ := hCount hε hε8 (4 * A) (by positivity)
  obtain ⟨L0, hL0⟩ := Filter.eventually_atTop.mp
    (Task670ExceptionalCount.eventually_large_modulus_scale ε A)
  refine ⟨max (max C0 (Real.exp (max L0 1))) (|C0| + 1), fun x hx q hq1 hq2 => ?_⟩
  have hx0 : C0 ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hx
  have hxe : Real.exp (max L0 1) ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hx
  have hxpos : 0 < x := lt_of_lt_of_le (Real.exp_pos _) hxe
  have hLm : max L0 1 ≤ Real.log x := (Real.le_log_iff_exp_le hxpos).mpr hxe
  have hLL0 : L0 ≤ Real.log x := le_trans (le_max_left _ _) hLm
  have hL1 : (1 : ℝ) ≤ Real.log x := le_trans (le_max_right _ _) hLm
  have hLpos : 0 < Real.log x := by linarith
  have hCf : |C0| + 1 ≤ max (max C0 (Real.exp (max L0 1))) (|C0| + 1) := le_max_right _ _
  have habs : 0 ≤ |C0| := abs_nonneg _
  have hK : 0 ≤ (q : ℝ) ^ (1 / 2 : ℝ) * Real.log x ^ (-2 * A) :=
    mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) (Real.rpow_nonneg hLpos.le _)
  obtain ⟨ha, hb, hc⟩ := h0 x hx0 q hq1 hq2
  rw [mul_assoc]
  by_cases h1 : (q : ℝ) ≤ Real.log x ^ (4 * A)
  · rw [ha h1, Finset.card_empty, Nat.cast_zero]
    exact mul_nonneg (by linarith) hK
  · by_cases h2 : (q : ℝ) ≤ Real.exp (Real.log x ^ (4 / 5 : ℝ))
    · have hm := Task670ExceptionalCount.middle_modulus_card hLpos (le_of_not_ge h1)
        (excSet ε x q) (hb h2)
      calc ((excSet ε x q).card : ℝ) ≤ 1 * ((q : ℝ) ^ (1 / 2 : ℝ) * Real.log x ^ (-2 * A)) := by
            rw [one_mul]; exact hm
        _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) hK
    · have hs := hL0 (Real.log x) hLL0 (q : ℝ) (le_of_not_ge h2)
      calc ((excSet ε x q).card : ℝ) ≤ C0 * Real.exp (7 * ε * Real.log x ^ (1 / 5 : ℝ)) := hc
        _ ≤ |C0| * Real.exp (7 * ε * Real.log x ^ (1 / 5 : ℝ)) :=
            mul_le_mul_of_nonneg_right (le_abs_self _) (Real.exp_pos _).le
        _ ≤ |C0| * ((q : ℝ) ^ (1 / 2 : ℝ) * Real.log x ^ (-2 * A)) :=
            mul_le_mul_of_nonneg_left hs habs
        _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) hK


/-- Copy of `Fable1129EM0Count.leaf_518_E_M0_prefix_of_count`, with the page 19 count and the
prefix form of display 5.1 as hypotheses. -/
theorem prefix_of_hyps (hCount : type_of% @Fable1129EM0Count.leaf_page19_zero_count)
    (hPrefix : type_of% @Fable1129EM0Count.leaf_prefix51_rawLower) :
    type_of% @Fable1129EM0Split.leaf_518_E_M0_prefix := by
  intro h4 h9 ε hε hε8
  refine ⟨fun _ x q => excSet ε x q, fun A hA A' hA' => ?_⟩
  obtain ⟨C1, hC1⟩ := excSet_count_of_hyp hCount hε hε8 A hA
  obtain ⟨C2, hC2⟩ := hPrefix h4 h9 hε hε8 A' hA'
  refine ⟨max (max C1 C2) 1, fun x hx q hq1 hq2 => ?_⟩
  have hx1 : C1 ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hx
  have hx2 : C2 ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hx
  have hxx : (1 : ℝ) ≤ x := le_trans (le_max_right _ _) hx
  have hY : 0 < x ^ (11 / 20 + ε) := Real.rpow_pos_of_pos (by linarith) _
  have hK : 0 ≤ (q : ℝ) ^ (1 / 2 : ℝ) * Real.log x ^ (-2 * A) :=
    mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) (Real.rpow_nonneg (Real.log_nonneg hxx) _)
  have hX : 0 ≤ (x ^ (11 / 20 + ε) / (x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2) *
      Real.log x ^ (-A') :=
    mul_nonneg (div_nonneg hY.le (sq_nonneg _)) (Real.rpow_nonneg (Real.log_nonneg hxx) _)
  constructor
  · calc ((excSet ε x q).card : ℝ) ≤ C1 * ((q : ℝ) ^ (1 / 2 : ℝ) * Real.log x ^ (-2 * A)) := by
          rw [← mul_assoc]; exact hC1 x hx1 q hq1 hq2
      _ ≤ max (max C1 C2) 1 * ((q : ℝ) ^ (1 / 2 : ℝ) * Real.log x ^ (-2 * A)) :=
          mul_le_mul_of_nonneg_right (le_trans (le_max_left _ _) (le_max_left _ _)) hK
      _ = _ := by ring
  · intro i hi
    refine (hC2 x hx2 q hq1 hq2 i hi).trans ?_
    calc _ = C2 * ((x ^ (11 / 20 + ε) / (x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2) *
          Real.log x ^ (-A')) := by ring
      _ ≤ max (max C1 C2) 1 * ((x ^ (11 / 20 + ε) / (x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2) *
          Real.log x ^ (-A')) :=
          mul_le_mul_of_nonneg_right (le_trans (le_max_right _ _) (le_max_left _ _)) hX
      _ = _ := by ring

end count

section split
open Classical Complex DecompC165b LowerShortC165 Fable1129EM0Split
open scoped BigOperators
open MeasureTheory

/-- Copy of `Fable1129EM0Split.leaf_518_E_M0_of_prefix`, partial summation against the lab
factor, P0069 page 43 display 5.1 and page 52, with the prefix statement as a hypothesis. -/
theorem e_m0_of_prefix_hyp (hPre : type_of% @Fable1129EM0Split.leaf_518_E_M0_prefix) :
    type_of% @DQLeaf518Split.leaf_518_E_M0 := by
  intro h4 h9 ω hω hz ε hε hε8
  obtain ⟨E, hE⟩ := hPre h4 h9 hε hε8
  obtain ⟨X, hX⟩ :=
    Task670CharacterFamily518.lower_factor_character_mean_square ω hω hz hε hε8
  refine ⟨E, fun A hA A' hA' => ?_⟩
  obtain ⟨C, hC⟩ := hE A hA A' hA'
  refine ⟨max (4 * |C|) (max C (max X 1)), fun x hx q hq1 hq2 => ?_⟩
  have hxC : C ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hx
  have hxX : X ≤ x :=
    le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hx
  have hx1 : (1 : ℝ) ≤ x :=
    le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hx
  have hC4 : 4 * |C| ≤ max (4 * |C|) (max C (max X 1)) := le_max_left _ _
  have hCC : C ≤ max (4 * |C|) (max C (max X 1)) := le_trans (le_max_left _ _) (le_max_right _ _)
  obtain ⟨hcard, hpre⟩ := hC x hxC q hq1 hq2
  have hY : 0 < x ^ (11 / 20 + ε) := Real.rpow_pos_of_pos (by linarith) _
  have hQ : (1 : ℝ) ≤ (sieveQ ε x : ℝ) := by exact_mod_cast hq1.trans hq2
  have hq : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq1
  have hk : 0 < x ^ (11 / 20 + ε) / (q * sieveQ ε x) :=
    div_pos hY (mul_pos (by linarith) (by linarith))
  have hK : 0 ≤ (q : ℝ) ^ (1 / 2 : ℝ) * Real.log x ^ (-2 * A) :=
    mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) (Real.rpow_nonneg (Real.log_nonneg hx1) _)
  have hS : 0 ≤ (x ^ (11 / 20 + ε) / (x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2) *
      Real.log x ^ (-A') :=
    mul_nonneg (div_nonneg hY.le (sq_nonneg _)) (Real.rpow_nonneg (Real.log_nonneg hx1) _)
  constructor
  · calc ((E A x q).card : ℝ) ≤ C * ((q : ℝ) ^ (1 / 2 : ℝ) * Real.log x ^ (-2 * A)) := by
          rw [← mul_assoc]; exact hcard
      _ ≤ max (4 * |C|) (max C (max X 1)) * ((q : ℝ) ^ (1 / 2 : ℝ) * Real.log x ^ (-2 * A)) :=
          mul_le_mul_of_nonneg_right hCC hK
      _ = _ := by ring
  · set k : ℝ := x ^ (11 / 20 + ε) / (q * sieveQ ε x) with hkdef
    set R : ℝ := |C| * ((x ^ (11 / 20 + ε) / k ^ 2) * Real.log x ^ (-A')) with hR
    have hR0 : 0 ≤ R := mul_nonneg (abs_nonneg _) hS
    have hw : Continuous (fun t : ℝ => (k ^ 2 + t ^ 2)⁻¹) :=
      Continuous.inv₀ ((continuous_const.pow 2).add (continuous_id.pow 2))
        (fun t => (add_pos_of_pos_of_nonneg (pow_pos hk 2) (sq_nonneg t)).ne')
    have h := hX x hxX q
      (((Finset.univ : Finset (DirichletCharacter ℂ q)) \ E A x q).filter (· ≠ 1))
      (fun m χ t => (rawLower ε x m : ℂ) * χ (m : ZMod q) /
        (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I))
      (fun t => (k ^ 2 + t ^ 2)⁻¹) (-x ^ (11 / 20 + ε)) (x ^ (11 / 20 + ε)) R
      (by linarith) hR0 (fun m hm χ _ => term_continuous hm _) hw
      (fun t _ => inv_nonneg.mpr (add_nonneg (sq_nonneg _) (sq_nonneg _)))
      (fun i hi => by
        have h1 := hpre i hi
        simp only [div_eq_mul_inv] at h1 ⊢
        refine h1.trans ?_
        have : C * (x ^ (11 / 20 + ε) * (k ^ 2)⁻¹) * Real.log x ^ (-A') ≤
            |C| * (x ^ (11 / 20 + ε) * (k ^ 2)⁻¹ * Real.log x ^ (-A')) := by
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_right (le_abs_self C)
            (by simpa only [div_eq_mul_inv] using hS)
        simpa only [hR, div_eq_mul_inv] using this)
    have hterm : ∀ (χ : DirichletCharacter ℂ q) (t : ℝ),
        ‖∑ m ∈ rightInterval ε x, (lowerShortWeight ω ε x m : ℂ) * χ (m : ZMod q) /
            (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 / (k ^ 2 + t ^ 2) =
        ‖∑ m ∈ rightInterval ε x, (lowerFactor ω ε x m : ℂ) *
            ((rawLower ε x m : ℂ) * χ (m : ZMod q) /
              (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I))‖ ^ 2 * (k ^ 2 + t ^ 2)⁻¹ := by
      intro χ t
      rw [div_eq_mul_inv]
      congr 3
      refine Finset.sum_congr rfl (fun m _ => ?_)
      simp only [lowerShortWeight, Complex.ofReal_mul]
      ring
    simp only [hterm]
    refine h.trans ?_
    calc 4 * R = (4 * |C|) * ((x ^ (11 / 20 + ε) / k ^ 2) * Real.log x ^ (-A')) := by
          rw [hR]; ring
      _ ≤ max (4 * |C|) (max C (max X 1)) *
          ((x ^ (11 / 20 + ε) / k ^ 2) * Real.log x ^ (-A')) :=
          mul_le_mul_of_nonneg_right hC4 hS
      _ = _ := by ring

end split

section families
open Classical Complex Decomp132 DecompC165b DecompC165d LowerShortC165 DQLeaf518Split
open LeanLab.BHP1997.Fable1129EM0Count LeanLab.BHP1997.Fable1129M1Kept
open LeanLab.BHP1997.Fable1129EM0Families
open scoped BigOperators
open MeasureTheory

/-- Copy of `Fable1129EM0Families.leaf_full51_rawLower_of_families`, P0069 pages 48 to 52,
with the ten family statements of 5.15 as hypotheses. -/
theorem full51_of_hyps
    (hSieve : type_of% @Fable1129EM0Families.leaf_full51_sieve)
    (hPrimeSieve : type_of% @Fable1129EM0Families.leaf_full51_prime_sieve)
    (hTwo33 : type_of% @Fable1129EM0Families.leaf_full51_two_lemma33)
    (hTwo35Q1 : type_of% @Fable1129EM0Families.leaf_full51_two_lemma35_Q1)
    (hTwo35Q2 : type_of% @Fable1129EM0Families.leaf_full51_two_lemma35_Q2)
    (hTwoPrime : type_of% @Fable1129EM0Families.leaf_full51_two_prime_product)
    (hDSieve : type_of% @Fable1129EM0Families.leaf_full51_D_sieve)
    (hDThreeSieve : type_of% @Fable1129EM0Families.leaf_full51_D_three_sieve)
    (hDThree516 : type_of% @Fable1129EM0Families.leaf_full51_D_three_516)
    (hDFour33 : type_of% @Fable1129EM0Families.leaf_full51_D_four_lemma33) :
    type_of% @Fable1129EM0Families.leaf_full51_rawLower_of_families := by
  intro h4 h9 ε hε hε8
  have h0 := hSieve h4 h9 hε hε8
  have h1 := full51_neg (hPrimeSieve h4 h9 hε hε8)
  have h2 := hTwo33 h4 h9 hε hε8
  have h3 := hTwo35Q1 h4 h9 hε hε8
  have h4' := hTwo35Q2 h4 h9 hε hε8
  have h5 := hTwoPrime h4 h9 hε hε8
  have h6 := hDSieve h4 h9 hε hε8
  have h7 := full51_neg (hDThreeSieve h4 h9 hε hε8)
  have h8 := full51_neg (hDThree516 h4 h9 hε hε8)
  have h9' := hDFour33 h4 h9 hε hε8
  have hsum := full51_add (full51_add (full51_add (full51_add (full51_add
    (full51_add (full51_add (full51_add (full51_add h0 h1) h2) h3) h4') h5) h6) h7) h8) h9'
  obtain ⟨X, hX⟩ := rawLower_kept_identity hε hε8
  refine full51_congr hsum ⟨X, fun x hx m hm => ?_⟩
  have := hX x hx m hm
  linarith

end families

/-- P0069 Baker Harman Pintz 1997, display 5.1 of page 43 for b0, page 52, off the set `E_q` of
page 19 with the size 1.9 of page 3: the sealed `DQLeaf518Split.leaf_518_E_M0` from the three
cited zero statements of page 19, Siegel, Landau and Page, Montgomery Theorem 12.1, and the ten
family statements of the decomposition 5.15. PROVED as an implication, clean axioms. The
hypothesis `hTwoPrime` is covered by no lemma of the paper. -/
theorem leaf_518_E_M0_of_families
    (hSiegel : type_of% @Fable1129EM0Page19.leaf_siegel_no_zero)
    (hLandau : type_of% @Fable1129EM0Page19.leaf_landau_page_unique)
    (hMont : type_of% @Fable1129EM0Page19.leaf_montgomery_12_1)
    (hSieve : type_of% @Fable1129EM0Families.leaf_full51_sieve)
    (hPrimeSieve : type_of% @Fable1129EM0Families.leaf_full51_prime_sieve)
    (hTwo33 : type_of% @Fable1129EM0Families.leaf_full51_two_lemma33)
    (hTwo35Q1 : type_of% @Fable1129EM0Families.leaf_full51_two_lemma35_Q1)
    (hTwo35Q2 : type_of% @Fable1129EM0Families.leaf_full51_two_lemma35_Q2)
    (hTwoPrime : type_of% @Fable1129EM0Families.leaf_full51_two_prime_product)
    (hDSieve : type_of% @Fable1129EM0Families.leaf_full51_D_sieve)
    (hDThreeSieve : type_of% @Fable1129EM0Families.leaf_full51_D_three_sieve)
    (hDThree516 : type_of% @Fable1129EM0Families.leaf_full51_D_three_516)
    (hDFour33 : type_of% @Fable1129EM0Families.leaf_full51_D_four_lemma33) :
    type_of% @DQLeaf518Split.leaf_518_E_M0 :=
  have hCount : type_of% @Fable1129EM0Count.leaf_page19_zero_count :=
    page19_count_of_hyps @hSiegel @hLandau @hMont
  e_m0_of_prefix_hyp (prefix_of_hyps @hCount
    (Fable1129EM0CutClosed.leaf_prefix51_rawLower_of_full51
      (full51_of_hyps @hSieve @hPrimeSieve @hTwo33 @hTwo35Q1 @hTwo35Q2 @hTwoPrime @hDSieve
        @hDThreeSieve @hDThree516 @hDFour33)))

/-- The wiring fed with the current sorried declarations: CONDITIONAL ON the three cited LEAFs
of `Fable1129EM0Page19` and the ten family LEAFs of `Fable1129EM0Families`. -/
theorem leaf_518_E_M0_wired : type_of% @DQLeaf518Split.leaf_518_E_M0 :=
  leaf_518_E_M0_of_families @Fable1129EM0Page19.leaf_siegel_no_zero
    @Fable1129EM0Page19.leaf_landau_page_unique @Fable1129EM0Page19.leaf_montgomery_12_1
    @Fable1129EM0Families.leaf_full51_sieve @Fable1129EM0Families.leaf_full51_prime_sieve
    @Fable1129EM0Families.leaf_full51_two_lemma33 @Fable1129EM0Families.leaf_full51_two_lemma35_Q1
    @Fable1129EM0Families.leaf_full51_two_lemma35_Q2
    @Fable1129EM0Families.leaf_full51_two_prime_product @Fable1129EM0Families.leaf_full51_D_sieve
    @Fable1129EM0Families.leaf_full51_D_three_sieve @Fable1129EM0Families.leaf_full51_D_three_516
    @Fable1129EM0Families.leaf_full51_D_four_lemma33

example : type_of% @leaf_518_E_M0_wired = type_of% @DQLeaf518Split.leaf_518_E_M0 := rfl

end LeanLab.BHP1997.Fable1129EM0Frontier
