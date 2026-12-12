import LeanLab.ExceptionalSet.KnapowskiSquareCount
import LeanLab.ExceptionalSet.KnapowskiDisplay36
import LeanLab.ExceptionalSet.Prachar362
import LeanLab.ExceptionalSet.KnapowskiLemmaI1129
import LeanLab.ExceptionalSet.KnapowskiSec7Small1129
import LeanLab.ExceptionalSet.PrincipalZeroFree1129
import LeanLab.ExceptionalSet.DeuringHeilbronnSplit1129
import LeanLab.ExceptionalSet.Prachar362
import LeanLab.ExceptionalSet.SPLIT_knapowski_display72_1129
import LeanLab.ExceptionalSet.RelativeMean779
import LeanLab.ExceptionalSet.MV71SmallTheta
import LeanLab.ExceptionalSet.GallagherWidth1129
import LeanLab.ExceptionalSet.ShortSumsEffective1129
import LeanLab.ExceptionalSet.SignedMajor779
import LeanLab.ExceptionalSet.SignedMargin779
import LeanLab.ExceptionalSet.U1432MVNoExc

/-!
Brüdern and Perelli 1998, pages 358 to 364, displays 11 to 13 and 20 to 22.
Resolve the cases with a fixed signed margin before using the relative
estimate on page 364.
Source https://doi.org/10.5802/aif.1621
AI wrote the Lean code. Goldbach is open.
-/

namespace LeanLab.ExceptionalSet.UpJ200.Decomp559b

open Finset
open DQDisplay21P0082 (singFactor singSeries_split singFactor_nonneg singSeries_nonneg twistedSing)
open DQLeafCoprimeSelected (singSeries)

/-- LEAF. Class EASY. Brüdern and Perelli 1998, pages 358 and 359,
displays 11 and 12, and page 363 display 21. On the empty product
branch at an even frequency, the only prime of the conductor absent
from the frequency can be three. It contributes a ratio of two. -/
theorem empty_product_totient_factor (m : ℤ) (r : ℕ) (hm : m ≠ 0) (hr : r ≠ 0)
    (he : Even m) (hempty : ¬ ∃ p : ℕ, p.Prime ∧ p ∣ r ∧ 3 < p ∧ ¬ (p : ℤ) ∣ m) :
    ((r : ℝ) / (r.totient : ℝ)) *
      (∏' p : Nat.Primes, if (p : ℕ) ∣ r then 1 else singFactor m p) =
      (if 3 ∣ r ∧ ¬ (3 : ℤ) ∣ m then 2 else 1) * singSeries m := by
  classical
  have hlocal : ∀ p ∈ r.primeFactors, (p : ℝ) / ((p : ℝ) - 1) =
      singFactor m p * (if p = 3 ∧ ¬ (3 : ℤ) ∣ m then 2 else 1) := by
    intro p hp
    obtain ⟨hp, hpr, _⟩ := Nat.mem_primeFactors.mp hp
    have hpone : (p : ℝ) - 1 ≠ 0 := by
      have := (show (2 : ℝ) ≤ p by exact_mod_cast hp.two_le)
      linarith
    by_cases hpm : (p : ℤ) ∣ m
    · have hcase : ¬ (p = 3 ∧ ¬ (3 : ℤ) ∣ m) := by
        rintro ⟨rfl, hmiss⟩
        exact hmiss hpm
      rw [singFactor, ite_eq_left hpm, ite_eq_right hcase, mul_one]
      field_simp
      ring
    · have hp2 : p ≠ 2 := by
        rintro rfl
        exact hpm (by simpa using (even_iff_two_dvd.mp he))
      have hle : p ≤ 3 := by
        by_contra! hlt
        exact hempty ⟨p, hp, hpr, hlt, hpm⟩
      have h3 : p = 3 := by have := hp.two_le; omega
      subst p
      have hmiss : ¬ (3 : ℤ) ∣ m := by exact_mod_cast hpm
      norm_num [singFactor, hmiss]
  have hcorrection :
      (∏ p ∈ r.primeFactors, if p = 3 ∧ ¬ (3 : ℤ) ∣ m then (2 : ℝ) else 1) =
        (if 3 ∣ r ∧ ¬ (3 : ℤ) ∣ m then 2 else 1) := by
    by_cases hm3 : (3 : ℤ) ∣ m
    · simp [hm3]
    · simp only [hm3, not_false_eq_true, and_true, Finset.prod_ite_eq']
      simp [Nat.mem_primeFactors, Nat.prime_three, hr]
  rw [singSeries_split m hm r hr, MV75U1432.div_totient_eq_prod hr,
    Finset.prod_congr rfl hlocal, Finset.prod_mul_distrib, hcorrection]
  ring

/-- LEAF. Class MEDIUM. Brüdern and Perelli 1998, page 359 display 12
and page 363 display 21. With the prime product empty, the absolute
twisted series equals the ordinary series or is at most half of it.
The totient of the conductor divided by its gcd gives the discrete gap. -/
theorem empty_product_twisted_eq_or_half {r : ℕ} [NeZero r]
    (χ : DirichletCharacter ℂ r) (m : ℤ) (hm : m ≠ 0) (he : Even m)
    (hempty : ¬ ∃ p : ℕ, p.Prime ∧ p ∣ r ∧ 3 < p ∧ ¬ (p : ℤ) ∣ m) :
    |twistedSing χ m| = singSeries m ∨ |twistedSing χ m| ≤ singSeries m / 2 := by
  have hr : r ≠ 0 := NeZero.ne r
  let d := r / Int.gcd m r
  have hgdvd : Int.gcd m r ∣ r := by
    simpa using Int.gcd_dvd_natAbs_right m (r : ℤ)
  have hprod : d * Int.gcd m r = r := Nat.div_mul_cancel hgdvd
  have hd : d ≠ 0 := by
    intro hz
    rw [hz, zero_mul] at hprod
    exact hr hprod.symm
  have hφn : 0 < d.totient := Nat.totient_pos.mpr (Nat.pos_of_ne_zero hd)
  have hφ : (0 : ℝ) < d.totient := by exact_mod_cast hφn
  have hS := singSeries_nonneg m
  have hsign : χ (-1) = 1 ∨ χ (-1) = -1 := by
    apply sq_eq_one_iff.mp
    rw [sq, ← map_mul]
    simp
  have habs : |(χ (-1)).re| = 1 := by rcases hsign with h | h <;> simp [h]
  by_cases hsq : Squarefree d
  · have hμ : |(ArithmeticFunction.moebius d : ℝ)| = 1 := by
      exact_mod_cast ArithmeticFunction.abs_moebius_eq_one_of_squarefree hsq
    have hfactor := empty_product_totient_factor m r hm hr he hempty
    have hE :
        |twistedSing χ m| =
          ((if 3 ∣ r ∧ ¬ (3 : ℤ) ∣ m then 2 else 1) / (d.totient : ℝ)) * singSeries m := by
      unfold twistedSing
      change |(χ (-1)).re * (ArithmeticFunction.moebius d : ℝ) *
        ((r : ℝ) / ((r.totient : ℝ) * (d.totient : ℝ))) *
        (∏' p : Nat.Primes, if (p : ℕ) ∣ r then 1 else singFactor m p)| = _
      have htail : 0 ≤ ∏' p : Nat.Primes, if (p : ℕ) ∣ r then 1 else singFactor m p :=
        tprod_nonneg (fun p => by
          split_ifs
          · exact zero_le_one
          · exact singFactor_nonneg m p.2)
      rw [abs_mul, abs_mul, abs_mul, habs, hμ, one_mul,
        abs_of_nonneg (by positivity), abs_of_nonneg htail]
      calc
        _ = (1 / (d.totient : ℝ)) *
            (((r : ℝ) / (r.totient : ℝ)) *
              (∏' p : Nat.Primes, if (p : ℕ) ∣ r then 1 else singFactor m p)) := by ring
        _ = _ := by rw [hfactor]; ring
    rw [hE]
    by_cases h3 : 3 ∣ r ∧ ¬ (3 : ℤ) ∣ m
    · rw [ite_eq_left h3]
      have h3m : ¬ 3 ∣ Int.gcd m r := fun h =>
        h3.2 (dvd_trans (by exact_mod_cast h) (Int.gcd_dvd_left m r))
      have hmul : 3 ∣ d * Int.gcd m r := by rw [hprod]; exact h3.1
      have h3d : 3 ∣ d := (Nat.prime_three.dvd_mul.mp hmul).resolve_right h3m
      obtain ⟨k, hk⟩ := Nat.totient_even ((show 2 < (3 : ℕ) by decide).trans_le
        (Nat.le_of_dvd (Nat.pos_of_ne_zero hd) h3d))
      by_cases htwo : d.totient = 2
      · left
        simp [htwo]
      · right
        have hfour : (4 : ℝ) ≤ d.totient := by exact_mod_cast (show 4 ≤ d.totient by omega)
        have hratio : (2 : ℝ) / d.totient ≤ 1 / 2 := by
          rw [div_le_iff₀ hφ]; linarith
        exact (mul_le_mul_of_nonneg_right hratio hS).trans_eq (by ring)
    · rw [ite_eq_right h3]
      by_cases hone : d.totient = 1
      · left
        simp [hone]
      · right
        have htwo : (2 : ℝ) ≤ d.totient := by exact_mod_cast (show 2 ≤ d.totient by omega)
        have hratio : (1 : ℝ) / d.totient ≤ 1 / 2 := by
          rw [div_le_iff₀ hφ]; linarith
        exact (mul_le_mul_of_nonneg_right hratio hS).trans_eq (by ring)
  · right
    have hμ := ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsq
    unfold twistedSing
    change |(χ (-1)).re * (ArithmeticFunction.moebius d : ℝ) * _ * _| ≤ _
    rw [hμ]
    simp only [Int.cast_zero, mul_zero, zero_mul, abs_zero]
    exact div_nonneg hS (by norm_num)

/-- LEAF. Class EASY. Brüdern and Perelli 1998, pages 359 and 364,
displays 12 and 13 and case ii d. Away from exact negative equality of the
singular series, the signed correction costs at most half the ordinary term. -/
theorem empty_product_signed_half_of_ne {r : ℕ} [NeZero r]
    (χ : DirichletCharacter ℂ r) (m : ℤ) (hm : 0 < m) (he : Even m)
    (β P : ℝ) (hβ : β ≤ 1)
    (hempty : ¬ ∃ p : ℕ, p.Prime ∧ p ∣ r ∧ 3 < p ∧ ¬ (p : ℤ) ∣ m)
    (hne : twistedSing χ m ≠ -singSeries m) :
    -((m : ℝ) * singSeries m / 2) ≤ DQDisplay21P0082.Itilde β P m * twistedSing χ m := by
  have hS := singSeries_nonneg m
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  let I := DQDisplay21P0082.Itilde β P m
  have hI0 : 0 ≤ I := by
    unfold I DQDisplay21P0082.Itilde
    refine sum_nonneg (fun k hk => Real.rpow_nonneg ?_ _)
    obtain ⟨hk0, hkm⟩ := Finset.mem_Ioo.mp (Finset.mem_filter.mp hk).1
    have hk0' : (0 : ℝ) < k := by exact_mod_cast hk0
    have hkm' : (k : ℝ) < m := by exact_mod_cast hkm
    exact mul_nonneg hk0'.le (sub_nonneg.mpr hkm'.le)
  have hIH : I ≤ (m : ℝ) :=
    (le_abs_self I).trans (DQDisplay21P0082.Itilde_abs_le β P hβ m hm.le)
  by_cases hT : 0 ≤ twistedSing χ m
  · exact (neg_nonpos.mpr (by positivity)).trans (mul_nonneg hI0 hT)
  push Not at hT
  rcases empty_product_twisted_eq_or_half χ m hm.ne' he hempty with heq | hhalf
  · rw [abs_of_neg hT] at heq
    exact (hne (by linarith)).elim
  · have ht := (abs_le.mp hhalf).1
    have hlow := mul_le_mul_of_nonneg_left ht hI0
    have hhigh := mul_le_mul_of_nonneg_right hIH (div_nonneg hS (by norm_num : (0 : ℝ) ≤ 2))
    change -((m : ℝ) * singSeries m / 2) ≤ I * twistedSing χ m
    linarith only [hlow, hhigh]

open Real Filter
open BrudernPerelli1998 (F)
open U1539 (R1 calE nu)
open LeanLab.ExceptionalSet.UpJ200.DecompJ200 (window)
open Decomp527a (divisorError)

/-- LEAF. Class MEDIUM. Brüdern and Perelli 1998, page 364 case ii d.
CONDITIONAL ON the relative estimate for exact negative equality of the
singular series and a gap below log two over log m. All other empty
product frequencies satisfy the fixed half margin. -/
theorem relative_window_of_full_cancellation
    (hCancel : ∀ (γ : ℝ), 1 < γ → γ < 3 / 2 → ∀ (a : ℝ), 0 < a →
      ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ < δ₀ →
        ∃ κ₀ : ℝ, 0 < κ₀ ∧ ∀ κ : ℝ, 0 < κ → κ ≤ κ₀ →
          ∃ b A K : ℝ, 0 < b ∧ 0 < A ∧ 0 < K ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
            let X := F γ N
            let P := X ^ (6 * δ)
            let E := calE γ κ N
            ∀ r : ℕ, 1 ≤ r → (r : ℝ) ≤ P → SelectedRealZero a P r →
              ∀ j : ℤ, (j = 0 ∨ j = 1) → ∀ n ∈ window γ N,
                let m := nu γ n + j
                Even m → (m : ℝ) ≤ X → 1 < Int.gcd m r →
                (¬ ∃ p : ℕ, p.Prime ∧ p ∣ r ∧ 3 < p ∧ ¬ (p : ℤ) ∣ m) →
                (r : ℝ) ≤ E ^ (1 / 7 : ℝ) →
                ∀ (_ : NeZero r) (χ : DirichletCharacter ℂ r) (β : ℝ),
                  χ.IsPrimitive → χ ^ 2 = 1 → χ ≠ 1 → 0 < β →
                  1 - a / Real.log P ≤ β → β < 1 → χ.LFunction β = 0 →
                  twistedSing χ m = -singSeries m → (1 - β) * Real.log m < Real.log 2 →
                  b * X * (1 - β) ≤ (R1 P X m).re + A * X * divisorError r P m +
                    K * X * E ^ (-(1 / 9 : ℝ))) :
    type_of% @leaf_empty_product_relative_window := by
  intro γ hγ₁ hγ₂ a ha
  obtain ⟨δc, hδc, hcancel⟩ := hCancel γ hγ₁ hγ₂ a ha
  obtain ⟨δg, hδg, hgood⟩ := major_lower_of_signed_half a ha
  refine ⟨min δc δg, lt_min hδc hδg, fun δ hδ δ_lt => ?_⟩
  obtain ⟨hc, hg⟩ := lt_min_iff.mp δ_lt
  obtain ⟨κ₀, hκ₀, hcancel⟩ := hcancel δ hδ hc
  obtain ⟨c, Ag, X₀, hc, hAg, hgood⟩ := hgood δ hδ hg
  refine ⟨κ₀, hκ₀, fun κ hκ hk => ?_⟩
  obtain ⟨b, Ac, K, hb, hAc, hK, Nc, hcancel⟩ := hcancel κ hκ hk
  have hF : Tendsto (fun N : ℕ => F γ N) atTop atTop :=
    Real.tendsto_exp_atTop.comp ((tendsto_rpow_atTop (by linarith : 0 < γ)).comp
      (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop))
  obtain ⟨Ng, hNg⟩ := eventually_atTop.mp (hF.eventually_ge_atTop (max X₀ 2))
  refine ⟨min b c, max Ac Ag, K, lt_min hb hc, lt_max_of_lt_left hAc, hK, max Nc Ng, ?_⟩
  intro N hN X P E r hr hrP hsel j hj n hn m hev hmu hgcd hempty hsmall
    hrz χ β hp hs hne hβ hlo hhi hz
  let : NeZero r := hrz
  obtain ⟨hNc, hNg'⟩ := max_le_iff.mp hN
  obtain ⟨hX₀, hX₂⟩ := max_le_iff.mp (hNg N hNg')
  change 2 ≤ X at hX₂
  have hX : 0 < X := by linarith
  have hD := Decomp527a.divisorError_nonneg r P m (Real.rpow_nonneg hX.le _)
  have hβgap : 0 ≤ 1 - β := sub_nonneg.mpr hhi.le
  have liftD {A : ℝ} (hle : A ≤ max Ac Ag) :
      A * X * divisorError r P m ≤ max Ac Ag * X * divisorError r P m :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hle hX.le) hD
  have liftb {v : ℝ} (hle : min b c ≤ v) :
      min b c * X * (1 - β) ≤ v * X * (1 - β) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hle hX.le) hβgap
  by_cases hbad : twistedSing χ m = -singSeries m ∧ (1 - β) * Real.log m < Real.log 2
  · have hbound := hcancel N hNc r hr hrP hsel j hj n hn hev hmu hgcd hempty hsmall hrz
      χ β hp hs hne hβ hlo hhi hz hbad.1 hbad.2
    exact (liftb (min_le_left b c)).trans (hbound.trans
      (add_le_add (add_le_add le_rfl (liftD (le_max_left Ac Ag))) le_rfl))
  · have hfloor := (Finset.mem_filter.mp hn).2.1
    have hmlo : X / 2 < (m : ℝ) := by
      change F γ N / 2 < ((nu γ n + j : ℤ) : ℝ)
      rcases hj with rfl | rfl
      · simpa only [add_zero] using hfloor
      · push_cast
        linarith
    have hm0 : 0 < m := by exact_mod_cast (show (0 : ℝ) < m by linarith)
    push Not at hbad
    have hhalf : -((m : ℝ) * singSeries m / 2) ≤ DQDisplay21P0082.Itilde β P m * twistedSing χ m := by
      by_cases hcancel : twistedSing χ m = -singSeries m
      · exact signed_half_of_nonnegative_or_gap r χ β P m hβ hhi.le (by omega) hev hempty
          (Or.inr (hbad hcancel))
      · exact empty_product_signed_half_of_ne χ m hm0 hev β P hhi.le hempty hcancel
    have hbound := hgood X hX₀ (by linarith) r hr hrP hsel hrz χ β hp hs hne hβ hlo hhi hz
      m hmlo hmu hev hgcd hhalf
    have hgap : c * X * (1 - β) ≤ c * X := by
      simpa using mul_le_mul_of_nonneg_left (show 1 - β ≤ 1 by linarith)
        (mul_nonneg hc.le hX.le)
    have hE : 0 < E := Real.exp_pos _
    have hrest : 0 ≤ K * X * E ^ (-(1 / 9 : ℝ)) := by positivity
    linarith only [liftb (min_le_right b c), hgap, hbound, liftD (le_max_right Ac Ag), hrest]

/-- LEAF. Class MEDIUM. Brüdern and Perelli 1998, page 358 Lemma 3 and
page 364 case ii d. CONDITIONAL ON Gallagher 1970, page 336 display 27.
Use the relative mean on the small theta range of Montgomery and Vaughan
1975, page 366 display 7.1 tilde. The density and ineffective zero gap
come from the existing proofs. -/
theorem leaf_empty_product_relative_window_of_gallagher27
    (hRepulsion : type_of% @ShortSumsExceptional1129.leaf_deuring_heilbronn_gallagher27_1129) :
    type_of% @leaf_empty_product_relative_window :=
  relative_window_of_small_mv71
    (LeanLab.ExceptionalSet.MV71SmallTheta.mv_71_tilde_small
      (ShortSumsExceptional1129.prime_product_mv_short_sums_of_leaves1129 hRepulsion
        GallagherWidth1129.zero_sum_width_gallagher30_1129
        ShortSumsEffective1129.siegel_gallagher28_proved1129))

/-- LEAF. Class EASY. Knapowski 1962, page 176, last display, citing Prachar
page 362. The uniform character divisor-weight estimate supplies the exact
input for the real nonprincipal character. -/
theorem leaf_d72_prachar362_1129_proved :
    type_of% @SplitKnapowskiDisplay72_1129.leaf_d72_prachar362_1129 := by
  refine ⟨30, Real.eulerMascheroniConstant, by norm_num, ?_⟩
  intro r hr χ hχ _ x hx
  letI : NeZero r := hr
  exact LeanLab.ExceptionalSet.Prachar362.uniform_character_divisor_weight χ hχ x hx

/-- LEAF. Class MEDIUM. Brüdern and Perelli 1998, page 364 case ii d.
CONDITIONAL ON the prime power estimate from Knapowski 1962,
pages 171 to 175, displays 2.5 and 3.6 through 6.3.
The selection on page 170 and the argument on pages 176 to 177 use
the existing contour calculation and the proved divisor sum. -/
theorem leaf_empty_product_relative_window_of_knapowski_sections
    (hPrimePowers : type_of% @KnapowskiTuran1129.leaf_knapowski_sections3to6_1129) :
    type_of% @leaf_empty_product_relative_window :=
  leaf_empty_product_relative_window_of_gallagher27
    (DeuringHeilbronnSplit1129.deuring_heilbronn_of_knapowski1129
      (PrincipalZeroFree1129.knapowski_single_modulus_of_two1129
        (KnapowskiTuran1129.knapowski_display64_of_lemma_i_and_sections1129
          KnapowskiLemmaI1129.knapowski_lemma_i1129 hPrimePowers)
        (KnapowskiSec7Small1129.knapowski_sections7to8_of_one1129
          (SplitKnapowskiDisplay72_1129.knapowski_display72_to_21_of_five1129
            SplitKnapowskiDisplay72_1129.leaf_d72_count_1129 leaf_d72_prachar362_1129_proved
            SplitKnapowskiDisplay72_1129.leaf_d72_mellin_1129
            SplitKnapowskiDisplay72_1129.leaf_d72_contour_shift_1129
            SplitKnapowskiDisplay72_1129.leaf_d72_shifted_bound_1129))))

/-- LEAF. Class MEDIUM. Brüdern and Perelli 1998, page 364 case ii d.
CONDITIONAL ON three estimates in Knapowski 1962, pages 172 to 175.
They are the contour identity, the far zero bound and the near zero count.
Display 3.6 and the Turán bound have checked proofs. -/
theorem leaf_empty_product_relative_window_of_knapowski_remaining
    (hContour : type_of% @KnapowskiSec36Split1129.leaf_knapowski_display41_42_1129)
    (hFar : type_of% @KnapowskiSec36Split1129.leaf_knapowski_display51_far_1129)
    (hNear : type_of% @KnapowskiSec36Split1129.leaf_knapowski_lemma_iii_near_1129) :
    type_of% @leaf_empty_product_relative_window :=
  leaf_empty_product_relative_window_of_knapowski_sections
    (KnapowskiSec36Split1129.knapowski_sections3to6_of_split1129
      PrincipalZeroFree1129.principal_zero_free1129 KnapowskiTuran1129.leaf_turan_second_main1129
      KnapowskiDisplay36.knapowski_display36_proved hContour hFar hNear)

/-- LEAF. Class EASY. Brüdern and Perelli 1998, page 364 case ii d.
CONDITIONAL ON the residue calculation and far-zero estimate from
Knapowski 1962, pages 172 to 175. The weighted near-zero count is proved. -/
theorem leaf_empty_product_relative_window_of_knapowski_contour_far
    (hContour : type_of% @KnapowskiSec36Split1129.leaf_knapowski_display41_42_1129)
    (hFar : type_of% @KnapowskiSec36Split1129.leaf_knapowski_display51_far_1129) :
    type_of% @leaf_empty_product_relative_window :=
  leaf_empty_product_relative_window_of_knapowski_remaining hContour hFar
    KnapowskiSquareCount.knapowski_near_zeros_proved

end LeanLab.ExceptionalSet.UpJ200.Decomp559b
