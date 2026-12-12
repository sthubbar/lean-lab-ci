import LeanLab.ExceptionalSet.UpJ200.Decomp371a
import LeanLab.ExceptionalSet.UpJ200.Decomp505a
import LeanLab.ExceptionalSet.MajorSupplyJ200
import LeanLab.ExceptionalSet.KaracubaThm1Clean1122
import LeanLab.ExceptionalSet.KarLemma2Split
import LeanLab.ExceptionalSet.SPLIT_leaf_karLemma1_mvt
import LeanLab.ExceptionalSet.Integrate1122
import LeanLab.ExceptionalSet.DecompF2975
import LeanLab.ExceptionalSet.CoprimeSelected750
import LeanLab.ExceptionalSet.DecompF1256
import LeanLab.ExceptionalSet.SPLIT_Decomp559b_leaf_near_zero_selected
import LeanLab.ExceptionalSet.Prep1122MainWire
import LeanLab.ExceptionalSet.AbsentMajorLower754
import LeanLab.ExceptionalSet.ConductorLog779
import LeanLab.ExceptionalSet.DivisorErrorSupply722
import LeanLab.ExceptionalSet.Lemma7CasesSmallTheta

/-!
Brüdern and Perelli, Goldbach numbers in sparse sequences, pages 362 to 365.
Lemma 7 uses the values of F. The major coefficient estimate uses their floors.
AI wrote the Lean code. Goldbach is open.
-/

namespace LeanLab.ExceptionalSet.Task809

open Finset
open BrudernPerelli1998 U1539

/-- LEAF. Class EASY. P0082 page 362, Lemma 7, and page 365, Lemma 8.
For N at least 16 there is at most one index in any finite set with F above
the lower endpoint but its floor at or below that endpoint. -/
theorem leaf_lower_endpoint (γ : ℝ) (hγ : 1 < γ) (N : ℕ) (hN : 16 ≤ N) (s : Finset ℕ) :
    (s.filter fun (n : ℕ) => F γ N / 2 < F γ n ∧ (nu γ n : ℝ) ≤ F γ N / 2).card ≤ 1 := by
  have hγpos : 0 < γ := by linarith
  have hhalf : F γ 8 ≤ F γ N / 2 := by
    have hratio := UpJ200.Decomp371a.F_ratio_mono γ 8 16 hγ (by norm_num) (by norm_num)
    have hmono := F_mono hγpos (a := 16) (by decide) hN
    norm_num at hmono
    linarith
  have hlarge (n : ℕ) (hn : F γ N / 2 < F γ n) : 8 ≤ n := by
    by_contra! hsmall
    have hn8 : F γ n ≤ F γ 8 := by
      cases n with
      | zero =>
        simpa [F, Real.zero_rpow hγpos.ne'] using
          (Real.one_le_exp (Real.rpow_nonneg (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 8)) γ))
      | succ m => exact F_mono hγpos (by omega) (by omega : m + 1 ≤ 8)
    linarith
  have hnotlt (a b : ℕ) (ha : F γ N / 2 < F γ a) (hb : (nu γ b : ℝ) ≤ F γ N / 2)
      (hab : a < b) : False := by
    have ha8 : (8 : ℝ) ≤ a := by exact_mod_cast hlarge a ha
    have hab' : (a : ℝ) + 1 ≤ b := by exact_mod_cast (show a + 1 ≤ b by omega)
    have hg := UpJ200.Decomp371a.F_growth γ a b hγ ha8 (by linarith)
    have hf : F γ b < (nu γ b : ℝ) + 1 := Int.lt_floor_add_one _
    nlinarith [mul_le_mul_of_nonneg_left (by linarith : 1 ≤ (b : ℝ) - a) hγpos.le]
  apply Finset.card_le_one.mpr
  intro a ha b hb
  obtain ⟨ha₁, ha₂⟩ := (mem_filter.mp ha).2
  obtain ⟨hb₁, hb₂⟩ := (mem_filter.mp hb).2
  exact le_antisymm (le_of_not_gt (hnotlt b a hb₁ ha₂)) (le_of_not_gt (hnotlt a b ha₁ hb₂))

/-- LEAF. Class EASY. P0082 page 362, Lemma 7.
Replacing the floor window by the value window increases any count by at most one. -/
theorem leaf_value_count (γ : ℝ) (hγ : 1 < γ) (N : ℕ) (hN : 16 ≤ N) (s : Finset ℕ) :
    (s.filter fun (n : ℕ) => F γ N / 2 < F γ n ∧ F γ n ≤ F γ N).card ≤
      (s.filter fun (n : ℕ) => F γ N / 2 < nu γ n ∧ (nu γ n : ℝ) ≤ F γ N).card + 1 := by
  let floors := s.filter fun (n : ℕ) => F γ N / 2 < nu γ n ∧ (nu γ n : ℝ) ≤ F γ N
  let edge := s.filter fun (n : ℕ) => F γ N / 2 < F γ n ∧ (nu γ n : ℝ) ≤ F γ N / 2
  have hsub : (s.filter fun (n : ℕ) => F γ N / 2 < F γ n ∧ F γ n ≤ F γ N) ⊆ floors ∪ edge := by
    intro n hn
    obtain ⟨hs, hlo, hhi⟩ := mem_filter.mp hn
    rcases lt_or_ge (F γ N / 2) (nu γ n : ℝ) with h | h
    · exact mem_union_left _ (mem_filter.mpr ⟨hs, h, (Int.floor_le _).trans hhi⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨hs, hlo, h⟩)
  exact (card_le_card hsub).trans <| (card_union_le floors edge).trans <|
    Nat.add_le_add_left (leaf_lower_endpoint γ hγ N hN s) _

/-- P0082 pages 362 and 365. The endpoint loss is attained at N = 31.
Choose the exponent for which F of 31 is 32. The value at 16 lies strictly
between 16 and 17, so its floor lies exactly at the excluded endpoint. -/
theorem lower_endpoint_attained :
    ∃ γ : ℝ, 1 < γ ∧ γ < 3 / 2 ∧ F γ 31 = 32 ∧
      F γ 31 / 2 < F γ 16 ∧ F γ 16 ≤ F γ 31 ∧ (nu γ 16 : ℝ) = F γ 31 / 2 := by
  have h16 : Real.log 16 = 4 * Real.log 2 := by
    rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]
    norm_num
  have h32 : Real.log 32 = 5 * Real.log 2 := by
    rw [show (32 : ℝ) = 2 ^ 5 by norm_num, Real.log_pow]
    norm_num
  have hL : Real.log 16 < Real.log 31 := Real.log_lt_log (by norm_num) (by norm_num)
  have hL16 : 25 / 16 < Real.log 16 := by linarith [Real.log_two_gt_d9]
  have hsqrt : 5 / 4 < Real.sqrt (Real.log 31) :=
    Real.lt_sqrt_of_sq_lt (by linarith)
  have hhi : (32 : ℝ) < F (3 / 2) 31 := by
    rw [F, ← Real.exp_log (by norm_num : (0 : ℝ) < 32), Real.exp_lt_exp]
    rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num,
      Real.rpow_add (by linarith : 0 < Real.log 31), Real.rpow_one, ← Real.sqrt_eq_rpow]
    calc Real.log 32 = Real.log 16 * (5 / 4) := by rw [h16, h32]; ring
      _ < Real.log 31 * Real.sqrt (Real.log 31) := by gcongr
  have hlo : F 1 31 < 32 := by norm_num [F, Real.exp_log]
  have hcont : Continuous (fun γ : ℝ => F γ 31) :=
    Real.continuous_exp.comp (Real.continuous_const_rpow (by linarith : Real.log 31 ≠ 0))
  obtain ⟨γ, hγ, he⟩ := intermediate_value_Ioo (a := (1 : ℝ)) (b := 3 / 2)
    (by norm_num) hcont.continuousOn (show (32 : ℝ) ∈ Set.Ioo (F 1 31) (F (3/2) 31) from ⟨hlo, hhi⟩)
  change F γ 31 = 32 at he
  have hbig : (16 : ℝ) < F γ 16 := by
    rw [F, ← Real.exp_log (by norm_num : (0 : ℝ) < 16)]
    simp only [Real.log_exp, Real.exp_lt_exp]
    simpa only [Real.rpow_one] using
      Real.rpow_lt_rpow_of_exponent_lt (by linarith : 1 < Real.log 16) hγ.1
  have hr := UpJ200.Decomp371a.F_ratio_mono γ 16 31 hγ.1 (by norm_num) (by norm_num)
  rw [he] at hr
  have hsmall : F γ 16 < 17 := by linarith
  have hf : nu γ 16 = 16 := Int.floor_eq_iff.mpr ⟨by norm_num; linarith, by norm_num; linarith⟩
  refine ⟨γ, hγ.1, hγ.2, he, ?_, ?_, ?_⟩ <;> rw [he]
  · linarith
  · linarith
  · rw [hf]; norm_num

/-- LEAF. Class EASY. P0082 page 362, Lemma 7.
A lower bound on the sum of the two adjacent coefficients in the floor window
implies the printed bound in the value window. -/
theorem lemma7_of_floor_count
    (hcoeff : type_of% @UpJ200.Decomp505a.coefficient_lower_assembly) : Lemma7 := by
  classical
  intro γ hγ hγ'
  obtain ⟨δ₀, hδ₀, hδ⟩ := hcoeff γ hγ hγ'
  refine ⟨δ₀, hδ₀, fun δ hδpos hδsmall => ?_⟩
  obtain ⟨κ₀, hκ₀, hκ⟩ := hδ δ hδpos hδsmall
  let κ := min κ₀ 1
  have hκpos : 0 < κ := lt_min hκ₀ one_pos
  obtain ⟨c, B, hc, _, N₀, hB⟩ := hκ κ hκpos (min_le_left _ _)
  refine ⟨κ, c, B + 1, hκpos, hc, max N₀ 16, fun N hN => ?_⟩
  have hN₀ := (le_max_left N₀ 16).trans hN
  have hN16 := (le_max_right N₀ 16).trans hN
  let bad (n : ℕ) : Prop :=
    (R1 (F γ N ^ (6 * δ)) (F γ N) (nu γ n) +
      R1 (F γ N ^ (6 * δ)) (F γ N) (nu γ n + 1)).re <
        c * F γ N * calE γ κ N ^ (-(1 / 10 : ℝ))
  let s := (range (2 * N + 1)).filter bad
  have hcount := leaf_value_count γ hγ N hN16 s
  have hfloor : ((s.filter fun (n : ℕ) =>
      F γ N / 2 < nu γ n ∧ (nu γ n : ℝ) ≤ F γ N).card : ℝ) ≤
      B * N * calE γ κ N ^ (-(1 / 12 : ℝ)) := by
    simpa only [s, bad, UpJ200.DecompJ200.window, filter_filter, and_assoc, and_left_comm, and_comm]
      using hB N hN₀
  have hscale := UpJ200.Decomp527a.one_le_count_scale γ κ hγ hκpos.le (min_le_right _ _) N (by omega)
  have he := (Nat.cast_le (α := ℝ)).mpr hcount
  push_cast at he
  have hval := he.trans (add_le_add hfloor hscale)
  convert hval using 1
  · simp only [s, bad, filter_filter, and_assoc, and_left_comm, and_comm]
  · ring

/-- LEAF. Class EASY. P0082 page 357 display 8 and page 365 Lemma 8.
The weighted major arc integral is real at every real frequency,
including the fractional boundary excluded in display 23. -/
theorem major_integral_im_zero (P X Δ v : ℝ) (hΔ : 0 < Δ) (hΔ' : Δ < 1) :
    (∫ α in majorArcs P X,
      Sp P X α ^ 2 * (Kfun Δ α : ℂ) * eC (-(α * v))).im = 0 := by
  rw [MajorSupplyJ200.major_integral_formula P X Δ v hΔ hΔ']
  simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_im, zero_mul,
    UpJ200.Decomp559b.R1_im_eq_zero656, mul_zero, add_zero]

/-- P0082 pages 370 and 371, Lemma 10. Karacuba 1971 page 243 Lemma 1
and pages 243 and 244 Lemma 2 supply the derivative estimate. -/
theorem lemma10_via_mean_and_weyl : Lemma10 :=
  U1539.KaracubaSplit.lemma10_of_vinogradov
    U1539.KaracubaSplit.leaf_karLemma1_mvt_split
    (U1539.KaracubaSplit.karLemma2_of_leaves U1539.KaracubaSplit.leaf_karLemma1_mvt_split)

/-- P0082 pages 362 to 365. The last character case on page 364 after
display 22 suffices for the complete statements of Lemmas 7 and 8. -/
theorem lemmas7_and8_of_last_case
    (hNear : type_of% @UpJ200.Decomp559b.leaf_near_zero_selected) : Lemma7 ∧ Lemma8 := by
  have h₂ := U1539.theorem2_of_all_leaves lemma10_via_mean_and_weyl
  have h4 := DQLemma4.lemma4_of_theorem2 h₂
  have hPoint := Integrate1122.pointwise_lower_of_leaves
    UpJ200.Decomp559b.leaf_absent_selected_F2975
    UpJ200.PrimeProduct750.leaf_coprime_selected_task750
    UpJ200.Decomp559b.leaf_prime_product_selected_F1256
    hNear
  have hCoeff := Prep1122MainWire.coefficient_lower_of_inputs
    (Integrate1122.adjacent_count_of_leaves h4 hPoint)
    (Prep1122MainWire.odd_moment_of_inputs h4 (Task767.lemma9_of_theorem2 h₂)
      lemma10_via_mean_and_weyl)
  refine ⟨lemma7_of_floor_count hCoeff, ?_⟩
  intro γ hγ hγ'
  obtain ⟨δ₀, hδ₀, hδ⟩ := Prep1122MainWire.major_bound_of_inputs hCoeff h4 γ hγ hγ'
  refine ⟨δ₀, hδ₀, fun δ hd hd₀ => ?_⟩
  obtain ⟨κ, hκ, hcap⟩ := hδ δ hd hd₀
  obtain ⟨c, B, hc, _, N₀, hbound⟩ := hcap κ hκ le_rfl
  refine ⟨κ, c, B, hκ, hc, N₀, fun N hN => ?_⟩
  simpa [DecompJ200.Eγ_major_block, DecompJ200.window, DecompJ200.majorInt,
    filter_filter, and_assoc] using hbound N hN

/-- P0082 pages 362 to 365, Lemmas 7 and 8. CONDITIONAL ON the signed
coefficient estimate in case ii d on page 364 after display 22. -/
theorem lemmas7_and8_of_relative_window
    (hRelative : type_of% @UpJ200.Decomp559b.leaf_empty_product_relative_window) :
    Lemma7 ∧ Lemma8 :=
  lemmas7_and8_of_last_case (UpJ200.Decomp559b.near_zero_selected_of_relative_window hRelative)

/-- LEAF. Class EASY. P0082 pages 370 and 371, Lemma 10.
For a class K phase with a selected derivative of order at least two,
the uniform estimate holds from N equal to one with its saving at most one. -/
theorem leaf_high_order_large (θ Θ Θ₀ δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hΘ0 : 0 < Θ) (hΘθ : Θ < θ) (hθΘ₀ : θ < Θ₀) (hΘ₀1 : Θ₀ < 1) :
    ∃ B c N₀ : ℝ, 0 < B ∧ 0 < c ∧ c ≤ 1 ∧ 0 < N₀ ∧
      ∀ N : ℕ, N₀ ≤ (N : ℝ) → ∀ (f : ℝ → ℝ) (k : ℕ),
        KClass N θ Θ Θ₀ δ f k →
        (∃ s : ℕ, 2 ≤ s ∧ s ≤ k - 1 ∧
          ∀ x ∈ Set.Icc (N : ℝ) (2 * N),
            (N : ℝ) ^ (-(θ * s)) ≤ |iteratedDeriv s f x / s.factorial| ∧
            |iteratedDeriv s f x / s.factorial| ≤ (N : ℝ) ^ (-(Θ * s))) →
        ‖∑ n ∈ Finset.Ioc N (2 * N), eC (f n)‖ ≤
          B * (N : ℝ) ^ (1 - c / (k : ℝ) ^ 2) := by
  obtain ⟨B, c, hB, hc, hbound⟩ :=
    lemma10_via_mean_and_weyl θ Θ Θ₀ δ hδ0 hδ1 hΘ0 hΘθ hθΘ₀ hΘ₀1
  refine ⟨B, min c 1, 1, hB, lt_min hc one_pos, min_le_right _ _, one_pos, ?_⟩
  intro N hN f k hclass _
  have hN' : 1 ≤ N := by exact_mod_cast hN
  refine (hbound N hN' f k hclass).trans (mul_le_mul_of_nonneg_left ?_ hB.le)
  apply Real.rpow_le_rpow_of_exponent_le hN
  have hdiv := div_le_div_of_nonneg_right (min_le_left c 1) (sq_nonneg (k : ℝ))
  linarith

/-- P0082 page 354 Theorem 2 and page 359 Lemma 4.
The full Weyl bound gives both the exponential sum and the discrepancy. -/
theorem theorem2_and_lemma4 : Theorem2 ∧ Lemma4 := by
  have h₂ := U1539.theorem2_of_all_leaves lemma10_via_mean_and_weyl
  exact ⟨h₂, DQLemma4.lemma4_of_theorem2 h₂⟩

example : type_of% @U1539.theorem2 = type_of% theorem2_and_lemma4.1 := rfl
example : type_of% @U1539.lemma4 = type_of% theorem2_and_lemma4.2 := rfl
example : type_of% @U1539.lemma10 = type_of% @lemma10_via_mean_and_weyl := rfl

/-- P0082 page 359, Lemma 4. Choose the same admissible exponent κ for
Theorem 2 and for every discrepancy rate strictly between zero and κ. -/
theorem theorem2_with_all_discrepancy_rates (γ C : ℝ) (hγ : 1 < γ) (hγ' : γ < 3/2)
    (hC : 0 < C) (hC' : C < γ - 1) :
    ∃ κ A B : ℝ, 0 < κ ∧
      (∀ N : ℕ, 1 ≤ N → ∀ α : ℝ,
        F γ (2*N) ^ (-(1/2:ℝ)) ≤ |α| → |α| ≤ F γ N ^ C →
        ‖expSumF γ α N‖ ≤ A*N*Real.exp (-κ * Real.log N ^ (3-2*γ))) ∧
      (∀ t : ℝ, 0 < t → t < κ → ∀ N : ℕ, 1 ≤ N → ∀ α : ℝ,
        F γ N ^ (-(1/2:ℝ)) < |α| → |α| ≤ 1 → ∀ z₁ z₂ : ℝ,
        0 ≤ z₂ → z₂ < z₁ → z₁ ≤ 1 →
        |(((Ioc (N/2) N).filter fun n : ℕ => z₂ ≤ Int.fract (α * F γ n) ∧
          Int.fract (α * F γ n) < z₁).card : ℝ) - (z₁-z₂)*N/2| ≤
          B*N*Real.exp (-t * Real.log N ^ (3-2*γ))) := by
  obtain ⟨κ₂, A, hκ₂, hsum⟩ := theorem2_and_lemma4.1 γ hγ hγ' (1/2) C
    (by norm_num) (by norm_num) hC hC'
  obtain ⟨κ₄, B, hκ₄, hdisc⟩ := theorem2_and_lemma4.2 γ hγ hγ'
  have weaken (M u v : ℝ) (huv : u ≤ v) (N : ℕ) (hN : 1 ≤ N) :
      M*N*Real.exp (-v * Real.log N ^ (3-2*γ)) ≤
        |M| * N*Real.exp (-u * Real.log N ^ (3-2*γ)) := by
    have hl := Real.log_nonneg (show (1:ℝ) ≤ N by exact_mod_cast hN)
    apply mul_le_mul (mul_le_mul_of_nonneg_right (le_abs_self M) (Nat.cast_nonneg _))
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg huv) (Real.rpow_nonneg hl _)))
      (Real.exp_pos _).le (mul_nonneg (abs_nonneg _) (Nat.cast_nonneg _))
  refine ⟨min κ₂ κ₄, |A|, |B|, lt_min hκ₂ hκ₄, ?_, ?_⟩
  · intro N hN α hlo hhi
    exact (hsum N hN α hlo hhi).trans (weaken A _ _ (min_le_left _ _) N hN)
  · intro t _ ht N hN α hlo hhi z₁ z₂ hz₂ hz hz₁
    exact (hdisc N hN α hlo hhi z₁ z₂ hz₂ hz hz₁).trans
      (weaken B _ _ (ht.le.trans (min_le_right _ _)) N hN)

/-- P0082 page 370, Lemma 10. The sealed neighbourhood condition can
distinguish functions that agree everywhere on the printed closed interval.
Both restrictions in this example are the identity. -/
theorem kclass_depends_on_extension :
    ∃ g : ℝ → ℝ, Set.EqOn g id (Set.Icc 1 2) ∧ ContDiffOn ℝ 3 g (Set.Icc 1 2) ∧
      KClass 1 (1/2) (1/4) (3/4) (1/4) id 3 ∧
      ¬ KClass 1 (1/2) (1/4) (3/4) (1/4) g 3 := by
  let g (x : ℝ) := if x ≤ 2 then x else 0
  have heq : Set.EqOn g id (Set.Icc 1 2) := fun x hx => ite_eq_left hx.2
  refine ⟨g, heq, contDiffOn_id.congr heq, vacuity_KClass, ?_⟩
  rintro ⟨_, ⟨U, ho, hsub, hdiff⟩, _⟩
  have hU : (2:ℝ) ∈ U := hsub (by norm_num)
  have hc := hdiff.continuousOn.continuousAt (ho.mem_nhds hU)
  obtain ⟨d, hd, h⟩ := Metric.continuousAt_iff.mp hc 1 zero_lt_one
  have hpos : 2 < 2 + d/2 := by linarith
  have hdist : dist (2+d/2) 2 < d := by
    rw [Real.dist_eq, abs_of_nonneg (by linarith)]
    linarith
  have hbad := h hdist
  norm_num [g, hpos.not_ge, Real.dist_eq] at hbad


/-- P0082 pages 370 and 371, Lemma 10. Equality to a qualifying phase on
the closed interval suffices, with the same constants as the sealed bound. -/
theorem lemma10_of_interval_representative (θ Θ Θ₀ δ : ℝ) (hδ : 0 < δ) (hδ' : δ < 1)
    (hΘ : 0 < Θ) (hΘθ : Θ < θ) (hθ : θ < Θ₀) (hΘ₀ : Θ₀ < 1) :
    ∃ B c : ℝ, 0 < B ∧ 0 < c ∧ ∀ N : ℕ, 1 ≤ N → ∀ (f : ℝ → ℝ) (k : ℕ),
      (∃ g : ℝ → ℝ, KClass N θ Θ Θ₀ δ g k ∧ Set.EqOn f g (Set.Icc (N:ℝ) (2*N))) →
      ‖∑ n ∈ Finset.Ioc N (2*N), eC (f n)‖ ≤ B * (N:ℝ) ^ (1 - c / (k:ℝ)^2) := by
  obtain ⟨B, c, hB, hc, hb⟩ := lemma10_via_mean_and_weyl θ Θ Θ₀ δ hδ hδ' hΘ hΘθ hθ hΘ₀
  refine ⟨B, c, hB, hc, fun N hN f k ⟨g, hg, he⟩ => ?_⟩
  have hs : (∑ n ∈ Finset.Ioc N (2*N), eC (f n)) = ∑ n ∈ Finset.Ioc N (2*N), eC (g n) := by
    apply Finset.sum_congr rfl
    intro n hn
    obtain ⟨hlo, hhi⟩ := Finset.mem_Ioc.mp hn
    exact congrArg eC (he ⟨by exact_mod_cast hlo.le, by exact_mod_cast hhi⟩)
  rw [hs]
  exact hb N hN g k hg

/-- LEAF. Class MEDIUM. P0082 page 362, Lemma 6, and page 367 displays 29 and 30.
The parity moments on the open half interval imply the count on the closed
interval. A single endpoint costs at most one exceptional index. -/
theorem lemma6_of_parity_counts
    (hmom : type_of% @UpJ200.Decomp509a.parity_moment_from_shifted) : Lemma6 := by
  classical
  intro γ h1 h2
  obtain ⟨δ₀, hδ₀, hm⟩ := hmom γ h1 h2
  refine ⟨δ₀, hδ₀, fun δ hd hds => ?_⟩
  obtain ⟨κ₀, hκ₀, hm⟩ := hm δ hd hds
  let κ := min κ₀ 1
  have hκ : 0 < κ := lt_min hκ₀ one_pos
  obtain ⟨B, hB, N₀, hm⟩ := hm κ hκ (min_le_left _ _)
  refine ⟨κ, 2 * B + 1, hκ, max N₀ 8, fun N hN => ?_⟩
  obtain ⟨hN₀, h8⟩ := max_le_iff.mp hN
  let X := F γ N
  let E := calE γ κ N
  let s := Ioc (N / 2) N
  let f := fun n : ℕ => R1 (X ^ (6 * δ)) X (nuOdd γ n)
  have he := hm N hN₀ 0 (Or.inl rfl)
  have ho := hm N hN₀ 1 (Or.inr rfl)
  simp only [add_zero, sub_zero] at he
  simp only [even_add_one, sub_add_cancel] at ho
  have hs : (∑ n ∈ s, ‖f n‖ ^ 2) ≤ 2 * B * N * X ^ 2 * E ^ (-(1/3 : ℝ)) := by
    calc
      _ = (∑ n ∈ s.filter (fun n => Even (nu γ n)), ‖f n‖ ^ 2) +
          ∑ n ∈ s.filter (fun n => ¬ Even (nu γ n)), ‖f n‖ ^ 2 :=
        (sum_filter_add_sum_filter_not s (fun n => Even (nu γ n)) _).symm
      _ ≤ B * N * X ^ 2 * E ^ (-(1/3 : ℝ)) + B * N * X ^ 2 * E ^ (-(1/3 : ℝ)) := by
        apply add_le_add
        · convert he using 1
          apply sum_congr rfl
          intro n hn
          have hnO : ¬ Odd (nu γ n) := Int.not_odd_iff_even.mpr (mem_filter.mp hn).2
          simp [f, nuOdd, hnO, X]
        · convert ho using 1
          apply sum_congr (by ext n; simp [s, Int.not_even_iff_odd])
          intro n hn
          have hnO : Odd (nu γ n) := (mem_filter.mp hn).2
          simp [f, nuOdd, hnO, X]
      _ = _ := by ring
  have hX : 0 < X := Real.exp_pos _
  have hE : 0 < E := Real.exp_pos _
  let T := X * E ^ (-(1/8 : ℝ))
  have hT : 0 < T := mul_pos hX (Real.rpow_pos_of_pos hE _)
  let bad := s.filter fun n => T < ‖f n‖
  have hbad : (bad.card : ℝ) ≤ 2 * B * N * E ^ (-(1/12 : ℝ)) := by
    apply (mul_le_mul_iff_left₀ (sq_pos_of_pos hT)).mp
    refine (UpJ200.Decomp505a.norm_bad_count s f T _ hT hs).trans_eq ?_
    have hp : E ^ (-(1/3 : ℝ)) = E ^ (-(1/12 : ℝ)) * (E ^ (-(1/8 : ℝ))) ^ 2 := by
      rw [← Real.rpow_mul_natCast hE.le, ← Real.rpow_add hE]
      norm_num
    rw [hp]
    dsimp only [T]
    ring
  have hsub : ((Icc ((N + 1) / 2) N).filter (fun n => (2 * B + 1) * X * E ^ (-(1/8 : ℝ)) <
      ‖f n‖)) ⊆ insert (N / 2) bad := by
    intro n hn
    obtain ⟨hm, hn⟩ := mem_filter.mp hn
    obtain ⟨hl, hu⟩ := mem_Icc.mp hm
    by_cases heq : n = N / 2
    · exact mem_insert.mpr (Or.inl heq)
    · apply mem_insert_of_mem
      refine mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega, hu⟩, lt_of_le_of_lt ?_ hn⟩
      change X * _ ≤ (2 * B + 1) * X * _
      gcongr
      nlinarith
  have hc := (Nat.cast_le (α := ℝ)).mpr ((card_le_card hsub).trans (card_insert_le _ _))
  push_cast at hc
  have hone := UpJ200.Decomp527a.one_le_count_scale γ κ h1 hκ.le (min_le_right _ _) N h8
  change 1 ≤ (N : ℝ) * E ^ (-(1/12 : ℝ)) at hone
  exact hc.trans ((add_le_add hbad hone).trans_eq (by ring))

/-- P0082 page 362 Lemma 6 and page 367 displays 29 and 30.
The full Weyl and parity estimates give the printed closed interval bound. -/
theorem lemma6_via_parity_count : Lemma6 := by
  have h₂ := U1539.theorem2_of_all_leaves lemma10_via_mean_and_weyl
  exact lemma6_of_parity_counts (Prep1122MainWire.parity_moment_of_inputs
    (DQLemma4.lemma4_of_theorem2 h₂) (Task767.lemma9_of_theorem2 h₂) lemma10_via_mean_and_weyl)

/-- LEAF. Class MEDIUM. P0082 pages 362 and 365, Lemmas 7 and 8, display 23.
At any common real threshold, changing between the two exceptional counts
costs the fractional boundary and at most one extra lower endpoint. -/
theorem major_exception_count_comparison (γ δ κ T : ℝ) (hγ : 1 < γ)
    (N : ℕ) (hN : 16 ≤ N) (hκ : 0 < κ) :
    let X := F γ N
    let P := X ^ (6 * δ)
    let Δ := calE γ κ N ^ (-(1 / 8 : ℝ))
    let w := DecompJ200.window γ N
    let A := ((range (2 * N + 1)).filter fun n : ℕ => X / 2 < F γ n ∧ F γ n ≤ X ∧
      (R1 P X (nu γ n) + R1 P X (nu γ n + 1)).re < T).card
    let I := (w.filter fun n => (DecompJ200.majorInt γ δ κ N n).re < T).card
    let H := (w.filter fun (n : ℕ) => Int.fract (F γ n) < Δ ∨ 1 - Δ < Int.fract (F γ n)).card
    I ≤ A + H ∧ A ≤ I + H + 1 := by
  classical
  intro X P Δ w A I H
  let coeff (n : ℕ) := (R1 P X (nu γ n) + R1 P X (nu γ n + 1)).re
  let integ (n : ℕ) := (DecompJ200.majorInt γ δ κ N n).re
  let edge (n : ℕ) : Prop := Int.fract (F γ n) < Δ ∨ 1 - Δ < Int.fract (F γ n)
  let v := (range (2 * N + 1)).filter fun (n : ℕ) => X / 2 < F γ n ∧ F γ n ≤ X
  have hlog := Real.log_pos (show (1 : ℝ) < N by exact_mod_cast (by omega : 1 < N))
  have he : 1 < calE γ κ N := Real.one_lt_exp_iff.mpr (mul_pos hκ (Real.rpow_pos_of_pos hlog _))
  have hid (n : ℕ) (hn : ¬ edge n) : integ n = coeff n := by
    obtain ⟨hl, hr⟩ := not_or.mp hn
    exact congrArg Complex.re (DecompJ200.leaf_major_identity γ δ κ N n
      (Real.rpow_pos_of_pos (zero_lt_one.trans he) _)
      (Real.rpow_lt_one_of_one_lt_of_neg he (by norm_num)) (le_of_not_gt hl) (le_of_not_gt hr))
  have hwv : w ⊆ v := by
    intro n hn
    obtain ⟨hr, hl, _⟩ := mem_filter.mp hn
    have hh := UpJ200.Decomp371a.window_subset_Ioc γ hγ N hN hn
    obtain ⟨hlo, hhi⟩ := mem_Ioc.mp hh
    exact mem_filter.mpr ⟨hr, hl.trans_le (Int.floor_le _),
      F_mono (by linarith : 0 < γ) (by omega) hhi⟩
  have hA : A = (v.filter fun n => coeff n < T).card := by
    simp only [A, v, coeff, filter_filter, and_assoc]
  have hfw : (w.filter fun n => coeff n < T).card ≤ I + H := by
    apply le_trans _ (card_union_le (w.filter fun n => integ n < T) (w.filter edge))
    apply card_le_card
    intro n hn
    obtain ⟨hw, hb⟩ := mem_filter.mp hn
    by_cases he : edge n
    · exact mem_union_right _ (mem_filter.mpr ⟨hw, he⟩)
    · exact mem_union_left _ (mem_filter.mpr ⟨hw, (hid n he).trans_lt hb⟩)
  rw [hA]
  constructor
  · apply le_trans _ (card_union_le (v.filter fun n => coeff n < T) (w.filter edge))
    apply card_le_card
    intro n hn
    obtain ⟨hw, hb⟩ := mem_filter.mp hn
    by_cases he : edge n
    · exact mem_union_right _ (mem_filter.mpr ⟨hw, he⟩)
    · exact mem_union_left _ (mem_filter.mpr ⟨hwv hw, (hid n he).symm.trans_lt hb⟩)
  · have h := leaf_value_count γ hγ N hN ((range (2 * N + 1)).filter fun n => coeff n < T)
    have hh : (v.filter fun n => coeff n < T).card ≤ (w.filter fun n => coeff n < T).card + 1 := by
      simpa only [v, w, DecompJ200.window, X, filter_filter, and_comm, and_assoc, and_left_comm] using h
    exact hh.trans (Nat.add_le_add_right hfw 1)

/-- LEAF. Class EASY. P0082 pages 362 and 365, Lemmas 7 and 8.
The ratio of any positive power of the paper's exponential scale to any
fixed power of log P tends to infinity. -/
theorem exception_scale_ratio (γ δ κ u t : ℝ) (hγ : γ < 3 / 2)
    (hd : 0 < δ) (hk : 0 < κ) (hu : 0 < u) :
    Filter.Tendsto (fun N : ℕ => calE γ κ N ^ u / Real.log (F γ N ^ (6 * δ)) ^ t)
      Filter.atTop Filter.atTop := by
  let a := 3 - 2 * γ
  have ha : 0 < a := by dsimp [a]; linarith
  have hbase : 0 < 6 * δ := by positivity
  have hg : Filter.Tendsto (fun N : ℕ => Real.log (N : ℝ) ^ a) Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop ha).comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  have h := (tendsto_exp_mul_div_rpow_atTop (γ * t / a) (κ * u) (mul_pos hk hu)).comp hg
  apply (h.atTop_div_const (Real.rpow_pos_of_pos hbase t)).congr'
  filter_upwards [Filter.eventually_ge_atTop 2] with N hN
  have hL := Real.log_pos (show (1 : ℝ) < N by exact_mod_cast (by omega : 1 < N))
  change Real.exp (κ * u * Real.log (N : ℝ) ^ a) /
    (Real.log (N : ℝ) ^ a) ^ (γ * t / a) / (6 * δ) ^ t = _
  rw [← Real.rpow_mul hL.le, show a * (γ * t / a) = γ * t by field_simp,
    calE, ← Real.exp_mul, F, Real.log_rpow (Real.exp_pos _), Real.log_exp,
    Real.mul_rpow hbase.le (Real.rpow_nonneg hL.le _), ← Real.rpow_mul hL.le]
  dsimp only [a]
  ring

/-- P0082 page 362 case i and pages 364 and 365 display 23.
At scales with no exceptional real zero, a fixed lower bound c X holds.
The odd moment and the fractional boundary give the two exceptional counts. -/
theorem major_estimates_absent :
    ∃ c : ℝ, 0 < c ∧ ∀ γ : ℝ, 1 < γ → γ < 3 / 2 → ∀ a : ℝ, 0 < a → ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ < δ₀ →
      ∃ κ₀ : ℝ, 0 < κ₀ ∧ ∀ κ : ℝ, 0 < κ → κ ≤ κ₀ →
        ∃ K : ℝ, 0 < K ∧ ∀ᶠ N : ℕ in Filter.atTop,
          let X := F γ N
          let P := X ^ (6 * δ)
          let E := calE γ κ N
          UpJ200.DQLeafAbsentSelected.NoExceptionalReal a P →
            (((range (2 * N + 1)).filter fun n : ℕ => X / 2 < F γ n ∧ F γ n ≤ X ∧
              (R1 P X (nu γ n) + R1 P X (nu γ n + 1)).re < c * X).card : ℝ) ≤
                  K * N * E ^ (-(1/3 : ℝ)) + 2 ∧
            (((DecompJ200.window γ N).filter fun n => (DecompJ200.majorInt γ δ κ N n).re < c * X).card : ℝ) ≤
                  K * N * E ^ (-(1/8 : ℝ)) + 2 := by
  classical
  obtain ⟨C, hC, hmajor⟩ := UpJ200.Decomp559b.major_arc_lower_no_exceptional
  refine ⟨C/2, by positivity, fun γ hγ hγ' => ?_⟩
  have h9 := Task767.lemma9_of_theorem2 theorem2_and_lemma4.1
  obtain ⟨δm, hδm, hm⟩ := Prep1122MainWire.odd_moment_of_inputs
    theorem2_and_lemma4.2 h9 lemma10_via_mean_and_weyl γ hγ hγ'
  obtain ⟨κb, hκb, hb⟩ := Prep1122MainWire.full_boundary_of_lemma4
    theorem2_and_lemma4.2 γ (1/8) hγ hγ' (by norm_num)
  intro a ha
  obtain ⟨δe, hδe, he⟩ := hmajor a ha
  refine ⟨min δm δe, lt_min hδm hδe, fun δ hd hds => ?_⟩
  obtain ⟨κm, hκm, hm⟩ := hm δ hd (hds.trans_le (min_le_left _ _))
  obtain ⟨X₀, he⟩ := he δ hd (hds.trans_le (min_le_right _ _))
  refine ⟨min κm κb, lt_min hκm hκb, fun κ hk hks => ?_⟩
  obtain ⟨B, hB, Nm, hm⟩ := hm κ hk (hks.trans (min_le_left _ _))
  obtain ⟨D, hD, Nb, hb⟩ := hb κ hk (hks.trans (min_le_right _ _))
  let A := 4 * B / C ^ 2
  have hA : 0 < A := by dsimp [A]; positivity
  refine ⟨A + D, by positivity, ?_⟩
  have ht : Filter.Tendsto (fun N : ℕ => F γ N) Filter.atTop Filter.atTop :=
    Real.tendsto_exp_atTop.comp ((tendsto_rpow_atTop (by linarith : 0 < γ)).comp
      (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop))
  filter_upwards [Filter.eventually_ge_atTop Nm, Filter.eventually_ge_atTop Nb,
    Filter.eventually_ge_atTop 16, ht.eventually_ge_atTop (max 2 X₀)] with N hNm hNb h16 hXbig
  intro X P E hfree
  obtain ⟨hX2, hX₀⟩ := max_le_iff.mp hXbig
  change 2 ≤ X at hX2
  have hX : 0 < X := by linarith
  have hlog := Real.log_pos (show (1 : ℝ) < N by exact_mod_cast (by omega : 1 < N))
  have hE : 1 < E := Real.one_lt_exp_iff.mpr (mul_pos hk (Real.rpow_pos_of_pos hlog _))
  let w := DecompJ200.window γ N
  let f (n : ℕ) := R1 P X (UpJ200.Decomp505a.evenIndex γ n)
  let g (n : ℕ) := R1 P X (nuOdd γ n)
  let T := C/2 * X
  let bad (n : ℕ) := (R1 P X (nu γ n) + R1 P X (nu γ n + 1)).re < T
  have heven : (w.filter fun n => (f n).re < 2 * T).card ≤ 1 := by
    apply card_le_one.mpr
    suffices hall : ∀ n ∈ w.filter (fun n => (f n).re < 2 * T), n = N by
      intro i hi j hj; exact (hall i hi).trans (hall j hj).symm
    intro n hn
    obtain ⟨hw, hbad⟩ := mem_filter.mp hn
    by_contra hne
    have hnlt := lt_of_le_of_ne (UpJ200.Decomp371a.window_upper γ hγ N (by omega) n hw) hne
    let m := UpJ200.Decomp505a.evenIndex γ n
    have hm : Even m ∧ X / 2 < (m : ℝ) ∧ (m : ℝ) ≤ X := by
      have hl := (mem_filter.mp hw).2.1
      change X/2 < (nu γ n : ℝ) at hl
      by_cases hpar : Even (nu γ n)
      · simpa [m, UpJ200.Decomp505a.evenIndex, hpar] using
          (show Even (nu γ n) ∧ X/2 < (nu γ n : ℝ) ∧ (nu γ n : ℝ) ≤ X from
            ⟨hpar, hl, (mem_filter.mp hw).2.2⟩)
      · simp only [m, UpJ200.Decomp505a.evenIndex, ite_eq_right_iff.mpr (fun h => (hpar h).elim)]
        refine ⟨Int.even_add_one.mpr hpar, ?_, ?_⟩
        · push_cast; linarith
        · exact_mod_cast UpJ200.Decomp527a.adjacent_le_X γ hγ N n h16 hw hnlt 1 (by norm_num)
    have hmp : 0 < (m : ℝ) := by linarith [hm.2.1]
    have hmi : 0 < m := by exact_mod_cast hmp
    have hz : (m.toNat : ℤ) = m := Int.toNat_of_nonneg hmi.le
    have hcast : (m.toNat : ℝ) = (m : ℝ) := by exact_mod_cast hz
    have he' := he X hX₀ hfree m.toNat ((Int.even_coe_nat m.toNat).mp (hz.symm ▸ hm.1))
      (hcast.symm ▸ hm.2.1) (hcast.symm ▸ hm.2.2)
    have hnat : 0 < m.toNat := by omega
    have hphi : (0 : ℝ) < m.toNat.totient := by exact_mod_cast Nat.totient_pos.mpr hnat
    have hrat : 1 ≤ (m.toNat : ℝ) / m.toNat.totient := by
      rw [le_div_iff₀ hphi, one_mul]; exact_mod_cast Nat.totient_le _
    rw [hz] at he'
    have hl := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hrat hC.le) hX.le
    change (R1 P X m).re < 2 * (C/2 * X) at hbad
    change C * ((m.toNat : ℝ) / m.toNat.totient) * X ≤ (R1 P X m).re at he'
    linarith only [hbad, he', hl]
  have hT : 0 < T := by dsimp [T]; positivity
  have hodd : ((w.filter fun n => T < ‖g n‖).card : ℝ) ≤ A * N * E ^ (-(1/3 : ℝ)) := by
    apply (mul_le_mul_iff_left₀ (sq_pos_of_pos hT)).mp
    refine (UpJ200.Decomp505a.norm_bad_count w g T _ hT (hm N hNm)).trans_eq ?_
    dsimp only [A, T]
    field_simp; ring
  have hpair := (Nat.cast_le (α := ℝ)).mpr (UpJ200.Decomp505a.bad_pair_count w f g T)
  have hrewrite (n : ℕ) : f n + g n = R1 P X (nu γ n) + R1 P X (nu γ n + 1) :=
    UpJ200.Decomp505a.adjacent_sum (R1 P X) γ n
  simp_rw [hrewrite] at hpair
  push_cast at hpair
  have hfloor : ((w.filter bad).card : ℝ) ≤ A * N * E ^ (-(1/3 : ℝ)) + 1 := by
    exact hpair.trans ((add_le_add (by exact_mod_cast heven : ((w.filter fun n => (f n).re < 2 * T).card : ℝ) ≤ 1) hodd).trans_eq (add_comm _ _))
  let v := (range (2 * N + 1)).filter fun (n : ℕ) => X / 2 < F γ n ∧ F γ n ≤ X ∧ bad n
  have hv : (v.card : ℝ) ≤ A * N * E ^ (-(1/3 : ℝ)) + 2 := by
    have h := (Nat.cast_le (α := ℝ)).mpr (leaf_value_count γ hγ N h16 ((range (2 * N + 1)).filter bad))
    push_cast at h
    have hc : (v.card : ℝ) ≤ (w.filter bad).card + (1:ℝ) := by
      simpa only [v, w, DecompJ200.window, X, filter_filter, and_assoc, and_left_comm, and_comm] using h
    linarith only [hc, hfloor]
  let Δ := E ^ (-(1/8 : ℝ))
  let edge (n : ℕ) := Int.fract (F γ n) < Δ ∨ 1 - Δ < Int.fract (F γ n)
  have hbdy : ((w.filter edge).card : ℝ) ≤ D * N * Δ :=
    (Nat.cast_le.mpr (card_le_card (filter_subset_filter _ (UpJ200.Decomp371a.window_subset_Ioc γ hγ N h16)))).trans (hb N hNb)
  have hc := (Nat.cast_le (α := ℝ)).mpr (major_exception_count_comparison γ δ κ T hγ N h16 hk).1
  push_cast at hc
  change _ ≤ (v.card : ℝ) + (w.filter edge).card at hc
  have hsave : E ^ (-(1/3 : ℝ)) ≤ Δ :=
    Real.rpow_le_rpow_of_exponent_le hE.le (by norm_num : -(1/3:ℝ) ≤ -(1/8:ℝ))
  have hweak := mul_le_mul_of_nonneg_left hsave (show 0 ≤ A * N by positivity)
  have hDsave : 0 ≤ D * N * E ^ (-(1/3 : ℝ)) := by positivity
  exact ⟨hv.trans (by linarith only [hDsave]), hc.trans ((add_le_add hv hbdy).trans (by
    change A * N * E ^ (-(1/3 : ℝ)) + 2 + D * N * Δ ≤ (A+D) * N * Δ + 2
    linarith only [hweak]))⟩

/-- LEAF. Class MEDIUM. P0082 page 364 display 22.
On the floor window, all conductors up to P obey a common estimate.
Its first term retains the divisor count divided by the conductor. -/
theorem large_gcd_conductor_bound (γ : ℝ) (hγ : 1 < γ) (hγ' : γ < 3 / 2) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ < δ₀ →
      ∃ κ₀ : ℝ, 0 < κ₀ ∧ ∀ κ : ℝ, 0 < κ → κ ≤ κ₀ →
        ∃ K : ℝ, 0 < K ∧ ∀ᶠ N : ℕ in Filter.atTop,
          ∀ r : ℕ, 1 ≤ r → (r : ℝ) ≤ F γ N ^ (6 * δ) →
          ∀ j : ℤ, (j = 0 ∨ j = 1) →
            (((DecompJ200.window γ N).filter fun n =>
              (r : ℝ) / 24 ≤ (Int.gcd (nu γ n + j) r : ℝ)).card : ℝ) ≤
            K * N * ((r.divisors.card : ℝ) / r + calE γ κ N ^ (-(1/12 : ℝ))) := by
  obtain ⟨δ₀, hδ₀, hp⟩ := UpJ200.Decomp527a.progression_counts theorem2_and_lemma4.2 γ hγ hγ'
  refine ⟨δ₀, hδ₀, fun δ hd hds => ?_⟩
  obtain ⟨κ₀, hκ₀, hp⟩ := hp δ hd hds
  refine ⟨κ₀, hκ₀, fun κ hk hks => ?_⟩
  obtain ⟨C, hC, Np, hp⟩ := hp κ hk hks
  obtain ⟨Ng, hg⟩ := Supply465.logarithmic_error_absorbed γ δ κ hγ hγ' hd hk
  refine ⟨24*C, by positivity, ?_⟩
  filter_upwards [Filter.eventually_ge_atTop Np, Filter.eventually_ge_atTop Ng] with N hNp hNg
  intro r hr hrP j hj
  have hr0 : 0 < r := by omega
  have hrR : (0 : ℝ) < r := by exact_mod_cast hr0
  let E := calE γ κ N
  have hE : 0 < E := Real.exp_pos _
  have hcount := Supply465.large_gcd_of_progressions (DecompJ200.window γ N) (fun n => nu γ n + j)
    r hr0 C E N hE (fun d hd => hp N hNp d (Nat.pos_of_mem_divisors hd)
      ((by exact_mod_cast Nat.le_of_dvd hr0 (Nat.mem_divisors.mp hd).1 : (d : ℝ) ≤ r).trans hrP) j hj)
  have hlog : Real.log r ≤ 6 * δ * Real.log (F γ N) := (Real.log_le_log hrR hrP).trans_eq (Real.log_rpow (Real.exp_pos _) _)
  have hσ : ((∑ d ∈ r.divisors, (d : ℝ)) / r) / E ≤ E ^ (-(1/12 : ℝ)) := by
    apply le_trans _ (hg N hNg)
    apply div_le_div_of_nonneg_right _ hE.le
    exact (Supply465.divisor_sum_ratio r hr0).trans (by linarith)
  refine hcount.trans ?_
  calc
    _ = 24*C*N * ((r.divisors.card : ℝ)/r + ((∑ d ∈ r.divisors, (d:ℝ))/r)/E) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (add_le_add le_rfl hσ) (by positivity)

/-- LEAF. Class EASY. P0082 page 363 after display 20.
For a nontrivial selected conductor, its divisor count divided by the
conductor is smaller than every fixed inverse power of log P. -/
theorem selected_divisor_ratio (a t : ℝ) (ha : 0 < a) (ht : 0 < t) :
    ∃ C : ℝ, 0 < C ∧ ∀ P : ℝ, 1 < P → ∀ r : ℕ, 1 < r →
      UpJ200.Decomp559b.SelectedRealZero a P r →
      (r.divisors.card:ℝ)/r ≤ C * Real.log P ^ (-t) := by
  obtain ⟨D, hD, hτ⟩ := UpJ200.Decomp559b.leaf_tau_le_rpow (1/2) (by norm_num)
  obtain ⟨B, hB, hβ⟩ := UpJ200.Decomp559b.real_zero_conductor_log_bound a (1/2) t ha (by norm_num) ht
  refine ⟨D*B, mul_pos hD hB, fun P hP r hr hsel => ?_⟩
  obtain ⟨hrz, χ, β, _, hs, hne, _, hl, hu, hz, _⟩ :=
    hsel.resolve_left (fun h => (by omega : r ≠ 1) h.1)
  let _ : NeZero r := hrz
  have hr' : (0:ℝ) < r := by exact_mod_cast (show 0 < r by omega)
  calc
    _ ≤ D * (r:ℝ) ^ (1/2:ℝ) / r := div_le_div_of_nonneg_right (hτ r) hr'.le
    _ = D * (r:ℝ) ^ (-(1/2:ℝ)) := by
      rw [show -(1/2:ℝ) = 1/2 - 1 by norm_num, Real.rpow_sub hr', Real.rpow_one]; ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left (hβ P hP r χ hne hs β hl hu.le hz) hD.le).trans_eq (by ring)

/-- LEAF. Class MEDIUM. P0082 pages 363 and 364, displays 20 and 22.
A nontrivial selected conductor has sparse large gcd indices at every
fixed logarithmic saving. Both shifts use the same constant. -/
theorem selected_gcd_log_saving (γ a t : ℝ) (hγ : 1 < γ) (hγ' : γ < 3/2)
    (ha : 0 < a) (ht : 0 < t) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ < δ₀ →
      ∃ K : ℝ, 0 < K ∧ ∀ᶠ N : ℕ in Filter.atTop,
        let P := F γ N ^ (6*δ)
        ∀ r : ℕ, 1 < r → (r:ℝ) ≤ P → UpJ200.Decomp559b.SelectedRealZero a P r →
        ∀ j : ℤ, (j = 0 ∨ j = 1) →
          (((DecompJ200.window γ N).filter fun n =>
            (r:ℝ)/24 ≤ (Int.gcd (nu γ n + j) r : ℝ)).card : ℝ) ≤
            K*N*Real.log P ^ (-t) := by
  obtain ⟨δ₀, hδ₀, hg⟩ := large_gcd_conductor_bound γ hγ hγ'
  obtain ⟨B, hB, hτ⟩ := selected_divisor_ratio a t ha ht
  refine ⟨δ₀, hδ₀, fun δ hd hds => ?_⟩
  obtain ⟨κ, hk, hg⟩ := hg δ hd hds
  obtain ⟨C, hC, hg⟩ := hg κ hk le_rfl
  refine ⟨C * (B+1), by positivity, ?_⟩
  filter_upwards [hg, Filter.eventually_ge_atTop 2,
    (exception_scale_ratio γ δ κ (1/12) t hγ' hd hk (by norm_num)).eventually_ge_atTop 1]
    with N hg hN hscale
  intro P r hr hrP hsel j hj
  have hlN := Real.log_pos (show (1:ℝ) < N by exact_mod_cast (by omega : 1 < N))
  have hX : 1 < F γ N := Real.one_lt_exp_iff.mpr (Real.rpow_pos_of_pos hlN _)
  have hP : 1 < P := Real.one_lt_rpow hX (by positivity)
  have hL := Real.log_pos hP
  have hE : 0 < calE γ κ N := Real.exp_pos _
  have hsave : calE γ κ N ^ (-(1/12 : ℝ)) ≤ Real.log P ^ (-t) := by
    rw [Real.rpow_neg hE.le, Real.rpow_neg hL.le]
    apply inv_anti₀ (Real.rpow_pos_of_pos hL _)
    simpa using (le_div_iff₀ (Real.rpow_pos_of_pos hL t)).mp hscale
  have hτr := hτ P hP r hr hsel
  exact (hg r (by omega) hrP j hj).trans
    ((mul_le_mul_of_nonneg_left (add_le_add hτr hsave) (show 0 ≤ C*N by positivity)).trans_eq (by ring))

/-- P0082 Lemma 7 on pages 362 to 364 and Lemma 8 on page 365.
CONDITIONAL ON P0082 Lemma 3 on page 358 with displays 12 to 15 on page 359,
for sufficiently small major arc exponents. -/
theorem lemmas7_and8_of_cited_lemma3 (h₃ : Lemma7CasesSmallTheta.BPLemma3SmallTheta) :
    Lemma7 ∧ Lemma8 :=
  lemmas7_and8_of_last_case (Lemma7CasesSmallTheta.leaf_near_zero_selected_of_small h₃)

/-- LEAF. Class MEDIUM. P0082 pages 362 and 367, Lemmas 6 and 7.
Two even coefficient counts and the odd square moment control the count
for the adjacent sum on the printed value window. -/
theorem adjacent_count_from_shifts (γ P c L M : ℝ) (hγ : 1 < γ) (hc : 0 < c)
    (N : ℕ) (hN : 16 ≤ N)
    (heven : ∀ j : ℤ, (j = 0 ∨ j = 1) →
      ((((DecompJ200.window γ N).filter fun n => Even (nu γ n + j) ∧ ((nu γ n+j:ℤ):ℝ) ≤ F γ N).filter
        fun n => (R1 P (F γ N) (nu γ n+j)).re < c * F γ N).card : ℝ) ≤ L)
    (hm : (∑ n ∈ DecompJ200.window γ N, ‖R1 P (F γ N) (nuOdd γ n)‖ ^ 2) ≤ M * F γ N ^ 2) :
    (((range (2*N+1)).filter fun n : ℕ => F γ N / 2 < F γ n ∧ F γ n ≤ F γ N ∧
      (R1 P (F γ N) (nu γ n) + R1 P (F γ N) (nu γ n+1)).re < c/2 * F γ N).card : ℝ) ≤
        2*L + 4*M/c^2 + 2 := by
  classical
  let X := F γ N
  let w := DecompJ200.window γ N
  let f (n : ℕ) := R1 P X (UpJ200.Decomp505a.evenIndex γ n)
  let g (n : ℕ) := R1 P X (nuOdd γ n)
  let T := c/2 * X
  let bad (j : ℤ) := (w.filter fun n => Even (nu γ n+j) ∧ ((nu γ n+j:ℤ):ℝ) ≤ X).filter
    fun n => (R1 P X (nu γ n+j)).re < c*X
  have hT : 0 < T := mul_pos (half_pos hc) (Real.exp_pos _)
  have hsub : w.filter (fun n => (f n).re < 2*T) ⊆ insert N (bad 0 ∪ bad 1) := by
    intro n hn
    obtain ⟨hw, hb⟩ := mem_filter.mp hn
    by_cases h : n = N
    · exact mem_insert.mpr (Or.inl h)
    · apply mem_insert_of_mem
      have hnlt := lt_of_le_of_ne (UpJ200.Decomp371a.window_upper γ hγ N (by omega) n hw) h
      have h2 : 2*T = c*X := by dsimp [T]; ring
      rw [h2] at hb
      by_cases hp : Even (nu γ n)
      · apply mem_union_left
        exact mem_filter.mpr ⟨mem_filter.mpr ⟨hw, by simpa using hp,
          by simpa using (mem_filter.mp hw).2.2⟩,
          by simpa [f, UpJ200.Decomp505a.evenIndex, hp] using hb⟩
      · apply mem_union_right
        exact mem_filter.mpr ⟨mem_filter.mpr ⟨hw, Int.even_add_one.mpr hp,
          by exact_mod_cast UpJ200.Decomp527a.adjacent_le_X γ hγ N n hN hw hnlt 1 (by norm_num)⟩,
          by simpa [f, UpJ200.Decomp505a.evenIndex, hp] using hb⟩
  have he := (Nat.cast_le (α := ℝ)).mpr ((card_le_card hsub).trans
    ((card_insert_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) 1)))
  push_cast at he
  have h0 : ((bad 0).card:ℝ) ≤ L := heven 0 (Or.inl rfl)
  have h1 : ((bad 1).card:ℝ) ≤ L := heven 1 (Or.inr rfl)
  have ho : ((w.filter fun n => T < ‖g n‖).card:ℝ) ≤ 4*M/c^2 := by
    apply (mul_le_mul_iff_left₀ (sq_pos_of_pos hT)).mp
    refine (UpJ200.Decomp505a.norm_bad_count w g T _ hT hm).trans_eq ?_
    dsimp only [T]
    field_simp; ring
  let low (n : ℕ) := (R1 P X (nu γ n) + R1 P X (nu γ n+1)).re < T
  have hp := (Nat.cast_le (α := ℝ)).mpr (UpJ200.Decomp505a.bad_pair_count w f g T)
  have hsum (n : ℕ) : f n + g n = R1 P X (nu γ n) + R1 P X (nu γ n+1) :=
    UpJ200.Decomp505a.adjacent_sum (R1 P X) γ n
  simp_rw [hsum] at hp
  push_cast at hp
  have hf : ((w.filter low).card : ℝ) ≤ 2*L + 4*M/c^2 + 1 :=
    hp.trans (by linarith only [he, h0, h1, ho])
  have hv := (Nat.cast_le (α := ℝ)).mpr (leaf_value_count γ hγ N hN ((range (2*N+1)).filter low))
  push_cast at hv
  have hh : (((range (2*N+1)).filter fun (n : ℕ) => X/2 < F γ n ∧ F γ n ≤ X ∧ low n).card:ℝ) ≤
      (w.filter low).card + (1:ℝ) := by
    simpa only [w, DecompJ200.window, X, filter_filter, and_assoc, and_comm, and_left_comm] using hv
  exact hh.trans (by linarith only [hf])

/-- P0082 pages 362 to 364, cases i and ii. The even coefficient has
a fixed lower bound outside the divisor error and the large gcd indices.
The count retains the selected conductor and both printed shifts. -/
theorem even_coefficient_conductor_bound (γ a : ℝ) (hγ : 1 < γ) (hγ' : γ < 3/2) (ha : 0 < a) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ < δ₀ →
      ∃ κ₀ : ℝ, 0 < κ₀ ∧ ∀ κ : ℝ, 0 < κ → κ ≤ κ₀ →
        ∃ c K : ℝ, 0 < c ∧ 0 < K ∧ ∀ᶠ N : ℕ in Filter.atTop,
          let X := F γ N
          let P := X ^ (6*δ)
          let E := calE γ κ N
          ∀ r : ℕ, 1 ≤ r → (r:ℝ) ≤ P → UpJ200.Decomp559b.SelectedRealZero a P r →
          ∀ j : ℤ, (j = 0 ∨ j = 1) →
            ((((DecompJ200.window γ N).filter fun n => Even (nu γ n + j) ∧ ((nu γ n + j : ℤ):ℝ) ≤ X).filter
              fun n => (R1 P X (nu γ n + j)).re < c * X).card : ℝ) ≤
            K * N * ((if r = 1 then 0 else (r.divisors.card:ℝ)/r) + E ^ (-(1/12:ℝ))) := by
  classical
  obtain ⟨δa, hδa, habs⟩ := UpJ200.Decomp559b.leaf_absent_selected_F2975 γ hγ hγ' a ha
  obtain ⟨δs, hδs, hsmall⟩ := UpJ200.PrimeProduct750.selected_small_gcd_major_lower_task750 a ha
  obtain ⟨δg, hδg, hgcd⟩ := large_gcd_conductor_bound γ hγ hγ'
  obtain ⟨δm, hδm, hm⟩ := UpJ200.Decomp527a.error_mean theorem2_and_lemma4.2 γ hγ hγ'
  refine ⟨min δa (min δs (min δg δm)), lt_min hδa (lt_min hδs (lt_min hδg hδm)), fun δ hd hds => ?_⟩
  obtain ⟨hda, hds, hdg, hdm⟩ := by simpa only [lt_min_iff] using hds
  obtain ⟨κa, hκa, habs⟩ := habs δ hd hda
  obtain ⟨cs, As, Xs, hcs, hAs, hsmall⟩ := hsmall δ hd hds
  obtain ⟨κg, hκg, hgcd⟩ := hgcd δ hd hdg
  obtain ⟨κm, hκm, hm⟩ := hm δ hd hdm
  refine ⟨min κa (min κg κm), lt_min hκa (lt_min hκg hκm), fun κ hk hks => ?_⟩
  obtain ⟨hka, hkg, hkm⟩ := by simpa only [le_min_iff] using hks
  obtain ⟨ca, Aa, hca, hAa, Na, habs⟩ := habs κ hk hka
  obtain ⟨G, hG, hgcd⟩ := hgcd κ hk hkg
  obtain ⟨M, hM, Nm, hm⟩ := hm κ hk hkm
  let c := min ca cs
  let A := max Aa As
  have hc : 0 < c := lt_min hca hcs
  have hA : 0 < A := lt_max_of_lt_left hAa
  refine ⟨c/2, G + 2*A*M/c, by positivity, by positivity, ?_⟩
  have ht : Filter.Tendsto (fun N : ℕ => F γ N) Filter.atTop Filter.atTop :=
    Real.tendsto_exp_atTop.comp ((tendsto_rpow_atTop (by linarith : 0 < γ)).comp
      (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop))
  filter_upwards [hgcd, Filter.eventually_ge_atTop Na, Filter.eventually_ge_atTop Nm,
    Filter.eventually_ge_atTop 2, ht.eventually_ge_atTop (max Xs 2)] with N hgcd hNa hNm hN hXs
  intro X P E r hr hrP hsel j hj
  let w := DecompJ200.window γ N
  let s := w.filter fun n => Even (nu γ n + j) ∧ ((nu γ n + j : ℤ):ℝ) ≤ X
  let g (n : ℕ) := UpJ200.Decomp527a.divisorError r P (nu γ n + j)
  let rare := if r = 1 then ∅ else w.filter fun n => (r:ℝ)/24 ≤ (Int.gcd (nu γ n + j) r : ℝ)
  let V := (if r = 1 then 0 else (r.divisors.card:ℝ)/r) + E ^ (-(1/12:ℝ))
  obtain ⟨hXs, hX2⟩ := max_le_iff.mp hXs
  change 2 ≤ X at hX2
  have hX : 0 < X := by linarith
  have hE : 1 ≤ E := Real.one_le_exp (mul_nonneg hk.le
    (Real.rpow_nonneg (Real.log_nonneg (by exact_mod_cast (show 1 ≤ N by omega))) _))
  have hV : E ^ (-(1/12:ℝ)) ≤ V := le_add_of_nonneg_left (by split_ifs <;> positivity)
  have hV0 : 0 ≤ V := (Real.rpow_nonneg (zero_le_one.trans hE) _).trans hV
  have hg (n : ℕ) : 0 ≤ g n := UpJ200.Decomp527a.divisorError_nonneg r P _ (Real.rpow_nonneg hX.le _)
  have hsum : ∑ n ∈ s, g n ≤ M * V * N := by
    calc
      _ ≤ ∑ n ∈ w, g n := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun n _ _ => hg n)
      _ ≤ M*N*E ^ (-(1/2:ℝ)) := hm N hNm r hr hrP j hj
      _ ≤ M*N*V := mul_le_mul_of_nonneg_left
        ((Real.rpow_le_rpow_of_exponent_le hE (by norm_num : -(1/2:ℝ) ≤ -(1/12:ℝ))).trans hV) (by positivity)
      _ = _ := by ring
  have hrare : (rare.card : ℝ) ≤ G * V * N := by
    by_cases he : r = 1
    · simp only [rare, ite_eq_left he, card_empty, Nat.cast_zero]
      positivity
    · have h : (rare.card:ℝ) ≤ G*N*V := by
        simpa only [rare, V, ite_eq_right he] using hgcd r hr hrP j hj
      exact h.trans_eq (by ring)
  have hpoint (n : ℕ) (hn : n ∈ s) (hgood : n ∉ rare) :
      c*X ≤ (R1 P X (nu γ n + j)).re + A*X*g n := by
    obtain ⟨hw, hev, hhi⟩ := mem_filter.mp hn
    have lift {v B : ℝ} (hv : c ≤ v) (hB : B ≤ A)
        (h : v*X ≤ (R1 P X (nu γ n+j)).re + B*X*g n) :
        c*X ≤ (R1 P X (nu γ n+j)).re + A*X*g n :=
      (mul_le_mul_of_nonneg_right hv hX.le).trans (h.trans (add_le_add le_rfl
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hB hX.le) (hg n))))
    by_cases he : r = 1
    · exact lift (min_le_left _ _) (le_max_left _ _) (habs N hNa r hr hrP hsel j hj n hw hev hhi he)
    · have hlow : (Int.gcd (nu γ n + j) r : ℝ) < (r : ℝ)/24 := by
        by_contra! h
        exact hgood (by simpa [rare, he] using And.intro hw h)
      have hfloor := (mem_filter.mp hw).2.1
      have hlo : X/2 < ((nu γ n+j:ℤ):ℝ) := by
        rcases hj with rfl | rfl
        · simpa only [add_zero] using hfloor
        · push_cast; linarith
      exact lift (min_le_right _ _) (le_max_right _ _)
        (hsmall X hXs (by linarith) r hr hrP hsel _ hlo hhi hev hlow)
  have h := Supply465.count_coefficient s rare (fun n => (R1 P X (nu γ n+j)).re) g c A
    (M*V) (G*V) X 1 N hc hA (mul_nonneg hM.le hV0) hX le_rfl (fun n _ => hg n)
    (by simpa only [Real.one_rpow, mul_one] using hsum) (by simpa only [Real.one_rpow, mul_one] using hrare) (fun n hn hh => by simpa only [Real.one_rpow, mul_one] using hpoint n hn hh)
  simp only [Real.one_rpow, mul_one] at h
  exact h.trans_eq (by change (G*V+2*A*(M*V)/c)*N = (G+2*A*M/c)*N*V; ring)

/-- P0082 pages 362 to 365, Lemmas 7 and 8. For each selected conductor,
the coefficient and integral have the same fixed lower threshold on the
printed windows. The exceptional counts retain the conductor divisor ratio. -/
theorem major_estimates_by_conductor (γ a : ℝ) (hγ : 1 < γ) (hγ' : γ < 3/2) (ha : 0 < a) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ < δ₀ →
      ∃ κ₀ : ℝ, 0 < κ₀ ∧ ∀ κ : ℝ, 0 < κ → κ ≤ κ₀ →
        ∃ c K : ℝ, 0 < c ∧ 0 < K ∧ ∀ᶠ N : ℕ in Filter.atTop,
          let X := F γ N
          let P := X ^ (6*δ)
          let E := calE γ κ N
          ∀ r : ℕ, 1 ≤ r → (r:ℝ) ≤ P → UpJ200.Decomp559b.SelectedRealZero a P r →
            let H := K*N*((if r = 1 then 0 else (r.divisors.card:ℝ)/r) + E ^ (-(1/12:ℝ))) + 2
            (((range (2*N+1)).filter fun n : ℕ => X/2 < F γ n ∧ F γ n ≤ X ∧
              (R1 P X (nu γ n) + R1 P X (nu γ n+1)).re < c*X).card:ℝ) ≤ H ∧
            (((DecompJ200.window γ N).filter fun n => (DecompJ200.majorInt γ δ κ N n).re < c*X).card:ℝ) ≤ H := by
  obtain ⟨δe, hδe, he⟩ := even_coefficient_conductor_bound γ a hγ hγ' ha
  have h9 := Task767.lemma9_of_theorem2 theorem2_and_lemma4.1
  obtain ⟨δo, hδo, ho⟩ := Prep1122MainWire.odd_moment_of_inputs theorem2_and_lemma4.2 h9
    lemma10_via_mean_and_weyl γ hγ hγ'
  obtain ⟨κb, hκb, hb⟩ := Prep1122MainWire.full_boundary_of_lemma4 theorem2_and_lemma4.2
    γ (1/8) hγ hγ' (by norm_num)
  refine ⟨min δe δo, lt_min hδe hδo, fun δ hd hds => ?_⟩
  obtain ⟨κe, hκe, he⟩ := he δ hd (hds.trans_le (min_le_left _ _))
  obtain ⟨κo, hκo, ho⟩ := ho δ hd (hds.trans_le (min_le_right _ _))
  refine ⟨min κe (min κo κb), lt_min hκe (lt_min hκo hκb), fun κ hk hks => ?_⟩
  obtain ⟨hke, hko, hkb⟩ := by simpa only [le_min_iff] using hks
  obtain ⟨c, K, hc, hK, he⟩ := he κ hk hke
  obtain ⟨B, hB, No, ho⟩ := ho κ hk hko
  obtain ⟨D, hD, Nb, hb⟩ := hb κ hk hkb
  refine ⟨c/2, 2*K+4*B/c^2+D, by positivity, by positivity, ?_⟩
  filter_upwards [he, Filter.eventually_ge_atTop No, Filter.eventually_ge_atTop Nb,
    Filter.eventually_ge_atTop 16] with N he hNo hNb h16
  intro X P E r hr hrP hsel H
  let V := (if r = 1 then 0 else (r.divisors.card:ℝ)/r) + E ^ (-(1/12:ℝ))
  have hlog := Real.log_pos (show (1:ℝ) < N by exact_mod_cast (by omega : 1 < N))
  have hE : 1 ≤ E := (Real.one_lt_exp_iff.mpr (mul_pos hk (Real.rpow_pos_of_pos hlog _))).le
  have hV : E ^ (-(1/12:ℝ)) ≤ V := le_add_of_nonneg_left (by split_ifs <;> positivity)
  have hV0 : 0 ≤ V := (Real.rpow_nonneg (zero_le_one.trans hE) _).trans hV
  have hweak (u : ℝ) (hu : u ≤ -(1/12:ℝ)) : E^u ≤ V :=
    (Real.rpow_le_rpow_of_exponent_le hE hu).trans hV
  have hm : (∑ n ∈ DecompJ200.window γ N, ‖R1 P X (nuOdd γ n)‖ ^ 2) ≤ (B*N*V)*X^2 := by
    exact (ho N hNo).trans ((mul_le_mul_of_nonneg_left (hweak _ (by norm_num : -(1/3:ℝ) ≤ -(1/12:ℝ)))
      (show 0 ≤ B*N*X^2 by positivity)).trans_eq (by ring))
  have hv := adjacent_count_from_shifts γ P c (K*N*V) (B*N*V) hγ hc N h16 (he r hr hrP hsel) hm
  let Δ := E ^ (-(1/8:ℝ))
  let w := DecompJ200.window γ N
  let edge (n : ℕ) := Int.fract (F γ n) < Δ ∨ 1 - Δ < Int.fract (F γ n)
  have hbound : ((w.filter edge).card:ℝ) ≤ D*N*V :=
    (Nat.cast_le.mpr (card_le_card (filter_subset_filter _ (UpJ200.Decomp371a.window_subset_Ioc γ hγ N h16)))).trans
      ((hb N hNb).trans (mul_le_mul_of_nonneg_left (hweak _ (by norm_num : -(1/8:ℝ) ≤ -(1/12:ℝ))) (by positivity)))
  have hdv : 0 ≤ D*N*V := mul_nonneg (mul_nonneg hD.le (Nat.cast_nonneg _)) hV0
  have hcmp := (Nat.cast_le (α := ℝ)).mpr (major_exception_count_comparison γ δ κ (c/2*X) hγ N h16 hk).1
  push_cast at hcmp
  constructor
  · exact hv.trans (by change 2*(K*N*V)+4*(B*N*V)/c^2+2 ≤ (2*K+4*B/c^2+D)*N*V+2; calc
      _ ≤ (2*(K*N*V)+4*(B*N*V)/c^2+2) + D*N*V := le_add_of_nonneg_right hdv
      _ = _ := by ring)
  · exact hcmp.trans ((add_le_add hv hbound).trans_eq (by
      change (2*(K*N*V)+4*(B*N*V)/c^2+2) + D*N*V = (2*K+4*B/c^2+D)*N*V+2; ring))

/-- P0082 pages 362 to 365, Lemmas 7 and 8, logarithmic error bounds.
Outside the stated exceptional counts, both quantities are at least the same
fixed multiple of X on their respective printed windows. -/
theorem major_estimates_log_saving (γ t : ℝ) (hγ : 1 < γ) (hγ' : γ < 3 / 2) (ht : 0 < t) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ < δ₀ →
      ∃ κ₀ : ℝ, 0 < κ₀ ∧ ∀ κ : ℝ, 0 < κ → κ ≤ κ₀ →
        ∃ c B : ℝ, 0 < c ∧ 0 < B ∧ ∀ᶠ N : ℕ in Filter.atTop,
          let X := F γ N
          let P := X ^ (6 * δ)
          let bound := B * N * Real.log P ^ (-t)
          (((range (2 * N + 1)).filter fun (n : ℕ) => X / 2 < F γ n ∧ F γ n ≤ X ∧
            (R1 P X (nu γ n) + R1 P X (nu γ n + 1)).re < c * X).card : ℝ) ≤ bound ∧
          (((DecompJ200.window γ N).filter fun n => (DecompJ200.majorInt γ δ κ N n).re < c * X).card : ℝ)
            ≤ bound := by
  obtain ⟨a, ha, hchoose⟩ := UpJ200.Decomp559b.leaf_selected_real_zero
  obtain ⟨δ₀, hδ₀, hmajor⟩ := major_estimates_by_conductor γ a hγ hγ' ha
  obtain ⟨D, hD, hτ⟩ := selected_divisor_ratio a t ha ht
  refine ⟨δ₀, hδ₀, fun δ hd hds => ?_⟩
  obtain ⟨κ₀, hκ₀, hmajor⟩ := hmajor δ hd hds
  refine ⟨min κ₀ 1, lt_min hκ₀ one_pos, fun κ hk hks => ?_⟩
  obtain ⟨c, K, hc, hK, hmajor⟩ := hmajor κ hk (hks.trans (min_le_left _ _))
  refine ⟨c, K*(D+1)+2, hc, by positivity, ?_⟩
  have hF : Filter.Tendsto (fun N : ℕ => F γ N) Filter.atTop Filter.atTop :=
    Real.tendsto_exp_atTop.comp ((tendsto_rpow_atTop (by linarith : 0 < γ)).comp
      (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop))
  have hP := (tendsto_rpow_atTop (by positivity : 0 < 6*δ)).comp hF
  filter_upwards [hmajor, Filter.eventually_ge_atTop 16, hP.eventually_ge_atTop 2,
    (exception_scale_ratio γ δ κ (1/12) t hγ' hd hk (by norm_num)).eventually_ge_atTop 1]
    with N hmajor h16 hP₂ hcomp
  intro X P bound
  change 2 ≤ P at hP₂
  obtain ⟨r, hr, hrP, hsel⟩ := hchoose P hP₂
  obtain ⟨hval, hint⟩ := hmajor r hr hrP hsel
  let L := Real.log P ^ (-t)
  have hP₁ : 1 < P := by linarith
  have hL : 0 < Real.log P := Real.log_pos hP₁
  have hpow : calE γ κ N ^ (-(1/12:ℝ)) ≤ L := by
    dsimp only [L]
    have hEpos : 0 < calE γ κ N := Real.exp_pos _
    rw [Real.rpow_neg hEpos.le, Real.rpow_neg hL.le]
    apply inv_anti₀ (Real.rpow_pos_of_pos hL _)
    simpa using (le_div_iff₀ (Real.rpow_pos_of_pos hL t)).mp hcomp
  have hrat : (if r = 1 then 0 else (r.divisors.card:ℝ)/r) ≤ D*L := by
    split_ifs with he
    · exact mul_nonneg hD.le (Real.rpow_nonneg hL.le _)
    · exact hτ P hP₁ r (by omega) hsel
  have hone : 1 ≤ (N:ℝ)*L :=
    (UpJ200.Decomp527a.one_le_count_scale γ κ hγ hk.le (hks.trans (min_le_right _ _)) N (by omega)).trans
      (mul_le_mul_of_nonneg_left hpow (by positivity))
  have h := mul_le_mul_of_nonneg_left (add_le_add hrat hpow) (show 0 ≤ K*N by positivity)
  have hbound : K*N*((if r = 1 then 0 else (r.divisors.card:ℝ)/r) + calE γ κ N ^ (-(1/12:ℝ))) + 2 ≤ bound := by
    change _ ≤ (K*(D+1)+2)*N*L
    linarith only [h, hone]
  exact ⟨hval.trans hbound, hint.trans hbound⟩

/-- LEAF. Class EASY. P0082 page 364, case ii c after display 22.
If the conductor exceeds E to the power s, its divisor ratio saves E
to every smaller positive power u. -/
theorem divisor_ratio_of_power_threshold (u s : ℝ) (hu : 0 < u) (hus : u < s) :
    ∃ D : ℝ, 0 < D ∧ ∀ E : ℝ, 0 < E → ∀ r : ℕ, E ^ s ≤ (r : ℝ) →
      (r.divisors.card : ℝ) / r ≤ D * E ^ (-u) := by
  have hs := hu.trans hus
  let ε := 1 - u / s
  have hε : 0 < ε := sub_pos.mpr ((div_lt_one hs).mpr hus)
  obtain ⟨D, hD, hτ⟩ := UpJ200.Decomp559b.leaf_tau_le_rpow ε hε
  refine ⟨D, hD, fun E hE r hr => ?_⟩
  have hrpos := lt_of_lt_of_le (Real.rpow_pos_of_pos hE s) hr
  calc
    _ ≤ D * (r : ℝ) ^ ε / r := div_le_div_of_nonneg_right (hτ r) hrpos.le
    _ = D * (r : ℝ) ^ (-(u / s)) := by
      have hpow := Real.rpow_sub hrpos ε 1
      rw [Real.rpow_one] at hpow
      rw [show -(u / s) = ε - 1 by dsimp [ε]; ring, hpow, mul_div_assoc]
    _ ≤ D * (E ^ s) ^ (-(u / s)) := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hE s) hr (neg_nonpos.mpr (div_pos hu hs).le)) hD.le
    _ = _ := by rw [← Real.rpow_mul hE.le, show s * -(u / s) = -u by field_simp]

/-- P0082 pages 362 to 365, cases i and ii c. For any s above one
twelfth, the full printed counting rate holds on every scale with trivial
conductor or with selected conductor at least E to the power s. -/
theorem major_estimates_outside_small_conductor (γ a s : ℝ) (hs : 1/12 < s) (hγ : 1 < γ) (hγ' : γ < 3/2) (ha : 0 < a) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ < δ₀ →
      ∃ κ₀ : ℝ, 0 < κ₀ ∧ ∀ κ : ℝ, 0 < κ → κ ≤ κ₀ →
        ∃ c K : ℝ, 0 < c ∧ 0 < K ∧ ∀ᶠ N : ℕ in Filter.atTop,
          let X := F γ N
          let P := X ^ (6*δ)
          let E := calE γ κ N
          ∀ r : ℕ, 1 ≤ r → (r:ℝ) ≤ P → UpJ200.Decomp559b.SelectedRealZero a P r →
            r = 1 ∨ E ^ s ≤ (r : ℝ) →
            let H := K * N * E ^ (-(1/12:ℝ))
            (((range (2*N+1)).filter fun n : ℕ => X/2 < F γ n ∧ F γ n ≤ X ∧
              (R1 P X (nu γ n) + R1 P X (nu γ n+1)).re < c*X).card:ℝ) ≤ H ∧
            (((DecompJ200.window γ N).filter fun n => (DecompJ200.majorInt γ δ κ N n).re < c*X).card:ℝ) ≤ H := by
  obtain ⟨D, hD, hτ⟩ := divisor_ratio_of_power_threshold (1/12) s (by norm_num) hs
  obtain ⟨δ₀, hδ₀, hlarge⟩ := major_estimates_by_conductor γ a hγ hγ' ha
  refine ⟨δ₀, hδ₀, fun δ hd hds => ?_⟩
  obtain ⟨κ₀, hκ₀, hlarge⟩ := hlarge δ hd hds
  refine ⟨min κ₀ 1, lt_min hκ₀ one_pos, fun κ hk hks => ?_⟩
  obtain ⟨c, K, hc, hK, hlarge⟩ := hlarge κ hk (hks.trans (min_le_left _ _))
  refine ⟨c, K*(D+1)+2, hc, by positivity, ?_⟩
  filter_upwards [hlarge, Filter.eventually_ge_atTop 16] with N hlarge h16
  intro X P E r hr hrP hsel hreg H
  obtain ⟨hc₁, hc₂⟩ := hlarge r hr hrP hsel
  have hE : 0 < E := Real.exp_pos _
  let Q := E ^ (-(1/12:ℝ))
  have hQ : 0 < Q := Real.rpow_pos_of_pos hE _
  have hrat : (if r = 1 then 0 else (r.divisors.card:ℝ)/r) ≤ D*Q := by
    split_ifs with he
    · exact (mul_pos hD hQ).le
    · exact hτ E hE r (hreg.resolve_left he)
  have hone : 1 ≤ (N:ℝ)*Q := UpJ200.Decomp527a.one_le_count_scale γ κ hγ hk.le
    (hks.trans (min_le_right _ _)) N (by omega)
  have h := mul_le_mul_of_nonneg_left (add_le_add_right hrat Q) (show 0 ≤ K*N by positivity)
  have hbound : K*N*((if r = 1 then 0 else (r.divisors.card:ℝ)/r) + Q) + 2 ≤ H := by
    change _ ≤ (K*(D+1)+2)*N*Q
    linarith only [h, hone]
  exact ⟨hc₁.trans hbound, hc₂.trans hbound⟩

/-- P0082 page 364 after display 22. The divisor ratio argument requires
a strict gap in its two powers. At equality, powers of two violate every
proposed constant in the unrestricted divisor estimate. -/
theorem divisor_ratio_fails_at_equal_powers (u : ℝ) (hu : 0 < u) :
    ¬ ∃ D : ℝ, ∀ E : ℝ, 0 < E → ∀ r : ℕ, E ^ u ≤ (r : ℝ) →
      (r.divisors.card : ℝ) / r ≤ D * E ^ (-u) := by
  rintro ⟨D, hD⟩
  obtain ⟨n, hn⟩ := exists_nat_gt D
  let r : ℕ := 2^n
  have hr : 0 < (r : ℝ) := by dsimp [r]; positivity
  let E := (r : ℝ) ^ (1/u)
  have hE : 0 < E := Real.rpow_pos_of_pos hr _
  have hpow : E ^ u = (r : ℝ) := by
    dsimp [E]
    rw [← Real.rpow_mul hr.le, one_div_mul_cancel hu.ne', Real.rpow_one]
  have h := hD E hE r hpow.le
  rw [Real.rpow_neg hE.le, hpow, ← div_eq_mul_inv, div_le_div_iff_of_pos_right hr] at h
  have hcard : r.divisors.card = n+1 := by
    simp [r, Nat.divisors_prime_pow Nat.prime_two]
  rw [hcard, Nat.cast_add, Nat.cast_one] at h
  linarith

/-- P0082 pages 364 and 365, display 23. At every sufficiently small
common scale, the full exceptional rate for the printed value window is
equivalent to that for the floor window at any threshold depending on N. -/
theorem printed_count_rate_iff (γ : ℝ) (hγ : 1 < γ) (hγ' : γ < 3 / 2) :
    ∃ κ₀ : ℝ, 0 < κ₀ ∧ ∀ κ : ℝ, 0 < κ → κ ≤ κ₀ → ∀ (δ : ℝ) (T : ℕ → ℝ),
      let A (N : ℕ) := let X := F γ N; let P := X ^ (6*δ)
        ((range (2*N+1)).filter fun n : ℕ => X/2 < F γ n ∧ F γ n ≤ X ∧
          (R1 P X (nu γ n) + R1 P X (nu γ n+1)).re < T N).card
      let I (N : ℕ) := ((DecompJ200.window γ N).filter fun n =>
        (DecompJ200.majorInt γ δ κ N n).re < T N).card
      let V (N : ℕ) := (N : ℝ) * calE γ κ N ^ (-(1/12:ℝ))
      (∃ K : ℝ, ∀ᶠ N : ℕ in Filter.atTop, (A N : ℝ) ≤ K * V N) ↔
        (∃ K : ℝ, ∀ᶠ N : ℕ in Filter.atTop, (I N : ℝ) ≤ K * V N) := by
  obtain ⟨κb, hκb, hb⟩ := Prep1122MainWire.full_boundary_of_lemma4
    theorem2_and_lemma4.2 γ (1/8) hγ hγ' (by norm_num)
  refine ⟨min κb 1, lt_min hκb one_pos, fun κ hk hks δ T => ?_⟩
  intro A I V
  obtain ⟨B, hB, Nb, hb⟩ := hb κ hk (hks.trans (min_le_left _ _))
  have both : ∀ᶠ N : ℕ in Filter.atTop,
      (I N : ℝ) ≤ A N + B * V N ∧ (A N : ℝ) ≤ I N + (B+1) * V N := by
    filter_upwards [Filter.eventually_ge_atTop Nb, Filter.eventually_ge_atTop 16] with N hNb h16
    let E := calE γ κ N
    let Δ := E ^ (-(1/8:ℝ))
    let edge (n : ℕ) := Int.fract (F γ n) < Δ ∨ 1 - Δ < Int.fract (F γ n)
    let H := ((DecompJ200.window γ N).filter edge).card
    have hlog := Real.log_pos (show (1:ℝ) < N by exact_mod_cast (by omega : 1 < N))
    have hE : 1 ≤ E := (Real.one_lt_exp_iff.mpr (mul_pos hk (Real.rpow_pos_of_pos hlog _))).le
    have hH : (H : ℝ) ≤ B * V N := calc
      _ ≤ _ := Nat.cast_le.mpr (card_le_card (filter_subset_filter edge
        (UpJ200.Decomp371a.window_subset_Ioc γ hγ N h16)))
      _ ≤ _ := hb N hNb
      _ ≤ _ := (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hE
        (by norm_num : -(1/8:ℝ) ≤ -(1/12:ℝ))) (show 0 ≤ B*N by positivity)).trans_eq (by dsimp [V,E]; ring)
    have hone : 1 ≤ V N := UpJ200.Decomp527a.one_le_count_scale γ κ hγ hk.le
      (hks.trans (min_le_right _ _)) N (by omega)
    have hv := major_exception_count_comparison γ δ κ (T N) hγ N h16 hk
    change I N ≤ A N + H ∧ A N ≤ I N + H + 1 at hv
    have hi := (Nat.cast_le (α := ℝ)).mpr hv.1
    have ha := (Nat.cast_le (α := ℝ)).mpr hv.2
    push_cast at hi ha
    constructor <;> linarith only [hi, ha, hH, hone]
  constructor
  · rintro ⟨K, hK⟩
    refine ⟨K+B, ?_⟩
    filter_upwards [both, hK] with N h hK
    linarith only [h.1, hK]
  · rintro ⟨K, hK⟩
    refine ⟨K+B+1, ?_⟩
    filter_upwards [both, hK] with N h hK
    linarith only [h.2, hK]

end LeanLab.ExceptionalSet.Task809
