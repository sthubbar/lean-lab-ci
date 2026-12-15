/-
P0045 page 3, the paragraph before Section 2.
https://doi.org/10.1112/blms/bdm062
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.LPZ2007.Lemma61Port
import LeanLab.LPZ2007.Elementary
import LeanLab.LPZ2007.FewRppRepaired
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace LeanLab.LPZ2007

open Finset Filter Real
open scoped ArithmeticFunction.vonMangoldt Topology

/-- Bounds for a fixed exceptional predicate on the windows from two
thirds of the scale to the scale give the same order of growth on the
entire interval. -/
theorem lpz_dyadic_exception_count839 (A : ℝ) (hA : 0 ≤ A) :
    ∃ B : ℝ, 0 < B ∧ ∀ (Bad : ℕ → Prop) [DecidablePred Bad] (N₀ : ℕ),
      (∀ X : ℕ, N₀ ≤ X →
        ((Icc 1 X).filter (fun n => Bad n ∧ 2 * (X : ℝ) / 3 ≤ n)).card ≤
          A * (X : ℝ) ^ (3 / 5 : ℝ) * Real.log X ^ 10) →
      ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
        ((Icc 1 X).filter Bad).card ≤ B * (X : ℝ) ^ (3 / 5 : ℝ) * Real.log X ^ 10 := by
  let q := (2 / 3 : ℝ) ^ (3 / 5 : ℝ)
  have hq0 : 0 ≤ q := by positivity
  have hq1 : q < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) (by norm_num)
  let C := (A + 1) / (1 - q)
  have hC : 0 < C := by
    dsimp [C]
    exact div_pos (by positivity) (sub_pos.mpr hq1)
  have hCA : A + C * q ≤ C := by
    have h := (div_mul_cancel₀ (A + 1) (sub_ne_zero.mpr hq1.ne')).symm
    change A + 1 = C * (1 - q) at h
    linarith only [h]
  let d := 1 + (Real.log 2)⁻¹
  have hlog2 := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  have hd : 0 < d := by unfold d; positivity
  refine ⟨(C + 1) * d ^ 10, by positivity, fun Bad _ N₀ hblock => ?_⟩
  let F (X : ℕ) := (Icc 1 X).filter Bad
  have hsum (X : ℕ) : 1 ≤ X →
      (F X).card ≤ (N₀ : ℝ) + C * (X : ℝ) ^ (3 / 5 : ℝ) * (1 + Real.log X) ^ 10 := by
    induction X using Nat.strong_induction_on with
    | h X ih =>
      intro hX
      have hXr : (1 : ℝ) ≤ X := by exact_mod_cast hX
      have hX0 : (0 : ℝ) < X := by positivity
      have hlog₀ := Real.log_nonneg hXr
      by_cases hsmall : X < N₀
      · have hcard : (F X).card ≤ X := by
          simpa only [Nat.card_Icc, add_tsub_cancel_right] using
            (Finset.card_filter_le (s := Icc 1 X) (p := Bad))
        calc
          _ ≤ (X : ℝ) := by exact_mod_cast hcard
          _ ≤ N₀ := by exact_mod_cast hsmall.le
          _ ≤ _ := le_add_of_nonneg_right (by positivity)
      · let Y := 2 * X / 3
        have hYX : Y < X := by omega
        have hYr : (Y : ℝ) ≤ (2 / 3 : ℝ) * X := by
          have hyN : 3 * Y ≤ 2 * X := by omega
          have hyR : 3 * (Y : ℝ) ≤ 2 * (X : ℝ) := by exact_mod_cast hyN
          linarith
        have hYL (n : ℕ) (hn : Y < n) : 2 * (X : ℝ) / 3 ≤ n := by
          have hnat : 2 * X ≤ 3 * n := by omega
          have hreal : 2 * (X : ℝ) ≤ 3 * (n : ℝ) := by exact_mod_cast hnat
          linarith
        let G := (Icc 1 X).filter (fun n => Bad n ∧ 2 * (X : ℝ) / 3 ≤ n)
        have hcover : F X ⊆ F Y ∪ G := by
          intro n hn
          obtain ⟨hnI, hnBad⟩ := mem_filter.mp hn
          by_cases hny : n ≤ Y
          · exact mem_union_left _ (mem_filter.mpr ⟨mem_Icc.mpr ⟨(mem_Icc.mp hnI).1, hny⟩, hnBad⟩)
          · exact mem_union_right _ (mem_filter.mpr ⟨hnI, hnBad, hYL n (Nat.lt_of_not_ge hny)⟩)
        have hcard := (card_le_card hcover).trans (card_union_le _ _)
        have hsmallCount : (F Y).card ≤ (N₀ : ℝ) + C * q * (X : ℝ) ^ (3 / 5 : ℝ) * (1 + Real.log X) ^ 10 := by
          rcases Nat.eq_zero_or_pos Y with hy | hy
          · simp only [F, hy, Icc_eq_empty_of_lt (Nat.zero_lt_succ 0), filter_empty, card_empty,
              Nat.cast_zero]
            positivity
          have hym : (1 : ℝ) ≤ Y := by exact_mod_cast hy
          have hyXR : (Y : ℝ) ≤ (X : ℝ) := by exact_mod_cast hYX.le
          have hlog := Real.log_le_log (by positivity : (0 : ℝ) < Y) hyXR
          have hpow : (Y : ℝ) ^ (3 / 5 : ℝ) ≤ q * (X : ℝ) ^ (3 / 5 : ℝ) :=
            (Real.rpow_le_rpow (by positivity) hYr (by norm_num)).trans_eq
              (Real.mul_rpow (by norm_num) hX0.le)
          calc
            _ ≤ (N₀ : ℝ) + C * (Y : ℝ) ^ (3 / 5 : ℝ) * (1 + Real.log Y) ^ 10 := ih Y hYX hy
            _ ≤ (N₀ : ℝ) + C * (q * (X : ℝ) ^ (3 / 5 : ℝ)) * (1 + Real.log X) ^ 10 := by
              have hylog := Real.log_nonneg hym
              gcongr
            _ = _ := by ring
        have hG : (G.card : ℝ) ≤ A * (X : ℝ) ^ (3 / 5 : ℝ) * (1 + Real.log X) ^ 10 :=
          (hblock X (le_of_not_gt hsmall)).trans (by gcongr; linarith)
        calc
          _ ≤ (F Y).card + (G.card : ℝ) := by exact_mod_cast hcard
          _ ≤ (N₀ : ℝ) + C * q * (X : ℝ) ^ (3 / 5 : ℝ) * (1 + Real.log X) ^ 10 +
              A * (X : ℝ) ^ (3 / 5 : ℝ) * (1 + Real.log X) ^ 10 := add_le_add hsmallCount hG
          _ = (N₀ : ℝ) + (A + C * q) * (X : ℝ) ^ (3 / 5 : ℝ) * (1 + Real.log X) ^ 10 := by ring
          _ ≤ _ := by gcongr
  have hN₀ : ∀ᶠ X : ℕ in Filter.atTop, (N₀ : ℝ) ≤ (X : ℝ) ^ (3 / 5 : ℝ) :=
    ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 3 / 5)).comp
      tendsto_natCast_atTop_atTop).eventually_ge_atTop N₀
  obtain ⟨X₁, hX₁⟩ := Filter.eventually_atTop.mp hN₀
  refine ⟨max 2 X₁, fun X hX => ?_⟩
  have hX2 := (le_max_left 2 X₁).trans hX
  have hlog2X : Real.log 2 ≤ Real.log X := Real.log_le_log (by norm_num) (by exact_mod_cast hX2)
  have hlog : 1 + Real.log X ≤ d * Real.log X := by
    unfold d
    have h := mul_le_mul_of_nonneg_left hlog2X (inv_nonneg.mpr hlog2.le)
    rw [inv_mul_cancel₀ hlog2.ne'] at h
    linarith only [h]
  have hlogX := hlog2.le.trans hlog2X
  have hfinite : (N₀ : ℝ) ≤ (X : ℝ) ^ (3 / 5 : ℝ) * (1 + Real.log X) ^ 10 :=
    (hX₁ X ((le_max_right 2 X₁).trans hX)).trans
      (le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by linarith)))
  calc
    _ ≤ (N₀ : ℝ) + C * (X : ℝ) ^ (3 / 5 : ℝ) * (1 + Real.log X) ^ 10 := hsum X (by omega)
    _ ≤ (C + 1) * (X : ℝ) ^ (3 / 5 : ℝ) * (1 + Real.log X) ^ 10 := by
      calc
        _ ≤ (X : ℝ) ^ (3 / 5 : ℝ) * (1 + Real.log X) ^ 10 +
            C * (X : ℝ) ^ (3 / 5 : ℝ) * (1 + Real.log X) ^ 10 := add_le_add hfinite le_rfl
        _ = _ := by ring
    _ ≤ (C + 1) * (X : ℝ) ^ (3 / 5 : ℝ) * (d * Real.log X) ^ 10 := by gcongr
    _ = _ := by rw [mul_pow]; ring

/-- All summands in a representation of N are at most N. The
positive weighted representation count is independent of the cutoff above N. -/
theorem lpz_Rpp_eq_at_target839 (k N : ℕ) {X : ℝ} (hN : 1 ≤ N) (hX : (N : ℝ) ≤ X) :
    Rpp k X N = Rpp k N N := by
  have hn : (0 : ℝ) < N := by exact_mod_cast (Nat.zero_lt_of_lt hN)
  have hI : Icc 1 N ⊆ Icc 1 ⌊X⌋₊ := Icc_subset_Icc le_rfl (Nat.le_floor hX)
  have hL : ⌊Lg (N : ℝ)⌋₊ ≤ ⌊Lg X⌋₊ :=
    Nat.floor_mono ((Real.logb_le_logb (b := 2) (by norm_num) hn (hn.trans_le hX)).2 hX)
  have htuples : tuples k ⌊Lg (N : ℝ)⌋₊ ⊆ tuples k ⌊Lg X⌋₊ := by
    simp only [tuples, Fintype.mem_piFinset, mem_Icc, subset_iff]
    exact fun ν hν i => ⟨(hν i).1, (hν i).2.trans hL⟩
  have htuple_of_eq {m₁ m₂ : ℕ} {ν : Fin k → ℕ} (hν : ν ∈ tuples k ⌊Lg X⌋₊)
      (h : m₁ + m₂ + pow2sum ν = N) : ν ∈ tuples k ⌊Lg (N : ℝ)⌋₊ := by
    simp only [tuples, Fintype.mem_piFinset, mem_Icc] at hν ⊢
    intro i
    refine ⟨(hν i).1, le_floor_Lg ?_⟩
    exact_mod_cast (pow_le_pow2sum ν i).trans (by omega : pow2sum ν ≤ N)
  unfold Rpp
  rw [Nat.floor_natCast]
  symm
  calc
    _ = ∑ m₁ ∈ Icc 1 ⌊X⌋₊, ∑ m₂ ∈ Icc 1 N, ∑ ν ∈ tuples k ⌊Lg (N : ℝ)⌋₊,
        if m₁ + m₂ + pow2sum ν = N then Λ m₁ * Λ m₂ else 0 := by
      apply sum_subset hI
      intro m hm h
      have hm' := (mem_Icc.mp hm).1
      have hgt : N < m := by
        by_contra! hle
        exact h (mem_Icc.mpr ⟨hm', hle⟩)
      exact sum_eq_zero fun m₂ _ => sum_eq_zero fun ν _ => ite_eq_right (by omega)
    _ = ∑ m₁ ∈ Icc 1 ⌊X⌋₊, ∑ m₂ ∈ Icc 1 ⌊X⌋₊, ∑ ν ∈ tuples k ⌊Lg (N : ℝ)⌋₊,
        if m₁ + m₂ + pow2sum ν = N then Λ m₁ * Λ m₂ else 0 := by
      apply sum_congr rfl
      intro m₁ _
      apply sum_subset hI
      intro m hm h
      have hm' := (mem_Icc.mp hm).1
      have hgt : N < m := by
        by_contra! hle
        exact h (mem_Icc.mpr ⟨hm', hle⟩)
      exact sum_eq_zero fun ν _ => ite_eq_right (by omega)
    _ = _ := by
      apply sum_congr rfl
      intro m₁ _
      apply sum_congr rfl
      intro m₂ _
      apply sum_subset htuples
      exact fun ν hν hnot => ite_eq_right (fun h => hnot (htuple_of_eq hν h))

/-- On the last third of a large interval the kth powers of the two binary
logarithms differ by an arbitrarily small relative amount. -/
theorem lpz_log_power_on_window839 (k : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ A : ℕ, 2 ≤ A ∧ ∀ (n : ℕ) (Y : ℝ), A ≤ n → InJ Y n →
      Lg (n : ℝ) ^ k ≤ Lg Y ^ k ∧ Lg Y ^ k ≤ (1 + δ) * Lg (n : ℝ) ^ k := by
  have hlim : Tendsto (fun n : ℕ => (1 + Real.log (3 / 2) / Real.log n) ^ k) atTop (𝓝 1) := by
    have hlo : Tendsto (fun n : ℕ => Real.log (3 / 2) / Real.log n) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).add hlo |>.pow k
  obtain ⟨A, hA⟩ := eventually_atTop.mp (hlim.eventually (gt_mem_nhds (by linarith : 1 < 1 + δ)))
  refine ⟨max 2 A, le_max_left _ _, fun n Y hn hJ => ?_⟩
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast (le_max_left 2 A).trans hn
  have hn1 : 1 < (n : ℝ) := by linarith
  have hn0 : 0 < (n : ℝ) := by linarith
  have hlogn : 0 < Real.log n := Real.log_pos hn1
  have hL := Lg_pos hn1
  have hle : Lg n ≤ Lg Y := (Real.logb_le_logb (b := 2) (by norm_num) hn0 (hn0.trans_le hJ.2)).2 hJ.2
  have hupper : Y ≤ (3 / 2 : ℝ) * n := by linarith [hJ.1]
  have hLg : Lg Y ≤ (1 + Real.log (3 / 2) / Real.log n) * Lg (n : ℝ) := by
    refine ((Real.logb_le_logb (b := 2) (by norm_num) (hn0.trans_le hJ.2)
      (by positivity)).2 hupper).trans_eq ?_
    unfold Lg Real.logb
    rw [Real.log_mul (by norm_num) hn0.ne']
    field_simp [hlogn.ne']
    ring
  have hpow := pow_le_pow_left₀ (hL.le.trans hle) hLg k
  rw [mul_pow] at hpow
  refine ⟨pow_le_pow_left₀ hL.le hle k, hpow.trans ?_⟩
  exact mul_le_mul_of_nonneg_right (hA n ((le_max_right 2 A).trans hn)).le (pow_nonneg hL.le _)

open Classical in
/-- A window asymptotic with a bounded nonnegative coefficient gives a
full-interval asymptotic using the logarithm at the target. -/
theorem lpz_dyadic_asymp_of_window839 (k : ℕ) (R : ℝ → ℕ → ℝ) (F : ℕ → ℝ) {A B : ℝ}
    (hA : 1 ≤ A) (hB : 0 < B) (hC : ∀ n, 0 ≤ F n ∧ F n ≤ A)
    (hInvariant : ∀ (Y : ℝ) (n : ℕ), 1 ≤ n → (n : ℝ) ≤ Y → R Y n = R n n)
    (hmain : ∀ η : ℝ, 0 < η → ∃ Y₀ : ℝ, ∀ Y : ℝ, Y₀ ≤ Y →
      (((Icc 1 ⌊Y⌋₊).filter (fun n : ℕ => Even n ∧ InJ Y n ∧
        η * n * Lg Y ^ k < |R Y n - F n * n * Lg Y ^ k|)).card : ℝ) ≤
        B * Y ^ (3 / 5 : ℝ) * Real.log Y ^ 10) :
    ∃ D : ℝ, 0 < D ∧ ∀ η : ℝ, 0 < η → ∃ X₀ : ℝ, ∀ X : ℝ, X₀ ≤ X →
      (((Icc 1 ⌊X⌋₊).filter (fun n : ℕ => Even n ∧
        η * n * Lg (n : ℝ) ^ k < |R X n - F n * n * Lg (n : ℝ) ^ k|)).card : ℝ) ≤
        D * X ^ (3 / 5 : ℝ) * Real.log X ^ 10 := by
  obtain ⟨D, hD, hcover⟩ := lpz_dyadic_exception_count839 B hB.le
  refine ⟨D, hD, fun η hη => ?_⟩
  let δ := min 1 (η / (4 * (A + 1)))
  have hδ : 0 < δ := lt_min zero_lt_one (div_pos hη (by linarith))
  have hδ1 : δ ≤ 1 := min_le_left _ _
  have hAδ : A * δ ≤ η / 4 := by
    have hmul := (le_div_iff₀ (by linarith : 0 < 4 * (A + 1))).mp (min_le_right 1 (η / (4 * (A + 1))))
    change δ * (4 * (A + 1)) ≤ η at hmul
    nlinarith only [hmul, hδ.le]
  obtain ⟨M, hM2, hlog⟩ := lpz_log_power_on_window839 k hδ
  obtain ⟨Y0, hlocal⟩ := hmain (η / 4) (by linarith)
  let Bad (n : ℕ) := Even n ∧
    η * n * Lg (n : ℝ) ^ k < |R n n - F n * n * Lg (n : ℝ) ^ k|
  let Z := max ⌈Y0⌉₊ (2 * M)
  have hblock (Y : ℕ) (hY : Z ≤ Y) :
      (((Icc 1 Y).filter (fun n => Bad n ∧ 2 * (Y : ℝ) / 3 ≤ n)).card : ℝ) ≤
        B * (Y : ℝ) ^ (3 / 5 : ℝ) * Real.log Y ^ 10 := by
    have hY0 : Y0 ≤ (Y : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast (le_max_left _ _).trans hY)
    refine le_trans ?_ (hlocal Y hY0)
    apply Nat.cast_le.mpr
    apply card_le_card
    intro n hn
    obtain ⟨hnI, ⟨heven, hbad⟩, hnlo⟩ := mem_filter.mp hn
    have hJ : InJ (Y : ℝ) n := ⟨hnlo, by exact_mod_cast (mem_Icc.mp hnI).2⟩
    have hY2M : (2 : ℝ) * M ≤ Y := by
      exact_mod_cast (le_max_right ⌈Y0⌉₊ (2 * M)).trans hY
    have hnM : M ≤ n := by
      exact_mod_cast (show (M : ℝ) ≤ n by linarith [hJ.1])
    obtain ⟨hLlo, hLhi⟩ := hlog n Y hnM hJ
    have hns : 0 ≤ (n : ℝ) * Lg (n : ℝ) ^ k := by
      have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hM2.trans hnM
      have hL := Lg_pos (by linarith : 1 < (n : ℝ))
      positivity
    have hR := hInvariant _ n (mem_Icc.mp hnI).1 hJ.2
    refine mem_filter.mpr ⟨by simpa only [Nat.floor_natCast] using hnI, heven, hJ, ?_⟩
    by_contra! hbound
    rw [hR] at hbound
    have hcomp : |F n * n * Lg (Y : ℝ) ^ k - F n * n * Lg (n : ℝ) ^ k| ≤
        (η / 4) * (n * Lg (n : ℝ) ^ k) := by
      have hcmp : F n * n * Lg (n : ℝ) ^ k ≤ F n * n * Lg (Y : ℝ) ^ k :=
        mul_le_mul_of_nonneg_left hLlo (by positivity [(hC n).1])
      rw [abs_of_nonneg (sub_nonneg.mpr hcmp)]
      calc
        _ = F n * n * (Lg (Y : ℝ) ^ k - Lg (n : ℝ) ^ k) := by ring
        _ ≤ F n * n * (δ * Lg (n : ℝ) ^ k) :=
          mul_le_mul_of_nonneg_left (by linarith only [hLhi]) (by positivity [(hC n).1])
        _ = F n * δ * (n * Lg (n : ℝ) ^ k) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right
          ((mul_le_mul_of_nonneg_right (hC n).2 hδ.le).trans hAδ) hns
    have htol : η / 4 * n * Lg (Y : ℝ) ^ k ≤ η / 2 * (n * Lg (n : ℝ) ^ k) := by
      calc
        _ ≤ η / 4 * n * ((1 + δ) * Lg (n : ℝ) ^ k) :=
          mul_le_mul_of_nonneg_left hLhi (by positivity)
        _ = η / 4 * (1 + δ) * (n * Lg (n : ℝ) ^ k) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right
          (by nlinarith only [mul_le_mul_of_nonneg_left hδ1 hη.le]) hns
    have hdif := (abs_sub_le (R n n) (F n * n * Lg (Y : ℝ) ^ k)
      (F n * n * Lg (n : ℝ) ^ k)).trans
      (add_le_add (hbound.trans htol) hcomp)
    change η * n * Lg (n : ℝ) ^ k < _ at hbad
    nlinarith only [hdif, hbad, mul_nonneg hη.le hns]
  obtain ⟨Y₁, hY₁⟩ := hcover Bad Z hblock
  refine ⟨max 2 Y₁, fun X hX => ?_⟩
  have hX2 : 2 ≤ X := (le_max_left _ _).trans hX
  have hfloor2 : 2 ≤ ⌊X⌋₊ := Nat.le_floor hX2
  have hfloor : (⌊X⌋₊ : ℝ) ≤ X := Nat.floor_le (by linarith)
  have hX1 : Y₁ ≤ ⌊X⌋₊ := Nat.le_floor ((le_max_right _ _).trans hX)
  have hfilter : (Icc 1 ⌊X⌋₊).filter (fun n : ℕ => Even n ∧
      η * n * Lg (n : ℝ) ^ k < |R X n - F n * n * Lg (n : ℝ) ^ k|) =
      (Icc 1 ⌊X⌋₊).filter Bad := by
    apply filter_congr
    intro n hn
    have hnle : (n : ℝ) ≤ ⌊X⌋₊ := by exact_mod_cast (mem_Icc.mp hn).2
    rw [hInvariant _ n (mem_Icc.mp hn).1 (hnle.trans hfloor)]
  rw [hfilter]
  have hbd := hY₁ ⌊X⌋₊ hX1
  refine hbd.trans ?_
  have hpow := Real.rpow_le_rpow (Nat.cast_nonneg ⌊X⌋₊) hfloor (by norm_num : 0 ≤ (3 / 5 : ℝ))
  have hfloor1 : (1 : ℝ) ≤ ⌊X⌋₊ := by exact_mod_cast (show 1 ≤ ⌊X⌋₊ by omega)
  have hlogfloor := Real.log_nonneg hfloor1
  have hlogs := Real.log_le_log (by exact_mod_cast (show 0 < ⌊X⌋₊ by omega)) hfloor
  exact mul_le_mul (mul_le_mul_of_nonneg_left hpow hD.le)
    (pow_le_pow_left₀ hlogfloor hlogs _) (by positivity) (by positivity)

open Classical in
/-- The paper's dyadic deduction with the logarithm at the target. The
local asymptotic enters as the explicit hypothesis MainJ. -/
theorem lpz_mainDyadic_of_mainJ839 (hmain : MainJ) : MainDyadic := by
  intro k hk
  obtain ⟨B, hB, hmain⟩ := hmain k hk
  let A := max 1 (∑' d, romanovTerm d)
  have hA : 1 ≤ A := le_max_left _ _
  have hC (n : ℕ) : 0 ≤ Ckn k n ∧ Ckn k n ≤ A := by
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    exact ⟨zero_le_one.trans (one_le_Ckn Lemma61Port.lemma61_proved j n),
      (Ckn_le_romanov Lemma61Port.lemma61_proved j n).trans (le_max_right _ _)⟩
  exact lpz_dyadic_asymp_of_window839 k (Rpp k) (Ckn k) hA hB hC
    (fun _ n hn hY => lpz_Rpp_eq_at_target839 k n hn hY) (by simpa only [ExcJ] using hmain)

open Classical in
/-- The full-interval deduction with the corrected singular-series factor. -/
theorem lpz_mainDyadic_twoC0839 (hmain : MainJ_twoC0) :
    ∀ k : ℕ, 1 ≤ k → ∃ D : ℝ, 0 < D ∧ ∀ η : ℝ, 0 < η → ∃ X₀ : ℝ, ∀ X : ℝ, X₀ ≤ X →
      (((Icc 1 ⌊X⌋₊).filter (fun n : ℕ => Even n ∧
        η * n * Lg (n : ℝ) ^ k < |Rpp k X n - twoC0 * Ckn k n * n * Lg (n : ℝ) ^ k|)).card : ℝ) ≤
        D * X ^ (3 / 5 : ℝ) * Real.log X ^ 10 := by
  intro k hk
  obtain ⟨B, hB, hmain⟩ := hmain k hk
  let A := max 1 (twoC0 * ∑' d, romanovTerm d)
  have hA : 1 ≤ A := le_max_left _ _
  have hC (n : ℕ) : 0 ≤ twoC0 * Ckn k n ∧ twoC0 * Ckn k n ≤ A := by
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    refine ⟨mul_nonneg twoC0_pos.le (zero_le_one.trans (one_le_Ckn Lemma61Port.lemma61_proved j n)), ?_⟩
    exact (mul_le_mul_of_nonneg_left
      (Ckn_le_romanov Lemma61Port.lemma61_proved j n) twoC0_pos.le).trans (le_max_right _ _)
  exact lpz_dyadic_asymp_of_window839 k (Rpp k) (fun n => twoC0 * Ckn k n) hA hB hC
    (fun _ n hn hY => lpz_Rpp_eq_at_target839 k n hn hY) hmain

end LeanLab.LPZ2007
