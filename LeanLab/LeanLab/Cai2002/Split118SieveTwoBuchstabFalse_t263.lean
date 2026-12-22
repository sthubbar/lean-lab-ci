/-
P0044, Cai 2002, page 598, Lemma 1: disproof of `leaf118TwoB_buchstab_sum` as stated in
`Split118SieveTwoBuchstab.lean`.
The one-variable tail hypothesis
  ∀ w, 2 ≤ w → w < √D → ∏_{p ∈ PP, w ≤ p} (1 - g p)⁻¹ ≤ (log √D / log w) * (1 + K / log w)
is strictly weaker than Friedlander and Iwaniec, Opera de Cribro condition (11.129) (which bounds
two-variable intervals w ≤ p < z). By omitting all primes in [D^{1/3}, D^{1/2}) and placing
38 geometric prime clusters below D^{1/3} via Bertrand's postulate, the tail hypothesis holds
with K = 0 (hence for every K > 0), while the 2-element and 4-element terms of the Buchstab sum
alone exceed V(PP) * (1793 / 1000) > V(PP) * (e^γ + 1 / 100).
AI wrote the Lean code, Gemini, AGY task263. Binary Goldbach is open.
-/
import Mathlib
import LeanLab.Cai2002.Split118SieveTwoRosser
import LeanLab.ChenExplicit.GammaBounds

open Finset Real

noncomputable section
namespace LeanLab.Cai2002

/-! ### Part 1: Numerical bound on `exp γ` and finite integer tables -/

lemma exp_gamma_lt_t263 : Real.exp Real.eulerMascheroniConstant < 17813 / 10000 := by
  have hghi := LeanLab.ChenExplicit.Gamma.gamma_lt
  have hhi := Real.exp_bound' (x := (0.5773 : ℝ))
    (by norm_num) (by norm_num) (n := 10) (by norm_num)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at hhi
  norm_num at hhi
  have hhigh : Real.exp Real.eulerMascheroniConstant < Real.exp (0.5773 : ℝ) :=
    Real.exp_lt_exp.mpr (by linarith)
  linarith

def bNum_t263 (i : ℕ) : ℕ :=
  if i < 38 then (if i ≤ 18 then (if i ≤ 9 then (if i ≤ 4 then (if i ≤ 2 then (if i ≤ 1 then (if i ≤ 0 then 3331 else 3172) else 3021) else (if i ≤ 3 then 2877 else 2740)) else (if i ≤ 7 then (if i ≤ 6 then (if i ≤ 5 then 2609 else 2485) else 2367) else (if i ≤ 8 then 2254 else 2147))) else (if i ≤ 14 then (if i ≤ 12 then (if i ≤ 11 then (if i ≤ 10 then 2044 else 1947) else 1854) else (if i ≤ 13 then 1766 else 1682)) else (if i ≤ 16 then (if i ≤ 15 then 1602 else 1525) else (if i ≤ 17 then 1453 else 1384)))) else (if i ≤ 28 then (if i ≤ 23 then (if i ≤ 21 then (if i ≤ 20 then (if i ≤ 19 then 1318 else 1255) else 1195) else (if i ≤ 22 then 1138 else 1084)) else (if i ≤ 26 then (if i ≤ 25 then (if i ≤ 24 then 1032 else 983) else 936) else (if i ≤ 27 then 892 else 849))) else (if i ≤ 33 then (if i ≤ 31 then (if i ≤ 30 then (if i ≤ 29 then 809 else 770) else 734) else (if i ≤ 32 then 699 else 665)) else (if i ≤ 35 then (if i ≤ 34 then 634 else 603) else (if i ≤ 36 then 575 else 547))))) else 0

def aNum_t263 (i : ℕ) : ℕ := bNum_t263 i - 1

def cLo_t263 (i : ℕ) : ℕ :=
  if i < 38 then (if i ≤ 18 then (if i ≤ 9 then (if i ≤ 4 then (if i ≤ 2 then (if i ≤ 1 then (if i ≤ 0 then 14990 else 15737) else 16521) else (if i ≤ 3 then 17344 else 18208)) else (if i ≤ 7 then (if i ≤ 6 then (if i ≤ 5 then 19115 else 20068) else 21068) else (if i ≤ 8 then 22118 else 23220))) else (if i ≤ 14 then (if i ≤ 12 then (if i ≤ 11 then (if i ≤ 10 then 24377 else 25592) else 26868) else (if i ≤ 13 then 28207 else 29613)) else (if i ≤ 16 then (if i ≤ 15 then 31089 else 32639) else (if i ≤ 17 then 34266 else 35974)))) else (if i ≤ 28 then (if i ≤ 23 then (if i ≤ 21 then (if i ≤ 20 then (if i ≤ 19 then 37767 else 39650) else 41626) else (if i ≤ 22 then 43701 else 45879)) else (if i ≤ 26 then (if i ≤ 25 then (if i ≤ 24 then 48166 else 50567) else 53088) else (if i ≤ 27 then 55734 else 58512))) else (if i ≤ 33 then (if i ≤ 31 then (if i ≤ 30 then (if i ≤ 29 then 61429 else 64491) else 67706) else (if i ≤ 32 then 71081 else 74625)) else (if i ≤ 35 then (if i ≤ 34 then 78345 else 82251) else (if i ≤ 36 then 86352 else 90657))))) else 0

def cHi_t263 (i : ℕ) : ℕ :=
  if i < 38 then (if i ≤ 18 then (if i ≤ 9 then (if i ≤ 4 then (if i ≤ 2 then (if i ≤ 1 then (if i ≤ 0 then 14991 else 15739) else 16524) else (if i ≤ 3 then 17349 else 18215)) else (if i ≤ 7 then (if i ≤ 6 then (if i ≤ 5 then 19124 else 20078) else 21080) else (if i ≤ 8 then 22132 else 23236))) else (if i ≤ 14 then (if i ≤ 12 then (if i ≤ 11 then (if i ≤ 10 then 24395 else 25612) else 26890) else (if i ≤ 13 then 28232 else 29640)) else (if i ≤ 16 then (if i ≤ 15 then 31119 else 32671) else (if i ≤ 17 then 34301 else 36012)))) else (if i ≤ 28 then (if i ≤ 23 then (if i ≤ 21 then (if i ≤ 20 then (if i ≤ 19 then 37808 else 39694) else 41674) else (if i ≤ 22 then 43753 else 45935)) else (if i ≤ 26 then (if i ≤ 25 then (if i ≤ 24 then 48226 else 50632) else 53158) else (if i ≤ 27 then 55809 else 58593))) else (if i ≤ 33 then (if i ≤ 31 then (if i ≤ 30 then (if i ≤ 29 then 61516 else 64584) else 67805) else (if i ≤ 32 then 71187 else 74738)) else (if i ≤ 35 then (if i ≤ 34 then 78466 else 82380) else (if i ≤ 36 then 86489 else 90803))))) else 0

def mClust_t263 (i : ℕ) : ℕ := if i = 0 then 101 else 10

lemma bNum_step_lt_aNum_t263 : ∀ i : Fin 37, bNum_t263 (i.val + 1) < aNum_t263 i.val := by
  decide

lemma aNum_pos_t263 : ∀ i : Fin 38, 0 < aNum_t263 i.val := by
  decide

lemma bNum_le_geom_t263 : ∀ i : Fin 38, 21 ^ i.val * bNum_t263 i.val ≤ 3331 * 20 ^ i.val := by
  decide

lemma cLo_step_t263 : ∀ i : Fin 37, 100000 * cLo_t263 (i.val + 1) ≤ cLo_t263 i.val * 104986 := by
  decide

lemma cHi_step_t263 : ∀ i : Fin 37, cHi_t263 i.val * 104987 ≤ 100000 * cHi_t263 (i.val + 1) := by
  decide

lemma bNum_lt_aNum_of_lt_t263 {i j : ℕ} (hij : i < j) (hj : j < 38) :
    bNum_t263 j < aNum_t263 i := by
  induction j with
  | zero => omega
  | succ k ih =>
    have hstep : bNum_t263 (k + 1) < aNum_t263 k := bNum_step_lt_aNum_t263 ⟨k, by omega⟩
    by_cases hik : i = k
    · subst hik; exact hstep
    · have hk : bNum_t263 k < aNum_t263 i := ih (by omega) (by omega)
      have ha : aNum_t263 k ≤ bNum_t263 k := Nat.sub_le _ _
      omega

lemma aNum_anti_t263 {i j : ℕ} (hij : i ≤ j) (hj : j < 38) :
    aNum_t263 j ≤ aNum_t263 i := by
  rcases eq_or_lt_of_le hij with rfl | hlt
  · exact le_rfl
  · have h := bNum_lt_aNum_of_lt_t263 hlt hj
    have ha : aNum_t263 j ≤ bNum_t263 j := Nat.sub_le _ _
    omega

lemma R0_bounds_t263 :
    (14990 : ℝ) / 10000 ≤ (250 / 249 : ℝ) ^ 101 ∧
    (250 / 249 : ℝ) ^ 101 ≤ (14991 : ℝ) / 10000 := by
  constructor <;> norm_num

lemma R1_bounds_t263 :
    (104986 : ℝ) / 100000 ≤ (206 / 205 : ℝ) ^ 10 ∧
    (206 / 205 : ℝ) ^ 10 ≤ (104987 : ℝ) / 100000 := by
  constructor <;> norm_num

lemma cumR_bounds_t263 (i : ℕ) (hi : i < 38) :
    (cLo_t263 i : ℝ) / 10000 ≤ (250 / 249 : ℝ) ^ 101 * ((206 / 205 : ℝ) ^ 10) ^ i ∧
    (250 / 249 : ℝ) ^ 101 * ((206 / 205 : ℝ) ^ 10) ^ i ≤ (cHi_t263 i : ℝ) / 10000 := by
  induction i with
  | zero =>
    simp only [pow_zero, mul_one]
    change (14990 : ℝ) / 10000 ≤ _ ∧ _ ≤ (14991 : ℝ) / 10000
    exact R0_bounds_t263
  | succ k ih =>
    obtain ⟨hlo, hhi⟩ := ih (by omega)
    obtain ⟨hrlo, hrhi⟩ := R1_bounds_t263
    have hsl : (100000 : ℝ) * (cLo_t263 (k + 1) : ℝ) ≤ (cLo_t263 k : ℝ) * 104986 := by
      exact_mod_cast cLo_step_t263 ⟨k, by omega⟩
    have hsh : (cHi_t263 k : ℝ) * 104987 ≤ (100000 : ℝ) * (cHi_t263 (k + 1) : ℝ) := by
      exact_mod_cast cHi_step_t263 ⟨k, by omega⟩
    rw [pow_succ ((206 / 205 : ℝ) ^ 10) k, ← mul_assoc]
    constructor
    · calc (cLo_t263 (k + 1) : ℝ) / 10000
          ≤ ((cLo_t263 k : ℝ) / 10000) * ((104986 : ℝ) / 100000) := by linarith
        _ ≤ ((250 / 249 : ℝ) ^ 101 * ((206 / 205 : ℝ) ^ 10) ^ k) * ((206 / 205 : ℝ) ^ 10) := by
            gcongr
    · calc ((250 / 249 : ℝ) ^ 101 * ((206 / 205 : ℝ) ^ 10) ^ k) * ((206 / 205 : ℝ) ^ 10)
          ≤ ((cHi_t263 k : ℝ) / 10000) * ((104987 : ℝ) / 100000) := by gcongr
        _ ≤ (cHi_t263 (k + 1) : ℝ) / 10000 := by linarith

lemma cumR_le_tail_bound_t263 (i : ℕ) (hi : i < 38) :
    (250 / 249 : ℝ) ^ 101 * ((206 / 205 : ℝ) ^ 10) ^ i ≤ 10000 / (2 * (bNum_t263 i : ℝ)) := by
  have hbpos : (0 : ℝ) < (bNum_t263 i : ℝ) := by
    have ha : 0 < bNum_t263 i - 1 := aNum_pos_t263 ⟨i, hi⟩
    exact_mod_cast (show 0 < bNum_t263 i by omega)
  have hR0 : (250 / 249 : ℝ) ^ 101 ≤ 10000 / 6662 := by
    have h := R0_bounds_t263.2
    linarith
  have hR1 : (206 / 205 : ℝ) ^ 10 ≤ 21 / 20 := by
    have h := R1_bounds_t263.2
    linarith
  have hgeom : (21 : ℝ) ^ i * (bNum_t263 i : ℝ) ≤ 3331 * (20 : ℝ) ^ i := by
    exact_mod_cast bNum_le_geom_t263 ⟨i, hi⟩
  have h1 : (250 / 249 : ℝ) ^ 101 * ((206 / 205 : ℝ) ^ 10) ^ i ≤
      (10000 / 6662 : ℝ) * (21 / 20 : ℝ) ^ i := by
    gcongr
  have h2 : (10000 / 6662 : ℝ) * (21 / 20 : ℝ) ^ i ≤ 10000 / (2 * (bNum_t263 i : ℝ)) := by
    rw [div_pow, le_div_iff₀ (by positivity)]
    have h20 : (0 : ℝ) < (20 : ℝ) ^ i := by positivity
    calc (10000 / 6662 : ℝ) * ((21 : ℝ) ^ i / (20 : ℝ) ^ i) * (2 * (bNum_t263 i : ℝ))
        = (10000 / 3331 : ℝ) * (((21 : ℝ) ^ i * (bNum_t263 i : ℝ)) / (20 : ℝ) ^ i) := by ring
      _ ≤ (10000 / 3331 : ℝ) * ((3331 * (20 : ℝ) ^ i) / (20 : ℝ) ^ i) := by
          gcongr
      _ = 10000 := by field_simp
  exact le_trans h1 h2

/-! ### Part 2: Computable integer sums for `T2` and `T4` -/

def iMaxLoop_t263 (s_a : ℕ) : ℕ → ℕ → ℕ
  | 0, cur => cur
  | fuel + 1, cur =>
    let nxt := cur + 1
    if nxt < 38 ∧ 10000 ≤ s_a + 3 * aNum_t263 nxt then
      iMaxLoop_t263 s_a fuel nxt
    else cur

def iMax_t263 (j_last s_a : ℕ) : ℕ :=
  iMaxLoop_t263 s_a (38 - j_last) j_last

def tailInt_t263 (j_last s_a : ℕ) : ℕ :=
  let im := iMax_t263 j_last s_a
  if im = j_last then 0 else cLo_t263 im - cHi_t263 j_last

lemma iMaxLoop_spec_t263 (s_a : ℕ) (fuel cur : ℕ) (hcur : cur < 38) :
    cur ≤ iMaxLoop_t263 s_a fuel cur ∧
    iMaxLoop_t263 s_a fuel cur < 38 ∧
    ∀ i : ℕ, cur < i → i ≤ iMaxLoop_t263 s_a fuel cur → 10000 ≤ s_a + 3 * aNum_t263 i := by
  induction fuel generalizing cur with
  | zero =>
    simp only [iMaxLoop_t263]
    refine ⟨le_rfl, hcur, fun i h1 h2 => by omega⟩
  | succ f ih =>
    unfold iMaxLoop_t263
    dsimp only
    split_ifs with h
    · obtain ⟨h1, h2, h3⟩ := ih (cur + 1) h.1
      refine ⟨by omega, h2, fun i hi1 hi2 => ?_⟩
      by_cases heq : i = cur + 1
      · subst heq; exact h.2
      · exact h3 i (by omega) hi2
    · refine ⟨le_rfl, hcur, fun i h1 h2 => by omega⟩

lemma iMax_spec_t263 (j_last s_a : ℕ) (hj : j_last < 38) :
    j_last ≤ iMax_t263 j_last s_a ∧
    iMax_t263 j_last s_a < 38 ∧
    ∀ i : ℕ, j_last < i → i ≤ iMax_t263 j_last s_a → 10000 ≤ s_a + 3 * aNum_t263 i :=
  iMaxLoop_spec_t263 s_a (38 - j_last) j_last hj

def sumIcoAux_t263 (f : ℕ → ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, lo, len => if len = 0 then 0 else f lo
  | fuel + 1, lo, len =>
    if len = 0 then 0
    else if len = 1 then f lo
    else
      let half := len / 2
      sumIcoAux_t263 f fuel lo half + sumIcoAux_t263 f fuel (lo + half) (len - half)

def sumIco_t263 (lo hi : ℕ) (f : ℕ → ℕ) : ℕ :=
  sumIcoAux_t263 f 6 lo (hi - lo)

lemma sumIcoAux_eq_finset_t263 (f : ℕ → ℕ) (fuel lo len : ℕ) (hlen : len ≤ 2 ^ fuel) :
    (sumIcoAux_t263 f fuel lo len : ℝ) = ∑ i ∈ Finset.Ico lo (lo + len), (f i : ℝ) := by
  induction fuel generalizing lo len with
  | zero =>
    unfold sumIcoAux_t263
    split_ifs with h0
    · subst h0; simp
    · have h1 : len = 1 := by simp at hlen; omega
      subst h1; simp
  | succ k ih =>
    unfold sumIcoAux_t263
    dsimp only
    split_ifs with h0 h1
    · subst h0; simp
    · subst h1; simp
    · have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
      have hhalf : len / 2 ≤ 2 ^ k := by omega
      have hrem : len - len / 2 ≤ 2 ^ k := by omega
      rw [Nat.cast_add, ih lo (len / 2) hhalf, ih (lo + len / 2) (len - len / 2) hrem]
      have hadd : lo + len / 2 + (len - len / 2) = lo + len := by omega
      rw [hadd, Finset.sum_Ico_consecutive _ (by omega) (by omega)]

lemma sumIco_eq_finset_t263 (lo hi : ℕ) (hhi : hi - lo ≤ 64) (f : ℕ → ℕ) :
    (sumIco_t263 lo hi f : ℝ) = ∑ i ∈ Finset.Ico lo hi, (f i : ℝ) := by
  unfold sumIco_t263
  by_cases hle : lo ≤ hi
  · rw [sumIcoAux_eq_finset_t263 f 6 lo (hi - lo) (by norm_num; omega), Nat.add_sub_cancel' hle]
  · have h0 : hi - lo = 0 := by omega
    rw [h0, sumIcoAux_eq_finset_t263 f 6 lo 0 (by norm_num),
        Finset.Ico_eq_empty_of_le (by omega), Finset.Ico_eq_empty_of_le (by omega)]

lemma sumIco_eq_fin38_filter_t263 (lo : ℕ) (f : ℕ → ℕ) :
    (sumIco_t263 lo 38 f : ℝ) =
      ∑ j ∈ Finset.univ.filter (fun j : Fin 38 => lo ≤ j.val), (f j.val : ℝ) := by
  rw [sumIco_eq_finset_t263 lo 38 (by omega)]
  refine Finset.sum_bij (fun k hk => ⟨k, (Finset.mem_Ico.mp hk).2⟩) ?_ ?_ ?_ ?_
  · intro k hk
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_Ico.mp hk).1⟩
  · intro k1 _ k2 _ heq; exact congrArg Fin.val heq
  · intro j hj
    exact ⟨j.val, Finset.mem_Ico.mpr ⟨(Finset.mem_filter.mp hj).2, j.isLt⟩, Fin.ext rfl⟩
  · intro k _; rfl

def sT2_00_t263 : ℕ := tailInt_t263 0 (2 * aNum_t263 0)

def sT2_0j_t263 : ℕ :=
  sumIco_t263 1 38 fun j2 => tailInt_t263 j2 (aNum_t263 0 + aNum_t263 j2)

def sT2_jj_t263 : ℕ :=
  sumIco_t263 1 38 fun j1 =>
    sumIco_t263 (j1 + 1) 38 fun j2 => tailInt_t263 j2 (aNum_t263 j1 + aNum_t263 j2)

def sT4_00_t263 : ℕ :=
  sumIco_t263 1 38 fun j3 =>
    if 2 * bNum_t263 0 + 3 * bNum_t263 j3 < 10000 then
      sumIco_t263 (j3 + 1) 38 fun j4 =>
        tailInt_t263 j4 (2 * aNum_t263 0 + aNum_t263 j3 + aNum_t263 j4)
    else 0

def sT4_one_t263 (j1 : ℕ) : ℕ :=
  sumIco_t263 (j1 + 1) 38 fun j2 =>
    sumIco_t263 (j2 + 1) 38 fun j3 =>
      if bNum_t263 j1 + bNum_t263 j2 + 3 * bNum_t263 j3 < 10000 then
        sumIco_t263 (j3 + 1) 38 fun j4 =>
          tailInt_t263 j4 (aNum_t263 j1 + aNum_t263 j2 + aNum_t263 j3 + aNum_t263 j4)
      else 0

def sT4_0_t263 : ℕ := sT4_one_t263 0

def sT4_j_t263 : ℕ := sumIco_t263 1 6 sT4_one_t263

lemma sT2_00_val_t263 : sT2_00_t263 = 28710 := by decide
lemma sT2_0j_val_t263 : sT2_0j_t263 = 169392 := by decide
lemma sT2_jj_val_t263 : sT2_jj_t263 = 411410 := by decide
lemma sT4_00_val_t263 : sT4_00_t263 = 1213532 := by decide
lemma sT4_0_val_t263 : sT4_0_t263 = 17093342 := by decide
lemma sT4_one_1_val_t263 : sT4_one_t263 1 = 14196558 := by decide
lemma sT4_one_2_val_t263 : sT4_one_t263 2 = 12718642 := by decide
lemma sT4_one_3_val_t263 : sT4_one_t263 3 = 10701768 := by decide
lemma sT4_one_4_val_t263 : sT4_one_t263 4 = 9021641 := by decide
lemma sT4_one_5_val_t263 : sT4_one_t263 5 = 7286595 := by decide

lemma sT4_j_val_t263 : sT4_j_t263 = 53925204 := by
  have h : sT4_j_t263 = (sT4_one_t263 1 + sT4_one_t263 2) +
      (sT4_one_t263 3 + (sT4_one_t263 4 + sT4_one_t263 5)) := by
    simp [sT4_j_t263, sumIco_t263, sumIcoAux_t263]
  rw [h, sT4_one_1_val_t263, sT4_one_2_val_t263, sT4_one_3_val_t263,
      sT4_one_4_val_t263, sT4_one_5_val_t263]

lemma numeric_lb_gt_t263 :
    (1793 : ℝ) / 1000 <
      1 + ((101 * 100 / 2 : ℝ) * (1 / 250 : ℝ) ^ 2 * (sT2_00_t263 : ℝ) +
           (101 : ℝ) * (1 / 250 : ℝ) * ((10 : ℝ) * (1 / 206 : ℝ)) * (sT2_0j_t263 : ℝ) +
           ((10 : ℝ) * (1 / 206 : ℝ)) ^ 2 * (sT2_jj_t263 : ℝ) +
           (101 * 100 / 2 : ℝ) * (1 / 250 : ℝ) ^ 2 * ((10 : ℝ) * (1 / 206 : ℝ)) ^ 2 * (sT4_00_t263 : ℝ) +
           (101 : ℝ) * (1 / 250 : ℝ) * ((10 : ℝ) * (1 / 206 : ℝ)) ^ 3 * (sT4_0_t263 : ℝ) +
           ((10 : ℝ) * (1 / 206 : ℝ)) ^ 4 * (sT4_j_t263 : ℝ)) / 10000 := by
  rw [sT2_00_val_t263, sT2_0j_val_t263, sT2_jj_val_t263,
      sT4_00_val_t263, sT4_0_val_t263, sT4_j_val_t263]
  norm_num

/-! ### Part 3: Primes in `[D^a, D^b]` via Bertrand's postulate -/

lemma exists_primes_in_Ioc_nat_t263 (N : ℕ) (hN : 1 ≤ N) :
    ∀ k : ℕ, ∃ S : Finset ℕ, S.card = k ∧ ∀ p ∈ S, p.Prime ∧ N < p ∧ p ≤ 2 ^ k * N := by
  intro k
  induction k with
  | zero =>
    exact ⟨∅, rfl, fun p hp => absurd hp (Finset.notMem_empty p)⟩
  | succ k ih =>
    obtain ⟨S, hcard, hS⟩ := ih
    have hpos : 2 ^ k * N ≠ 0 := by positivity
    obtain ⟨q, hq_prime, hq_gt, hq_le⟩ := Nat.exists_prime_lt_and_le_two_mul (2 ^ k * N) hpos
    have hq_not : q ∉ S := fun hm => by
      have := (hS q hm).2.2
      omega
    refine ⟨insert q S, by rw [Finset.card_insert_of_notMem hq_not, hcard], fun p hp => ?_⟩
    rcases Finset.mem_insert.mp hp with rfl | hpS
    · refine ⟨hq_prime, ?_, ?_⟩
      · have h1 : N ≤ 2 ^ k * N := Nat.le_mul_of_pos_left N (by positivity)
        omega
      · calc p ≤ 2 * (2 ^ k * N) := hq_le
          _ = 2 ^ (k + 1) * N := by ring
    · obtain ⟨hp1, hp2, hp3⟩ := hS p hpS
      refine ⟨hp1, hp2, ?_⟩
      calc p ≤ 2 ^ k * N := hp3
        _ ≤ 2 * (2 ^ k * N) := by omega
        _ = 2 ^ (k + 1) * N := by ring

lemma exists_primes_in_Icc_t263 (a b : ℝ) (ha : 0 < a) (hab : a < b) (m : ℕ) :
    ∃ D1 : ℝ, 1 < D1 ∧ ∀ D : ℝ, D1 ≤ D →
      ∃ S : Finset ℕ, S.card = m ∧ ∀ p ∈ S, p.Prime ∧ D ^ a ≤ (p : ℝ) ∧ (p : ℝ) ≤ D ^ b := by
  have hba : 0 < b - a := sub_pos.mpr hab
  set D1 : ℝ := max 2 (max ((2 : ℝ) ^ (1 / a)) (((2 : ℝ) ^ (m + 1)) ^ (1 / (b - a)))) with hD1_def
  have hD1_gt : 1 < D1 := by
    have : (2 : ℝ) ≤ D1 := le_max_left _ _
    linarith
  refine ⟨D1, hD1_gt, fun D hD => ?_⟩
  have hD_pos : 0 < D := by linarith
  have hDa_ge : (2 : ℝ) ≤ D ^ a := by
    have h1 : (2 : ℝ) ^ (1 / a) ≤ D := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hD
    have h2 : ((2 : ℝ) ^ (1 / a)) ^ a ≤ D ^ a := Real.rpow_le_rpow (by positivity) h1 ha.le
    rwa [← Real.rpow_mul (by norm_num), one_div_mul_cancel ha.ne', Real.rpow_one] at h2
  have hDba_ge : (2 : ℝ) ^ (m + 1) ≤ D ^ (b - a) := by
    have h1 : ((2 : ℝ) ^ (m + 1)) ^ (1 / (b - a)) ≤ D :=
      le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hD
    have h2 : (((2 : ℝ) ^ (m + 1)) ^ (1 / (b - a))) ^ (b - a) ≤ D ^ (b - a) :=
      Real.rpow_le_rpow (by positivity) h1 hba.le
    rwa [← Real.rpow_mul (by positivity), one_div_mul_cancel hba.ne', Real.rpow_one] at h2
  set N : ℕ := Nat.ceil (D ^ a) with hN_def
  have hN_ge : D ^ a ≤ (N : ℝ) := Nat.le_ceil (D ^ a)
  have hN_ge1 : 1 ≤ N := by
    have : (1 : ℝ) < (N : ℝ) := by linarith
    exact_mod_cast this.le
  have hN_le : (N : ℝ) ≤ 2 * D ^ a := by
    have hlt : (N : ℝ) < D ^ a + 1 := Nat.ceil_lt_add_one (by positivity)
    linarith
  obtain ⟨S, hcard, hS⟩ := exists_primes_in_Ioc_nat_t263 N hN_ge1 m
  refine ⟨S, hcard, fun p hp => ?_⟩
  obtain ⟨hp_prime, hp_gt, hp_le⟩ := hS p hp
  refine ⟨hp_prime, ?_, ?_⟩
  · have : (N : ℝ) < (p : ℝ) := by exact_mod_cast hp_gt
    linarith
  · have hp_le' : (p : ℝ) ≤ (2 : ℝ) ^ m * (N : ℝ) := by exact_mod_cast hp_le
    calc (p : ℝ) ≤ (2 : ℝ) ^ m * (N : ℝ) := hp_le'
      _ ≤ (2 : ℝ) ^ m * (2 * D ^ a) := by gcongr
      _ = (2 : ℝ) ^ (m + 1) * D ^ a := by ring
      _ ≤ D ^ (b - a) * D ^ a := by gcongr
      _ = D ^ ((b - a) + a) := (Real.rpow_add hD_pos _ _).symm
      _ = D ^ b := by ring_nf

/-! ### Part 4: Telescoping identity and Rosser upper-set lemmas -/

lemma prod_inv_mul_g_sum_t263 (S : Finset ℕ) (g : ℕ → ℝ) (hg : ∀ p ∈ S, g p ≠ 1) :
    ∑ q ∈ S, (∏ p ∈ S.filter (fun p => q ≤ p), (1 - g p)⁻¹) * g q =
      (∏ p ∈ S, (1 - g p)⁻¹) - 1 := by
  induction S using Finset.induction_on_min with
  | empty => simp
  | insert a s ha ih =>
    have has : a ∉ s := fun hm => lt_irrefl a (ha a hm)
    have hgs : ∀ p ∈ s, g p ≠ 1 := fun p hp => hg p (Finset.mem_insert_of_mem hp)
    have hga : 1 - g a ≠ 0 := sub_ne_zero.mpr (Ne.symm (hg a (Finset.mem_insert_self a s)))
    have hfa : (insert a s).filter (fun p => a ≤ p) = insert a s := by
      apply Finset.filter_true_of_mem
      intro p hp
      rcases Finset.mem_insert.mp hp with rfl | hps
      · exact le_rfl
      · exact (ha p hps).le
    have hfq : ∀ q ∈ s, (insert a s).filter (fun p => q ≤ p) = s.filter (fun p => q ≤ p) := by
      intro q hq
      rw [Finset.filter_insert, if_neg (not_le.mpr (ha q hq))]
    rw [Finset.sum_insert has, hfa, Finset.prod_insert has]
    have hsum : ∑ q ∈ s, (∏ p ∈ (insert a s).filter (fun p => q ≤ p), (1 - g p)⁻¹) * g q =
        ∑ q ∈ s, (∏ p ∈ s.filter (fun p => q ≤ p), (1 - g p)⁻¹) * g q := by
      apply Finset.sum_congr rfl
      intro q hq
      rw [hfq q hq]
    rw [hsum, ih hgs]
    have hcomb : (1 - g a)⁻¹ * g a + 1 = (1 - g a)⁻¹ := by
      field_simp
      ring
    calc (1 - g a)⁻¹ * (∏ p ∈ s, (1 - g p)⁻¹) * g a + ((∏ p ∈ s, (1 - g p)⁻¹) - 1)
        = (∏ p ∈ s, (1 - g p)⁻¹) * ((1 - g a)⁻¹ * g a + 1) - 1 := by ring
      _ = (∏ p ∈ s, (1 - g p)⁻¹) * (1 - g a)⁻¹ - 1 := by rw [hcomb]
      _ = (1 - g a)⁻¹ * (∏ p ∈ s, (1 - g p)⁻¹) - 1 := by ring

lemma rosserUpper_pair_t263 (D : ℝ) (p1 p2 : ℕ) (h12 : p2 < p1) (hp1 : (p1 : ℝ) ^ 3 < D) :
    rosserUpper118TwoI D {p1, p2} := by
  intro q hq hodd
  rcases Finset.mem_insert.mp hq with rfl | hq2
  · have hf : ({q, p2} : Finset ℕ).filter (fun p => q < p) = ∅ := by
      apply Finset.filter_false_of_mem
      intro p hp
      rcases Finset.mem_insert.mp hp with rfl | hp2
      · exact lt_irrefl _
      · rw [Finset.mem_singleton.mp hp2]; exact not_lt.mpr h12.le
    rw [hf, Finset.prod_empty]
    simpa using hp1
  · rw [Finset.mem_singleton.mp hq2] at hodd
    have hf : ({p1, p2} : Finset ℕ).filter (fun p => p2 ≤ p) = {p1, p2} := by
      apply Finset.filter_true_of_mem
      intro p hp
      rcases Finset.mem_insert.mp hp with rfl | hp2
      · exact h12.le
      · rw [Finset.mem_singleton.mp hp2]
    rw [hf, Finset.card_pair (Nat.ne_of_gt h12)] at hodd
    exact absurd hodd (by decide)

lemma rosserUpper_quad_t263 (D : ℝ) (p1 p2 p3 p4 : ℕ)
    (h12 : p2 < p1) (h23 : p3 < p2) (h34 : p4 < p3)
    (hp1 : (p1 : ℝ) ^ 3 < D) (hp3 : (p1 : ℝ) * (p2 : ℝ) * (p3 : ℝ) ^ 3 < D) :
    rosserUpper118TwoI D {p1, p2, p3, p4} := by
  have h13 : p3 < p1 := lt_trans h23 h12
  have h14 : p4 < p1 := lt_trans h34 h13
  have h24 : p4 < p2 := lt_trans h34 h23
  intro q hq hodd
  simp only [Finset.mem_insert, Finset.mem_singleton] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · have hf : ({q, p2, p3, p4} : Finset ℕ).filter (fun p => q < p) = ∅ := by
      apply Finset.filter_false_of_mem
      intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl | rfl <;> omega
    rw [hf, Finset.prod_empty]
    simpa using hp1
  · have hf : ({p1, q, p3, p4} : Finset ℕ).filter (fun p => q ≤ p) = {p1, q} := by
      ext p; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]; omega
    rw [hf, Finset.card_pair (Nat.ne_of_gt h12)] at hodd
    exact absurd hodd (by decide)
  · have hf : ({p1, p2, q, p4} : Finset ℕ).filter (fun p => q < p) = {p1, p2} := by
      ext p; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]; omega
    rw [hf, Finset.prod_pair (Nat.ne_of_gt h12)]
    push_cast
    exact hp3
  · have hf : ({p1, p2, p3, q} : Finset ℕ).filter (fun p => q ≤ p) = {p1, p2, p3, q} := by
      ext p; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]; omega
    have hcard : ({p1, p2, p3, q} : Finset ℕ).card = 4 := by
      rw [Finset.card_insert_of_notMem (by simp; omega),
          Finset.card_insert_of_notMem (by simp; omega),
          Finset.card_pair (Nat.ne_of_gt h34)]
    rw [hf, hcard] at hodd
    exact absurd hodd (by decide)

/-! ### Part 5: Main disproof of `leaf118TwoB_buchstab_sum` -/

open Classical in
theorem leaf118TwoB_buchstab_sum_false_t263 :
    ¬ (∀ (K : ℝ), 0 < K → ∀ (ε : ℝ), 0 < ε →
      ∃ D0 : ℝ, ∀ D : ℝ, D0 ≤ D → ∀ PP : Finset ℕ,
        (∀ p ∈ PP, p.Prime ∧ (p : ℝ) < Real.sqrt D) →
        ∀ g : ℕ → ℝ, (∀ p ∈ PP, 0 ≤ g p ∧ g p < 1) →
        (∀ w : ℝ, 2 ≤ w → w < Real.sqrt D →
          ∏ p ∈ PP.filter (fun p : ℕ => w ≤ (p : ℝ)), (1 - g p)⁻¹ ≤
            Real.log (Real.sqrt D) / Real.log w * (1 + K / Real.log w)) →
        ∏ p ∈ PP, (1 - g p) +
          ∑ q ∈ PP, (∏ p ∈ PP.filter (fun p => p < q), (1 - g p)) * g q *
            ∑ T ∈ (PP.filter (fun p => q < p)).powerset.filter (fun T => rosserUpper118TwoI D T ∧
              Even T.card ∧ D ≤ ((∏ p ∈ T, p : ℕ) : ℝ) * (q : ℝ) ^ 3), ∏ p ∈ T, g p ≤
          (∏ p ∈ PP, (1 - g p)) * (Real.exp Real.eulerMascheroniConstant + ε)) := by
  intro hmain
  obtain ⟨D0, hD0⟩ := hmain 1 (by norm_num) (1 / 100 : ℝ) (by norm_num)
  -- For each of the 38 clusters, get threshold D1 i from Bertrand's postulate
  have hclust : ∀ i : Fin 38, ∃ D1 : ℝ, 1 < D1 ∧ ∀ D : ℝ, D1 ≤ D →
      ∃ S : Finset ℕ, S.card = mClust_t263 i.val ∧
        ∀ p ∈ S, p.Prime ∧
          D ^ ((aNum_t263 i.val : ℝ) / 10000) ≤ (p : ℝ) ∧
          (p : ℝ) ≤ D ^ ((bNum_t263 i.val : ℝ) / 10000) := by
    intro i
    have ha_pos : (0 : ℝ) < (aNum_t263 i.val : ℝ) / 10000 := by
      have h := aNum_pos_t263 i
      positivity
    have hab : (aNum_t263 i.val : ℝ) / 10000 < (bNum_t263 i.val : ℝ) / 10000 := by
      have ha : 0 < bNum_t263 i.val - 1 := aNum_pos_t263 i
      have hb : aNum_t263 i.val < bNum_t263 i.val := by
        unfold aNum_t263; omega
      have hbr : (aNum_t263 i.val : ℝ) < (bNum_t263 i.val : ℝ) := by exact_mod_cast hb
      linarith
    exact exists_primes_in_Icc_t263 _ _ ha_pos hab (mClust_t263 i.val)
  choose D1 hD1_gt hD1_ex using hclust
  set D : ℝ := max D0 (max 2 (∑ i : Fin 38, D1 i)) with hD_def
  have hD_ge_D0 : D0 ≤ D := le_max_left _ _
  have hD_ge_2 : 2 ≤ D := le_trans (le_max_left _ _) (le_max_right _ _)
  have hD_gt_1 : 1 < D := by linarith
  have hD_pos : 0 < D := by linarith
  have hD_ge_D1 : ∀ i : Fin 38, D1 i ≤ D := fun i => by
    have hsum : D1 i ≤ ∑ j : Fin 38, D1 j :=
      Finset.single_le_sum (fun j _ => by linarith [hD1_gt j]) (Finset.mem_univ i)
    exact le_trans hsum (le_trans (le_max_right _ _) (le_max_right _ _))
  choose A hA_card hA_prop using fun i : Fin 38 => hD1_ex i D (hD_ge_D1 i)
  -- Ordering and disjointness of clusters A i
  have hA_ord : ∀ (i j : Fin 38), i < j → ∀ p ∈ A i, ∀ q ∈ A j, q < p := by
    intro i j hij p hp q hq
    have hba : bNum_t263 j.val < aNum_t263 i.val := bNum_lt_aNum_of_lt_t263 hij j.isLt
    have hbar : (bNum_t263 j.val : ℝ) / 10000 < (aNum_t263 i.val : ℝ) / 10000 := by
      have : (bNum_t263 j.val : ℝ) < (aNum_t263 i.val : ℝ) := by exact_mod_cast hba
      linarith
    have hlt : (q : ℝ) < (p : ℝ) := calc
      (q : ℝ) ≤ D ^ ((bNum_t263 j.val : ℝ) / 10000) := (hA_prop j q hq).2.2
      _ < D ^ ((aNum_t263 i.val : ℝ) / 10000) := Real.rpow_lt_rpow_of_exponent_lt hD_gt_1 hbar
      _ ≤ (p : ℝ) := (hA_prop i p hp).2.1
    exact_mod_cast hlt
  have hA_disj : ∀ (i j : Fin 38), i ≠ j → Disjoint (A i) (A j) := by
    intro i j hne
    rw [Finset.disjoint_left]
    intro p hpi hpj
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact lt_irrefl p (hA_ord i j hlt p hpi p hpj)
    · exact lt_irrefl p (hA_ord j i hgt p hpj p hpi)
  -- Define PP and g
  set PP : Finset ℕ := Finset.univ.biUnion A with hPP_def
  set g : ℕ → ℝ := fun p => if p ∈ A 0 then (1 : ℝ) / 250 else (1 : ℝ) / 206 with hg_def
  -- Verify hypothesis 1: primes < sqrt D
  have hPP : ∀ p ∈ PP, p.Prime ∧ (p : ℝ) < Real.sqrt D := by
    intro p hp
    rw [hPP_def, Finset.mem_biUnion] at hp
    obtain ⟨i, _, hpi⟩ := hp
    refine ⟨(hA_prop i p hpi).1, ?_⟩
    have hb_le : bNum_t263 i.val ≤ 3331 := by
      by_cases hi0 : i.val = 0
      · rw [hi0]; decide
      · have h := bNum_lt_aNum_of_lt_t263 (Nat.pos_of_ne_zero hi0) i.isLt
        have : aNum_t263 0 = 3330 := by decide
        omega
    have hbr : (bNum_t263 i.val : ℝ) / 10000 < 1 / 2 := by
      have : (bNum_t263 i.val : ℝ) ≤ 3331 := by exact_mod_cast hb_le
      linarith
    rw [Real.sqrt_eq_rpow]
    calc (p : ℝ) ≤ D ^ ((bNum_t263 i.val : ℝ) / 10000) := (hA_prop i p hpi).2.2
      _ < D ^ (1 / 2 : ℝ) := Real.rpow_lt_rpow_of_exponent_lt hD_gt_1 hbr
  -- Verify hypothesis 2: 0 ≤ g p < 1
  have hg : ∀ p ∈ PP, 0 ≤ g p ∧ g p < 1 := by
    intro p _
    dsimp only [g]
    split_ifs <;> norm_num
  -- Helper: cluster product ∏ p ∈ A j, (1 - g p)⁻¹
  have hprod_A : ∀ j : Fin 38,
      ∏ p ∈ A j, (1 - g p)⁻¹ = if j.val = 0 then (250 / 249 : ℝ) ^ 101 else (206 / 205 : ℝ) ^ 10 := by
    intro j
    by_cases hj0 : j.val = 0
    · have hj_eq : j = 0 := Fin.ext hj0
      subst hj_eq
      simp only [Fin.val_zero, ↓reduceIte]
      have hcongr : ∏ p ∈ A 0, (1 - g p)⁻¹ = ∏ _p ∈ A 0, (250 / 249 : ℝ) := by
        apply Finset.prod_congr rfl
        intro p hp
        dsimp only [g]; rw [if_pos hp]; norm_num
      rw [hcongr, Finset.prod_const, hA_card 0]
      rfl
    · rw [if_neg hj0]
      have hne : j ≠ 0 := fun h => hj0 (congrArg Fin.val h)
      have hcongr : ∏ p ∈ A j, (1 - g p)⁻¹ = ∏ _p ∈ A j, (206 / 205 : ℝ) := by
        apply Finset.prod_congr rfl
        intro p hp
        have hnot : p ∉ A 0 := Finset.disjoint_left.mp (hA_disj j 0 hne) hp
        dsimp only [g]; rw [if_neg hnot]; norm_num
      rw [hcongr, Finset.prod_const, hA_card j, mClust_t263, if_neg hj0]
  -- Helper: prefix product ∏ j ≤ i, ∏ p ∈ A j, (1 - g p)⁻¹
  have hprod_prefix : ∀ i : Fin 38,
      ∏ j ∈ Finset.univ.filter (fun j : Fin 38 => j ≤ i), ∏ p ∈ A j, (1 - g p)⁻¹ =
        (250 / 249 : ℝ) ^ 101 * ((206 / 205 : ℝ) ^ 10) ^ i.val := by
    intro i
    have h0mem : (0 : Fin 38) ∈ Finset.univ.filter (fun j : Fin 38 => j ≤ i) := by
      simp
    rw [← Finset.mul_prod_erase _ _ h0mem, hprod_A 0]
    simp only [Fin.val_zero, ↓reduceIte]
    congr 1
    have hcongr : ∏ j ∈ (Finset.univ.filter (fun j : Fin 38 => j ≤ i)).erase 0,
          ∏ p ∈ A j, (1 - g p)⁻¹ =
        ∏ _j ∈ (Finset.univ.filter (fun j : Fin 38 => j ≤ i)).erase 0, (206 / 205 : ℝ) ^ 10 := by
      apply Finset.prod_congr rfl
      intro j hj
      have hne : j ≠ 0 := (Finset.mem_erase.mp hj).1
      rw [hprod_A j, if_neg (fun h => hne (Fin.ext h))]
    rw [hcongr, Finset.prod_const]
    congr 1
    have hcard_le : (Finset.univ.filter (fun j : Fin 38 => j ≤ i)).card = i.val + 1 := by
      have : Finset.univ.filter (fun j : Fin 38 => j ≤ i) = Finset.Iic i := by
        ext j; simp
      rw [this, Fin.card_Iic]
    rw [Finset.card_erase_of_mem h0mem, hcard_le]
    omega
  -- Verify hypothesis 3: tail bound hA2
  have hA2 : ∀ w : ℝ, 2 ≤ w → w < Real.sqrt D →
      ∏ p ∈ PP.filter (fun p : ℕ => w ≤ (p : ℝ)), (1 - g p)⁻¹ ≤
        Real.log (Real.sqrt D) / Real.log w * (1 + 1 / Real.log w) := by
    intro w hw2 hws
    have hw_pos : 0 < w := by linarith
    have hlogw_pos : 0 < Real.log w := Real.log_pos (by linarith)
    have hfac : (1 : ℝ) ≤ 1 + 1 / Real.log w := by
      have : 0 < 1 / Real.log w := by positivity
      linarith
    have hsqrt_pos : 0 < Real.sqrt D := Real.sqrt_pos.mpr hD_pos
    have hlog_ge : (1 : ℝ) ≤ Real.log (Real.sqrt D) / Real.log w := by
      rw [one_le_div hlogw_pos]
      exact (Real.log_lt_log hw_pos hws).le
    suffices hsuff : ∏ p ∈ PP.filter (fun p : ℕ => w ≤ (p : ℝ)), (1 - g p)⁻¹ ≤
        Real.log (Real.sqrt D) / Real.log w by
      calc ∏ p ∈ PP.filter (fun p : ℕ => w ≤ (p : ℝ)), (1 - g p)⁻¹
          ≤ Real.log (Real.sqrt D) / Real.log w := hsuff
        _ = Real.log (Real.sqrt D) / Real.log w * 1 := (mul_one _).symm
        _ ≤ Real.log (Real.sqrt D) / Real.log w * (1 + 1 / Real.log w) := by
            gcongr
    set I : Finset (Fin 38) := Finset.univ.filter (fun j : Fin 38 => ∃ p ∈ A j, w ≤ (p : ℝ))
    rcases I.eq_empty_or_nonempty with hIempty | hIne
    · have hempty : PP.filter (fun p : ℕ => w ≤ (p : ℝ)) = ∅ := by
        apply Finset.filter_false_of_mem
        intro p hp hwp
        rw [hPP_def, Finset.mem_biUnion] at hp
        obtain ⟨j, _, hpj⟩ := hp
        have hjI : j ∈ I := Finset.mem_filter.mpr ⟨Finset.mem_univ j, p, hpj, hwp⟩
        rw [hIempty] at hjI
        exact Finset.notMem_empty j hjI
      rw [hempty, Finset.prod_empty]
      exact hlog_ge
    · set i : Fin 38 := I.max' hIne with hi_def
      have hiI : i ∈ I := I.max'_mem hIne
      obtain ⟨p0, hp0, hwp0⟩ := (Finset.mem_filter.mp hiI).2
      have hsub : PP.filter (fun p : ℕ => w ≤ (p : ℝ)) ⊆
          (Finset.univ.filter (fun j : Fin 38 => j ≤ i)).biUnion A := by
        intro p hp
        obtain ⟨hpPP, hwp⟩ := Finset.mem_filter.mp hp
        rw [hPP_def, Finset.mem_biUnion] at hpPP
        obtain ⟨j, _, hpj⟩ := hpPP
        have hjI : j ∈ I := Finset.mem_filter.mpr ⟨Finset.mem_univ j, p, hpj, hwp⟩
        have hji : j ≤ i := I.le_max' j hjI
        exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hji⟩, hpj⟩
      have hone_le : ∀ p ∈ (Finset.univ.filter (fun j : Fin 38 => j ≤ i)).biUnion A,
          1 ≤ (1 - g p)⁻¹ := by
        intro p _
        dsimp only [g]
        split_ifs <;> norm_num
      have hprod_le : ∏ p ∈ PP.filter (fun p : ℕ => w ≤ (p : ℝ)), (1 - g p)⁻¹ ≤
          (250 / 249 : ℝ) ^ 101 * ((206 / 205 : ℝ) ^ 10) ^ i.val := by
        calc ∏ p ∈ PP.filter (fun p : ℕ => w ≤ (p : ℝ)), (1 - g p)⁻¹
            ≤ ∏ p ∈ (Finset.univ.filter (fun j : Fin 38 => j ≤ i)).biUnion A, (1 - g p)⁻¹ :=
              Finset.prod_le_prod_of_subset_of_one_le' hsub (fun p hp _ => hone_le p hp)
          _ = ∏ j ∈ Finset.univ.filter (fun j : Fin 38 => j ≤ i), ∏ p ∈ A j, (1 - g p)⁻¹ := by
              rw [Finset.prod_biUnion]
              intro j1 _ j2 _ hne
              exact hA_disj j1 j2 hne
          _ = (250 / 249 : ℝ) ^ 101 * ((206 / 205 : ℝ) ^ 10) ^ i.val := hprod_prefix i
      have hw_le_D : w ≤ D ^ ((bNum_t263 i.val : ℝ) / 10000) :=
        le_trans hwp0 (hA_prop i p0 hp0).2.2
      have hlogw_le : Real.log w ≤ ((bNum_t263 i.val : ℝ) / 10000) * Real.log D := by
        calc Real.log w ≤ Real.log (D ^ ((bNum_t263 i.val : ℝ) / 10000)) :=
              Real.log_le_log hw_pos hw_le_D
          _ = ((bNum_t263 i.val : ℝ) / 10000) * Real.log D := Real.log_rpow hD_pos _
      have hlogD_pos : 0 < Real.log D := Real.log_pos hD_gt_1
      have hbpos : (0 : ℝ) < (bNum_t263 i.val : ℝ) := by
        have ha : 0 < bNum_t263 i.val - 1 := aNum_pos_t263 i
        exact_mod_cast (show 0 < bNum_t263 i.val by omega)
      have hlog_lb : 10000 / (2 * (bNum_t263 i.val : ℝ)) ≤ Real.log (Real.sqrt D) / Real.log w := by
        rw [Real.log_sqrt hD_pos.le, div_le_div_iff₀ (by positivity) hlogw_pos]
        calc 10000 * Real.log w
            ≤ 10000 * (((bNum_t263 i.val : ℝ) / 10000) * Real.log D) := by gcongr
          _ = Real.log D / 2 * (2 * (bNum_t263 i.val : ℝ)) := by ring
      exact le_trans hprod_le (le_trans (cumR_le_tail_bound_t263 i.val i.isLt) hlog_lb)
  -- Apply hD0 to obtain the upper bound, then divide by V(PP) > 0
  have hineq := hD0 D hD_ge_D0 PP hPP g hg hA2
  have hV_pos : 0 < ∏ p ∈ PP, (1 - g p) := by
    apply Finset.prod_pos
    intro p hp
    linarith [(hg p hp).2]
  have hdiv : 1 + ∑ q ∈ PP, (∏ p ∈ PP.filter (fun p => q ≤ p), (1 - g p)⁻¹) * g q *
      ∑ T ∈ (PP.filter (fun p => q < p)).powerset.filter (fun T => rosserUpper118TwoI D T ∧
        Even T.card ∧ D ≤ ((∏ p ∈ T, p : ℕ) : ℝ) * (q : ℝ) ^ 3), ∏ p ∈ T, g p ≤
      Real.exp Real.eulerMascheroniConstant + 1 / 100 := by
    rw [← mul_le_mul_iff_right₀ hV_pos]
    have hV_split : ∀ q ∈ PP,
        (∏ p ∈ PP.filter (fun p => p < q), (1 - g p)) *
          (∏ p ∈ PP.filter (fun p => q ≤ p), (1 - g p)) = ∏ p ∈ PP, (1 - g p) := by
      intro q _
      have hf : PP.filter (fun p => q ≤ p) = PP.filter (fun p => ¬ p < q) := by
        ext p; simp [not_lt]
      rw [hf]
      exact Finset.prod_filter_mul_prod_filter_not PP (fun p => p < q) (fun p => 1 - g p)
    have hrewrite : (1 + ∑ q ∈ PP, (∏ p ∈ PP.filter (fun p => q ≤ p), (1 - g p)⁻¹) * g q *
        ∑ T ∈ (PP.filter (fun p => q < p)).powerset.filter (fun T => rosserUpper118TwoI D T ∧
          Even T.card ∧ D ≤ ((∏ p ∈ T, p : ℕ) : ℝ) * (q : ℝ) ^ 3), ∏ p ∈ T, g p) *
        (∏ p ∈ PP, (1 - g p)) =
      ∏ p ∈ PP, (1 - g p) +
        ∑ q ∈ PP, (∏ p ∈ PP.filter (fun p => p < q), (1 - g p)) * g q *
          ∑ T ∈ (PP.filter (fun p => q < p)).powerset.filter (fun T => rosserUpper118TwoI D T ∧
            Even T.card ∧ D ≤ ((∏ p ∈ T, p : ℕ) : ℝ) * (q : ℝ) ^ 3), ∏ p ∈ T, g p := by
      rw [add_mul, one_mul, Finset.sum_mul]
      congr 1
      apply Finset.sum_congr rfl
      intro q hq
      have hq_pos : 0 < ∏ p ∈ PP.filter (fun p => q ≤ p), (1 - g p) := by
        apply Finset.prod_pos
        intro p hp
        linarith [(hg p (Finset.mem_filter.mp hp).1).2]
      have hinv : (∏ p ∈ PP.filter (fun p => q ≤ p), (1 - g p)⁻¹) *
          (∏ p ∈ PP, (1 - g p)) = ∏ p ∈ PP.filter (fun p => p < q), (1 - g p) := by
        rw [← hV_split q hq, Finset.prod_inv_distrib]
        field_simp [hq_pos.ne']
      calc (∏ p ∈ PP.filter (fun p => q ≤ p), (1 - g p)⁻¹) * g q *
            (∑ T ∈ (PP.filter (fun p => q < p)).powerset.filter (fun T => rosserUpper118TwoI D T ∧
              Even T.card ∧ D ≤ ((∏ p ∈ T, p : ℕ) : ℝ) * (q : ℝ) ^ 3), ∏ p ∈ T, g p) *
            (∏ p ∈ PP, (1 - g p))
          = ((∏ p ∈ PP.filter (fun p => q ≤ p), (1 - g p)⁻¹) * (∏ p ∈ PP, (1 - g p))) * g q *
            (∑ T ∈ (PP.filter (fun p => q < p)).powerset.filter (fun T => rosserUpper118TwoI D T ∧
              Even T.card ∧ D ≤ ((∏ p ∈ T, p : ℕ) : ℝ) * (q : ℝ) ^ 3), ∏ p ∈ T, g p) := by ring
        _ = _ := by rw [hinv]
    rw [hrewrite, mul_comm]
    exact hineq
  -- Now prove the lower bound: the sum is ≥ 1793 / 1000
  -- Step A: cluster telescoping for q ∈ A i
  have hcluster_sum : ∀ i : Fin 38,
      ∑ q ∈ A i, (∏ p ∈ PP.filter (fun p => q ≤ p), (1 - g p)⁻¹) * g q =
        (∏ j ∈ Finset.univ.filter (fun j : Fin 38 => j < i), ∏ p ∈ A j, (1 - g p)⁻¹) *
          ((∏ p ∈ A i, (1 - g p)⁻¹) - 1) := by
    intro i
    have hfilt : ∀ q ∈ A i, PP.filter (fun p => q ≤ p) =
        ((Finset.univ.filter (fun j : Fin 38 => j < i)).biUnion A) ∪ (A i).filter (fun p => q ≤ p) := by
      intro q hq
      ext p
      simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ,
        true_and, hPP_def]
      constructor
      · rintro ⟨⟨j, hpj⟩, hqp⟩
        rcases lt_trichotomy j i with hlt | rfl | hgt
        · exact Or.inl ⟨j, hlt, hpj⟩
        · exact Or.inr ⟨hpj, hqp⟩
        · exact absurd (hA_ord i j hgt q hq p hpj) (not_lt.mpr hqp)
      · rintro (⟨j, hlt, hpj⟩ | ⟨hpi, hqp⟩)
        · exact ⟨⟨j, hpj⟩, (hA_ord j i hlt p hpj q hq).le⟩
        · exact ⟨⟨i, hpi⟩, hqp⟩
    have hdisj_u : ∀ q ∈ A i, Disjoint ((Finset.univ.filter (fun j : Fin 38 => j < i)).biUnion A)
        ((A i).filter (fun p => q ≤ p)) := by
      intro q _
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      obtain ⟨j, hj, hpj⟩ := Finset.mem_biUnion.mp hp1
      have hji : j < i := (Finset.mem_filter.mp hj).2
      exact Finset.disjoint_left.mp (hA_disj j i (ne_of_lt hji)) hpj (Finset.mem_filter.mp hp2).1
    have hcongr : ∑ q ∈ A i, (∏ p ∈ PP.filter (fun p => q ≤ p), (1 - g p)⁻¹) * g q =
        (∏ j ∈ Finset.univ.filter (fun j : Fin 38 => j < i), ∏ p ∈ A j, (1 - g p)⁻¹) *
          ∑ q ∈ A i, (∏ p ∈ (A i).filter (fun p => q ≤ p), (1 - g p)⁻¹) * g q := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro q hq
      rw [hfilt q hq, Finset.prod_union (hdisj_u q hq), Finset.prod_biUnion]
      · ring
      · intro j1 _ j2 _ hne; exact hA_disj j1 j2 hne
    rw [hcongr, prod_inv_mul_g_sum_t263 (A i) g]
    intro p hp
    exact ne_of_lt (hg p (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hp⟩)).2
  -- Step B: range telescoping over j_last < i ≤ i_max
  have hrange_sum : ∀ (j_last i_max : Fin 38), j_last ≤ i_max →
      ∑ i ∈ Finset.univ.filter (fun i : Fin 38 => j_last < i ∧ i ≤ i_max),
        ∑ q ∈ A i, (∏ p ∈ PP.filter (fun p => q ≤ p), (1 - g p)⁻¹) * g q =
      (250 / 249 : ℝ) ^ 101 * ((206 / 205 : ℝ) ^ 10) ^ i_max.val -
        (250 / 249 : ℝ) ^ 101 * ((206 / 205 : ℝ) ^ 10) ^ j_last.val := by
    intro j_last i_max hle
    have hstep : ∀ i : Fin 38, j_last < i →
        ∑ q ∈ A i, (∏ p ∈ PP.filter (fun p => q ≤ p), (1 - g p)⁻¹) * g q =
          (250 / 249 : ℝ) ^ 101 * ((206 / 205 : ℝ) ^ 10) ^ i.val -
            (250 / 249 : ℝ) ^ 101 * ((206 / 205 : ℝ) ^ 10) ^ (i.val - 1) := by
      intro i hi
      rw [hcluster_sum i]
      have hi_pos : 0 < i.val := lt_of_le_of_lt (Nat.zero_le _) hi
      set ip : Fin 38 := ⟨i.val - 1, by omega⟩
      have hlt_eq : Finset.univ.filter (fun j : Fin 38 => j < i) =
          Finset.univ.filter (fun j : Fin 38 => j ≤ ip) := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def, Fin.le_def, ip]; omega
      rw [hlt_eq, hprod_prefix ip, hprod_A i, if_neg (Nat.ne_of_gt hi_pos)]
      have hpow : ((206 / 205 : ℝ) ^ 10) ^ (i.val - 1) * (206 / 205 : ℝ) ^ 10 =
          ((206 / 205 : ℝ) ^ 10) ^ i.val := by
        rw [← pow_succ, Nat.sub_add_cancel hi_pos]
      change (250 / 249 : ℝ) ^ 101 * ((206 / 205 : ℝ) ^ 10) ^ (i.val - 1) *
          ((206 / 205 : ℝ) ^ 10 - 1) = _
      linarith [hpow]
    have hcongr : ∑ i ∈ Finset.univ.filter (fun i : Fin 38 => j_last < i ∧ i ≤ i_max),
          ∑ q ∈ A i, (∏ p ∈ PP.filter (fun p => q ≤ p), (1 - g p)⁻¹) * g q =
        ∑ k ∈ Finset.Ioc j_last.val i_max.val,
          ((250 / 249 : ℝ) ^ 101 * ((206 / 205 : ℝ) ^ 10) ^ k -
            (250 / 249 : ℝ) ^ 101 * ((206 / 205 : ℝ) ^ 10) ^ (k - 1)) := by
      refine Finset.sum_nbij (fun i => i.val) ?_ ?_ ?_ ?_
      · intro i hi
        obtain ⟨_, h1, h2⟩ := Finset.mem_filter.mp hi
        exact Finset.mem_Ioc.mpr ⟨h1, h2⟩
      · intro i1 _ i2 _ heq; exact Fin.ext heq
      · intro k hk
        obtain ⟨h1, h2⟩ := Finset.mem_Ioc.mp hk
        exact ⟨⟨k, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, h2⟩, rfl⟩
      · intro i hi
        exact hstep i (Finset.mem_filter.mp hi).2.1
    rw [hcongr]
    set f : ℕ → ℝ := fun k => (250 / 249 : ℝ) ^ 101 * ((206 / 205 : ℝ) ^ 10) ^ k
    have htele : ∀ n : ℕ, j_last.val ≤ n →
        ∑ k ∈ Finset.Ioc j_last.val n, (f k - f (k - 1)) = f n - f j_last.val := by
      intro n
      induction n with
      | zero =>
        intro h0
        have hj0 : j_last.val = 0 := Nat.le_zero.mp h0
        simp [hj0]
      | succ m ih =>
        intro hm
        rcases eq_or_lt_of_le hm with heq | hlt
        · rw [heq, Finset.Ioc_self, Finset.sum_empty, sub_self]
        · have hIoc : Finset.Ioc j_last.val (m + 1) = insert (m + 1) (Finset.Ioc j_last.val m) := by
            ext k; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
          have hnot : m + 1 ∉ Finset.Ioc j_last.val m := by simp
          rw [hIoc, Finset.sum_insert hnot, ih (by omega)]
          simp only [Nat.add_sub_cancel]
          ring
    exact htele i_max.val hle
  -- Step C: lower bound of range sum by tailInt_t263 / 10000
  have htail_lb : ∀ (j_last : Fin 38) (s_a : ℕ),
      (tailInt_t263 j_last.val s_a : ℝ) / 10000 ≤
        ∑ i ∈ Finset.univ.filter (fun i : Fin 38 => j_last < i ∧ 10000 ≤ s_a + 3 * aNum_t263 i.val),
          ∑ q ∈ A i, (∏ p ∈ PP.filter (fun p => q ≤ p), (1 - g p)⁻¹) * g q := by
    intro j_last s_a
    obtain ⟨him_ge, him_lt, him_cond⟩ := iMax_spec_t263 j_last.val s_a j_last.isLt
    set im : Fin 38 := ⟨iMax_t263 j_last.val s_a, him_lt⟩
    unfold tailInt_t263
    dsimp only
    split_ifs with heq
    · simp only [Nat.cast_zero, zero_div]
      apply Finset.sum_nonneg
      intro i _
      apply Finset.sum_nonneg
      intro q hq
      have hqPP : q ∈ PP := Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hq⟩
      have hprod_nn : 0 ≤ ∏ p ∈ PP.filter (fun p => q ≤ p), (1 - g p)⁻¹ :=
        Finset.prod_nonneg fun p hp =>
          inv_nonneg.mpr (by linarith [(hg p (Finset.mem_filter.mp hp).1).2])
      exact mul_nonneg hprod_nn (hg q hqPP).1
    · have hsub : Finset.univ.filter (fun i : Fin 38 => j_last < i ∧ i ≤ im) ⊆
          Finset.univ.filter (fun i : Fin 38 => j_last < i ∧ 10000 ≤ s_a + 3 * aNum_t263 i.val) := by
        intro i hi
        obtain ⟨_, h1, h2⟩ := Finset.mem_filter.mp hi
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, him_cond i.val h1 h2⟩
      have hsum_mono :
          ∑ i ∈ Finset.univ.filter (fun i : Fin 38 => j_last < i ∧ i ≤ im),
            ∑ q ∈ A i, (∏ p ∈ PP.filter (fun p => q ≤ p), (1 - g p)⁻¹) * g q ≤
          ∑ i ∈ Finset.univ.filter (fun i : Fin 38 => j_last < i ∧ 10000 ≤ s_a + 3 * aNum_t263 i.val),
            ∑ q ∈ A i, (∏ p ∈ PP.filter (fun p => q ≤ p), (1 - g p)⁻¹) * g q := by
        apply Finset.sum_le_sum_of_subset_of_nonneg hsub
        intro i _ _
        apply Finset.sum_nonneg
        intro q hq
        have hqPP : q ∈ PP := Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hq⟩
        have hprod_nn : 0 ≤ ∏ p ∈ PP.filter (fun p => q ≤ p), (1 - g p)⁻¹ :=
          Finset.prod_nonneg fun p hp =>
            inv_nonneg.mpr (by linarith [(hg p (Finset.mem_filter.mp hp).1).2])
        exact mul_nonneg hprod_nn (hg q hqPP).1
      rw [hrange_sum j_last im him_ge] at hsum_mono
      have hlo := (cumR_bounds_t263 im.val im.isLt).1
      have hhi := (cumR_bounds_t263 j_last.val j_last.isLt).2
      have hdiff_le : ((cLo_t263 im.val - cHi_t263 j_last.val : ℕ) : ℝ) / 10000 ≤
          (250 / 249 : ℝ) ^ 101 * ((206 / 205 : ℝ) ^ 10) ^ im.val -
            (250 / 249 : ℝ) ^ 101 * ((206 / 205 : ℝ) ^ 10) ^ j_last.val := by
        by_cases hcmp : cHi_t263 j_last.val ≤ cLo_t263 im.val
        · rw [Nat.cast_sub hcmp, sub_div]; linarith
        · rw [Nat.sub_eq_zero_of_le (le_of_not_ge hcmp), Nat.cast_zero, zero_div]
          have hpow_le : ((206 / 205 : ℝ) ^ 10) ^ j_last.val ≤ ((206 / 205 : ℝ) ^ 10) ^ im.val :=
            pow_le_pow_right₀ (by norm_num) him_ge
          have hR0_pos : (0 : ℝ) ≤ (250 / 249 : ℝ) ^ 101 := by positivity
          nlinarith
      exact le_trans hdiff_le hsum_mono
  -- Helper: any p ∈ PP satisfies p^3 < D
  have hp3_lt : ∀ p ∈ PP, (p : ℝ) ^ 3 < D := by
    intro p hp
    rw [hPP_def, Finset.mem_biUnion] at hp
    obtain ⟨i, _, hpi⟩ := hp
    have hb_le : bNum_t263 i.val ≤ 3331 := by
      by_cases hi0 : i.val = 0
      · rw [hi0]; decide
      · have h := bNum_lt_aNum_of_lt_t263 (Nat.pos_of_ne_zero hi0) i.isLt
        have : aNum_t263 0 = 3330 := by decide
        omega
    have hbr : 3 * ((bNum_t263 i.val : ℝ) / 10000) < 1 := by
      have : (bNum_t263 i.val : ℝ) ≤ 3331 := by exact_mod_cast hb_le
      linarith
    calc (p : ℝ) ^ 3
        ≤ (D ^ ((bNum_t263 i.val : ℝ) / 10000)) ^ 3 :=
          pow_le_pow_left₀ (Nat.cast_nonneg p) (hA_prop i p hpi).2.2 3
      _ = D ^ (((bNum_t263 i.val : ℝ) / 10000) * 3) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hD_pos.le]; norm_num
      _ < D ^ (1 : ℝ) := Real.rpow_lt_rpow_of_exponent_lt hD_gt_1 (by linarith)
      _ = D := Real.rpow_one D
  -- Define the 6 pairwise-disjoint families of good subsets T ⊆ PP
  -- Signature (T.card, (T ∩ A 0).card) separates all 6 families!
  set F2_00 : Finset (Finset ℕ) := (A 0).powersetCard 2
  set F2_0j : Finset (Finset ℕ) :=
    (Finset.univ.filter (fun j2 : Fin 38 => (0 : Fin 38) < j2)).biUnion fun j2 =>
      ((A 0) ×ˢ (A j2)).image (fun x => ({x.1, x.2} : Finset ℕ))
  set F2_jj : Finset (Finset ℕ) :=
    (Finset.univ.filter (fun j1 : Fin 38 => (0 : Fin 38) < j1)).biUnion fun j1 =>
      (Finset.univ.filter (fun j2 : Fin 38 => j1 < j2)).biUnion fun j2 =>
        ((A j1) ×ˢ (A j2)).image (fun x => ({x.1, x.2} : Finset ℕ))
  set F4_00 : Finset (Finset ℕ) :=
    (Finset.univ.filter (fun j3 : Fin 38 =>
        (0 : Fin 38) < j3 ∧ 2 * bNum_t263 0 + 3 * bNum_t263 j3.val < 10000)).biUnion fun j3 =>
      (Finset.univ.filter (fun j4 : Fin 38 => j3 < j4)).biUnion fun j4 =>
        (((A 0).powersetCard 2) ×ˢ ((A j3) ×ˢ (A j4))).image
          (fun x => x.1 ∪ ({x.2.1, x.2.2} : Finset ℕ))
  set F4_0 : Finset (Finset ℕ) :=
    (Finset.univ.filter (fun j2 : Fin 38 => (0 : Fin 38) < j2)).biUnion fun j2 =>
      (Finset.univ.filter (fun j3 : Fin 38 =>
          j2 < j3 ∧ bNum_t263 0 + bNum_t263 j2.val + 3 * bNum_t263 j3.val < 10000)).biUnion fun j3 =>
        (Finset.univ.filter (fun j4 : Fin 38 => j3 < j4)).biUnion fun j4 =>
          (((A 0) ×ˢ (A j2)) ×ˢ ((A j3) ×ˢ (A j4))).image
            (fun x => ({x.1.1, x.1.2, x.2.1, x.2.2} : Finset ℕ))
  set F4_j : Finset (Finset ℕ) :=
    (Finset.univ.filter (fun j1 : Fin 38 => (0 : Fin 38) < j1 ∧ j1.val < 6)).biUnion fun j1 =>
      (Finset.univ.filter (fun j2 : Fin 38 => j1 < j2)).biUnion fun j2 =>
        (Finset.univ.filter (fun j3 : Fin 38 =>
            j2 < j3 ∧ bNum_t263 j1.val + bNum_t263 j2.val + 3 * bNum_t263 j3.val < 10000)).biUnion fun j3 =>
          (Finset.univ.filter (fun j4 : Fin 38 => j3 < j4)).biUnion fun j4 =>
            (((A j1) ×ˢ (A j2)) ×ˢ ((A j3) ×ˢ (A j4))).image
              (fun x => ({x.1.1, x.1.2, x.2.1, x.2.2} : Finset ℕ))
  -- Signature helper: (T.card, (T ∩ A 0).card) for each family
  have hsig_2_00 : ∀ T ∈ F2_00, T.card = 2 ∧ (T ∩ A 0).card = 2 := by
    intro T hT
    obtain ⟨hsub, hcard⟩ := Finset.mem_powersetCard.mp hT
    rw [Finset.inter_eq_left.mpr hsub]
    exact ⟨hcard, hcard⟩
  have hsig_2_0j : ∀ T ∈ F2_0j, T.card = 2 ∧ (T ∩ A 0).card = 1 := by
    intro T hT
    obtain ⟨j2, hj2, hT2⟩ := Finset.mem_biUnion.mp hT
    have hj2pos : (0 : Fin 38) < j2 := (Finset.mem_filter.mp hj2).2
    obtain ⟨⟨p1, p2⟩, hp, rfl⟩ := Finset.mem_image.mp hT2
    obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hp
    have h12 : p2 < p1 := hA_ord 0 j2 hj2pos p1 hp1 p2 hp2
    have hp2_not : p2 ∉ A 0 := Finset.disjoint_left.mp (hA_disj j2 0 (ne_of_gt hj2pos)) hp2
    have hinter : ({p1, p2} : Finset ℕ) ∩ A 0 = {p1} := by
      ext x; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨rfl | rfl, hx⟩
        · rfl
        · exact absurd hx hp2_not
      · rintro rfl; exact ⟨Or.inl rfl, hp1⟩
    rw [Finset.card_pair (Nat.ne_of_gt h12), hinter, Finset.card_singleton]
    exact ⟨rfl, rfl⟩
  have hsig_2_jj : ∀ T ∈ F2_jj, T.card = 2 ∧ (T ∩ A 0).card = 0 := by
    intro T hT
    obtain ⟨j1, hj1, hT1⟩ := Finset.mem_biUnion.mp hT
    have hj1pos : (0 : Fin 38) < j1 := (Finset.mem_filter.mp hj1).2
    obtain ⟨j2, hj2, hT2⟩ := Finset.mem_biUnion.mp hT1
    have hj12 : j1 < j2 := (Finset.mem_filter.mp hj2).2
    obtain ⟨⟨p1, p2⟩, hp, rfl⟩ := Finset.mem_image.mp hT2
    obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hp
    have h12 : p2 < p1 := hA_ord j1 j2 hj12 p1 hp1 p2 hp2
    have hp1_not : p1 ∉ A 0 := Finset.disjoint_left.mp (hA_disj j1 0 (ne_of_gt hj1pos)) hp1
    have hp2_not : p2 ∉ A 0 :=
      Finset.disjoint_left.mp (hA_disj j2 0 (ne_of_gt (lt_trans hj1pos hj12))) hp2
    have hinter : ({p1, p2} : Finset ℕ) ∩ A 0 = ∅ := by
      ext x; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty,
        iff_false, not_and]
      rintro (rfl | rfl) hx
      · exact hp1_not hx
      · exact hp2_not hx
    rw [Finset.card_pair (Nat.ne_of_gt h12), hinter, Finset.card_empty]
    exact ⟨rfl, rfl⟩
  have hsig_4_00 : ∀ T ∈ F4_00, T.card = 4 ∧ (T ∩ A 0).card = 2 := by
    intro T hT
    obtain ⟨j3, hj3, hT3⟩ := Finset.mem_biUnion.mp hT
    have hj3pos : (0 : Fin 38) < j3 := (Finset.mem_filter.mp hj3).2.1
    obtain ⟨j4, hj4, hT4⟩ := Finset.mem_biUnion.mp hT3
    have hj34 : j3 < j4 := (Finset.mem_filter.mp hj4).2
    obtain ⟨⟨S, ⟨p3, p4⟩⟩, hp, rfl⟩ := Finset.mem_image.mp hT4
    simp only [Finset.mem_product] at hp
    obtain ⟨hS, hp3, hp4⟩ := hp
    obtain ⟨hSsub, hScard⟩ := Finset.mem_powersetCard.mp hS
    have h34 : p4 < p3 := hA_ord j3 j4 hj34 p3 hp3 p4 hp4
    have hp3_not : p3 ∉ A 0 := Finset.disjoint_left.mp (hA_disj j3 0 (ne_of_gt hj3pos)) hp3
    have hp4_not : p4 ∉ A 0 :=
      Finset.disjoint_left.mp (hA_disj j4 0 (ne_of_gt (lt_trans hj3pos hj34))) hp4
    have hdisj : Disjoint S ({p3, p4} : Finset ℕ) := by
      rw [Finset.disjoint_right]
      intro x hx hxS
      rcases Finset.mem_insert.mp hx with rfl | hx4
      · exact hp3_not (hSsub hxS)
      · rw [Finset.mem_singleton.mp hx4] at hxS; exact hp4_not (hSsub hxS)
    have hinter : (S ∪ {p3, p4}) ∩ A 0 = S := by
      ext x; simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨hxS | rfl | rfl, hx0⟩
        · exact hxS
        · exact absurd hx0 hp3_not
        · exact absurd hx0 hp4_not
      · intro hxS; exact ⟨Or.inl hxS, hSsub hxS⟩
    rw [Finset.card_union_of_disjoint hdisj, hScard, Finset.card_pair (Nat.ne_of_gt h34),
        hinter, hScard]
    exact ⟨rfl, rfl⟩
  have hsig_4_0 : ∀ T ∈ F4_0, T.card = 4 ∧ (T ∩ A 0).card = 1 := by
    intro T hT
    obtain ⟨j2, hj2, hT2⟩ := Finset.mem_biUnion.mp hT
    have hj2pos : (0 : Fin 38) < j2 := (Finset.mem_filter.mp hj2).2
    obtain ⟨j3, hj3, hT3⟩ := Finset.mem_biUnion.mp hT2
    have hj23 : j2 < j3 := (Finset.mem_filter.mp hj3).2.1
    obtain ⟨j4, hj4, hT4⟩ := Finset.mem_biUnion.mp hT3
    have hj34 : j3 < j4 := (Finset.mem_filter.mp hj4).2
    obtain ⟨⟨⟨p1, p2⟩, ⟨p3, p4⟩⟩, hp, rfl⟩ := Finset.mem_image.mp hT4
    simp only [Finset.mem_product] at hp
    obtain ⟨⟨hp1, hp2⟩, ⟨hp3, hp4⟩⟩ := hp
    have h12 : p2 < p1 := hA_ord 0 j2 hj2pos p1 hp1 p2 hp2
    have h23 : p3 < p2 := hA_ord j2 j3 hj23 p2 hp2 p3 hp3
    have h34 : p4 < p3 := hA_ord j3 j4 hj34 p3 hp3 p4 hp4
    have hp2_not : p2 ∉ A 0 := Finset.disjoint_left.mp (hA_disj j2 0 (ne_of_gt hj2pos)) hp2
    have hp3_not : p3 ∉ A 0 :=
      Finset.disjoint_left.mp (hA_disj j3 0 (ne_of_gt (lt_trans hj2pos hj23))) hp3
    have hp4_not : p4 ∉ A 0 :=
      Finset.disjoint_left.mp (hA_disj j4 0 (ne_of_gt (lt_trans (lt_trans hj2pos hj23) hj34))) hp4
    have hcard : ({p1, p2, p3, p4} : Finset ℕ).card = 4 := by
      rw [Finset.card_insert_of_notMem (by simp; omega),
          Finset.card_insert_of_notMem (by simp; omega),
          Finset.card_pair (Nat.ne_of_gt h34)]
    have hinter : ({p1, p2, p3, p4} : Finset ℕ) ∩ A 0 = {p1} := by
      ext x; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨rfl | rfl | rfl | rfl, hx⟩
        · rfl
        · exact absurd hx hp2_not
        · exact absurd hx hp3_not
        · exact absurd hx hp4_not
      · rintro rfl; exact ⟨Or.inl rfl, hp1⟩
    rw [hcard, hinter, Finset.card_singleton]
    exact ⟨rfl, rfl⟩
  have hsig_4_j : ∀ T ∈ F4_j, T.card = 4 ∧ (T ∩ A 0).card = 0 := by
    intro T hT
    obtain ⟨j1, hj1, hT1⟩ := Finset.mem_biUnion.mp hT
    have hj1pos : (0 : Fin 38) < j1 := (Finset.mem_filter.mp hj1).2.1
    obtain ⟨j2, hj2, hT2⟩ := Finset.mem_biUnion.mp hT1
    have hj12 : j1 < j2 := (Finset.mem_filter.mp hj2).2
    obtain ⟨j3, hj3, hT3⟩ := Finset.mem_biUnion.mp hT2
    have hj23 : j2 < j3 := (Finset.mem_filter.mp hj3).2.1
    obtain ⟨j4, hj4, hT4⟩ := Finset.mem_biUnion.mp hT3
    have hj34 : j3 < j4 := (Finset.mem_filter.mp hj4).2
    obtain ⟨⟨⟨p1, p2⟩, ⟨p3, p4⟩⟩, hp, rfl⟩ := Finset.mem_image.mp hT4
    simp only [Finset.mem_product] at hp
    obtain ⟨⟨hp1, hp2⟩, ⟨hp3, hp4⟩⟩ := hp
    have h12 : p2 < p1 := hA_ord j1 j2 hj12 p1 hp1 p2 hp2
    have h23 : p3 < p2 := hA_ord j2 j3 hj23 p2 hp2 p3 hp3
    have h34 : p4 < p3 := hA_ord j3 j4 hj34 p3 hp3 p4 hp4
    have hp1_not : p1 ∉ A 0 := Finset.disjoint_left.mp (hA_disj j1 0 (ne_of_gt hj1pos)) hp1
    have hp2_not : p2 ∉ A 0 :=
      Finset.disjoint_left.mp (hA_disj j2 0 (ne_of_gt (lt_trans hj1pos hj12))) hp2
    have hp3_not : p3 ∉ A 0 :=
      Finset.disjoint_left.mp (hA_disj j3 0 (ne_of_gt (lt_trans (lt_trans hj1pos hj12) hj23))) hp3
    have hp4_not : p4 ∉ A 0 :=
      Finset.disjoint_left.mp (hA_disj j4 0 (ne_of_gt (lt_trans (lt_trans (lt_trans hj1pos hj12) hj23) hj34))) hp4
    have hcard : ({p1, p2, p3, p4} : Finset ℕ).card = 4 := by
      rw [Finset.card_insert_of_notMem (by simp; omega),
          Finset.card_insert_of_notMem (by simp; omega),
          Finset.card_pair (Nat.ne_of_gt h34)]
    have hinter : ({p1, p2, p3, p4} : Finset ℕ) ∩ A 0 = ∅ := by
      ext x; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty,
        iff_false, not_and]
      rintro (rfl | rfl | rfl | rfl) hx
      · exact hp1_not hx
      · exact hp2_not hx
      · exact hp3_not hx
      · exact hp4_not hx
    rw [hcard, hinter, Finset.card_empty]
    exact ⟨rfl, rfl⟩
  -- For any family F, define its contribution to the Buchstab sum:
  set contrib : Finset (Finset ℕ) → ℝ := fun F =>
    ∑ T ∈ F, (∏ p ∈ T, g p) *
      ∑ i : Fin 38, ∑ q ∈ A i,
        if T ∈ (PP.filter (fun p => q < p)).powerset.filter (fun T => rosserUpper118TwoI D T ∧
            Even T.card ∧ D ≤ ((∏ p ∈ T, p : ℕ) : ℝ) * (q : ℝ) ^ 3)
        then (∏ p ∈ PP.filter (fun p => q ≤ p), (1 - g p)⁻¹) * g q else 0
  -- Show the main Buchstab sum is ≥ contrib F2_00 + contrib F2_0j + contrib F2_jj + contrib F4_00 + contrib F4_0 + contrib F4_j
  set Fall : Finset (Finset ℕ) := F2_00 ∪ (F2_0j ∪ (F2_jj ∪ (F4_00 ∪ (F4_0 ∪ F4_j))))
  have hmain_ge_Fall :
      contrib Fall ≤
        ∑ q ∈ PP, (∏ p ∈ PP.filter (fun p => q ≤ p), (1 - g p)⁻¹) * g q *
          ∑ T ∈ (PP.filter (fun p => q < p)).powerset.filter (fun T => rosserUpper118TwoI D T ∧
            Even T.card ∧ D ≤ ((∏ p ∈ T, p : ℕ) : ℝ) * (q : ℝ) ^ 3), ∏ p ∈ T, g p := by
    rw [hPP_def, Finset.sum_biUnion (fun i _ j _ hne => hA_disj i j hne)]
    dsimp only [contrib]
    rw [Finset.sum_comm]
    apply Finset.sum_le_sum
    intro i _
    rw [Finset.sum_comm]
    apply Finset.sum_le_sum
    intro q hq
    have hqPP : q ∈ PP := Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hq⟩
    have hcoeff_nn : 0 ≤ (∏ p ∈ PP.filter (fun p => q ≤ p), (1 - g p)⁻¹) * g q := by
      have hprod_nn : 0 ≤ ∏ p ∈ PP.filter (fun p => q ≤ p), (1 - g p)⁻¹ :=
        Finset.prod_nonneg fun p hp =>
          inv_nonneg.mpr (by linarith [(hg p (Finset.mem_filter.mp hp).1).2])
      exact mul_nonneg hprod_nn (hg q hqPP).1
    set Vq := (PP.filter (fun p => q < p)).powerset.filter (fun T => rosserUpper118TwoI D T ∧
      Even T.card ∧ D ≤ ((∏ p ∈ T, p : ℕ) : ℝ) * (q : ℝ) ^ 3)
    have hrew : ∑ T ∈ Fall, (∏ p ∈ T, g p) *
          (if T ∈ Vq then (∏ p ∈ PP.filter (fun p => q ≤ p), (1 - g p)⁻¹) * g q else 0) =
        ((∏ p ∈ PP.filter (fun p => q ≤ p), (1 - g p)⁻¹) * g q) *
          ∑ T ∈ Fall.filter (fun T => T ∈ Vq), ∏ p ∈ T, g p := by
      rw [Finset.mul_sum, Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro T _
      split_ifs <;> ring
    rw [hrew]
    apply mul_le_mul_of_nonneg_left _ hcoeff_nn
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro T hT; exact (Finset.mem_filter.mp hT).2
    · intro T hT _
      apply Finset.prod_nonneg
      intro p hp
      have hpPP : p ∈ PP := (Finset.mem_filter.mp (Finset.mem_powerset.mp (Finset.mem_filter.mp hT).1 hp)).1
      exact (hg p hpPP).1
  -- Disjointness of the 6 families by (T.card, (T ∩ A 0).card)
  have hcontrib_split :
      contrib Fall = contrib F2_00 + contrib F2_0j + contrib F2_jj +
        contrib F4_00 + contrib F4_0 + contrib F4_j := by
    have hdisj_sig : ∀ F1 F2 : Finset (Finset ℕ),
        (∀ T ∈ F1, ∀ T' ∈ F2, T.card ≠ T'.card ∨ (T ∩ A 0).card ≠ (T' ∩ A 0).card) →
        Disjoint F1 F2 := by
      intro F1 F2 h
      rw [Finset.disjoint_left]
      intro T h1 h2
      rcases h T h1 T h2 with hc | hi
      · exact hc rfl
      · exact hi rfl
    dsimp only [contrib, Fall]
    rw [Finset.sum_union, Finset.sum_union, Finset.sum_union, Finset.sum_union, Finset.sum_union]
    · ring
    · exact hdisj_sig _ _ fun T h1 T' h2 => by
        obtain ⟨c1, i1⟩ := hsig_4_0 T h1; obtain ⟨c2, i2⟩ := hsig_4_j T' h2; omega
    · exact hdisj_sig _ _ fun T h1 T' h2 => by
        obtain ⟨c1, i1⟩ := hsig_4_00 T h1
        rcases Finset.mem_union.mp h2 with h2a | h2b
        · obtain ⟨c2, i2⟩ := hsig_4_0 T' h2a; omega
        · obtain ⟨c2, i2⟩ := hsig_4_j T' h2b; omega
    · exact hdisj_sig _ _ fun T h1 T' h2 => by
        obtain ⟨c1, i1⟩ := hsig_2_jj T h1
        rcases Finset.mem_union.mp h2 with h2a | h2bc
        · obtain ⟨c2, i2⟩ := hsig_4_00 T' h2a; omega
        · rcases Finset.mem_union.mp h2bc with h2b | h2c
          · obtain ⟨c2, i2⟩ := hsig_4_0 T' h2b; omega
          · obtain ⟨c2, i2⟩ := hsig_4_j T' h2c; omega
    · exact hdisj_sig _ _ fun T h1 T' h2 => by
        obtain ⟨c1, i1⟩ := hsig_2_0j T h1
        rcases Finset.mem_union.mp h2 with h2a | h2rest
        · obtain ⟨c2, i2⟩ := hsig_2_jj T' h2a; omega
        · rcases Finset.mem_union.mp h2rest with h2b | h2rest2
          · obtain ⟨c2, i2⟩ := hsig_4_00 T' h2b; omega
          · rcases Finset.mem_union.mp h2rest2 with h2c | h2d
            · obtain ⟨c2, i2⟩ := hsig_4_0 T' h2c; omega
            · obtain ⟨c2, i2⟩ := hsig_4_j T' h2d; omega
    · exact hdisj_sig _ _ fun T h1 T' h2 => by
        obtain ⟨c1, i1⟩ := hsig_2_00 T h1
        rcases Finset.mem_union.mp h2 with h2a | h2rest
        · obtain ⟨c2, i2⟩ := hsig_2_0j T' h2a; omega
        · rcases Finset.mem_union.mp h2rest with h2b | h2rest2
          · obtain ⟨c2, i2⟩ := hsig_2_jj T' h2b; omega
          · rcases Finset.mem_union.mp h2rest2 with h2c | h2rest3
            · obtain ⟨c2, i2⟩ := hsig_4_00 T' h2c; omega
            · rcases Finset.mem_union.mp h2rest3 with h2d | h2e
              · obtain ⟨c2, i2⟩ := hsig_4_0 T' h2d; omega
              · obtain ⟨c2, i2⟩ := hsig_4_j T' h2e; omega
  -- Helper: lower bound on inner sum for any single good set T
  have hsingle_T_lb : ∀ (T : Finset ℕ) (j_last : Fin 38) (s_a : ℕ),
      rosserUpper118TwoI D T → Even T.card →
      (∀ p ∈ T, ∃ j : Fin 38, j ≤ j_last ∧ p ∈ A j) →
      D ^ ((s_a : ℝ) / 10000) ≤ ((∏ p ∈ T, p : ℕ) : ℝ) →
      (tailInt_t263 j_last.val s_a : ℝ) / 10000 ≤
        ∑ i : Fin 38, ∑ q ∈ A i,
          if T ∈ (PP.filter (fun p => q < p)).powerset.filter (fun T => rosserUpper118TwoI D T ∧
              Even T.card ∧ D ≤ ((∏ p ∈ T, p : ℕ) : ℝ) * (q : ℝ) ^ 3)
          then (∏ p ∈ PP.filter (fun p => q ≤ p), (1 - g p)⁻¹) * g q else 0 := by
    intro T j_last s_a hup hev hTmem hTprod
    refine le_trans (htail_lb j_last s_a) ?_
    calc ∑ i ∈ Finset.univ.filter (fun i : Fin 38 => j_last < i ∧ 10000 ≤ s_a + 3 * aNum_t263 i.val),
            ∑ q ∈ A i, (∏ p ∈ PP.filter (fun p => q ≤ p), (1 - g p)⁻¹) * g q
        ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin 38 => j_last < i ∧ 10000 ≤ s_a + 3 * aNum_t263 i.val),
            ∑ q ∈ A i,
              if T ∈ (PP.filter (fun p => q < p)).powerset.filter (fun T => rosserUpper118TwoI D T ∧
                  Even T.card ∧ D ≤ ((∏ p ∈ T, p : ℕ) : ℝ) * (q : ℝ) ^ 3)
              then (∏ p ∈ PP.filter (fun p => q ≤ p), (1 - g p)⁻¹) * g q else 0 := by
          apply Finset.sum_le_sum
          intro i hi
          obtain ⟨_, hji, hcond⟩ := Finset.mem_filter.mp hi
          apply Finset.sum_le_sum
          intro q hq
          have hmem : T ∈ (PP.filter (fun p => q < p)).powerset.filter (fun T => rosserUpper118TwoI D T ∧
              Even T.card ∧ D ≤ ((∏ p ∈ T, p : ℕ) : ℝ) * (q : ℝ) ^ 3) := by
            refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_, hup, hev, ?_⟩
            · intro p hp
              obtain ⟨j, hjle, hpj⟩ := hTmem p hp
              refine Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, hpj⟩, ?_⟩
              exact hA_ord j i (lt_of_le_of_lt hjle hji) p hpj q hq
            · have hq3 : D ^ (3 * ((aNum_t263 i.val : ℝ) / 10000)) ≤ (q : ℝ) ^ 3 := by
                calc D ^ (3 * ((aNum_t263 i.val : ℝ) / 10000))
                    = (D ^ ((aNum_t263 i.val : ℝ) / 10000)) ^ 3 := by
                        rw [← Real.rpow_natCast, ← Real.rpow_mul hD_pos.le]; ring_nf
                  _ ≤ (q : ℝ) ^ 3 := pow_le_pow_left₀ (by positivity) (hA_prop i q hq).2.1 3
              have hexp : (1 : ℝ) ≤ (s_a : ℝ) / 10000 + 3 * ((aNum_t263 i.val : ℝ) / 10000) := by
                have hcr : (10000 : ℝ) ≤ (s_a : ℝ) + 3 * (aNum_t263 i.val : ℝ) := by exact_mod_cast hcond
                linarith
              calc D = D ^ (1 : ℝ) := (Real.rpow_one D).symm
                _ ≤ D ^ ((s_a : ℝ) / 10000 + 3 * ((aNum_t263 i.val : ℝ) / 10000)) :=
                    Real.rpow_le_rpow_of_exponent_le hD_gt_1.le hexp
                _ = D ^ ((s_a : ℝ) / 10000) * D ^ (3 * ((aNum_t263 i.val : ℝ) / 10000)) :=
                    Real.rpow_add hD_pos _ _
                _ ≤ ((∏ p ∈ T, p : ℕ) : ℝ) * (q : ℝ) ^ 3 := by gcongr
          rw [if_pos hmem]
      _ ≤ ∑ i : Fin 38, ∑ q ∈ A i,
            if T ∈ (PP.filter (fun p => q < p)).powerset.filter (fun T => rosserUpper118TwoI D T ∧
                Even T.card ∧ D ≤ ((∏ p ∈ T, p : ℕ) : ℝ) * (q : ℝ) ^ 3)
            then (∏ p ∈ PP.filter (fun p => q ≤ p), (1 - g p)⁻¹) * g q else 0 := by
          apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          intro i _ _
          apply Finset.sum_nonneg
          intro q hq
          split_ifs
          · have hqPP : q ∈ PP := Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hq⟩
            have hprod_nn : 0 ≤ ∏ p ∈ PP.filter (fun p => q ≤ p), (1 - g p)⁻¹ :=
              Finset.prod_nonneg fun p hp =>
                inv_nonneg.mpr (by linarith [(hg p (Finset.mem_filter.mp hp).1).2])
            exact mul_nonneg hprod_nn (hg q hqPP).1
          · exact le_rfl
  -- Helper: bound for pair image ((A j1) ×ˢ (A j2)).image {x.1, x.2}
  have hpair_contrib : ∀ (j1 j2 : Fin 38), j1 < j2 →
      ((mClust_t263 j1.val : ℝ) * (if j1.val = 0 then (1 / 250 : ℝ) else 1 / 206)) *
        ((10 : ℝ) * (1 / 206 : ℝ)) * ((tailInt_t263 j2.val (aNum_t263 j1.val + aNum_t263 j2.val) : ℝ) / 10000) ≤
        contrib (((A j1) ×ˢ (A j2)).image (fun x => ({x.1, x.2} : Finset ℕ))) := by
    intro j1 j2 hj12
    have hj2_ne0 : j2 ≠ 0 := ne_of_gt (lt_of_le_of_lt (Fin.zero_le j1) hj12)
    have hinj : Set.InjOn (fun x : ℕ × ℕ => ({x.1, x.2} : Finset ℕ)) ((A j1) ×ˢ (A j2)) := by
      rintro ⟨p1, p2⟩ hp ⟨q1, q2⟩ hq heq
      rw [Finset.mem_coe, Finset.mem_product] at hp hq
      obtain ⟨hp1, hp2⟩ := hp
      obtain ⟨hq1, hq2⟩ := hq
      have h12 : p2 < p1 := hA_ord j1 j2 hj12 p1 hp1 p2 hp2
      have hq12 : q2 < q1 := hA_ord j1 j2 hj12 q1 hq1 q2 hq2
      have hp1m : p1 ∈ ({q1, q2} : Finset ℕ) := heq ▸ Finset.mem_insert_self p1 _
      have hq1m : q1 ∈ ({p1, p2} : Finset ℕ) := heq.symm ▸ Finset.mem_insert_self q1 _
      have hp2m : p2 ∈ ({q1, q2} : Finset ℕ) := heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self p2)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp1m hq1m hp2m
      have h1 : p1 = q1 := by
        rcases hp1m with rfl | rfl
        · rfl
        · exact absurd (Finset.disjoint_left.mp (hA_disj j1 j2 (ne_of_lt hj12)) hp1 hq2) id
      subst h1
      have h2 : p2 = q2 := by
        rcases hp2m with rfl | rfl
        · exact absurd h12 (lt_irrefl _)
        · rfl
      rw [h2]
    dsimp only [contrib]
    rw [Finset.sum_image hinj]
    have hcard_prod : ((A j1) ×ˢ (A j2)).card = mClust_t263 j1.val * 10 := by
      rw [Finset.card_product, hA_card j1, hA_card j2, mClust_t263,
          if_neg (fun h => hj2_ne0 (Fin.ext h))]
    have hterm : ∀ x ∈ (A j1) ×ˢ (A j2),
        ((if j1.val = 0 then (1 / 250 : ℝ) else 1 / 206) * (1 / 206 : ℝ)) *
          ((tailInt_t263 j2.val (aNum_t263 j1.val + aNum_t263 j2.val) : ℝ) / 10000) ≤
        (∏ p ∈ ({x.1, x.2} : Finset ℕ), g p) *
          ∑ i : Fin 38, ∑ q ∈ A i,
            if ({x.1, x.2} : Finset ℕ) ∈ (PP.filter (fun p => q < p)).powerset.filter
                (fun T => rosserUpper118TwoI D T ∧ Even T.card ∧
                  D ≤ ((∏ p ∈ T, p : ℕ) : ℝ) * (q : ℝ) ^ 3)
            then (∏ p ∈ PP.filter (fun p => q ≤ p), (1 - g p)⁻¹) * g q else 0 := by
      rintro ⟨p1, p2⟩ hx
      obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hx
      have h12 : p2 < p1 := hA_ord j1 j2 hj12 p1 hp1 p2 hp2
      have hg1 : g p1 = if j1.val = 0 then (1 / 250 : ℝ) else 1 / 206 := by
        by_cases hj10 : j1.val = 0
        · rw [if_pos hj10]; dsimp only [g]; rw [if_pos (by convert hp1; exact (Fin.ext hj10).symm)]
        · rw [if_neg hj10]; dsimp only [g]; rw [if_neg (Finset.disjoint_left.mp (hA_disj j1 0 (fun h => hj10 (congrArg Fin.val h))) hp1)]
      have hg2 : g p2 = 1 / 206 := by
        dsimp only [g]; rw [if_neg (Finset.disjoint_left.mp (hA_disj j2 0 hj2_ne0) hp2)]
      have hprodg : ∏ p ∈ ({p1, p2} : Finset ℕ), g p =
          (if j1.val = 0 then (1 / 250 : ℝ) else 1 / 206) * (1 / 206 : ℝ) := by
        rw [Finset.prod_pair (Nat.ne_of_gt h12), hg1, hg2]
      rw [hprodg]
      apply mul_le_mul_of_nonneg_left _ (by split_ifs <;> positivity)
      apply hsingle_T_lb {p1, p2} j2 (aNum_t263 j1.val + aNum_t263 j2.val)
      · exact rosserUpper_pair_t263 D p1 p2 h12 (hp3_lt p1 (Finset.mem_biUnion.mpr ⟨j1, Finset.mem_univ _, hp1⟩))
      · rw [Finset.card_pair (Nat.ne_of_gt h12)]; exact ⟨1, rfl⟩
      · intro p hp
        rcases Finset.mem_insert.mp hp with rfl | hp'
        · exact ⟨j1, hj12.le, hp1⟩
        · rw [Finset.mem_singleton.mp hp']; exact ⟨j2, le_rfl, hp2⟩
      · rw [Finset.prod_pair (Nat.ne_of_gt h12)]
        push_cast
        calc D ^ (((aNum_t263 j1.val + aNum_t263 j2.val : ℕ) : ℝ) / 10000)
            = D ^ ((aNum_t263 j1.val : ℝ) / 10000 + (aNum_t263 j2.val : ℝ) / 10000) := by
                push_cast; ring_nf
          _ = D ^ ((aNum_t263 j1.val : ℝ) / 10000) * D ^ ((aNum_t263 j2.val : ℝ) / 10000) :=
                Real.rpow_add hD_pos _ _
          _ ≤ (p1 : ℝ) * (p2 : ℝ) := by
                gcongr
                · exact (hA_prop j1 p1 hp1).2.1
                · exact (hA_prop j2 p2 hp2).2.1
    calc ((mClust_t263 j1.val : ℝ) * (if j1.val = 0 then (1 / 250 : ℝ) else 1 / 206)) *
          ((10 : ℝ) * (1 / 206 : ℝ)) *
          ((tailInt_t263 j2.val (aNum_t263 j1.val + aNum_t263 j2.val) : ℝ) / 10000)
        = ∑ _x ∈ (A j1) ×ˢ (A j2),
            ((if j1.val = 0 then (1 / 250 : ℝ) else 1 / 206) * (1 / 206 : ℝ)) *
              ((tailInt_t263 j2.val (aNum_t263 j1.val + aNum_t263 j2.val) : ℝ) / 10000) := by
            rw [Finset.sum_const, hcard_prod, nsmul_eq_mul]; push_cast; ring
      _ ≤ _ := Finset.sum_le_sum hterm
  -- Helper: bound for quad image (((A j1) ×ˢ (A j2)) ×ˢ ((A j3) ×ˢ (A j4))).image {x.1.1, x.1.2, x.2.1, x.2.2}
  have hquad_contrib : ∀ (j1 j2 j3 j4 : Fin 38), j1 < j2 → j2 < j3 → j3 < j4 →
      bNum_t263 j1.val + bNum_t263 j2.val + 3 * bNum_t263 j3.val < 10000 →
      ((mClust_t263 j1.val : ℝ) * (if j1.val = 0 then (1 / 250 : ℝ) else 1 / 206)) *
        ((10 : ℝ) * (1 / 206 : ℝ)) ^ 3 *
        ((tailInt_t263 j4.val (aNum_t263 j1.val + aNum_t263 j2.val + aNum_t263 j3.val + aNum_t263 j4.val) : ℝ) / 10000) ≤
        contrib ((((A j1) ×ˢ (A j2)) ×ˢ ((A j3) ×ˢ (A j4))).image
          (fun x => ({x.1.1, x.1.2, x.2.1, x.2.2} : Finset ℕ))) := by
    intro j1 j2 j3 j4 hj12 hj23 hj34 hcond3
    have hj2_ne0 : j2 ≠ 0 := ne_of_gt (lt_of_le_of_lt (Fin.zero_le j1) hj12)
    have hj3_ne0 : j3 ≠ 0 := ne_of_gt (lt_trans (lt_of_le_of_lt (Fin.zero_le j1) hj12) hj23)
    have hj4_ne0 : j4 ≠ 0 := ne_of_gt (lt_trans (lt_trans (lt_of_le_of_lt (Fin.zero_le j1) hj12) hj23) hj34)
    have hinj : Set.InjOn (fun x : (ℕ × ℕ) × (ℕ × ℕ) => ({x.1.1, x.1.2, x.2.1, x.2.2} : Finset ℕ))
        (((A j1) ×ˢ (A j2)) ×ˢ ((A j3) ×ˢ (A j4))) := by
      rintro ⟨⟨p1, p2⟩, ⟨p3, p4⟩⟩ hp ⟨⟨q1, q2⟩, ⟨q3, q4⟩⟩ hq heq
      rw [Finset.mem_coe] at hp hq
      simp only [Finset.mem_product] at hp hq
      obtain ⟨⟨hp1, hp2⟩, ⟨hp3, hp4⟩⟩ := hp
      obtain ⟨⟨hq1, hq2⟩, ⟨hq3, hq4⟩⟩ := hq
      have hmem : ∀ x, x ∈ ({p1, p2, p3, p4} : Finset ℕ) ↔ x ∈ ({q1, q2, q3, q4} : Finset ℕ) :=
        fun x => by rw [heq]
      have h1 : p1 = q1 := by
        have hm := (hmem p1).mp (by simp)
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with rfl | rfl | rfl | rfl
        · rfl
        · exact absurd (Finset.disjoint_left.mp (hA_disj j1 j2 (ne_of_lt hj12)) hp1 hq2) id
        · exact absurd (Finset.disjoint_left.mp (hA_disj j1 j3 (ne_of_lt (lt_trans hj12 hj23))) hp1 hq3) id
        · exact absurd (Finset.disjoint_left.mp (hA_disj j1 j4 (ne_of_lt (lt_trans (lt_trans hj12 hj23) hj34))) hp1 hq4) id
      have h2 : p2 = q2 := by
        have hm := (hmem p2).mp (by simp)
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with rfl | rfl | rfl | rfl
        · exact absurd (Finset.disjoint_left.mp (hA_disj j2 j1 (ne_of_gt hj12)) hp2 hq1) id
        · rfl
        · exact absurd (Finset.disjoint_left.mp (hA_disj j2 j3 (ne_of_lt hj23)) hp2 hq3) id
        · exact absurd (Finset.disjoint_left.mp (hA_disj j2 j4 (ne_of_lt (lt_trans hj23 hj34))) hp2 hq4) id
      have h3 : p3 = q3 := by
        have hm := (hmem p3).mp (by simp)
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with rfl | rfl | rfl | rfl
        · exact absurd (Finset.disjoint_left.mp (hA_disj j3 j1 (ne_of_gt (lt_trans hj12 hj23))) hp3 hq1) id
        · exact absurd (Finset.disjoint_left.mp (hA_disj j3 j2 (ne_of_gt hj23)) hp3 hq2) id
        · rfl
        · exact absurd (Finset.disjoint_left.mp (hA_disj j3 j4 (ne_of_lt hj34)) hp3 hq4) id
      have h4 : p4 = q4 := by
        have hm := (hmem p4).mp (by simp)
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with rfl | rfl | rfl | rfl
        · exact absurd (Finset.disjoint_left.mp (hA_disj j4 j1 (ne_of_gt (lt_trans (lt_trans hj12 hj23) hj34))) hp4 hq1) id
        · exact absurd (Finset.disjoint_left.mp (hA_disj j4 j2 (ne_of_gt (lt_trans hj23 hj34))) hp4 hq2) id
        · exact absurd (Finset.disjoint_left.mp (hA_disj j4 j3 (ne_of_gt hj34)) hp4 hq3) id
        · rfl
      rw [h1, h2, h3, h4]
    dsimp only [contrib]
    rw [Finset.sum_image hinj]
    have hcard_prod : (((A j1) ×ˢ (A j2)) ×ˢ ((A j3) ×ˢ (A j4))).card = mClust_t263 j1.val * 1000 := by
      rw [Finset.card_product, Finset.card_product, Finset.card_product,
          hA_card j1, hA_card j2, hA_card j3, hA_card j4,
          mClust_t263, mClust_t263, mClust_t263,
          if_neg (fun h => hj2_ne0 (Fin.ext h)),
          if_neg (fun h => hj3_ne0 (Fin.ext h)),
          if_neg (fun h => hj4_ne0 (Fin.ext h))]
      ring
    have hterm : ∀ x ∈ ((A j1) ×ˢ (A j2)) ×ˢ ((A j3) ×ˢ (A j4)),
        ((if j1.val = 0 then (1 / 250 : ℝ) else 1 / 206) * (1 / 206 : ℝ) ^ 3) *
          ((tailInt_t263 j4.val (aNum_t263 j1.val + aNum_t263 j2.val + aNum_t263 j3.val + aNum_t263 j4.val) : ℝ) / 10000) ≤
        (∏ p ∈ ({x.1.1, x.1.2, x.2.1, x.2.2} : Finset ℕ), g p) *
          ∑ i : Fin 38, ∑ q ∈ A i,
            if ({x.1.1, x.1.2, x.2.1, x.2.2} : Finset ℕ) ∈ (PP.filter (fun p => q < p)).powerset.filter
                (fun T => rosserUpper118TwoI D T ∧ Even T.card ∧
                  D ≤ ((∏ p ∈ T, p : ℕ) : ℝ) * (q : ℝ) ^ 3)
            then (∏ p ∈ PP.filter (fun p => q ≤ p), (1 - g p)⁻¹) * g q else 0 := by
      rintro ⟨⟨p1, p2⟩, ⟨p3, p4⟩⟩ hx
      simp only [Finset.mem_product] at hx
      obtain ⟨⟨hp1, hp2⟩, ⟨hp3, hp4⟩⟩ := hx
      have h12 : p2 < p1 := hA_ord j1 j2 hj12 p1 hp1 p2 hp2
      have h23 : p3 < p2 := hA_ord j2 j3 hj23 p2 hp2 p3 hp3
      have h34 : p4 < p3 := hA_ord j3 j4 hj34 p3 hp3 p4 hp4
      have hg1 : g p1 = if j1.val = 0 then (1 / 250 : ℝ) else 1 / 206 := by
        by_cases hj10 : j1.val = 0
        · rw [if_pos hj10]; dsimp only [g]; rw [if_pos (by convert hp1; exact (Fin.ext hj10).symm)]
        · rw [if_neg hj10]; dsimp only [g]; rw [if_neg (Finset.disjoint_left.mp (hA_disj j1 0 (fun h => hj10 (congrArg Fin.val h))) hp1)]
      have hg2 : g p2 = 1 / 206 := by
        dsimp only [g]; rw [if_neg (Finset.disjoint_left.mp (hA_disj j2 0 hj2_ne0) hp2)]
      have hg3 : g p3 = 1 / 206 := by
        dsimp only [g]; rw [if_neg (Finset.disjoint_left.mp (hA_disj j3 0 hj3_ne0) hp3)]
      have hg4 : g p4 = 1 / 206 := by
        dsimp only [g]; rw [if_neg (Finset.disjoint_left.mp (hA_disj j4 0 hj4_ne0) hp4)]
      have hprodg : ∏ p ∈ ({p1, p2, p3, p4} : Finset ℕ), g p =
          (if j1.val = 0 then (1 / 250 : ℝ) else 1 / 206) * (1 / 206 : ℝ) ^ 3 := by
        rw [Finset.prod_insert (by simp; omega), Finset.prod_insert (by simp; omega),
            Finset.prod_pair (Nat.ne_of_gt h34), hg1, hg2, hg3, hg4]
        ring
      rw [hprodg]
      apply mul_le_mul_of_nonneg_left _ (by split_ifs <;> positivity)
      apply hsingle_T_lb {p1, p2, p3, p4} j4 (aNum_t263 j1.val + aNum_t263 j2.val + aNum_t263 j3.val + aNum_t263 j4.val)
      · apply rosserUpper_quad_t263 D p1 p2 p3 p4 h12 h23 h34
          (hp3_lt p1 (Finset.mem_biUnion.mpr ⟨j1, Finset.mem_univ _, hp1⟩))
        have hexp3 : (bNum_t263 j1.val : ℝ) / 10000 + (bNum_t263 j2.val : ℝ) / 10000 +
            3 * ((bNum_t263 j3.val : ℝ) / 10000) < 1 := by
          have hcr : (bNum_t263 j1.val : ℝ) + (bNum_t263 j2.val : ℝ) + 3 * (bNum_t263 j3.val : ℝ) < 10000 := by
            exact_mod_cast hcond3
          linarith
        have hp3_le : (p3 : ℝ) ^ 3 ≤ D ^ (3 * ((bNum_t263 j3.val : ℝ) / 10000)) := by
          calc (p3 : ℝ) ^ 3 ≤ (D ^ ((bNum_t263 j3.val : ℝ) / 10000)) ^ 3 :=
                pow_le_pow_left₀ (Nat.cast_nonneg p3) (hA_prop j3 p3 hp3).2.2 3
            _ = D ^ (3 * ((bNum_t263 j3.val : ℝ) / 10000)) := by
                rw [← Real.rpow_natCast, ← Real.rpow_mul hD_pos.le]; ring_nf
        calc (p1 : ℝ) * (p2 : ℝ) * (p3 : ℝ) ^ 3
            ≤ D ^ ((bNum_t263 j1.val : ℝ) / 10000) * D ^ ((bNum_t263 j2.val : ℝ) / 10000) *
              D ^ (3 * ((bNum_t263 j3.val : ℝ) / 10000)) := by
              gcongr
              · exact (hA_prop j1 p1 hp1).2.2
              · exact (hA_prop j2 p2 hp2).2.2
          _ = D ^ ((bNum_t263 j1.val : ℝ) / 10000 + (bNum_t263 j2.val : ℝ) / 10000 +
              3 * ((bNum_t263 j3.val : ℝ) / 10000)) := by
              rw [← Real.rpow_add hD_pos, ← Real.rpow_add hD_pos]
          _ < D ^ (1 : ℝ) := Real.rpow_lt_rpow_of_exponent_lt hD_gt_1 hexp3
          _ = D := Real.rpow_one D
      · rw [Finset.card_insert_of_notMem (by simp; omega),
            Finset.card_insert_of_notMem (by simp; omega),
            Finset.card_pair (Nat.ne_of_gt h34)]
        exact ⟨2, rfl⟩
      · intro p hp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hp
        rcases hp with rfl | rfl | rfl | rfl
        · exact ⟨j1, (lt_trans (lt_trans hj12 hj23) hj34).le, hp1⟩
        · exact ⟨j2, (lt_trans hj23 hj34).le, hp2⟩
        · exact ⟨j3, hj34.le, hp3⟩
        · exact ⟨j4, le_rfl, hp4⟩
      · rw [Finset.prod_insert (by simp; omega), Finset.prod_insert (by simp; omega),
            Finset.prod_pair (Nat.ne_of_gt h34)]
        push_cast
        calc D ^ (((aNum_t263 j1.val + aNum_t263 j2.val + aNum_t263 j3.val + aNum_t263 j4.val : ℕ) : ℝ) / 10000)
            = D ^ ((aNum_t263 j1.val : ℝ) / 10000 + (aNum_t263 j2.val : ℝ) / 10000 +
                (aNum_t263 j3.val : ℝ) / 10000 + (aNum_t263 j4.val : ℝ) / 10000) := by
                push_cast; ring_nf
          _ = D ^ ((aNum_t263 j1.val : ℝ) / 10000) * D ^ ((aNum_t263 j2.val : ℝ) / 10000) *
                D ^ ((aNum_t263 j3.val : ℝ) / 10000) * D ^ ((aNum_t263 j4.val : ℝ) / 10000) := by
                rw [Real.rpow_add hD_pos, Real.rpow_add hD_pos, Real.rpow_add hD_pos]
          _ ≤ (p1 : ℝ) * (p2 : ℝ) * (p3 : ℝ) * (p4 : ℝ) := by
                gcongr
                · exact (hA_prop j1 p1 hp1).2.1
                · exact (hA_prop j2 p2 hp2).2.1
                · exact (hA_prop j3 p3 hp3).2.1
                · exact (hA_prop j4 p4 hp4).2.1
    calc ((mClust_t263 j1.val : ℝ) * (if j1.val = 0 then (1 / 250 : ℝ) else 1 / 206)) *
          ((10 : ℝ) * (1 / 206 : ℝ)) ^ 3 *
          ((tailInt_t263 j4.val (aNum_t263 j1.val + aNum_t263 j2.val + aNum_t263 j3.val + aNum_t263 j4.val) : ℝ) / 10000)
        = ∑ _x ∈ ((A j1) ×ˢ (A j2)) ×ˢ ((A j3) ×ˢ (A j4)),
            ((if j1.val = 0 then (1 / 250 : ℝ) else 1 / 206) * (1 / 206 : ℝ) ^ 3) *
              ((tailInt_t263 j4.val (aNum_t263 j1.val + aNum_t263 j2.val + aNum_t263 j3.val + aNum_t263 j4.val) : ℝ) / 10000) := by
            rw [Finset.sum_const, hcard_prod, nsmul_eq_mul]; push_cast; ring
      _ ≤ _ := Finset.sum_le_sum hterm
  -- Bound 1: contrib F2_00
  have hb_2_00 : (101 * 100 / 2 : ℝ) * (1 / 250 : ℝ) ^ 2 * ((sT2_00_t263 : ℝ) / 10000) ≤ contrib F2_00 := by
    dsimp only [contrib, F2_00]
    have hcard : ((A 0).powersetCard 2).card = 101 * 100 / 2 := by
      rw [Finset.card_powersetCard, hA_card 0]
      decide
    have hterm : ∀ T ∈ (A 0).powersetCard 2,
        (1 / 250 : ℝ) ^ 2 * ((sT2_00_t263 : ℝ) / 10000) ≤
        (∏ p ∈ T, g p) * ∑ i : Fin 38, ∑ q ∈ A i,
          if T ∈ (PP.filter (fun p => q < p)).powerset.filter (fun T => rosserUpper118TwoI D T ∧
              Even T.card ∧ D ≤ ((∏ p ∈ T, p : ℕ) : ℝ) * (q : ℝ) ^ 3)
          then (∏ p ∈ PP.filter (fun p => q ≤ p), (1 - g p)⁻¹) * g q else 0 := by
      intro T hT
      obtain ⟨hsub, hTc⟩ := Finset.mem_powersetCard.mp hT
      obtain ⟨p1, p2, hne, rfl⟩ := Finset.card_eq_two.mp hTc
      have hp1 : p1 ∈ A 0 := hsub (Finset.mem_insert_self _ _)
      have hp2 : p2 ∈ A 0 := hsub (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
      have hprodg : ∏ p ∈ ({p1, p2} : Finset ℕ), g p = (1 / 250 : ℝ) ^ 2 := by
        rw [Finset.prod_pair hne]; dsimp only [g]; rw [if_pos hp1, if_pos hp2]; ring
      rw [hprodg]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply hsingle_T_lb {p1, p2} 0 (2 * aNum_t263 0)
      · rcases lt_or_gt_of_ne hne with hlt | hgt
        · rw [Finset.pair_comm]
          exact rosserUpper_pair_t263 D p2 p1 hlt (hp3_lt p2 (Finset.mem_biUnion.mpr ⟨0, Finset.mem_univ _, hp2⟩))
        · exact rosserUpper_pair_t263 D p1 p2 hgt (hp3_lt p1 (Finset.mem_biUnion.mpr ⟨0, Finset.mem_univ _, hp1⟩))
      · rw [Finset.card_pair hne]; exact ⟨1, rfl⟩
      · intro p hp; exact ⟨0, le_rfl, hsub hp⟩
      · rw [Finset.prod_pair hne]
        push_cast
        calc D ^ (2 * (aNum_t263 0 : ℝ) / 10000)
            = D ^ ((aNum_t263 0 : ℝ) / 10000 + (aNum_t263 0 : ℝ) / 10000) := by ring_nf
          _ = D ^ ((aNum_t263 0 : ℝ) / 10000) * D ^ ((aNum_t263 0 : ℝ) / 10000) := Real.rpow_add hD_pos _ _
          _ ≤ (p1 : ℝ) * (p2 : ℝ) := by
              gcongr
              · exact (hA_prop 0 p1 hp1).2.1
              · exact (hA_prop 0 p2 hp2).2.1
    calc (101 * 100 / 2 : ℝ) * (1 / 250 : ℝ) ^ 2 * ((sT2_00_t263 : ℝ) / 10000)
        = ∑ _T ∈ (A 0).powersetCard 2, (1 / 250 : ℝ) ^ 2 * ((sT2_00_t263 : ℝ) / 10000) := by
            rw [Finset.sum_const, hcard, nsmul_eq_mul]; norm_num; ring
      _ ≤ _ := Finset.sum_le_sum hterm
  -- Bound 2: contrib F2_0j
  have hb_2_0j : (101 : ℝ) * (1 / 250 : ℝ) * ((10 : ℝ) * (1 / 206 : ℝ)) * ((sT2_0j_t263 : ℝ) / 10000) ≤
      contrib F2_0j := by
    have hdisj : Set.PairwiseDisjoint (↑(Finset.univ.filter (fun j2 : Fin 38 => (0 : Fin 38) < j2)))
        (fun j2 => ((A 0) ×ˢ (A j2)).image (fun x => ({x.1, x.2} : Finset ℕ))) := by
      intro j2 hj2 k2 hk2 hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro T hT1 hT2
      obtain ⟨⟨p1, p2⟩, hp, rfl⟩ := Finset.mem_image.mp hT1
      obtain ⟨⟨q1, q2⟩, hq, heq⟩ := Finset.mem_image.mp hT2
      obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hp
      obtain ⟨hq1, hq2⟩ := Finset.mem_product.mp hq
      have hm : p2 ∈ ({q1, q2} : Finset ℕ) := heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self p2)
      rcases Finset.mem_insert.mp hm with rfl | hm2
      · exact Finset.disjoint_left.mp (hA_disj j2 0 (ne_of_gt (Finset.mem_filter.mp hj2).2)) hp2 hq1
      · rw [Finset.mem_singleton.mp hm2] at hp2
        exact Finset.disjoint_left.mp (hA_disj j2 k2 hne) hp2 hq2
    dsimp only [contrib, F2_0j]
    rw [Finset.sum_biUnion hdisj]
    have hsum_eq : (sT2_0j_t263 : ℝ) = ∑ j2 ∈ Finset.univ.filter (fun j2 : Fin 38 => (0 : Fin 38) < j2),
        (tailInt_t263 j2.val (aNum_t263 0 + aNum_t263 j2.val) : ℝ) := by
      unfold sT2_0j_t263
      rw [sumIco_eq_fin38_filter_t263]
      congr 1; ext j2; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def, Fin.val_zero]; omega
    rw [hsum_eq, Finset.sum_div, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j2 hj2
    have h := hpair_contrib 0 j2 (Finset.mem_filter.mp hj2).2
    simpa [mClust_t263] using h
  -- Bound 3: contrib F2_jj
  have hb_2_jj : ((10 : ℝ) * (1 / 206 : ℝ)) ^ 2 * ((sT2_jj_t263 : ℝ) / 10000) ≤ contrib F2_jj := by
    have hdisj_inner : ∀ j1 : Fin 38,
        Set.PairwiseDisjoint (↑(Finset.univ.filter (fun j2 : Fin 38 => j1 < j2)))
          (fun j2 => ((A j1) ×ˢ (A j2)).image (fun x => ({x.1, x.2} : Finset ℕ))) := by
      intro j1 j2 hj2 k2 hk2 hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro T hT1 hT2
      obtain ⟨⟨p1, p2⟩, hp, rfl⟩ := Finset.mem_image.mp hT1
      obtain ⟨⟨q1, q2⟩, hq, heq⟩ := Finset.mem_image.mp hT2
      obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hp
      obtain ⟨hq1, hq2⟩ := Finset.mem_product.mp hq
      have hm : p2 ∈ ({q1, q2} : Finset ℕ) := heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self p2)
      rcases Finset.mem_insert.mp hm with rfl | hm2
      · exact Finset.disjoint_left.mp (hA_disj j2 j1 (ne_of_gt (Finset.mem_filter.mp hj2).2)) hp2 hq1
      · rw [Finset.mem_singleton.mp hm2] at hp2
        exact Finset.disjoint_left.mp (hA_disj j2 k2 hne) hp2 hq2
    have hdisj_outer : Set.PairwiseDisjoint (↑(Finset.univ.filter (fun j1 : Fin 38 => (0 : Fin 38) < j1)))
        (fun j1 => (Finset.univ.filter (fun j2 : Fin 38 => j1 < j2)).biUnion fun j2 =>
          ((A j1) ×ˢ (A j2)).image (fun x => ({x.1, x.2} : Finset ℕ))) := by
      intro j1 _ k1 _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro T hT1 hT2
      obtain ⟨j2, hj2, hT1'⟩ := Finset.mem_biUnion.mp hT1
      obtain ⟨k2, hk2, hT2'⟩ := Finset.mem_biUnion.mp hT2
      obtain ⟨⟨p1, p2⟩, hp, rfl⟩ := Finset.mem_image.mp hT1'
      obtain ⟨⟨q1, q2⟩, hq, heq⟩ := Finset.mem_image.mp hT2'
      obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hp
      obtain ⟨hq1, hq2⟩ := Finset.mem_product.mp hq
      have hj12 : j1 < j2 := (Finset.mem_filter.mp hj2).2
      have hk12 : k1 < k2 := (Finset.mem_filter.mp hk2).2
      have h12 : p2 < p1 := hA_ord j1 j2 hj12 p1 hp1 p2 hp2
      have hq12 : q2 < q1 := hA_ord k1 k2 hk12 q1 hq1 q2 hq2
      have hmax : p1 = q1 := by
        have hm1 : p1 ∈ ({q1, q2} : Finset ℕ) := heq ▸ Finset.mem_insert_self _ _
        have hm2 : q1 ∈ ({p1, p2} : Finset ℕ) := heq.symm ▸ Finset.mem_insert_self _ _
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm1 hm2
        omega
      rw [hmax] at hp1
      exact Finset.disjoint_left.mp (hA_disj j1 k1 hne) hp1 hq1
    dsimp only [contrib, F2_jj]
    rw [Finset.sum_biUnion hdisj_outer]
    have hsum_eq : (sT2_jj_t263 : ℝ) =
        ∑ j1 ∈ Finset.univ.filter (fun j1 : Fin 38 => (0 : Fin 38) < j1),
          ∑ j2 ∈ Finset.univ.filter (fun j2 : Fin 38 => j1 < j2),
            (tailInt_t263 j2.val (aNum_t263 j1.val + aNum_t263 j2.val) : ℝ) := by
      unfold sT2_jj_t263
      rw [sumIco_eq_fin38_filter_t263]
      refine Finset.sum_congr (by ext j1; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def, Fin.val_zero]; omega) fun j1 _ => ?_
      rw [sumIco_eq_fin38_filter_t263]
      congr 1; ext j2; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def]; omega
    rw [hsum_eq, Finset.sum_div, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j1 hj1
    rw [Finset.sum_biUnion (hdisj_inner j1), Finset.sum_div, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j2 hj2
    have hj1_ne0 : j1.val ≠ 0 := Nat.ne_of_gt (Finset.mem_filter.mp hj1).2
    have h := hpair_contrib j1 j2 (Finset.mem_filter.mp hj2).2
    simp only [mClust_t263, if_neg hj1_ne0] at h
    convert h using 1
    ring
  -- Bound 4: contrib F4_00
  have hb_4_00 : (101 * 100 / 2 : ℝ) * (1 / 250 : ℝ) ^ 2 * ((10 : ℝ) * (1 / 206 : ℝ)) ^ 2 *
      ((sT4_00_t263 : ℝ) / 10000) ≤ contrib F4_00 := by
    have hdisj_inner : ∀ j3 : Fin 38, (0 : Fin 38) < j3 →
        Set.PairwiseDisjoint (↑(Finset.univ.filter (fun j4 : Fin 38 => j3 < j4)))
          (fun j4 => (((A 0).powersetCard 2) ×ˢ ((A j3) ×ˢ (A j4))).image
            (fun x => x.1 ∪ ({x.2.1, x.2.2} : Finset ℕ))) := by
      intro j3 hj3 j4 hj4 k4 hk4 hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro T hT1 hT2
      obtain ⟨⟨S1, ⟨p3, p4⟩⟩, hp, rfl⟩ := Finset.mem_image.mp hT1
      obtain ⟨⟨S2, ⟨q3, q4⟩⟩, hq, heq⟩ := Finset.mem_image.mp hT2
      simp only [Finset.mem_product] at hp hq
      obtain ⟨hS1, hp3, hp4⟩ := hp
      obtain ⟨hS2, hq3, hq4⟩ := hq
      have hm : p4 ∈ S2 ∪ ({q3, q4} : Finset ℕ) := heq ▸ Finset.mem_union_right _ (by simp)
      rcases Finset.mem_union.mp hm with hmS | hmpair
      · exact Finset.disjoint_left.mp (hA_disj j4 0 (ne_of_gt (lt_trans hj3 (Finset.mem_filter.mp hj4).2)))
          hp4 ((Finset.mem_powersetCard.mp hS2).1 hmS)
      · rcases Finset.mem_insert.mp hmpair with rfl | hm4
        · exact Finset.disjoint_left.mp (hA_disj j4 j3 (ne_of_gt (Finset.mem_filter.mp hj4).2)) hp4 hq3
        · rw [Finset.mem_singleton.mp hm4] at hp4
          exact Finset.disjoint_left.mp (hA_disj j4 k4 hne) hp4 hq4
    have hdisj_outer : Set.PairwiseDisjoint
        (↑(Finset.univ.filter (fun j3 : Fin 38 =>
          (0 : Fin 38) < j3 ∧ 2 * bNum_t263 0 + 3 * bNum_t263 j3.val < 10000)))
        (fun j3 => (Finset.univ.filter (fun j4 : Fin 38 => j3 < j4)).biUnion fun j4 =>
          (((A 0).powersetCard 2) ×ˢ ((A j3) ×ˢ (A j4))).image
            (fun x => x.1 ∪ ({x.2.1, x.2.2} : Finset ℕ))) := by
      intro j3 hj3 k3 hk3 hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro T hT1 hT2
      obtain ⟨j4, hj4, hT1'⟩ := Finset.mem_biUnion.mp hT1
      obtain ⟨k4, hk4, hT2'⟩ := Finset.mem_biUnion.mp hT2
      obtain ⟨⟨S1, ⟨p3, p4⟩⟩, hp, rfl⟩ := Finset.mem_image.mp hT1'
      obtain ⟨⟨S2, ⟨q3, q4⟩⟩, hq, heq⟩ := Finset.mem_image.mp hT2'
      simp only [Finset.mem_product] at hp hq
      obtain ⟨hS1, hp3, hp4⟩ := hp
      obtain ⟨hS2, hq3, hq4⟩ := hq
      have hj3pos : (0 : Fin 38) < j3 := (Finset.mem_filter.mp hj3).2.1
      have hk3pos : (0 : Fin 38) < k3 := (Finset.mem_filter.mp hk3).2.1
      have hj34 : j3 < j4 := (Finset.mem_filter.mp hj4).2
      have hk34 : k3 < k4 := (Finset.mem_filter.mp hk4).2
      have h34 : p4 < p3 := hA_ord j3 j4 hj34 p3 hp3 p4 hp4
      have hq34 : q4 < q3 := hA_ord k3 k4 hk34 q3 hq3 q4 hq4
      have hp3_not0 : p3 ∉ A 0 := Finset.disjoint_left.mp (hA_disj j3 0 (ne_of_gt hj3pos)) hp3
      have hq3_not0 : q3 ∉ A 0 := Finset.disjoint_left.mp (hA_disj k3 0 (ne_of_gt hk3pos)) hq3
      have hm1 : p3 ∈ ({q3, q4} : Finset ℕ) := by
        have hm : p3 ∈ S2 ∪ ({q3, q4} : Finset ℕ) := heq ▸ Finset.mem_union_right _ (by simp)
        rcases Finset.mem_union.mp hm with hS | hp'
        · exact absurd ((Finset.mem_powersetCard.mp hS2).1 hS) hp3_not0
        · exact hp'
      have hm2 : q3 ∈ ({p3, p4} : Finset ℕ) := by
        have hm : q3 ∈ S1 ∪ ({p3, p4} : Finset ℕ) := heq.symm ▸ Finset.mem_union_right _ (by simp)
        rcases Finset.mem_union.mp hm with hS | hp'
        · exact absurd ((Finset.mem_powersetCard.mp hS1).1 hS) hq3_not0
        · exact hp'
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm1 hm2
      have heq3 : p3 = q3 := by omega
      rw [heq3] at hp3
      exact Finset.disjoint_left.mp (hA_disj j3 k3 hne) hp3 hq3
    dsimp only [contrib, F4_00]
    rw [Finset.sum_biUnion hdisj_outer]
    have hsum_eq : (sT4_00_t263 : ℝ) =
        ∑ j3 ∈ Finset.univ.filter (fun j3 : Fin 38 =>
            (0 : Fin 38) < j3 ∧ 2 * bNum_t263 0 + 3 * bNum_t263 j3.val < 10000),
          ∑ j4 ∈ Finset.univ.filter (fun j4 : Fin 38 => j3 < j4),
            (tailInt_t263 j4.val (2 * aNum_t263 0 + aNum_t263 j3.val + aNum_t263 j4.val) : ℝ) := by
      unfold sT4_00_t263
      rw [sumIco_eq_fin38_filter_t263]
      have hf : Finset.univ.filter (fun j3 : Fin 38 =>
            (0 : Fin 38) < j3 ∧ 2 * bNum_t263 0 + 3 * bNum_t263 j3.val < 10000) =
          (Finset.univ.filter (fun j3 : Fin 38 => 1 ≤ j3.val)).filter
            (fun j3 : Fin 38 => 2 * bNum_t263 0 + 3 * bNum_t263 j3.val < 10000) := by
        ext j3; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def, Fin.val_zero]; omega
      rw [hf, Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro j3 _
      split_ifs with hcond
      · rw [sumIco_eq_fin38_filter_t263]
        congr 1; ext j4; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def]; omega
      · simp
    rw [hsum_eq, Finset.sum_div, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j3 hj3
    obtain ⟨_, hj3pos, hcond3⟩ := Finset.mem_filter.mp hj3
    rw [Finset.sum_biUnion (hdisj_inner j3 hj3pos), Finset.sum_div, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j4 hj4
    have hj34 : j3 < j4 := (Finset.mem_filter.mp hj4).2
    have hj3_ne0 : j3 ≠ 0 := ne_of_gt hj3pos
    have hj4_ne0 : j4 ≠ 0 := ne_of_gt (lt_trans hj3pos hj34)
    have hinj : Set.InjOn (fun x : Finset ℕ × (ℕ × ℕ) => x.1 ∪ ({x.2.1, x.2.2} : Finset ℕ))
        (((A 0).powersetCard 2) ×ˢ ((A j3) ×ˢ (A j4))) := by
      rintro ⟨S1, ⟨p3, p4⟩⟩ hp ⟨S2, ⟨q3, q4⟩⟩ hq heq
      rw [Finset.mem_coe] at hp hq
      simp only [Finset.mem_product] at hp hq
      obtain ⟨hS1, hp3, hp4⟩ := hp
      obtain ⟨hS2, hq3, hq4⟩ := hq
      have hS1sub := (Finset.mem_powersetCard.mp hS1).1
      have hS2sub := (Finset.mem_powersetCard.mp hS2).1
      have hS_eq : S1 = S2 := by
        ext x
        have hx : x ∈ (S1 ∪ {p3, p4}) ∩ A 0 ↔ x ∈ (S2 ∪ {q3, q4}) ∩ A 0 := by rw [heq]
        have h1 : (S1 ∪ {p3, p4}) ∩ A 0 = S1 := by
          ext y; simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨hy | rfl | rfl, hy0⟩
            · exact hy
            · exact absurd hy0 (Finset.disjoint_left.mp (hA_disj j3 0 hj3_ne0) hp3)
            · exact absurd hy0 (Finset.disjoint_left.mp (hA_disj j4 0 hj4_ne0) hp4)
          · intro hy; exact ⟨Or.inl hy, hS1sub hy⟩
        have h2 : (S2 ∪ {q3, q4}) ∩ A 0 = S2 := by
          ext y; simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨hy | rfl | rfl, hy0⟩
            · exact hy
            · exact absurd hy0 (Finset.disjoint_left.mp (hA_disj j3 0 hj3_ne0) hq3)
            · exact absurd hy0 (Finset.disjoint_left.mp (hA_disj j4 0 hj4_ne0) hq4)
          · intro hy; exact ⟨Or.inl hy, hS2sub hy⟩
        rwa [h1, h2] at hx
      have hp3_eq : p3 = q3 := by
        have hm : p3 ∈ S2 ∪ ({q3, q4} : Finset ℕ) := heq ▸ Finset.mem_union_right _ (by simp)
        rcases Finset.mem_union.mp hm with hS | hp'
        · exact absurd (hS2sub hS) (Finset.disjoint_left.mp (hA_disj j3 0 hj3_ne0) hp3)
        · rcases Finset.mem_insert.mp hp' with rfl | h4
          · rfl
          · rw [Finset.mem_singleton.mp h4] at hp3
            exact absurd (Finset.disjoint_left.mp (hA_disj j3 j4 (ne_of_lt hj34)) hp3 hq4) id
      have hp4_eq : p4 = q4 := by
        have hm : p4 ∈ S2 ∪ ({q3, q4} : Finset ℕ) := heq ▸ Finset.mem_union_right _ (by simp)
        rcases Finset.mem_union.mp hm with hS | hp'
        · exact absurd (hS2sub hS) (Finset.disjoint_left.mp (hA_disj j4 0 hj4_ne0) hp4)
        · rcases Finset.mem_insert.mp hp' with rfl | h4
          · exact absurd (Finset.disjoint_left.mp (hA_disj j4 j3 (ne_of_gt hj34)) hp4 hq3) id
          · exact Finset.mem_singleton.mp h4
      rw [hS_eq, hp3_eq, hp4_eq]
    rw [Finset.sum_image hinj]
    have hcard_prod : (((A 0).powersetCard 2) ×ˢ ((A j3) ×ˢ (A j4))).card = (101 * 100 / 2) * 100 := by
      rw [Finset.card_product, Finset.card_product, Finset.card_powersetCard,
          hA_card 0, hA_card j3, hA_card j4, mClust_t263, mClust_t263, mClust_t263,
          if_pos rfl, if_neg (fun h => hj3_ne0 (Fin.ext h)), if_neg (fun h => hj4_ne0 (Fin.ext h))]
      decide
    have hterm : ∀ x ∈ ((A 0).powersetCard 2) ×ˢ ((A j3) ×ˢ (A j4)),
        (1 / 250 : ℝ) ^ 2 * (1 / 206 : ℝ) ^ 2 *
          ((tailInt_t263 j4.val (2 * aNum_t263 0 + aNum_t263 j3.val + aNum_t263 j4.val) : ℝ) / 10000) ≤
        (∏ p ∈ x.1 ∪ ({x.2.1, x.2.2} : Finset ℕ), g p) *
          ∑ i : Fin 38, ∑ q ∈ A i,
            if x.1 ∪ ({x.2.1, x.2.2} : Finset ℕ) ∈ (PP.filter (fun p => q < p)).powerset.filter
                (fun T => rosserUpper118TwoI D T ∧ Even T.card ∧
                  D ≤ ((∏ p ∈ T, p : ℕ) : ℝ) * (q : ℝ) ^ 3)
            then (∏ p ∈ PP.filter (fun p => q ≤ p), (1 - g p)⁻¹) * g q else 0 := by
      rintro ⟨S, ⟨p3, p4⟩⟩ hx
      simp only [Finset.mem_product] at hx
      obtain ⟨hS, hp3, hp4⟩ := hx
      obtain ⟨hSsub, hScard⟩ := Finset.mem_powersetCard.mp hS
      obtain ⟨a1, a2, hane, rfl⟩ := Finset.card_eq_two.mp hScard
      have ha1 : a1 ∈ A 0 := hSsub (Finset.mem_insert_self _ _)
      have ha2 : a2 ∈ A 0 := hSsub (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
      -- Order a1, a2 as p1 > p2
      have h34 : p4 < p3 := hA_ord j3 j4 hj34 p3 hp3 p4 hp4
      set p1 := max a1 a2
      set p2 := min a1 a2
      have h12 : p2 < p1 := by
        rcases lt_or_gt_of_ne hane with hlt | hgt
        · simp [p1, p2, max_eq_right hlt.le, min_eq_left hlt.le, hlt]
        · simp [p1, p2, max_eq_left hgt.le, min_eq_right hgt.le, hgt]
      have hp1 : p1 ∈ A 0 := by
        rcases le_total a1 a2 with hle | hle
        · simpa [p1, max_eq_right hle] using ha2
        · simpa [p1, max_eq_left hle] using ha1
      have hp2 : p2 ∈ A 0 := by
        rcases le_total a1 a2 with hle | hle
        · simpa [p2, min_eq_left hle] using ha1
        · simpa [p2, min_eq_right hle] using ha2
      have h23 : p3 < p2 := hA_ord 0 j3 hj3pos p2 hp2 p3 hp3
      have hset_eq : ({a1, a2} : Finset ℕ) ∪ {p3, p4} = {p1, p2, p3, p4} := by
        rcases le_total a1 a2 with hle | hle
        · ext z; simp [p1, p2, max_eq_right hle, min_eq_left hle]; tauto
        · ext z; simp [p1, p2, max_eq_left hle, min_eq_right hle]; tauto
      rw [hset_eq]
      have hg1 : g p1 = 1 / 250 := by dsimp only [g]; rw [if_pos hp1]
      have hg2 : g p2 = 1 / 250 := by dsimp only [g]; rw [if_pos hp2]
      have hg3 : g p3 = 1 / 206 := by dsimp only [g]; rw [if_neg (Finset.disjoint_left.mp (hA_disj j3 0 hj3_ne0) hp3)]
      have hg4 : g p4 = 1 / 206 := by dsimp only [g]; rw [if_neg (Finset.disjoint_left.mp (hA_disj j4 0 hj4_ne0) hp4)]
      have hprodg : ∏ p ∈ ({p1, p2, p3, p4} : Finset ℕ), g p = (1 / 250 : ℝ) ^ 2 * (1 / 206 : ℝ) ^ 2 := by
        rw [Finset.prod_insert (by simp; omega), Finset.prod_insert (by simp; omega),
            Finset.prod_pair (Nat.ne_of_gt h34), hg1, hg2, hg3, hg4]
        ring
      rw [hprodg]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply hsingle_T_lb {p1, p2, p3, p4} j4 (2 * aNum_t263 0 + aNum_t263 j3.val + aNum_t263 j4.val)
      · apply rosserUpper_quad_t263 D p1 p2 p3 p4 h12 h23 h34
          (hp3_lt p1 (Finset.mem_biUnion.mpr ⟨0, Finset.mem_univ _, hp1⟩))
        have hexp3 : (bNum_t263 0 : ℝ) / 10000 + (bNum_t263 0 : ℝ) / 10000 +
            3 * ((bNum_t263 j3.val : ℝ) / 10000) < 1 := by
          have hcr : 2 * (bNum_t263 0 : ℝ) + 3 * (bNum_t263 j3.val : ℝ) < 10000 := by
            exact_mod_cast hcond3
          linarith
        have hp3_le : (p3 : ℝ) ^ 3 ≤ D ^ (3 * ((bNum_t263 j3.val : ℝ) / 10000)) := by
          calc (p3 : ℝ) ^ 3 ≤ (D ^ ((bNum_t263 j3.val : ℝ) / 10000)) ^ 3 :=
                pow_le_pow_left₀ (Nat.cast_nonneg p3) (hA_prop j3 p3 hp3).2.2 3
            _ = D ^ (3 * ((bNum_t263 j3.val : ℝ) / 10000)) := by
                rw [← Real.rpow_natCast, ← Real.rpow_mul hD_pos.le]; ring_nf
        calc (p1 : ℝ) * (p2 : ℝ) * (p3 : ℝ) ^ 3
            ≤ D ^ ((bNum_t263 0 : ℝ) / 10000) * D ^ ((bNum_t263 0 : ℝ) / 10000) *
              D ^ (3 * ((bNum_t263 j3.val : ℝ) / 10000)) := by
              gcongr
              · exact (hA_prop 0 p1 hp1).2.2
              · exact (hA_prop 0 p2 hp2).2.2
          _ = D ^ ((bNum_t263 0 : ℝ) / 10000 + (bNum_t263 0 : ℝ) / 10000 +
              3 * ((bNum_t263 j3.val : ℝ) / 10000)) := by
              rw [← Real.rpow_add hD_pos, ← Real.rpow_add hD_pos]
          _ < D ^ (1 : ℝ) := Real.rpow_lt_rpow_of_exponent_lt hD_gt_1 hexp3
          _ = D := Real.rpow_one D
      · rw [Finset.card_insert_of_notMem (by simp; omega),
            Finset.card_insert_of_notMem (by simp; omega),
            Finset.card_pair (Nat.ne_of_gt h34)]
        exact ⟨2, rfl⟩
      · intro p hp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hp
        rcases hp with rfl | rfl | rfl | rfl
        · exact ⟨0, Fin.zero_le _, hp1⟩
        · exact ⟨0, Fin.zero_le _, hp2⟩
        · exact ⟨j3, hj34.le, hp3⟩
        · exact ⟨j4, le_rfl, hp4⟩
      · rw [Finset.prod_insert (by simp; omega), Finset.prod_insert (by simp; omega),
            Finset.prod_pair (Nat.ne_of_gt h34)]
        push_cast
        calc D ^ (((2 * aNum_t263 0 + aNum_t263 j3.val + aNum_t263 j4.val : ℕ) : ℝ) / 10000)
            = D ^ ((aNum_t263 0 : ℝ) / 10000 + (aNum_t263 0 : ℝ) / 10000 +
                (aNum_t263 j3.val : ℝ) / 10000 + (aNum_t263 j4.val : ℝ) / 10000) := by
                push_cast; ring_nf
          _ = D ^ ((aNum_t263 0 : ℝ) / 10000) * D ^ ((aNum_t263 0 : ℝ) / 10000) *
                D ^ ((aNum_t263 j3.val : ℝ) / 10000) * D ^ ((aNum_t263 j4.val : ℝ) / 10000) := by
                rw [Real.rpow_add hD_pos, Real.rpow_add hD_pos, Real.rpow_add hD_pos]
          _ ≤ (p1 : ℝ) * (p2 : ℝ) * (p3 : ℝ) * (p4 : ℝ) := by
                gcongr
                · exact (hA_prop 0 p1 hp1).2.1
                · exact (hA_prop 0 p2 hp2).2.1
                · exact (hA_prop j3 p3 hp3).2.1
                · exact (hA_prop j4 p4 hp4).2.1
    calc (101 * 100 / 2 : ℝ) * (1 / 250 : ℝ) ^ 2 * ((10 : ℝ) * (1 / 206 : ℝ)) ^ 2 *
          ((tailInt_t263 j4.val (2 * aNum_t263 0 + aNum_t263 j3.val + aNum_t263 j4.val) : ℝ) / 10000)
        = ∑ _x ∈ ((A 0).powersetCard 2) ×ˢ ((A j3) ×ˢ (A j4)),
            (1 / 250 : ℝ) ^ 2 * (1 / 206 : ℝ) ^ 2 *
              ((tailInt_t263 j4.val (2 * aNum_t263 0 + aNum_t263 j3.val + aNum_t263 j4.val) : ℝ) / 10000) := by
            rw [Finset.sum_const, hcard_prod, nsmul_eq_mul]; norm_num; ring
      _ ≤ _ := Finset.sum_le_sum hterm
  -- Helper: disjointness of quad sets with distinct cluster tuples
  have hquad_disj : ∀ (j1 j2 j3 j4 k1 k2 k3 k4 : Fin 38),
      j1 < j2 → j2 < j3 → j3 < j4 → k1 < k2 → k2 < k3 → k3 < k4 →
      (j1, j2, j3, j4) ≠ (k1, k2, k3, k4) →
      Disjoint
        ((((A j1) ×ˢ (A j2)) ×ˢ ((A j3) ×ˢ (A j4))).image (fun x => ({x.1.1, x.1.2, x.2.1, x.2.2} : Finset ℕ)))
        ((((A k1) ×ˢ (A k2)) ×ˢ ((A k3) ×ˢ (A k4))).image (fun x => ({x.1.1, x.1.2, x.2.1, x.2.2} : Finset ℕ))) := by
    intro j1 j2 j3 j4 k1 k2 k3 k4 hj12 hj23 hj34 hk12 hk23 hk34 hne
    rw [Finset.disjoint_left]
    intro T hT1 hT2
    obtain ⟨⟨⟨p1, p2⟩, ⟨p3, p4⟩⟩, hp, rfl⟩ := Finset.mem_image.mp hT1
    obtain ⟨⟨⟨q1, q2⟩, ⟨q3, q4⟩⟩, hq, heq⟩ := Finset.mem_image.mp hT2
    simp only [Finset.mem_product] at hp hq
    obtain ⟨⟨hp1, hp2⟩, ⟨hp3, hp4⟩⟩ := hp
    obtain ⟨⟨hq1, hq2⟩, ⟨hq3, hq4⟩⟩ := hq
    -- The 4 elements of T are strictly ordered p4 < p3 < p2 < p1 and q4 < q3 < q2 < q1, so p_r = q_r!
    have h12 : p2 < p1 := hA_ord j1 j2 hj12 p1 hp1 p2 hp2
    have h23 : p3 < p2 := hA_ord j2 j3 hj23 p2 hp2 p3 hp3
    have h34 : p4 < p3 := hA_ord j3 j4 hj34 p3 hp3 p4 hp4
    have hq12 : q2 < q1 := hA_ord k1 k2 hk12 q1 hq1 q2 hq2
    have hq23 : q3 < q2 := hA_ord k2 k3 hk23 q2 hq2 q3 hq3
    have hq34 : q4 < q3 := hA_ord k3 k4 hk34 q3 hq3 q4 hq4
    have hmem : ∀ x, x ∈ ({p1, p2, p3, p4} : Finset ℕ) ↔ x ∈ ({q1, q2, q3, q4} : Finset ℕ) :=
      fun x => by rw [heq]
    have e1 : p1 = q1 := by
      have m1 := (hmem p1).mp (by simp); have m2 := (hmem q1).mpr (by simp)
      simp only [Finset.mem_insert, Finset.mem_singleton] at m1 m2; omega
    have e2 : p2 = q2 := by
      have m1 := (hmem p2).mp (by simp); have m2 := (hmem q2).mpr (by simp)
      simp only [Finset.mem_insert, Finset.mem_singleton] at m1 m2; omega
    have e3 : p3 = q3 := by
      have m1 := (hmem p3).mp (by simp); have m2 := (hmem q3).mpr (by simp)
      simp only [Finset.mem_insert, Finset.mem_singleton] at m1 m2; omega
    have e4 : p4 = q4 := by
      have m1 := (hmem p4).mp (by simp); have m2 := (hmem q4).mpr (by simp)
      simp only [Finset.mem_insert, Finset.mem_singleton] at m1 m2; omega
    have hj1k1 : j1 = k1 := by
      by_contra hc; exact Finset.disjoint_left.mp (hA_disj j1 k1 hc) hp1 (e1 ▸ hq1)
    have hj2k2 : j2 = k2 := by
      by_contra hc; exact Finset.disjoint_left.mp (hA_disj j2 k2 hc) hp2 (e2 ▸ hq2)
    have hj3k3 : j3 = k3 := by
      by_contra hc; exact Finset.disjoint_left.mp (hA_disj j3 k3 hc) hp3 (e3 ▸ hq3)
    have hj4k4 : j4 = k4 := by
      by_contra hc; exact Finset.disjoint_left.mp (hA_disj j4 k4 hc) hp4 (e4 ▸ hq4)
    exact hne (by rw [hj1k1, hj2k2, hj3k3, hj4k4])
  -- Bound 5: contrib F4_0
  have hb_4_0 : (101 : ℝ) * (1 / 250 : ℝ) * ((10 : ℝ) * (1 / 206 : ℝ)) ^ 3 * ((sT4_0_t263 : ℝ) / 10000) ≤
      contrib F4_0 := by
    dsimp only [contrib, F4_0]
    rw [Finset.sum_biUnion]
    · have hsum_eq : (sT4_0_t263 : ℝ) =
          ∑ j2 ∈ Finset.univ.filter (fun j2 : Fin 38 => (0 : Fin 38) < j2),
            ∑ j3 ∈ Finset.univ.filter (fun j3 : Fin 38 =>
                j2 < j3 ∧ bNum_t263 0 + bNum_t263 j2.val + 3 * bNum_t263 j3.val < 10000),
              ∑ j4 ∈ Finset.univ.filter (fun j4 : Fin 38 => j3 < j4),
                (tailInt_t263 j4.val (aNum_t263 0 + aNum_t263 j2.val + aNum_t263 j3.val + aNum_t263 j4.val) : ℝ) := by
        unfold sT4_0_t263 sT4_one_t263
        rw [sumIco_eq_fin38_filter_t263]
        refine Finset.sum_congr (by ext j2; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def, Fin.val_zero]; omega) fun j2 _ => ?_
        rw [sumIco_eq_fin38_filter_t263]
        have hf : Finset.univ.filter (fun j3 : Fin 38 =>
              j2 < j3 ∧ bNum_t263 0 + bNum_t263 j2.val + 3 * bNum_t263 j3.val < 10000) =
            (Finset.univ.filter (fun j3 : Fin 38 => j2.val + 1 ≤ j3.val)).filter
              (fun j3 : Fin 38 => bNum_t263 0 + bNum_t263 j2.val + 3 * bNum_t263 j3.val < 10000) := by
          ext j3; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def]; omega
        rw [hf, Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro j3 _
        split_ifs with hcond
        · rw [sumIco_eq_fin38_filter_t263]
          congr 1; ext j4; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def]; omega
        · simp
      rw [hsum_eq, Finset.sum_div, Finset.mul_sum]
      apply Finset.sum_le_sum
      intro j2 hj2
      have hj2pos : (0 : Fin 38) < j2 := (Finset.mem_filter.mp hj2).2
      rw [Finset.sum_biUnion, Finset.sum_div, Finset.mul_sum]
      · apply Finset.sum_le_sum
        intro j3 hj3
        obtain ⟨_, hj23, hcond3⟩ := Finset.mem_filter.mp hj3
        rw [Finset.sum_biUnion, Finset.sum_div, Finset.mul_sum]
        · apply Finset.sum_le_sum
          intro j4 hj4
          have h := hquad_contrib 0 j2 j3 j4 hj2pos hj23 (Finset.mem_filter.mp hj4).2 hcond3
          simpa [mClust_t263] using h
        · intro j4 hj4 k4 hk4 hne
          exact hquad_disj 0 j2 j3 j4 0 j2 j3 k4 hj2pos hj23 (Finset.mem_filter.mp hj4).2
            hj2pos hj23 (Finset.mem_filter.mp hk4).2 (by simp [hne])
      · intro j3 hj3 k3 hk3 hne
        change Disjoint _ _
        rw [Finset.disjoint_biUnion_left]
        intro j4 hj4
        rw [Finset.disjoint_biUnion_right]
        intro k4 hk4
        exact hquad_disj 0 j2 j3 j4 0 j2 k3 k4 hj2pos (Finset.mem_filter.mp hj3).2.1
          (Finset.mem_filter.mp hj4).2 hj2pos (Finset.mem_filter.mp hk3).2.1
          (Finset.mem_filter.mp hk4).2 (by simp [hne])
    · intro j2 hj2 k2 hk2 hne
      change Disjoint _ _
      rw [Finset.disjoint_biUnion_left]
      intro j3 hj3
      rw [Finset.disjoint_biUnion_left]
      intro j4 hj4
      rw [Finset.disjoint_biUnion_right]
      intro k3 hk3
      rw [Finset.disjoint_biUnion_right]
      intro k4 hk4
      exact hquad_disj 0 j2 j3 j4 0 k2 k3 k4 (Finset.mem_filter.mp hj2).2
        (Finset.mem_filter.mp hj3).2.1 (Finset.mem_filter.mp hj4).2
        (Finset.mem_filter.mp hk2).2 (Finset.mem_filter.mp hk3).2.1
        (Finset.mem_filter.mp hk4).2 (by simp [hne])
  -- Bound 6: contrib F4_j
  have hb_4_j : ((10 : ℝ) * (1 / 206 : ℝ)) ^ 4 * ((sT4_j_t263 : ℝ) / 10000) ≤ contrib F4_j := by
    dsimp only [contrib, F4_j]
    rw [Finset.sum_biUnion]
    · have hsum_eq : (sT4_j_t263 : ℝ) =
          ∑ j1 ∈ Finset.univ.filter (fun j1 : Fin 38 => (0 : Fin 38) < j1 ∧ j1.val < 6),
            ∑ j2 ∈ Finset.univ.filter (fun j2 : Fin 38 => j1 < j2),
              ∑ j3 ∈ Finset.univ.filter (fun j3 : Fin 38 =>
                  j2 < j3 ∧ bNum_t263 j1.val + bNum_t263 j2.val + 3 * bNum_t263 j3.val < 10000),
                ∑ j4 ∈ Finset.univ.filter (fun j4 : Fin 38 => j3 < j4),
                  (tailInt_t263 j4.val (aNum_t263 j1.val + aNum_t263 j2.val + aNum_t263 j3.val + aNum_t263 j4.val) : ℝ) := by
        unfold sT4_j_t263
        rw [sumIco_eq_finset_t263 1 6 (by omega)]
        have h6 : ∑ x ∈ Finset.Ico 1 6, (sT4_one_t263 x : ℝ) =
            ∑ j1 ∈ Finset.univ.filter (fun j1 : Fin 38 => (0 : Fin 38) < j1 ∧ j1.val < 6),
              (sT4_one_t263 j1.val : ℝ) := by
          refine Finset.sum_bij (fun x hx => ⟨x, by have := (Finset.mem_Ico.mp hx).2; omega⟩) ?_ ?_ ?_ ?_
          · intro x hx
            obtain ⟨h1, h6⟩ := Finset.mem_Ico.mp hx
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, h6⟩
          · intro x1 _ x2 _ heq; exact congrArg Fin.val heq
          · intro j1 hj1
            obtain ⟨_, hpos, h6⟩ := Finset.mem_filter.mp hj1
            exact ⟨j1.val, Finset.mem_Ico.mpr ⟨hpos, h6⟩, Fin.ext rfl⟩
          · intro x _; rfl
        rw [h6]
        apply Finset.sum_congr rfl
        intro j1 _
        unfold sT4_one_t263
        rw [sumIco_eq_fin38_filter_t263]
        refine Finset.sum_congr (by ext j2; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def]; omega) fun j2 _ => ?_
        rw [sumIco_eq_fin38_filter_t263]
        have hf : Finset.univ.filter (fun j3 : Fin 38 =>
              j2 < j3 ∧ bNum_t263 j1.val + bNum_t263 j2.val + 3 * bNum_t263 j3.val < 10000) =
            (Finset.univ.filter (fun j3 : Fin 38 => j2.val + 1 ≤ j3.val)).filter
              (fun j3 : Fin 38 => bNum_t263 j1.val + bNum_t263 j2.val + 3 * bNum_t263 j3.val < 10000) := by
          ext j3; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def]; omega
        rw [hf, Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro j3 _
        split_ifs with hcond
        · rw [sumIco_eq_fin38_filter_t263]
          congr 1; ext j4; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def]; omega
        · simp
      rw [hsum_eq, Finset.sum_div, Finset.mul_sum]
      apply Finset.sum_le_sum
      intro j1 hj1
      have hj1_ne0 : j1.val ≠ 0 := Nat.ne_of_gt (Finset.mem_filter.mp hj1).2.1
      rw [Finset.sum_biUnion, Finset.sum_div, Finset.mul_sum]
      · apply Finset.sum_le_sum
        intro j2 hj2
        have hj12 : j1 < j2 := (Finset.mem_filter.mp hj2).2
        rw [Finset.sum_biUnion, Finset.sum_div, Finset.mul_sum]
        · apply Finset.sum_le_sum
          intro j3 hj3
          obtain ⟨_, hj23, hcond3⟩ := Finset.mem_filter.mp hj3
          rw [Finset.sum_biUnion, Finset.sum_div, Finset.mul_sum]
          · apply Finset.sum_le_sum
            intro j4 hj4
            have h := hquad_contrib j1 j2 j3 j4 hj12 hj23 (Finset.mem_filter.mp hj4).2 hcond3
            simp only [mClust_t263, if_neg hj1_ne0] at h
            convert h using 1
            ring
          · intro j4 hj4 k4 hk4 hne
            exact hquad_disj j1 j2 j3 j4 j1 j2 j3 k4 hj12 hj23 (Finset.mem_filter.mp hj4).2
              hj12 hj23 (Finset.mem_filter.mp hk4).2 (by simp [hne])
        · intro j3 hj3 k3 hk3 hne
          change Disjoint _ _
          rw [Finset.disjoint_biUnion_left]
          intro j4 hj4
          rw [Finset.disjoint_biUnion_right]
          intro k4 hk4
          exact hquad_disj j1 j2 j3 j4 j1 j2 k3 k4 hj12 (Finset.mem_filter.mp hj3).2.1
            (Finset.mem_filter.mp hj4).2 hj12 (Finset.mem_filter.mp hk3).2.1
            (Finset.mem_filter.mp hk4).2 (by simp [hne])
      · intro j2 hj2 k2 hk2 hne
        change Disjoint _ _
        rw [Finset.disjoint_biUnion_left]
        intro j3 hj3
        rw [Finset.disjoint_biUnion_left]
        intro j4 hj4
        rw [Finset.disjoint_biUnion_right]
        intro k3 hk3
        rw [Finset.disjoint_biUnion_right]
        intro k4 hk4
        exact hquad_disj j1 j2 j3 j4 j1 k2 k3 k4 (Finset.mem_filter.mp hj2).2
          (Finset.mem_filter.mp hj3).2.1 (Finset.mem_filter.mp hj4).2
          (Finset.mem_filter.mp hk2).2 (Finset.mem_filter.mp hk3).2.1
          (Finset.mem_filter.mp hk4).2 (by simp [hne])
    · intro j1 _ k1 _ hne
      change Disjoint _ _
      rw [Finset.disjoint_biUnion_left]
      intro j2 hj2
      rw [Finset.disjoint_biUnion_left]
      intro j3 hj3
      rw [Finset.disjoint_biUnion_left]
      intro j4 hj4
      rw [Finset.disjoint_biUnion_right]
      intro k2 hk2
      rw [Finset.disjoint_biUnion_right]
      intro k3 hk3
      rw [Finset.disjoint_biUnion_right]
      intro k4 hk4
      exact hquad_disj j1 j2 j3 j4 k1 k2 k3 k4 (Finset.mem_filter.mp hj2).2
        (Finset.mem_filter.mp hj3).2.1 (Finset.mem_filter.mp hj4).2
        (Finset.mem_filter.mp hk2).2 (Finset.mem_filter.mp hk3).2.1
        (Finset.mem_filter.mp hk4).2 (by simp [hne])
  -- Combine all 6 bounds and derive the contradiction!
  have hcomb : (1793 : ℝ) / 1000 < Real.exp Real.eulerMascheroniConstant + 1 / 100 := by
    have hnum := numeric_lb_gt_t263
    linarith [hdiv, hmain_ge_Fall, hcontrib_split, hb_2_00, hb_2_0j, hb_2_jj, hb_4_00, hb_4_0, hb_4_j]
  linarith [exp_gamma_lt_t263]

end LeanLab.Cai2002

#print axioms LeanLab.Cai2002.leaf118TwoB_buchstab_sum_false_t263
