import LeanLab.ExceptionalSet.SPLIT_lemma6
import LeanLab.ExceptionalSet.SPLIT_leaf_even_good_moment
import LeanLab.ExceptionalSet.ETDQ4Split
import LeanLab.ExceptionalSet.Prep1122MainWire

/-!
Brudern and Perelli 1998, Lemma 6, pages 362 and 367 to 369.
https://doi.org/10.5802/aif.1621
AI wrote the Lean code. Goldbach is open.
-/

namespace LeanLab.ExceptionalSet.Task736

open Finset Real
open LeanLab.ExceptionalSet.BrudernPerelli1998 (F)
open LeanLab.ExceptionalSet.U1539
open LeanLab.ExceptionalSet.UpJ200

/-- Displays 29 and 30 on the sealed closed window. Conditional on Lemma 10. -/
theorem parity_moment_closed_of_lemma10 (h10 : Lemma10)
    (γ : ℝ) (h1 : 1 < γ) (h2 : γ < 3 / 2) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ < δ₀ →
      ∃ κ₀ : ℝ, 0 < κ₀ ∧ ∀ κ : ℝ, 0 < κ → κ ≤ κ₀ →
        ∃ B : ℝ, 0 < B ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
          ∀ j : ℤ, (j = 0 ∨ j = 1) →
            (∑ n ∈ (Icc ((N + 1) / 2) N).filter (fun n => Even (nu γ n + j)),
              ‖R1 (F γ N ^ (6 * δ)) (F γ N) (nu γ n - j + 1)‖ ^ 2) ≤
              B * N * F γ N ^ 2 * calE γ κ N ^ (-(1 / 3 : ℝ)) := by
  classical
  have h4 := ETDQ4.lemma4_of_lemma10_split h10
  have h9 := Prep1121Lemma9Wire.lemma9_of_lemma10_lemma4_wired h10 h4
  obtain ⟨δ₀, hδ₀, hm⟩ := Prep1122MainWire.parity_moment_of_inputs h4 h9 h10 γ h1 h2
  refine ⟨δ₀, hδ₀, fun δ hδ hδs => ?_⟩
  obtain ⟨κ₀, hκ₀, hm⟩ := hm δ hδ hδs
  refine ⟨κ₀, hκ₀, fun κ hκ hκs => ?_⟩
  obtain ⟨B, hB, Nm, hm⟩ := hm κ hκ hκs
  obtain ⟨Nl, hl⟩ := UpJ200.Decomp467a.log_F_sq_le_calE_twelfth γ κ h1 h2 hκ
  obtain ⟨Nh, hh⟩ := SplitEvenGood.calE_half_le_N γ κ h1 hκ
  refine ⟨B + 4, by linarith, max Nm (max Nl (max Nh 3)), fun N hN j hj => ?_⟩
  have hNm : Nm ≤ N := by omega
  have hNl : Nl ≤ N := by omega
  have hNh : Nh ≤ N := by omega
  have hN3 : 3 ≤ N := by omega
  let X := F γ N
  let E := calE γ κ N
  let a := N / 2
  let f : ℕ → ℝ := fun n =>
    if Even (nu γ n + j) then ‖R1 (X ^ (6 * δ)) X (nu γ n - j + 1)‖ ^ 2 else 0
  have hsub : Icc ((N + 1) / 2) N ⊆ Icc a N := by
    intro n hn
    rw [mem_Icc] at hn ⊢
    exact ⟨by dsimp [a]; omega, hn.2⟩
  have hX2 := (F_ge_two_and_log γ h1 N hN3).1
  have hE0 : 0 < E := Real.exp_pos _
  have hE1 : 1 ≤ E := Real.one_le_exp
    (mul_nonneg hκ.le (Real.rpow_nonneg (Real.log_nonneg (by exact_mod_cast (show 1 ≤ N by omega))) _))
  have hlog_le : Real.log X ^ 2 ≤ (N : ℝ) * E ^ (-(1 / 3 : ℝ)) := by
    calc
      _ ≤ E ^ (1 / 12 : ℝ) := hl N hNl
      _ = E ^ (5 / 12 : ℝ) * E ^ (-(1 / 3 : ℝ)) := by
        rw [← Real.rpow_add hE0]
        norm_num
      _ ≤ (N : ℝ) * E ^ (-(1 / 3 : ℝ)) :=
        mul_le_mul_of_nonneg_right
          ((Real.rpow_le_rpow_of_exponent_le hE1 (by norm_num : (5 / 12 : ℝ) ≤ 1 / 2)).trans
            (hh N hNh)) (Real.rpow_nonneg hE0.le _)
  have hpoint : f a ≤ 4 * N * X ^ 2 * E ^ (-(1 / 3 : ℝ)) := by
    dsimp only [f]
    split
    · calc
        _ ≤ (2 * X * Real.log X) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) (leaf_R1_trivial_bound (X ^ (6 * δ)) X hX2 _) 2
        _ = 4 * X ^ 2 * Real.log X ^ 2 := by ring
        _ ≤ 4 * X ^ 2 * ((N : ℝ) * E ^ (-(1 / 3 : ℝ))) :=
          mul_le_mul_of_nonneg_left hlog_le (by positivity)
        _ = _ := by ring
    · positivity
  have hsum : (∑ n ∈ Ioc a N, f n) ≤ B * N * X ^ 2 * E ^ (-(1 / 3 : ℝ)) := by
    simpa only [Finset.sum_filter] using hm N hNm j hj
  rw [Finset.sum_filter]
  change (∑ n ∈ Icc ((N + 1) / 2) N, f n) ≤ _
  calc
    _ ≤ ∑ n ∈ Icc a N, f n :=
      sum_le_sum_of_subset_of_nonneg hsub (by intro n _ _; dsimp only [f]; split <;> positivity)
    _ = f a + ∑ n ∈ Ioc a N, f n :=
      (Finset.add_sum_Ioc_eq_sum_Icc (f := f) (show a ≤ N by dsimp [a]; omega)).symm
    _ ≤ (4 * N * X ^ 2 * E ^ (-(1 / 3 : ℝ))) + B * N * X ^ 2 * E ^ (-(1 / 3 : ℝ)) :=
      add_le_add hpoint hsum
    _ = _ := by ring

/-- The sealed statement of Lemma 6. Conditional on Lemma 10. -/
theorem lemma6_of_lemma10 (h10 : Lemma10) : Lemma6 := by
  classical
  intro γ h1 h2
  obtain ⟨δ₀, hδ₀, hm⟩ := parity_moment_closed_of_lemma10 h10 γ h1 h2
  refine ⟨δ₀, hδ₀, fun δ hδ hδs => ?_⟩
  obtain ⟨κ, hκ, hm⟩ := hm δ hδ hδs
  obtain ⟨B, hB, N₀, hm⟩ := hm κ hκ le_rfl
  let K := 2 * B + 1
  have hK : 0 < K := by dsimp [K]; positivity
  refine ⟨κ, K, hκ, N₀, fun N hN => ?_⟩
  let X := F γ N
  let E := calE γ κ N
  let s := Icc ((N + 1) / 2) N
  let f : ℕ → ℝ := fun n => ‖R1 (X ^ (6 * δ)) X (nuOdd γ n)‖
  have hE0 : 0 < E := Real.exp_pos _
  have hX0 : 0 < X := Real.exp_pos _
  have hmom : (∑ n ∈ s, f n ^ 2) ≤ 2 * B * N * X ^ 2 * E ^ (-(1 / 3 : ℝ)) := by
    change (∑ n ∈ Icc ((N + 1) / 2) N, ‖R1 (F γ N ^ (6 * δ)) (F γ N) (nuOdd γ n)‖ ^ 2) ≤ _
    rw [leaf_moment_parity]
    have he := hm N hN 0 (Or.inl rfl)
    simp only [add_zero, sub_zero] at he
    have ho := hm N hN 1 (Or.inr rfl)
    have hpar (n : ℕ) : Even (nu γ n + 1) ↔ ¬ Even (nu γ n) := by
      exact Int.even_add_one
    simp only [hpar, sub_add_cancel] at ho
    calc
      _ ≤ B * N * X ^ 2 * E ^ (-(1 / 3 : ℝ)) + B * N * X ^ 2 * E ^ (-(1 / 3 : ℝ)) :=
        add_le_add he ho
      _ = _ := by ring
  have hT : 0 < K * X * E ^ (-(1 / 8 : ℝ)) := by positivity
  apply (mul_le_mul_iff_left₀ (pow_pos hT 2)).mp
  refine (leaf_count_of_moment s f _ _ hT hmom).trans ?_
  have hK3 : 2 * B ≤ K ^ 3 := by
    have hK1 : 1 ≤ K := by dsimp [K]; linarith
    calc
      _ ≤ K := by dsimp [K]; linarith
      _ = 1 ^ (2 : ℕ) * K := by simp
      _ ≤ K ^ (2 : ℕ) * K :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ zero_le_one hK1 2) hK.le
      _ = _ := by ring
  have hpower : E ^ (-(1 / 3 : ℝ)) =
      E ^ (-(1 / 12 : ℝ)) * (E ^ (-(1 / 8 : ℝ))) ^ 2 := by
    rw [← Real.rpow_mul_natCast hE0.le, ← Real.rpow_add hE0]
    congr 1
    norm_num
  change _ ≤ (K * N * E ^ (-(1 / 12 : ℝ))) * (K * X * E ^ (-(1 / 8 : ℝ))) ^ 2
  calc
    _ ≤ K ^ 3 * N * X ^ 2 * E ^ (-(1 / 3 : ℝ)) := by gcongr
    _ = _ := by rw [hpower]; ring

end LeanLab.ExceptionalSet.Task736
