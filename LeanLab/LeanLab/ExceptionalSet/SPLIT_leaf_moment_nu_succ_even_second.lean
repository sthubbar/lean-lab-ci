import LeanLab.ExceptionalSet.Feed1122_moment_nu_succ_even

/-!
Split of the second-moment leaf on the even index block of the window
`F γ N / 2 < F γ n ≤ F γ N`, `n ≤ 2N + 1`.

The target bounds the excess of the sum of squares of
`(R1 (F γ N ^ (6 * δ)) (F γ N) (nu γ n + 1)).re` over the main term square
`|block| * (F γ N / 2)^2` on the even indices of the window. The argument splits
the index block by the parity of the floor value `nu γ n`: one leaf bounds the
same excess over the even block indices with `Even (nu γ n)`, and the other bounds
it over those with `¬ Even (nu γ n)`. The assembly restores the full even block
with the finite partition identities for the cardinality and the sum of squares
and adds the two constants.

AI wrote this Lean code. Binary Goldbach is open.
-/

namespace LeanLab.ExceptionalSet.U1539

namespace MomentNuSuccSplit

open Real Finset
open LeanLab.ExceptionalSet.BrudernPerelli1998 (F)

private theorem f_window_subset_Ioc_q7m2x9 (γ : ℝ) (hγ : 1 < γ) (N : ℕ) (hN : 16 ≤ N) :
    (Finset.range (2 * N + 1)).filter
        (fun n : ℕ => F γ N / 2 < F γ n ∧ F γ n ≤ F γ N) ⊆ Finset.Ioc (N / 2) N := by
  intro n hn
  obtain ⟨hnrange, hFlow, hFhigh⟩ := Finset.mem_filter.mp hn
  apply Finset.mem_Ioc.mpr
  constructor
  · by_contra hnlow
    have hnN : n ≤ N / 2 := by omega
    let m := max n 8
    have hm8 : 8 ≤ m := Nat.le_max_right _ _
    have hnm : n ≤ m := Nat.le_max_left _ _
    have hmN : 2 * m ≤ N := by dsimp [m]; omega
    have hmpos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
    have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
    have hmono : F γ n ≤ F γ m := by
      by_cases hn0 : n = 0
      · subst n
        have hlog : 0 ≤ Real.log (m : ℝ) :=
          Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ m))
        have hpow : 0 ≤ Real.log (m : ℝ) ^ γ := Real.rpow_nonneg hlog _
        simpa only [F, Nat.cast_zero, Real.log_zero, Real.zero_rpow (by linarith : γ ≠ 0),
          Real.exp_zero] using Real.one_le_exp_iff.mpr hpow
      · exact LeanLab.ExceptionalSet.BrudernPerelli1998.F_mono (by linarith) (by omega) hnm
    have hr := LeanLab.ExceptionalSet.UpJ200.Decomp371a.F_ratio_mono γ m N hγ
      (by exact_mod_cast hm8) (by exact_mod_cast (by omega : m ≤ N))
    have hcross : F γ m * N ≤ F γ N * m := (div_le_div_iff₀ hmpos hNpos).mp hr
    have hhalf : F γ m ≤ F γ N / 2 := by
      calc
        _ ≤ F γ N * m / N := (le_div_iff₀ hNpos).mpr hcross
        _ ≤ F γ N / 2 := by
          rw [div_le_div_iff₀ hNpos (by norm_num : (0 : ℝ) < 2)]
          have hmNr : 2 * (m : ℝ) ≤ N := by exact_mod_cast hmN
          have hFN : 0 < F γ N := Real.exp_pos _
          nlinarith [mul_le_mul_of_nonneg_left hmNr hFN.le]
    linarith
  · by_contra hnN
    have hstep : (1 : ℝ) ≤ (n : ℝ) - N := by
      have hr : (N : ℝ) + 1 ≤ n := by exact_mod_cast (by omega : N + 1 ≤ n)
      linarith
    have hg := LeanLab.ExceptionalSet.UpJ200.Decomp371a.F_growth γ N n hγ
      (by exact_mod_cast (by omega : 8 ≤ N)) (by exact_mod_cast (by omega : N ≤ n))
    have hγ0 : 0 ≤ γ := by linarith
    have hgap : 1 < F γ n - F γ N := by
      have hm := mul_le_mul_of_nonneg_left hstep hγ0
      nlinarith
    linarith

/-- LEAF: second moment excess on the even window indices whose floor value
`nu γ n` is even. On the even `n <= 2N` with `F γ N / 2 < F γ n <= F γ N` and
`Even (nu γ n)`, the sum of the squares of
`(R1 (F γ N ^ (6 * δ)) (F γ N) (nu γ n + 1)).re` exceeds the block cardinality
times `(F γ N / 2)^2` by at most `B * N * F γ N ^ 2 * calE γ κ N ^ (-(17 / 60))`.
This is one of the two parity classes of the floor value in the even block. -/
theorem leaf_moment_nu_succ_even_second_nu_even (γ : ℝ) (h1 : 1 < γ) (h2 : γ < 3 / 2) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ < δ₀ →
      ∃ κ₀ : ℝ, 0 < κ₀ ∧ ∀ κ : ℝ, 0 < κ → κ ≤ κ₀ →
        ∃ B : ℝ, 0 < B ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
          (∑ n ∈ (((Finset.range (2 * N + 1)).filter
              (fun n : ℕ => F γ N / 2 < F γ n ∧ F γ n ≤ F γ N)).filter
              (fun n : ℕ => Even n)).filter
              (fun n : ℕ => Even (nu γ n)),
            ((R1 (F γ N ^ (6 * δ)) (F γ N) (nu γ n + 1)).re) ^ 2) -
            ((((((Finset.range (2 * N + 1)).filter
              (fun n : ℕ => F γ N / 2 < F γ n ∧ F γ n ≤ F γ N)).filter
              (fun n : ℕ => Even n)).filter
              (fun n : ℕ => Even (nu γ n))).card : ℝ) * (F γ N / 2) ^ 2)
            ≤ B * N * F γ N ^ 2 * calE γ κ N ^ (-(17 / 60 : ℝ)) := by
  classical
  obtain ⟨δ₀, hδ₀, h⟩ := LeanLab.ExceptionalSet.Decomp371c.leaf_even_moment γ h1 h2
  refine ⟨δ₀, hδ₀, fun δ hδ hδsmall => ?_⟩
  obtain ⟨κ₀, hκ₀, h⟩ := h δ hδ hδsmall
  refine ⟨κ₀, hκ₀, fun κ hκ hκsmall => ?_⟩
  obtain ⟨B, hB, N₀, h⟩ := h κ hκ hκsmall
  refine ⟨B, hB, max N₀ 16, fun N hN => ?_⟩
  have hN₀ : N₀ ≤ N := (le_max_left _ _).trans hN
  have hN16 : 16 ≤ N := (le_max_right _ _).trans hN
  let S : Finset ℕ := (((Finset.range (2 * N + 1)).filter
      (fun n : ℕ => F γ N / 2 < F γ n ∧ F γ n ≤ F γ N)).filter
      (fun n : ℕ => Even n)).filter (fun n : ℕ => Even (nu γ n))
  let T : Finset ℕ := (Finset.Icc ((N + 1) / 2) N).filter
    (fun n : ℕ => Even (nu γ n))
  let g : ℕ → ℝ := fun n => (R1 (F γ N ^ (6 * δ)) (F γ N) (nu γ n + 1)).re
  have hsub : S ⊆ T := by
    intro n hn
    obtain ⟨hnMid, hnEvenNu⟩ := Finset.mem_filter.mp hn
    obtain ⟨hnWindow, hnEvenN⟩ := Finset.mem_filter.mp hnMid
    have hnIoc := f_window_subset_Ioc_q7m2x9 γ h1 N hN16 hnWindow
    obtain ⟨hnlo, hnhi⟩ := Finset.mem_Ioc.mp hnIoc
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hnhi⟩, hnEvenNu⟩
  have hre (z : ℂ) : z.re ^ 2 ≤ ‖z‖ ^ 2 := by
    have hz := Complex.sq_norm_sub_sq_re z
    nlinarith [sq_nonneg z.im]
  have hsum : (∑ n ∈ S, (g n) ^ 2) ≤
      B * N * F γ N ^ 2 * calE γ κ N ^ (-(1 / 3 : ℝ)) := by
    calc
      _ ≤ ∑ n ∈ S, ‖R1 (F γ N ^ (6 * δ)) (F γ N) (nu γ n + 1)‖ ^ 2 := by
        apply Finset.sum_le_sum
        intro n hn
        exact hre _
      _ ≤ ∑ n ∈ T, ‖R1 (F γ N ^ (6 * δ)) (F γ N) (nu γ n + 1)‖ ^ 2 := by
        apply Finset.sum_le_sum_of_subset_of_nonneg hsub
        intro n hnT hnS
        positivity
      _ ≤ _ := h N hN₀
  have hE : 1 ≤ calE γ κ N := by
    rw [calE]
    apply Real.one_le_exp
    exact mul_nonneg hκ.le
      (Real.rpow_nonneg (Real.log_nonneg (by exact_mod_cast (show 1 ≤ N by omega))) _)
  have hpow : calE γ κ N ^ (-(1 / 3 : ℝ)) ≤ calE γ κ N ^ (-(17 / 60 : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le hE (by norm_num)
  have hcoef : 0 ≤ B * (N : ℝ) * F γ N ^ 2 := by positivity
  have hBpow : B * N * F γ N ^ 2 * calE γ κ N ^ (-(1 / 3 : ℝ)) ≤
      B * N * F γ N ^ 2 * calE γ κ N ^ (-(17 / 60 : ℝ)) :=
    mul_le_mul_of_nonneg_left hpow hcoef
  have hcard : 0 ≤ (S.card : ℝ) * (F γ N / 2) ^ 2 := by positivity
  have hfinal : (∑ n ∈ S, (g n) ^ 2) - (S.card : ℝ) * (F γ N / 2) ^ 2 ≤
      B * N * F γ N ^ 2 * calE γ κ N ^ (-(17 / 60 : ℝ)) := by
    linarith
  simpa only [S, g] using hfinal

private theorem singularSeries_ge_13_q7m2x9 {m : ℕ} (hm : 1 ≤ m) (heven : Even m) :
    (13 / 10 : ℝ) ≤ LeanLab.ExceptionalSet.UpJ200.DQLeafAbsentSelected.singularSeries m := by
  rw [LeanLab.ExceptionalSet.Task672.singularSeries_eq_hb672 m hm]
  unfold LeanLab.HeathBrown1985.singular
  rw [if_pos heven]
  have hprod : (1 : ℝ) ≤ ∏ p ∈ m.primeFactors.filter (2 < ·), (((p : ℝ) - 1) / ((p : ℝ) - 2)) := by
    apply Finset.one_le_prod₀
    intro p hp
    simp only [Finset.mem_filter] at hp
    have h3 : (3 : ℝ) ≤ p := by exact_mod_cast hp.2
    rw [le_div_iff₀ (by linarith)]
    linarith
  have ht := LeanLab.ChenExplicit.twinC_ge_065
  nlinarith

/-- LEAF: second moment excess on the even window indices whose floor value
`nu γ n` is odd. On the even `n <= 2N` with `F γ N / 2 < F γ n <= F γ N` and
`¬ Even (nu γ n)`, the sum of the squares of
`(R1 (F γ N ^ (6 * δ)) (F γ N) (nu γ n + 1)).re` exceeds the block cardinality
times `(F γ N / 2)^2` by at most `B * N * F γ N ^ 2 * calE γ κ N ^ (-(17 / 60))`.
This is the other parity class of the floor value in the even block. -/
theorem leaf_moment_nu_succ_even_second_nu_odd (γ : ℝ) (h1 : 1 < γ) (h2 : γ < 3 / 2) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ < δ₀ →
      ∃ κ₀ : ℝ, 0 < κ₀ ∧ ∀ κ : ℝ, 0 < κ → κ ≤ κ₀ →
        ∃ B : ℝ, 0 < B ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
          (∑ n ∈ (((Finset.range (2 * N + 1)).filter
              (fun n : ℕ => F γ N / 2 < F γ n ∧ F γ n ≤ F γ N)).filter
              (fun n : ℕ => Even n)).filter
              (fun n : ℕ => ¬ Even (nu γ n)),
            ((R1 (F γ N ^ (6 * δ)) (F γ N) (nu γ n + 1)).re) ^ 2) -
            ((((((Finset.range (2 * N + 1)).filter
              (fun n : ℕ => F γ N / 2 < F γ n ∧ F γ n ≤ F γ N)).filter
              (fun n : ℕ => Even n)).filter
              (fun n : ℕ => ¬ Even (nu γ n))).card : ℝ) * (F γ N / 2) ^ 2)
            ≤ B * N * F γ N ^ 2 * calE γ κ N ^ (-(17 / 60 : ℝ)) := by
  sorry

/-- Assembly of the original second-moment leaf from the two floor-parity classes
of the even block. -/
theorem leaf_moment_nu_succ_even_second_split (γ : ℝ) (h1 : 1 < γ) (h2 : γ < 3 / 2) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ < δ₀ →
      ∃ κ₀ : ℝ, 0 < κ₀ ∧ ∀ κ : ℝ, 0 < κ → κ ≤ κ₀ →
        ∃ B : ℝ, 0 < B ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
          (∑ n ∈ ((Finset.range (2 * N + 1)).filter
              (fun n : ℕ => F γ N / 2 < F γ n ∧ F γ n ≤ F γ N)).filter
              (fun n : ℕ => Even n),
            ((R1 (F γ N ^ (6 * δ)) (F γ N) (nu γ n + 1)).re) ^ 2) -
            (((((Finset.range (2 * N + 1)).filter
              (fun n : ℕ => F γ N / 2 < F γ n ∧ F γ n ≤ F γ N)).filter
              (fun n : ℕ => Even n)).card : ℝ) * (F γ N / 2) ^ 2)
            ≤ B * N * F γ N ^ 2 * calE γ κ N ^ (-(17 / 60 : ℝ)) := by
  classical
  obtain ⟨δ₁, hδ₁, hA⟩ := leaf_moment_nu_succ_even_second_nu_even γ h1 h2
  obtain ⟨δ₂, hδ₂, hB⟩ := leaf_moment_nu_succ_even_second_nu_odd γ h1 h2
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun δ hδ hδsmall => ?_⟩
  obtain ⟨κ₁, hκ₁, hA⟩ := hA δ hδ (hδsmall.trans_le (min_le_left _ _))
  obtain ⟨κ₂, hκ₂, hB⟩ := hB δ hδ (hδsmall.trans_le (min_le_right _ _))
  refine ⟨min κ₁ κ₂, lt_min hκ₁ hκ₂, fun κ hκ hκsmall => ?_⟩
  obtain ⟨B₁, hB₁, N₁, hA⟩ := hA κ hκ (hκsmall.trans (min_le_left _ _))
  obtain ⟨B₂, hB₂, N₂, hB⟩ := hB κ hκ (hκsmall.trans (min_le_right _ _))
  refine ⟨B₁ + B₂, add_pos hB₁ hB₂, max N₁ N₂, fun N hN => ?_⟩
  have a := hA N ((le_max_left _ _).trans hN)
  have b := hB N ((le_max_right _ _).trans hN)
  set s : Finset ℕ := ((Finset.range (2 * N + 1)).filter
      (fun n : ℕ => F γ N / 2 < F γ n ∧ F γ n ≤ F γ N)).filter
      (fun n : ℕ => Even n) with hs
  let g : ℕ → ℝ := fun n => (R1 (F γ N ^ (6 * δ)) (F γ N) (nu γ n + 1)).re
  have hA' : (∑ n ∈ s.filter (fun n : ℕ => Even (nu γ n)), (g n) ^ 2) -
        (((s.filter (fun n : ℕ => Even (nu γ n))).card : ℝ) * (F γ N / 2) ^ 2)
        ≤ B₁ * N * F γ N ^ 2 * calE γ κ N ^ (-(17 / 60 : ℝ)) := by
    simpa only [hs, g] using a
  have hB' : (∑ n ∈ s.filter (fun n : ℕ => ¬ Even (nu γ n)), (g n) ^ 2) -
        (((s.filter (fun n : ℕ => ¬ Even (nu γ n))).card : ℝ) * (F γ N / 2) ^ 2)
        ≤ B₂ * N * F γ N ^ 2 * calE γ κ N ^ (-(17 / 60 : ℝ)) := by
    simpa only [hs, g] using b
  have hcard := Finset.card_filter_add_card_filter_not (s := s) (fun n : ℕ => Even (nu γ n))
  have hsum := Finset.sum_filter_add_sum_filter_not s (fun n : ℕ => Even (nu γ n))
    (fun n : ℕ => (g n) ^ 2)
  have hc : ((s.card : ℝ)) =
      ((s.filter (fun n : ℕ => Even (nu γ n))).card : ℝ) +
      ((s.filter (fun n : ℕ => ¬ Even (nu γ n))).card : ℝ) := by
    exact_mod_cast hcard.symm
  have hsplit : (∑ n ∈ s, (g n) ^ 2) - (s.card : ℝ) * (F γ N / 2) ^ 2 =
      ((∑ n ∈ s.filter (fun n : ℕ => Even (nu γ n)), (g n) ^ 2) -
        (((s.filter (fun n : ℕ => Even (nu γ n))).card : ℝ) * (F γ N / 2) ^ 2)) +
      ((∑ n ∈ s.filter (fun n : ℕ => ¬ Even (nu γ n)), (g n) ^ 2) -
        (((s.filter (fun n : ℕ => ¬ Even (nu γ n))).card : ℝ) * (F γ N / 2) ^ 2)) := by
    rw [← hsum]
    rw [hc]
    ring
  change (∑ n ∈ s, (g n) ^ 2) - (s.card : ℝ) * (F γ N / 2) ^ 2
      ≤ (B₁ + B₂) * N * F γ N ^ 2 * calE γ κ N ^ (-(17 / 60 : ℝ))
  rw [hsplit]
  have e : (B₁ + B₂) * N * F γ N ^ 2 * calE γ κ N ^ (-(17 / 60 : ℝ)) =
      B₁ * N * F γ N ^ 2 * calE γ κ N ^ (-(17 / 60 : ℝ)) +
      B₂ * N * F γ N ^ 2 * calE γ κ N ^ (-(17 / 60 : ℝ)) := by ring
  rw [e]
  exact add_le_add hA' hB'

end MomentNuSuccSplit

end LeanLab.ExceptionalSet.U1539
