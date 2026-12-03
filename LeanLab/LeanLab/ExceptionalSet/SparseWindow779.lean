import LeanLab.ExceptionalSet.SelectedWindow779
import LeanLab.ExceptionalSet.Prep1122MainWire

namespace LeanLab.ExceptionalSet.UpJ200.Decomp559b

open Real Filter Finset
open BrudernPerelli1998 (F Solvable)
open U1539 (R1 nu calE)
open LeanLab.ExceptionalSet.DecompJ200

/-- P0082 pages 365 and 366. Within the floor window the count of
unsolvable indices has every fixed logarithmic saving.
AI wrote the Lean code. Binary Goldbach is open. -/
theorem unsolvable_window_log_count (γ t : ℝ) (h1 : 1 < γ) (h2 : γ < 3 / 2) (ht : 0 < t) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ N : ℕ in atTop,
      (blockCount γ (fun n => ¬ Solvable γ n) N : ℝ) ≤ K * N * Real.log N ^ (-t) := by
  classical
  let u := t / γ
  have hγ : 0 < γ := by linarith
  have hu : 0 < u := div_pos ht hγ
  obtain ⟨δa, hδa, ha⟩ := adjacent_major_log_exception_count γ u h1 h2 hu
  obtain ⟨δm, hδm, hm⟩ :=
    Prep1122MainWire.minor_bound_of_lemma10 U1539.KaracubaSplit.lemma10_proved γ h1 h2
  let δ := min δa δm / 2
  have hd : 0 < δ := half_pos (lt_min hδa hδm)
  have hda : δ < δa := (half_lt_self (lt_min hδa hδm)).trans_le (min_le_left _ _)
  have hdm : δ < δm := (half_lt_self (lt_min hδa hδm)).trans_le (min_le_right _ _)
  obtain ⟨c, A, hc, hA, Na, ha⟩ := ha δ hd hda
  obtain ⟨κm, hκm, hm⟩ := hm δ hd hdm
  obtain ⟨κb, hκb, hb⟩ := Prep1122MainWire.full_boundary_of_lemma4
    U1539.KaracubaSplit.lemma4_proved γ (1 / 8) h1 h2 (by norm_num)
  let κ := min κm κb
  have hk : 0 < κ := lt_min hκm hκb
  obtain ⟨B, hB, Nm, hm⟩ := hm κ hk (min_le_left _ _)
  obtain ⟨D, hD, Nb, hb⟩ := hb κ hk (min_le_right _ _)
  obtain ⟨Ns, hs⟩ := leaf_dyadic_split γ δ κ c h1 h2 hd hk hc
  refine ⟨(A + B + D) * (6 * δ) ^ (-u), by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop Na, eventually_ge_atTop Nm,
    eventually_ge_atTop Nb, eventually_ge_atTop Ns, eventually_ge_atTop 16,
    fixed_log_saving_below_exception_scale γ δ κ u 1 h2 hd hk one_pos] with N hNa hNm hNb hNs h16 hscale
  let X := F γ N
  let P := X ^ (6 * δ)
  let E := calE γ κ N
  let L := Real.log P ^ (-u)
  have hl : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
  have hE : 1 < E := Real.one_lt_exp_iff.mpr (mul_pos hk (Real.rpow_pos_of_pos hl _))
  have hX : 1 < X := Real.one_lt_exp_iff.mpr (Real.rpow_pos_of_pos hl _)
  have hLP : 0 < Real.log P := Real.log_pos (Real.one_lt_rpow hX (by positivity))
  have hsave : E ^ (-(1 / 12 : ℝ)) ≤ L := by
    dsimp only [L]
    rw [Real.rpow_neg (zero_le_one.trans hE.le), Real.rpow_neg hLP.le]
    exact inv_anti₀ (Real.rpow_pos_of_pos hLP _) (by simpa using hscale.le)
  have h8 : E ^ (-(1 / 8 : ℝ)) ≤ L :=
    (Real.rpow_le_rpow_of_exponent_le hE.le (by norm_num : -(1/8:ℝ) ≤ -(1/12:ℝ))).trans hsave
  have hΔ := Real.rpow_pos_of_pos (zero_lt_one.trans hE) (-(1 / 8 : ℝ))
  have hΔ1 := Real.rpow_lt_one_of_one_lt_of_neg hE (by norm_num : -(1 / 8 : ℝ) < 0)
  let S := (window γ N).filter (fun n => (R1 P X (nu γ n) + R1 P X (nu γ n + 1)).re < c * X)
  let T : Finset ℕ := (Ioc (N / 2) N).filter (fun n => Int.fract (F γ n) < E ^ (-(1/8:ℝ)) ∨
    1 - E ^ (-(1/8:ℝ)) < Int.fract (F γ n))
  have hsub : (window γ N).filter (fun n =>
      (majorInt γ δ κ N n).re < c * X * E ^ (-(1/10:ℝ))) ⊆ S ∪ T := by
    intro n hn
    obtain ⟨hw, hbad⟩ := mem_filter.mp hn
    by_cases hboundary : Int.fract (F γ n) < E ^ (-(1/8:ℝ)) ∨ 1 - E ^ (-(1/8:ℝ)) < Int.fract (F γ n)
    · exact mem_union_right _ (mem_filter.mpr ⟨Decomp371a.window_subset_Ioc γ h1 N h16 hw, hboundary⟩)
    · push Not at hboundary
      have hid := leaf_major_identity γ δ κ N n hΔ hΔ1 hboundary.1 hboundary.2
      apply mem_union_left
      apply mem_filter.mpr
      refine ⟨hw, ?_⟩
      rw [hid] at hbad
      exact hbad.trans_le (mul_le_of_le_one_right (by positivity)
        (Real.rpow_le_one_of_one_le_of_nonpos hE.le (by norm_num)))
  have hmajor : (Eγ_major_block γ δ κ c N : ℝ) ≤ S.card + T.card := by
    exact_mod_cast (card_le_card hsub).trans (card_union_le S T)
  have hS : (S.card : ℝ) ≤ A * N * L := ha N hNa
  have hT : (T.card : ℝ) ≤ D * N * L :=
    (hb N hNb).trans (mul_le_mul_of_nonneg_left h8 (by positivity))
  have hminor : (Eγ_minor_block γ δ κ N : ℝ) ≤ B * N * L :=
    (hm N hNm).trans (mul_le_mul_of_nonneg_left hsave (by positivity))
  have hsplit : (blockCount γ (fun n => ¬ Solvable γ n) N : ℝ) ≤
      Eγ_minor_block γ δ κ N + Eγ_major_block γ δ κ c N := by exact_mod_cast hs N hNs
  have hL : L = (6 * δ) ^ (-u) * Real.log N ^ (-t) := by
    dsimp only [L, P, X, F]
    rw [Real.log_rpow (Real.exp_pos _), Real.log_exp, Real.mul_rpow (by positivity) (by positivity),
      ← Real.rpow_mul hl.le]
    congr 2
    dsimp [u]
    field_simp
  calc
    _ ≤ B * N * L + (A * N * L + D * N * L) :=
      hsplit.trans (add_le_add hminor (hmajor.trans (add_le_add hS hT)))
    _ = _ := by rw [hL]; ring

end LeanLab.ExceptionalSet.UpJ200.Decomp559b
