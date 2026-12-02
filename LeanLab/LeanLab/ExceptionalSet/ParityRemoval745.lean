import LeanLab.ExceptionalSet.FourierCutoff553
import LeanLab.ExceptionalSet.Lemma9Proved1129
import LeanLab.ExceptionalSet.SPLIT_s5_S5_09c_lemma4_unit_upper
import LeanLab.ExceptionalSet.Feed1122_high_j0_large_phase_strip
import LeanLab.ExceptionalSet.Feed1122_high_j1_off_lattice_block_small
import LeanLab.ExceptionalSet.Feed1122_high_j1_large_phase_localizes

/-!
Fourier removal of the floor parity condition.
Brüdern and Perelli page 370 displays 40 and 41 and page 359 Lemma 4.
AI wrote the Lean code. Goldbach is open.
https://doi.org/10.5802/aif.1621
-/

namespace LeanLab.ExceptionalSet.ParityRemoval745

open Real Finset Filter
open LeanLab.ExceptionalSet.U1539 (nu calE eC)
open LeanLab.ExceptionalSet.BrudernPerelli1998 (F)
open LeanLab.ExceptionalSet.UpJ200.Decomp539a
open LeanLab.ExceptionalSet.Decomp553a (blockPhase)

/-- The unit frequency upper discrepancy bound from Lemma 4. -/
theorem lemma4_unit_upper :
    type_of% @Feed1122ParityCore.leaf_lemma4_unit_upper :=
  Feed1122ParityCore.leaf_lemma4_unit_upper_of_Lemma4 U1539.KaracubaSplit.lemma4_proved

/-- Small unfiltered shifted sums bound the parity sum on any subset of
the upper half. A dyadic discrepancy estimate counts the smoothing error. -/
theorem parity_block_of_small_shifts (γ : ℝ) (h1 : 1 < γ) (h2 : γ < 3 / 2)
    (s : ℕ → Finset ℕ) (hs : ∀ N, s N ⊆ Ioc (N / 2) N) (j : ℤ) :
    ∃ κ₀ : ℝ, 0 < κ₀ ∧ ∀ κ : ℝ, 0 < κ → κ ≤ κ₀ →
      ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ t : ℝ,
        (∀ h : ℤ, (|h| : ℝ) ≤ calE γ κ N ^ (2 : ℝ) →
          ‖∑ n ∈ s N, eC ((t + (h : ℝ) / 2) * F γ n)‖ ≤
            (N : ℝ) * calE γ κ N ^ (-(2 : ℝ))) →
        ‖∑ n ∈ (s N).filter (fun n : ℕ => Even (nu γ n + j)), eC (t * (F γ n - j))‖ ≤
          (N : ℝ) * calE γ κ N ^ (-(5 / 6 : ℝ)) := by
  classical
  obtain ⟨η, hη, hcount⟩ := lemma4_unit_upper γ h1 h2
  refine ⟨η / 2, by positivity, fun κ hκ hκη => ?_⟩
  obtain ⟨B, _, Nc, hcount⟩ := hcount κ hκ (by linarith)
  have hlogLim : Tendsto (fun N : ℕ => log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hELim : Tendsto (fun N : ℕ => calE γ κ N) atTop atTop :=
    Real.tendsto_exp_atTop.comp
      (((tendsto_rpow_atTop (by linarith : (0 : ℝ) < 3 - 2 * γ)).comp hlogLim).const_mul_atTop hκ)
  obtain ⟨Nb, hb⟩ := eventually_atTop.mp
    ((hELim.eventually_ge_atTop 2).and
      (((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 6)).comp hELim).eventually_ge_atTop
        (10 + 2 * B)))
  refine ⟨max Nc Nb, fun N hN t hshift => ?_⟩
  let E : ℝ := calE γ κ N
  let Δ : ℝ := E⁻¹
  let H : ℕ := ⌊E ^ (2 : ℕ)⌋₊
  let U : ℝ := (N : ℝ) * E ^ (-(2 : ℝ))
  obtain ⟨hE2, hT⟩ := hb N (by omega)
  change 2 ≤ E at hE2
  have hE : 1 < E := by linarith
  have hEpos : 0 < E := zero_lt_one.trans hE
  have hΔ : 0 < Δ := inv_pos.mpr hEpos
  have hΔ1 : Δ < 1 := inv_lt_one_of_one_lt₀ hE
  change 10 + 2 * B ≤ E ^ (1 / 6 : ℝ) at hT
  have hband (a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) (hlen : b - a = Δ / 2) :
      (((Ioc (N / 2) N).filter
        (fun n : ℕ => a ≤ Int.fract (F γ n) ∧ Int.fract (F γ n) < b)).card : ℝ) ≤
        (1 / 2 + B) * N * Δ := by
    have h := hcount N (by omega) a b ha hab hb
    change _ ≤ (b - a) * N + B * N * Δ at h
    rw [hlen] at h
    linarith
  have hslo := hband 0 (Δ / 2) (by norm_num) (by positivity)
    (by linarith) (by ring)
  have hshi := hband (1 - Δ / 2) 1 (by linarith) (by linarith) le_rfl (by ring)
  have hcard : ((s N).card : ℝ) ≤ N := by
    apply Nat.cast_le.mpr
    exact (card_le_card (hs N)).trans (by rw [Nat.card_Ioc]; omega)
  have hboundary :
      (((s N).filter (fun n : ℕ => Int.fract (F γ n) < Δ / 2 ∨
        1 - Δ / 2 < Int.fract (F γ n))).card : ℝ) ≤ (1 + 2 * B) * N * Δ := by
    rw [Finset.filter_or]
    have hlow : ((s N).filter (fun n : ℕ => Int.fract (F γ n) < Δ / 2)) ⊆
        (Ioc (N / 2) N).filter (fun n : ℕ => 0 ≤ Int.fract (F γ n) ∧ Int.fract (F γ n) < Δ / 2) := by
      intro n hn
      obtain ⟨hn, hl⟩ := mem_filter.mp hn
      exact mem_filter.mpr ⟨hs N hn, Int.fract_nonneg _, hl⟩
    have hhigh : ((s N).filter (fun n : ℕ => 1 - Δ / 2 < Int.fract (F γ n))) ⊆
        (Ioc (N / 2) N).filter (fun n : ℕ => 1 - Δ / 2 ≤ Int.fract (F γ n) ∧ Int.fract (F γ n) < 1) := by
      intro n hn
      obtain ⟨hn, hh⟩ := mem_filter.mp hn
      exact mem_filter.mpr ⟨hs N hn, hh.le, Int.fract_lt_one _⟩
    have hsum : (((s N).filter (fun n : ℕ => Int.fract (F γ n) < Δ / 2) ∪
        (s N).filter (fun n : ℕ => 1 - Δ / 2 < Int.fract (F γ n))).card : ℝ) ≤
        (((s N).filter (fun n : ℕ => Int.fract (F γ n) < Δ / 2)).card : ℝ) +
        (((s N).filter (fun n : ℕ => 1 - Δ / 2 < Int.fract (F γ n))).card : ℝ) := by
      exact_mod_cast Finset.card_union_le _ _
    have hl := (Nat.cast_le.mpr (card_le_card hlow)).trans hslo
    have hh := (Nat.cast_le.mpr (card_le_card hhigh)).trans hshi
    linarith only [hsum, hl, hh]
  have hH : E ^ (2 : ℕ) ≤ (H : ℝ) + 1 := (Nat.lt_floor_add_one _).le
  have hHupper : (H : ℝ) ≤ E ^ (2 : ℝ) := by
    rw [Real.rpow_two]
    exact Nat.floor_le (sq_nonneg E)
  have hmass : 5 / Δ * U = 5 * (N : ℝ) * Δ := by
    have hE2 : E ^ (-(2 : ℝ)) = (E ^ (2 : ℕ))⁻¹ := by
      rw [Real.rpow_neg hEpos.le, Real.rpow_two]
    dsimp [U, Δ]
    rw [hE2]
    field_simp [hEpos.ne'] <;> ring
  have htail : 4 * (s N).card / (Δ * ((H : ℝ) + 1)) ≤ 4 * N * Δ := by
    have hden : 0 < Δ * ((H : ℝ) + 1) := by positivity
    apply (div_le_iff₀ hden).mpr
    have hH' : 1 ≤ Δ * Δ * ((H : ℝ) + 1) := by
      calc
        1 = Δ * Δ * E ^ (2 : ℕ) := by dsimp [Δ]; field_simp [hEpos.ne']
        _ ≤ _ := by gcongr
    have hNt := mul_le_mul_of_nonneg_left hH' (by positivity : 0 ≤ 4 * (N : ℝ))
    nlinarith only [hcard, hNt]
  have hbudget : (10 + 2 * B) * (N : ℝ) * Δ ≤ (N : ℝ) * E ^ (-(5 / 6 : ℝ)) := by
    have hpow : E ^ (1 / 6 : ℝ) * Δ = E ^ (-(5 / 6 : ℝ)) := by
      dsimp [Δ]
      rw [← Real.rpow_neg_one, ← Real.rpow_add hEpos]
      norm_num
    calc
      _ ≤ E ^ (1 / 6 : ℝ) * N * Δ := by gcongr
      _ = _ := by rw [← hpow]; ring
  apply le_of_not_gt
  intro hlarge
  have hthreshold :
      (((s N).filter (fun n : ℕ => Int.fract (F γ n) < Δ / 2 ∨
        1 - Δ / 2 < Int.fract (F γ n))).card : ℝ) +
        4 * (s N).card / (Δ * ((H : ℝ) + 1)) + (5 / Δ) * U <
        ‖∑ n ∈ (s N).filter (fun n : ℕ => Even (nu γ n + j)), eC (t * (F γ n - j))‖ := by
    change (N : ℝ) * E ^ (-(5 / 6 : ℝ)) < _ at hlarge
    rw [hmass]
    nlinarith only [hboundary, htail, hbudget, hlarge, mul_nonneg (Nat.cast_nonneg N) hΔ.le]
  have hsmall (h : ℤ) (hh : h ∈ Finset.Icc (-(H : ℤ)) H)
      (_hfar : (-1 : ℝ) < |t + (h : ℝ) / 2|) :
      ‖∑ n ∈ s N, eC ((t + (h : ℝ) / 2) * F γ n)‖ ≤ U := by
    have hh' : |h| ≤ (H : ℤ) := abs_le.mpr (Finset.mem_Icc.mp hh)
    have hhR : (|h| : ℝ) ≤ (H : ℝ) := by exact_mod_cast hh'
    exact hshift h (hhR.trans hHupper)
  obtain ⟨h, -, himpossible⟩ := FourierCutoff553.shifted_block_gap (s N) (fun n : ℕ => F γ n)
    t j Δ H (-1) U hΔ hΔ1 (by unfold U; positivity) hsmall hthreshold
  linarith [abs_nonneg (t - (h : ℝ) / 2)]

/-- The Fourier parity estimate for the assigned upper block with even floors. -/
theorem high_j0_parity_removal : type_of% @Decomp553b.feed1122_high_j0_parity_removal := by
  classical
  intro γ h1 h2
  let s : ℕ → Finset ℕ := fun N => (Ioc (N / 2) N).filter (fun n : ℕ => ¬ n ≤ 3 * N / 4)
  have hs : ∀ N, s N ⊆ Ioc (N / 2) N := fun _ => Finset.filter_subset _ _
  have hidx : ∀ N, Decomp553b.indices_high_j0 γ N =
      (s N).filter (fun n : ℕ => Even (nu γ n + (0 : ℤ))) := by
    intro N
    ext n
    simp only [Decomp553b.indices_high_j0, s, Finset.mem_filter]
    tauto
  obtain ⟨k, hk, hparity⟩ := parity_block_of_small_shifts γ h1 h2 s hs 0
  refine ⟨1, one_pos, fun δ hδ _ => ⟨k, hk, fun κ hκ hκk => ?_⟩⟩
  obtain ⟨N₀, hparity⟩ := hparity κ hκ hκk
  obtain ⟨N₁, hscale⟩ := UpJ200.Decomp404e.calE_power_le_F_power γ κ 2 δ h1 hδ
  refine ⟨max N₀ N₁, fun N hN t hsmall => ?_⟩
  rw [blockPhase, hidx]
  exact hparity N (by omega) t
    (fun h hh => hsmall h (hh.trans (hscale N (by omega))))

/-- The Fourier parity estimate for the assigned upper block with odd floors. -/
theorem high_j1_parity_removal : type_of% @Decomp553d.feed1122_high_j1_parity_removal := by
  classical
  intro γ h1 h2
  let s : ℕ → Finset ℕ := fun N => (Ioc (N / 2) N).filter (fun n : ℕ => ¬ n ≤ 3 * N / 4)
  have hs : ∀ N, s N ⊆ Ioc (N / 2) N := fun _ => Finset.filter_subset _ _
  have hidx : ∀ N, Decomp553d.indices_high_j1 γ N =
      (s N).filter (fun n : ℕ => Even (nu γ n + (1 : ℤ))) := by
    intro N
    ext n
    simp only [Decomp553d.indices_high_j1, s, Finset.mem_filter]
    tauto
  obtain ⟨k, hk, hparity⟩ := parity_block_of_small_shifts γ h1 h2 s hs 1
  refine ⟨1, one_pos, fun δ hδ _ => ⟨k, hk, fun κ hκ hκk => ?_⟩⟩
  obtain ⟨N₀, hparity⟩ := hparity κ hκ hκk
  obtain ⟨N₁, hscale⟩ := UpJ200.Decomp404e.calE_power_le_F_power γ κ 2 δ h1 hδ
  refine ⟨max N₀ N₁, fun N hN t hsmall => ?_⟩
  rw [blockPhase, hidx]
  exact hparity N (by omega) t
    (fun h hh => hsmall h (hh.trans (hscale N (by omega))))

/-- A large upper odd-floor phase forces a large shifted unfiltered sum. -/
theorem high_j1_parity_shift : type_of% @Decomp553d.leaf_high_j1_parity_shift := by
  classical
  intro γ h1 h2
  let s : ℕ → Finset ℕ := fun N => (Ioc (N / 2) N).filter (fun n : ℕ => ¬ n ≤ 3 * N / 4)
  have hs : ∀ N, s N ⊆ Ioc (N / 2) N := fun _ => Finset.filter_subset _ _
  obtain ⟨k, hk, hparity⟩ := parity_block_of_small_shifts γ h1 h2 s hs 1
  refine ⟨k, hk, fun κ hκ hκk => ?_⟩
  obtain ⟨N₀, hparity⟩ := hparity κ hκ hκk
  refine ⟨N₀, fun N hN t _ hlarge => ?_⟩
  by_contra! hno
  have hsmall := hparity N hN t (fun h hh => by
    have hm := hno (-h) (by simpa only [Int.cast_neg, abs_neg] using hh)
    simpa only [s, not_le, Int.cast_neg, neg_div, sub_neg_eq_add] using hm)
  have hidx : Decomp553d.indices_high_j1 γ N =
      (s N).filter (fun n : ℕ => Even (nu γ n + (1 : ℤ))) := by
    ext n
    simp only [Decomp553d.indices_high_j1, s, Finset.mem_filter]
    tauto
  rw [blockPhase, hidx] at hlarge
  exact (not_lt_of_ge hsmall) hlarge

end LeanLab.ExceptionalSet.ParityRemoval745
