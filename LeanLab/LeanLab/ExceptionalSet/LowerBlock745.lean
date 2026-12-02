import LeanLab.ExceptionalSet.UnfilteredBlock745
import LeanLab.ExceptionalSet.Feed1122_low_j0_large_phase_localizes
import LeanLab.ExceptionalSet.Feed1122_low_j1_large_phase_localizes

/-!
Lower block inputs for Brüdern and Perelli page 368 Lemma 9,
page 370 displays 40 and 41, and page 354 Theorem 2.
https://doi.org/10.5802/aif.1621
AI wrote the Lean code. Goldbach is open.
-/

namespace LeanLab.ExceptionalSet.LowerBlock745

open Real Finset
open U1539 (nu calE eC)
open LeanLab.ExceptionalSet.BrudernPerelli1998 (F)
open Decomp553a (blockPhase)

/-- A large phase of either lower floor parity forces a large unfiltered sum
at one of the shifted frequencies of display 41. -/
theorem lower_block_shift (γ : ℝ) (h1 : 1 < γ) (h2 : γ < 3 / 2) (j : ℤ) :
    ∃ κ₀ : ℝ, 0 < κ₀ ∧ ∀ κ : ℝ, 0 < κ → κ ≤ κ₀ →
      ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ t : ℝ,
        (N : ℝ) * calE γ κ N ^ (-(5 / 6 : ℝ)) <
            ‖∑ n ∈ ((Ioc (N / 2) N).filter (fun n => n ≤ 3 * N / 4)).filter
                  (fun n => Even (nu γ n + j)), eC (t * (F γ n - j))‖ →
          ∃ h : ℤ, (|h| : ℝ) ≤ calE γ κ N ^ (2 : ℝ) ∧
            (N : ℝ) * calE γ κ N ^ (-(2 : ℝ)) <
              ‖∑ n ∈ (Ioc (N / 2) N).filter (fun n => n ≤ 3 * N / 4),
                eC ((t - (h : ℝ) / 2) * F γ n)‖ := by
  classical
  let s : ℕ → Finset ℕ := fun N => (Ioc (N / 2) N).filter (fun n => n ≤ 3 * N / 4)
  have hs : ∀ N, s N ⊆ Ioc (N / 2) N := fun _ => Finset.filter_subset _ _
  obtain ⟨k, hk, hparity⟩ := ParityRemoval745.parity_block_of_small_shifts γ h1 h2 s hs j
  refine ⟨k, hk, fun κ hκ hκk => ?_⟩
  obtain ⟨N₀, hparity⟩ := hparity κ hκ hκk
  refine ⟨N₀, fun N hN t hlarge => ?_⟩
  by_contra! hno
  have hsmall := hparity N hN t (fun h hh => by
    have hm := hno (-h) (by simpa only [Int.cast_neg, abs_neg] using hh)
    simpa only [s, not_le, Int.cast_neg, neg_div, sub_neg_eq_add] using hm)
  exact (not_lt_of_ge hsmall) hlarge

/-- Display 41 on the lower block with even floors, at the exact feed type. -/
theorem low_j0_parity_shift : type_of% @Decomp553a.leaf_low_j0_parity_shift := by
  classical
  intro γ h1 h2
  obtain ⟨k, hk, hshift⟩ := lower_block_shift γ h1 h2 0
  refine ⟨k, hk, fun κ hκ hκk => ?_⟩
  obtain ⟨N₀, hshift⟩ := hshift κ hκ hκk
  refine ⟨N₀, fun N hN t _ hlarge => hshift N hN t ?_⟩
  have hidx : Decomp553a.indices_low_j0 γ N =
      ((Ioc (N / 2) N).filter (fun n => n ≤ 3 * N / 4)).filter
        (fun n => Even (nu γ n + (0 : ℤ))) := by
    ext n
    simp only [Decomp553a.indices_low_j0, mem_filter]
    tauto
  rwa [blockPhase, hidx] at hlarge

/-- Display 41 on the lower block with odd floors, at the exact feed type. -/
theorem low_j1_parity_shift : type_of% @Decomp553c.leaf_low_j1_parity_shift := by
  classical
  intro γ h1 h2
  obtain ⟨k, hk, hshift⟩ := lower_block_shift γ h1 h2 1
  refine ⟨k, hk, fun κ hκ hκk => ?_⟩
  obtain ⟨N₀, hshift⟩ := hshift κ hκ hκk
  refine ⟨N₀, fun N hN t _ hlarge => hshift N hN t ?_⟩
  have hidx : Decomp553c.indices_low_j1 γ N =
      ((Ioc (N / 2) N).filter (fun n => n ≤ 3 * N / 4)).filter
        (fun n => Even (nu γ n + (1 : ℤ))) := by
    ext n
    simp only [Decomp553c.indices_low_j1, mem_filter]
    tauto
  rwa [blockPhase, hidx] at hlarge

/-- The common Theorem 2 input for the lower block in both parity feeds. -/
theorem low_subblock_theorem2 : type_of% @Decomp553a.leaf_low_j0_subblock_theorem2 := by
  intro γ h1 h2
  obtain ⟨d, hd, hsum⟩ := UnfilteredBlock745.unfiltered_interval_small γ h1 h2
  refine ⟨min d 1, lt_min hd one_pos, fun δ hδ hδd => ?_⟩
  have hδ1 := (hδd.trans_le (min_le_right _ _)).le
  obtain ⟨k, hk, hsum⟩ := hsum δ hδ (hδd.trans_le (min_le_left _ _))
  refine ⟨k, hk, fun κ hκ hκk => ?_⟩
  obtain ⟨N₀, hsum⟩ := hsum κ hκ hκk
  obtain ⟨Nf, hf⟩ := UpJ200.Decomp404e.calE_power_le_F_power γ κ 2 (δ / 2) h1 (by positivity)
  obtain ⟨Nw, hw⟩ := UpJ200.Decomp539a.phase_window_parameters γ (δ / 2) κ h1 h2
    (by positivity) (by linarith) hκ
  refine ⟨max N₀ (max Nf Nw), fun N hN β hlo hhi => ?_⟩
  have hblock : (Ioc (N / 2) N).filter (fun n => n ≤ 3 * N / 4) =
      Ioc (N / 2) (3 * N / 4) := by
    ext n
    simp only [mem_filter, mem_Ioc]
    omega
  rw [hblock]
  apply hsum N (by omega) (N / 2) (3 * N / 4) (by omega) (by omega) β hlo
  refine hhi.trans ?_
  obtain ⟨-, hE, -, -, -, -, hW, -, -⟩ := hw N (by omega)
  have hscale : 1 ≤ calE γ κ N ^ (2 / 3 : ℝ) := Real.one_le_rpow hE.le (by norm_num)
  have hXtwo : 2 ≤ F γ N ^ (δ / 2) := by linarith
  have hXpos : 0 < F γ N := Real.exp_pos _
  calc
    _ ≤ 3 * F γ N ^ (δ / 2) := mul_le_mul_of_nonneg_left (hf N (by omega)) (by norm_num)
    _ ≤ 2 * (F γ N ^ (δ / 2)) ^ (2 : ℕ) := by nlinarith
    _ = _ := by rw [← Real.rpow_mul_natCast hXpos.le]; congr 2; ring

end LeanLab.ExceptionalSet.LowerBlock745
