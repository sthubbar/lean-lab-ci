import LeanLab.HelfgottMajor.SPLIT_negative_bottom_gaussian_lower_window_mid_center

/-!
Decomposition of `negative_bottom_gaussian_lower_window_mid_center_lipschitz` into a local
Lipschitz leaf and proved chaining steps.

Source: P0014 Helfgott, Major arcs for Goldbach's problem, arXiv 1305.2897v4, page 43, the proof of
display 4.43, where the Gaussian Mellin transform F_delta on the critical line is compared at the
ordinates of the low zeros with its value at ordinate minus one.

The sealed statement is a Lipschitz bound for the norm of F_delta on the window
[-(17/12), -(67/48)] with constant 24 times the reference norm at ordinate -1.
The decomposition reduces the full window bound to a local Lipschitz bound on pairs at distance at
most 1/192, proved via an explicit four-step uniform subdivision of the segment between any two
ordinates in the window and a telescoping triangle-inequality chaining bound.

The single open leaf is strictly weaker than the target because it adds the step-size restriction
|t₁ - t₂| ≤ 1/192. The subdivision, chaining, nonnegativity, and assembly steps are proved
completely. AI wrote this Lean code. Binary Goldbach is open.
-/

namespace LeanLab.HelfgottMajor.Decomp431a
open Real LeanLab.HelfgottArcs Decomp269a Decomp269b Decomp389b

/-- LEAF: Local Lipschitz bound for the norm of the Gaussian Mellin transform on small intervals,
P0014 page 43, proof of display 4.43. For any two ordinates in the window [-(17/12), -(67/48)]
with distance at most 1/192, the difference of the norms is bounded by 24 times the distance times
the reference norm at ordinate -1. -/
theorem negative_bottom_gaussian_lower_window_mid_center_lipschitz_local (δ : ℝ) {t₁ t₂ : ℝ}
    (h₁lo : -(17 / 12) ≤ t₁) (h₁hi : t₁ ≤ -(67 / 48))
    (h₂lo : -(17 / 12) ≤ t₂) (h₂hi : t₂ ≤ -(67 / 48))
    (hdist : |t₁ - t₂| ≤ 1 / 192) :
    |‖gaussianMellin δ ((1 / 2 : ℂ) + (t₁ : ℝ) * Complex.I)‖ -
        ‖gaussianMellin δ ((1 / 2 : ℂ) + (t₂ : ℝ) * Complex.I)‖| ≤
      24 * |t₁ - t₂| * ‖gaussianMellin δ ((1 / 2 : ℂ) - Complex.I)‖ := by
  sorry

/-- The window [-(17/12), -(67/48)] has width 1/48 = 4/192, so any two points in the window can be
connected by a uniform four-step chain of step size at most 1/192 whose step lengths sum to the
endpoint distance. -/
theorem negative_bottom_gaussian_lower_window_mid_center_chain_exists {t₁ t₂ : ℝ}
    (h₁lo : -(17 / 12) ≤ t₁) (h₁hi : t₁ ≤ -(67 / 48))
    (h₂lo : -(17 / 12) ≤ t₂) (h₂hi : t₂ ≤ -(67 / 48)) :
    ∃ (n : ℕ) (points : Fin (n + 1) → ℝ),
      n ≤ 4 ∧
      points 0 = t₁ ∧
      points (Fin.last n) = t₂ ∧
      (∀ i : Fin n, |points i.succ - points i.castSucc| ≤ 1 / 192) ∧
      (∑ i : Fin n, |points i.succ - points i.castSucc|) = |t₁ - t₂| ∧
      (∀ i : Fin (n + 1), -(17 / 12) ≤ points i ∧ points i ≤ -(67 / 48)) := by
  refine ⟨4, fun k => t₁ + ((k : ℕ) : ℝ) / 4 * (t₂ - t₁), le_rfl, ?_, ?_, ?_, ?_, ?_⟩
  · simp
  · norm_num [Fin.last]
  · intro i
    have hstep : (t₁ + ((i.succ : ℕ) : ℝ) / 4 * (t₂ - t₁)) -
        (t₁ + ((i.castSucc : ℕ) : ℝ) / 4 * (t₂ - t₁)) = (t₂ - t₁) / 4 := by
      simp only [Fin.val_succ, Fin.val_castSucc, Nat.cast_add, Nat.cast_one]
      ring
    rw [hstep, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
    have hdiff : |t₂ - t₁| ≤ 1 / 48 := by
      rw [abs_le]
      constructor <;> linarith
    linarith
  · have hterm : ∀ i : Fin 4,
        |(t₁ + ((i.succ : ℕ) : ℝ) / 4 * (t₂ - t₁)) -
          (t₁ + ((i.castSucc : ℕ) : ℝ) / 4 * (t₂ - t₁))| = |t₁ - t₂| / 4 := by
      intro i
      have hstep : (t₁ + ((i.succ : ℕ) : ℝ) / 4 * (t₂ - t₁)) -
          (t₁ + ((i.castSucc : ℕ) : ℝ) / 4 * (t₂ - t₁)) = (t₂ - t₁) / 4 := by
        simp only [Fin.val_succ, Fin.val_castSucc, Nat.cast_add, Nat.cast_one]
        ring
      rw [hstep, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4), abs_sub_comm]
    simp_rw [hterm]
    simp [Finset.sum_const, Finset.card_univ]
    ring
  · intro i
    have hi0 : (0 : ℝ) ≤ ((i : ℕ) : ℝ) / 4 := by positivity
    have hi1 : ((i : ℕ) : ℝ) / 4 ≤ 1 := by
      have hle : (i : ℕ) ≤ 4 := Nat.le_of_lt_succ i.isLt
      have hleR : ((i : ℕ) : ℝ) ≤ 4 := by exact_mod_cast hle
      linarith
    constructor <;> nlinarith

/-- Chaining lemma for real-valued functions along a finite chain whose step lengths sum to the
endpoint distance. If each step satisfies the Lipschitz bound with constant C, then the endpoints
satisfy the same Lipschitz bound. -/
theorem negative_bottom_gaussian_lower_window_mid_center_chain_bound
    (f : ℝ → ℝ) (C : ℝ) {t₁ t₂ : ℝ} (n : ℕ) (points : Fin (n + 1) → ℝ)
    (h₁ : points 0 = t₁) (h₂ : points (Fin.last n) = t₂)
    (hsteps : ∀ i : Fin n,
      |f (points i.succ) - f (points i.castSucc)| ≤ C * |points i.succ - points i.castSucc|)
    (hsum : (∑ i : Fin n, |points i.succ - points i.castSucc|) = |t₁ - t₂|) :
    |f t₁ - f t₂| ≤ C * |t₁ - t₂| := by
  have htele : ∀ m : ℕ, ∀ g : Fin (m + 1) → ℝ,
      (∑ i : Fin m, (g i.succ - g i.castSucc)) = g (Fin.last m) - g 0 := by
    intro m
    induction m with
    | zero =>
      intro g
      simp [Fin.last]
    | succ m ih =>
      intro g
      rw [Fin.sum_univ_castSucc]
      have hprev := ih (fun k => g k.castSucc)
      simp only [Fin.castSucc_zero] at hprev
      have hsum_eq :
          (∑ i : Fin m, (g i.castSucc.succ - g i.castSucc.castSucc)) =
            ∑ i : Fin m, (g i.succ.castSucc - g i.castSucc.castSucc) := by
        refine Finset.sum_congr rfl (fun i _ => ?_)
        rw [Fin.succ_castSucc]
      rw [hsum_eq, hprev]
      have hsucc : (Fin.last m).succ = Fin.last (m + 1) := Fin.succ_last m
      rw [hsucc]
      ring
  have hdiff : f t₂ - f t₁ = ∑ i : Fin n, (f (points i.succ) - f (points i.castSucc)) := by
    rw [htele n (fun k => f (points k)), h₁, h₂]
  calc
    |f t₁ - f t₂| = |f t₂ - f t₁| := abs_sub_comm _ _
    _ = |∑ i : Fin n, (f (points i.succ) - f (points i.castSucc))| := by rw [hdiff]
    _ ≤ ∑ i : Fin n, |f (points i.succ) - f (points i.castSucc)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i : Fin n, (C * |points i.succ - points i.castSucc|) :=
      Finset.sum_le_sum (fun i _ => hsteps i)
    _ = C * ∑ i : Fin n, |points i.succ - points i.castSucc| := by rw [← Finset.mul_sum]
    _ = C * |t₁ - t₂| := by rw [hsum]

/-- The reference norm at ordinate -1 is nonnegative. -/
theorem negative_bottom_gaussian_lower_window_mid_center_ref_norm_nonneg (δ : ℝ) :
    0 ≤ ‖gaussianMellin δ ((1 / 2 : ℂ) - Complex.I)‖ :=
  norm_nonneg _

/-- The assembly theorem: the full Lipschitz bound for the norm of the Gaussian Mellin transform
on the window [-(17/12), -(67/48)], proved from the local Lipschitz leaf and the chaining steps. -/
theorem negative_bottom_gaussian_lower_window_mid_center_lipschitz_F9004 (δ : ℝ) {t₁ t₂ : ℝ}
    (h₁lo : -(17 / 12) ≤ t₁) (h₁hi : t₁ ≤ -(67 / 48))
    (h₂lo : -(17 / 12) ≤ t₂) (h₂hi : t₂ ≤ -(67 / 48)) :
    |‖gaussianMellin δ ((1 / 2 : ℂ) + (t₁ : ℝ) * Complex.I)‖ -
        ‖gaussianMellin δ ((1 / 2 : ℂ) + (t₂ : ℝ) * Complex.I)‖| ≤
      24 * |t₁ - t₂| * ‖gaussianMellin δ ((1 / 2 : ℂ) - Complex.I)‖ := by
  obtain ⟨n, points, _hn, hpt₁, hpt₂, hdist, hsum, hin⟩ :=
    negative_bottom_gaussian_lower_window_mid_center_chain_exists h₁lo h₁hi h₂lo h₂hi
  let f : ℝ → ℝ := fun t => ‖gaussianMellin δ ((1 / 2 : ℂ) + (t : ℝ) * Complex.I)‖
  let C : ℝ := 24 * ‖gaussianMellin δ ((1 / 2 : ℂ) - Complex.I)‖
  have hsteps : ∀ i : Fin n,
      |f (points i.succ) - f (points i.castSucc)| ≤ C * |points i.succ - points i.castSucc| := by
    intro i
    have hloc := negative_bottom_gaussian_lower_window_mid_center_lipschitz_local δ
      (hin i.succ).1 (hin i.succ).2 (hin i.castSucc).1 (hin i.castSucc).2 (hdist i)
    have hmul :
        24 * |points i.succ - points i.castSucc| * ‖gaussianMellin δ ((1 / 2 : ℂ) - Complex.I)‖ =
          C * |points i.succ - points i.castSucc| := by
      dsimp only [C]
      ring
    simpa only [f, hmul] using hloc
  have hbound := negative_bottom_gaussian_lower_window_mid_center_chain_bound
    f C n points hpt₁ hpt₂ hsteps hsum
  have hmul_end :
      C * |t₁ - t₂| = 24 * |t₁ - t₂| * ‖gaussianMellin δ ((1 / 2 : ℂ) - Complex.I)‖ := by
    dsimp only [C]
    ring
  simpa only [f, hmul_end] using hbound

end LeanLab.HelfgottMajor.Decomp431a
