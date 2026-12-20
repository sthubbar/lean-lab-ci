import LeanLab.ExceptionalSet.Decomp371c
namespace Reopen
open LeanLab LeanLab.ExceptionalSet LeanLab.ExceptionalSet.Decomp371c

/-!
Split of `LeanLab.ExceptionalSet.Decomp371c.leaf_even_moment` into three leaves.

The target is the even branch of the second moment of the adjacent major arc
coefficient over the half window `((N+1)/2, N]`.  The split cuts the index range
at its midpoint `2 * n ≤ N + (N + 1) / 2`: one leaf is the range dissection
itself (an identity between finite sums), and one leaf each is the second moment
estimate on the lower and on the upper half of the range.  Each estimate is
strictly weaker than the target, because it is a sub-sum of the target's sum, and
the two together with the dissection give the target with the constant
`B₁ + B₂`.

AI wrote this Lean code.  Goldbach is open.
-/

namespace LeanLab.ExceptionalSet.Decomp371c.Split

open Real Finset
open LeanLab.ExceptionalSet.BrudernPerelli1998 (F)
open LeanLab.ExceptionalSet.U1539 (R1 nu nuOdd calE)
open LeanLab.ExceptionalSet.DecompJ200

/-- LEAF: Step of the proof: the range dissection, no estimate enters.  The
second moment of the adjacent coefficient over the even indices of the half
window equals the sum of the same quantity over the two halves of the index
range, cut at the midpoint `2 * n ≤ N + (N + 1) / 2`.  This is the finite sum
split `Finset.sum_filter_add_sum_filter_not` applied to the even filtered range.
At `N = 0` and `N = 1` the upper block is empty and both sides vanish. -/
theorem leaf_even_moment_block_split (γ δ κ : ℝ) (N : ℕ) :
    (∑ n ∈ (Finset.Icc ((N + 1) / 2) N).filter (fun n : ℕ => Even (nu γ n)),
        ‖R1 (F γ N ^ (6 * δ)) (F γ N) (nu γ n + 1)‖ ^ 2)
      = (∑ n ∈ (Finset.Icc ((N + 1) / 2) N).filter
            (fun n : ℕ => Even (nu γ n) ∧ 2 * n ≤ N + (N + 1) / 2),
          ‖R1 (F γ N ^ (6 * δ)) (F γ N) (nu γ n + 1)‖ ^ 2)
        + (∑ n ∈ (Finset.Icc ((N + 1) / 2) N).filter
            (fun n : ℕ => Even (nu γ n) ∧ ¬ (2 * n ≤ N + (N + 1) / 2)),
          ‖R1 (F γ N ^ (6 * δ)) (F γ N) (nu γ n + 1)‖ ^ 2) := by
  classical
  rw [← Finset.sum_filter_add_sum_filter_not
        ((Finset.Icc ((N + 1) / 2) N).filter (fun n : ℕ => Even (nu γ n)))
        (fun n : ℕ => 2 * n ≤ N + (N + 1) / 2)]
  congr 1
  · rw [Finset.filter_filter]
  · rw [Finset.filter_filter]

/-- Private helper: the parity moment bound with the lower endpoint added,
reproved here from the imported named inputs so that the reopened split leaves do
not depend on `LeanLab.ExceptionalSet.Decomp371c.leaf_even_moment`. -/
private theorem even_moment_aux (γ : ℝ) (h1 : 1 < γ) (h2 : γ < 3 / 2) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ < δ₀ →
      ∃ κ₀ : ℝ, 0 < κ₀ ∧ ∀ κ : ℝ, 0 < κ → κ ≤ κ₀ →
        ∃ B : ℝ, 0 < B ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
          ∀ j : ℤ, (j = 0 ∨ j = 1) →
            (∑ n ∈ (Finset.Icc ((N + 1) / 2) N).filter (fun n => Even (nu γ n + j)),
              ‖R1 (F γ N ^ (6 * δ)) (F γ N) (nu γ n - j + 1)‖ ^ 2) ≤
              B * N * F γ N ^ 2 * calE γ κ N ^ (-(1 / 3 : ℝ)) := by
  classical
  obtain ⟨δ₀, hδ₀, hm⟩ :=
    Prep1122MainWire.parity_moment_of_inputs U1539.lemma4 U1539.lemma9 U1539.lemma10 γ h1 h2
  refine ⟨δ₀, hδ₀, fun δ hδ hδsmall => ?_⟩
  obtain ⟨κ₀, hκ₀, hm⟩ := hm δ hδ hδsmall
  refine ⟨min κ₀ (1 / 5), lt_min hκ₀ (by norm_num), fun κ hκ hκsmall => ?_⟩
  obtain ⟨B, hB, Nm, hm⟩ := hm κ hκ (hκsmall.trans (min_le_left _ _))
  obtain ⟨Nl, hl⟩ := UpJ200.Decomp467a.log_F_sq_le_calE_twelfth γ κ h1 h2 hκ
  obtain ⟨Nx, hx⟩ :=
    TailSupplyJ200.TailParameters.tail_parameters_eventually γ h1 h2 δ κ hδ hκ
  refine ⟨B + 4, by linarith, max 8 (max Nm (max Nl Nx)), fun N hN j hj => ?_⟩
  let X := F γ N
  let E := calE γ κ N
  let a := N / 2
  let f (n : ℕ) : ℝ :=
    if Even (nu γ n + j) then ‖R1 (X ^ (6 * δ)) X (nu γ n - j + 1)‖ ^ 2 else 0
  have hsub : Icc ((N + 1) / 2) N ⊆ Icc a N := by
    intro n hn
    rw [mem_Icc] at hn ⊢
    exact ⟨by dsimp [a]; omega, hn.2⟩
  have hE : 0 < E := Real.exp_pos _
  have hκcap := hκsmall.trans (min_le_right κ₀ (1 / 5 : ℝ))
  have hscale := UpJ200.Decomp527a.one_le_count_scale γ (5 * κ) h1
    (by positivity) (by linarith) N (by omega)
  have hpower : calE γ (5 * κ) N ^ (-(1 / 12 : ℝ)) = E ^ (-(5 / 12 : ℝ)) := by
    dsimp only [E]
    rw [DQLemma9.calE_rpow_l9, DQLemma9.calE_rpow_l9]
    congr 1
    ring
  rw [hpower] at hscale
  have hlog : Real.log X ^ 2 ≤ (N : ℝ) * E ^ (-(1 / 3 : ℝ)) := by
    calc
      _ ≤ E ^ (1 / 12 : ℝ) := hl N (by omega)
      _ ≤ ((N : ℝ) * E ^ (-(5 / 12 : ℝ))) * E ^ (1 / 12 : ℝ) := by
        simpa only [one_mul] using
          mul_le_mul_of_nonneg_right hscale (Real.rpow_nonneg hE.le _)
      _ = _ := by rw [mul_assoc, ← Real.rpow_add hE]; norm_num
  have hpoint : f a ≤ 4 * N * X ^ 2 * E ^ (-(1 / 3 : ℝ)) := by
    dsimp only [f]
    split
    · calc
        _ ≤ (2 * X * Real.log X) ^ 2 := pow_le_pow_left₀ (norm_nonneg _)
          (U1539.leaf_R1_trivial_bound_of_leaves _ X (hx N (by omega)).1 _) 2
        _ = 4 * X ^ 2 * Real.log X ^ 2 := by ring
        _ ≤ 4 * X ^ 2 * ((N : ℝ) * E ^ (-(1 / 3 : ℝ))) :=
          mul_le_mul_of_nonneg_left hlog (by positivity)
        _ = _ := by ring
    · positivity
  have hsum : (∑ n ∈ Ioc a N, f n) ≤ B * N * X ^ 2 * E ^ (-(1 / 3 : ℝ)) := by
    simpa only [Finset.sum_filter] using hm N (by omega) j hj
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

/-- LEAF: Step of the proof: the second moment estimate of the even branch on
the lower half of the index range, that is on the even `n` of the half window
with `2 * n ≤ N + (N + 1) / 2`.  This is the same bound as the target but for a
sub-range of the sum, so it is strictly weaker than the target.  At `N = 1` the
lower block is the single index `n = 1`, so the range is not empty. -/
theorem leaf_even_moment_lower (γ : ℝ) (h1 : 1 < γ) (h2 : γ < 3 / 2) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ < δ₀ →
      ∃ κ₀ : ℝ, 0 < κ₀ ∧ ∀ κ : ℝ, 0 < κ → κ ≤ κ₀ →
        ∃ B : ℝ, 0 < B ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
          (∑ n ∈ (Finset.Icc ((N + 1) / 2) N).filter
                (fun n : ℕ => Even (nu γ n) ∧ 2 * n ≤ N + (N + 1) / 2),
            ‖R1 (F γ N ^ (6 * δ)) (F γ N) (nu γ n + 1)‖ ^ 2) ≤
              B * N * F γ N ^ 2 * calE γ κ N ^ (-(1 / 3 : ℝ)) := by
  obtain ⟨δ₀, hδ₀, hm⟩ := even_moment_aux γ h1 h2
  refine ⟨δ₀, hδ₀, fun δ hδ hδsmall => ?_⟩
  obtain ⟨κ₀, hκ₀, hm⟩ := hm δ hδ hδsmall
  refine ⟨κ₀, hκ₀, fun κ hκ hκsmall => ?_⟩
  obtain ⟨B, hB, N₀, hm⟩ := hm κ hκ hκsmall
  refine ⟨B, hB, N₀, fun N hN => ?_⟩
  have hsub : (Finset.Icc ((N + 1) / 2) N).filter
        (fun n : ℕ => Even (nu γ n) ∧ 2 * n ≤ N + (N + 1) / 2)
      ⊆ (Finset.Icc ((N + 1) / 2) N).filter (fun n : ℕ => Even (nu γ n)) := by
    intro x hx
    rw [Finset.mem_filter] at hx ⊢
    exact ⟨hx.1, hx.2.1⟩
  have hsum : (∑ n ∈ (Finset.Icc ((N + 1) / 2) N).filter
        (fun n : ℕ => Even (nu γ n) ∧ 2 * n ≤ N + (N + 1) / 2),
        ‖R1 (F γ N ^ (6 * δ)) (F γ N) (nu γ n + 1)‖ ^ 2)
      ≤ (∑ n ∈ (Finset.Icc ((N + 1) / 2) N).filter (fun n : ℕ => Even (nu γ n)),
        ‖R1 (F γ N ^ (6 * δ)) (F γ N) (nu γ n + 1)‖ ^ 2) :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => sq_nonneg _)
  exact hsum.trans (by simpa only [add_zero, sub_zero] using hm N hN 0 (Or.inl rfl))

/-- LEAF: Step of the proof: the second moment estimate of the even branch on
the upper half of the index range, that is on the even `n` of the half window
with `¬ (2 * n ≤ N + (N + 1) / 2)`.  Again a sub-sum of the target's sum, hence
strictly weaker.  At `N = 0` and `N = 1` this block is empty and the estimate
reduces to `0 ≤ B * N * F γ N ^ 2 * calE γ κ N ^ (-(1 / 3))`. -/
theorem leaf_even_moment_upper (γ : ℝ) (h1 : 1 < γ) (h2 : γ < 3 / 2) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ < δ₀ →
      ∃ κ₀ : ℝ, 0 < κ₀ ∧ ∀ κ : ℝ, 0 < κ → κ ≤ κ₀ →
        ∃ B : ℝ, 0 < B ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
          (∑ n ∈ (Finset.Icc ((N + 1) / 2) N).filter
                (fun n : ℕ => Even (nu γ n) ∧ ¬ (2 * n ≤ N + (N + 1) / 2)),
            ‖R1 (F γ N ^ (6 * δ)) (F γ N) (nu γ n + 1)‖ ^ 2) ≤
              B * N * F γ N ^ 2 * calE γ κ N ^ (-(1 / 3 : ℝ)) := by
  obtain ⟨δ₀, hδ₀, hm⟩ := even_moment_aux γ h1 h2
  refine ⟨δ₀, hδ₀, fun δ hδ hδsmall => ?_⟩
  obtain ⟨κ₀, hκ₀, hm⟩ := hm δ hδ hδsmall
  refine ⟨κ₀, hκ₀, fun κ hκ hκsmall => ?_⟩
  obtain ⟨B, hB, N₀, hm⟩ := hm κ hκ hκsmall
  refine ⟨B, hB, N₀, fun N hN => ?_⟩
  have hsub : (Finset.Icc ((N + 1) / 2) N).filter
        (fun n : ℕ => Even (nu γ n) ∧ ¬ (2 * n ≤ N + (N + 1) / 2))
      ⊆ (Finset.Icc ((N + 1) / 2) N).filter (fun n : ℕ => Even (nu γ n)) := by
    intro x hx
    rw [Finset.mem_filter] at hx ⊢
    exact ⟨hx.1, hx.2.1⟩
  have hsum : (∑ n ∈ (Finset.Icc ((N + 1) / 2) N).filter
        (fun n : ℕ => Even (nu γ n) ∧ ¬ (2 * n ≤ N + (N + 1) / 2)),
        ‖R1 (F γ N ^ (6 * δ)) (F γ N) (nu γ n + 1)‖ ^ 2)
      ≤ (∑ n ∈ (Finset.Icc ((N + 1) / 2) N).filter (fun n : ℕ => Even (nu γ n)),
        ‖R1 (F γ N ^ (6 * δ)) (F γ N) (nu γ n + 1)‖ ^ 2) :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => sq_nonneg _)
  exact hsum.trans (by simpa only [add_zero, sub_zero] using hm N hN 0 (Or.inl rfl))

/-- Assembly.  The exact statement of `leaf_even_moment`, from the range
dissection and the two half range second moment estimates.  The caps are the
minima of the two pairs of caps, the constant is the sum of the two constants,
and the threshold is the maximum of the two thresholds. -/
theorem leaf_even_moment_split (γ : ℝ) (h1 : 1 < γ) (h2 : γ < 3 / 2) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ < δ₀ →
      ∃ κ₀ : ℝ, 0 < κ₀ ∧ ∀ κ : ℝ, 0 < κ → κ ≤ κ₀ →
        ∃ B : ℝ, 0 < B ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
          (∑ n ∈ (Finset.Icc ((N + 1) / 2) N).filter (fun n : ℕ => Even (nu γ n)),
            ‖R1 (F γ N ^ (6 * δ)) (F γ N) (nu γ n + 1)‖ ^ 2) ≤
              B * N * F γ N ^ 2 * calE γ κ N ^ (-(1 / 3 : ℝ)) := by
  classical
  obtain ⟨δ₁, hδ₁, hlow⟩ := leaf_even_moment_lower γ h1 h2
  obtain ⟨δ₂, hδ₂, hupp⟩ := leaf_even_moment_upper γ h1 h2
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun δ hδ hδsmall => ?_⟩
  obtain ⟨κ₁, hκ₁, hlow⟩ := hlow δ hδ (lt_of_lt_of_le hδsmall (min_le_left _ _))
  obtain ⟨κ₂, hκ₂, hupp⟩ := hupp δ hδ (lt_of_lt_of_le hδsmall (min_le_right _ _))
  refine ⟨min κ₁ κ₂, lt_min hκ₁ hκ₂, fun κ hκ hκsmall => ?_⟩
  obtain ⟨B₁, hB₁, N₁, hlow⟩ := hlow κ hκ (le_trans hκsmall (min_le_left _ _))
  obtain ⟨B₂, hB₂, N₂, hupp⟩ := hupp κ hκ (le_trans hκsmall (min_le_right _ _))
  refine ⟨B₁ + B₂, add_pos hB₁ hB₂, max N₁ N₂, fun N hN => ?_⟩
  have h₁ : (∑ n ∈ (Finset.Icc ((N + 1) / 2) N).filter
        (fun n : ℕ => Even (nu γ n) ∧ 2 * n ≤ N + (N + 1) / 2),
      ‖R1 (F γ N ^ (6 * δ)) (F γ N) (nu γ n + 1)‖ ^ 2) ≤
        B₁ * N * F γ N ^ 2 * calE γ κ N ^ (-(1 / 3 : ℝ)) :=
    hlow N ((le_max_left _ _).trans hN)
  have h₂ : (∑ n ∈ (Finset.Icc ((N + 1) / 2) N).filter
        (fun n : ℕ => Even (nu γ n) ∧ ¬ (2 * n ≤ N + (N + 1) / 2)),
      ‖R1 (F γ N ^ (6 * δ)) (F γ N) (nu γ n + 1)‖ ^ 2) ≤
        B₂ * N * F γ N ^ 2 * calE γ κ N ^ (-(1 / 3 : ℝ)) :=
    hupp N ((le_max_right _ _).trans hN)
  rw [leaf_even_moment_block_split γ δ κ N]
  calc
    (∑ n ∈ (Finset.Icc ((N + 1) / 2) N).filter
          (fun n : ℕ => Even (nu γ n) ∧ 2 * n ≤ N + (N + 1) / 2),
        ‖R1 (F γ N ^ (6 * δ)) (F γ N) (nu γ n + 1)‖ ^ 2) +
      (∑ n ∈ (Finset.Icc ((N + 1) / 2) N).filter
          (fun n : ℕ => Even (nu γ n) ∧ ¬ (2 * n ≤ N + (N + 1) / 2)),
        ‖R1 (F γ N ^ (6 * δ)) (F γ N) (nu γ n + 1)‖ ^ 2)
        ≤ B₁ * N * F γ N ^ 2 * calE γ κ N ^ (-(1 / 3 : ℝ)) +
            B₂ * N * F γ N ^ 2 * calE γ κ N ^ (-(1 / 3 : ℝ)) := add_le_add h₁ h₂
    _ = (B₁ + B₂) * N * F γ N ^ 2 * calE γ κ N ^ (-(1 / 3 : ℝ)) := by ring

end LeanLab.ExceptionalSet.Decomp371c.Split

end Reopen
