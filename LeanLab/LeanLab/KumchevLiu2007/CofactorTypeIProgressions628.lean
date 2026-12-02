/-
Kumchev and Liu 2007, arXiv 0801.0130.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.KumchevLiu2007.CofactorOverlap628

namespace LeanLab.KumchevLiu2007.BlockSplit628

open LeanLab.PNTPort.LargeSieve LeanLab.PNTPort.Vinogradov
open scoped BigOperators
attribute [local instance] Classical.propDecidable

/-- Liu and Zhan 1997 page 384 displays 17 through 19. An exact
positive overlap imposes a lower square bound and two upper bounds. -/
theorem cofactor_overlap_gap_positive {x H : ℝ} (hx : 0 < x) (n r : ℕ) :
    0 < quadraticOverlap H x (2 * x) (n + r) n ↔
      x < (n : ℝ) ^ 2 ∧ ((n + r : ℕ) : ℝ) ^ 2 < 2 * x + H ∧
        ((n + r : ℕ) : ℝ) ^ 2 - (n : ℝ) ^ 2 < H := by
  have hsq : (n : ℝ) ^ 2 ≤ ((n + r : ℕ) : ℝ) ^ 2 :=
    pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast Nat.le_add_right n r) 2
  unfold quadraticOverlap
  simp only [min_eq_right hsq, max_eq_left hsq, lt_max_iff, lt_irrefl, false_or,
    sub_pos, max_lt_iff, lt_min_iff]
  constructor
  · rintro ⟨⟨_, hhi⟩, hn, hgap⟩
    exact ⟨hn, by linarith, by linarith⟩
  · rintro ⟨hn, hhi, hgap⟩
    exact ⟨⟨by linarith, by linarith⟩, hn, by linarith⟩

/-- Liu and Zhan 1997 page 384 displays 17 through 19 and page 385.
The two divisor constraints at a fixed positive gap give one arithmetic
progression. Partial summation bounds its exact overlap-weighted sum. -/
theorem cofactor_typeI_progression_row (x H α : ℝ) (hx : 0 < x) (hH : 0 ≤ H)
    (m₁ m₂ r N : ℕ) (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) (hr : 0 < r)
    (hcap : (r : ℝ) * (Nat.lcm m₁ m₂ : ℝ) ≤ H / 2) :
    ‖∑ n ∈ (Finset.range (N - r)).filter (fun n => m₁ ∣ n + r ∧ m₂ ∣ n),
      quadraticOverlap H x (2 * x) (n + r) n •
      e (α * (((n + r : ℕ) : ℝ) ^ 2 - (n : ℝ) ^ 2))‖ ≤
      4 * H * G (H / ((r : ℝ) * Nat.lcm m₁ m₂)) (α * (2 * r * Nat.lcm m₁ m₂)) := by
  let ℓ := Nat.lcm m₁ m₂
  have hℓ : 0 < ℓ := Nat.lcm_pos hm₁ hm₂
  have hrℓ : 0 < (r : ℝ) * (ℓ : ℝ) := by positivity
  let w (n : ℕ) := quadraticOverlap H x (2 * x) (n + r) n
  let F (n : ℕ) := w n • e (α * (((n + r : ℕ) : ℝ) ^ 2 - (n : ℝ) ^ 2))
  let S := (Finset.range (N - r)).filter (fun n => m₁ ∣ n + r ∧ m₂ ∣ n)
  let T := S.filter (fun n => 0 < w n)
  have hfilter : (∑ n ∈ S, F n) = ∑ n ∈ T, F n := by
    symm
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro n hn hn'
    have hn0 : ¬ 0 < w n := fun h => hn' (Finset.mem_filter.mpr ⟨hn, h⟩)
    have hw : w n = 0 := le_antisymm (le_of_not_gt hn0) (le_max_left _ _)
    simp [F, hw]
  change ‖∑ n ∈ S, F n‖ ≤ _
  rw [hfilter]
  by_cases hT : T.Nonempty
  · let u := T.min' hT
    let v := T.max' hT
    have hu : u ∈ T := Finset.min'_mem _ _
    have hv : v ∈ T := Finset.max'_mem _ _
    have hlo (n : ℕ) (hn : n ∈ T) : u ≤ n := Finset.min'_le _ _ hn
    have hhi (n : ℕ) (hn : n ∈ T) : n ≤ v := Finset.le_max' _ _ hn
    have hmem (n : ℕ) (hn : n ∈ T) : n < N - r ∧ (m₁ ∣ n + r ∧ m₂ ∣ n) ∧ 0 < w n := by
      simpa [T, S, and_assoc] using hn
    have hdvd (n : ℕ) (hn : n ∈ T) : ℓ ∣ n - u := by
      obtain ⟨_, ⟨hn1, hn2⟩, _⟩ := hmem n hn
      obtain ⟨_, ⟨hu1, hu2⟩, _⟩ := hmem u hu
      have h1 : m₁ ∣ (n + r) - (u + r) := Nat.dvd_sub hn1 hu1
      rw [show n + r - (u + r) = n - u by omega] at h1
      exact Nat.lcm_dvd h1 (Nat.dvd_sub hn2 hu2)
    let K := (v - u) / ℓ + 1
    have hvEq : u + (K - 1) * ℓ = v := by
      have h := Nat.div_mul_cancel (hdvd v hv)
      dsimp only [K]
      rw [Nat.add_sub_cancel, h, Nat.add_sub_of_le (hlo v hv)]
    have hbetween (n : ℕ) (hun : u ≤ n) (hnv : n ≤ v) : 0 < w n := by
      have hu' := (cofactor_overlap_gap_positive hx u r).1 (hmem u hu).2.2
      have hv' := (cofactor_overlap_gap_positive hx v r).1 (hmem v hv).2.2
      apply (cofactor_overlap_gap_positive hx n r).2
      refine ⟨hu'.1.trans_le (pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hun) 2),
        lt_of_le_of_lt (pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast Nat.add_le_add_right hnv r) 2)
          hv'.2.1, ?_⟩
      have hh : (n : ℝ) ≤ v := by exact_mod_cast hnv
      have hh' := mul_le_mul_of_nonneg_left hh (show 0 ≤ 2 * (r : ℝ) by positivity)
      push_cast at hv' ⊢
      nlinarith [hv'.2.2]
    have hT_eq : T = (Finset.range K).image (fun j => u + j * ℓ) := by
      ext n
      constructor
      · intro hn
        refine Finset.mem_image.mpr ⟨(n - u) / ℓ, Finset.mem_range.mpr ?_, ?_⟩
        · exact Nat.lt_succ_of_le (Nat.div_le_div_right (Nat.sub_le_sub_right (hhi n hn) _))
        · rw [Nat.div_mul_cancel (hdvd n hn), Nat.add_sub_of_le (hlo n hn)]
      · rintro hn
        obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hn
        have hjK := Finset.mem_range.mp hj
        have hlow : u ≤ u + j * ℓ := Nat.le_add_right _ _
        have hhigh : u + j * ℓ ≤ v := by
          rw [← hvEq]
          exact Nat.add_le_add_left (Nat.mul_le_mul_right ℓ (by omega)) u
        obtain ⟨_, ⟨hu1, hu2⟩, _⟩ := hmem u hu
        have h1 : m₁ ∣ j * ℓ := (Nat.dvd_lcm_left m₁ m₂).trans (dvd_mul_left ℓ j)
        have h2 : m₂ ∣ j * ℓ := (Nat.dvd_lcm_right m₁ m₂).trans (dvd_mul_left ℓ j)
        apply Finset.mem_filter.mpr
        refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (hhigh.trans_lt (hmem v hv).1),
          ?_, Nat.dvd_add hu2 h2⟩, hbetween _ hlow hhigh⟩
        simpa only [add_right_comm] using Nat.dvd_add hu1 h1
    have hinj : Set.InjOn (fun j : ℕ => u + j * ℓ) ↑(Finset.range K) := by
      intro i _ j _ h
      exact Nat.eq_of_mul_eq_mul_right hℓ (Nat.add_left_cancel h)
    have hK : (K : ℝ) ≤ H / ((r : ℝ) * ℓ) := by
      have hvS := (cofactor_overlap_gap_positive hx v r).1 (hmem v hv).2.2
      have hvS' := hvS.2.2
      push_cast at hvS'
      have hk1 : (K : ℝ) = ((K - 1 : ℕ) : ℝ) + 1 := by
        have h : K - 1 + 1 = K := by dsimp [K]
        exact_mod_cast h.symm
      have hvR : (u : ℝ) + ((K - 1 : ℕ) : ℝ) * (ℓ : ℝ) = v := by exact_mod_cast hvEq
      have hu0 : (0 : ℝ) ≤ u := Nat.cast_nonneg _
      have huv : ((K - 1 : ℕ) : ℝ) * (ℓ : ℝ) ≤ v := by linarith
      have hmul := mul_le_mul_of_nonneg_right huv (Nat.cast_nonneg (α := ℝ) r)
      apply (le_div_iff₀ hrℓ).2
      rw [hk1]
      nlinarith [sq_nonneg (r : ℝ)]
    have hphase (j : ℕ) : F (u + j * ℓ) = w (u + j * ℓ) •
        e (α * (2 * (u : ℝ) * r + (r : ℝ) ^ 2) + (j : ℝ) * (α * (2 * r * ℓ))) := by
      dsimp only [F]
      congr 2
      push_cast
      ring
    rw [hT_eq, Finset.sum_image hinj]
    simp_rw [hphase]
    exact (cofactor_overlap_progression_geometric H x (2 * x) _ _ hH u ℓ r K).trans
      (mul_le_mul_of_nonneg_left (G_mono hK _) (by positivity))
  · rw [Finset.not_nonempty_iff_eq_empty.mp hT, Finset.sum_empty, norm_zero]
    exact mul_nonneg (by positivity) (G_nonneg (by positivity) _)

end LeanLab.KumchevLiu2007.BlockSplit628
