import LeanLab.KumchevLiu2007.SPLIT_leaf_a22_p2_corr

namespace LeanLab.KumchevLiu2007.F2981.S3RoughCorr

open Real Complex MeasureTheory LeanLab.KumchevLiu2007 Task556a Task556d
open LeanLab.KumchevLiu2007.Prep1121KLMajor LeanLab.KumchevLiu2007.Split1122KLA22Parts
open scoped BigOperators Topology
attribute [local instance] Classical.propDecidable

/-- Algebraic identity for the overlap of two moving-square indicators. -/
private theorem short_window_indicator_pair_kl (m n : ℕ) (u a b : ℝ) (hab : a ≤ b) :
    (∫ t in a..b,
      (if t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + u then (1 : ℝ) else 0) *
      (if t < (n : ℝ) ^ 2 ∧ (n : ℝ) ^ 2 ≤ t + u then (1 : ℝ) else 0)) =
    max 0 (min b (min ((m : ℝ) ^ 2) ((n : ℝ) ^ 2)) -
      max a (max ((m : ℝ) ^ 2) ((n : ℝ) ^ 2) - u)) := by
  have h := Task674.short_pair_integral ((m : ℝ) ^ 2) ((n : ℝ) ^ 2) u a b 1 hab
  rw [mul_one] at h
  convert h using 1
  congr 1
  funext t
  by_cases hm : t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + u <;>
    by_cases hn : t < (n : ℝ) ^ 2 ∧ (n : ℝ) ^ 2 ≤ t + u <;> simp [hm, hn]

/-- Expand the integrated squared moving sum into its diagonal and distinct-index terms. -/
private theorem square_energy_diag_offdiag_kl (S : Finset ℕ) (c : ℕ → ℂ) (u a b : ℝ) :
    (∫ t in a..b, ‖∑ m ∈ S.filter
      (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + u), c m‖ ^ 2) =
    (∑ m ∈ S, ‖c m‖ ^ 2 *
      (∫ t in a..b, if t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + u then (1 : ℝ) else 0)) +
    ∑ m ∈ S, ∑ n ∈ S.filter (fun n : ℕ => n ≠ m),
      (c m * (starRingEnd ℂ) (c n)).re *
      (∫ t in a..b,
        (if t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + u then (1 : ℝ) else 0) *
        (if t < (n : ℝ) ^ 2 ∧ (n : ℝ) ^ 2 ≤ t + u then (1 : ℝ) else 0)) := by
  let w (m : ℕ) (t : ℝ) : ℝ :=
    if t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + u then 1 else 0
  change _ = (∑ m ∈ S, ‖c m‖ ^ 2 * ∫ t in a..b, w m t) +
    ∑ m ∈ S, ∑ n ∈ S.filter (fun n : ℕ => n ≠ m),
      (c m * (starRingEnd ℂ) (c n)).re * ∫ t in a..b, w m t * w n t
  have forward (l r : ℝ) (hlr : l ≤ r) :
      (∫ t in l..r, ‖∑ m ∈ S.filter
        (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + u), c m‖ ^ 2) =
      (∑ m ∈ S, ‖c m‖ ^ 2 * ∫ t in l..r, w m t) +
      ∑ m ∈ S, ∑ n ∈ S.filter (fun n : ℕ => n ≠ m),
        (c m * (starRingEnd ℂ) (c n)).re * ∫ t in l..r, w m t * w n t := by
    let term (m n : ℕ) :=
      (c m * (starRingEnd ℂ) (c n)).re * ∫ t in l..r, w m t * w n t
    calc
      _ = ∑ m ∈ S, ∑ n ∈ S, term m n := by
        rw [Task674.short_sum_energy_eq_pairs S c u l r hlr]
        apply Finset.sum_congr rfl
        intro m _
        apply Finset.sum_congr rfl
        intro n _
        dsimp only [term, w]
        rw [short_window_indicator_pair_kl m n u l r hlr, mul_comm]
      _ = _ := by
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro m hm
        rw [← Finset.add_sum_erase S (term m) hm, Finset.filter_ne']
        congr 1
        dsimp only [term]
        have hdiag : (c m * (starRingEnd ℂ) (c m)).re = ‖c m‖ ^ 2 := by
          rw [Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
        rw [hdiag]
        congr 1
        apply congrArg (fun f : ℝ → ℝ => ∫ t in l..r, f t)
        funext t
        dsimp [w]
        split_ifs <;> norm_num
  rcases le_total a b with hab | hba
  · exact forward a b hab
  · rw [intervalIntegral.integral_symm b a, forward b a hba, neg_add]
    simp only [← Finset.sum_neg_distrib, ← mul_neg, ← intervalIntegral.integral_symm b a]

/-- LEAF: Bound the diagonal contribution to the fixed-increment square energy of the
semiprime character sum for a nonprincipal character, uniformly over increments between
delta times the window and three times that quantity. -/
theorem leaf_a22_p2_corr_nonprincipal_diagonal :
    ∀ B : ℝ, 0 < B → ∀ ε : ℝ, 0 < ε → ε ≤ 7 / 18 →
      ∃ C X0 : ℝ, 0 < C ∧ ∀ X H : ℝ, X0 ≤ X →
        X ^ (7 / 18 + ε) * (Real.log X ^ B) ^ (-4 : ℤ) ≤ H →
        H ≤ windowY X ε * (Real.log X ^ B) ^ (-4 : ℤ) →
        ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ Real.log X ^ B →
        ∀ χ : DirichletCharacter ℂ q, χ ≠ 1 → ∀ δ : ℝ,
          0 < δ → δ ≤ (q : ℝ) * (H / Real.log X ^ B) / windowY X ε →
          ∀ u : ℝ, δ * windowY X ε ≤ u → u ≤ 3 * (δ * windowY X ε) →
            (∑ m ∈ squareWindow (windowY X ε),
              ‖(if ∃ p1 p2 : ℕ, p1.Prime ∧ p2.Prime ∧
                    windowY X ε ^ (1 / 4 : ℝ) * (Real.log X ^ B) ^ (-2 : ℤ) ≤ (p1 : ℝ) ∧
                    p1 ≤ p2 ∧ m = p1 * p2 then χ m else 0)‖ ^ 2 *
              (∫ t in windowY X ε / 4..windowY X ε,
                if t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + u then (1 : ℝ) else 0))
            ≤ C * ((q : ℝ) * (H / Real.log X ^ B)) ^ 2 * (Real.log X ^ B) ^ (-4 : ℤ) := by
  sorry

/-- LEAF: Bound the strictly off-diagonal correlation contribution to the fixed-increment
square energy of the semiprime character sum for a nonprincipal character, uniformly over
increments between delta times the window and three times that quantity. -/
theorem leaf_a22_p2_corr_nonprincipal_offdiagonal :
    ∀ B : ℝ, 0 < B → ∀ ε : ℝ, 0 < ε → ε ≤ 7 / 18 →
      ∃ C X0 : ℝ, 0 < C ∧ ∀ X H : ℝ, X0 ≤ X →
        X ^ (7 / 18 + ε) * (Real.log X ^ B) ^ (-4 : ℤ) ≤ H →
        H ≤ windowY X ε * (Real.log X ^ B) ^ (-4 : ℤ) →
        ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ Real.log X ^ B →
        ∀ χ : DirichletCharacter ℂ q, χ ≠ 1 → ∀ δ : ℝ,
          0 < δ → δ ≤ (q : ℝ) * (H / Real.log X ^ B) / windowY X ε →
          ∀ u : ℝ, δ * windowY X ε ≤ u → u ≤ 3 * (δ * windowY X ε) →
            (∑ m ∈ squareWindow (windowY X ε),
              ∑ n ∈ (squareWindow (windowY X ε)).filter (fun n : ℕ => n ≠ m),
                ((if ∃ p1 p2 : ℕ, p1.Prime ∧ p2.Prime ∧
                    windowY X ε ^ (1 / 4 : ℝ) * (Real.log X ^ B) ^ (-2 : ℤ) ≤ (p1 : ℝ) ∧
                    p1 ≤ p2 ∧ m = p1 * p2 then χ m else 0) *
                 (starRingEnd ℂ)
                   (if ∃ p1 p2 : ℕ, p1.Prime ∧ p2.Prime ∧
                      windowY X ε ^ (1 / 4 : ℝ) * (Real.log X ^ B) ^ (-2 : ℤ) ≤ (p1 : ℝ) ∧
                      p1 ≤ p2 ∧ n = p1 * p2 then χ n else 0)).re *
                (∫ t in windowY X ε / 4..windowY X ε,
                  (if t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + u then (1 : ℝ) else 0) *
                  (if t < (n : ℝ) ^ 2 ∧ (n : ℝ) ^ 2 ≤ t + u then (1 : ℝ) else 0)))
            ≤ C * ((q : ℝ) * (H / Real.log X ^ B)) ^ 2 * (Real.log X ^ B) ^ (-4 : ℤ) := by
  sorry

/-- Assembly of the nonprincipal semiprime correction from its diagonal and
off-diagonal fixed-increment estimates through the relative-window transfer. -/
theorem leaf_a22_p2_corr_nonprincipal_split :
    ∀ B : ℝ, 0 < B → ∀ ε : ℝ, 0 < ε → ε ≤ 7 / 18 →
      ∃ C X0 : ℝ, 0 < C ∧ ∀ X H : ℝ, X0 ≤ X →
        X ^ (7 / 18 + ε) * (Real.log X ^ B) ^ (-4 : ℤ) ≤ H →
        H ≤ windowY X ε * (Real.log X ^ B) ^ (-4 : ℤ) →
        ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ Real.log X ^ B →
        ∀ χ : DirichletCharacter ℂ q, χ ≠ 1 → ∀ δ : ℝ,
          0 < δ → δ ≤ (q : ℝ) * (H / Real.log X ^ B) / windowY X ε →
          (∫ t in windowY X ε / 4..windowY X ε,
            ‖p2SqDefect χ (windowY X ε) (Real.log X ^ B) δ t‖ ^ 2) ≤
            C * ((q : ℝ) * (H / Real.log X ^ B)) ^ 2 * (Real.log X ^ B) ^ (-4 : ℤ) := by
  intro B hB ε hε hε'
  obtain ⟨Cd, Xd, hCd, hd⟩ := leaf_a22_p2_corr_nonprincipal_diagonal B hB ε hε hε'
  obtain ⟨Co, Xo, hCo, ho⟩ := leaf_a22_p2_corr_nonprincipal_offdiagonal B hB ε hε hε'
  refine ⟨8 * (Cd + Co), max (max Xd Xo) 1, by positivity, ?_⟩
  intro X H hX hHl hHu q hq hqP χ hχ δ hδ hδu
  have hxd : Xd ≤ X := (le_max_left _ _).trans ((le_max_left _ _).trans hX)
  have hxo : Xo ≤ X := (le_max_right _ _).trans ((le_max_left _ _).trans hX)
  have hXone : 1 ≤ X := (le_max_right _ _).trans hX
  have hXpos : 0 < X := by linarith
  have hY0 : 0 < windowY X ε := Real.rpow_pos_of_pos hXpos _
  let Y := windowY X ε
  let P := Real.log X ^ B
  let c : ℕ → ℂ := fun m =>
    if ∃ p1 p2 : ℕ, p1.Prime ∧ p2.Prime ∧
        Y ^ (1 / 4 : ℝ) * P ^ (-2 : ℤ) ≤ (p1 : ℝ) ∧ p1 ≤ p2 ∧ m = p1 * p2
      then χ m else 0
  let K := ((q : ℝ) * (H / P)) ^ 2 * P ^ (-4 : ℤ)
  have hfixed : ∀ u ∈ Set.Icc (δ * Y) (3 * (δ * Y)),
      LeanLab.KumchevLiu2007.BlockSplit628.additiveSquareEnergy Y u c ≤ (Cd + Co) * K := by
    intro u hu
    have hdiag := hd X H hxd hHl hHu q hq hqP χ hχ δ hδ hδu u hu.1 hu.2
    have hoff := ho X H hxo hHl hHu q hq hqP χ hχ δ hδ hδu u hu.1 hu.2
    calc LeanLab.KumchevLiu2007.BlockSplit628.additiveSquareEnergy Y u c
        = (∑ m ∈ squareWindow Y, ‖c m‖ ^ 2 *
            (∫ t in Y / 4..Y,
              if t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + u then (1 : ℝ) else 0)) +
          ∑ m ∈ squareWindow Y,
            ∑ n ∈ (squareWindow Y).filter (fun n : ℕ => n ≠ m),
              (c m * (starRingEnd ℂ) (c n)).re *
              (∫ t in Y / 4..Y,
                (if t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + u then (1 : ℝ) else 0) *
                (if t < (n : ℝ) ^ 2 ∧ (n : ℝ) ^ 2 ≤ t + u then (1 : ℝ) else 0)) := by
          unfold LeanLab.KumchevLiu2007.BlockSplit628.additiveSquareEnergy
          exact square_energy_diag_offdiag_kl (squareWindow Y) c u (Y / 4) Y
      _ ≤ Cd * K + Co * K := by
          have hdK := hdiag
          have hoK := hoff
          simp only [K, Y, P, c, mul_assoc] at hdK hoK ⊢
          exact add_le_add hdK hoK
      _ = (Cd + Co) * K := by ring
  have hrel := LeanLab.KumchevLiu2007.BlockSplit628.relativeSquareEnergy_le_additive
    hY0 hδ c hfixed
  have hint : (∫ t in windowY X ε / 4..windowY X ε,
      ‖p2SqDefect χ (windowY X ε) (Real.log X ^ B) δ t‖ ^ 2)
      = LeanLab.KumchevLiu2007.BlockSplit628.relativeSquareEnergy Y δ c := by
    unfold LeanLab.KumchevLiu2007.BlockSplit628.relativeSquareEnergy
    apply intervalIntegral.integral_congr
    intro t ht
    have hsum : p2SqDefect χ Y P δ t =
        ∑ m ∈ (squareWindow Y).filter
          (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + δ * t), c m := by
      unfold p2SqDefect
      simp only [if_neg hχ, sub_zero]
      dsimp only [c]
    change ‖p2SqDefect χ Y P δ t‖ ^ 2 =
      ‖∑ m ∈ (squareWindow Y).filter
        (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + δ * t), c m‖ ^ 2
    rw [hsum]
  calc (∫ t in windowY X ε / 4..windowY X ε,
        ‖p2SqDefect χ (windowY X ε) (Real.log X ^ B) δ t‖ ^ 2)
      = LeanLab.KumchevLiu2007.BlockSplit628.relativeSquareEnergy Y δ c := hint
    _ ≤ 8 * ((Cd + Co) * K) := hrel
    _ = (8 * (Cd + Co)) *
          ((q : ℝ) * (H / Real.log X ^ B)) ^ 2 * (Real.log X ^ B) ^ (-4 : ℤ) := by
        simp only [K, P]
        ring

end LeanLab.KumchevLiu2007.F2981.S3RoughCorr

#print axioms LeanLab.KumchevLiu2007.F2981.S3RoughCorr.leaf_a22_p2_corr_nonprincipal_split
