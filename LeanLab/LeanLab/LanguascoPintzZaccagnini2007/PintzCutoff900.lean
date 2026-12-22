import LeanLab.LanguascoPintzZaccagnini2007.PintzSharp758
import LeanLab.LanguascoPintzZaccagnini2007.PintzGammaVertical900

/-!
Pintz, arXiv 1804.05561 version 1, pages 32 and 36 to 37.
The cost of cutting the height in the Gamma sum.
AI wrote the Lean code. Goldbach is open.
-/

namespace LeanLab.LPZ2007

open Finset
open scoped Classical

/-- Pintz displays 10.25 to 10.27. In the native coefficient and sign convention, the
cost of dropping pairs above the height cutoff is controlled by the square of the
sum of the individual zero weights. The proof follows GammaHeight839. -/
theorem pintz_height_cutoff_weighted900 :
    ∃ C : ℝ, 0 < C ∧
      ∀ (K : ℕ) (z : Fin (K + 1) → Σ r : ℕ, DirichletCharacter ℂ r × ℂ)
        (P T : ℝ) (n : ℕ),
        (∀ i, 1 / 2 ≤ (z i).2.2.re ∧ (z i).2.2.re ≤ 1) →
        (∀ i j, ‖pintzSgCut1129 P (z i) (z j) n‖ ≤ Sing n) →
        1 ≤ n → 0 < T →
        let F i j := pintzSgCut1129 P (z i) (z j) n * elazSign1762 i * elazSign1762 j *
          gammaPair481 (z i).2.2 (z j).2.2 n
        ‖(∑ i, ∑ j, F i j) -
          ∑ i, ∑ j, if max |(z i).2.2.im| |(z j).2.2.im| ≤ T then F i j else 0‖ ≤
          Sing n * (C * n / Real.sqrt T) * (∑ i, (n : ℝ) ^ ((z i).2.2.re - 1)) ^ 2 := by
  obtain ⟨C, hC, hΓ⟩ := pintz_gamma_pair_height_decay900
  refine ⟨C, hC, ?_⟩
  intro K z P T n hρ hS hn hT F
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  let ρ (i : Fin (K + 1)) := (z i).2.2
  let A := Sing n
  let S i j := pintzSgCut1129 P (z i) (z j) n
  have hA : 0 ≤ A := (norm_nonneg (S 0 0)).trans (hS 0 0)
  let w (i : Fin (K + 1)) : ℝ := (n : ℝ) ^ ((ρ i).re - 1)
  have hw (i : Fin (K + 1)) : 0 ≤ w i := Real.rpow_nonneg hnpos.le _
  have hAw (i : Fin (K + 1)) : ‖elazSign1762 i‖ = 1 := by unfold elazSign1762; split_ifs <;> simp
  let D i j := F i j - (if max |(ρ i).im| |(ρ j).im| ≤ T then F i j else 0)
  have hD (i j : Fin (K + 1)) : ‖D i j‖ ≤ (A * (C * n / Real.sqrt T)) * (w i * w j) := by
    dsimp only [D]
    split_ifs with h
    · rw [sub_self, norm_zero]
      positivity
    · rw [sub_zero]
      let G := Complex.Gamma (ρ i) * Complex.Gamma (ρ j) / Complex.Gamma (ρ i + ρ j)
      have hheight : Real.sqrt T ≤ Real.sqrt (1 + max |(ρ i).im| |(ρ j).im|) :=
        Real.sqrt_le_sqrt ((le_of_not_ge h).trans (le_add_of_nonneg_left zero_le_one))
      have hG : ‖G‖ ≤ C / Real.sqrt T := by
        apply (le_div_iff₀ (Real.sqrt_pos_of_pos hT)).mpr
        exact (mul_le_mul_of_nonneg_left hheight (norm_nonneg G)).trans
          (hΓ _ _ (hρ i).1 (hρ i).2 (hρ j).1 (hρ j).2)
      have hnw : (n : ℝ) ^ (ρ i + ρ j - 1).re = n * (w i * w j) := by
        calc
          _ = (n : ℝ) ^ (1 + (((ρ i).re - 1) + ((ρ j).re - 1))) := by
            congr 1
            simp only [Complex.add_re, Complex.sub_re, Complex.one_re]
            ring
          _ = (n : ℝ) ^ (1 : ℝ) * (w i * w j) := by
            rw [Real.rpow_add hnpos, Real.rpow_add hnpos]
          _ = _ := by rw [Real.rpow_one]
      change ‖S i j * elazSign1762 i * elazSign1762 j * (G * (n : ℂ) ^ (ρ i + ρ j - 1))‖ ≤ _
      rw [norm_mul, norm_mul, norm_mul, hAw, hAw, mul_one, mul_one, norm_mul,
        Complex.norm_natCast_cpow_of_pos hn, hnw]
      calc
        _ ≤ A * (C / Real.sqrt T * (n * (w i * w j))) := by
          gcongr
          exact hS i j
        _ = _ := by ring
  simp only [← sum_sub_distrib]
  change ‖∑ i, ∑ j, D i j‖ ≤ _ * (∑ i, w i) ^ 2
  calc
    _ ≤ ∑ i, ∑ j, ‖D i j‖ := (norm_sum_le ..).trans (sum_le_sum fun i _ => norm_sum_le ..)
    _ ≤ ∑ i, ∑ j, (A * (C * n / Real.sqrt T)) * (w i * w j) :=
      sum_le_sum fun i _ => sum_le_sum fun j _ => hD i j
    _ = ∑ i, ((A * (C * n / Real.sqrt T)) * w i) * (∑ j, w j) := by
      apply sum_congr rfl
      intro i _
      rw [mul_sum]
      exact sum_congr rfl (fun j _ => by ring)
    _ = _ := by rw [← sum_mul, ← mul_sum]; ring

/-- Pintz page 37, display 10.27. Reindex the height-filtered family while preserving
the pole, the multiplicity bound and the sum at every target. -/
theorem pintz_reindex_height_cutoff900 {X K : ℕ} {H T₁ T P : ℝ}
    (z : Fin (K + 1) → Σ r : ℕ, DirichletCharacter ℂ r × ℂ)
    (hzero : z 0 = ⟨1, 1, 1⟩) (hT : 0 ≤ T)
    (hbox : ∀ i, i ≠ 0 → z i ∈ zeroBox481 X H T₁ P)
    (hmult : ∀ w, (univ.filter (fun i => i ≠ 0 ∧ z i = w)).card ≤
      analyticOrderNatAt (Lfun481 w.2.1) w.2.2) :
    ∃ (L : ℕ) (w : Fin (L + 1) → Σ r : ℕ, DirichletCharacter ℂ r × ℂ),
      w 0 = ⟨1, 1, 1⟩ ∧ (∀ i, i ≠ 0 → w i ∈ zeroBox481 X H T P) ∧
      (∀ u, (univ.filter (fun i => i ≠ 0 ∧ w i = u)).card ≤
        analyticOrderNatAt (Lfun481 u.2.1) u.2.2) ∧
      ∀ n : ℕ,
        (∑ i, ∑ j, pintzSgCut1129 P (w i) (w j) n * elazSign1762 i * elazSign1762 j *
          gammaPair481 (w i).2.2 (w j).2.2 n) =
        ∑ i, ∑ j, if max |(z i).2.2.im| |(z j).2.2.im| ≤ T then
          pintzSgCut1129 P (z i) (z j) n * elazSign1762 i * elazSign1762 j *
            gammaPair481 (z i).2.2 (z j).2.2 n else 0 := by
  let s : Finset (Fin (K + 1)) := univ.filter fun i => |(z i).2.2.im| ≤ T
  have h0 : (0 : Fin (K + 1)) ∈ s := by
    apply mem_filter.mpr
    refine ⟨mem_univ _, ?_⟩
    rw [hzero]
    simpa only [Complex.one_im, abs_zero] using hT
  let L := s.card - 1
  have hcard : s.card = L + 1 := by
    have hpos := card_pos.mpr ⟨0, h0⟩
    dsimp [L]
    omega
  let emb := s.orderEmbOfFin hcard
  have hmem (i : Fin (L + 1)) : emb i ∈ s := s.orderEmbOfFin_mem hcard i
  have he0 : emb 0 = 0 := by
    change s.orderEmbOfFin hcard 0 = 0
    rw [show (0 : Fin (L + 1)) = ⟨0, Nat.succ_pos L⟩ from rfl,
      orderEmbOfFin_zero hcard (Nat.succ_pos L)]
    exact le_antisymm (s.min'_le 0 h0) (Fin.zero_le _)
  have hne0 (i : Fin (L + 1)) : emb i ≠ 0 ↔ i ≠ 0 := by
    rw [← he0]
    exact not_congr emb.injective.eq_iff
  refine ⟨L, z ∘ emb, by simpa only [Function.comp_apply, he0] using hzero, ?_, ?_, ?_⟩
  · intro i hi
    obtain ⟨hr, hP, hp, hz, hlo, hhi, -⟩ := hbox (emb i) ((hne0 i).2 hi)
    exact ⟨hr, hP, hp, hz, hlo, hhi, (mem_filter.mp (hmem i)).2⟩
  · intro u
    refine le_trans (card_le_card_of_injOn emb ?_ emb.injective.injOn) (hmult u)
    intro i hi
    obtain ⟨hi0, hiw⟩ := (mem_filter.mp hi).2
    exact mem_filter.mpr ⟨mem_univ _, (hne0 i).2 hi0, hiw⟩
  · intro n
    let F i j := pintzSgCut1129 P (z i) (z j) n * elazSign1762 i * elazSign1762 j *
      gammaPair481 (z i).2.2 (z j).2.2 n
    have hsign (i : Fin (L + 1)) : elazSign1762 (emb i) = elazSign1762 i := by
      by_cases hi : i = 0
      · simp [elazSign1762, hi, he0]
      · simp [elazSign1762, hi, (hne0 i).2 hi]
    have hsum (f : Fin (K + 1) → ℂ) : (∑ i, f (emb i)) = ∑ i ∈ s, f i := by
      calc
        _ = ∑ i ∈ univ.map emb.toEmbedding, f i := (sum_map ..).symm
        _ = _ := by rw [show univ.map emb.toEmbedding = s from s.map_orderEmbOfFin_univ hcard]
    calc
      _ = ∑ i, ∑ j, F (emb i) (emb j) := by simp only [F, Function.comp_apply, hsign]
      _ = ∑ i, ∑ j ∈ s, F (emb i) j := sum_congr rfl fun i _ => hsum (F (emb i))
      _ = ∑ i ∈ s, ∑ j ∈ s, F i j := hsum fun i => ∑ j ∈ s, F i j
      _ = _ := by
        simp only [s, sum_filter]
        refine sum_congr rfl fun i _ => ?_
        by_cases hi : |(z i).2.2.im| ≤ T
        · rw [ite_eq_left hi]
          apply sum_congr rfl
          intro j _
          simp [F, hi]
        · rw [ite_eq_right hi]
          symm
          apply sum_eq_zero
          intro j _
          simp [hi]

/-- The count from Pintz display 10.3 and the height decay in display 10.25
give the required exponential saving when the height is chosen after H. -/
theorem pintz_height_absorb_count900 {C M c H T : ℝ}
    (hC : 0 ≤ C) (hM : 0 ≤ M) (hH : 0 ≤ H)
    (hcount : M ≤ 1 + C * Real.exp (3 * H))
    (hT : Real.exp ((12 + 2 * c) * H) ≤ T) :
    M ^ 2 / Real.sqrt T ≤ (1 + C) ^ 2 * Real.exp (-c * H) := by
  have hTpos := (Real.exp_pos _).trans_le hT
  have hsquare : Real.exp ((6 + c) * H) ^ 2 ≤ T := by
    rw [pow_two, ← Real.exp_add, show (6 + c) * H + (6 + c) * H = (12 + 2 * c) * H by ring]
    exact hT
  have hroot : Real.exp ((6 + c) * H) ≤ Real.sqrt T := by
    nlinarith [Real.sq_sqrt hTpos.le, Real.sqrt_nonneg T, Real.exp_pos ((6 + c) * H)]
  have hcount' : M ≤ (1 + C) * Real.exp (3 * H) := by
    have hexp := Real.one_le_exp (show 0 ≤ 3 * H by positivity)
    linarith
  have hexp : Real.exp (3 * H) ^ 2 = Real.exp (-c * H) * Real.exp ((6 + c) * H) := by
    rw [pow_two, ← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  apply (div_le_iff₀ (Real.sqrt_pos.2 hTpos)).2
  calc
    M ^ 2 ≤ ((1 + C) * Real.exp (3 * H)) ^ 2 := pow_le_pow_left₀ hM hcount' 2
    _ = ((1 + C) ^ 2 * Real.exp (-c * H)) * Real.exp ((6 + c) * H) := by
      rw [mul_pow, hexp]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hroot (by positivity)

/-- Pintz displays 10.3 and 10.24 to 10.27. With the count bound and a height chosen
after H, cutting the full Gamma model gives an indexed family in the low box.
The incurred error is bounded by the exponential term at every positive even target. -/
theorem pintz_truncate_gamma_model900 :
    ∃ C : ℝ, 0 < C ∧
      ∀ (X K : ℕ) (H T₁ T P c D : ℝ)
        (z : Fin (K + 1) → Σ r : ℕ, DirichletCharacter ℂ r × ℂ),
        0 ≤ H → 0 ≤ D → 0 < Real.log X → 2 * H ≤ Real.log X →
        (K : ℝ) + 1 ≤ 1 + D * Real.exp (3 * H) →
        Real.exp ((12 + 2 * c) * H) ≤ T →
        z 0 = ⟨1, 1, 1⟩ →
        (∀ i, i ≠ 0 → z i ∈ zeroBox481 X H T₁ P) →
        (∀ w, (univ.filter (fun i => i ≠ 0 ∧ z i = w)).card ≤
          analyticOrderNatAt (Lfun481 w.2.1) w.2.2) →
        ∃ (L : ℕ) (w : Fin (L + 1) → Σ r : ℕ, DirichletCharacter ℂ r × ℂ),
          w 0 = ⟨1, 1, 1⟩ ∧ (∀ i, i ≠ 0 → w i ∈ zeroBox481 X H T P) ∧
          (∀ u, (univ.filter (fun i => i ≠ 0 ∧ w i = u)).card ≤
            analyticOrderNatAt (Lfun481 u.2.1) u.2.2) ∧
          ∀ n : ℕ, 1 ≤ n → Even n →
            ‖(∑ i, ∑ j, pintzSgCut1129 P (z i) (z j) n * elazSign1762 i * elazSign1762 j *
                gammaPair481 (z i).2.2 (z j).2.2 n) -
              ∑ i, ∑ j, pintzSgCut1129 P (w i) (w j) n * elazSign1762 i * elazSign1762 j *
                gammaPair481 (w i).2.2 (w j).2.2 n‖ ≤
              C * (1 + D) ^ 2 * Sing n * n * Real.exp (-c * H) := by
  obtain ⟨C, hC, hcut⟩ := pintz_height_cutoff_weighted900
  refine ⟨C, hC, ?_⟩
  intro X K H T₁ T P c D z hH hD hlog hHlog hcount hT hz hbox hmult
  have hTpos := (Real.exp_pos _).trans_le hT
  obtain ⟨L, w, hw, hwbox, hwmult, hsum⟩ :=
    pintz_reindex_height_cutoff900 z hz hTpos.le hbox hmult
  refine ⟨L, w, hw, hwbox, hwmult, ?_⟩
  intro n hn hev
  have hstrip (i : Fin (K + 1)) : 1 / 2 ≤ (z i).2.2.re ∧ (z i).2.2.re ≤ 1 := by
    by_cases hi : i = 0
    · rw [hi, hz]
      norm_num
    · have hHdiv : H / Real.log X ≤ 1 / 2 := (div_le_iff₀ hlog).2 (by linarith)
      exact ⟨(show 1 / 2 ≤ 1 - H / Real.log X by linarith).trans (hbox i hi).2.2.2.2.1,
        (hbox i hi).2.2.2.2.2.1.le⟩
  have hprim (i : Fin (K + 1)) : 1 ≤ (z i).1 ∧ (z i).2.1.IsPrimitive := by
    by_cases hi : i = 0
    · rw [hi, hz]
      exact ⟨le_rfl, DirichletCharacter.isPrimitive_one_level_one⟩
    · exact ⟨(hbox i hi).1, (hbox i hi).2.2.1⟩
  have hA (i j : Fin (K + 1)) : ‖pintzSgCut1129 P (z i) (z j) n‖ ≤ Sing n := by
    unfold pintzSgCut1129
    split_ifs
    · exact pintz_sing_bound758 _ _ _ _ (hprim i).1 (hprim j).1 (hprim i).2 (hprim j).2 n hev hn
    · rw [norm_zero]
      exact Sing_nonneg131 n
  let W := ∑ i, (n : ℝ) ^ ((z i).2.2.re - 1)
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hW : W ≤ (K : ℝ) + 1 := by
    calc
      _ ≤ ∑ _i : Fin (K + 1), (1 : ℝ) :=
        sum_le_sum fun i _ => Real.rpow_le_one_of_one_le_of_nonpos hnR (sub_nonpos.mpr (hstrip i).2)
      _ = _ := by simp
  have hW0 : 0 ≤ W := sum_nonneg fun i _ => Real.rpow_nonneg (Nat.cast_nonneg n) _
  have habsorb := pintz_height_absorb_count900 (c := c) hD hW0 hH (hW.trans hcount) hT
  rw [hsum n]
  refine (hcut K z P T n hstrip hA hn hTpos).trans ?_
  change Sing n * (C * n / Real.sqrt T) * W ^ 2 ≤ _
  calc
    _ = (C * Sing n * n) * (W ^ 2 / Real.sqrt T) := by ring
    _ ≤ (C * Sing n * n) * ((1 + D) ^ 2 * Real.exp (-c * H)) := by
      exact mul_le_mul_of_nonneg_left habsorb
        (mul_nonneg (mul_nonneg hC.le (Sing_nonneg131 n)) (Nat.cast_nonneg n))
    _ = _ := by ring

#print axioms pintz_height_cutoff_weighted900
#print axioms pintz_reindex_height_cutoff900
#print axioms pintz_height_absorb_count900
#print axioms pintz_truncate_gamma_model900

end LeanLab.LPZ2007
