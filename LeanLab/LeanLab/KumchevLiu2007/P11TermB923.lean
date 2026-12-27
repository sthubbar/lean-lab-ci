/-
Kumchev and Liu, P0088 pages 5 and 6, A2.2 and display 20.
The written character-energy argument supplies the longer lengths.
The modulus-one obstruction uses the corrected square coefficient.
AI wrote the Lean code. Binary Goldbach is open.
-/
import LeanLab.KumchevLiu2007.ShorterResidueRoughCharacter889
import LeanLab.KumchevLiu2007.SPLIT_block_square_relative_model

namespace LeanLab.KumchevLiu2007.Task923

open Filter MeasureTheory Task556a Task556d BlockSplit628
open scoped BigOperators Topology

open private fourier_shift_memLp_top primeSum_memLp_top majorArcs_antitone
  from LeanLab.KumchevLiu2007.BlockMajorModels628

/-- Page 5 hypothesis A2.2. At modulus one the corrected coefficient gives
the same relative energy as the original defect. -/
theorem principal_relativeSquareEnergy_eq (Y P δ : ℝ) :
    relativeSquareEnergy Y δ
      (squareCharacterCoefficient (1 : DirichletCharacter ℂ 1)
        (roughWeight (Y ^ (1 / 4 : ℝ) * P ^ (-2 : ℤ)))
        (fun m => (f2Weight (Y ^ (1 / 4 : ℝ) * P ^ (-2 : ℤ)) (m : ℝ) : ℂ))) =
      ∫ t in Y / 4..Y, ‖roughCharacterDefect (1 : DirichletCharacter ℂ 1) Y P δ t‖ ^ 2 := by
  unfold relativeSquareEnergy
  apply intervalIntegral.integral_congr
  intro t _
  apply congrArg (fun z : ℂ => ‖z‖ ^ 2)
  unfold roughCharacterDefect
  refine Finset.sum_congr rfl fun m _ => ?_
  have hm : (1 : DirichletCharacter ℂ 1) m = 1 :=
    MulChar.one_apply ((ZMod.isUnit_iff_coprime m 1).mpr (Nat.coprime_one_right m))
  simp [squareCharacterCoefficient, hm]

/-- Page 5 hypothesis A2.2. In the shorter residue the modulus-one
energy for the corrected coefficient exceeds the proposed extension
of the character bound along an explicit sequence. -/
theorem principal_short_relativeSquareEnergy_exceeds (A B C : ℝ)
    (hB : 1 ≤ B) (hC : 0 < C) :
    ∀ᶠ N : ℕ in atTop,
      let H : ℝ := ((2 * N : ℕ) : ℝ)
      let X := (2 * H) ^ 2
      let Y := windowY X (5 / 6)
      let P := Real.log X ^ B
      let δ := H / P / Y
      X ^ (1 - (5 / 6 : ℝ)) < H ∧ H ≤ X ∧ H ≤ Y ∧
        H < X ^ (7 / 18 + 5 / 6 : ℝ) ∧
        H < X ^ (7 / 18 + 5 / 6 : ℝ) * (Real.log X ^ (B + A)) ^ (-4 : ℤ) ∧
        (∀ η : ℝ, 0 < η → H < Y ^ (2 / 3 + η)) ∧
        0 < δ ∧ C * (H / P) ^ 2 * P ^ (-4 : ℤ) <
          relativeSquareEnergy Y δ
            (squareCharacterCoefficient (1 : DirichletCharacter ℂ 1)
              (roughWeight (Y ^ (1 / 4 : ℝ) * P ^ (-2 : ℤ)))
              (fun m => (f2Weight (Y ^ (1 / 4 : ℝ) * P ^ (-2 : ℤ)) (m : ℝ) : ℂ))) := by
  simpa only [principal_relativeSquareEnergy_eq] using
    Task889.shorter_residue_principal_rough_energy_obstruction A B C hB hC

/-- Pages 4 and 5, displays 15 and 18. The two square models agree on the
narrower major arcs whenever the broader arcs are disjoint. -/
theorem S2star_eq_on_nested_major {Y H K P α : ℝ} (hP1 : 1 ≤ P)
    (hH : 2 * P ^ (2 : ℕ) < H) (hHK : H ≤ K)
    (hα : α ∈ Set.Ioc (0 : ℝ) 1 ∩ majorArcs K P) :
    S2star Y H P α = S2star Y K P α := by
  have hP : 0 < P := by linarith
  have hH0 : 0 < H := (by positivity : 0 < 2 * P ^ (2 : ℕ)).trans hH
  have hK0 : 0 < K := hH0.trans_le hHK
  have hδ : (K / P)⁻¹ ≤ (H / P)⁻¹ :=
    inv_anti₀ (div_pos hH0 hP) (div_le_div_of_nonneg_right hHK hP.le)
  have hhalf : P * (H / P)⁻¹ < 1 / 2 := by
    rw [inv_div, mul_div_assoc', div_lt_iff₀ hH0]
    nlinarith only [hH]
  have hhalf' : P * (K / P)⁻¹ < 1 / 2 :=
    (mul_le_mul_of_nonneg_left hδ hP.le).trans_lt hhalf
  have hR1 : (K / P)⁻¹ < 1 := by
    have hR0 : 0 ≤ (K / P)⁻¹ := inv_nonneg.mpr (div_nonneg hK0.le hP.le)
    nlinarith [mul_nonneg (sub_nonneg.mpr hP1) hR0]
  have hs : P * ((K / P)⁻¹ + (H / P)⁻¹) < 1 := by rw [mul_add]; linarith
  have hs' : P * ((K / P)⁻¹ + (K / P)⁻¹) < 1 := by rw [mul_add]; linarith
  rw [BlockSplit628.Ioc_inter_majorArcs_eq hP1 hR1] at hα
  simp only [Set.mem_iUnion, exists_prop] at hα
  obtain ⟨v, hv, -, harc⟩ := hα
  rw [BlockSplit628.S2star_on_arc hv hδ hs harc, BlockSplit628.S2star_on_arc hv le_rfl hs' harc]

/-- Page 6 display 20 and page 7 display 28. Shortening the length adds only
the defect integral on the part outside the narrower major arcs. -/
theorem termB_sub_eq_added_band {X Y H K P : ℝ} (hP1 : 1 ≤ P)
    (hH : 2 * P ^ (2 : ℕ) < H) (hHK : H ≤ K) (n : ℕ) :
    termB X Y H P n - termB X Y K P n =
      ∫ α in Set.Ioc (0 : ℝ) 1 ∩ (majorArcs H P \ majorArcs K P),
        fourier (-(n : ℤ)) (α : AddCircle (1 : ℝ)) *
          (primeSum X Y α * (roughSum Y P α - S2star Y H P α)) := by
  let e : ℝ → ℂ := fun α => fourier (-(n : ℤ)) (α : AddCircle (1 : ℝ))
  let f : ℝ → ℂ := fun α => e α * (primeSum X Y α * (roughSum Y P α - S2star Y H P α))
  let I := Set.Ioc (0 : ℝ) 1
  let M := I ∩ majorArcs H P
  let U := I ∩ majorArcs K P
  have hP : 0 < P := by linarith
  have hH0 : 0 < H := (by positivity : 0 < 2 * P ^ (2 : ℕ)).trans hH
  have hsub := majorArcs_antitone hH0 hP hHK
  have he : MemLp e ⊤ volume := by
    simpa only [sub_zero] using fourier_shift_memLp_top (-(n : ℤ)) 0
  have hf : MemLp f ⊤ volume := he.mul (r := ⊤)
    ((primeSum_memLp_top X Y).mul (r := ⊤)
      ((BlockSplit628.roughSum_memLp_top Y P).sub (BlockSplit628.S2star_memLp_top Y H P)))
  have hint : IntegrableOn f I :=
    MemLp.integrable (by simp) (hf.mono_measure Measure.restrict_le_self)
  have hsplit := integral_inter_add_sdiff (measurableSet_majorArcs K P)
    (hint.mono_set (show M ⊆ I from Set.inter_subset_left))
  have hinter : M ∩ majorArcs K P = U := by
    ext α
    have hα := @hsub α
    simp only [M, U, Set.mem_inter_iff]
    tauto
  have hdiff : M \ majorArcs K P = I ∩ (majorArcs H P \ majorArcs K P) := by
    ext α
    simp only [M, Set.mem_inter_iff, Set.mem_sdiff]
    tauto
  rw [hinter, hdiff] at hsplit
  have hmodel : (∫ α in U, f α) = termB X Y K P n := by
    unfold termB
    apply setIntegral_congr_fun (measurableSet_Ioc.inter (measurableSet_majorArcs _ _))
    intro α hα
    simp only [f, e]
    rw [S2star_eq_on_nested_major hP1 hH hHK hα]
  rw [hmodel] at hsplit
  change termB X Y H P n - termB X Y K P n =
    ∫ α in I ∩ (majorArcs H P \ majorArcs K P), f α
  change _ + _ = termB X Y H P n at hsplit
  rw [← hsplit]
  ring

/-- The residue length cap with theta margin one twelfth is eventually at
most the height of the window divided by the fourth power of the cutoff. -/
private theorem reference_length_cap (B ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ X : ℝ in Filter.atTop,
      windowY X ε ^ (3 / 4 : ℝ) ≤ windowY X ε * (Real.log X ^ B) ^ (-4 : ℤ) := by
  filter_upwards [Filter.eventually_gt_atTop (1 : ℝ),
    Eq33RouteF.log_rpow_le_eventually (4 * B) ((7 / 12 + ε / 2) * (1 / 4)) 1
      (by positivity) one_pos] with X hX hpow
  let Y := windowY X ε
  let P := Real.log X ^ B
  have hX0 := zero_lt_one.trans hX
  have hY : 0 < Y := Real.rpow_pos_of_pos hX0 _
  have hL := Real.log_pos hX
  have hP : 0 < P := Real.rpow_pos_of_pos hL _
  have hP4 : P ^ 4 ≤ Y ^ (1 / 4 : ℝ) := by
    have he : P ^ 4 = Real.log X ^ (4 * B) := by
      dsimp only [P]
      rw [← Real.rpow_mul_natCast hL.le, mul_comm]
      norm_num
    rw [he]
    change Real.log X ^ (4 * B) ≤ (X ^ (7 / 12 + ε / 2)) ^ (1 / 4 : ℝ)
    rw [← Real.rpow_mul hX0.le]
    simpa only [one_mul] using hpow
  change Y ^ (3 / 4 : ℝ) ≤ Y * P ^ (-4 : ℤ)
  rw [zpow_neg, zpow_ofNat, ← div_eq_mul_inv, le_div_iff₀ (pow_pos hP 4)]
  calc
    _ ≤ Y ^ (3 / 4 : ℝ) * Y ^ (1 / 4 : ℝ) :=
      mul_le_mul_of_nonneg_left hP4 (Real.rpow_nonneg hY.le _)
    _ = Y := by rw [← Real.rpow_add hY, show (3 / 4 + 1 / 4 : ℝ) = 1 by norm_num, Real.rpow_one]

private theorem residue_pointwise_to_sum {X H Y L A B C : ℝ} (hX0 : 0 ≤ X) (hH1 : 1 ≤ H) (hY : 0 ≤ Y)
    (hL1 : 1 ≤ L) (hB : 6 * A ≤ B) (f : ℕ → ℂ)
    (hf : ∀ n, ‖f n‖ ≤ C * Real.sqrt Y * (L ^ B) ^ (-(1 / 4 : ℝ))) :
    (∑ n ∈ intervalNumbers X H, ‖f n‖ ^ 2) ≤ 2 * C ^ 2 * H * Y / L ^ (3 * A) := by
  have hLpos : 0 < L := by linarith
  have hLB : 0 ≤ L ^ B := Real.rpow_nonneg hLpos.le _
  have hR : ((L ^ B) ^ (-(1 / 4 : ℝ))) ^ 2 ≤ (L ^ (3 * A))⁻¹ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hLB, ← Real.rpow_mul hLpos.le,
      ← Real.rpow_neg hLpos.le]
    apply Real.rpow_le_rpow_of_exponent_le hL1
    push_cast
    linarith
  have hc : ((intervalNumbers X H).card : ℝ) ≤ 2 * H := by
    have hs : intervalNumbers X H = Finset.Ioc ⌊X⌋₊ ⌊X + H⌋₊ := by
      ext n
      simp only [intervalNumbers, Finset.mem_filter, Finset.mem_range, Finset.mem_Ioc]
      rw [Nat.lt_succ_iff, ← Nat.floor_lt hX0]
      tauto
    rw [hs]
    exact Task506aTask271a.interval_card_le hX0 hH1
  have hterm : ∀ n, ‖f n‖ ^ 2 ≤ C ^ 2 * Y * (L ^ (3 * A))⁻¹ := by
    intro n
    calc ‖f n‖ ^ 2 ≤ (C * Real.sqrt Y * (L ^ B) ^ (-(1 / 4 : ℝ))) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) (hf n) 2
      _ = C ^ 2 * Y * ((L ^ B) ^ (-(1 / 4 : ℝ))) ^ 2 := by
          rw [mul_pow, mul_pow, Real.sq_sqrt hY]
      _ ≤ C ^ 2 * Y * (L ^ (3 * A))⁻¹ := by gcongr
  calc (∑ n ∈ intervalNumbers X H, ‖f n‖ ^ 2)
      ≤ ∑ _n ∈ intervalNumbers X H, C ^ 2 * Y * (L ^ (3 * A))⁻¹ :=
        Finset.sum_le_sum (fun n _ => hterm n)
    _ = ((intervalNumbers X H).card : ℝ) * (C ^ 2 * Y * (L ^ (3 * A))⁻¹) := by simp
    _ ≤ 2 * H * (C ^ 2 * Y * (L ^ (3 * A))⁻¹) := by
        apply mul_le_mul_of_nonneg_right hc
        have : 0 ≤ (L ^ (3 * A))⁻¹ := inv_nonneg.mpr (Real.rpow_nonneg hLpos.le _)
        positivity
    _ = 2 * C ^ 2 * H * Y / L ^ (3 * A) := by ring

/-- Pages 6 and 16, displays 20, 24 and 53. CONDITIONAL on the supplied
pointwise estimate for the reference cutoff and the larger lengths, and
on the mean square of the added band at shorter lengths. The original
saving is preserved. -/
theorem residue_mean_square_of_length_split
    (F : ℝ → ℝ → ℝ → ℝ → ℕ → ℂ) (K : ℝ → ℝ)
    (A B ε η C : ℝ) (hB : 6 * A ≤ B) (hε : 0 < ε)
    (hεhi : ε ≤ 5 / 6) (hη : 0 < η) (hC : 0 < C)
    (hshort : ∀ᶠ X : ℝ in atTop, ∀ H : ℝ,
      X ^ (1 - ε) < H → H ≤ X → H ≤ windowY X ε →
      H < X ^ (7 / 18 + ε) →
      H < X ^ (7 / 18 + ε) * (Real.log X ^ (B + A)) ^ (-4 : ℤ) →
      H < windowY X ε ^ (2 / 3 + η) → H < K X →
      (∑ n ∈ intervalNumbers X H,
        ‖F X (windowY X ε) H (Real.log X ^ B) n -
          F X (windowY X ε) (K X) (Real.log X ^ B) n‖ ^ 2) ≤
        C * H * windowY X ε / Real.log X ^ (3 * A))
    (hlong : ∃ D : ℝ, 0 < D ∧ ∀ᶠ X : ℝ in atTop, ∀ H : ℝ,
      K X ≤ H → (H ≤ windowY X ε * (Real.log X ^ B) ^ (-4 : ℤ) ∨ H = K X) →
      ∀ n, ‖F X (windowY X ε) H (Real.log X ^ B) n‖ ≤
        D * Real.sqrt (windowY X ε) * (Real.log X ^ B) ^ (-(1 / 4 : ℝ))) :
    ∃ η' : ℝ, 0 < η' ∧
      ∃ E X0 : ℝ, 0 < E ∧ 2 ≤ X0 ∧ ∀ X H : ℝ,
        X0 ≤ X → X ^ (1 - ε) < H → H ≤ X → H ≤ windowY X ε →
        H < X ^ (7 / 18 + ε) →
        H < X ^ (7 / 18 + ε) * (Real.log X ^ (B + A)) ^ (-4 : ℤ) →
        H < windowY X ε ^ (2 / 3 + η') →
        (∑ n ∈ intervalNumbers X H,
          ‖F X (windowY X ε) H (Real.log X ^ B) n‖ ^ 2) ≤
          E * H * windowY X ε / Real.log X ^ (3 * A) := by
  obtain ⟨D, hD, hlong⟩ := hlong
  have hparams := (eventually_ge_atTop (3 : ℝ)).and (reference_length_cap B ε hε)
  obtain ⟨T, hT⟩ := eventually_atTop.mp (hparams.and (hshort.and hlong))
  let E := 2 * (C + 2 * D ^ 2)
  have hE : 0 < E := by dsimp [E]; positivity
  refine ⟨min η (1 / 12), lt_min hη (by norm_num), E, max T 3,
    hE, by linarith [le_max_right T (3 : ℝ)], ?_⟩
  intro X H hX hlo hHX hHY h718 hdiscount htheta
  obtain ⟨⟨hX3, hcap⟩, hs, hl⟩ := hT X ((le_max_left _ _).trans hX)
  have hX1 : 1 ≤ X := by linarith
  have hX0 : 0 < X := by linarith
  have hY : 0 ≤ windowY X ε := Real.rpow_nonneg hX0.le _
  have hYn : 1 ≤ windowY X ε := Real.one_le_rpow hX1 (by linarith)
  have htheta_le {η₁ η₂ : ℝ} (he : η₁ ≤ η₂) (hh : H < windowY X ε ^ (2 / 3 + η₁)) :
      H < windowY X ε ^ (2 / 3 + η₂) :=
    hh.trans_le (Real.rpow_le_rpow_of_exponent_le hYn (by linarith))
  have hL : 1 ≤ Real.log X := (Real.le_log_iff_exp_le hX0).2
    (Real.exp_one_lt_three.le.trans hX3)
  have hH : 1 ≤ H :=
    (Real.one_le_rpow hX1 (by linarith : 0 ≤ 1 - ε)).trans hlo.le
  have hscale (c d : ℝ) (hcd : c ≤ d) :
      c * H * windowY X ε / Real.log X ^ (3 * A) ≤
        d * H * windowY X ε / Real.log X ^ (3 * A) :=
    div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcd (by linarith)) hY)
      (Real.rpow_nonneg (by linarith) _)
  by_cases hc : H < K X
  · let f (n : ℕ) := F X (windowY X ε) H (Real.log X ^ B) n
    let g (n : ℕ) := F X (windowY X ε) (K X) (Real.log X ^ B) n
    have hg := residue_pointwise_to_sum hX0.le hH hY hL hB g
      (hl (K X) le_rfl (Or.inr rfl))
    have hs' := hs H hlo hHX hHY h718 hdiscount
      (htheta_le (min_le_left _ _) htheta) hc
    change (∑ n ∈ intervalNumbers X H, ‖f n‖ ^ 2) ≤ _
    calc
      _ ≤ ∑ n ∈ intervalNumbers X H, 2 * (‖f n - g n‖ ^ 2 + ‖g n‖ ^ 2) := by
        refine Finset.sum_le_sum fun n _ => ?_
        have hn : ‖f n‖ ≤ ‖f n - g n‖ + ‖g n‖ := by
          simpa only [sub_add_cancel] using norm_add_le (f n - g n) (g n)
        simpa only [mul_add] using
          (pow_le_pow_left₀ (norm_nonneg _) hn 2).trans (Eq33RouteF.sq_add_le _ _)
      _ = 2 * ((∑ n ∈ intervalNumbers X H, ‖f n - g n‖ ^ 2) +
          (∑ n ∈ intervalNumbers X H, ‖g n‖ ^ 2)) := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib]
      _ ≤ 2 * (C * H * windowY X ε / Real.log X ^ (3 * A) +
          2 * D ^ 2 * H * windowY X ε / Real.log X ^ (3 * A)) := by
        exact mul_le_mul_of_nonneg_left (add_le_add hs' hg) (by norm_num)
      _ = _ := by dsimp [E]; ring
  · have hh := (htheta_le (min_le_right η (1 / 12)) htheta).le.trans
      (by simpa only [show (2 / 3 + 1 / 12 : ℝ) = 3 / 4 by norm_num] using hcap)
    exact (residue_pointwise_to_sum hX0.le hH hY hL hB _
      (hl H (le_of_not_gt hc) (Or.inl hh))).trans (hscale _ _ (by
        dsimp [E]
        nlinarith [sq_nonneg D]))

/-- Page 4 displays 14 and 15. The logarithmic cutoff is at least one
and the shorter major arcs are eventually disjoint throughout the allowed range. -/
theorem residue_arcs_disjoint_eventually (B ε : ℝ) (hB : 0 ≤ B) (hε : ε ≤ 5 / 6) :
    ∀ᶠ X : ℝ in atTop,
      1 ≤ Real.log X ^ B ∧ 2 * (Real.log X ^ B) ^ (2 : ℕ) ≤ X ^ (1 - ε) := by
  filter_upwards [eventually_ge_atTop (3 : ℝ),
    Eq33RouteF.log_rpow_le_eventually (2 * B) (1 - ε) (1 / 2)
      (by linarith) (by norm_num)] with X hX hpow
  have hX0 : 0 < X := by linarith
  have hL : 1 ≤ Real.log X := (Real.le_log_iff_exp_le hX0).2
    (Real.exp_one_lt_three.le.trans hX)
  refine ⟨Real.one_le_rpow hL hB, ?_⟩
  have hP2 : (Real.log X ^ B) ^ (2 : ℕ) = Real.log X ^ (2 * B) := by
    rw [← Real.rpow_mul_natCast (by linarith : 0 ≤ Real.log X), mul_comm]
    norm_num
  rw [hP2]
  linarith only [hpow]

/-- Page 6 display 20. CONDITIONAL on the supplied added-band estimate
and the reference pointwise estimate from the P13 character-energy route. The target
type is exactly the sealed term B mean square. -/
theorem termB_residue_of_shorter
    (hshort : ∀ A : ℝ, 2 ≤ A →
      ∃ B0 : ℝ, 0 < B0 ∧ ∀ B : ℝ, B0 ≤ B → ∀ ε : ℝ,
        11 / 24 ≤ ε → ε ≤ 5 / 6 → ∃ η C : ℝ, 0 < η ∧ 0 < C ∧
          ∀ᶠ X : ℝ in atTop,
            let Y := windowY X ε
            let P := Real.log X ^ B
            let K := Y ^ (2 / 3 + min (η / 2) (1 / 24) : ℝ) * P ^ (-4 : ℤ)
            ∀ H : ℝ, X ^ (1 - ε) < H → H ≤ X → H ≤ Y →
              H < X ^ (7 / 18 + ε) →
              H < X ^ (7 / 18 + ε) * (Real.log X ^ (B + A)) ^ (-4 : ℤ) →
              H < Y ^ (2 / 3 + η) → H < K →
              (∑ n ∈ intervalNumbers X H,
                ‖∫ α in Set.Ioc (0 : ℝ) 1 ∩ (majorArcs H P \ majorArcs K P),
                  fourier (-(n : ℤ)) (α : AddCircle (1 : ℝ)) *
                    (primeSum X Y α * (roughSum Y P α - S2star Y H P α))‖ ^ 2) ≤
                C * H * Y / Real.log X ^ (3 * A))
    (href : ∀ B ε η : ℝ, 0 < B → 0 < ε → ε ≤ 5 / 6 → 0 < η →
      ∃ D : ℝ, 0 < D ∧ ∀ᶠ X : ℝ in atTop, ∀ H : ℝ,
        windowY X ε ^ (2 / 3 + η) * (Real.log X ^ B) ^ (-4 : ℤ) ≤ H →
        H ≤ windowY X ε * (Real.log X ^ B) ^ (-4 : ℤ) →
        ∀ n, ‖termB X (windowY X ε) H (Real.log X ^ B) n‖ ≤
          D * Real.sqrt (windowY X ε) * (Real.log X ^ B) ^ (-(1 / 4 : ℝ))) :
    ∀ A : ℝ, 2 ≤ A →
    ∃ B0 : ℝ, 0 < B0 ∧ ∀ B : ℝ, B0 ≤ B → ∀ ε : ℝ,
      11 / 24 ≤ ε → ε ≤ 5 / 6 → ∃ η : ℝ, 0 < η ∧
        ∃ C X0 : ℝ, 0 < C ∧ 2 ≤ X0 ∧ ∀ X H : ℝ,
          X0 ≤ X → X ^ (1 - ε) < H → H ≤ X → H ≤ windowY X ε →
          H < X ^ (7 / 18 + ε) → H < X ^ (7 / 18 + ε) * (Real.log X ^ (B + A)) ^ (-4 : ℤ) →
          H < windowY X ε ^ (2 / 3 + η) →
          (∑ n ∈ intervalNumbers X H,
            ‖termB X (windowY X ε) H (Real.log X ^ B) n‖ ^ 2) ≤
            C * H * windowY X ε / Real.log X ^ (3 * A) := by
  intro A hA
  obtain ⟨B0, hB0, hs⟩ := hshort A hA
  refine ⟨max (6 * A) B0, hB0.trans_le (le_max_right _ _), ?_⟩
  intro B hB ε hlo hhi
  have hBA := (le_max_left (6 * A) B0).trans hB
  have hBp : 0 < B := by linarith
  have hε : 0 < ε := by linarith
  obtain ⟨η, C, hη, hC, hshort⟩ := hs B ((le_max_right _ _).trans hB) ε hlo hhi
  let ηref : ℝ := min (η / 2) (1 / 24)
  have href_pos : 0 < ηref := lt_min (by linarith) (by norm_num)
  have href_le : ηref ≤ 1 / 24 := min_le_right _ _
  obtain ⟨D, hD, henergy⟩ := href B ε ηref hBp hε hhi href_pos
  refine residue_mean_square_of_length_split termB
    (fun X => windowY X ε ^ (2 / 3 + ηref) * (Real.log X ^ B) ^ (-4 : ℤ))
    A B ε η C hBA hε hhi hη hC ?_ ⟨D, hD, ?_⟩
  · filter_upwards [hshort, residue_arcs_disjoint_eventually B ε hBp.le hhi]
      with X hshort hgeom
    intro H hHlo hHX hHY h718 hdiscount htheta hHK
    have hband (n : ℕ) := termB_sub_eq_added_band (X := X) (Y := windowY X ε)
      hgeom.1 (hgeom.2.trans_lt hHlo) hHK.le n
    simpa only [hband] using hshort H hHlo hHX hHY h718 hdiscount htheta hHK
  · filter_upwards [eventually_ge_atTop (3 : ℝ), henergy] with X hX henergy
    intro H hlo' hcap n
    have hX0 : 0 < X := by linarith
    have hX1 : 1 ≤ X := by linarith
    have hY1 : 1 ≤ windowY X ε := Real.one_le_rpow hX1 (by linarith)
    have hhi' : H ≤ windowY X ε * (Real.log X ^ B) ^ (-4 : ℤ) := by
      rcases hcap with h | rfl
      · exact h
      · apply mul_le_mul_of_nonneg_right _ (by positivity)
        simpa only [Real.rpow_one] using
          Real.rpow_le_rpow_of_exponent_le hY1
            (by linarith : (2 / 3 + ηref : ℝ) ≤ 1)
    exact henergy H hlo' hhi' n

#print axioms principal_relativeSquareEnergy_eq
#print axioms principal_short_relativeSquareEnergy_exceeds
#print axioms S2star_eq_on_nested_major
#print axioms termB_sub_eq_added_band
#print axioms reference_length_cap
#print axioms residue_pointwise_to_sum
#print axioms residue_mean_square_of_length_split
#print axioms residue_arcs_disjoint_eventually
#print axioms termB_residue_of_shorter

end LeanLab.KumchevLiu2007.Task923
