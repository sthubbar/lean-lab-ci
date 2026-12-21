/-
Kumchev and Liu 2007, P0088 page 5 hypothesis A2.2 and pages 15 and 16.
The modulus-one square defect has a diagonal lower bound when the
short windows contain at most one square. AI wrote the Lean code.
Binary Goldbach is open.
-/
import LeanLab.KumchevLiu2007.Eq33RouteF
import LeanLab.KumchevLiu2007.SPLIT_eventually_shortest_block_fits
import LeanLab.KumchevLiu2007.SPLIT_low_H_dyadic_parameters
import LeanLab.KumchevLiu2007.SPLIT_block_inner_model_tail

namespace LeanLab.KumchevLiu2007.Task889

open Filter MeasureTheory Task556a
open scoped BigOperators

/-- A2.2 with modulus one. Disjoint intervals ending at even squares give a
lower bound for the mean square of the centered rough weight. -/
theorem principal_rough_character_energy_lower {Y P δ W : ℝ}
    (hY : 16 ≤ Y) (hδ : 0 ≤ δ) (hδY : δ * Y ≤ Real.sqrt Y)
    (hW : 0 ≤ W) (hWY : W ≤ δ * (Y / 4))
    (hz : 2 < Y ^ (1 / 4 : ℝ) * P ^ (-2 : ℤ))
    (hzsq : (Y ^ (1 / 4 : ℝ) * P ^ (-2 : ℤ)) ^ 2 ≤ Real.sqrt Y / 2)
    (s : Finset ℕ)
    (hs : ∀ m ∈ s, m ∈ squareWindow Y ∧ 2 ∣ m ∧ Y / 4 + W ≤ (m : ℝ) ^ 2) :
    (s.card : ℝ) * W / Real.log Y ^ 2 ≤
      ∫ t in Y / 4..Y, ‖roughCharacterDefect (1 : DirichletCharacter ℂ 1) Y P δ t‖ ^ 2 := by
  classical
  let J (m : ℕ) := Set.Ico ((m : ℝ) ^ 2 - W) ((m : ℝ) ^ 2)
  let f (t : ℝ) := ‖roughCharacterDefect (1 : DirichletCharacter ℂ 1) Y P δ t‖ ^ 2
  let c : ℝ := (1 / Real.log Y) ^ 2
  have hY0 : 0 ≤ Y := by linarith
  have hY4 : Y / 4 ≤ Y := by linarith
  have hlog : 0 < Real.log Y := Real.log_pos (by linarith)
  have hroot4 : 4 ≤ Real.sqrt Y := Real.le_sqrt_of_sq_le (by norm_num; exact hY)
  have hrootY : Real.sqrt Y ≤ Y := by
    nlinarith [Real.sq_sqrt hY0]
  have hWs : W ≤ Real.sqrt Y :=
    (hWY.trans (mul_le_mul_of_nonneg_left hY4 hδ)).trans hδY
  have hgap_of_lt {m n : ℕ} (hm : m ∈ squareWindow Y) (hmn : m < n) :
      Real.sqrt Y ≤ (n : ℝ) ^ 2 - (m : ℝ) ^ 2 := by
    have hm' := (Finset.mem_filter.mp hm).2.1
    have hd : (m : ℝ) + 1 ≤ n := by exact_mod_cast Nat.succ_le_of_lt hmn
    calc
      _ ≤ 2 * (m : ℝ) := by linarith
      _ ≤ ((n : ℝ) - m) * (2 * m) := by
        simpa only [one_mul] using
          (mul_le_mul_of_nonneg_right (show 1 ≤ (n : ℝ) - m by linarith) (by positivity : 0 ≤ 2 * (m : ℝ)))
      _ ≤ _ := BlockSplit628.sq_gap m n hmn.le
  have hgap_abs {m n : ℕ} (hm : m ∈ squareWindow Y) (hn : n ∈ squareWindow Y) (hne : m ≠ n) :
      Real.sqrt Y ≤ |(m : ℝ) ^ 2 - (n : ℝ) ^ 2| := by
    rcases lt_or_gt_of_ne hne with h | h
    · rw [abs_sub_comm]
      exact (hgap_of_lt hm h).trans (le_abs_self _)
    · exact (hgap_of_lt hn h).trans (le_abs_self _)
  have hJ_subset (m : ℕ) (hm : m ∈ s) : J m ⊆ Set.Ico (Y / 4) Y := by
    intro t ht
    have hm' := hs m hm
    have hmhi : (m : ℝ) < Real.sqrt Y := (Finset.mem_filter.mp hm'.1).2.2
    have hmY : (m : ℝ) ^ 2 ≤ Y := by
      rw [← Real.sq_sqrt hY0]
      exact pow_le_pow_left₀ (Nat.cast_nonneg _) hmhi.le 2
    exact ⟨le_trans (by linarith [hm'.2.2]) ht.1, ht.2.trans_le hmY⟩
  have hDisj : Set.Pairwise (↑s : Set ℕ) (fun m n => Disjoint (J m) (J n)) := by
    intro m hm n hn hne
    apply Set.Ico_disjoint_Ico.mpr
    change min ((m : ℝ) ^ 2) ((n : ℝ) ^ 2) ≤ max ((m : ℝ) ^ 2 - W) ((n : ℝ) ^ 2 - W)
    have hgap := hgap_abs (hs m hm).1 (hs n hn).1 hne
    by_cases h : (m : ℝ) ^ 2 ≤ (n : ℝ) ^ 2
    · rw [min_eq_left h, max_eq_right (sub_le_sub_right h _)]
      rw [abs_of_nonpos (sub_nonpos.mpr h)] at hgap
      linarith
    · have h' := le_of_not_ge h
      rw [min_eq_right h', max_eq_left (sub_le_sub_right h' _)]
      rw [abs_of_nonneg (sub_nonneg.mpr h')] at hgap
      linarith
  have hpoint (m : ℕ) (hm : m ∈ s) (t : ℝ) (ht : t ∈ J m) : c ≤ f t := by
    obtain ⟨hms, heven, _⟩ := hs m hm
    have ht' := hJ_subset m hm ht
    have hδtlo := mul_le_mul_of_nonneg_left ht'.1 hδ
    have hδthi := mul_le_mul_of_nonneg_left ht'.2.le hδ
    have hmt : t < (m : ℝ) ^ 2 := ht.2
    have hm_le : (m : ℝ) ^ 2 ≤ t + δ * t := by linarith [ht.1]
    have hsingle : (squareWindow Y).filter
        (fun k : ℕ => t < (k : ℝ) ^ 2 ∧ (k : ℝ) ^ 2 ≤ t + δ * t) = {m} := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_singleton]
      constructor
      · rintro ⟨hk, hkt, hkle⟩
        by_contra hne
        have hgap := hgap_abs hk hms hne
        have hlt : |(k : ℝ) ^ 2 - (m : ℝ) ^ 2| < Real.sqrt Y := by
          apply abs_lt.mpr
          constructor <;> linarith
        exact hgap.not_gt hlt
      · rintro rfl
        exact ⟨hms, ht.2, hm_le⟩
    have hχ : (1 : DirichletCharacter ℂ 1) (m : ZMod 1) = 1 :=
      MulChar.one_apply (isUnit_of_subsingleton _)
    have hr : roughWeight (Y ^ (1 / 4 : ℝ) * P ^ (-2 : ℤ)) m = 0 :=
      roughWeight_eq_zero_of_small_prime Nat.prime_two heven (by exact_mod_cast hz)
    have hml : Real.sqrt Y / 2 ≤ (m : ℝ) := (Finset.mem_filter.mp hms).2.1
    have hmh : (m : ℝ) < Real.sqrt Y := (Finset.mem_filter.mp hms).2.2
    have hmlog : 0 < Real.log (m : ℝ) := Real.log_pos (by linarith)
    have hmlogY : Real.log (m : ℝ) ≤ Real.log Y :=
      Real.log_le_log (by linarith) (hmh.le.trans hrootY)
    have hw := (one_div_le_one_div_of_le hmlog hmlogY).trans
      (Eq33RouteF.f2Weight_ge (lt_trans (by norm_num) hz) (hzsq.trans hml))
    change c ≤ ‖roughCharacterDefect (1 : DirichletCharacter ℂ 1) Y P δ t‖ ^ 2
    rw [roughCharacterDefect, hsingle, Finset.sum_singleton, hr, hχ]
    simpa [c, Complex.norm_real, Real.norm_eq_abs] using
      (pow_le_pow_left₀ (one_div_nonneg.mpr hlog.le) (hw.trans (le_abs_self _)) 2)
  have hInt : IntegrableOn f (Set.Icc (Y / 4) Y) volume :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hY4).mp
      (Eq33RouteF.defect_sq_intervalIntegrable (1 : DirichletCharacter ℂ 1) Y P δ _ _)
  have hLocal (m : ℕ) (hm : m ∈ s) : W * c ≤ ∫ t in J m, f t := by
    calc
      W * c = ∫ _t in J m, c := by
        dsimp only [J]
        rw [setIntegral_const, Real.volume_real_Ico,
          show (m : ℝ) ^ 2 - ((m : ℝ) ^ 2 - W) = W by ring, max_eq_left hW]
        rfl
      _ ≤ _ := setIntegral_mono_on (integrableOn_const (by dsimp [J]; exact measure_Ico_lt_top.ne))
        (hInt.mono_set ((hJ_subset m hm).trans Set.Ico_subset_Icc_self)) measurableSet_Ico (hpoint m hm)
  calc
    _ = ∑ _m ∈ s, W * c := by
      rw [Finset.sum_const, nsmul_eq_mul]
      dsimp [c]
      ring
    _ ≤ ∑ m ∈ s, ∫ t in J m, f t := Finset.sum_le_sum hLocal
    _ = ∫ t in ⋃ m ∈ s, J m, f t := by
      symm
      exact integral_biUnion_finset s (fun _ _ => measurableSet_Ico) hDisj
        (fun m hm => hInt.mono_set ((hJ_subset m hm).trans Set.Ico_subset_Icc_self))
    _ ≤ ∫ t in Set.Icc (Y / 4) Y, f t := by
      refine setIntegral_mono_set hInt (Filter.Eventually.of_forall fun t => sq_nonneg _) ?_
      exact Filter.Eventually.of_forall
        ((Set.iUnion₂_subset hJ_subset).trans Set.Ico_subset_Icc_self)
    _ = _ := by rw [intervalIntegral.integral_of_le hY4, integral_Icc_eq_integral_Ioc]

/-- The modulus-one A2.2 estimate does not extend to the shorter residue.
At epsilon five sixths the square windows are disjoint on this family. -/
theorem shorter_residue_principal_rough_energy_obstruction (A B C : ℝ)
    (hB : 1 ≤ B) (hC : 0 < C) :
    ∀ᶠ N : ℕ in Filter.atTop,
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
          ∫ t in Y / 4..Y, ‖roughCharacterDefect (1 : DirichletCharacter ℂ 1) Y P δ t‖ ^ 2 := by
  classical
  have hn : Tendsto (fun N : ℕ => 2 * N) atTop atTop :=
    tendsto_atTop_mono (fun N => by change N ≤ 2 * N; omega) tendsto_id
  have hx : Filter.Tendsto (fun N : ℕ => (2 * ((2 * N : ℕ) : ℝ)) ^ 2) Filter.atTop Filter.atTop :=
    ((tendsto_pow_atTop (by norm_num : (2 : ℕ) ≠ 0)).comp
      (Filter.tendsto_id.const_mul_atTop (by norm_num : (0 : ℝ) < 2))).comp
      (tendsto_natCast_atTop_atTop.comp hn)
  have hlogs : ∀ᶠ X : ℝ in Filter.atTop, 2 ≤ Real.log X ∧ 16 * C < Real.log X ^ (3 : ℕ) :=
    (Real.tendsto_log_atTop.eventually_ge_atTop 2).and
      (((tendsto_pow_atTop (by norm_num : (3 : ℕ) ≠ 0)).comp
        Real.tendsto_log_atTop).eventually_gt_atTop (16 * C))
  have hHfilter : Filter.Tendsto (fun N : ℕ => ((2 * N : ℕ) : ℝ)) Filter.atTop Filter.atTop :=
    tendsto_natCast_atTop_atTop.comp hn
  filter_upwards [hHfilter.eventually (Task768.low_H_dyadic_parameters (B := B) (by linarith)),
    hx.eventually hlogs, hx.eventually (logPower_lt_roughCutoff B (5 / 6) (by norm_num)),
    hx.eventually (Task768.eventually_shortest_block_fits (B + A) (5 / 6)),
    Filter.eventually_ge_atTop (2 : ℕ)] with N hwindow hlogs hcut hfit hN
  let H : ℝ := ((2 * N : ℕ) : ℝ)
  let X : ℝ := (2 * H) ^ 2
  let Y := windowY X (5 / 6)
  let L := Real.log X
  let P := L ^ B
  let δ := H / P / Y
  let W := H / P / 4
  change 2 ≤ L ∧ 16 * C < L ^ 3 at hlogs
  obtain ⟨hL, hLbig⟩ := hlogs
  obtain ⟨hYX, hlo, hHX, h718, _, _, _⟩ := hwindow
  have hNr : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hH : H = 2 * (N : ℝ) := by simp [H]
  have hHpos : 0 < H := by linarith
  change Y = X at hYX
  have hHY : H ≤ Y := hYX.symm ▸ hHX
  have hY16 : 16 ≤ Y := by rw [hYX]; dsimp [X]; nlinarith
  have hYpos : 0 < Y := by linarith
  have hXone : 1 < X := by linarith [hYX]
  have hshort : H < X ^ (7 / 18 + 5 / 6 : ℝ) * (Real.log X ^ (B + A)) ^ (-4 : ℤ) := by
    refine hHY.trans_lt (lt_of_not_ge fun hbad => ?_)
    have hw := hfit hbad
    have hpow := Real.rpow_lt_rpow_of_exponent_lt hXone (by norm_num : (1 : ℝ) < 7 / 18 + 5 / 6)
    change X ^ (7 / 18 + 5 / 6 : ℝ) ≤ Y at hw
    rw [hYX] at hw
    rw [Real.rpow_one] at hpow
    exact hpow.not_ge hw
  have hYroot : Real.sqrt Y = 2 * H := by
    rw [hYX]
    exact Real.sqrt_sq (by positivity)
  have hLP : L ≤ P := by
    dsimp [P]
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ L) hB
  have hP2 : 2 ≤ P := hL.trans hLP
  have hPpos : 0 < P := by linarith
  have hz : 2 < Y ^ (1 / 4 : ℝ) * P ^ (-2 : ℤ) := hP2.trans_lt hcut
  have hzpow : (Y ^ (1 / 4 : ℝ)) ^ 2 = Real.sqrt Y := by
    rw [← Real.rpow_mul_natCast hYpos.le, Real.sqrt_eq_rpow]
    norm_num
  have hzInv : P ^ (-2 : ℤ) ≤ 1 / 4 := by
    simpa only [one_div, zpow_neg, zpow_ofNat] using
      (one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 4)
        (show 4 ≤ P ^ (2 : ℕ) by nlinarith))
  have hzsq : (Y ^ (1 / 4 : ℝ) * P ^ (-2 : ℤ)) ^ 2 ≤ Real.sqrt Y / 2 := by
    rw [mul_pow, hzpow]
    have h := pow_le_pow_left₀ (zpow_nonneg hPpos.le (-2 : ℤ)) hzInv 2
    nlinarith [mul_le_mul_of_nonneg_left h (Real.sqrt_nonneg Y)]
  have hδpos : 0 < δ := by dsimp [δ]; positivity
  have hδY : δ * Y ≤ Real.sqrt Y := by
    rw [hYroot]
    dsimp [δ]
    rw [div_mul_cancel₀ _ hYpos.ne']
    exact (div_le_self hHpos.le (by linarith)).trans (by linarith)
  have hW0 : 0 ≤ W := by dsimp [W]; positivity
  have hWH : W ≤ H := by
    dsimp [W]
    exact (div_le_self (by positivity) (by norm_num)).trans
      (div_le_self hHpos.le (by linarith))
  have hWY : W = δ * (Y / 4) := by
    dsimp [W, δ]
    field_simp
  let f (k : ℕ) := 2 * (N + 1 + k)
  let s := (Finset.range (N - 1)).image f
  have hcard : s.card = N - 1 := by
    dsimp only [s]
    rw [Finset.card_image_of_injective, Finset.card_range]
    intro a b hab
    dsimp [f] at hab
    omega
  have hs : ∀ m ∈ s, m ∈ squareWindow Y ∧ 2 ∣ m ∧ Y / 4 + W ≤ (m : ℝ) ^ 2 := by
    intro m hm
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hm
    have hkN := Finset.mem_range.mp hk
    have hml : H + 2 ≤ (f k : ℝ) := by
      rw [hH]
      exact_mod_cast (show 2 * N + 2 ≤ f k by dsimp [f]; omega)
    have hmh : (f k : ℝ) < 2 * H := by
      rw [hH]
      exact_mod_cast (show f k < 2 * (2 * N) by dsimp [f]; omega)
    refine ⟨?_, ⟨N + 1 + k, rfl⟩, ?_⟩
    · simp only [squareWindow, Finset.mem_filter, Finset.mem_range, hYroot]
      exact ⟨Nat.lt_succ_of_le (Nat.le_floor hmh.le), by linarith, hmh⟩
    · have hmsq := pow_le_pow_left₀ (by positivity : 0 ≤ H + 2) hml 2
      rw [hYX]
      dsimp [X]
      nlinarith
  have henergy := principal_rough_character_energy_lower hY16 hδpos.le hδY hW0
    hWY.le hz hzsq s hs
  have hcardR : (N : ℝ) / 2 ≤ (s.card : ℝ) := by
    rw [hcard, Nat.cast_sub (by omega : 1 ≤ N)]
    push_cast
    linarith
  have hLpos : 0 < L := by linarith
  have hbound : (N : ℝ) ^ 2 / (4 * P * L ^ 2) ≤
      ∫ t in Y / 4..Y, ‖roughCharacterDefect (1 : DirichletCharacter ℂ 1) Y P δ t‖ ^ 2 := by
    calc
      _ = ((N : ℝ) / 2) * W / L ^ 2 := by
        dsimp [W]
        rw [hH]
        ring
      _ ≤ (s.card : ℝ) * W / L ^ 2 :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hcardR hW0) (sq_nonneg _)
      _ ≤ _ := by simpa only [hYX] using henergy
  have hscale : 16 * C * L ^ 2 < P ^ 5 := by
    calc
      _ < L ^ 3 * L ^ 2 := mul_lt_mul_of_pos_right hLbig (sq_pos_of_pos hLpos)
      _ = L ^ 5 := by ring
      _ ≤ P ^ 5 := pow_le_pow_left₀ hLpos.le hLP 5
  have hstrict : C * (H / P) ^ 2 * P ^ (-4 : ℤ) < (N : ℝ) ^ 2 / (4 * P * L ^ 2) := by
    have hCeq : C * (H / P) ^ 2 * P ^ (-4 : ℤ) = C * H ^ 2 / P ^ 6 := by
      rw [zpow_neg, zpow_ofNat]
      field_simp
    rw [hCeq, div_lt_div_iff₀ (by positivity) (by positivity), hH]
    convert mul_lt_mul_of_pos_left hscale (show 0 < (N : ℝ) ^ 2 * P by positivity) using 1 <;> ring
  refine ⟨hlo, hHX, hHY, h718, hshort, ?_, hδpos, hstrict.trans_le hbound⟩
  intro η hη
  calc
    H < Real.sqrt Y := by rw [hYroot]; linarith
    _ ≤ Y ^ (2 / 3 + η) := by
      rw [Real.sqrt_eq_rpow]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)

end LeanLab.KumchevLiu2007.Task889
