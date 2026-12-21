/-
Kumchev and Liu 2007, P0088 page 2 display 5, page 6 displays 22 and 24,
and page 8 displays 30 and 31.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.KumchevLiu2007.LowH628
import LeanLab.KumchevLiu2007.ShorterResidueInnerModel889
import LeanLab.KumchevLiu2007.SPLIT_block_inner_model_tail
import LeanLab.KumchevLiu2007.Prep1121KLMajorModels711
import LeanLab.KumchevLiu2007.SPLIT_major_arc_low_theta_terms

namespace LeanLab.KumchevLiu2007.Task889

open MeasureTheory Finset Task556a Task556d BlockSplit628
open LeanLab.BHP1997.Gallagher605
open scoped BigOperators
open private shorter_residue_discounted_window from LeanLab.KumchevLiu2007.ShorterResidueInnerModel889
open private kC_b24_tail_int from LeanLab.KumchevLiu2007.SPLIT_major_arc_low_theta_terms

/-- Local square energy for the frequencies of display 5. Gallagher smoothing
is diagonal when its frequency window is at most the square spacing. -/
theorem square_window_local_energy {Y δ R γ : ℝ} (c : ℕ → ℂ)
    (hY : 0 ≤ Y) (hδ : 0 < δ) (hspace : δ ≤ Real.sqrt Y)
    (hR : 0 ≤ R) (hsmall : δ * R ≤ 1 / 2) :
    (∫ β in (-R)..R, ‖∑ m ∈ squareWindow Y, c m *
      fourier ((m ^ 2 : ℕ) : ℤ) ((γ + β : ℝ) : AddCircle (1 : ℝ))‖ ^ 2) ≤
      Real.pi ^ 2 / (4 * δ) * ∑ m ∈ squareWindow Y, ‖c m‖ ^ 2 := by
  let a (m : ℕ) := c m * LeanLab.PNTPort.LargeSieve.e ((m : ℝ) ^ 2 * γ)
  let f (m : ℕ) := (m : ℝ) ^ 2
  have he := gallagher_window_smoothing (squareWindow Y) a f hδ hR hsmall
  have hd := Task628.separated_frequency_energy (squareWindow Y) a f hδ
    (fun i hi j hj hij => hspace.trans (Task628.square_frequency_spacing hY hi hj hij))
  have hphase (m : ℕ) (β : ℝ) :
      c m * fourier ((m ^ 2 : ℕ) : ℤ) ((γ + β : ℝ) : AddCircle (1 : ℝ)) =
      a m * LeanLab.PNTPort.LargeSieve.e (f m * β) := by
    rw [fourier_nat_eq_e]
    push_cast
    rw [mul_add, LeanLab.PNTPort.LargeSieve.e_add]
    simp [a, f, mul_assoc]
  simp_rw [hphase]
  rw [hd] at he
  have hnorm (m : ℕ) : ‖a m‖ = ‖c m‖ := by
    simp [a, LeanLab.PNTPort.LargeSieve.norm_e]
  simp_rw [hnorm] at he
  refine he.trans_eq ?_
  have hn : δ ≠ 0 := hδ.ne'
  field_simp

/-- A bound on the local square model for radii at least a constant times the
reciprocal square spacing. The bound also applies when the pointwise decay
range of display 22 is shorter than the arc. -/
theorem square_model_local_energy {Y P R γ : ℝ} (hY : 1 ≤ Y) (hP : 2 ≤ P)
    (hz : Real.exp 1 ≤ Y ^ (1 / 4 : ℝ) * P ^ (-2 : ℤ)) (hR : 0 < R)
    (hspace : 1 / (2 * R) ≤ Real.sqrt Y) :
    (∫ β in (-R)..R, ‖T2 Y P (γ + β)‖ ^ 2) ≤
      4 * Real.pi ^ 2 * R * Real.sqrt Y := by
  let z := Y ^ (1 / 4 : ℝ) * P ^ (-2 : ℤ)
  have hY0 : 0 ≤ Y := by linarith
  have hzsq : z ^ 2 = Real.sqrt Y / P ^ 4 := by
    dsimp [z]
    rw [zpow_neg, zpow_ofNat, mul_pow, inv_pow, ← Real.rpow_natCast,
      ← Real.rpow_mul hY0, Real.sqrt_eq_rpow]
    norm_num
    ring
  have hw (m : ℕ) (hm : m ∈ squareWindow Y) :
      ‖((f2Weight z m : ℝ) : ℂ)‖ ^ 2 ≤ 4 := by
    have hmlo := (mem_filter.mp hm).2.1
    have hzm : z ≤ Real.sqrt (m : ℝ) := by
      apply Real.le_sqrt_of_sq_le
      rw [hzsq]
      refine (div_le_div_of_nonneg_left (Real.sqrt_nonneg _) (by norm_num) ?_).trans hmlo
      have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hP 4
      norm_num at h
      linarith
    have h := BlockSplit628.abs_f2Weight_le_two z (m : ℝ) hz hzm
    rw [Complex.norm_real, Real.norm_eq_abs]
    nlinarith [mul_nonneg (sub_nonneg.mpr h) (by positivity : 0 ≤ 2 + |f2Weight z m|)]
  have hsum : (∑ m ∈ squareWindow Y, ‖((f2Weight z m : ℝ) : ℂ)‖ ^ 2) ≤
      8 * Real.sqrt Y := by
    calc
      _ ≤ ∑ _m ∈ squareWindow Y, (4 : ℝ) := sum_le_sum hw
      _ = 4 * (squareWindow Y).card := by simp [mul_comm]
      _ ≤ _ := by
        have hcard := Eq33RouteC.squareWindow_card_le Y
        have hroot := Real.one_le_sqrt.mpr hY
        linarith
  have hδR : 1 / (2 * R) * R ≤ (1 / 2 : ℝ) := by
    apply le_of_eq
    field_simp
  refine (square_window_local_energy (fun m => ((f2Weight z m : ℝ) : ℂ))
    hY0 (by positivity : 0 < 1 / (2 * R)) hspace hR.le hδR).trans ?_
  calc
    _ ≤ Real.pi ^ 2 / (4 * (1 / (2 * R))) * (8 * Real.sqrt Y) :=
      mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = _ := by field_simp; ring

/-- The display 29 minor coefficient mean square below the square spacing.
The bound saves one factor of the square-window cardinality over estimating
the quadratic sum pointwise. Its scale is not the shorter-residue target. -/
theorem minor_mean_square_below_root_bound {X Y H P : ℝ}
    (hXY : 0 ≤ X - Y) (hY : 1 ≤ Y) (hH : 2 ≤ H) (hsmall : H ≤ Real.sqrt Y) :
    (∑ n ∈ intervalNumbers X H, ‖minorCoefficient X Y H P n‖ ^ 2) ≤
      16 * Real.pi ^ 2 * Y * (1 + Real.log H) * (squareWindow Y).card := by
  let δ : ℝ := H / 2
  let R : ℝ := 1 / H
  let c : ℕ → ℂ := roughWeight (Y ^ (1 / 4 : ℝ) * P ^ (-2 : ℤ))
  let M := Real.pi ^ 2 / (2 * H) * (squareWindow Y).card
  have hH0 : 0 < H := by linarith
  have hY0 : 0 ≤ Y := by linarith
  have hc : (∑ m ∈ squareWindow Y, ‖c m‖ ^ 2) ≤ (squareWindow Y).card := by
    calc
      _ ≤ ∑ _m ∈ squareWindow Y, (1 : ℝ) := sum_le_sum fun m _ => by
        unfold c roughWeight
        split_ifs <;> simp
      _ = _ := by simp
  have hδR : δ * R ≤ 1 / 2 := by
    dsimp [δ, R]
    apply le_of_eq
    field_simp
  have hloc (γ : ℝ) :
      (∫ α in (majorArcs H P)ᶜ ∩ Set.Icc (γ - 1 / H) (γ + 1 / H),
        ‖roughSum Y P α‖ ^ 2) ≤ M := by
    have hδ : 0 < δ := by dsimp [δ]; positivity
    have hspace : δ ≤ Real.sqrt Y := by dsimp [δ]; linarith
    have hR : 0 ≤ R := by dsimp [R]; positivity
    have he := square_window_local_energy (γ := γ) c hY0 hδ hspace hR hδR
    change (∫ β in (-R)..R, ‖roughSum Y P (γ + β)‖ ^ 2) ≤ _ at he
    rw [intervalIntegral.integral_comp_add_left (fun α => ‖roughSum Y P α‖ ^ 2) γ,
      ← sub_eq_add_neg] at he
    have hi := (Eq33RouteB.continuous_roughSum_sq Y P).continuousOn.integrableOn_Icc
      (μ := volume) (a := γ - R) (b := γ + R)
    calc
      _ ≤ ∫ α in Set.Icc (γ - R) (γ + R), ‖roughSum Y P α‖ ^ 2 :=
        setIntegral_mono_set hi (Filter.Eventually.of_forall fun α => sq_nonneg _)
          Set.inter_subset_right.eventuallyLE
      _ = ∫ α in (γ - R)..(γ + R), ‖roughSum Y P α‖ ^ 2 := by
        rw [intervalIntegral.integral_of_le (by linarith : γ - R ≤ γ + R),
          integral_Icc_eq_integral_Ioc]
      _ ≤ _ := he
      _ ≤ _ := by
        dsimp [δ, M]
        rw [show 4 * (H / 2) = 2 * H by ring]
        exact mul_le_mul_of_nonneg_left hc (by positivity)
  have hm0 : 0 ≤ 8 * H * (1 + Real.log H) * M := by
    have hlog := Real.log_nonneg (show 1 ≤ H by linarith)
    dsimp [M]
    positivity
  have hm β (hβ : β ∈ Set.Icc (0 : ℝ) 1) :=
    Eq33RouteB.display30_subdivision Y P H β M hH hβ (fun γ _ => hloc γ)
  refine (Eq33RouteA.minor_mean_square_core (by linarith) hXY hY (by linarith)
    hm0 hm).trans_eq ?_
  dsimp [M]
  field_simp; ring

/-- Model product on an outer frequency band of the major arc. The linear
model has reciprocal decay, and the quadratic model uses local energy.
This bounds the model product even beyond the quadratic pointwise range. -/
theorem model_product_outer_band {X Y P r R : ℝ} (hXY : 3 ≤ X - Y)
    (hY : 1 ≤ Y) (hP : 2 ≤ P) (hz : Real.exp 1 ≤ Y ^ (1 / 4 : ℝ) * P ^ (-2 : ℤ))
    (hr : 0 < r) (hR : 0 < R) (hRmax : R ≤ 1 / 2) (hspace : 1 / (2 * R) ≤ Real.sqrt Y) :
    (∫ β in Set.Icc (-R) R ∩ {β : ℝ | r < |β|}, ‖T1 X Y β * T2 Y P β‖) ≤
      Real.sqrt (1 / (2 * r)) * Real.sqrt (4 * Real.pi ^ 2 * R * Real.sqrt Y) := by
  let s : Set ℝ := Set.Icc (-R) R ∩ {β : ℝ | r < |β|}
  let f (β : ℝ) := ‖T1 X Y β‖
  let g (β : ℝ) := ‖T2 Y P β‖
  have hs : MeasurableSet s := measurableSet_Icc.inter
    (measurableSet_lt measurable_const continuous_abs.measurable)
  have hsub : s ⊆ Set.Icc (-R) R := Set.inter_subset_left
  have hf : Continuous f := by unfold f T1; fun_prop
  have hg : Continuous g := by unfold g T2; fun_prop
  have hfi := (hf.pow 2).continuousOn.integrableOn_Icc (μ := volume) (a := -R) (b := R)
  have hgi := (hg.pow 2).continuousOn.integrableOn_Icc (μ := volume) (a := -R) (b := R)
  have hfp : MemLp f 2 (volume.restrict s) :=
    (memLp_two_iff_integrable_sq hf.aestronglyMeasurable).2 (hfi.mono_set hsub)
  have hgp : MemLp g 2 (volume.restrict s) :=
    (memLp_two_iff_integrable_sq hg.aestronglyMeasurable).2 (hgi.mono_set hsub)
  have hboundf : (∫ β in s, f β ^ 2) ≤ 1 / (2 * r) := by
    let F := Set.indicator {β : ℝ | r < |β - 0|}
      (fun β : ℝ => (1 / 4 : ℝ) / (β - 0) ^ 2)
    obtain ⟨hFi, hFint⟩ := kC_b24_tail_int (K := 1 / 4) hr 0
    have hFi : Integrable F := hFi
    have hFint : (∫ β, F β) = 2 * (1 / 4) / r := hFint
    calc
      _ ≤ ∫ β in s, F β := by
        apply setIntegral_mono_on (hfi.mono_set hsub) hFi.integrableOn hs
        intro β hβ
        have habs : |β| ≤ 1 / 2 := (abs_le.mpr hβ.1).trans hRmax
        have hpos : 0 < |β| := hr.trans hβ.2
        have hdist : 0 < LeanLab.PNTPort.LargeSieve.dist0 β := by
          rwa [Prep1121KLMajor.dist0_eq_abs_of_abs_le_half habs]
        have hb := (Prep1121KLMajor.T1_geometric_bound hXY β).trans
          (LeanLab.PNTPort.Vinogradov.G_le_inv hdist)
        rw [Prep1121KLMajor.dist0_eq_abs_of_abs_le_half habs] at hb
        have hff : f β ≤ 1 / (2 * |β|) := hb
        have hf2 := pow_le_pow_left₀ (norm_nonneg (T1 X Y β)) hff 2
        refine hf2.trans_eq ?_
        dsimp [F]
        rw [Set.indicator_of_mem (show β ∈ {x : ℝ | r < |x - 0|} by simpa using hβ.2)]
        rw [sub_zero, div_pow, mul_pow, sq_abs]
        norm_num
        ring
      _ ≤ ∫ β, F β := setIntegral_le_integral hFi
        (Filter.Eventually.of_forall fun β => Set.indicator_nonneg (fun _ _ => by positivity) β)
      _ = _ := by rw [hFint]; ring
  have hboundg : (∫ β in s, g β ^ 2) ≤ 4 * Real.pi ^ 2 * R * Real.sqrt Y := by
    calc
      _ ≤ ∫ β in Set.Icc (-R) R, g β ^ 2 :=
        setIntegral_mono_set hgi (Filter.Eventually.of_forall fun _ => sq_nonneg _) hsub.eventuallyLE
      _ = ∫ β in (-R)..R, g β ^ 2 := by
        rw [intervalIntegral.integral_of_le (by linarith : -R ≤ R), integral_Icc_eq_integral_Ioc]
      _ ≤ _ := by
        simpa [g] using square_model_local_energy (γ := 0) hY hP hz hR hspace
  have hCS := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := volume.restrict s)
    Real.HolderConjugate.two_two (Filter.Eventually.of_forall fun β => norm_nonneg (T1 X Y β))
      (Filter.Eventually.of_forall fun β => norm_nonneg (T2 Y P β)) (by simpa using hfp)
      (by simpa using hgp)
  simp only [Real.rpow_two, ← Real.sqrt_eq_rpow] at hCS
  change (∫ β in s, ‖T1 X Y β * T2 Y P β‖) ≤ _
  simp only [norm_mul]
  exact hCS.trans (mul_le_mul (Real.sqrt_le_sqrt hboundf) (Real.sqrt_le_sqrt hboundg)
    (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))

/-- The initial interval in the Gallagher step has the full logarithmic
saving throughout the shorter residue with theta margin one twelfth.
The frequency may lie anywhere. -/
theorem shorter_residue_initial_energy (A ε : ℝ) (hε : 0 < ε) (hεhi : ε ≤ 5 / 6) :
    ∃ X0 : ℝ, 2 ≤ X0 ∧ ∀ X H P α : ℝ, X0 ≤ X →
      X ^ (1 - ε) < H → H ≤ windowY X ε ^ (3 / 4 : ℝ) →
      (∫ t in (windowY X ε / 4 - H)..(windowY X ε / 4),
        ‖roughShortSum (windowY X ε) P H α t‖ ^ 2) ≤
          4 * H ^ 2 / Real.log X ^ (A + 2) := by
  let B := (A + 2) / 4
  obtain ⟨T, hT⟩ := Filter.eventually_atTop.mp (shorter_residue_discounted_window B ε hε)
  obtain ⟨U, hU⟩ := Filter.eventually_atTop.mp
    (Eq33RouteF.log_rpow_le_eventually (A + 2) (1 / 6) 1 (by norm_num) one_pos)
  refine ⟨max 2 (max T U), le_max_left _ _, ?_⟩
  intro X H P α hX hlo hhi
  let Y := windowY X ε
  let L := Real.log X
  have hX2 : 2 ≤ X := (le_max_left _ _).trans hX
  have hX0 : 0 < X := by linarith
  have hY0 : 0 < Y := Real.rpow_pos_of_pos hX0 _
  have hL0 : 0 < L := Real.log_pos (by linarith)
  have hH : 0 < H := (Real.rpow_pos_of_pos hX0 _).trans hlo
  have hsave : L ^ (A + 2) ≤ H := by
    have hu := hU X (((le_max_right _ _).trans (le_max_right _ _)).trans hX)
    rw [one_mul] at hu
    refine hu.trans ((Real.rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ X) ?_).trans hlo.le)
    linarith
  change (∫ t in (Y / 4 - H)..(Y / 4), ‖roughShortSum Y P H α t‖ ^ 2) ≤ 4 * H ^ 2 / L ^ (A + 2)
  by_cases hroot : Real.sqrt Y ≤ H
  · have hu := hhi.trans (hT X (((le_max_left _ _).trans (le_max_right _ _)).trans hX))
    change H ≤ Y * (L ^ B) ^ (-4 : ℤ) at hu
    have hpow : (L ^ B) ^ (4 : ℕ) = L ^ (A + 2) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hL0.le]
      congr 1
      dsimp [B]
      ring
    rw [zpow_neg, zpow_ofNat, ← div_eq_mul_inv,
      le_div_iff₀ (pow_pos (Real.rpow_pos_of_pos hL0 B) _), hpow] at hu
    exact Task634.initial_energy_small Y P H α L (A + 2) hY0 hL0 hroot hu
  · have hs0 : 0 < Real.sqrt Y := Real.sqrt_pos.mpr hY0
    have hs : H / Real.sqrt Y ≤ 1 := (div_le_one hs0).mpr (le_of_not_ge hroot)
    calc
      _ ≤ H * (H / Real.sqrt Y + 1) ^ 2 :=
        Task634.initial_energy_prefix_bound Y P H α hY0 hH.le
      _ ≤ 4 * H := by
        have hs2 := pow_le_pow_left₀ (by positivity : 0 ≤ H / Real.sqrt Y + 1)
          (show H / Real.sqrt Y + 1 ≤ 2 by linarith) 2
        nlinarith only [mul_le_mul_of_nonneg_left hs2 hH.le]
      _ ≤ _ := by
        rw [le_div_iff₀ (Real.rpow_pos_of_pos hL0 _)]
        nlinarith only [mul_le_mul_of_nonneg_left hsave hH.le]

end LeanLab.KumchevLiu2007.Task889
