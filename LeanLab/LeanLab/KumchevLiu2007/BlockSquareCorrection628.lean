/-
Kumchev and Liu 2007, arXiv 0801.0130.
The arc localization and assembly reuse Prep1122KLGallagherCut.
This version depends on a single character estimate.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.KumchevLiu2007.BlockSquareFourierEnergy628
import LeanLab.KumchevLiu2007.BlockSquareCharacters628

namespace LeanLab.KumchevLiu2007.BlockSplit628

open Real Complex MeasureTheory LeanLab.KumchevLiu2007 Task556a Task556d
open scoped BigOperators Topology
attribute [local instance] Classical.propDecidable

/-- P0088 page 5 display 18. Finite Fourier sums are continuous. -/
private theorem block_trig_continuous (S : Finset ℕ) (w : ℕ → ℂ) (k : ℕ → ℤ) :
    Continuous (fun β : ℝ => ∑ m ∈ S, w m * fourier (k m) (β : AddCircle (1 : ℝ))) :=
  continuous_finsetSum _ (fun m _ =>
    continuous_const.mul ((fourier (k m)).continuous.comp (AddCircle.continuous_mk' 1)))

/-- P0088 page 4 display 13. The rough polynomial is a finite Fourier sum. -/
private theorem block_cont_roughSum (Y P : ℝ) : Continuous (roughSum Y P) := by
  unfold roughSum
  exact block_trig_continuous _ _ _

/-- P0088 page 4 display 15. The finite arcs have reduced centers. -/
private theorem mem_arcPairs_bounds {P : ℝ} (hP : 0 ≤ P) {v : ℕ × ℕ} (hv : v ∈ arcPairs P) :
    1 ≤ v.1 ∧ (v.1 : ℝ) ≤ P ∧ v.2 ≤ v.1 ∧ Nat.Coprime v.2 v.1 := by
  unfold arcPairs at hv
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_range] at hv
  obtain ⟨⟨⟨h1, h2⟩, _⟩, h3, h4⟩ := hv
  refine ⟨h1, ?_, h3, h4⟩
  exact (Nat.cast_le.mpr h2).trans (Nat.floor_le hP)

private theorem arc_disjoint {P R : ℝ} (hP : 0 ≤ P) (hR : 2 * P < R) {v w : ℕ × ℕ}
    (hv : v ∈ arcPairs P) (hw : w ∈ arcPairs P) {α : ℝ}
    (hav : α ∈ arc R v) (haw : α ∈ arc R w) : v = w := by
  obtain ⟨hv1, hvP, hv2, hvc⟩ := mem_arcPairs_bounds hP hv
  obtain ⟨hw1, hwP, hw2, hwc⟩ := mem_arcPairs_bounds hP hw
  unfold arc at hav haw
  simp only [Set.mem_ofPred_eq] at hav haw
  have hRpos : 0 < R := by linarith
  have key : |((w.1 * v.2 : ℕ) : ℝ) - ((v.1 * w.2 : ℕ) : ℝ)| < 1 := by
    have e : ((w.1 * v.2 : ℕ) : ℝ) - ((v.1 * w.2 : ℕ) : ℝ) =
        (v.1 : ℝ) * ((w.1 : ℝ) * α - w.2) - (w.1 : ℝ) * ((v.1 : ℝ) * α - v.2) := by
      push_cast; ring
    rw [e]
    calc _ ≤ |(v.1 : ℝ) * ((w.1 : ℝ) * α - w.2)| + |(w.1 : ℝ) * ((v.1 : ℝ) * α - v.2)| :=
          abs_sub _ _
      _ = (v.1 : ℝ) * |(w.1 : ℝ) * α - w.2| + (w.1 : ℝ) * |(v.1 : ℝ) * α - v.2| := by
          rw [abs_mul, abs_mul, Nat.abs_cast, Nat.abs_cast]
      _ ≤ P * R⁻¹ + P * R⁻¹ := by
          gcongr
      _ = 2 * P / R := by ring
      _ < 1 := by rw [div_lt_one hRpos]; exact hR
  have heq : w.1 * v.2 = v.1 * w.2 := by
    have : ((w.1 * v.2 : ℕ) : ℤ) = ((v.1 * w.2 : ℕ) : ℤ) := by
      have h := key
      rw [← Int.cast_natCast (R := ℝ), ← Int.cast_natCast (R := ℝ) (v.1 * w.2), ← Int.cast_sub,
        ← Int.cast_abs] at h
      have h' : |((w.1 * v.2 : ℕ) : ℤ) - ((v.1 * w.2 : ℕ) : ℤ)| < 1 := by exact_mod_cast h
      have := abs_lt.mp h'
      omega
    exact_mod_cast this
  have h1 : v.1 ∣ w.1 := by
    have : v.1 ∣ v.2 * w.1 := ⟨w.2, by rw [mul_comm v.2, heq]⟩
    exact (Nat.Coprime.dvd_of_dvd_mul_left hvc.symm this)
  have h2 : w.1 ∣ v.1 := by
    have : w.1 ∣ w.2 * v.1 := ⟨v.2, by rw [heq]; ring⟩
    exact (Nat.Coprime.dvd_of_dvd_mul_left hwc.symm this)
  have hq : v.1 = w.1 := Nat.dvd_antisymm h1 h2
  have ha : v.2 = w.2 := by
    rw [hq] at heq
    exact Nat.eq_of_mul_eq_mul_left (by omega) heq
  exact Prod.ext hq ha

private theorem cover {H P α : ℝ} (_hP : 0 ≤ P) (hR : 1 < H / P) (hα : α ∈ Set.Ioc (0 : ℝ) 1)
    (hM : α ∈ majorArcs H P) : ∃ v ∈ arcPairs P, α ∈ arc (H / P) v := by
  obtain ⟨q, hq1, hqP, a, hcop, hab⟩ := hM
  have hinv : (H / P)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hR
  have hlt := (abs_lt.mp (lt_of_le_of_lt hab hinv))
  obtain ⟨hα0, hα1⟩ := hα
  have hqα : (q : ℝ) * α ≤ q := by
    have : (0 : ℝ) ≤ q := Nat.cast_nonneg _
    nlinarith
  have hqα0 : 0 < (q : ℝ) * α := mul_pos (by exact_mod_cast hq1) hα0
  have ha0 : (0 : ℤ) ≤ a := by
    have : (-1 : ℝ) < a := by linarith
    have : (-1 : ℤ) < a := by exact_mod_cast this
    omega
  have haq : a ≤ (q : ℤ) := by
    have : (a : ℝ) < q + 1 := by linarith
    have : a < (q : ℤ) + 1 := by exact_mod_cast this
    omega
  refine ⟨(q, a.toNat), ?_, ?_⟩
  · unfold arcPairs
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_range]
    have hqf : q ≤ ⌊P⌋₊ := Nat.le_floor hqP
    refine ⟨⟨⟨hq1, hqf⟩, by omega⟩, by omega, ?_⟩
    have : IsCoprime ((a.toNat : ℕ) : ℤ) (q : ℤ) := by rwa [Int.toNat_of_nonneg ha0]
    exact Nat.isCoprime_iff_coprime.mp this
  · unfold arc
    simp only [Set.mem_ofPred_eq]
    have : ((a.toNat : ℕ) : ℝ) = (a : ℝ) := by
      have : ((a.toNat : ℕ) : ℤ) = a := Int.toNat_of_nonneg ha0
      exact_mod_cast this
    rw [this]; exact hab

private theorem S2star_on_arc {Y H P α : ℝ} (hP : 0 ≤ P) (hR : 2 * P < H / P) {v : ℕ × ℕ}
    (hv : v ∈ arcPairs P) (hα : α ∈ arc (H / P) v) :
    S2star Y H P α = U1534.gaussS v.1 v.2 / (Nat.totient v.1 : ℂ) *
      T2 Y P (α - v.2 / v.1) := by
  unfold S2star
  rw [Finset.sum_eq_single v]
  · rw [Set.indicator_of_mem hα]
  · intro w hw hwv
    rw [Set.indicator_of_notMem]
    intro hαw
    exact hwv (arc_disjoint hP hR hw hv hαw hα)
  · intro h; exact absurd hv h

private theorem arc_eq_Icc {R : ℝ} (_hR : 0 < R) {v : ℕ × ℕ} (hv : 1 ≤ v.1) :
    arc R v = Set.Icc ((v.2 : ℝ) / v.1 + -((v.1 : ℝ) * R)⁻¹) ((v.2 : ℝ) / v.1 + ((v.1 : ℝ) * R)⁻¹) := by
  have hq : (0 : ℝ) < v.1 := by exact_mod_cast hv
  ext α
  simp only [arc, Set.mem_ofPred_eq, Set.mem_Icc, abs_le]
  have key : ((v.1 : ℝ) * R)⁻¹ = R⁻¹ / v.1 := by rw [mul_inv]; ring
  rw [key]
  have e1 : (v.1 : ℝ) * α - v.2 = (α - v.2 / v.1) * v.1 := by field_simp
  rw [e1]
  generalize hd : α - v.2 / v.1 = d
  have hα : α = v.2 / v.1 + d := by rw [← hd]; ring
  rw [hα]
  constructor
  · rintro ⟨h1, h2⟩
    have a1 : -R⁻¹ / v.1 ≤ d := (div_le_iff₀ hq).mpr h1
    have a2 : d ≤ R⁻¹ / v.1 := (le_div_iff₀ hq).mpr h2
    rw [neg_div] at a1
    constructor <;> linarith
  · rintro ⟨h1, h2⟩
    have a1 : -R⁻¹ / v.1 ≤ d := by rw [neg_div]; linarith
    have a2 : d ≤ R⁻¹ / v.1 := by linarith
    exact ⟨(div_le_iff₀ hq).mp a1, (le_div_iff₀ hq).mp a2⟩

private theorem arc_measurable (R : ℝ) (v : ℕ × ℕ) : MeasurableSet (arc R v) := by
  unfold arc
  exact measurableSet_le (by fun_prop) measurable_const

private theorem cont_T2 (Y P : ℝ) : Continuous (fun β : ℝ => T2 Y P β) := by
  unfold T2
  exact block_trig_continuous _ _ _

private theorem integral_bound {Y H P : ℝ} (hP : 0 ≤ P) (hR1 : 1 < H / P) (hR : 2 * P < H / P) :
    (∫ α in Set.Ioc (0 : ℝ) 1 ∩ majorArcs H P,
        ‖roughSum Y P α - S2star Y H P α‖ ^ 2) ≤
      ∑ v ∈ arcPairs P,
        ∫ β in -((v.1 : ℝ) * (H / P))⁻¹..((v.1 : ℝ) * (H / P))⁻¹,
          ‖roughSum Y P ((v.2 : ℝ) / v.1 + β) -
            U1534.gaussS v.1 v.2 / (Nat.totient v.1 : ℂ) * T2 Y P β‖ ^ 2 := by
  set R := H / P with hRdef
  have hRpos : 0 < R := by linarith
  set f : ℝ → ℝ := fun α => ‖roughSum Y P α - S2star Y H P α‖ ^ 2 with hf
  let g : ℕ × ℕ → ℝ → ℝ := fun v α =>
    ‖roughSum Y P α - U1534.gaussS v.1 v.2 / (Nat.totient v.1 : ℂ) * T2 Y P (α - v.2 / v.1)‖ ^ 2
  have hg : ∀ v, Continuous (g v) := fun v => by
    have h1 := block_cont_roughSum Y P
    have h2 := cont_T2 Y P
    simp only [g]
    fun_prop
  have hfg : ∀ v ∈ arcPairs P, Set.EqOn f (g v) (arc R v) := by
    intro v hv α hα
    simp only [hf, g]
    rw [S2star_on_arc hP hR hv hα]
  have hint : ∀ v ∈ arcPairs P, IntegrableOn f (arc R v) := by
    intro v hv
    have h1 := (mem_arcPairs_bounds hP hv).1
    have : IntegrableOn (g v) (arc R v) := by
      rw [arc_eq_Icc hRpos h1]
      exact (hg v).integrableOn_Icc
    exact this.congr_fun (hfg v hv).symm (arc_measurable R v)
  have hdisj : Set.Pairwise (↑(arcPairs P)) (Function.onFun Disjoint fun v => arc R v) := by
    intro v hv w hw hvw
    rw [Function.onFun, Set.disjoint_left]
    intro α hαv hαw
    exact hvw (arc_disjoint hP hR hv hw hαv hαw)
  have hU : IntegrableOn f (⋃ v ∈ arcPairs P, arc R v) :=
    (integrableOn_finset_iUnion).mpr hint
  calc (∫ α in Set.Ioc (0 : ℝ) 1 ∩ majorArcs H P, f α)
      ≤ ∫ α in ⋃ v ∈ arcPairs P, arc R v, f α := by
        apply setIntegral_mono_set hU
        · exact Filter.Eventually.of_forall (fun α => by positivity)
        · apply Filter.Eventually.of_forall
          intro α hα
          obtain ⟨v, hv, hαv⟩ := cover hP hR1 hα.1 hα.2
          exact Set.mem_biUnion hv hαv
    _ = ∑ v ∈ arcPairs P, ∫ α in arc R v, f α :=
        integral_biUnion_finset _ (fun v _ => arc_measurable R v) hdisj hint
    _ = _ := by
        apply Finset.sum_congr rfl
        intro v hv
        have h1 := (mem_arcPairs_bounds hP hv).1
        rw [setIntegral_congr_fun (arc_measurable R v) (hfg v hv), arc_eq_Icc hRpos h1,
          integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le]
        · have e : ∀ β : ℝ, ‖roughSum Y P ((v.2 : ℝ) / v.1 + β) -
              U1534.gaussS v.1 v.2 / (Nat.totient v.1 : ℂ) * T2 Y P β‖ ^ 2 =
              g v ((v.2 : ℝ) / v.1 + β) := fun β => by simp only [g, add_sub_cancel_left]
          simp_rw [e]
          rw [intervalIntegral.integral_comp_add_left (g v) ((v.2 : ℝ) / v.1)]
        · have : 0 < ((v.1 : ℝ) * R)⁻¹ := inv_pos.mpr (mul_pos (by exact_mod_cast h1) hRpos)
          linarith

private theorem eventually_big (B : ℝ) :
    ∀ᶠ X : ℝ in Filter.atTop, 1 ≤ X ∧ 1 ≤ Real.log X ∧
      2 * (Real.log X ^ B) ^ (6 : ℕ) < X ^ (7 / 18 : ℝ) := by
  have ht := (isLittleO_log_rpow_rpow_atTop (6 * B) (by norm_num : (0 : ℝ) < 7 / 18)).bound
    (by norm_num : (0 : ℝ) < 1 / 4)
  filter_upwards [ht, Filter.eventually_ge_atTop (Real.exp 1)] with X hsmall hX
  have hX0 : 0 < X := lt_of_lt_of_le (Real.exp_pos 1) hX
  have hL : 1 ≤ Real.log X := by
    rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) hX
  have hLp : 0 < Real.log X := by linarith
  have hy : 0 < X ^ (7 / 18 : ℝ) := Real.rpow_pos_of_pos hX0 _
  have hsmall' : Real.log X ^ (6 * B) ≤ (1 / 4 : ℝ) * X ^ (7 / 18 : ℝ) := by
    simpa only [Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hLp (6 * B)),
      abs_of_pos hy] using hsmall
  refine ⟨le_trans (Real.one_le_exp zero_le_one) hX, hL, ?_⟩
  rw [← Real.rpow_natCast, ← Real.rpow_mul hLp.le]
  rw [show B * ((6 : ℕ) : ℝ) = 6 * B by push_cast; ring]
  linarith

/-- PROVED. P0088 page 4 display 15 and page 5 the definition of S2* on M. Was LEAF MEDIUM.
For X large in the block range, H/P exceeds 2P, so the closed arcs M(q, a) with q at
most P are disjoint, and every alpha of the period interval in M lies on the arc of
one pair of arcPairs P, with a from 0 to q. On that arc S2* is the single term
S(q, a)/phi(q) T2(alpha - a/q), and the substitution alpha = a/q + beta carries the
arc to |beta| at most 1/(qQ), Q = H/P. So the mean square over M is at most the sum
over the arcs of the mean squares in beta, the step from display 16 to display 19. -/
theorem arc_localization :
    ∀ B : ℝ, 0 < B → ∀ ε : ℝ, 0 < ε → ε ≤ 7 / 18 →
      ∃ X0 : ℝ, ∀ X H : ℝ, X0 ≤ X →
        X ^ (7 / 18 + ε) * (Real.log X ^ B) ^ (-4 : ℤ) ≤ H →
        H ≤ windowY X ε * (Real.log X ^ B) ^ (-4 : ℤ) →
        (∫ α in Set.Ioc (0 : ℝ) 1 ∩ majorArcs H (Real.log X ^ B),
          ‖roughSum (windowY X ε) (Real.log X ^ B) α -
            S2star (windowY X ε) H (Real.log X ^ B) α‖ ^ 2) ≤
          ∑ v ∈ arcPairs (Real.log X ^ B),
            ∫ β in -((v.1 : ℝ) * (H / Real.log X ^ B))⁻¹..((v.1 : ℝ) * (H / Real.log X ^ B))⁻¹,
              ‖roughSum (windowY X ε) (Real.log X ^ B) ((v.2 : ℝ) / v.1 + β) -
                U1534.gaussS v.1 v.2 / (Nat.totient v.1 : ℂ) *
                  T2 (windowY X ε) (Real.log X ^ B) β‖ ^ 2 := by
  intro B hB ε hε _
  obtain ⟨X0, hX0⟩ := Filter.eventually_atTop.mp (eventually_big B)
  refine ⟨X0, fun X H hX hH1 _ => ?_⟩
  obtain ⟨hX1, hL, hbig⟩ := hX0 X hX
  set P := Real.log X ^ B with hPdef
  have hLp : 0 < Real.log X := by linarith
  have hP1 : 1 ≤ P := Real.one_le_rpow hL hB.le
  have hPpos : 0 < P := by linarith
  have hXe : X ^ (7 / 18 : ℝ) ≤ X ^ (7 / 18 + ε) :=
    Real.rpow_le_rpow_of_exponent_le hX1 (by linarith)
  have hP4 : (0 : ℝ) < P ^ (4 : ℕ) := by positivity
  have hzp : P ^ (-4 : ℤ) = (P ^ (4 : ℕ))⁻¹ := by rw [zpow_neg, zpow_ofNat]
  have hH : 2 * P ^ (2 : ℕ) < H := by
    have h6 : 2 * P ^ (6 : ℕ) * (P ^ (4 : ℕ))⁻¹ = 2 * P ^ (2 : ℕ) := by
      field_simp
    calc 2 * P ^ (2 : ℕ) = 2 * P ^ (6 : ℕ) * (P ^ (4 : ℕ))⁻¹ := h6.symm
      _ < X ^ (7 / 18 : ℝ) * (P ^ (4 : ℕ))⁻¹ := by
          apply mul_lt_mul_of_pos_right hbig (inv_pos.mpr hP4)
      _ ≤ X ^ (7 / 18 + ε) * (P ^ (4 : ℕ))⁻¹ := by
          apply mul_le_mul_of_nonneg_right hXe (inv_pos.mpr hP4).le
      _ ≤ H := by rw [← hzp]; exact hH1
  have hR : 2 * P < H / P := by
    rw [lt_div_iff₀ hPpos]; nlinarith
  have hR1 : 1 < H / P := by linarith
  exact integral_bound hPpos.le hR1 hR

/-- P0088 page 4 display 15. The number of major arcs is at most twice P squared. -/
private theorem card_arcPairs_le {P : ℝ} (hP : 1 ≤ P) : ((arcPairs P).card : ℝ) ≤ 2 * P ^ 2 := by
  have hc : (arcPairs P).card ≤ ⌊P⌋₊ * (⌊P⌋₊ + 1) := by
    unfold arcPairs
    refine (Finset.card_filter_le _ _).trans ?_
    rw [Finset.card_product, Nat.card_Icc, Finset.card_range, Nat.add_sub_cancel]
  have hf : (⌊P⌋₊ : ℝ) ≤ P := Nat.floor_le (by linarith)
  have hf0 : (0 : ℝ) ≤ ⌊P⌋₊ := Nat.cast_nonneg _
  calc ((arcPairs P).card : ℝ) ≤ ((⌊P⌋₊ * (⌊P⌋₊ + 1) : ℕ) : ℝ) := by exact_mod_cast hc
    _ = (⌊P⌋₊ : ℝ) * ((⌊P⌋₊ : ℝ) + 1) := by push_cast; ring
    _ ≤ P * (P + P) := by gcongr
    _ = 2 * P ^ 2 := by ring

/-- P0088 pages 5 and 6 displays 18 to 20. Sum the single character mean
squares over characters and over the distinct major arcs. CONDITIONAL ON
block_square_character_energy. -/
theorem block_square_correction_mean_square :
    ∀ B : ℝ, 0 < B → ∀ ε : ℝ, 0 < ε → ε ≤ 7 / 18 →
      ∃ C X0 : ℝ, 0 < C ∧ ∀ X H : ℝ, X0 ≤ X →
        X ^ (7 / 18 + ε) * (Real.log X ^ B) ^ (-4 : ℤ) ≤ H →
        H ≤ windowY X ε * (Real.log X ^ B) ^ (-4 : ℤ) →
        (∫ α in Set.Ioc (0 : ℝ) 1 ∩ majorArcs H (Real.log X ^ B),
          ‖roughSum (windowY X ε) (Real.log X ^ B) α -
            S2star (windowY X ε) H (Real.log X ^ B) α‖ ^ 2) ≤
            C * (Real.log X ^ B) ^ (-(1 / 2 : ℝ)) := by
  intro B hB ε hε hε'
  obtain ⟨C1, X1, hC1, k1⟩ := block_square_character_energy B hB ε hε hε'
  obtain ⟨X2, k2⟩ := arc_localization B hB ε hε hε'
  obtain ⟨X3, k3⟩ := Filter.eventually_atTop.mp (roughWeight_eventually_coprime B ε hε)
  refine ⟨2 * C1, max (max X1 X2) (max X3 3), by positivity, ?_⟩
  intro X H hX hlo hhi
  have hX1 : X1 ≤ X := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hX
  have hX2 : X2 ≤ X := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hX
  have hX3 : X3 ≤ X := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hX
  have hX3' : (3 : ℝ) ≤ X := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hX
  have hL1 : 1 ≤ Real.log X := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    have := Real.exp_one_lt_d9
    linarith
  have hP1 : 1 ≤ Real.log X ^ B := Real.one_le_rpow hL1 hB.le
  have hcopX := k3 X hX3
  set P := Real.log X ^ B with hPdef
  set Y := windowY X ε with hYdef
  have hP0 : 0 < P := by linarith
  have hP4 : 0 < P ^ (-4 : ℤ) := zpow_pos hP0 _
  have hH : 0 < H := lt_of_lt_of_le (by
    have : 0 < X ^ (7 / 18 + ε) := Real.rpow_pos_of_pos (by linarith) _
    positivity) hlo
  have harc : ∀ v ∈ arcPairs P,
      (∫ β in -((v.1 : ℝ) * (H / P))⁻¹..((v.1 : ℝ) * (H / P))⁻¹,
        ‖roughSum Y P ((v.2 : ℝ) / v.1 + β) -
          U1534.gaussS v.1 v.2 / (Nat.totient v.1 : ℂ) * T2 Y P β‖ ^ 2) ≤
        P * (C1 * P ^ (-4 : ℤ)) := by
    intro v hv
    obtain ⟨hvp, -, hcop⟩ := Finset.mem_filter.mp hv
    have hq := (Finset.mem_Icc.mp (Finset.mem_product.mp hvp).1)
    have hq1 : 1 ≤ v.1 := hq.1
    have hqP : (v.1 : ℝ) ≤ P := (Nat.cast_le.mpr hq.2).trans (Nat.floor_le hP0.le)
    have : NeZero v.1 := ⟨by omega⟩
    have hr : -((v.1 : ℝ) * (H / P))⁻¹ ≤ ((v.1 : ℝ) * (H / P))⁻¹ := by
      have : 0 ≤ ((v.1 : ℝ) * (H / P))⁻¹ := by positivity
      linarith
    have hW : ∀ χ : DirichletCharacter ℂ v.1, Continuous (fun β : ℝ =>
        ‖∑ m ∈ squareWindow Y,
          (roughWeight (Y ^ (1 / 4 : ℝ) * P ^ (-2 : ℤ)) m * χ m -
            (if χ = 1 then ((Task556a.f2Weight (Y ^ (1 / 4 : ℝ) * P ^ (-2 : ℤ)) (m : ℝ) : ℝ) : ℂ)
             else 0)) * fourier ((m ^ 2 : ℕ) : ℤ) (β : AddCircle (1 : ℝ))‖ ^ 2) := fun χ =>
      (block_trig_continuous _ _ (fun m => ((m ^ 2 : ℕ) : ℤ))).norm.pow 2
    have hT2 : Continuous (fun β : ℝ => T2 Y P β) := by
      unfold T2
      exact block_trig_continuous _ _ (fun m => ((m ^ 2 : ℕ) : ℤ))
    have hL : Continuous (fun β : ℝ => ‖roughSum Y P ((v.2 : ℝ) / v.1 + β) -
          U1534.gaussS v.1 v.2 / (Nat.totient v.1 : ℂ) * T2 Y P β‖ ^ 2) :=
      (((block_cont_roughSum Y P).comp (continuous_const.add continuous_id)).sub
        (continuous_const.mul hT2)).norm.pow 2
    have hcard : (Finset.univ : Finset (DirichletCharacter ℂ v.1)).card = Nat.totient v.1 := by
      rw [Finset.card_univ, ← Nat.card_eq_fintype_card]
      exact DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ v.1
    have htot : ((Nat.totient v.1 : ℕ) : ℝ) ≤ P :=
      (Nat.cast_le.mpr (Nat.totient_le v.1)).trans hqP
    calc _ ≤ ∫ β in -((v.1 : ℝ) * (H / P))⁻¹..((v.1 : ℝ) * (H / P))⁻¹,
          ∑ χ : DirichletCharacter ℂ v.1,
            ‖∑ m ∈ squareWindow Y,
              (roughWeight (Y ^ (1 / 4 : ℝ) * P ^ (-2 : ℤ)) m * χ m -
                (if χ = 1 then ((Task556a.f2Weight (Y ^ (1 / 4 : ℝ) * P ^ (-2 : ℤ)) (m : ℝ) : ℝ) : ℂ)
                 else 0)) * fourier ((m ^ 2 : ℕ) : ℤ) (β : AddCircle (1 : ℝ))‖ ^ 2 := by
          refine intervalIntegral.integral_mono_on hr (hL.intervalIntegrable _ _)
            ((continuous_finsetSum _ fun χ _ => hW χ).intervalIntegrable _ _) ?_
          intro β _
          exact char_orthogonality_18 Y P v.1 v.2 hq1 hcop
            (fun m hm => hcopX v.1 (by omega) hqP m hm) β
      _ = ∑ χ : DirichletCharacter ℂ v.1, ∫ β in -((v.1 : ℝ) * (H / P))⁻¹..((v.1 : ℝ) * (H / P))⁻¹,
            ‖∑ m ∈ squareWindow Y,
              (roughWeight (Y ^ (1 / 4 : ℝ) * P ^ (-2 : ℤ)) m * χ m -
                (if χ = 1 then ((Task556a.f2Weight (Y ^ (1 / 4 : ℝ) * P ^ (-2 : ℤ)) (m : ℝ) : ℝ) : ℂ)
                 else 0)) * fourier ((m ^ 2 : ℕ) : ℤ) (β : AddCircle (1 : ℝ))‖ ^ 2 :=
          intervalIntegral.integral_finsetSum fun χ _ => (hW χ).intervalIntegrable _ _
      _ ≤ ∑ _χ : DirichletCharacter ℂ v.1, C1 * P ^ (-4 : ℤ) :=
          Finset.sum_le_sum fun χ _ => k1 X H hX1 hlo hhi v.1 hq1 hqP χ
      _ = (Nat.totient v.1 : ℝ) * (C1 * P ^ (-4 : ℤ)) := by
          rw [Finset.sum_const, hcard, nsmul_eq_mul]
      _ ≤ P * (C1 * P ^ (-4 : ℤ)) := by gcongr
  have hcardA := card_arcPairs_le hP1
  calc _ ≤ _ := k2 X H hX2 hlo hhi
    _ ≤ ∑ _v ∈ arcPairs P, P * (C1 * P ^ (-4 : ℤ)) := Finset.sum_le_sum harc
    _ = ((arcPairs P).card : ℝ) * (P * (C1 * P ^ (-4 : ℤ))) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (2 * P ^ 2) * (P * (C1 * P ^ (-4 : ℤ))) := by gcongr
    _ = 2 * C1 * P ^ (-1 : ℝ) := by
        rw [Real.rpow_neg_one, zpow_neg]
        field_simp
    _ ≤ 2 * C1 * P ^ (-(1 / 2 : ℝ)) :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hP1 (by norm_num))
          (by positivity)


#print axioms block_trig_continuous
#print axioms block_cont_roughSum
#print axioms mem_arcPairs_bounds
#print axioms arc_disjoint
#print axioms cover
#print axioms S2star_on_arc
#print axioms arc_eq_Icc
#print axioms arc_measurable
#print axioms cont_T2
#print axioms integral_bound
#print axioms eventually_big
#print axioms card_arcPairs_le

end LeanLab.KumchevLiu2007.BlockSplit628
