/-
Kumchev and Liu 2007, P0088 page 2 display 5, page 4 displays 13 and 15,
and pages 7 and 8 displays 29 to 31.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.KumchevLiu2007.ShorterResidueSquareEnergy889
import LeanLab.KumchevLiu2007.BlockSquareCorrection628
import LeanLab.KumchevLiu2007.PrincipalSemiprimeOffdiagonal889

namespace LeanLab.KumchevLiu2007.Task889

open Filter MeasureTheory Finset Task556a Task556d BlockSplit628
open scoped BigOperators
open private arc_disjoint arc_eq_Icc arc_measurable card_arcPairs_le cover mem_arcPairs_bounds
  from LeanLab.KumchevLiu2007.BlockSquareCorrection628

open Classical in
/-- Parseval over a period counts the supported rough-square frequencies. -/
theorem rough_square_parseval (Y P : ℝ) :
    (∫ α in (0 : ℝ)..1, ‖roughSum Y P α‖ ^ 2) =
      ((squareWindow Y).filter (fun m => ∀ p : ℕ, p.Prime → p ∣ m →
        Y ^ (1 / 4 : ℝ) * P ^ (-2 : ℤ) ≤ (p : ℝ))).card := by
  classical
  let t := (squareWindow Y).filter (fun m => ∀ p : ℕ, p.Prime → p ∣ m →
    Y ^ (1 / 4 : ℝ) * P ^ (-2 : ℤ) ≤ (p : ℝ))
  let k : ℕ ↪ ℕ := ⟨fun n => n ^ 2, by
    intro m n h
    exact (pow_left_inj₀ (Nat.zero_le m) (Nat.zero_le n) (by decide : 2 ≠ 0)).mp h⟩
  let S := t.map k
  let N := (⌊Real.sqrt Y⌋₊ + 1) ^ 2 + 1
  let a : ℕ → ℂ := fun n => if n ∈ S then 1 else 0
  have hsub : S ⊆ Finset.range N := by
    intro n hn
    obtain ⟨m, hm, rfl⟩ := Finset.mem_map.mp hn
    have hm' := Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hm).1).1
    apply Finset.mem_range.mpr
    exact Nat.lt_succ_of_le (Nat.pow_le_pow_left (Nat.le_of_lt hm') 2)
  have hfilter : (Finset.range N).filter (fun n => n ∈ S) = S := by
    ext n
    simp only [Finset.mem_filter]
    exact ⟨And.right, fun h => ⟨hsub h, h⟩⟩
  have hs (α : ℝ) : roughSum Y P α =
      ∑ n ∈ Finset.range N, a n * LeanLab.PNTPort.LargeSieve.e (n * α) := by
    rw [roughSum_eq_filtered_sum]
    change ∑ m ∈ t, fourier ((m ^ 2 : ℕ) : ℤ) (α : AddCircle (1 : ℝ)) = _
    simp_rw [fourier_nat_eq_e]
    rw [show (∑ m ∈ t, LeanLab.PNTPort.LargeSieve.e (((m ^ 2 : ℕ) : ℝ) * α)) =
      ∑ n ∈ S, LeanLab.PNTPort.LargeSieve.e (n * α) by
        rw [show S = t.map k by rfl, Finset.sum_map]
        rfl]
    rw [← hfilter, Finset.sum_filter]
    simp only [a, ite_mul, one_mul, zero_mul]
  have ha : (∑ n ∈ Finset.range N, ‖a n‖ ^ 2) = (t.card : ℝ) := by
    calc
      _ = ∑ n ∈ Finset.range N, if n ∈ S then (1 : ℝ) else 0 := by
        apply Finset.sum_congr rfl
        intro n hn
        by_cases h : n ∈ S <;> simp [a, h]
      _ = _ := by rw [← Finset.sum_filter, hfilter]; simp [S]
  have he := LeanLab.PNTPort.Gallagher.parseval a N
  simp_rw [← hs] at he
  rw [ha] at he
  have hp : Function.Periodic (fun α : ℝ => ‖roughSum Y P α‖ ^ 2) 1 := by
    intro α
    simp only [roughSum, AddCircle.coe_add_period]
  have hi := hp.intervalIntegral_add_eq (0 : ℝ) (-(1 / 2 : ℝ))
  norm_num at hi
  exact hi.trans he

open Classical in
/-- In the subroot regime most rough-square energy stays on the minor arcs.
The short kernel is at least two everywhere, so the kernel mass is at
least the rough-square cardinality for every center. -/
theorem kernel_mass_rough_subroot_lower {Y H P : ℝ} (β : ℝ)
    (hY : 0 ≤ Y) (hP : 1 ≤ P) (hH : 2 ≤ H) (hspace : H ≤ Real.sqrt Y)
    (hlarge : 2 * Real.pi ^ 2 * P ^ 3 ≤ H) :
    (((squareWindow Y).filter (fun m => ∀ p : ℕ, p.Prime → p ∣ m →
      Y ^ (1 / 4 : ℝ) * P ^ (-2 : ℤ) ≤ (p : ℝ))).card : ℝ) ≤ kernelMass Y H P β := by
  let I := Set.Ioc (0 : ℝ) 1
  let A := I ∩ majorArcs H P
  let J := I ∩ (majorArcs H P)ᶜ
  let f (α : ℝ) := ‖roughSum Y P α‖ ^ 2
  let c : ℕ → ℂ := roughWeight (Y ^ (1 / 4 : ℝ) * P ^ (-2 : ℤ))
  let good (m : ℕ) := ∀ p : ℕ, p.Prime → p ∣ m →
    Y ^ (1 / 4 : ℝ) * P ^ (-2 : ℤ) ≤ (p : ℝ)
  let t := (squareWindow Y).filter good
  let R := P / H
  let δ := H / (2 * P)
  have hH0 : 0 < H := by linarith
  have hP0 : 0 < P := by linarith
  have hQ : 2 * P < H / P := by
    apply (lt_div_iff₀ hP0).mpr
    have hPP : P ^ 2 ≤ P ^ 3 := by nlinarith [mul_nonneg (sq_nonneg P) (sub_nonneg.mpr hP)]
    have hπ : 1 < Real.pi ^ 2 := by nlinarith [Real.pi_gt_three]
    have hmul := mul_lt_mul_of_pos_right hπ (by positivity : 0 < 2 * P ^ 3)
    linarith
  have hQ1 : 1 < H / P := by linarith
  have hf : Continuous f := Eq33RouteB.continuous_roughSum_sq Y P
  have hfI : IntegrableOn f I := hf.integrableOn_Ioc
  have hf0 (α : ℝ) : 0 ≤ f α := sq_nonneg _
  have hms : MeasurableSet (majorArcs H P) := measurableSet_majorArcs H P
  have hmass : (∑ m ∈ squareWindow Y, ‖c m‖ ^ 2) = (t.card : ℝ) := by
    calc
      _ = ∑ m ∈ squareWindow Y, if good m then (1 : ℝ) else 0 := by
        apply Finset.sum_congr rfl
        intro m _
        simp only [c, roughWeight, good]
        split_ifs <;> simp
      _ = _ := by rw [← Finset.sum_filter]; simp [t]
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hδspace : δ ≤ Real.sqrt Y := by
    refine le_trans ?_ hspace
    dsimp [δ]
    rw [div_le_iff₀ (by positivity)]
    nlinarith [mul_nonneg hH0.le (sub_nonneg.mpr hP)]
  have hR : 0 ≤ R := by dsimp [R]; positivity
  have hδR : δ * R ≤ 1 / 2 := by
    dsimp [δ, R]
    apply le_of_eq
    field_simp
  have hlocal (γ : ℝ) : (∫ α in Set.Icc (γ + -R) (γ + R), f α) ≤
      Real.pi ^ 2 * P / (2 * H) * (t.card : ℝ) := by
    have he := square_window_local_energy (γ := γ) c hY hδ hδspace hR hδR
    change (∫ β in (-R)..R, f (γ + β)) ≤ _ at he
    rw [intervalIntegral.integral_comp_add_left f γ, hmass] at he
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith : γ + -R ≤ γ + R)]
    refine he.trans_eq ?_
    dsimp [δ]
    field_simp
    ring
  have hmajor : (∫ α in A, f α) ≤ (t.card : ℝ) / 2 := by
    have harc v (hv : v ∈ arcPairs P) :
        IntegrableOn f (arc (H / P) v) ∧
        (∫ α in arc (H / P) v, f α) ≤ Real.pi ^ 2 * P / (2 * H) * (t.card : ℝ) := by
      obtain ⟨hq, _, _, _⟩ := mem_arcPairs_bounds hP0.le hv
      let γ := (v.2 : ℝ) / v.1
      have hγ : ((v.1 : ℝ) * (H / P))⁻¹ ≤ R := by
        rw [show R = (H / P)⁻¹ by simp [R]]
        apply inv_anti₀ (by positivity)
        exact le_mul_of_one_le_left (by positivity) (by exact_mod_cast hq)
      rw [arc_eq_Icc (by positivity : 0 < H / P) hq]
      have hinc : Set.Icc (γ + -((v.1 : ℝ) * (H / P))⁻¹) (γ + ((v.1 : ℝ) * (H / P))⁻¹) ⊆
          Set.Icc (γ + -R) (γ + R) :=
        Set.Icc_subset_Icc (by linarith) (by linarith)
      exact ⟨hf.integrableOn_Icc, (setIntegral_mono_set hf.integrableOn_Icc
        (Filter.Eventually.of_forall hf0) hinc.eventuallyLE).trans (hlocal γ)⟩
    have hdisj : Set.Pairwise (↑(arcPairs P)) (Function.onFun Disjoint fun v => arc (H / P) v) := by
      intro v hv w hw hvw
      rw [Function.onFun, Set.disjoint_left]
      intro α ha hb
      exact hvw (arc_disjoint hP0.le hQ hv hw ha hb)
    have hs : A ⊆ ⋃ v ∈ arcPairs P, arc (H / P) v := by
      intro α ha
      obtain ⟨v, hv, hvα⟩ := cover hP0.le hQ1 ha.1 ha.2
      exact Set.mem_biUnion hv hvα
    calc
      _ ≤ ∫ α in ⋃ v ∈ arcPairs P, arc (H / P) v, f α :=
        setIntegral_mono_set ((integrableOn_finset_iUnion).mpr fun v hv => (harc v hv).1)
          (Filter.Eventually.of_forall hf0) hs.eventuallyLE
      _ = ∑ v ∈ arcPairs P, ∫ α in arc (H / P) v, f α :=
        integral_biUnion_finset _ (fun v _ => arc_measurable (H / P) v) hdisj
          (fun v hv => (harc v hv).1)
      _ ≤ ∑ _v ∈ arcPairs P, Real.pi ^ 2 * P / (2 * H) * (t.card : ℝ) :=
        sum_le_sum fun v hv => (harc v hv).2
      _ = (arcPairs P).card * (Real.pi ^ 2 * P / (2 * H) * t.card) := by simp
      _ ≤ 2 * P ^ 2 * (Real.pi ^ 2 * P / (2 * H) * t.card) :=
        mul_le_mul_of_nonneg_right (card_arcPairs_le hP) (by positivity)
      _ ≤ _ := by
        rw [show 2 * P ^ 2 * (Real.pi ^ 2 * P / (2 * H) * t.card) =
          (2 * Real.pi ^ 2 * P ^ 3 / H) * (t.card / 2) by ring]
        exact mul_le_of_le_one_left (by positivity) ((div_le_one hH0).mpr hlarge)
  have hfull : (∫ α in I, f α) = (t.card : ℝ) := by
    rw [← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    exact rough_square_parseval Y P
  have hsplit : (∫ α in A, f α) + (∫ α in J, f α) = ∫ α in I, f α := by
    have hdisj : Disjoint A J := Set.disjoint_left.mpr fun α ha hj => hj.2 ha.2
    rw [← setIntegral_union hdisj (measurableSet_Ioc.inter hms.compl)
      (hfI.mono_set Set.inter_subset_left) (hfI.mono_set Set.inter_subset_left)]
    have hu : A ∪ J = I := by
      dsimp [A, J]
      rw [← Set.inter_union_distrib_left, Set.union_compl_self, Set.inter_univ]
    rw [hu]
  have hk (α : ℝ) : 2 ≤ shortKernel H α β := by
    have hdist : dist (α : AddCircle (1 : ℝ)) (β : AddCircle (1 : ℝ)) ≤ 1 / 2 := by
      rw [dist_eq_norm]
      simpa only [abs_one] using AddCircle.norm_le_half_period 1
        (x := (α : AddCircle (1 : ℝ)) - (β : AddCircle (1 : ℝ))) (by norm_num)
    have hinv : H⁻¹ ≤ 1 / 2 := by
      simpa [one_div] using one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 2) hH
    unfold shortKernel
    convert inv_anti₀ (inv_pos.mpr hH0 |>.trans_le (le_max_left _ _)) (max_le hinv hdist) using 1
    norm_num
  have hJ : J ⊆ I := Set.inter_subset_left
  have hJm : MeasurableSet J := measurableSet_Ioc.inter hms.compl
  have hfm : IntegrableOn (fun α => f α * shortKernel H α β) I :=
    (hf.mul (Eq33RouteB.continuous_shortKernel hH0 β)).integrableOn_Ioc
  have hlower : 2 * (∫ α in J, f α) ≤ kernelMass Y H P β := by
    change _ ≤ ∫ α in J, f α * shortKernel H α β
    rw [← integral_const_mul]
    exact setIntegral_mono_on ((hfI.mono_set hJ).const_mul 2) (hfm.mono_set hJ)
      hJm fun α _ => by
        rw [mul_comm (2 : ℝ)]
        exact mul_le_mul_of_nonneg_left (hk α) (hf0 α)
  change (t.card : ℝ) ≤ kernelMass Y H P β
  linarith

/-- On the exact shorter residue at epsilon five sixths, the uniform
kernel majorant needed for the display 29 proof does not hold.
This is a lower bound for the kernel mass of the actual minor arcs. -/
theorem shorter_residue_minor_kernel_obstruction (A B C : ℝ)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 < C) :
    ∀ᶠ X : ℝ in atTop,
      let H := X ^ (1 / 3 : ℝ)
      let Y := windowY X (5 / 6)
      let P := Real.log X ^ B
      X ^ (1 - (5 / 6 : ℝ)) < H ∧ H ≤ X ∧ H ≤ Y ∧
        H < X ^ (7 / 18 + 5 / 6 : ℝ) ∧
        H < X ^ (7 / 18 + 5 / 6 : ℝ) * (Real.log X ^ (B + A)) ^ (-4 : ℤ) ∧
        (∀ η : ℝ, 0 < η → H < Y ^ (2 / 3 + η)) ∧
        ∀ β : ℝ, C * H / Real.log X ^ (3 * A) < kernelMass Y H P β := by
  obtain ⟨T, _, hT⟩ := F2981.S3RoughCorr.prime_top_slice_card_lower
  have hroot := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).eventually_ge_atTop T
  have hH₂ := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 3)).eventually_ge_atTop 2
  have hP₃ := Eq33RouteF.log_rpow_le_eventually (3 * B) (1 / 3) (1 / (2 * Real.pi ^ 2))
    (by norm_num) (by positivity)
  have hZ := Eq33RouteF.log_rpow_le_eventually 0 (1 / 4) (1 / 2) (by norm_num) (by norm_num)
  have hshort := Eq33RouteF.log_rpow_le_eventually (4 * (B + A)) (8 / 9) (1 / 2)
    (by norm_num) (by norm_num)
  have hmass := Eq33RouteF.log_rpow_le_eventually 1 (1 / 6) (1 / (16 * C))
    (by norm_num) (by positivity)
  filter_upwards [eventually_ge_atTop (3 : ℝ), hroot, hH₂, hP₃, hZ, hshort, hmass]
    with X hX hXT hH hPX hZ hshort hmass
  let H := X ^ (1 / 3 : ℝ)
  let L := Real.log X
  let P := L ^ B
  let R := Real.sqrt X
  have hY : windowY X (5 / 6) = X := by unfold windowY; norm_num
  rw [hY]
  have hX0 : 0 < X := by linarith
  have hX1 : 1 < X := by linarith
  have hL : 1 ≤ L := (Real.le_log_iff_exp_le hX0).mpr (Real.exp_one_lt_three.le.trans hX)
  have hL0 : 0 < L := by linarith
  have hP1 : 1 ≤ P := Real.one_le_rpow hL hB
  have hH0 : 0 < H := Real.rpow_pos_of_pos hX0 _
  have hR0 : 0 < R := Real.sqrt_pos.mpr hX0
  have hRT : T ≤ R := by simpa only [R, Real.sqrt_eq_rpow] using hXT
  have hHP : 2 * Real.pi ^ 2 * P ^ 3 ≤ H := by
    have hp : P ^ (3 : ℕ) = L ^ (3 * B) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hL0.le]
      simp [mul_comm]
    rw [hp, mul_comm, ← le_div_iff₀ (by positivity : 0 < 2 * Real.pi ^ 2)]
    simpa only [H, L, one_div_mul_eq_div] using hPX
  have hR_H : H ≤ R := by
    rw [show R = X ^ (1 / 2 : ℝ) by exact Real.sqrt_eq_rpow X]
    exact Real.rpow_le_rpow_of_exponent_le hX1.le (by norm_num)
  have hfits : H < X ^ (7 / 18 + 5 / 6 : ℝ) * (L ^ (B + A)) ^ (-4 : ℤ) := by
    have hp : (L ^ (B + A)) ^ (4 : ℕ) = L ^ (4 * (B + A)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hL0.le]
      simp [mul_comm]
    rw [zpow_neg, zpow_ofNat, ← div_eq_mul_inv, lt_div_iff₀ (by positivity), hp]
    calc
      _ ≤ H * (1 / 2 * X ^ (8 / 9 : ℝ)) := mul_le_mul_of_nonneg_left hshort hH0.le
      _ = 1 / 2 * X ^ (7 / 18 + 5 / 6 : ℝ) := by
        dsimp [H]
        rw [← mul_left_comm, ← Real.rpow_add hX0]
        norm_num
      _ < _ := by linarith [Real.rpow_pos_of_pos hX0 (7 / 18 + 5 / 6)]
  have hcut : X ^ (1 / 4 : ℝ) * P ^ (-2 : ℤ) ≤ R / 2 := by
    have hz : 1 ≤ 1 / 2 * X ^ (1 / 4 : ℝ) := by simpa using hZ
    have hPP : P ^ (-2 : ℤ) ≤ 1 := by
      rw [zpow_neg, zpow_ofNat]
      exact inv_le_one_of_one_le₀ (one_le_pow₀ hP1)
    calc
      _ ≤ X ^ (1 / 4 : ℝ) * 1 := mul_le_mul_of_nonneg_left hPP (by positivity)
      _ ≤ X ^ (1 / 4 : ℝ) * (1 / 2 * X ^ (1 / 4 : ℝ)) :=
        mul_le_mul_of_nonneg_left hz (by positivity)
      _ = _ := by
        dsimp [R]
        rw [← mul_left_comm, ← Real.rpow_add hX0, Real.sqrt_eq_rpow]
        norm_num
        ring
  have hXpow : H ≤ X := by
    conv_rhs => rw [← Real.rpow_one X]
    exact Real.rpow_le_rpow_of_exponent_le hX1.le (by norm_num)
  refine ⟨Real.rpow_lt_rpow_of_exponent_lt hX1 (by norm_num), hXpow, hXpow,
    Real.rpow_lt_rpow_of_exponent_lt hX1 (by norm_num), hfits,
    fun η hη => Real.rpow_lt_rpow_of_exponent_lt hX1 (by linarith), ?_⟩
  intro β
  classical
  let U := Nat.primesLE ⌊7 * R / 8⌋₊ \ Nat.primesLE ⌊3 * R / 4⌋₊
  let S := (squareWindow X).filter (fun m => ∀ p : ℕ, p.Prime → p ∣ m →
    X ^ (1 / 4 : ℝ) * P ^ (-2 : ℤ) ≤ (p : ℝ))
  have hUS : U ⊆ S := by
    intro m hm
    rcases Finset.mem_sdiff.mp hm with ⟨hm, hnot⟩
    obtain ⟨hmu, hmp⟩ := Nat.mem_primesLE.mp hm
    have hupper : (m : ℝ) ≤ 7 * R / 8 := (Nat.cast_le.mpr hmu).trans (Nat.floor_le (by positivity))
    have hlower : 3 * R / 4 < (m : ℝ) := by
      by_contra! h
      exact hnot (Nat.mem_primesLE.mpr ⟨Nat.le_floor h, hmp⟩)
    refine Finset.mem_filter.mpr ⟨?_, ?_⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr
        (Nat.lt_succ_of_le (Nat.le_floor (by linarith : (m : ℝ) ≤ R))),
        by linarith, by linarith⟩
    · intro p hp hpm
      have heq := (hmp.dvd_iff_eq hp.ne_one).mp hpm
      rw [← heq]
      exact hcut.trans (by linarith)
  have hcard : R / (8 * L) ≤ (S.card : ℝ) := by
    have ht := hT R hRT
    have hLR : Real.log R = L / 2 := Real.log_sqrt hX0.le
    rw [hLR, show 16 * (L / 2) = 8 * L by ring] at ht
    exact ht.trans (by exact_mod_cast Finset.card_le_card hUS)
  have hxpow : H * X ^ (1 / 6 : ℝ) = R := by
    dsimp [H, R]
    rw [← Real.rpow_add hX0, Real.sqrt_eq_rpow]
    norm_num
  have hreq : C * H < R / (8 * L) := by
    apply (lt_div_iff₀ (by positivity)).mpr
    have hm : (16 * C) * L ≤ X ^ (1 / 6 : ℝ) := by
      have hm' : L ≤ X ^ (1 / 6 : ℝ) / (16 * C) := by
        simpa only [L, Real.rpow_one, one_div_mul_eq_div] using hmass
      exact mul_comm L (16 * C) ▸ (le_div_iff₀ (by positivity)).mp hm'
    have ht := mul_le_mul_of_nonneg_left hm hH0.le
    rw [hxpow] at ht
    have : 0 < C * H * L := by positivity
    nlinarith only [ht, this]
  have hweak : C * H / L ^ (3 * A) ≤ C * H :=
    div_le_self (by positivity) (Real.one_le_rpow hL (by positivity))
  exact hweak.trans_lt (hreq.trans_le (hcard.trans
    (kernel_mass_rough_subroot_lower β hX0.le hP1 hH hR_H hHP)))

end LeanLab.KumchevLiu2007.Task889
