import LeanLab.ExceptionalSet.SPLIT_short_sums_exceptional1129
import LeanLab.ExceptionalSet.KnapowskiSplit1129H1

namespace LeanLab.ExceptionalSet.UpJ200.KnapowskiSec36Split1129
open Set Filter MeasureTheory DirichletCharacter Finset Metric Complex
open scoped Topology
theorem ks1129_leaf_knapowski_broad_window_824 : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (t : ℝ) (S : Finset ℂ),
      (∀ z ∈ S, z ≠ 1 ∧ -1 / 2 ≤ z.re ∧ z.re ≤ 1 ∧ |z.im - t| ≤ 1 / 2) →
      ∑ z ∈ S, (analyticOrderNatAt χ.LFunction z : ℝ) ≤ C * Real.log (q * (|t| + 2)) := by
  classical
  obtain ⟨A, hA, hwindow⟩ := LeanLab.Linnik.ExplicitFormula.zero_mult_unit_window
  have hlog : 0 < Real.log (4 / 3) := Real.log_pos (by norm_num)
  refine ⟨A + 4 / Real.log (4 / 3), by positivity, ?_⟩
  intro q hq χ t S hS
  let : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
  have hqpos : (0 : ℝ) < q := by exact_mod_cast NeZero.pos q
  have hcpos : (0 : ℝ) < χ.conductor := by exact_mod_cast Nat.pos_of_ne_zero χ.conductor_ne_zero
  let ψ := χ.primitiveCharacter
  let E := fun s : ℂ => ∏ p ∈ q.primeFactors, (1 - ψ (p : ZMod χ.conductor) * (p : ℂ) ^ (-s))
  have hE := ks1129_leaf_knapowski_induced_euler_count_824 (q := q) ψ t S (fun z hz => (hS z hz).2)
  let T := max 0 (|t| - 1 / 2)
  have ht : 0 ≤ T := le_max_left _ _
  have hT : T ≤ |t| := max_le (abs_nonneg _) (by linarith)
  let W := S.filter (fun z => ψ.LFunction z = 0)
  have hp := hwindow χ.conductor ψ χ.primitiveCharacter_isPrimitive T ht W (by
    intro z hz
    obtain ⟨hz, h0⟩ := Finset.mem_filter.mp hz
    obtain ⟨hne, hlow, _, him⟩ := hS z hz
    have habs := abs_le.mp ((abs_abs_sub_abs_le_abs_sub z.im t).trans him)
    exact ⟨⟨h0, hlow, hne⟩, max_le (abs_nonneg _) (by linarith), by
      linarith [le_max_right 0 (|t| - 1 / 2)]⟩)
  have hP : ∑ z ∈ S, (analyticOrderNatAt ψ.LFunction z : ℝ) ≤ A * Real.log (q * (|t| + 2)) := by
    have hsum : ∑ z ∈ S, (analyticOrderNatAt ψ.LFunction z : ℝ) =
        ∑ z ∈ W, (analyticOrderNatAt ψ.LFunction z : ℝ) := by
      symm
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro z hz hn
      have hne : ψ.LFunction z ≠ 0 := fun h => hn (Finset.mem_filter.mpr ⟨hz,h⟩)
      simp [analyticOrderNatAt, analyticOrderAt_eq_zero.mpr (Or.inr hne)]
    rw [hsum]
    refine hp.trans (mul_le_mul_of_nonneg_left (Real.log_le_log ?_ ?_) hA)
    · positivity
    · exact mul_le_mul (by exact_mod_cast Nat.le_of_dvd (NeZero.pos q) χ.conductor_dvd_level)
        (by linarith) (by linarith) (Nat.cast_nonneg _)
  have horder (z : ℂ) (hz : z ∈ S) : analyticOrderNatAt χ.LFunction z ≤
      analyticOrderNatAt ψ.LFunction z + analyticOrderNatAt E z := by
    have hne := (hS z hz).1
    have hL := LeanLab.Linnik.ExplicitFormula.analyticAt_LFunction ψ (s := z) (.inl hne)
    have hEa : AnalyticAt ℂ E z := by
      apply Finset.analyticAt_fun_prod
      intro p hp
      have hs := Complex.natCast_mem_slitPlane.mpr (Nat.prime_of_mem_primeFactors hp).ne_zero
      fun_prop
    have he : χ.LFunction =ᶠ[nhds z] ψ.LFunction * E := by
      filter_upwards [eventually_ne_nhds hne] with w hw
      simpa only [ψ, E, Pi.mul_apply, DirichletCharacter.changeLevel_primitiveCharacter] using
        DirichletCharacter.LFunction_changeLevel χ.conductor_dvd_level ψ (s := w) (.inr hw)
    simp only [analyticOrderNatAt, analyticOrderAt_congr he, analyticOrderAt_mul hL hEa]
    by_cases h1 : analyticOrderAt ψ.LFunction z = ⊤
    · simp [h1]
    by_cases h2 : analyticOrderAt E z = ⊤
    · simp [h2]
    exact (ENat.toNat_add h1 h2).le
  have he' : 4 * Real.log q / Real.log (4 / 3) ≤
      4 / Real.log (4 / 3) * Real.log (q * (|t| + 2)) := by
    rw [div_mul_eq_mul_div]
    apply div_le_div_of_nonneg_right _ hlog.le
    gcongr
    nlinarith [mul_nonneg (Nat.cast_nonneg q : (0 : ℝ) ≤ q) (abs_nonneg t)]
  rw [add_mul]
  calc
    _ ≤ ∑ z ∈ S, ((analyticOrderNatAt ψ.LFunction z : ℝ) + (analyticOrderNatAt E z : ℝ)) :=
      Finset.sum_le_sum fun z hz => by exact_mod_cast horder z hz
    _ ≤ _ := by rw [Finset.sum_add_distrib]; exact add_le_add hP (hE.trans he')


end LeanLab.ExceptionalSet.UpJ200.KnapowskiSec36Split1129

namespace LeanLab.ExceptionalSet.UpJ200.KnapowskiSec36Split1129
open Set Filter MeasureTheory DirichletCharacter Finset Metric Complex
open scoped Topology
theorem ks1129_leaf_knapowski_principal_order_824 {q : ℕ} [NeZero q] {s : ℂ}
    (hpos : 0 < s.re) (hne : s ≠ 1) : analyticOrderNatAt (1 : DirichletCharacter ℂ q).LFunction s = analyticOrderNatAt riemannZeta s ∧
      ((1 : DirichletCharacter ℂ q).LFunction s = 0 ↔ riemannZeta s = 0) := by
  let E := fun z : ℂ => ∏ p ∈ q.primeFactors, (1 - (p : ℂ) ^ (-z))
  have hE : AnalyticAt ℂ E s := by
    apply Finset.analyticAt_fun_prod
    intro p hp
    have hs := Complex.natCast_mem_slitPlane.mpr (Nat.prime_of_mem_primeFactors hp).ne_zero
    fun_prop
  have hunit : E s ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun p hp hz =>
    hpos.ne' (LeanLab.ExceptionalSet.UpJ200.PrincipalZeroFree1129.ks1129_euler_factor_zero_re1129
      (Nat.prime_of_mem_primeFactors hp).two_le hz))
  have he : (1 : DirichletCharacter ℂ q).LFunction =ᶠ[nhds s] E * riemannZeta := by
    filter_upwards [eventually_ne_nhds hne] with z hz
    exact DirichletCharacter.LFunctionTrivChar_eq_mul_riemannZeta hz
  have hζ : AnalyticAt ℂ riemannZeta s :=
    (differentiableOn_riemannZeta.analyticAt (isOpen_compl_singleton.mem_nhds hne))
  constructor
  · simp only [analyticOrderNatAt, analyticOrderAt_congr he, analyticOrderAt_mul hE hζ,
      hE.analyticOrderAt_eq_zero.mpr hunit, zero_add]
  · rw [he.eq_of_nhds, Pi.mul_apply, mul_eq_zero, or_iff_right hunit]


end LeanLab.ExceptionalSet.UpJ200.KnapowskiSec36Split1129

namespace LeanLab.ExceptionalSet.UpJ200.KnapowskiSec36Split1129
open Set Filter MeasureTheory DirichletCharacter Finset Metric Complex
open scoped Topology
theorem ks1129_leaf_knapowski_zeta_disc_824 : ∃ C : ℝ, 0 ≤ C ∧
    ∀ t r : ℝ, 0 < r → r ≤ 1 / 8 → ∀ S : Finset ℂ,
      (∀ z ∈ S, riemannZeta z = 0 ∧ ‖z - (1 + Complex.I * t)‖ ≤ r) →
      ∑ z ∈ S, (analyticOrderNatAt riemannZeta z : ℝ) ≤
        C * (1 + r * Real.log (1 + |t|)) := by
  classical
  obtain ⟨A, hA, hhi⟩ := LeanLab.Linnik.Decomp1532b2.local_zero_order_sum_zeta
  let K := Metric.closedBall (0 : ℂ) 4
  have hfin := (isCompact_closedBall (0 : ℂ) 4).inter_riemannZetaZeros_finite
  let V := ∑ z ∈ hfin.toFinset, (analyticOrderNatAt riemannZeta z : ℝ)
  have hV : 0 ≤ V := Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
  refine ⟨A + V, by linarith, ?_⟩
  intro t r hr hsmall S hS
  have hn : 0 ≤ r * Real.log (1 + |t|) :=
    mul_nonneg hr.le (Real.log_nonneg (by linarith [abs_nonneg t]))
  by_cases ht : 2 ≤ |t|
  · refine (hhi t r ht hr hsmall S hS).trans ?_
    have hl : Real.log |t| ≤ Real.log (1 + |t|) := Real.log_le_log (by linarith) (by linarith)
    exact mul_le_mul (by linarith) (by nlinarith [mul_le_mul_of_nonneg_left hl hr.le])
      (by nlinarith [mul_nonneg hr.le (Real.log_nonneg (show 1 ≤ |t| by linarith))]) (by linarith)
  · have hsub : S ⊆ hfin.toFinset := by
      intro z hz
      refine (Set.Finite.mem_toFinset hfin).mpr ⟨?_, (hS z hz).1⟩
      rw [Metric.mem_closedBall, dist_zero_right]
      have hnorm : ‖(1 : ℂ) + Complex.I * (t : ℂ)‖ ≤ 1 + |t| := by
        simpa [norm_mul] using norm_add_le (1 : ℂ) (Complex.I * (t : ℂ))
      linarith [norm_le_norm_sub_add z (1 + Complex.I * (t : ℂ)), (hS z hz).2]
    have hsV : ∑ z ∈ S, (analyticOrderNatAt riemannZeta z : ℝ) ≤ V :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.cast_nonneg _)
    exact hsV.trans (by nlinarith [mul_nonneg (add_nonneg hA hV) hn])


end LeanLab.ExceptionalSet.UpJ200.KnapowskiSec36Split1129

namespace LeanLab.ExceptionalSet.UpJ200.KnapowskiSec36Split1129
open Set Filter MeasureTheory DirichletCharacter Finset Metric Complex
open scoped Topology
theorem ks1129_leaf_knapowski_factor_square_824 : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (q : ℕ) [NeZero q] (ψ : DirichletCharacter ℂ q), 2 ≤ q → ∀ t ω : ℝ, 0 < ω →
    ∀ S : Finset ℂ, (∀ z ∈ S, ψ.LFunction z = 0 ∧ z ≠ 1 ∧ max (-1 / 2) (1 - 2 * ω) ≤ z.re ∧ |z.im - t| ≤ min ω (1 / 2)) →
      ∑ z ∈ S, (analyticOrderNatAt ψ.LFunction z : ℝ) ≤
        C * (1 + ω * Real.log (q * (1 + |t|))) := by
  obtain ⟨A, hA, hnon⟩ := LeanLab.Linnik.Decomp1532b2.local_zero_order_sum_nonprincipal
  obtain ⟨V, hV, hzeta⟩ := ks1129_leaf_knapowski_zeta_disc_824
  obtain ⟨K, hK, hBt⟩ := LeanLab.Linnik.ExplicitFormula.page_log_Bt_le
  obtain ⟨D, hD, hwindow⟩ := ks1129_leaf_knapowski_broad_window_824
  refine ⟨A * (1 + 3 * K) + 3 * V + 48 * D, by positivity, ?_⟩
  intro q hq ψ h2 t ω hω S hS
  have hlo (z : ℂ) (hz : z ∈ S) := (max_le_iff.mp (hS z hz).2.2.1)
  have him (z : ℂ) (hz : z ∈ S) := (le_min_iff.mp (hS z hz).2.2.2)
  let X : ℝ := q * (1 + |t|)
  have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast h2
  have hqX : (q : ℝ) ≤ X := by dsimp [X]; nlinarith [mul_nonneg (Nat.cast_nonneg q : (0 : ℝ) ≤ q) (abs_nonneg t)]
  have htX : 1 + |t| ≤ X := le_mul_of_one_le_left (by linarith [abs_nonneg t]) (by linarith)
  have hX : 2 ≤ X := hq2.trans hqX
  have hlog : 0 ≤ Real.log X := Real.log_nonneg (by linarith)
  have hprod : 0 ≤ ω * Real.log X := mul_nonneg hω.le hlog
  have hC1 : 0 ≤ A * (1 + 3 * K) := by positivity
  have absorb {B : ℝ} (hb : B ≤ A * (1 + 3 * K) + 3 * V + 48 * D) :
      B * (1 + ω * Real.log X) ≤ _ := mul_le_mul_of_nonneg_right hb (by linarith)
  have hright (z : ℂ) (hz : z ∈ S) : z.re < 1 := by
    by_contra! h
    exact ψ.LFunction_ne_zero_of_one_le_re (.inr (hS z hz).2.1) h (hS z hz).1
  by_cases hn : 3 * ω ≤ 1 / 8
  · have hdisc (z : ℂ) (hz : z ∈ S) : ‖z - (1 + Complex.I * t)‖ ≤ 3 * ω := by
      have h := Complex.norm_le_abs_re_add_abs_im (z - (1 + Complex.I * t))
      simp only [Complex.sub_re, Complex.add_re, Complex.one_re, Complex.I_mul_re, Complex.ofReal_im,
        neg_zero, add_zero, Complex.sub_im, Complex.add_im, Complex.one_im, Complex.I_mul_im,
        Complex.ofReal_re, zero_add, abs_of_nonpos (show z.re - 1 ≤ 0 by linarith [hright z hz])] at h
      linarith [(hlo z hz).2, (him z hz).1]
    by_cases hp : ψ = 1
    · subst ψ
      have hp' (z : ℂ) (hz : z ∈ S) :=
        ks1129_leaf_knapowski_principal_order_824 (q := q) (s := z)
          (by linarith [(hlo z hz).2]) (hS z hz).2.1
      have hsum := hzeta t (3 * ω) (by positivity) hn S (fun z hz =>
        ⟨(hp' z hz).2.mp (hS z hz).1, hdisc z hz⟩)
      have heq : ∑ z ∈ S, (analyticOrderNatAt (1 : DirichletCharacter ℂ q).LFunction z : ℝ) =
          ∑ z ∈ S, (analyticOrderNatAt riemannZeta z : ℝ) :=
        Finset.sum_congr rfl fun z hz => by rw [(hp' z hz).1]
      rw [heq]
      refine hsum.trans (le_trans ?_ (absorb (B := 3 * V) (by linarith)))
      have hl := Real.log_le_log (show 0 < 1 + |t| by positivity) htX
      nlinarith [mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hl hω.le) hV]
    · have hsum := hnon q ψ hp t (3 * ω) (by positivity) hn S (fun z hz =>
        ⟨(hS z hz).1, hdisc z hz⟩)
      have hk := hBt (q := q) (t := t) hX hqX (by linarith)
      refine hsum.trans (le_trans ?_ (absorb (B := A * (1 + 3 * K)) (by linarith)))
      calc
        _ ≤ A * ((1 + 3 * K) * (1 + ω * Real.log X)) := by
          apply mul_le_mul_of_nonneg_left _ hA
          nlinarith [mul_le_mul_of_nonneg_left hk hω.le]
        _ = _ := by ring
  · have hw := hwindow q ψ t S (fun z hz =>
      ⟨(hS z hz).2.1, (hlo z hz).1, (hright z hz).le,
        (him z hz).2⟩)
    refine hw.trans (le_trans ?_ (absorb (B := 48 * D) (by linarith)))
    have hXX : q * (|t| + 2) ≤ X ^ 2 := by
      have he : q * (|t| + 2) = X + q := by dsimp [X]; ring
      rw [he]; nlinarith [mul_nonneg (show 0 ≤ X by linarith) (show 0 ≤ X - 2 by linarith)]
    have hl := Real.log_le_log (by positivity) hXX
    rw [Real.log_pow] at hl
    norm_num at hl
    nlinarith [mul_le_mul_of_nonneg_left hl hD,
      mul_nonneg (show 0 ≤ 48 * ω - 2 by linarith) (mul_nonneg hD hlog)]


end LeanLab.ExceptionalSet.UpJ200.KnapowskiSec36Split1129

namespace LeanLab.ExceptionalSet.UpJ200.KnapowskiSec36Split1129
open Set Filter MeasureTheory DirichletCharacter Finset Metric Complex
open scoped Topology
theorem ks1129_leaf_knapowski_product_square_824 :
    let fKnap1129 {m : ℕ} [NeZero m] (χ₁ χ : DirichletCharacter ℂ m) (δ₁ : ℝ) (s : ℂ) : ℂ := (χ.LFunction s * (χ * χ₁).LFunction (s + (δ₁ : ℂ)));
    ∃ C : ℝ, 0 ≤ C ∧
    ∀ (q : ℕ) [NeZero q] (χ₁ χ : DirichletCharacter ℂ q) (β t ω : ℝ),
      2 ≤ q → χ ≠ 1 → β < 1 → 0 < ω → ∀ S : Finset ℂ,
      (∀ z ∈ S, z ≠ (β : ℂ) ∧ max (-1 / 2) (1 - 2 * ω) ≤ z.re ∧ |z.im - t| ≤ min ω (1 / 2)) →
        ∑ z ∈ S, (analyticOrderNatAt (fKnap1129 χ₁ χ (1 - β)) z : ℝ) ≤
          C * (1 + ω * Real.log (q * (1 + |t|))) := by
  intro fKnap1129
  classical
  obtain ⟨C, hC, hcount⟩ := ks1129_leaf_knapowski_factor_square_824
  refine ⟨2 * C, by positivity, ?_⟩
  intro q _ χ₁ χ β t ω hq hχ hβ hω S hS
  let d : ℂ := ((1 - β : ℝ) : ℂ)
  let ψ := χ * χ₁
  let b := C * (1 + ω * Real.log (q * (1 + |t|)))
  have hraw (ξ : DirichletCharacter ℂ q) (T : Finset ℂ)
      (hT : ∀ z ∈ T, (z ≠ 1 ∨ ξ ≠ 1) ∧ max (-1 / 2) (1 - 2 * ω) ≤ z.re ∧ |z.im - t| ≤ min ω (1 / 2)) :
      ∑ z ∈ T, (analyticOrderNatAt ξ.LFunction z : ℝ) ≤ b := by
    let W := T.filter (fun z => ξ.LFunction z = 0)
    have hz := hcount q ξ hq t ω hω W (by
      intro z hz
      obtain ⟨hz, h0⟩ := Finset.mem_filter.mp hz
      refine ⟨h0, ?_, (hT z hz).2⟩
      intro he
      exact ξ.LFunction_ne_zero_of_one_le_re (hT z hz).1.symm (by simp [he]) h0)
    refine le_trans (le_of_eq ?_) hz
    symm
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro z hz hn
    have hn' : ξ.LFunction z ≠ 0 := fun h => hn (Finset.mem_filter.mpr ⟨hz,h⟩)
    simp [analyticOrderNatAt, analyticOrderAt_eq_zero.mpr (Or.inr hn')]
  have h1 := hraw χ S (fun z hz => ⟨Or.inr hχ, (hS z hz).2⟩)
  let T := S.image (fun z : ℂ => z + d)
  have hne (z : ℂ) (hz : z ∈ S) : z + d ≠ 1 := by
    intro he
    apply (hS z hz).1
    dsimp [d] at he
    push_cast at he
    linear_combination he
  have h2 := hraw ψ T (by
    intro w hw
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hw
    refine ⟨Or.inl (hne z hz), ?_, ?_⟩
    · exact (hS z hz).2.1.trans (by dsimp [d]; linarith)
    · simpa [d] using (hS z hz).2.2)
  dsimp only [T] at h2
  rw [Finset.sum_image (fun a _ b _ h => add_right_cancel h)] at h2
  have hord (z : ℂ) (hz : z ∈ S) : analyticOrderNatAt (fKnap1129 χ₁ χ (1 - β)) z ≤
      analyticOrderNatAt χ.LFunction z + analyticOrderNatAt ψ.LFunction (z + d) := by
    have ha := (DirichletCharacter.differentiable_LFunction hχ).analyticAt z
    have hb := LeanLab.Linnik.ExplicitFormula.analyticAt_LFunction ψ (s := z+d) (.inl (hne z hz))
    have hc : AnalyticAt ℂ (fun z : ℂ => z + d) z := analyticAt_id.add analyticAt_const
    have hd : deriv (fun z : ℂ => z + d) z ≠ 0 := by simp
    have ho := analyticOrderAt_comp_of_deriv_ne_zero (f := ψ.LFunction) hc hd
    change (analyticOrderAt (χ.LFunction * (ψ.LFunction ∘ fun w : ℂ => w + d)) z).toNat ≤ _
    rw [analyticOrderAt_mul ha (hb.comp_of_eq hc rfl), ho]
    by_cases h : analyticOrderAt χ.LFunction z = ⊤
    · simp [h]
    by_cases h' : analyticOrderAt ψ.LFunction (z+d) = ⊤
    · simp [h']
    exact (ENat.toNat_add h h').le
  calc
    _ ≤ ∑ z ∈ S, ((analyticOrderNatAt χ.LFunction z : ℝ) + (analyticOrderNatAt ψ.LFunction (z+d) : ℝ)) :=
      Finset.sum_le_sum fun z hz => by exact_mod_cast hord z hz
    _ ≤ b + b := by rw [Finset.sum_add_distrib]; exact add_le_add h1 h2
    _ = _ := by dsimp [b]; ring


end LeanLab.ExceptionalSet.UpJ200.KnapowskiSec36Split1129

namespace LeanLab.ExceptionalSet.UpJ200.KnapowskiSec36Split1129
open Set Filter MeasureTheory DirichletCharacter Finset Metric Complex
open scoped Topology
theorem ks1129_leaf_knapowski_box_mass_824 :
    let lamKnap1129 (m : ℕ) (ρ : ℂ) : ℝ := ((1 - ρ.re) * Real.log (m * (1 + |ρ.im|)));
    let boxHeight824 (ρ : ℂ) (side : Bool) (j : ℕ) : ℝ := (ρ.im + (if side then 1 else -1) * ((j : ℝ) + 1 / 2) * (1-ρ.re));
    let farBoxIndex824 (ρ z : ℂ) : Bool × ℕ × ℕ := ((decide (ρ.im ≤ z.im), ⌊(ρ.re-z.re) / (1-ρ.re)⌋₊,
    ⌊|z.im-ρ.im| / (1-ρ.re)⌋₊));
    let fKnap1129 {m : ℕ} [NeZero m] (χ₁ χ : DirichletCharacter ℂ m) (δ₁ : ℝ) (s : ℂ) : ℂ := (χ.LFunction s * (χ * χ₁).LFunction (s + (δ₁ : ℂ)));
    let zerosKnap1129 {m : ℕ} [NeZero m] (χ₁ χ : DirichletCharacter ℂ m) (β₁ : ℝ) : Set ℂ := ({z | z ≠ (β₁ : ℂ) ∧ -1 / 2 < z.re ∧ fKnap1129 χ₁ χ (1 - β₁) z = 0});
    ∃ C : ℝ, 0 ≤ C ∧
    ∀ (q : ℕ) [NeZero q] (χ₁ χ : DirichletCharacter ℂ q) (β : ℝ) (ρ : ℂ),
      2 ≤ q → χ ≠ 1 → β < 1 → 1 / 2 ≤ ρ.re → ρ.re < 1 → ∀ s i j (S : Finset ℂ),
      (∀ z ∈ S, z ∈ zerosKnap1129 χ₁ χ β ∧ farBoxIndex824 ρ z = (s,i,j)) →
      ∑ z ∈ S, (analyticOrderNatAt (fKnap1129 χ₁ χ (1-β)) z : ℝ) ≤
        C * ((i : ℝ)+2) * ((j : ℝ)+2) * (1 + lamKnap1129 q ρ) := by
  intro lamKnap1129 boxHeight824 farBoxIndex824 fKnap1129 zerosKnap1129
  obtain ⟨C, hC, hcount⟩ := ks1129_leaf_knapowski_product_square_824
  refine ⟨C,hC,?_⟩
  intro q _ χ₁ χ β ρ hq hχ hβ hlo hhi s i j S hS
  let δ := 1 - ρ.re
  let ω := ((i : ℝ)+2)*δ/2
  have hδ : 0 < δ := sub_pos.mpr hhi
  have hω : 0 < ω := by dsimp [ω]; positivity
  have h := hcount q χ₁ χ β (boxHeight824 ρ s j) ω hq hχ hβ hω S (by
    intro z hz
    obtain ⟨⟨hβz,hxz,_⟩, hidx⟩ := hS z hz
    obtain ⟨hx, hy, _, _, _⟩ := ks1129_leaf_knapowski_box_location_824 hhi hidx
    refine ⟨hβz, max_le hxz.le ?_, le_min ?_ ?_⟩
    · dsimp [ω,δ]; linarith
    · dsimp [ω,δ]; nlinarith [mul_nonneg (Nat.cast_nonneg i : (0:ℝ) ≤ i) hδ.le]
    · linarith)
  have hl := ks1129_leaf_knapowski_box_log_824 hq ρ hlo hhi s j
  have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hlog : 0 ≤ Real.log (q * (1 + |ρ.im|)) := Real.log_nonneg
    (by nlinarith [mul_nonneg (Nat.cast_nonneg q : (0:ℝ) ≤ q) (abs_nonneg ρ.im)])
  have hpos : 0 ≤ (i+2 : ℝ)*(j+2 : ℝ) * (δ * Real.log (q * (1 + |ρ.im|))) := by positivity
  refine h.trans ?_
  rw [show C * ((i:ℝ)+2) * ((j:ℝ)+2) * (1 + lamKnap1129 q ρ) =
      C * (((i:ℝ)+2) * ((j:ℝ)+2) * (1 + δ * Real.log (q * (1 + |ρ.im|)))) by unfold lamKnap1129; dsimp [δ]; ring]
  apply mul_le_mul_of_nonneg_left _ hC
  have hb := mul_le_mul_of_nonneg_left hl hω.le
  dsimp [ω] at hb ⊢
  nlinarith [mul_nonneg (Nat.cast_nonneg i : (0 : ℝ) ≤ i) (Nat.cast_nonneg j : (0 : ℝ) ≤ j),
    Nat.cast_nonneg i (α := ℝ), Nat.cast_nonneg j (α := ℝ)]


end LeanLab.ExceptionalSet.UpJ200.KnapowskiSec36Split1129

namespace LeanLab.ExceptionalSet.UpJ200.KnapowskiSec36Split1129
open Set Filter MeasureTheory DirichletCharacter Finset Metric Complex
open scoped Topology
theorem ks1129_leaf_knapowski_left_power_824 {α δ i J : ℝ} (hα : 1 < α) (hδ : 0 < δ)
    (hi : 0 ≤ i) (hJ : 1 ≤ J) {w : ℂ} (hx : w.re ≤ -i * δ) (hd : J * δ ≤ ‖w‖)
    {r : ℕ} (hr : 3 ≤ r) :
    let kerKnap1129 (A B : ℝ) (w : ℂ) : ℂ := (Complex.exp (A * w) * ((Complex.exp (B * w) - Complex.exp (-(B * w))) / (2 * B * w)));
    ‖kerKnap1129 (2 * (α / δ)) (α / δ) w‖ ^ r ≤
      Real.exp (-i) / (α ^ r * J ^ 3) := by
  intro kerKnap1129
  have hj : 0 < J := by linarith
  have ha : 0 < α := by linarith
  have h := pow_le_pow_left₀ (norm_nonneg _) (ks1129_leaf_knapowski_left_box_824 ha hδ hi hj hx hd) r
  rw [div_pow, mul_pow, ← Real.exp_nat_mul] at h
  have hr' : (1 : ℝ) ≤ r := by exact_mod_cast (show 1 ≤ r by omega)
  have he : (r : ℝ) * (-α * i) ≤ -i := by
    have hh : 1 ≤ (r : ℝ) * α := one_le_mul_of_one_le_of_one_le hr' hα.le
    nlinarith [mul_nonneg hi (sub_nonneg.mpr hh)]
  refine h.trans (div_le_div₀ (Real.exp_pos _).le (Real.exp_le_exp.mpr he) (by positivity) ?_)
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hJ hr) (by positivity)


end LeanLab.ExceptionalSet.UpJ200.KnapowskiSec36Split1129

namespace LeanLab.ExceptionalSet.UpJ200.KnapowskiSec36Split1129
open Set Filter MeasureTheory DirichletCharacter Finset Metric Complex
open scoped Topology
theorem ks1129_leaf_knapowski_right_box_824 {B x y : ℝ} (hB : 0 < B) (hy : 0 < y)
    {w : ℂ} (hx : 0 ≤ w.re) (hx' : w.re ≤ x) (hd : y ≤ |w.im|) :
    let kerKnap1129 (A B : ℝ) (w : ℂ) : ℂ := (Complex.exp (A * w) * ((Complex.exp (B * w) - Complex.exp (-(B * w))) / (2 * B * w)));
    ‖kerKnap1129 (2 * B) B w‖ ≤ Real.exp (3 * B * x) / (B * y) := by
  intro kerKnap1129
  have h1 := ks1129_leaf_knapowski_kernel_envelope_824 B hB w
  change ‖kerKnap1129 (2 * B) B w‖ ≤ _ at h1
  rw [abs_of_nonneg (mul_nonneg hB.le hx)] at h1
  refine h1.trans (div_le_div₀ (Real.exp_pos _).le (Real.exp_le_exp.mpr ?_) (mul_pos hB hy) ?_)
  · nlinarith [mul_le_mul_of_nonneg_left hx' hB.le]
  · exact mul_le_mul_of_nonneg_left (hd.trans (Complex.abs_im_le_norm w)) hB.le


end LeanLab.ExceptionalSet.UpJ200.KnapowskiSec36Split1129

namespace LeanLab.ExceptionalSet.UpJ200.KnapowskiSec36Split1129
open Set Filter MeasureTheory DirichletCharacter Finset Metric Complex
open scoped Topology
theorem ks1129_leaf_knapowski_right_power_824 {α δ J c : ℝ} (hα : 0 < α) (hδ : 0 < δ)
    (hJ : 1 ≤ J) (hc : 0 ≤ c) {w : ℂ} (hx : 0 ≤ w.re) (hx' : w.re ≤ δ)
    (hy : J * δ ≤ |w.im|) {r : ℕ} (hr : 12 ≤ r)
    (hreg : 3 * (α / δ) * w.re * r ≤ c ∨ Real.exp (4 * α) ≤ J) :
    let kerKnap1129 (A B : ℝ) (w : ℂ) : ℂ := (Complex.exp (A * w) * ((Complex.exp (B * w) - Complex.exp (-(B * w))) / (2 * B * w)));
    ‖kerKnap1129 (2 * (α / δ)) (α / δ) w‖ ^ r ≤
      Real.exp c / (α ^ r * J ^ 3) := by
  intro kerKnap1129
  have hB : 0 < α / δ := div_pos hα hδ
  have hj : 0 < J := by linarith
  have he := ks1129_leaf_knapowski_right_box_824 hB (mul_pos hj hδ) hx le_rfl hy
  have hh : α / δ * (J * δ) = α * J := by field_simp
  rw [hh] at he
  have h := pow_le_pow_left₀ (norm_nonneg _) he r
  rw [div_pow, mul_pow, ← Real.exp_nat_mul] at h
  rcases hreg with hb | hb
  · apply h.trans
    refine div_le_div₀ (Real.exp_pos _).le (Real.exp_le_exp.mpr (by linarith)) (by positivity) ?_
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hJ (by omega : 3 ≤ r)) (by positivity)
  · have hr' : (12 : ℝ) ≤ r := by exact_mod_cast hr
    have hmul : α / δ * w.re ≤ α := by
      simpa [div_mul_cancel₀ _ hδ.ne'] using mul_le_mul_of_nonneg_left hx' hB.le
    have hh' : (r : ℝ) * (3 * (α / δ) * w.re) ≤ ((r - 3 : ℕ) : ℝ) * (4 * α) := by
      rw [Nat.cast_sub (by omega : 3 ≤ r)]
      norm_num
      nlinarith [mul_le_mul_of_nonneg_left hmul (show (0 : ℝ) ≤ r by positivity),
        mul_nonneg hα.le (sub_nonneg.mpr hr')]
    have hpow : Real.exp ((r : ℝ) * (3 * (α / δ) * w.re)) ≤ J ^ (r - 3) := by
      refine (Real.exp_le_exp.mpr hh').trans ?_
      rw [Real.exp_nat_mul]
      exact pow_le_pow_left₀ (Real.exp_pos _).le hb _
    have hjr : J ^ r = J ^ (r - 3) * J ^ 3 := by
      rw [← pow_add, Nat.sub_add_cancel (by omega)]
    apply h.trans
    rw [div_le_div_iff₀ (by positivity) (by positivity), hjr]
    have hc' : 1 ≤ Real.exp c := Real.one_le_exp hc
    calc
      _ ≤ J ^ (r - 3) * (α ^ r * J ^ 3) :=
        mul_le_mul_of_nonneg_right hpow (by positivity)
      _ = 1 * (α ^ r * (J ^ (r - 3) * J ^ 3)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hc' (by positivity)


end LeanLab.ExceptionalSet.UpJ200.KnapowskiSec36Split1129

namespace LeanLab.ExceptionalSet.UpJ200.KnapowskiSec36Split1129
open Set Filter MeasureTheory DirichletCharacter Finset Metric Complex
open scoped Topology
theorem ks1129_leaf_knapowski_far_coefficient_824 :
    let nearQKnap1129 (ρ : ℂ) : Set ℂ := ({z | |z.im - ρ.im| ≤ 1 - ρ.re ∧ 1 - 2 * (1 - ρ.re) ≤ z.re ∧ z.re ≤ 1});
    let farBoxIndex824 (ρ z : ℂ) : Bool × ℕ × ℕ := ((decide (ρ.im ≤ z.im), ⌊(ρ.re-z.re) / (1-ρ.re)⌋₊,
    ⌊|z.im-ρ.im| / (1-ρ.re)⌋₊));
    let kerKnap1129 (A B : ℝ) (w : ℂ) : ℂ := (Complex.exp (A * w) * ((Complex.exp (B * w) - Complex.exp (-(B * w))) / (2 * B * w)));
    let aKnap1129 (α : ℝ) (ρ z : ℂ) : ℂ := (if z = ρ then 1 else kerKnap1129 (2 * α / (1 - ρ.re)) (α / (1 - ρ.re)) (z - ρ));
    ∀ {α c : ℝ} (hα : 1 < α) (hc : 0 ≤ c)
    {ρ z : ℂ} (hlo : 1/2 ≤ ρ.re) (hhi : ρ.re < 1) (hz1 : z.re ≤ 1)
    (hz : z ∉ nearQKnap1129 ρ) {r : ℕ} (hr : 12 ≤ r)
    (hreg : ρ.re ≤ z.re → |z.im-ρ.im| ≤ Real.exp (4*α) →
      3 * (α/(1-ρ.re)) * (z.re-ρ.re) * r ≤ c), let p := farBoxIndex824 ρ z
    ‖aKnap1129 α ρ z‖^r ≤ (Real.exp c / α^r) * Real.exp (-(p.2.1 : ℝ)) /
      max 1 (p.2.2 : ℝ)^3 := by
  intro nearQKnap1129 farBoxIndex824 kerKnap1129 aKnap1129 α c hα hc ρ z hlo hhi hz1 hz r hr hreg
  intro p
  generalize heidx : p = pp
  obtain ⟨s,i,j⟩ := pp
  let δ := 1 - ρ.re
  let w := z-ρ
  let J : ℝ := max 1 (j : ℝ)
  have hδ : 0 < δ := sub_pos.mpr hhi
  have hJ : 1 ≤ J := le_max_left _ _
  have hb := ks1129_leaf_knapowski_box_location_824 hhi heidx
  have hy : (j : ℝ)*δ ≤ |w.im| := hb.2.2.1
  have hy' : |w.im| < ((j : ℝ)+1)*δ := hb.2.2.2.1
  have hsep : δ ≤ |w.im| ∨ δ ≤ -w.re := by
    by_contra! h
    apply hz
    change |w.im| ≤ δ ∧ 1 - 2*δ ≤ z.re ∧ z.re ≤ 1
    exact ⟨h.1.le, by dsimp [w,δ] at h ⊢; linarith, hz1⟩
  have hn : δ ≤ ‖w‖ := hsep.elim (fun h => h.trans (Complex.abs_im_le_norm _))
    (fun h => h.trans ((neg_le_abs _).trans (Complex.abs_re_le_norm _)))
  have hn' : J*δ ≤ ‖w‖ := by
    rw [show J = max 1 (j:ℝ) from rfl, max_mul_of_nonneg _ _ hδ.le, one_mul]
    exact max_le hn (hy.trans (Complex.abs_im_le_norm _))
  have hne : z ≠ ρ := by
    intro h; apply hz
    subst z
    change |ρ.im-ρ.im| ≤ 1-ρ.re ∧ 1-2*(1-ρ.re) ≤ ρ.re ∧ ρ.re ≤ 1
    exact ⟨by rw [sub_self, abs_zero]; linarith, by linarith, hhi.le⟩
  have hA : 2 * α / (1-ρ.re) = 2 * (α/δ) := by dsimp [δ]; ring
  unfold aKnap1129; rw [ if_neg hne,  hA]
  change ‖kerKnap1129 (2*(α/δ)) (α/δ) w‖ ^ r ≤ _ * Real.exp (-(i:ℝ)) / J^3
  by_cases hx : w.re ≤ 0
  · have hleft : w.re ≤ -(i:ℝ)*δ := by
      by_cases hi : i = 0
      · simpa [hi] using hx
      · have h := hb.2.2.2.2 (Nat.pos_of_ne_zero hi)
        dsimp [w,δ]; linarith
    have h := ks1129_leaf_knapowski_left_power_824 hα hδ (Nat.cast_nonneg i) hJ hleft hn' (by omega : 3≤r)
    refine h.trans ?_
    have he : 1 ≤ Real.exp c := Real.one_le_exp hc
    have hp : 0 ≤ Real.exp (-(i:ℝ)) / (α^r * J^3) := by positivity
    calc
      _ ≤ Real.exp c * (Real.exp (-(i:ℝ)) / (α^r * J^3)) := le_mul_of_one_le_left hp he
      _ = _ := by ring
  · have hpos : 0 < w.re := lt_of_not_ge hx
    have hi : i = 0 := by
      by_contra hi
      have h := hb.2.2.2.2 (Nat.pos_of_ne_zero hi)
      have hnn := mul_nonneg (Nat.cast_nonneg i : (0:ℝ) ≤ i) hδ.le
      dsimp [w,δ] at hpos hnn; linarith
    have hym : δ ≤ |w.im| := hsep.resolve_right (by linarith)
    have hyJ : J*δ ≤ |w.im| := by
      rw [show J = max 1 (j : ℝ) from rfl, max_mul_of_nonneg _ _ hδ.le, one_mul]
      exact max_le hym hy
    have hright : w.re ≤ δ := by dsimp [w,δ]; linarith
    have hrgn : 3 * (α / δ) * w.re * r ≤ c ∨ Real.exp (4*α) ≤ J := by
      by_cases ht : |w.im| ≤ Real.exp (4*α)
      · exact Or.inl (hreg (by dsimp [w] at hpos; linarith) ht)
      · apply Or.inr
        have he : 1 ≤ Real.exp (4*α) := Real.one_le_exp (by linarith)
        refine le_trans ?_ (le_max_right 1 (j:ℝ))
        have hhalf : δ ≤ 1/2 := by dsimp [δ]; linarith
        nlinarith [mul_nonneg (show 0 ≤ (j:ℝ)+1 by positivity) (sub_nonneg.mpr hhalf)]
    have h := ks1129_leaf_knapowski_right_power_824 (by linarith : 0 < α) hδ hJ hc hpos.le hright hyJ hr hrgn
    simpa only [hi, Nat.cast_zero, neg_zero, Real.exp_zero, mul_one, div_div] using h


end LeanLab.ExceptionalSet.UpJ200.KnapowskiSec36Split1129

namespace LeanLab.ExceptionalSet.UpJ200.KnapowskiSec36Split1129
open Set Filter MeasureTheory DirichletCharacter Finset Metric Complex
open scoped Topology
theorem ks1129_leaf_knapowski_near_finite_824 {m : ℕ} [NeZero m] (χ₁ χ : DirichletCharacter ℂ m)
    {β : ℝ} (hχ : χ ≠ 1) (hβ : β < 1) (ρ : ℂ) :
    let nearQKnap1129 (ρ : ℂ) : Set ℂ := ({z | |z.im - ρ.im| ≤ 1 - ρ.re ∧ 1 - 2 * (1 - ρ.re) ≤ z.re ∧ z.re ≤ 1});
    let fKnap1129 {m : ℕ} [NeZero m] (χ₁ χ : DirichletCharacter ℂ m) (δ₁ : ℝ) (s : ℂ) : ℂ := (χ.LFunction s * (χ * χ₁).LFunction (s + (δ₁ : ℂ)));
    let zerosKnap1129 {m : ℕ} [NeZero m] (χ₁ χ : DirichletCharacter ℂ m) (β₁ : ℝ) : Set ℂ := ({z | z ≠ (β₁ : ℂ) ∧ -1 / 2 < z.re ∧ fKnap1129 χ₁ χ (1 - β₁) z = 0});
    (zerosKnap1129 χ₁ χ β ∩ nearQKnap1129 ρ).Finite := by
  intro nearQKnap1129 fKnap1129 zerosKnap1129
  classical
  let d : ℂ := ((1 - β : ℝ) : ℂ)
  let ψ := χ * χ₁
  let H := fun z : ℂ => if ψ = 1 then DirichletCharacter.LFunctionTrivChar₁ m (z + d)
    else ψ.LFunction (z + d)
  have hD : Differentiable ℂ H := by
    by_cases h : ψ = 1
    · simp only [H, if_pos h]
      exact (DirichletCharacter.differentiable_LFunctionTrivChar₁ m).comp (differentiable_id.add_const d)
    · simp only [H, if_neg h]
      exact (DirichletCharacter.differentiable_LFunction h).comp (differentiable_id.add_const d)
  have hright : 1 < ((2 : ℂ) + d).re := by dsimp [d]; linarith
  have hne : (2 : ℂ) + d ≠ 1 := by intro h; simpa [h] using hright
  have hH : H 2 ≠ 0 := by
    by_cases h : ψ = 1
    · simp only [H, h, ite_true, DirichletCharacter.LFunctionTrivChar₁, Function.update_of_ne hne]
      exact mul_ne_zero (sub_ne_zero.mpr hne)
        (DirichletCharacter.LFunction_ne_zero_of_one_le_re _ (.inr hne) hright.le)
    · simpa [H, h] using DirichletCharacter.LFunction_ne_zero_of_one_le_re ψ (.inr hne) hright.le
  let g := fun z : ℂ => χ.LFunction z * H z
  have hg : AnalyticOnNhd ℂ g Set.univ := fun z _ =>
    ((DirichletCharacter.differentiable_LFunction hχ).mul hD).analyticAt z
  have h2 : g 2 ≠ 0 := mul_ne_zero
    (DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (.inl hχ) (by norm_num)) hH
  let K := Complex.reProdIm (Set.Icc (1 - 2 * (1 - ρ.re)) 1)
    (Set.Icc (ρ.im - (1 - ρ.re)) (ρ.im + (1 - ρ.re)))
  have hK : IsCompact K := isCompact_Icc.reProdIm isCompact_Icc
  have hf := hK.finite_sdiff_of_mem_codiscreteWithin
    (Filter.codiscreteWithin_mono (Set.subset_univ _) (hg.preimage_zero_mem_codiscrete h2))
  apply hf.subset
  intro z hz
  obtain ⟨⟨hzβ, _, hz0⟩, him, hlo, hup⟩ := hz
  refine ⟨⟨⟨hlo, hup⟩, ?_⟩, ?_⟩
  · obtain ⟨a,b⟩ := abs_le.mp him
    exact ⟨by linarith, by linarith⟩
  · have hzd : z + d ≠ 1 := by
      intro he
      apply hzβ
      dsimp [d] at he
      push_cast at he
      linear_combination he
    change ¬ g z ∈ ({0} : Set ℂ)ᶜ
    simp only [Set.mem_compl_iff, Set.mem_singleton_iff, not_not]
    obtain ha | hb := mul_eq_zero.mp hz0
    · exact mul_eq_zero_of_left ha _
    · apply mul_eq_zero_of_right
      by_cases h : ψ = 1
      · change ψ.LFunction (z + d) = 0 at hb
        rw [h] at hb
        simp [H, h, DirichletCharacter.LFunctionTrivChar₁, Function.update_of_ne hzd, hb]
      · change ψ.LFunction (z + d) = 0 at hb
        simpa only [H, if_neg h] using hb


end LeanLab.ExceptionalSet.UpJ200.KnapowskiSec36Split1129

namespace LeanLab.ExceptionalSet.UpJ200.KnapowskiSec36Split1129
open Set Filter MeasureTheory DirichletCharacter Finset Metric Complex
open scoped Topology
theorem ks1129_leaf_knapowski_box_series_824 : Summable (fun p : Bool × ℕ × ℕ => ((p.2.1 : ℝ) + 2) * Real.exp (-(p.2.1 : ℝ)) *
      (((p.2.2 : ℝ) + 2) / max 1 (p.2.2 : ℝ) ^ 3)) := by
  let a := fun i : ℕ => ((i : ℝ) + 2) * Real.exp (-(i : ℝ))
  let b := fun j : ℕ => ((j : ℝ) + 2) / max 1 (j : ℝ) ^ 3
  have he : ‖Real.exp (-1)‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_lt_one_iff]; norm_num
  have ha : Summable a := by
    have hh := (summable_pow_mul_geometric_of_norm_lt_one 1 he).add
      ((summable_geometric_of_norm_lt_one he).mul_left 2)
    refine hh.congr (fun i => ?_)
    dsimp [a]
    rw [← Real.exp_nat_mul]
    simp only [pow_one, mul_neg, mul_one]
    ring
  have hb : Summable b := by
    apply (summable_nat_add_iff 1).mp
    have hs := (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < 2))
    refine (hs.mul_left (3 : ℝ)).of_nonneg_of_le (fun j => by dsimp [b]; positivity) ?_
    intro j
    dsimp [b]
    push_cast
    rw [max_eq_right (by linarith [Nat.cast_nonneg j (α := ℝ)] : 1 ≤ (j : ℝ)+1)]
    have hj : 0 < (j : ℝ)+1 := by positivity
    field_simp
    nlinarith [mul_nonneg (Nat.cast_nonneg j : (0:ℝ) ≤ j) (sq_nonneg ((j:ℝ)+1))]
  have htwo : Summable (fun ij : ℕ × ℕ => a ij.1 * b ij.2) := by
    apply (summable_prod_of_nonneg (fun ij => by dsimp [a,b]; positivity)).mpr
    refine ⟨fun i => hb.mul_left (a i), ?_⟩
    simp only [tsum_mul_left]
    exact ha.mul_right _
  apply (summable_prod_of_nonneg (fun p => by positivity)).mpr
  exact ⟨fun _ => htwo, (hasSum_fintype _).summable⟩


end LeanLab.ExceptionalSet.UpJ200.KnapowskiSec36Split1129

namespace LeanLab.ExceptionalSet.UpJ200.KnapowskiSec36Split1129
open Set Filter MeasureTheory DirichletCharacter Finset Metric Complex
open scoped Topology
theorem ks1129_leaf_knapowski_sum_boxes_824 {Z : Set ℂ} (idx : ℂ → Bool × ℕ × ℕ)
    (m k : ℂ → ℝ) (hm : ∀ z, 0 ≤ m z) (hk : ∀ z, 0 ≤ k z)
    {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hcount : ∀ s i j (T : Finset ℂ), (∀ z ∈ T, z ∈ Z ∧ idx z = (s,i,j)) →
      ∑ z ∈ T, m z ≤ A * ((i:ℝ)+2) * ((j:ℝ)+2))
    (hpoint : ∀ z ∈ Z, k z ≤ B * Real.exp (-( (idx z).2.1 : ℝ)) / max 1 ((idx z).2.2 : ℝ)^3) : Summable (Z.indicator (fun z => m z * k z)) ∧
    ∑' z, Z.indicator (fun z => m z * k z) z ≤ A * B *
      ∑' p : Bool × ℕ × ℕ, ((p.2.1 : ℝ)+2) * Real.exp (-(p.2.1 : ℝ)) *
        (((p.2.2 : ℝ)+2) / max 1 (p.2.2 : ℝ)^3) := by
  classical
  let g := fun p : Bool × ℕ × ℕ => ((p.2.1 : ℝ)+2) * Real.exp (-(p.2.1 : ℝ)) *
    (((p.2.2 : ℝ)+2) / max 1 (p.2.2 : ℝ)^3)
  have hg : ∀ p, 0 ≤ g p := fun p => by dsimp [g]; positivity
  have hnn : 0 ≤ Z.indicator (fun z => m z * k z) := fun z =>
    Set.indicator_nonneg (fun x _ => mul_nonneg (hm x) (hk x)) _
  have hfinite (U : Finset ℂ) : ∑ z ∈ U, Z.indicator (fun z => m z * k z) z ≤ A*B * ∑' p, g p := by
    let S := U.filter (fun z => z ∈ Z)
    have hsum : ∑ z ∈ U, Z.indicator (fun z => m z * k z) z = ∑ z ∈ S, m z * k z := by
      simp [S, Finset.sum_filter, Set.indicator_apply]
    rw [hsum, ← Finset.sum_fiberwise_of_maps_to (fun z _ => Finset.mem_image_of_mem idx (by assumption : z ∈ S)) (fun z => m z * k z)]
    have hf (p : Bool × ℕ × ℕ) :
        ∑ z ∈ S with idx z = p, m z * k z ≤ A*B * g p := by
      obtain ⟨s,i,j⟩ := p
      let T := S.filter (fun z => idx z = (s,i,j))
      have hT (z : ℂ) (hz : z ∈ T) : z ∈ Z ∧ idx z = (s,i,j) := by
        obtain ⟨hs, hi⟩ := Finset.mem_filter.mp hz
        exact ⟨(Finset.mem_filter.mp hs).2, hi⟩
      let v := B * Real.exp (-(i:ℝ)) / max 1 (j:ℝ)^3
      have hv : 0 ≤ v := by dsimp [v]; positivity
      calc
        _ ≤ ∑ z ∈ T, m z * v := Finset.sum_le_sum (fun z hz =>
          mul_le_mul_of_nonneg_left (by simpa only [(hT z hz).2] using hpoint z (hT z hz).1) (hm z))
        _ = (∑ z ∈ T, m z) * v := (Finset.sum_mul _ _ _).symm
        _ ≤ A * ((i:ℝ)+2) * ((j:ℝ)+2) * v :=
          mul_le_mul_of_nonneg_right (hcount s i j T hT) hv
        _ = _ := by dsimp [g,v]; ring
    calc
      _ ≤ ∑ p ∈ S.image idx, A*B*g p := Finset.sum_le_sum fun p _ => hf p
      _ = A*B * ∑ p ∈ S.image idx, g p := (Finset.mul_sum _ _ _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left (ks1129_leaf_knapowski_box_series_824.sum_le_tsum _ (fun p _ => hg p)) (mul_nonneg hA hB)
  exact ⟨summable_of_sum_le hnn hfinite, Real.tsum_le_of_sum_le hnn hfinite⟩


end LeanLab.ExceptionalSet.UpJ200.KnapowskiSec36Split1129

namespace LeanLab.ExceptionalSet.UpJ200.KnapowskiSec36Split1129
open Set Filter MeasureTheory DirichletCharacter Finset Metric Complex
open scoped Topology
theorem ks1129_leaf_knapowski_zero_re_824 :
    let fKnap1129 {m : ℕ} [NeZero m] (χ₁ χ : DirichletCharacter ℂ m) (δ₁ : ℝ) (s : ℂ) : ℂ := (χ.LFunction s * (χ * χ₁).LFunction (s + (δ₁ : ℂ)));
    let zerosKnap1129 {m : ℕ} [NeZero m] (χ₁ χ : DirichletCharacter ℂ m) (β₁ : ℝ) : Set ℂ := ({z | z ≠ (β₁ : ℂ) ∧ -1 / 2 < z.re ∧ fKnap1129 χ₁ χ (1 - β₁) z = 0});
    ∀ {q : ℕ} [NeZero q] (χ₁ χ : DirichletCharacter ℂ q)
    {β : ℝ} (hβ : β < 1) (hχ : χ ≠ 1) {z : ℂ} (hz : z ∈ zerosKnap1129 χ₁ χ β), z.re < 1 := by
  intro fKnap1129 zerosKnap1129 q _inst1 χ₁ χ β hβ hχ z hz
  by_contra! h
  have hright : 1 < (z + ((1-β : ℝ) : ℂ)).re := by simp; linarith
  apply mul_ne_zero (χ.LFunction_ne_zero_of_one_le_re (.inl hχ) h) _ hz.2.2
  exact (χ*χ₁).LFunction_ne_zero_of_one_le_re (.inr (by intro he; rw [he, Complex.one_re] at hright; exact lt_irrefl _ hright)) hright.le


end LeanLab.ExceptionalSet.UpJ200.KnapowskiSec36Split1129

namespace LeanLab.ExceptionalSet.UpJ200.KnapowskiSec36Split1129
open Set Filter MeasureTheory DirichletCharacter Finset Metric Complex
open scoped Topology
open Real
theorem ks1129_leaf_knapowski_residue_summable_824 {q : ℕ} [NeZero q] (χ₁ χ : DirichletCharacter ℂ q)
    (hq : 2 ≤ q) (hχ : χ ≠ 1) {β α : ℝ} (hβ : β < 1) (hα : 1 < α)
    {ρ : ℂ} (hlo : 1/2 ≤ ρ.re) (hhi : ρ.re < 1) {r : ℕ} (hr : 12 ≤ r) :
    let lamKnap1129 (m : ℕ) (ρ : ℂ) : ℝ := ((1 - ρ.re) * Real.log (m * (1 + |ρ.im|)));
    let nearQKnap1129 (ρ : ℂ) : Set ℂ := ({z | |z.im - ρ.im| ≤ 1 - ρ.re ∧ 1 - 2 * (1 - ρ.re) ≤ z.re ∧ z.re ≤ 1});
    let farBoxIndex824 (ρ z : ℂ) : Bool × ℕ × ℕ := ((decide (ρ.im ≤ z.im), ⌊(ρ.re-z.re) / (1-ρ.re)⌋₊,
    ⌊|z.im-ρ.im| / (1-ρ.re)⌋₊));
    let kerKnap1129 (A B : ℝ) (w : ℂ) : ℂ := (Complex.exp (A * w) * ((Complex.exp (B * w) - Complex.exp (-(B * w))) / (2 * B * w)));
    let aKnap1129 (α : ℝ) (ρ z : ℂ) : ℂ := (if z = ρ then 1 else kerKnap1129 (2 * α / (1 - ρ.re)) (α / (1 - ρ.re)) (z - ρ));
    let fKnap1129 {m : ℕ} [NeZero m] (χ₁ χ : DirichletCharacter ℂ m) (δ₁ : ℝ) (s : ℂ) : ℂ := (χ.LFunction s * (χ * χ₁).LFunction (s + (δ₁ : ℂ)));
    let zerosKnap1129 {m : ℕ} [NeZero m] (χ₁ χ : DirichletCharacter ℂ m) (β₁ : ℝ) : Set ℂ := ({z | z ≠ (β₁ : ℂ) ∧ -1 / 2 < z.re ∧ fKnap1129 χ₁ χ (1 - β₁) z = 0});
    Summable ((zerosKnap1129 χ₁ χ β).indicator (fun z =>
      (analyticOrderNatAt (fKnap1129 χ₁ χ (1-β)) z : ℝ) * ‖aKnap1129 α ρ z‖^r)) := by
  intro lamKnap1129 nearQKnap1129 farBoxIndex824 kerKnap1129 aKnap1129 fKnap1129 zerosKnap1129
  classical
  obtain ⟨C,hC,hmass⟩ := ks1129_leaf_knapowski_box_mass_824
  let M := fun z => (analyticOrderNatAt (fKnap1129 χ₁ χ (1-β)) z : ℝ)
  let K := fun z => ‖aKnap1129 α ρ z‖^r
  let Z := zerosKnap1129 χ₁ χ β
  let Q := nearQKnap1129 ρ
  let v := lamKnap1129 q ρ
  have ha : 0 < α := by linarith
  have hδ := sub_pos.mpr hhi
  have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hlog : 0 ≤ Real.log (q * (1 + |ρ.im|)) := Real.log_nonneg
    (by nlinarith [mul_nonneg (Nat.cast_nonneg q : (0:ℝ) ≤ q) (abs_nonneg ρ.im)])
  have hv : 0 ≤ v := mul_nonneg hδ.le hlog
  have hc : 0 ≤ 3*α*r := by positivity
  have hfar := (ks1129_leaf_knapowski_sum_boxes_824 (Z := Z \ Q) (farBoxIndex824 ρ) M K
    (fun _ => Nat.cast_nonneg _) (fun _ => by dsimp [K]; positivity)
    (show 0 ≤ C*(1+v) by positivity) (show 0 ≤ Real.exp (3*α*r)/α^r by positivity) (by
      intro s i j T hT
      have H := hmass q χ₁ χ β ρ hq hχ hβ hlo hhi s i j T (fun z hz =>
        ⟨(hT z hz).1.1,(hT z hz).2⟩)
      dsimp only [v,M]; nlinarith only [H]) (by
      intro z hz
      have hzr := ks1129_leaf_knapowski_zero_re_824 χ₁ χ hβ hχ hz.1
      apply ks1129_leaf_knapowski_far_coefficient_824 hα hc hlo hhi hzr.le hz.2 hr
      intro _ _
      have hm := mul_le_mul_of_nonneg_left (show z.re-ρ.re ≤ 1-ρ.re by linarith)
        (div_pos ha hδ).le
      rw [div_mul_cancel₀ _ hδ.ne'] at hm
      nlinarith [mul_le_mul_of_nonneg_right hm (Nat.cast_nonneg r : (0:ℝ) ≤ r)])).1
  have hfin := ks1129_leaf_knapowski_near_finite_824 χ₁ χ hχ hβ ρ
  have hnear : Summable ((Z ∩ Q).indicator (fun z => M z * K z)) :=
    summable_of_hasFiniteSupport (hfin.subset Set.support_indicator_subset)
  refine (hfar.add hnear).congr (fun z => ?_)
  change (Z \ Q).indicator _ z + (Z ∩ Q).indicator _ z = Z.indicator _ z
  by_cases hz : z ∈ Z <;> by_cases hqz : z ∈ Q <;> simp [Set.indicator_apply,hz,hqz,M,K]


end LeanLab.ExceptionalSet.UpJ200.KnapowskiSec36Split1129

namespace LeanLab.ExceptionalSet.UpJ200.KnapowskiSec36Split1129
open Set Filter MeasureTheory DirichletCharacter Finset Metric Complex
open scoped Topology
open Real
theorem ks1129_leaf_knapowski_rectangle_824 {f a : ℂ → ℂ} {u v : ℂ} (n : ℂ → ℤ)
    (hx : u.re ≤ v.re) (hy : u.im ≤ v.im) (hf : MeromorphicOn f (Complex.Rectangle u v))
    (ha : Differentiable ℂ a) (hn : ∀ z ∈ Complex.Rectangle u v, meromorphicOrderAt f z = n z)
    (hb : ∀ z ∈ RectangleBorder u v, n z = 0) : RectangleIntegral' (a * logDeriv f) u v =
      ∑' z : ℂ, (Complex.Rectangle u v).indicator (fun z => (n z : ℂ)*a z) z := by
  classical
  let R := Complex.Rectangle u v
  let g := a * logDeriv f
  have hg : MeromorphicOn g R := fun z hz =>
    (ha.analyticAt z).meromorphicAt.mul ((hf z hz).deriv.div (hf z hz))
  have horder (z : ℂ) (hz : z ∈ R) : meromorphicOrderAt g z =
      meromorphicOrderAt a z + meromorphicOrderAt (logDeriv f) z :=
    meromorphicOrderAt_mul (ha.analyticAt z).meromorphicAt ((hf z hz).deriv.div (hf z hz))
  have hnon (z : ℂ) (hz : z ∈ R) (h : n z = 0) : 0 ≤ meromorphicOrderAt g z := by
    rw [horder z hz]
    exact add_nonneg (ha.analyticAt z).meromorphicOrderAt_nonneg
      (meromorphicOrderAt_logDeriv_nonneg (hf z hz) (by simpa [h] using hn z hz))
  have hsimple : HasSimplePolesOn g R := by
    intro z hz
    by_cases h : n z = 0
    · exact (by exact_mod_cast (by norm_num : (-1:ℤ) ≤ 0) : ((-1:ℤ):WithTop ℤ) ≤ 0).trans (hnon z hz h)
    · rw [horder z hz, meromorphicOrderAt_logDeriv_eq_neg_one (hf z hz)
        (by simpa [hn z hz] using h) (by simp [hn z hz])]
      simpa [add_comm] using add_le_add_right (ha.analyticAt z).meromorphicOrderAt_nonneg (-1)
  have hborder : Disjoint (RectangleBorder u v) {z | meromorphicOrderAt g z < 0} := by
    apply Set.disjoint_left.mpr
    intro z hz hp
    exact (hnon z (rectangleBorder_subset_rectangle u v hz) (hb z hz)).not_gt hp
  have hcompact : IsCompact R := isCompact_uIcc.reProdIm isCompact_uIcc
  have hfin : (R ∩ {z | meromorphicOrderAt g z < 0}).Finite := by
    apply ((MeromorphicOn.divisor g R).finiteSupport hcompact).subset
    intro z hz
    rw [Function.mem_support,MeromorphicOn.divisor_apply hg hz.1]
    have hh : meromorphicOrderAt g z < 0 := hz.2
    obtain ⟨k,hk⟩ := WithTop.ne_top_iff_exists.mp (ne_top_of_lt (hh.trans_le le_top))
    rw [← hk]
    have hh : (k : WithTop ℤ) < 0 := hk ▸ hz.2
    simpa using (show k ≠ 0 by exact_mod_cast hh.ne)
  change RectangleIntegral' g u v = _
  rw [RectangleIntegral'_eq_sumResiduesIn hx hy hg hborder hfin hsimple,
    sumResiduesIn,_root_.tsum_subtype]
  apply tsum_congr
  intro z
  by_cases hz : z ∈ R
  · have hres : residue g z = (n z : ℂ)*a z := by
      apply residue_eq_of_tendsto
      have h := (LeanLab.PNTPort.ExplicitPsi1.tendsto_mul_logDeriv_mero (hf z hz) (hn z hz)).mul
        (((ha z).continuousAt.tendsto).mono_left (nhdsWithin_le_nhds (s := {z}ᶜ)))
      apply h.congr
      intro t
      change (t-z)*(deriv f t/f t)*a t = (t-z)*(a t*(deriv f t/f t))
      ring
    rw [Set.indicator_of_mem hz]
    by_cases hp : meromorphicOrderAt g z < 0
    · exact (Set.indicator_of_mem (Set.mem_inter hz hp) _).trans hres
    · rw [Set.indicator_of_notMem (fun h => hp h.2)]
      exact (residue_eq_zero_of_not_pole_of_meromorphicAt (hg z hz) (le_of_not_gt hp)).symm.trans hres
  · rw [Set.indicator_of_notMem hz, Set.indicator_of_notMem (fun h => hz h.1)]


end LeanLab.ExceptionalSet.UpJ200.KnapowskiSec36Split1129

namespace LeanLab.ExceptionalSet.UpJ200.KnapowskiSec36Split1129
open Set Filter MeasureTheory DirichletCharacter Finset Metric Complex
open scoped Topology
open Real
theorem ks1129_leaf_knapowski_left_nonzero_824 {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {z : ℂ} (hlo : -1/2 ≤ z.re) (hhi : z.re ≤ -1/4) : χ.LFunction z ≠ 0 := by
  let : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
  let ψ := χ.primitiveCharacter
  have hprim : ψ.LFunction z ≠ 0 := by
    intro hz
    have e := LeanLab.Linnik.ExplicitFormula.zero_left_strip χ.primitiveCharacter_isPrimitive hz hlo (by linarith)
    simp [e] at hhi
    norm_num at hhi
  have hz1 : z ≠ 1 := by intro h; norm_num [h] at hhi
  have he := DirichletCharacter.LFunction_changeLevel χ.conductor_dvd_level ψ (s := z) (.inr hz1)
  rw [DirichletCharacter.changeLevel_primitiveCharacter] at he
  exact he.trans_ne (mul_ne_zero hprim (ks1129_leaf_knapowski_left_euler_product_824 (q := q) ψ hhi).1)


end LeanLab.ExceptionalSet.UpJ200.KnapowskiSec36Split1129

namespace LeanLab.ExceptionalSet.UpJ200.KnapowskiSec36Split1129
open Complex Set DirichletCharacter
theorem ks1129_leaf_knapowski_zero_order_824 {m : ℕ} [NeZero m] (χ₁ χ : DirichletCharacter ℂ m) {β₁ : ℝ}
    (hχ : χ ≠ 1) (hβ : β₁ < 1) {ρ : ℂ} (hne : ρ ≠ (β₁ : ℂ))
    (hz : χ.LFunction ρ * (χ * χ₁).LFunction (ρ + ((1 - β₁ : ℝ) : ℂ)) = 0) : 1 ≤ analyticOrderNatAt
      (fun s => χ.LFunction s * (χ * χ₁).LFunction (s + ((1 - β₁ : ℝ) : ℂ))) ρ := by
  let f := fun s : ℂ => χ.LFunction s * (χ * χ₁).LFunction (s + ((1 - β₁ : ℝ) : ℂ))
  let U := ({(β₁ : ℂ)} : Set ℂ)ᶜ
  have hdiff : DifferentiableOn ℂ f U := by
    intro s hs
    have hshift : s + ((1 - β₁ : ℝ) : ℂ) ≠ 1 := by
      push_cast
      intro h
      apply hs
      change s = _
      linear_combination h
    exact ((χ.differentiableAt_LFunction s (.inr hχ)).mul
      (((χ * χ₁).differentiableAt_LFunction _ (.inl hshift)).comp s
        (differentiableAt_id.add_const _))).differentiableWithinAt
  have ha := hdiff.analyticOnNhd isOpen_compl_singleton
  have ht : (2 : ℂ) ∈ U := by
    intro h
    have := congrArg Complex.re (show (2 : ℂ) = β₁ from h)
    norm_num at this
    linarith
  have hft : f 2 ≠ 0 := by
    apply mul_ne_zero
    · exact χ.LFunction_ne_zero_of_one_le_re (.inl hχ) (by norm_num)
    · have H : 1 < ((2 : ℂ) + ((1 - β₁ : ℝ) : ℂ)).re := by simp; linarith
      exact (χ * χ₁).LFunction_ne_zero_of_one_le_re (.inr (by intro he; rw [he, Complex.one_re] at H; exact lt_irrefl _ H)) H.le
  have ho := ha.analyticOrderAt_ne_top_of_isPreconnected
    (isConnected_compl_singleton_of_one_lt_rank (by simp) _).isPreconnected ht hne
    (by rw [(ha 2 ht).analyticOrderAt_eq_zero.mpr hft]; exact ENat.zero_ne_top)
  have hz' := (ha ρ hne).analyticOrderAt_ne_zero.mpr hz
  change 0 < (analyticOrderAt f ρ).toNat
  exact Nat.pos_of_ne_zero (by simpa [ENat.toNat_eq_zero, ho] using hz')


end LeanLab.ExceptionalSet.UpJ200.KnapowskiSec36Split1129

namespace LeanLab.ExceptionalSet.UpJ200.KnapowskiSec36Split1129
open Set Filter MeasureTheory DirichletCharacter Finset Metric Complex
open scoped Topology
open Real
theorem ks1129_leaf_knapowski_strip_order_824 :
    let fKnap1129 {m : ℕ} [NeZero m] (χ₁ χ : DirichletCharacter ℂ m) (δ₁ : ℝ) (s : ℂ) : ℂ := (χ.LFunction s * (χ * χ₁).LFunction (s + (δ₁ : ℂ)));
    let zerosKnap1129 {m : ℕ} [NeZero m] (χ₁ χ : DirichletCharacter ℂ m) (β₁ : ℝ) : Set ℂ := ({z | z ≠ (β₁ : ℂ) ∧ -1 / 2 < z.re ∧ fKnap1129 χ₁ χ (1 - β₁) z = 0});
    ∀ {q : ℕ} [NeZero q] (χ₁ χ : DirichletCharacter ℂ q)
    {β : ℝ} (hχ : χ ≠ 1) (hβ : 3/4 ≤ β) (hβ' : β < 1)
    (he : meromorphicOrderAt (fKnap1129 χ₁ χ (1-β)) (β:ℂ) = 0)
    (z : ℂ) (hz : -1/2 ≤ z.re), meromorphicOrderAt (fKnap1129 χ₁ χ (1-β)) z =
      (((zerosKnap1129 χ₁ χ β).indicator (fun w => (analyticOrderNatAt (fKnap1129 χ₁ χ (1-β)) w : ℤ)) z : ℤ) : WithTop ℤ) := by
  intro fKnap1129 zerosKnap1129 q _inst1 χ₁ χ β hχ hβ hβ' he z hz
  classical
  let f := fKnap1129 χ₁ χ (1-β)
  by_cases e : z = (β : ℂ)
  · subst z; simpa [zerosKnap1129] using he
  let d : ℂ := ((1-β:ℝ):ℂ)
  have hd : z+d ≠ 1 := by intro h; apply e; dsimp [d] at h; push_cast at h; linear_combination h
  have a : AnalyticAt ℂ f z := ((DirichletCharacter.differentiable_LFunction hχ).analyticAt z).mul
    ((LeanLab.Linnik.ExplicitFormula.analyticAt_LFunction (χ*χ₁) (.inl hd)).comp_of_eq (analyticAt_id.add analyticAt_const) rfl)
  by_cases h0 : f z = 0
  · have hh : -1/2 < z.re := by
      apply lt_of_le_of_ne hz
      intro hx
      have hz1 := ks1129_leaf_knapowski_left_nonzero_824 χ hz (by linarith)
      have hre : (z+d).re = z.re+(1-β) := by simp [d]
      exact (mul_ne_zero hz1 (ks1129_leaf_knapowski_left_nonzero_824 (χ*χ₁) (by linarith) (by linarith))) h0
    have hm : z ∈ zerosKnap1129 χ₁ χ β := ⟨e,hh,h0⟩
    have hn := ks1129_leaf_knapowski_zero_order_824 χ₁ χ hχ hβ' e h0
    change 1 ≤ (analyticOrderAt f z).toNat at hn
    have ht : analyticOrderAt f z ≠ ⊤ := by intro h; simp [h] at hn
    rw [Set.indicator_of_mem hm]
    change meromorphicOrderAt f z = _
    rw [a.meromorphicOrderAt_eq, ← Nat.cast_analyticOrderNatAt ht]
    simp [f]
  · have hm : z ∉ zerosKnap1129 χ₁ χ β := fun h => h0 h.2.2
    rw [Set.indicator_of_notMem hm]
    change meromorphicOrderAt f z = _
    simp [a.meromorphicOrderAt_eq,a.analyticOrderAt_eq_zero.mpr h0]


end LeanLab.ExceptionalSet.UpJ200.KnapowskiSec36Split1129

namespace LeanLab.ExceptionalSet.UpJ200.KnapowskiSec36Split1129
open Set Filter MeasureTheory DirichletCharacter Finset Metric Complex
open scoped Topology
open Real
theorem ks1129_leaf_knapowski_finite_shift_824 :
    let fKnap1129 {m : ℕ} [NeZero m] (χ₁ χ : DirichletCharacter ℂ m) (δ₁ : ℝ) (s : ℂ) : ℂ := (χ.LFunction s * (χ * χ₁).LFunction (s + (δ₁ : ℂ)));
    let kerKnap1129 (A B : ℝ) (w : ℂ) : ℂ := (Complex.exp (A * w) * ((Complex.exp (B * w) - Complex.exp (-(B * w))) / (2 * B * w)));
    let aKnap1129 (α : ℝ) (ρ z : ℂ) : ℂ := (if z = ρ then 1 else kerKnap1129 (2 * α / (1 - ρ.re)) (α / (1 - ρ.re)) (z - ρ));
    let weightedLog824 {q : ℕ} [NeZero q] (χ₁ χ : DirichletCharacter ℂ q)
    (β α : ℝ) (ρ : ℂ) (r : ℕ) (z : ℂ) : ℂ := (aKnap1129 α ρ z ^ r * logDeriv (fKnap1129 χ₁ χ (1-β)) z);
    let zerosKnap1129 {m : ℕ} [NeZero m] (χ₁ χ : DirichletCharacter ℂ m) (β₁ : ℝ) : Set ℂ := ({z | z ≠ (β₁ : ℂ) ∧ -1 / 2 < z.re ∧ fKnap1129 χ₁ χ (1 - β₁) z = 0});
    ∀ {q : ℕ} [NeZero q] (χ₁ χ : DirichletCharacter ℂ q)
    {β α : ℝ} (hχ : χ ≠ 1) (hb : 3/4 ≤ β) (hb' : β < 1) (hα : 0 < α)
    {ρ : ℂ} (hρ : 1/2 ≤ ρ.re) (hρ' : ρ.re < 1) (r : ℕ)
    (he : meromorphicOrderAt (fKnap1129 χ₁ χ (1-β)) (β:ℂ) = 0) {l u : ℝ} (hlu : l ≤ u)
    (hsides : ∀ σ : ℝ, -1/2 ≤ σ → σ ≤ 3 → ∀ t ∈ ({l,u} : Set ℝ),
        fKnap1129 χ₁ χ (1-β) (σ+t*Complex.I) ≠ 0), let V := Complex.Rectangle ⟨-1/2,l⟩ ⟨ρ.re+2,u⟩
    let Z := zerosKnap1129 χ₁ χ β
    let W := Z.indicator (fun z => (analyticOrderNatAt (fKnap1129 χ₁ χ (1-β)) z : ℂ)*aKnap1129 α ρ z ^ r)
    RectangleIntegral' (weightedLog824 χ₁ χ β α ρ r) ⟨-1/2,l⟩ ⟨ρ.re+2,u⟩ = ∑' z : ℂ,V.indicator W z := by
  intro fKnap1129 kerKnap1129 aKnap1129 weightedLog824 zerosKnap1129 q _inst1 χ₁ χ β α hχ hb hb' hα ρ hρ hρ' r he l u hlu hsides
  classical
  intro V Z W
  let f := fKnap1129 χ₁ χ (1-β)
  let n := Z.indicator (fun z => (analyticOrderNatAt f z : ℤ))
  have hx : -1/2 ≤ ρ.re+2 := by linarith
  have hV {z : ℂ} (hz : z ∈ V) : -1/2 ≤ z.re ∧ z.re ≤ ρ.re+2 := by
    have h := hz.1
    change z.re ∈ Set.uIcc (-1/2) (ρ.re+2) at h
    rwa [Set.uIcc_of_le hx] at h
  have hbord (z : ℂ) (hz : z ∈ RectangleBorder ⟨-1/2,l⟩ ⟨ρ.re+2,u⟩) : n z = 0 := by
    apply Set.indicator_of_notMem
    intro hzero
    have hZ : z ∈ zerosKnap1129 χ₁ χ β := hzero
    have hz' := hV (rectangleBorder_subset_rectangle _ _ hz)
    have hs (e : z.im ∈ ({l,u} : Set ℝ)) : False := by
      have hh := hsides z.re hz'.1 (by linarith [hz'.2]) z.im e
      exact hh (by rw [Complex.re_add_im]; exact hZ.2.2)
    rcases hz with ((h|h)|h)|h
    · exact hs (by left; exact h.2)
    · have h' : z.re = -1/2 := h.1
      linarith [hZ.2.1]
    · exact hs (by right; exact h.2)
    · have h' : z.re = ρ.re+2 := h.1
      linarith [ks1129_leaf_knapowski_zero_re_824 χ₁ χ hb' hχ hZ]
  have hh := ks1129_leaf_knapowski_rectangle_824 (f := f) (a := fun z => aKnap1129 α ρ z ^ r)
    (u := ⟨-1/2,l⟩) (v := ⟨ρ.re+2,u⟩) n hx hlu
    (fun z _ => (ks1129_leaf_knapowski_weighted_mero_824 χ₁ χ β hα hρ' r).1 z)
    ((ks1129_leaf_knapowski_coefficient_entire_824 hα hρ').pow r)
    (fun z hz => ks1129_leaf_knapowski_strip_order_824 χ₁ χ hχ hb hb' he z (hV hz).1) hbord
  refine hh.trans (tsum_congr (fun z => ?_))
  change V.indicator (fun z => (n z : ℂ)*aKnap1129 α ρ z ^ r) z = V.indicator W z
  by_cases hv : z ∈ V
  · simp only [Set.indicator_of_mem hv]
    by_cases hz : z ∈ Z <;> simp [n,W,hz,f,Set.indicator_apply]
  · exact (Set.indicator_of_notMem hv _).trans (Set.indicator_of_notMem hv _).symm


end LeanLab.ExceptionalSet.UpJ200.KnapowskiSec36Split1129

namespace LeanLab.ExceptionalSet.UpJ200.KnapowskiSec36Split1129
open Set Filter MeasureTheory DirichletCharacter Finset Metric Complex
open scoped Topology
open Real
theorem ks1129_leaf_knapowski_horizontal_kernel_824 {α : ℝ} (hα : 0 < α) {ρ : ℂ}
    (hρ : 1/2 ≤ ρ.re) (hρ' : ρ.re < 1) :
    let kerKnap1129 (A B : ℝ) (w : ℂ) : ℂ := (Complex.exp (A * w) * ((Complex.exp (B * w) - Complex.exp (-(B * w))) / (2 * B * w)));
    let aKnap1129 (α : ℝ) (ρ z : ℂ) : ℂ := (if z = ρ then 1 else kerKnap1129 (2 * α / (1 - ρ.re)) (α / (1 - ρ.re)) (z - ρ));
    ∃ D : ℝ, 0 < D ∧ ∀ z : ℂ, -1/2 ≤ z.re → z.re ≤ 3 →
      2*(1+|ρ.im|) ≤ |z.im| → ‖aKnap1129 α ρ z‖ ≤ D/(1+|z.im|) := by
  intro kerKnap1129 aKnap1129
  let B := α/(1-ρ.re)
  have hB : 0 < B := div_pos hα (sub_pos.mpr hρ')
  refine ⟨4*Real.exp (9*B)/B,by positivity,?_⟩
  intro z hlo hhi ht
  let w := z-ρ
  have hw : |w.re| ≤ 3 := by dsimp [w]; rw [abs_le]; constructor <;> linarith
  have hn : 1+|z.im| ≤ 4*‖w‖ := by
    have h := Complex.abs_im_le_norm w
    change |z.im-ρ.im| ≤ ‖w‖ at h
    linarith [(abs_le.mp (abs_abs_sub_abs_le z.im ρ.im)).2,abs_nonneg ρ.im]
  have hnorm : 0 < ‖w‖ := by linarith [abs_nonneg z.im]
  have he : z ≠ ρ := sub_ne_zero.mp (norm_pos_iff.mp hnorm)
  unfold aKnap1129; rw [if_neg he]
  have hA : 2*α/(1-ρ.re)=2*B := by dsimp [B]; ring
  rw [hA]
  refine (ks1129_leaf_knapowski_kernel_envelope_824 B hB w).trans ?_
  have h1 : 2*B*w.re + |B*w.re| ≤ 9*B := by
    rw [abs_mul,abs_of_pos hB]
    nlinarith [mul_le_mul_of_nonneg_left hw hB.le,
      mul_le_mul_of_nonneg_left ((le_abs_self _).trans hw) hB.le]
  have H := div_le_div_of_nonneg_right (Real.exp_le_exp.mpr h1) (mul_nonneg hB.le hnorm.le)
  refine H.trans ?_
  rw [div_le_div_iff₀ (mul_pos hB hnorm) (by positivity),
    show 4*Real.exp (9*B)/B*(B*‖w‖) = Real.exp (9*B)*(4*‖w‖) by field_simp <;> ring]
  exact mul_le_mul_of_nonneg_left hn (Real.exp_pos _).le


end LeanLab.ExceptionalSet.UpJ200.KnapowskiSec36Split1129

namespace LeanLab.ExceptionalSet.UpJ200.KnapowskiSec36Split1129
open Set Filter MeasureTheory DirichletCharacter Finset Metric Complex
open scoped Topology
open Real
theorem ks1129_leaf_knapowski_horizontal_decay_824 {q : ℕ} [NeZero q] (χ₁ χ : DirichletCharacter ℂ q)
    (β : ℝ) {α : ℝ} (hα : 0 < α) {ρ : ℂ} (hρ : 1/2 ≤ ρ.re) (hρ' : ρ.re < 1)
    {r : ℕ} (hr : 3 ≤ r) {C : ℝ} (hC : 0 < C) :
    let fKnap1129 {m : ℕ} [NeZero m] (χ₁ χ : DirichletCharacter ℂ m) (δ₁ : ℝ) (s : ℂ) : ℂ := (χ.LFunction s * (χ * χ₁).LFunction (s + (δ₁ : ℂ)));
    let kerKnap1129 (A B : ℝ) (w : ℂ) : ℂ := (Complex.exp (A * w) * ((Complex.exp (B * w) - Complex.exp (-(B * w))) / (2 * B * w)));
    let aKnap1129 (α : ℝ) (ρ z : ℂ) : ℂ := (if z = ρ then 1 else kerKnap1129 (2 * α / (1 - ρ.re)) (α / (1 - ρ.re)) (z - ρ));
    let weightedLog824 {q : ℕ} [NeZero q] (χ₁ χ : DirichletCharacter ℂ q)
    (β α : ℝ) (ρ : ℂ) (r : ℕ) (z : ℂ) : ℂ := (aKnap1129 α ρ z ^ r * logDeriv (fKnap1129 χ₁ χ (1-β)) z);
    ∃ A : ℝ, 0 ≤ A ∧ ∀ t τ : ℝ, 3+2*|ρ.im| ≤ |t| → |τ-t| ≤ 1/2 →
      (∀ σ : ℝ, -1/2 ≤ σ → σ ≤ 3 →
        ‖logDeriv (fKnap1129 χ₁ χ (1-β)) (σ+τ*Complex.I)‖ ≤ C*(1+|t|)^2) →
      ‖HIntegral (weightedLog824 χ₁ χ β α ρ r) (-1/2) (ρ.re+2) τ‖ ≤ A/(1+|t|) := by
  intro fKnap1129 kerKnap1129 aKnap1129 weightedLog824
  obtain ⟨D,hD,hk⟩ := ks1129_leaf_knapowski_horizontal_kernel_824 hα hρ hρ'
  let R := ρ.re+2
  have hlr : -1/2 ≤ R := by dsimp [R]; linarith
  refine ⟨(2*D)^r*C*|R-(-1/2)|,by positivity,?_⟩
  intro t τ ht hτ hlog
  let X := 1+|t|
  have hX : 1 ≤ X := by dsimp [X]; linarith [abs_nonneg t]
  have hXp : 0 < X := by linarith
  have hh := (abs_le.mp (abs_abs_sub_abs_le τ t)).1
  have hb : 2*(1+|ρ.im|) ≤ |τ| := by linarith
  have hXτ : X ≤ 2*(1+|τ|) := by dsimp [X]; linarith [abs_nonneg τ]
  have hp : X^3 ≤ X^r := pow_le_pow_right₀ hX hr
  have bound (σ : ℝ) (hσ : σ ∈ Set.uIoc (-1/2) R) :
      ‖weightedLog824 χ₁ χ β α ρ r (σ+τ*Complex.I)‖ ≤ (2*D)^r*C/X := by
    rw [Set.uIoc_of_le hlr] at hσ
    have hhi : σ ≤ 3 := by dsimp [R] at hσ; linarith [hσ.2]
    have h := hk (σ+τ*Complex.I) (by simpa using hσ.1.le) (by simpa using hhi) (by simpa using hb)
    simp only [Complex.add_im,Complex.ofReal_im,Complex.mul_I_im,Complex.ofReal_re,zero_add] at h
    have hker : ‖aKnap1129 α ρ (σ+τ*Complex.I)‖ ≤ (2*D)/X := h.trans (by
      rw [div_le_div_iff₀ (by positivity) hXp]
      nlinarith [mul_le_mul_of_nonneg_left hXτ hD.le])
    unfold weightedLog824; rw [norm_mul, norm_pow]
    refine (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hker r) (hlog σ hσ.1.le hhi)
      (norm_nonneg _) (by positivity)).trans ?_
    change (2*D / X)^r*(C*X^2) ≤ _
    rw [div_pow]
    calc
      _ ≤ ((2*D)^r/X^3)*(C*X^2) := by gcongr
      _ = _ := by field_simp <;> ring
  have h := intervalIntegral.norm_integral_le_of_norm_le_const bound
  exact h.trans_eq (by dsimp [X]; ring)


end LeanLab.ExceptionalSet.UpJ200.KnapowskiSec36Split1129

namespace LeanLab.BHP1997.FiniteOrderPortS64
open Complex HurwitzZeta
theorem ks1129_mellin_strip_bounded {f : ℝ → ℂ} {a b : ℝ}
    (ha : MellinConvergent f a) (hb : MellinConvergent f b) : ∃ M : ℝ, 0 ≤ M ∧ ∀ s : ℂ, a ≤ s.re → s.re ≤ b → ‖mellin f s‖ ≤ M := by
  let g : ℝ → ℝ := fun t => ‖(t : ℂ) ^ ((a : ℂ) - 1) • f t‖ + ‖(t : ℂ) ^ ((b : ℂ) - 1) • f t‖
  have hg : MeasureTheory.IntegrableOn g (Set.Ioi 0) := ha.norm.add hb.norm
  refine ⟨∫ t in Set.Ioi (0 : ℝ), g t, MeasureTheory.setIntegral_nonneg measurableSet_Ioi
    (fun t _ => by positivity), ?_⟩
  intro s hsa hsb
  refine MeasureTheory.norm_integral_le_of_norm_le hg ?_
  refine MeasureTheory.ae_restrict_of_forall_mem measurableSet_Ioi ?_
  intro t (ht : 0 < t)
  simp only [g, norm_smul, Complex.norm_cpow_eq_rpow_re_of_pos ht, sub_re, one_re, ofReal_re]
  have hf := norm_nonneg (f t)
  have hpa := Real.rpow_nonneg ht.le (a - 1)
  have hpb := Real.rpow_nonneg ht.le (b - 1)
  rcases le_or_gt t 1 with h1 | h1
  · have : t ^ (s.re - 1) ≤ t ^ (a - 1) :=
      Real.rpow_le_rpow_of_exponent_ge ht h1 (by linarith)
    nlinarith
  · have : t ^ (s.re - 1) ≤ t ^ (b - 1) :=
      Real.rpow_le_rpow_of_exponent_le h1.le (by linarith)
    nlinarith


end LeanLab.BHP1997.FiniteOrderPortS64

namespace LeanLab.BHP1997.FiniteOrderPortS64
open Complex HurwitzZeta
theorem ks1129_WeakFEPair_Λ₀_strip_bounded (P : WeakFEPair ℂ) (a b : ℝ) : ∃ M : ℝ, 0 ≤ M ∧ ∀ s : ℂ, a ≤ s.re → s.re ≤ b → ‖P.Λ₀ s‖ ≤ M := by
  exact (
ks1129_mellin_strip_bounded (P.isStrongFEPair_toStrongFEPair.hasMellin (a : ℂ)).1
    (P.isStrongFEPair_toStrongFEPair.hasMellin (b : ℂ)).1


  )

end LeanLab.BHP1997.FiniteOrderPortS64

namespace LeanLab.BHP1997.FiniteOrderPortS64
open Complex HurwitzZeta
theorem ks1129_completedLFunction₀_strip_bounded {N : ℕ} [NeZero N] (Φ : ZMod N → ℂ)
    (a b : ℝ) : ∃ M : ℝ, 0 ≤ M ∧ ∀ s : ℂ, a ≤ s.re → s.re ≤ b →
      ‖ZMod.completedLFunction₀ Φ s‖ ≤ M := by
  have hE (j : ZMod N) := ks1129_WeakFEPair_Λ₀_strip_bounded
    (hurwitzEvenFEPair (ZMod.toAddCircle j)) (a / 2) (b / 2)
  have hO (j : ZMod N) := ks1129_WeakFEPair_Λ₀_strip_bounded
    (hurwitzOddFEPair (ZMod.toAddCircle j)) ((a + 1) / 2) ((b + 1) / 2)
  choose ME hME0 hME using hE
  choose MO hMO0 hMO using hO
  set P : ℝ := (N : ℝ) ^ |a| with hPdef
  have hN : (1 : ℝ) ≤ N := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne N)
  have hP0 : 0 ≤ P := Real.rpow_nonneg (by linarith) _
  refine ⟨P * ∑ j, ‖Φ j‖ * ME j + P * ∑ j, ‖Φ j‖ * MO j,
    add_nonneg (mul_nonneg hP0 (Finset.sum_nonneg fun j _ => mul_nonneg (norm_nonneg _) (hME0 j)))
      (mul_nonneg hP0 (Finset.sum_nonneg fun j _ => mul_nonneg (norm_nonneg _) (hMO0 j))), ?_⟩
  intro s hsa hsb
  have hNs : ‖(N : ℂ) ^ (-s)‖ ≤ P := by
    rw [norm_natCast_cpow_of_pos (NeZero.pos N), neg_re]
    apply Real.rpow_le_rpow_of_exponent_le hN
    linarith [neg_abs_le a]
  rw [ZMod.completedLFunction₀]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_mul]
    refine mul_le_mul hNs ((norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_))
      (norm_nonneg _) hP0
    rw [norm_mul]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    rw [completedHurwitzZetaEven₀, norm_div]
    have := hME j (s / 2) (by simp; linarith) (by simp; linarith)
    simp only [Complex.norm_ofNat]
    linarith [norm_nonneg ((hurwitzEvenFEPair (ZMod.toAddCircle j)).Λ₀ (s / 2))]
  · rw [norm_mul]
    refine mul_le_mul hNs ((norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_))
      (norm_nonneg _) hP0
    rw [norm_mul]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    rw [completedHurwitzZetaOdd, norm_div]
    have hΛ : (hurwitzOddFEPair (ZMod.toAddCircle j)).Λ ((s + 1) / 2) =
        (hurwitzOddFEPair (ZMod.toAddCircle j)).Λ₀ ((s + 1) / 2) := by
      simp [WeakFEPair.Λ]
    have := hMO j ((s + 1) / 2) (by simp; linarith) (by simp; linarith)
    rw [hΛ]
    simp only [Complex.norm_ofNat]
    linarith [norm_nonneg ((hurwitzOddFEPair (ZMod.toAddCircle j)).Λ₀ ((s + 1) / 2))]


end LeanLab.BHP1997.FiniteOrderPortS64

namespace LeanLab.BHP1997.Decomp560a
open Complex Set Filter MeasureTheory Asymptotics
open scoped Topology
theorem ks1129_norm_Gamma_le_real {s : ℂ} (hs : 0 < s.re) : ‖Complex.Gamma s‖ ≤ Real.Gamma s.re := by
  rw [Complex.Gamma_eq_integral hs, Complex.GammaIntegral, Real.Gamma_eq_integral hs]
  refine (norm_integral_le_integral_norm _).trans_eq ?_
  apply setIntegral_congr_fun measurableSet_Ioi
  intro x hx
  change ‖(Real.exp (-x) : ℂ) * (x : ℂ) ^ (s - 1)‖ = _
  rw [norm_mul, Complex.norm_of_nonneg (Real.exp_pos _).le,
    Complex.norm_cpow_eq_rpow_re_of_pos hx]
  simp


end LeanLab.BHP1997.Decomp560a

namespace LeanLab.BHP1997.Decomp560a
open Complex Set Filter MeasureTheory Asymptotics
open scoped Topology
theorem ks1129_Gamma_bounded_on_positive_strip {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) : ∃ C : ℝ, 0 < C ∧ ∀ z : ℂ, a ≤ z.re → z.re ≤ b → ‖Complex.Gamma z‖ ≤ C := by
  have hc : ContinuousOn Real.Gamma (Icc a b) := by
    apply ContinuousOn.mono Real.differentiableOn_Gamma_Ioi.continuousOn
    intro x hx
    exact ha.trans_le hx.1
  obtain ⟨x, hx, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hab) hc
  refine ⟨Real.Gamma x, Real.Gamma_pos_of_pos (ha.trans_le hx.1), ?_⟩
  intro z hza hzb
  exact (ks1129_norm_Gamma_le_real (ha.trans_le hza)).trans (hmax ⟨hza, hzb⟩)


end LeanLab.BHP1997.Decomp560a

namespace LeanLab.BHP1997.Decomp560a
open Complex Set Filter MeasureTheory Asymptotics
open scoped Topology
theorem ks1129_Gamma_norm_le_nat_shift {z : ℂ} (ht : 1 ≤ |z.im|) (n : ℕ) : ‖Complex.Gamma z‖ ≤ ‖Complex.Gamma (z + n)‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hn : 1 ≤ ‖z + n‖ := by
      have hh := Complex.abs_im_le_norm (z + n)
      simp only [add_im, natCast_im, add_zero] at hh
      exact ht.trans hh
    have hne : z + n ≠ 0 := by
      intro he
      rw [he, norm_zero] at hn
      norm_num at hn
    calc
      _ ≤ ‖Complex.Gamma (z + n)‖ := ih
      _ ≤ ‖z + n‖ * ‖Complex.Gamma (z + n)‖ :=
        le_mul_of_one_le_left (norm_nonneg _) hn
      _ = ‖Complex.Gamma (z + (n + 1 : ℕ))‖ := by
        rw [Nat.cast_add, Nat.cast_one, ← add_assoc, Complex.Gamma_add_one _ hne, norm_mul]


end LeanLab.BHP1997.Decomp560a

namespace LeanLab.BHP1997.Decomp560a
open Complex Set Filter MeasureTheory Asymptotics
open scoped Topology
theorem ks1129_norm_sin_le_exp_abs_im (z : ℂ) : ‖Complex.sin z‖ ≤ Real.exp |z.im| := by
  rw [Complex.sin, norm_div, norm_mul, Complex.norm_I, mul_one]
  have h1 : ‖Complex.exp (-z * I)‖ ≤ Real.exp |z.im| := by
    rw [Complex.norm_exp]
    apply Real.exp_le_exp.mpr
    simpa using le_abs_self z.im
  have h2 : ‖Complex.exp (z * I)‖ ≤ Real.exp |z.im| := by
    rw [Complex.norm_exp]
    apply Real.exp_le_exp.mpr
    simpa using neg_le_abs z.im
  have hh := (norm_sub_le (Complex.exp (-z * I)) (Complex.exp (z * I))).trans
    (add_le_add h1 h2)
  norm_num
  simp only [neg_mul] at hh
  linarith


end LeanLab.BHP1997.Decomp560a

namespace LeanLab.BHP1997.Decomp560a
open Complex Set Filter MeasureTheory Asymptotics
open scoped Topology
theorem ks1129_reciprocal_Gamma_reflection {z : ℂ} (ht : 1 ≤ |z.im|) : (Complex.Gamma z)⁻¹ = Complex.Gamma (1 - z) * Complex.sin (Real.pi * z) / Real.pi := by
  have him : z.im ≠ 0 := by intro he; norm_num [he] at ht
  have hΓ : Complex.Gamma z ≠ 0 := Complex.Gamma_ne_zero (by
    intro n he
    apply him
    have hh := congrArg Complex.im he
    simpa using hh)
  have hsin : Complex.sin (Real.pi * z) ≠ 0 := by
    rw [Complex.sin_ne_zero_iff]
    intro k he
    have hh := congrArg Complex.im he
    simp only [mul_im, ofReal_re, ofReal_im, zero_mul, add_zero, intCast_im, intCast_re,
      mul_zero] at hh
    exact him ((mul_eq_zero.mp hh).resolve_left Real.pi_ne_zero)
  have hp : Complex.Gamma z * (Complex.Gamma (1 - z) * Complex.sin (Real.pi * z)) = Real.pi := by
    rw [← mul_assoc, Complex.Gamma_mul_Gamma_one_sub, div_mul_cancel₀ _ hsin]
  apply (eq_div_iff (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)).mpr
  calc
    _ = (Complex.Gamma z)⁻¹ *
        (Complex.Gamma z * (Complex.Gamma (1 - z) * Complex.sin (Real.pi * z))) := by rw [hp]
    _ = _ := by rw [← mul_assoc, inv_mul_cancel₀ hΓ, one_mul]


end LeanLab.BHP1997.Decomp560a

namespace LeanLab.BHP1997.Decomp560a
open Complex Set Filter MeasureTheory Asymptotics
open scoped Topology
theorem ks1129_reciprocal_Gamma_high_strip {a b : ℝ} (hab : a ≤ b) : ∃ A : ℝ, 0 < A ∧ ∀ z : ℂ, a ≤ z.re → z.re ≤ b → 1 ≤ |z.im| →
      ‖(Complex.Gamma z)⁻¹‖ ≤ A * Real.exp (Real.pi * |z.im|) := by
  obtain ⟨n, hn⟩ := exists_nat_gt b
  obtain ⟨C, hC, hupper⟩ := ks1129_Gamma_bounded_on_positive_strip
    (a := 1 - b + n) (b := 1 - a + n) (by linarith) (by linarith)
  refine ⟨C / Real.pi, by positivity, ?_⟩
  intro z hza hzb ht
  have href : ‖Complex.Gamma (1 - z)‖ ≤ C := by
    refine (ks1129_Gamma_norm_le_nat_shift (z := 1 - z) (by simpa using ht) n).trans ?_
    apply hupper <;> simp <;> linarith
  have hsin : ‖Complex.sin (Real.pi * z)‖ ≤ Real.exp (Real.pi * |z.im|) := by
    simpa [abs_mul, Real.pi_pos.le] using ks1129_norm_sin_le_exp_abs_im (Real.pi * z)
  rw [ks1129_reciprocal_Gamma_reflection ht, norm_div, norm_mul,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
  calc
    _ ≤ (C * Real.exp (Real.pi * |z.im|)) / Real.pi := by
      gcongr
    _ = _ := by ring


end LeanLab.BHP1997.Decomp560a

namespace LeanLab.BHP1997.FiniteOrderPortS64
open Complex HurwitzZeta
theorem ks1129_reciprocal_Gamma_strip_any {a b : ℝ} (hab : a ≤ b) : ∃ C B : ℝ, 0 < C ∧ 0 < B ∧ ∀ z : ℂ, a ≤ z.re → z.re ≤ b →
      ‖(Complex.Gamma z)⁻¹‖ ≤ C * Real.exp (B * |z.im|) := by
  obtain ⟨A, hA, hlarge⟩ := Decomp560a.ks1129_reciprocal_Gamma_high_strip hab
  let S : Set ℂ := Set.Icc a b ×ℂ Set.Icc (-1 : ℝ) 1
  have hS : IsCompact S := isCompact_Icc.reProdIm isCompact_Icc
  have hc : ContinuousOn (fun z : ℂ => (Complex.Gamma z)⁻¹) S :=
    Complex.differentiable_one_div_Gamma.continuous.continuousOn
  obtain ⟨M, hM⟩ := hS.exists_bound_of_continuousOn hc
  let C : ℝ := A + max M 0 + 1
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C, Real.pi, hC, Real.pi_pos, ?_⟩
  intro z hza hzb
  have hAC : A ≤ C := by dsimp [C]; linarith [le_max_right M 0]
  by_cases ht : 1 ≤ |z.im|
  · exact (hlarge z hza hzb ht).trans
      (mul_le_mul_of_nonneg_right hAC (Real.exp_pos _).le)
  · have hz : z ∈ S := by
      change z.re ∈ Set.Icc a b ∧ z.im ∈ Set.Icc (-1 : ℝ) 1
      exact ⟨⟨hza, hzb⟩, (abs_le.mp (le_of_lt (lt_of_not_ge ht)))⟩
    have he : 1 ≤ Real.exp (Real.pi * |z.im|) := Real.one_le_exp (by positivity)
    calc
      _ ≤ M := hM z hz
      _ ≤ C := by dsimp [C]; linarith [le_max_left M 0]
      _ ≤ C * Real.exp (Real.pi * |z.im|) := le_mul_of_one_le_right hC.le he


end LeanLab.BHP1997.FiniteOrderPortS64

namespace LeanLab.BHP1997.FiniteOrderPortS64
open Complex HurwitzZeta
theorem ks1129_inv_Gammaℝ_strip_growth (a b : ℝ) : ∃ C B : ℝ, 0 < C ∧ 0 < B ∧ ∀ s : ℂ, a ≤ s.re → s.re ≤ b →
      ‖(Gammaℝ s)⁻¹‖ ≤ C * Real.exp (B * |s.im|) := by
  obtain ⟨C, B, hC, hB, hG⟩ :=
    ks1129_reciprocal_Gamma_strip_any (a := a / 2) (b := max a b / 2)
      (by have := le_max_left a b; linarith)
  refine ⟨Real.pi ^ |b| * C, B / 2, by positivity, by positivity, ?_⟩
  intro s hsa hsb
  have hpi : (1 : ℝ) ≤ Real.pi := by linarith [Real.pi_gt_three]
  rw [Gammaℝ_def, mul_inv, norm_mul, norm_inv,
    Complex.norm_cpow_eq_rpow_re_of_pos Real.pi_pos]
  have h1 : (Real.pi ^ (-s / 2).re)⁻¹ ≤ Real.pi ^ |b| := by
    rw [← Real.rpow_neg Real.pi_pos.le]
    apply Real.rpow_le_rpow_of_exponent_le hpi
    have : (-s / 2).re = -(s.re / 2) := by simp; ring
    rw [this, neg_neg]
    have := le_abs_self b
    rcases le_or_gt 0 s.re with h | h
    · linarith
    · linarith [abs_nonneg b]
  have h2 := hG (s / 2) (by simp; linarith)
    (by simp; have := le_max_right a b; linarith)
  have him : |(s / 2).im| = |s.im| / 2 := by
    simp [abs_div]
  rw [him] at h2
  calc _ ≤ Real.pi ^ |b| * (C * Real.exp (B * (|s.im| / 2))) :=
        mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
    _ = _ := by ring_nf


end LeanLab.BHP1997.FiniteOrderPortS64

namespace LeanLab.BHP1997.FiniteOrderPortS64
open Complex HurwitzZeta
theorem ks1129_LFunction_bound_high {δ : ℝ} (_hδ : 0 < δ) {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) : ∃ E G B : ℝ, 0 ≤ E ∧ 0 < G ∧ 0 < B ∧ ∀ s : ℂ, -δ ≤ s.re → s.re ≤ 1 + δ →
      1 ≤ |s.im| → ‖χ.LFunction s‖ ≤ E * (G * Real.exp (B * |s.im|)) := by
  obtain ⟨M, hM0, hM⟩ := ks1129_completedLFunction₀_strip_bounded (χ : ZMod q → ℂ) (-δ) (1 + δ)
  obtain ⟨G, B, hG, hB, hgam⟩ := ks1129_inv_Gammaℝ_strip_growth (-δ) (2 + δ)
  set P : ℝ := (q : ℝ) ^ δ with hPdef
  have hq : (1 : ℝ) ≤ q := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
  have hP0 : 0 ≤ P := Real.rpow_nonneg (by linarith) _
  refine ⟨M + P * ‖(χ : ZMod q → ℂ) 0‖ + P * ‖∑ j, (χ : ZMod q → ℂ) j‖, G, B,
    by positivity, hG, hB, ?_⟩
  intro s hsl hsu ht
  have hsim : 1 ≤ ‖s‖ := ht.trans (abs_im_le_norm s)
  have h1s : 1 ≤ ‖1 - s‖ := by
    have := abs_im_le_norm (1 - s)
    simp only [sub_im, one_im, zero_sub, abs_neg] at this
    linarith
  have hs0 : s ≠ 0 := by
    intro h; rw [h, norm_zero] at hsim; linarith
  have hs1 : (1 : ℂ) - s ≠ 0 := by
    intro h; rw [h, norm_zero] at h1s; linarith
  have hNs : ‖(q : ℂ) ^ (-s)‖ ≤ P := by
    rw [norm_natCast_cpow_of_pos (NeZero.pos q), neg_re]
    exact Real.rpow_le_rpow_of_exponent_le hq (by linarith)
  have hcomp : ‖χ.completedLFunction s‖ ≤
      M + P * ‖(χ : ZMod q → ℂ) 0‖ + P * ‖∑ j, (χ : ZMod q → ℂ) j‖ := by
    rw [DirichletCharacter.completedLFunction, ZMod.completedLFunction_eq]
    have e1 : ‖(q : ℂ) ^ (-s) * (χ : ZMod q → ℂ) 0 / s‖ ≤ P * ‖(χ : ZMod q → ℂ) 0‖ := by
      rw [norm_div, norm_mul]
      calc _ ≤ ‖(q : ℂ) ^ (-s)‖ * ‖(χ : ZMod q → ℂ) 0‖ :=
            div_le_self (by positivity) hsim
        _ ≤ _ := mul_le_mul_of_nonneg_right hNs (norm_nonneg _)
    have e2 : ‖(q : ℂ) ^ (-s) * (∑ j, (χ : ZMod q → ℂ) j) / (1 - s)‖ ≤
        P * ‖∑ j, (χ : ZMod q → ℂ) j‖ := by
      rw [norm_div, norm_mul]
      calc _ ≤ ‖(q : ℂ) ^ (-s)‖ * ‖∑ j, (χ : ZMod q → ℂ) j‖ :=
            div_le_self (by positivity) h1s
        _ ≤ _ := mul_le_mul_of_nonneg_right hNs (norm_nonneg _)
    calc _ ≤ ‖ZMod.completedLFunction₀ (χ : ZMod q → ℂ) s‖
          + ‖(q : ℂ) ^ (-s) * (χ : ZMod q → ℂ) 0 / s‖
          + ‖(q : ℂ) ^ (-s) * (∑ j, (χ : ZMod q → ℂ) j) / (1 - s)‖ :=
          (norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
      _ ≤ _ := add_le_add (add_le_add (hM s hsl hsu) e1) e2
  have hgf : ‖(χ.gammaFactor s)⁻¹‖ ≤ G * Real.exp (B * |s.im|) := by
    rcases χ.even_or_odd with he | ho
    · rw [he.gammaFactor_def]
      exact hgam s (by linarith) (by linarith)
    · rw [ho.gammaFactor_def]
      have := hgam (s + 1) (by simp; linarith) (by simp; linarith)
      simpa using this
  rw [DirichletCharacter.LFunction_eq_completed_div_gammaFactor χ s (Or.inl hs0),
    div_eq_mul_inv, norm_mul]
  exact mul_le_mul hcomp hgf (norm_nonneg _) (by positivity)


end LeanLab.BHP1997.FiniteOrderPortS64

namespace LeanLab.ExceptionalSet.UpJ200.KnapowskiSec36Split1129
open Set Filter MeasureTheory DirichletCharacter Finset Metric Complex
open scoped Topology
open Real
theorem ks1129_leaf_knapowski_disc_growth_824 {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) :
    let regularChar824 {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) : ℂ → ℂ := (if χ = 1 then DirichletCharacter.LFunctionTrivChar₁ q else χ.LFunction);
    Differentiable ℂ (regularChar824 χ) ∧ ∃ a C : ℝ, 0 < a ∧ a ≤ 1 ∧ 0 < C ∧
      ∀ t : ℝ, 10 ≤ |t| →
        let c := (3:ℂ)/2 + Complex.I*t
        a ≤ ‖regularChar824 χ c‖ ∧
          ∀ z : ℂ, ‖z-c‖ ≤ 5 → ‖regularChar824 χ z‖ ≤ Real.exp (C*(1+|t|)) := by
  intro regularChar824
  classical
  constructor
  · by_cases h : χ = 1
    · simpa [regularChar824,h] using DirichletCharacter.differentiable_LFunctionTrivChar₁ q
    · simpa [regularChar824,h] using DirichletCharacter.differentiable_LFunction h
  obtain ⟨E,G,B,hE,hG,hB,hh⟩ := LeanLab.BHP1997.FiniteOrderPortS64.ks1129_LFunction_bound_high (δ := 6) (by norm_num) χ
  let A := max 1 (E*G)
  have hA : 1 ≤ A := le_max_left _ _
  open LeanLab.PNTPort.DirichletZF in
  refine ⟨min 1 (1/Z), Real.log A+6*B+12, lt_min one_pos (by have := Z_pos; positivity),
    min_le_left _ _, by have := Real.log_nonneg hA; linarith, ?_⟩
  intro t ht c
  have hr : c.re = 3/2 := by simp [c]
  have hi : c.im = t := by simp [c]
  have hl := LeanLab.PNTPort.DirichletZF.norm_LFunction_ge χ t
  change _ ≤ ‖χ.LFunction c‖ at hl
  have hc : c ≠ 1 := by intro h; norm_num [h] at hr
  constructor
  · apply (min_le_right _ _).trans
    by_cases h : χ = 1
    · subst χ
      unfold regularChar824; rw [ if_pos rfl,  DirichletCharacter.LFunctionTrivChar₁,  Function.update_of_ne hc, norm_mul]
      exact hl.trans (le_mul_of_one_le_left (norm_nonneg _) (by
        have := Complex.abs_im_le_norm (c-1); simp [hi] at this; linarith))
    · simpa [regularChar824,h] using hl
  · intro z hz
    have hre := Complex.abs_re_le_norm (z-c)
    have him := Complex.abs_im_le_norm (z-c)
    rw [Complex.sub_re,hr] at hre
    rw [Complex.sub_im,hi] at him
    have h1 := abs_le.mp (hre.trans hz)
    have hu : |z.im| ≤ |t|+5 := by linarith [abs_abs_sub_abs_le z.im t, abs_le.mp (abs_abs_sub_abs_le z.im t)]
    have hd : 1 ≤ |z.im| := by linarith [(abs_le.mp (abs_abs_sub_abs_le z.im t)).1]
    have hz1 : z ≠ 1 := by intro h; norm_num [h] at hd
    have hL := hh z (by linarith) (by linarith) hd
    have hp : ‖z-1‖ ≤ 12+|t| := by
      have h := Complex.norm_le_abs_re_add_abs_im (z-1)
      simp only [Complex.sub_re,Complex.one_re,Complex.sub_im,Complex.one_im,sub_zero] at h
      have hw : |z.re-1| ≤ 7 := abs_le.mpr ⟨by linarith,by linarith⟩
      linarith [abs_nonneg t]
    have hw : ‖regularChar824 χ z‖ ≤ (12+|t|)*‖χ.LFunction z‖ := by
      by_cases h : χ=1
      · subst χ
        simp only [regularChar824,if_true,DirichletCharacter.LFunctionTrivChar₁,Function.update_of_ne hz1,norm_mul]
        exact mul_le_mul_of_nonneg_right hp (norm_nonneg _)
      · simpa [regularChar824,h] using le_mul_of_one_le_left (norm_nonneg (χ.LFunction z)) (by linarith [abs_nonneg t] : 1 ≤ 12+|t|)
    refine hw.trans ?_
    calc
      _ ≤ (12+|t|) * (A * Real.exp (B*|z.im|)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact hL.trans (by rw [← mul_assoc]; gcongr; exact le_max_right _ _)
      _ ≤ Real.exp (12+|t|) * (Real.exp (Real.log A)*Real.exp (B*|z.im|)) := by
        rw [Real.exp_log (by linarith : 0<A)]
        gcongr
        linarith [Real.add_one_le_exp (12+|t|)]
      _ ≤ _ := by
        rw [← Real.exp_add,← Real.exp_add,Real.exp_le_exp]
        have ha := Real.log_nonneg hA
        nlinarith [abs_nonneg t,mul_nonneg ha (abs_nonneg t),mul_le_mul_of_nonneg_left hu hB.le,
          mul_nonneg hB.le (abs_nonneg t)]


end LeanLab.ExceptionalSet.UpJ200.KnapowskiSec36Split1129

namespace LeanLab.ExceptionalSet.UpJ200.KnapowskiSec36Split1129
open Set Filter MeasureTheory DirichletCharacter Finset Metric Complex
open scoped Topology
open Real
theorem ks1129_leaf_knapowski_disc_log_824 {f : ℂ → ℂ} (hf : Differentiable ℂ f) {c s : ℂ}
    {a M η : ℝ} (ha : 0 < a) (hc : a ≤ ‖f c‖) (haM : a < M)
    (hsup : ∀ z : ℂ, ‖z-c‖ ≤ 5 → ‖f z‖ ≤ M) (hs : ‖s-c‖ ≤ 3) (hη : 0 < η)
    (hd : ∀ z : ℂ, ‖z-c‖ ≤ 4 → f z = 0 → η ≤ |s.im-z.im|) : f s ≠ 0 ∧ ‖logDeriv f s‖ ≤
      (LeanLab.HardyLittlewood1923.U1503.KW + 3/(LeanLab.HardyLittlewood1923.U1503.lZ*η)) * Real.log (M/a) := by
  have hn : f s ≠ 0 := by intro hz; have := hd s (by linarith) hz; simp at this; linarith
  refine ⟨hn, ?_⟩
  let g := fun z : ℂ => f (3*z)
  have hg : Differentiable ℂ g := hf.comp (differentiable_id.const_mul 3)
  have he (z : ℂ) : 3*(z/3)=z := by ring
  have hnorm (z : ℂ) : ‖3*z-c‖ = 3*‖z-c/3‖ := by
    rw [show 3*z-c=3*(z-c/3) by ring,norm_mul,Complex.norm_ofNat]
  have h := LeanLab.HardyLittlewood1923.U1503.bc_wide (f := g) hg (c := c/3) ha (by simpa [g,he] using hc)
    (M := M) (fun z hz => hsup _ (by rw [hnorm]; linarith)) haM (s := s/3) (by
      have H := hnorm (s/3); rw [he] at H; linarith) (by simpa [g,he] using hn) (η := η/3) (by positivity) (by
      intro z hz hdist
      have hb := hd (3*z) (by rw [hnorm]; linarith) hz
      have h1 := Complex.abs_im_le_norm (s-3*z)
      have h2 : ‖s-3*z‖ = 3*‖s/3-z‖ := by rw [show s-3*z=3*(s/3-z) by ring,norm_mul,Complex.norm_ofNat]
      rw [Complex.sub_im,h2] at h1
      linarith)
  have hder : deriv g (s/3) = deriv f s * 3 := by
    have hh := ((hf s).hasDerivAt.comp_of_eq (s/3) ((hasDerivAt_id' (s/3)).const_mul 3) (he s).symm)
    simpa [g,Function.comp_def] using hh.deriv
  rw [hder,show g (s/3)=f s by simp [g,he],show deriv f s*3/f s=3*logDeriv f s by simp [logDeriv_apply]; ring,
    norm_mul,Complex.norm_ofNat] at h
  have heq : 1/(LeanLab.HardyLittlewood1923.U1503.lZ*(η/3))=3/(LeanLab.HardyLittlewood1923.U1503.lZ*η) := by ring
  rw [heq] at h
  linarith [norm_nonneg (logDeriv f s)]


end LeanLab.ExceptionalSet.UpJ200.KnapowskiSec36Split1129

namespace LeanLab.ExceptionalSet.UpJ200.KnapowskiSec36Split1129
open Set Filter MeasureTheory DirichletCharacter Finset Metric Complex
open scoped Topology
open Real
theorem ks1129_leaf_knapowski_disc_ordinates_824 {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    {c : ℂ} {a M : ℝ} (ha : 0 < a) (hc : a ≤ ‖f c‖) (hM : 1 ≤ M)
    (hupper : ∀ z : ℂ, ‖z-c‖ ≤ 5 → ‖f z‖ ≤ M) : ∃ S : Finset ℝ, (S.card : ℝ) ≤ Real.log (M/a) / Real.log (5/4) ∧
      ∀ z : ℂ, ‖z-c‖ ≤ 4 → f z = 0 → z.im ∈ S := by
  classical
  have hc' : f c ≠ 0 := by intro h; simp [h] at hc; linarith
  obtain ⟨hfin,hcount⟩ := LeanLab.PNTPort.DirichletZF.U1482.jensen_count
    (c := c) (r := 4) (R := 5) (by norm_num) (by norm_num) hM
    (fun z _ => hf.analyticAt z) hc' (fun z hz => hupper z (by simpa [Metric.mem_sphere,dist_eq_norm] using hz.le))
  let Z := hfin.toFinset
  have hZ (z : ℂ) : z ∈ Z ↔ z ∈ Metric.closedBall c 4 ∧ f z = 0 := hfin.mem_toFinset
  have hne (z : ℂ) : analyticOrderAt f z ≠ ⊤ :=
    (show AnalyticOnNhd ℂ f Set.univ from fun x _ => hf.analyticAt x).analyticOrderAt_ne_top_of_isPreconnected
      isPreconnected_univ (x := c) (by trivial) (Set.mem_univ z) (by simp [(hf.analyticAt c).analyticOrderAt_eq_zero.mpr hc'])
  have hord (z : ℂ) (hz : z ∈ Z) : 1 ≤ analyticOrderNatAt f z := by
    have h0 : analyticOrderAt f z ≠ 0 := fun e => ((hf.analyticAt z).analyticOrderAt_eq_zero.mp e) ((hZ z).mp hz).2
    contrapose! h0
    rw [← Nat.cast_analyticOrderNatAt (hne z), show analyticOrderNatAt f z = 0 by omega, Nat.cast_zero]
  refine ⟨Z.image Complex.im, ?_, fun z hd h => Finset.mem_image.mpr ⟨z,
    (hZ z).mpr ⟨by simpa [Metric.mem_closedBall,dist_eq_norm] using hd,h⟩,rfl⟩⟩
  calc
    _ ≤ (Z.card : ℝ) := by exact_mod_cast Finset.card_image_le
    _ = ∑ z ∈ Z, (1 : ℝ) := by simp
    _ ≤ _ := Finset.sum_le_sum (fun z hz => (by exact_mod_cast hord z hz : (1:ℝ) ≤ analyticOrderNatAt f z))
    _ ≤ _ := hcount Z (fun z hz => ((hZ z).mp hz).1)
    _ ≤ _ := div_le_div_of_nonneg_right
      (Real.log_le_log (div_pos (by linarith) (norm_pos_iff.mpr hc'))
        (div_le_div_of_nonneg_left (by linarith) ha hc)) (Real.log_nonneg (by norm_num))


end LeanLab.ExceptionalSet.UpJ200.KnapowskiSec36Split1129

namespace LeanLab.ExceptionalSet.UpJ200.KnapowskiSec36Split1129
open Set Filter MeasureTheory DirichletCharacter Finset Metric Complex
open scoped Topology
open Real
theorem ks1129_leaf_knapowski_regular_log_824 :
    let regularChar824 {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) : ℂ → ℂ := (if χ = 1 then DirichletCharacter.LFunctionTrivChar₁ q else χ.LFunction);
    ∀ {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {s : ℂ} (hs : 1 ≤ |s.im|) (hne : regularChar824 χ s ≠ 0), χ.LFunction s ≠ 0 ∧ ‖logDeriv χ.LFunction s‖ ≤ ‖logDeriv (regularChar824 χ) s‖+1 := by
  intro regularChar824 q _inst1 χ s hs hne
  by_cases h : χ=1
  · subst χ
    have hn : s ≠ 1 := by intro e; norm_num [e] at hs
    have he : regularChar824 (1 : DirichletCharacter ℂ q) =ᶠ[𝓝 s]
        (fun z : ℂ => z-1)*(1 : DirichletCharacter ℂ q).LFunction := by
      filter_upwards [eventually_ne_nhds hn] with z hz
      simp [regularChar824,DirichletCharacter.LFunctionTrivChar₁,Function.update_of_ne hz,DirichletCharacter.LFunctionTrivChar]
    have hf : (1 : DirichletCharacter ℂ q).LFunction s ≠ 0 := by
      intro e; apply hne; rw [he.eq_of_nhds,Pi.mul_apply,e,mul_zero]
    refine ⟨hf, ?_⟩
    have hd : HasDerivAt (fun z : ℂ => z-1) 1 s := (hasDerivAt_id' s).sub_const 1
    have hsum := (logDeriv_congr_nhds he).eq_of_nhds
    rw [logDeriv_mul (f := fun z : ℂ => z-1) (g := (1 : DirichletCharacter ℂ q).LFunction) s (sub_ne_zero.mpr hn) hf hd.differentiableAt
      ((1 : DirichletCharacter ℂ q).differentiableAt_LFunction _ (.inl hn))] at hsum
    have hnorm : ‖logDeriv (fun z : ℂ => z-1) s‖ ≤ 1 := by
      rw [logDeriv_apply,hd.deriv,norm_div,norm_one,div_le_one (norm_pos_iff.mpr (sub_ne_zero.mpr hn))]
      exact hs.trans (by simpa using Complex.abs_im_le_norm (s-1))
    rw [show logDeriv (1 : DirichletCharacter ℂ q).LFunction s =
      logDeriv (regularChar824 (1 : DirichletCharacter ℂ q)) s-logDeriv (fun z : ℂ => z-1) s by rw [hsum]; ring]
    exact (norm_sub_le _ _).trans (by linarith)
  · simpa [regularChar824,h] using And.intro (by simpa [regularChar824,h] using hne : χ.LFunction s ≠ 0)
      (by linarith : ‖logDeriv χ.LFunction s‖ ≤ ‖logDeriv χ.LFunction s‖+1)


end LeanLab.ExceptionalSet.UpJ200.KnapowskiSec36Split1129

namespace LeanLab.ExceptionalSet.UpJ200.KnapowskiSec36Split1129
open Set Filter MeasureTheory DirichletCharacter Finset Metric Complex
open scoped Topology
open Real
theorem ks1129_leaf_knapowski_character_disc_824 {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) :
    let regularChar824 {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) : ℂ → ℂ := (if χ = 1 then DirichletCharacter.LFunctionTrivChar₁ q else χ.LFunction);
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 10 ≤ |t| →
      ∃ S : Finset ℝ, (S.card:ℝ) ≤ C*(1+|t|) ∧ ∀ σ τ η : ℝ,
        -1/2 ≤ σ → σ ≤ 13/4 → |τ-t| ≤ 1/2 → 0 < η → (∀ h ∈ S, η ≤ |τ-h|) →
          χ.LFunction (σ+τ*Complex.I) ≠ 0 ∧
          ‖logDeriv χ.LFunction (σ+τ*Complex.I)‖ ≤ C*(1+1/η)*(1+|t|) := by
  intro regularChar824
  open LeanLab.HardyLittlewood1923.U1503 in
  obtain ⟨hf,a,A,ha,ha1,hA,hh⟩ := ks1129_leaf_knapowski_disc_growth_824 χ
  let D := A+|Real.log a|
  have hD : 0 < D := by dsimp [D]; linarith [abs_nonneg (Real.log a)]
  let K := LeanLab.HardyLittlewood1923.U1503.KW
  let L := LeanLab.HardyLittlewood1923.U1503.lZ
  have hK : 0 < K := LeanLab.HardyLittlewood1923.U1503.KW_pos
  have hL : 0 < L := LeanLab.HardyLittlewood1923.U1503.lZ_pos
  have hl : 0 < Real.log (5/4) := Real.log_pos (by norm_num)
  let C := D/Real.log (5/4)+(K+3/L)*D+1
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C,hC,?_⟩
  intro t ht
  let X := 1+|t|
  let M := Real.exp (A*X)
  let c := (3:ℂ)/2+Complex.I*t
  have hX : 1 ≤ X := by dsimp [X]; linarith [abs_nonneg t]
  have hM : 1 < M := by simpa [M] using (Real.exp_lt_exp.mpr (mul_pos hA (by linarith : 0<X)))
  obtain ⟨hc,hsup⟩ := hh t ht
  obtain ⟨S,hn,hS⟩ := ks1129_leaf_knapowski_disc_ordinates_824 hf ha hc hM.le hsup
  have hlog : Real.log (M/a) ≤ D*X := by
    rw [Real.log_div (Real.exp_pos _).ne' ha.ne',Real.log_exp]
    dsimp [D]
    nlinarith [neg_le_abs (Real.log a),mul_le_mul_of_nonneg_left hX (abs_nonneg (Real.log a))]
  have hCX : D / Real.log (5/4) ≤ C := by
    have hP : 0 ≤ (K+3/L)*D := by positivity
    dsimp only [C]; linarith
  refine ⟨S,hn.trans ((div_le_div_of_nonneg_right hlog hl.le).trans ?_),?_⟩
  · change D*X/Real.log (5/4) ≤ C*X
    rw [show D*X/Real.log (5/4)=(D/Real.log (5/4))*X by ring]
    gcongr
  intro σ τ η hlo hhi hτ hη hsep
  let s : ℂ := σ+τ*Complex.I
  have hsr : (s-c).re=σ-3/2 := by simp [s,c]
  have hsi : (s-c).im=τ-t := by simp [s,c]
  have hd : ‖s-c‖ ≤ 3 := by
    have hh := Complex.norm_le_abs_re_add_abs_im (s-c)
    rw [hsr,hsi] at hh
    have : |σ-3/2| ≤ 2 := abs_le.mpr ⟨by linarith,by linarith⟩
    linarith
  have hι : s.im=τ := by simp [s]
  obtain ⟨hs,hdlog⟩ := ks1129_leaf_knapowski_disc_log_824 hf ha hc (ha1.trans_lt hM) hsup hd hη (by
    intro z hz hzero
    rw [hι]
    exact hsep z.im (hS z hz hzero))
  have hτ1 : 1 ≤ |s.im| := by rw [hι]; linarith [(abs_le.mp (abs_abs_sub_abs_le τ t)).1]
  obtain ⟨hne,hreg⟩ := ks1129_leaf_knapowski_regular_log_824 χ hτ1 hs
  refine ⟨hne,hreg.trans ?_⟩
  change ‖logDeriv (regularChar824 χ) s‖+1 ≤ C*(1+1/η)*X
  have hbound : K+3/(L*η) ≤ (K+3/L)*(1+1/η) := by
    rw [show 3/(L*η)=(3/L)*(1/η) by ring]
    nlinarith [div_nonneg (by norm_num : (0:ℝ)≤3) hL.le,mul_nonneg hK.le (one_div_nonneg.mpr hη.le)]
  have hB := (mul_le_mul_of_nonneg_left hlog (show 0 ≤ K+3/(L*η) by positivity)).trans
    (mul_le_mul_of_nonneg_right hbound (mul_nonneg hD.le (by linarith)))
  have hle : (K+3/L)*D+1 ≤ C := by dsimp [C]; linarith [div_nonneg hD.le hl.le]
  have ht' : 1 ≤ (1+1/η)*X := one_le_mul_of_one_le_of_one_le (by linarith [one_div_pos.mpr hη]) hX
  have hC' := mul_le_mul_of_nonneg_right hle (by linarith : 0 ≤ (1+1/η)*X)
  change ‖logDeriv (regularChar824 χ) s‖ ≤ (K+3/(L*η))*Real.log (M/a) at hdlog
  nlinarith


end LeanLab.ExceptionalSet.UpJ200.KnapowskiSec36Split1129

namespace LeanLab.ExceptionalSet.UpJ200.KnapowskiSec36Split1129
open Set Filter MeasureTheory DirichletCharacter Finset Metric Complex
open scoped Topology
open Real
theorem ks1129_leaf_knapowski_joint_height_824 {q : ℕ} [NeZero q] (χ₁ χ : DirichletCharacter ℂ q)
    {β : ℝ} (hβ : 3/4 ≤ β) (hβ' : β < 1) :
    let fKnap1129 {m : ℕ} [NeZero m] (χ₁ χ : DirichletCharacter ℂ m) (δ₁ : ℝ) (s : ℂ) : ℂ := (χ.LFunction s * (χ * χ₁).LFunction (s + (δ₁ : ℂ)));
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 10 ≤ |t| → ∃ τ : ℝ, |τ-t| ≤ 1/2 ∧
      ∀ σ : ℝ, -1/2 ≤ σ → σ ≤ 3 →
        fKnap1129 χ₁ χ (1-β) (σ+τ*Complex.I) ≠ 0 ∧
        ‖logDeriv (fKnap1129 χ₁ χ (1-β)) (σ+τ*Complex.I)‖ ≤ C*(1+|t|)^2 := by
  intro fKnap1129
  classical
  obtain ⟨A,hA,ha⟩ := ks1129_leaf_knapowski_character_disc_824 χ
  obtain ⟨B,hB,hb⟩ := ks1129_leaf_knapowski_character_disc_824 (χ*χ₁)
  refine ⟨(A+B)*(3+2*(A+B)),by positivity,?_⟩
  intro t ht
  obtain ⟨S,hS,hs⟩ := ha t ht
  obtain ⟨U,hU,hu⟩ := hb t ht
  let G := S ∪ U
  obtain ⟨τ,hτ,hfar⟩ := LeanLab.PNTPort.ZetaZeros.exists_far G (t-1/2)
  let η : ℝ := 1/(2*((G.card:ℝ)+1))
  have hη : 0 < η := by dsimp [η]; positivity
  have ht' : |τ-t| ≤ 1/2 := abs_le.mpr ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
  refine ⟨τ,ht',?_⟩
  intro σ hlo hhi
  let s : ℂ := σ+τ*Complex.I
  let d : ℂ := ((1-β:ℝ):ℂ)
  have he : (((σ+(1-β):ℝ):ℂ)+τ*Complex.I) = s+d := by dsimp [s,d]; push_cast; ring
  have h1 := hs σ τ η hlo (by linarith) ht' hη (fun b hh => hfar b (Finset.mem_union_left _ hh))
  have h2 := hu (σ+(1-β)) τ η (by linarith) (by linarith) ht' hη (fun b hh => hfar b (Finset.mem_union_right _ hh))
  rw [he] at h2
  have him : s.im ≠ 0 := by
    simp only [s,Complex.add_im,Complex.ofReal_im,Complex.mul_I_im,Complex.ofReal_re,zero_add]
    intro h; simp [h] at ht'; linarith
  have hn : s ≠ 1 := by intro e; simp [e] at him
  have hn' : s+d ≠ 1 := by intro e; have h := congrArg Complex.im e; simp [d] at h; exact him h
  have hd := (χ*χ₁).differentiableAt_LFunction _ (.inl hn')
  have hd' : DifferentiableAt ℂ (fun z : ℂ => z+d) s := differentiableAt_id.add_const _
  refine ⟨mul_ne_zero h1.1 h2.1,?_⟩
  change ‖logDeriv (χ.LFunction * ((χ*χ₁).LFunction ∘ fun z : ℂ => z+d)) s‖ ≤ _
  rw [logDeriv_mul (f := χ.LFunction) (g := (χ*χ₁).LFunction ∘ fun z : ℂ => z+d) s h1.1 h2.1
    (χ.differentiableAt_LFunction _ (.inl hn)) (hd.comp s hd'),
    logDeriv_comp (f := (χ*χ₁).LFunction) (g := fun z : ℂ => z+d) hd hd',
    (show deriv (fun z : ℂ => z+d) s = 1 from ((hasDerivAt_id' s).add_const d).deriv),mul_one]
  have hcard : (G.card:ℝ) ≤ (S.card:ℝ)+(U.card:ℝ) := by exact_mod_cast Finset.card_union_le S U
  have hI : 1/η = 2*((G.card:ℝ)+1) := by simp [η]
  have hB' : 1+1/η ≤ (3+2*(A+B))*(1+|t|) := by rw [hI]; nlinarith [abs_nonneg t]
  refine (norm_add_le _ _).trans ((add_le_add h1.2 h2.2).trans ?_)
  calc
    _ = (A+B)*(1+1/η)*(1+|t|) := by ring
    _ ≤ (A+B)*((3+2*(A+B))*(1+|t|))*(1+|t|) := by gcongr
    _ = _ := by ring


end LeanLab.ExceptionalSet.UpJ200.KnapowskiSec36Split1129

namespace LeanLab.ExceptionalSet.UpJ200.KnapowskiSec36Split1129
open Set Filter MeasureTheory DirichletCharacter Finset Metric Complex
open scoped Topology
open Real
theorem ks1129_leaf_knapowski_horizontal_sequence_824 {q : ℕ} [NeZero q] (χ₁ χ : DirichletCharacter ℂ q)
    {β α : ℝ} (hb : 3/4 ≤ β) (hb' : β < 1) (hα : 0 < α) {ρ : ℂ}
    (hρ : 1/2 ≤ ρ.re) (hρ' : ρ.re < 1) {r : ℕ} (hr : 3 ≤ r) :
    let fKnap1129 {m : ℕ} [NeZero m] (χ₁ χ : DirichletCharacter ℂ m) (δ₁ : ℝ) (s : ℂ) : ℂ := (χ.LFunction s * (χ * χ₁).LFunction (s + (δ₁ : ℂ)));
    let kerKnap1129 (A B : ℝ) (w : ℂ) : ℂ := (Complex.exp (A * w) * ((Complex.exp (B * w) - Complex.exp (-(B * w))) / (2 * B * w)));
    let aKnap1129 (α : ℝ) (ρ z : ℂ) : ℂ := (if z = ρ then 1 else kerKnap1129 (2 * α / (1 - ρ.re)) (α / (1 - ρ.re)) (z - ρ));
    let weightedLog824 {q : ℕ} [NeZero q] (χ₁ χ : DirichletCharacter ℂ q)
    (β α : ℝ) (ρ : ℂ) (r : ℕ) (z : ℂ) : ℂ := (aKnap1129 α ρ z ^ r * logDeriv (fKnap1129 χ₁ χ (1-β)) z);
    let g := weightedLog824 χ₁ χ β α ρ r
    ∃ l u : ℕ → ℝ, Tendsto l atTop atBot ∧ Tendsto u atTop atTop ∧ (∀ n, l n ≤ u n) ∧
      (∀ (n : ℕ) (σ : ℝ), -1/2 ≤ σ → σ ≤ 3 → ∀ t ∈ ({l n,u n} : Set ℝ), fKnap1129 χ₁ χ (1-β) (σ+t*Complex.I) ≠ 0) ∧
      Tendsto (fun n => HIntegral g (-1/2) (ρ.re+2) (l n)) atTop (𝓝 0) ∧
      Tendsto (fun n => HIntegral g (-1/2) (ρ.re+2) (u n)) atTop (𝓝 0) := by
  intro fKnap1129 kerKnap1129 aKnap1129 weightedLog824
  intro g
  obtain ⟨C,hC,hH⟩ := ks1129_leaf_knapowski_joint_height_824 χ₁ χ hb hb'
  obtain ⟨A,hA,hdecay⟩ := ks1129_leaf_knapowski_horizontal_decay_824 χ₁ χ β hα hρ hρ' hr hC
  let T := fun n : ℕ => (n:ℝ)+12+2*|ρ.im|
  have hT (n : ℕ) : 10 ≤ T n := by dsimp [T]; linarith [Nat.cast_nonneg (α := ℝ) n, abs_nonneg ρ.im]
  have hp (n : ℕ) : 10 ≤ |T n| := (hT n).trans (le_abs_self _)
  have hm (n : ℕ) : 10 ≤ |-T n| := by simpa using hp n
  choose u hu hU using fun n => hH (T n) (hp n)
  choose l hl hL using fun n => hH (-T n) (hm n)
  have hlow (n : ℕ) : l n ≤ -(n:ℝ) := by
    have h := (abs_le.mp (hl n)).2
    dsimp [T] at h
    linarith [abs_nonneg ρ.im]
  have hupp (n : ℕ) : (n:ℝ) ≤ u n := by
    have h := (abs_le.mp (hu n)).1
    dsimp [T] at h
    linarith [abs_nonneg ρ.im]
  refine ⟨l,u,tendsto_atBot_mono hlow (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop),
    tendsto_atTop_mono hupp tendsto_natCast_atTop_atTop, fun n => (hlow n).trans
      ((neg_le_self (Nat.cast_nonneg n)).trans (hupp n)), ?_, ?_, ?_⟩
  · intro n σ hσ hσ' t ht
    rcases ht with rfl|rfl
    · exact (hL n σ hσ hσ').1
    · exact (hU n σ hσ hσ').1
  all_goals
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    apply squeeze_zero (fun _ => norm_nonneg _) _ (show Tendsto (fun n : ℕ => A*(1/((n:ℝ)+1))) atTop (𝓝 0) by
      simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul A)
    intro n
    have hT' : |T n|=T n := abs_of_nonneg (by linarith [hT n])
    have hneed : 3+2*|ρ.im| ≤ |T n| := by rw [hT']; dsimp [T]; linarith [Nat.cast_nonneg (α := ℝ) n]
    have hcmp : A/(1+|T n|) ≤ A*(1/((n:ℝ)+1)) := by
      rw [mul_one_div,hT']
      exact div_le_div_of_nonneg_left hA (by positivity) (by dsimp [T]; linarith [abs_nonneg ρ.im])
  · exact (hdecay (-T n) (l n) (by simpa using hneed) (hl n)
      (fun σ hσ hσ' => (hL n σ hσ hσ').2)).trans (by simpa using hcmp)
  · exact (hdecay (T n) (u n) hneed (hu n) (fun σ hσ hσ' => (hU n σ hσ hσ').2)).trans hcmp


end LeanLab.ExceptionalSet.UpJ200.KnapowskiSec36Split1129

namespace LeanLab.ExceptionalSet.UpJ200.KnapowskiSec36Split1129
open Set Filter MeasureTheory DirichletCharacter Finset Metric Complex
open scoped Topology
open Real
theorem ks1129_leaf_knapowski_rectangle_limit_824 {g W : ℂ → ℂ} {L R : ℝ} (hLR : L ≤ R)
    (hW : Summable (fun z => ‖W z‖)) (hstrip : ∀ z, W z ≠ 0 → L ≤ z.re ∧ z.re ≤ R)
    {l u : ℕ → ℝ} (hl : Tendsto l atTop atBot) (hu : Tendsto u atTop atTop)
    (hlu : ∀ n, l n ≤ u n)
    (hleft : Integrable (fun t : ℝ => g (L+t*Complex.I)))
    (hright : Integrable (fun t : ℝ => g (R+t*Complex.I)))
    (hbottom : Tendsto (fun n => HIntegral g L R (l n)) atTop (𝓝 0))
    (htop : Tendsto (fun n => HIntegral g L R (u n)) atTop (𝓝 0))
    (hrect : ∀ n, RectangleIntegral' g ⟨L,l n⟩ ⟨R,u n⟩ =
      ∑' z : ℂ, (Complex.Rectangle ⟨L,l n⟩ ⟨R,u n⟩).indicator W z) : (((2*Real.pi)⁻¹ : ℝ):ℂ)*((∫ t : ℝ, g (R+t*Complex.I))-(∫ t : ℝ, g (L+t*Complex.I))) =
      ∑' z : ℂ, W z := by
  classical
  let V := fun n => Complex.Rectangle ⟨L,l n⟩ ⟨R,u n⟩
  have hsum : Tendsto (fun n => ∑' z : ℂ, (V n).indicator W z) atTop (𝓝 (∑' z : ℂ,W z)) := by
    apply tendsto_tsum_of_dominated_convergence hW
    · intro z
      by_cases h0 : W z = 0
      · simpa [Set.indicator_apply,h0] using (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0:ℂ)) atTop (𝓝 0))
      · apply Filter.Tendsto.congr' _ tendsto_const_nhds
        filter_upwards [hl.eventually_le_atBot z.im,hu.eventually_ge_atTop z.im] with n hn hm
        have hz : z ∈ V n := by
          change z.re ∈ Set.uIcc L R ∧ z.im ∈ Set.uIcc (l n) (u n)
          rw [Set.uIcc_of_le hLR,Set.uIcc_of_le (hlu n)]
          exact ⟨hstrip z h0,hn,hm⟩
        exact (Set.indicator_of_mem hz W).symm
    · exact Filter.Eventually.of_forall (fun n z => by by_cases hz : z ∈ V n <;> simp [Set.indicator_apply,hz])
  have ir := intervalIntegral_tendsto_integral hright hl hu
  have il := intervalIntegral_tendsto_integral hleft hl hu
  have hlim := (((hbottom.sub htop).add (ir.const_mul Complex.I)).sub (il.const_mul Complex.I)).const_mul
    (1/(2*Real.pi*Complex.I))
  have hlim' : Tendsto (fun n => RectangleIntegral' g ⟨L,l n⟩ ⟨R,u n⟩) atTop
      (𝓝 ((1/(2*Real.pi*Complex.I))*(0-0+Complex.I*(∫ t : ℝ,g (R+t*Complex.I))-Complex.I*(∫ t : ℝ,g (L+t*Complex.I))))) := by
    simpa only [RectangleIntegral',RectangleIntegral,VIntegral,smul_eq_mul] using hlim
  have h := tendsto_nhds_unique hlim' (hsum.congr (fun n => (hrect n).symm))
  rw [← h]
  push_cast
  field_simp [Real.pi_ne_zero,Complex.I_ne_zero]
  <;> ring


end LeanLab.ExceptionalSet.UpJ200.KnapowskiSec36Split1129

namespace LeanLab.ExceptionalSet.UpJ200.KnapowskiSec36Split1129
open Set Filter MeasureTheory DirichletCharacter Finset Metric Complex
open scoped Topology
open Real
theorem ks1129_leaf_knapowski_vertical_integrals_824 {q : ℕ} [NeZero q] (χ₁ χ : DirichletCharacter ℂ q)
    (β α : ℝ) {ρ : ℂ} (hρ : 1/2 ≤ ρ.re) (r : ℕ) :
    let fKnap1129 {m : ℕ} [NeZero m] (χ₁ χ : DirichletCharacter ℂ m) (δ₁ : ℝ) (s : ℂ) : ℂ := (χ.LFunction s * (χ * χ₁).LFunction (s + (δ₁ : ℂ)));
    let kerKnap1129 (A B : ℝ) (w : ℂ) : ℂ := (Complex.exp (A * w) * ((Complex.exp (B * w) - Complex.exp (-(B * w))) / (2 * B * w)));
    let leftIntegral824 {q : ℕ} [NeZero q] (χ₁ χ : DirichletCharacter ℂ q)
    (β α : ℝ) (ρ : ℂ) (r : ℕ) : ℂ := ((((2 * Real.pi)⁻¹ : ℝ) : ℂ) * ∫ t : ℝ,
    let w : ℂ := ((-1/2-ρ.re : ℝ) : ℂ) + t*Complex.I
    kerKnap1129 (2*α/(1-ρ.re)) (α/(1-ρ.re)) w ^ r * logDeriv (fKnap1129 χ₁ χ (1-β)) (ρ+w));
    let JrKnap1129 {m : ℕ} [NeZero m] (χ₁ χ : DirichletCharacter ℂ m) (δ₁ α : ℝ) (ρ : ℂ)
    (r : ℕ) : ℂ := (-(((2 * Real.pi)⁻¹ : ℝ) : ℂ) * ∫ t : ℝ,
    kerKnap1129 (2 * α / (1 - ρ.re)) (α / (1 - ρ.re)) (2 + t * Complex.I) ^ r *
      logDeriv (fKnap1129 χ₁ χ δ₁) (ρ + (2 + t * Complex.I)));
    let aKnap1129 (α : ℝ) (ρ z : ℂ) : ℂ := (if z = ρ then 1 else kerKnap1129 (2 * α / (1 - ρ.re)) (α / (1 - ρ.re)) (z - ρ));
    let weightedLog824 {q : ℕ} [NeZero q] (χ₁ χ : DirichletCharacter ℂ q)
    (β α : ℝ) (ρ : ℂ) (r : ℕ) (z : ℂ) : ℂ := (aKnap1129 α ρ z ^ r * logDeriv (fKnap1129 χ₁ χ (1-β)) z);
    let g := weightedLog824 χ₁ χ β α ρ r
    let c : ℂ := ((2*Real.pi)⁻¹ : ℝ)
    JrKnap1129 χ₁ χ (1-β) α ρ r = -c*∫ t : ℝ, g ((ρ.re+2:ℝ)+t*Complex.I) ∧
      leftIntegral824 χ₁ χ β α ρ r = c*∫ t : ℝ, g ((-1/2:ℝ)+t*Complex.I) := by
  intro fKnap1129 kerKnap1129 leftIntegral824 JrKnap1129 aKnap1129 weightedLog824
  intro g c
  have he (x : ℝ) (hx : x ≠ 0) :
      (∫ t : ℝ, g ((ρ.re+x:ℝ)+t*Complex.I)) =
      ∫ t : ℝ, let w : ℂ := (x:ℂ)+t*Complex.I
               kerKnap1129 (2*α/(1-ρ.re)) (α/(1-ρ.re)) w ^ r * logDeriv (fKnap1129 χ₁ χ (1-β)) (ρ+w) := by
    rw [← MeasureTheory.integral_add_left_eq_self (fun t : ℝ => g ((ρ.re+x:ℝ)+t*Complex.I)) ρ.im]
    exact integral_congr_ae (Filter.Eventually.of_forall (ks1129_leaf_knapowski_vertical_param_824 χ₁ χ β α ρ r hx))
  constructor
  · rw [he 2 (by norm_num)]
    rfl
  · have hh := he (-1/2-ρ.re) (by linarith)
    rw [show ρ.re+(-1/2-ρ.re)=-1/2 by ring] at hh
    rw [hh]


end LeanLab.ExceptionalSet.UpJ200.KnapowskiSec36Split1129

namespace LeanLab.ExceptionalSet.UpJ200.KnapowskiSec36Split1129
open Set Filter MeasureTheory DirichletCharacter Finset Metric Complex
open scoped Topology
open Real
theorem ks1129_leaf_knapowski_vertical_right_824 {q : ℕ} [NeZero q] (χ₁ χ : DirichletCharacter ℂ q)
    {β α : ℝ} (hβ : β < 1) (hα : 0 < α) {ρ : ℂ} (hρ : 1/2 ≤ ρ.re) (hρ' : ρ.re < 1)
    {r : ℕ} (hr : 2 ≤ r) :
    let fKnap1129 {m : ℕ} [NeZero m] (χ₁ χ : DirichletCharacter ℂ m) (δ₁ : ℝ) (s : ℂ) : ℂ := (χ.LFunction s * (χ * χ₁).LFunction (s + (δ₁ : ℂ)));
    let kerKnap1129 (A B : ℝ) (w : ℂ) : ℂ := (Complex.exp (A * w) * ((Complex.exp (B * w) - Complex.exp (-(B * w))) / (2 * B * w)));
    let aKnap1129 (α : ℝ) (ρ z : ℂ) : ℂ := (if z = ρ then 1 else kerKnap1129 (2 * α / (1 - ρ.re)) (α / (1 - ρ.re)) (z - ρ));
    let weightedLog824 {q : ℕ} [NeZero q] (χ₁ χ : DirichletCharacter ℂ q)
    (β α : ℝ) (ρ : ℂ) (r : ℕ) (z : ℂ) : ℂ := (aKnap1129 α ρ z ^ r * logDeriv (fKnap1129 χ₁ χ (1-β)) z);
    let charFactor824 {m : ℕ} (χ₁ χ : DirichletCharacter ℂ m) (d : ℝ) (n : ℕ) : ℂ := (χ (n : ZMod m) * (1 + χ₁ (n : ZMod m) * (((n : ℝ) ^ (-d) : ℝ) : ℂ)));
    Integrable (fun t : ℝ => weightedLog824 χ₁ χ β α ρ r ((ρ.re+2 : ℝ)+t*Complex.I)) := by
  intro fKnap1129 kerKnap1129 aKnap1129 weightedLog824 charFactor824
  let u := fun t : ℝ => weightedLog824 χ₁ χ β α ρ r ((ρ.re+2 : ℝ)+t*Complex.I)
  have hum : Measurable u := (ks1129_leaf_knapowski_weighted_mero_824 χ₁ χ β hα hρ' r).2.measurable.comp (by fun_prop)
  apply ((measurePreserving_add_left volume ρ.im).integrable_comp hum.aestronglyMeasurable).mp
  let B := α/(1-ρ.re)
  have hB : 0 < B := div_pos hα (sub_pos.mpr hρ')
  let w := fun t : ℝ => (2:ℂ)+t*Complex.I
  let a := fun n : ℕ => (ArithmeticFunction.vonMangoldt n : ℂ)*charFactor824 χ₁ χ (1-β) n
  let H := fun n : ℕ => ‖a n/(n:ℂ)^(ρ+2)‖
  have hd : 0 ≤ 1-β := by linarith
  have hs : 1 < (ρ+2).re := by simp; linarith
  have hsum : Summable H := (ks1129_leaf_knapowski_log_series_824 χ₁ χ hd hs).summable.norm
  have hker := ks1129_leaf_knapowski_right_integrable_824 hB hr
  refine (hker.norm.const_mul (∑' n, H n)).mono' ((hum.comp (by fun_prop)).aestronglyMeasurable) ?_
  apply Filter.Eventually.of_forall
  intro t
  change ‖u (ρ.im+t)‖ ≤ _
  rw [show u (ρ.im+t) = _ from ks1129_leaf_knapowski_vertical_param_824 χ₁ χ β α ρ r (x := 2) (by norm_num) t,
    show 2*α/(1-ρ.re)=2*B by dsimp [B]; ring,norm_mul]
  have hre : (ρ+w t).re=(ρ+2).re := by simp [w]
  have hnorm (n : ℕ) : ‖a n/(n:ℂ)^(ρ+w t)‖=H n := by
    by_cases hn : n = 0
    · simp [hn,a,H]
    · simp only [H,norm_div,Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn),hre]
  have h := ks1129_leaf_knapowski_log_series_824 χ₁ χ hd (s := ρ+w t) (by rwa [hre])
  have hb := norm_tsum_le_tsum_norm h.summable.norm
  rw [h.tsum_eq,norm_neg] at hb
  change ‖logDeriv _ _‖ ≤ ∑' n, ‖a n/(n:ℂ)^(ρ+w t)‖ at hb
  simp_rw [hnorm] at hb
  rw [mul_comm (∑' n,H n)]
  exact mul_le_mul_of_nonneg_left hb (norm_nonneg _)


end LeanLab.ExceptionalSet.UpJ200.KnapowskiSec36Split1129

namespace LeanLab.ExceptionalSet.UpJ200.KnapowskiSec36Split1129
open Set Filter MeasureTheory DirichletCharacter Finset Metric Complex
open scoped Topology
open Real
theorem ks1129_leaf_knapowski_shift_identity_824 :
    let fKnap1129 {m : ℕ} [NeZero m] (χ₁ χ : DirichletCharacter ℂ m) (δ₁ : ℝ) (s : ℂ) : ℂ := (χ.LFunction s * (χ * χ₁).LFunction (s + (δ₁ : ℂ)));
    let kerKnap1129 (A B : ℝ) (w : ℂ) : ℂ := (Complex.exp (A * w) * ((Complex.exp (B * w) - Complex.exp (-(B * w))) / (2 * B * w)));
    let leftIntegral824 {q : ℕ} [NeZero q] (χ₁ χ : DirichletCharacter ℂ q)
    (β α : ℝ) (ρ : ℂ) (r : ℕ) : ℂ := ((((2 * Real.pi)⁻¹ : ℝ) : ℂ) * ∫ t : ℝ,
    let w : ℂ := ((-1/2-ρ.re : ℝ) : ℂ) + t*Complex.I
    kerKnap1129 (2*α/(1-ρ.re)) (α/(1-ρ.re)) w ^ r * logDeriv (fKnap1129 χ₁ χ (1-β)) (ρ+w));
    let aKnap1129 (α : ℝ) (ρ z : ℂ) : ℂ := (if z = ρ then 1 else kerKnap1129 (2 * α / (1 - ρ.re)) (α / (1 - ρ.re)) (z - ρ));
    let zeroSumKnap1129 {m : ℕ} [NeZero m] (χ₁ χ : DirichletCharacter ℂ m) (β₁ α : ℝ)
    (ρ : ℂ) (S : Set ℂ) (r : ℕ) : ℂ := (∑' z : ℂ, S.indicator
    (fun z => (analyticOrderNatAt (fKnap1129 χ₁ χ (1 - β₁)) z : ℂ) * aKnap1129 α ρ z ^ r) z);
    let JrKnap1129 {m : ℕ} [NeZero m] (χ₁ χ : DirichletCharacter ℂ m) (δ₁ α : ℝ) (ρ : ℂ)
    (r : ℕ) : ℂ := (-(((2 * Real.pi)⁻¹ : ℝ) : ℂ) * ∫ t : ℝ,
    kerKnap1129 (2 * α / (1 - ρ.re)) (α / (1 - ρ.re)) (2 + t * Complex.I) ^ r *
      logDeriv (fKnap1129 χ₁ χ δ₁) (ρ + (2 + t * Complex.I)));
    let weightedLog824 {q : ℕ} [NeZero q] (χ₁ χ : DirichletCharacter ℂ q)
    (β α : ℝ) (ρ : ℂ) (r : ℕ) (z : ℂ) : ℂ := (aKnap1129 α ρ z ^ r * logDeriv (fKnap1129 χ₁ χ (1-β)) z);
    let zerosKnap1129 {m : ℕ} [NeZero m] (χ₁ χ : DirichletCharacter ℂ m) (β₁ : ℝ) : Set ℂ := ({z | z ≠ (β₁ : ℂ) ∧ -1 / 2 < z.re ∧ fKnap1129 χ₁ χ (1 - β₁) z = 0});
    ∀ {q : ℕ} [NeZero q] (χ₁ χ : DirichletCharacter ℂ q)
    (hq : 2 ≤ q) (hχ : χ ≠ 1) {β α : ℝ} (hb : 3/4 ≤ β) (hb' : β < 1) (hα : 1 < α)
    {ρ : ℂ} (hρ : 1/2 ≤ ρ.re) (hρ' : ρ.re < 1) {r : ℕ} (hr : 12 ≤ r)
    (he : meromorphicOrderAt (fKnap1129 χ₁ χ (1-β)) (β:ℂ) = 0)
    (hleft : Integrable (fun t : ℝ => weightedLog824 χ₁ χ β α ρ r ((-1/2:ℝ)+t*Complex.I))), JrKnap1129 χ₁ χ (1-β) α ρ r = -zeroSumKnap1129 χ₁ χ β α ρ (zerosKnap1129 χ₁ χ β) r -
      leftIntegral824 χ₁ χ β α ρ r := by
  intro fKnap1129 kerKnap1129 leftIntegral824 aKnap1129 zeroSumKnap1129 JrKnap1129 weightedLog824 zerosKnap1129 q _inst1 χ₁ χ hq hχ β α hb hb' hα ρ hρ hρ' r hr he hleft
  classical
  let Z := zerosKnap1129 χ₁ χ β
  let f := fKnap1129 χ₁ χ (1-β)
  let W := Z.indicator (fun z => (analyticOrderNatAt f z : ℂ)*aKnap1129 α ρ z ^ r)
  let g := weightedLog824 χ₁ χ β α ρ r
  have ha : 0 < α := by linarith
  have hsum := ks1129_leaf_knapowski_residue_summable_824 χ₁ χ hq hχ hb' hα hρ hρ' hr
  have hs : Summable (fun z => ‖W z‖) := hsum.congr (fun z => by
    by_cases h : z ∈ Z
    · change Z.indicator _ z = ‖Z.indicator _ z‖
      simp only [Set.indicator_of_mem h,norm_mul,norm_pow,Complex.norm_natCast]
      rfl
    · change Z.indicator _ z = ‖Z.indicator _ z‖
      simp [h])
  have hstrip (z : ℂ) (hz : W z ≠ 0) : -1/2 ≤ z.re ∧ z.re ≤ ρ.re+2 := by
    have h : z ∈ Z := by contrapose! hz; simp [W,hz]
    exact ⟨h.2.1.le, by linarith [ks1129_leaf_knapowski_zero_re_824 χ₁ χ hb' hχ h]⟩
  obtain ⟨l,u,hl,hu,hlu,hside,hbot,htop⟩ := ks1129_leaf_knapowski_horizontal_sequence_824 χ₁ χ hb hb' ha hρ hρ' (by omega : 3 ≤ r)
  have hr' := ks1129_leaf_knapowski_vertical_right_824 χ₁ χ hb' ha hρ hρ' (by omega : 2 ≤ r)
  have hi := ks1129_leaf_knapowski_rectangle_limit_824 (g := g) (W := W) (by linarith : -1/2 ≤ ρ.re+2)
    hs hstrip hl hu hlu hleft hr' hbot htop (fun n =>
      ks1129_leaf_knapowski_finite_shift_824 χ₁ χ hχ hb hb' ha hρ hρ' r he (hlu n) (hside n))
  obtain ⟨hj,hl'⟩ := ks1129_leaf_knapowski_vertical_integrals_824 χ₁ χ β α hρ r
  have hj' : JrKnap1129 χ₁ χ (1 - β) α ρ r = -(((2 * Real.pi)⁻¹ : ℝ) : ℂ) * ∫ t : ℝ, g ((ρ.re + 2 : ℝ) + t * Complex.I) := hj
  have hl'' : leftIntegral824 χ₁ χ β α ρ r = (((2 * Real.pi)⁻¹ : ℝ) : ℂ) * ∫ t : ℝ, g ((-1/2 : ℝ) + t * Complex.I) := hl'
  rw [hj', hl'']
  have hZ : zeroSumKnap1129 χ₁ χ β α ρ (zerosKnap1129 χ₁ χ β) r = ∑' z : ℂ, W z := rfl
  rw [hZ]
  change _ = -(∑' z : ℂ,W z)-_
  rw [← hi]
  dsimp only [g]
  ring


end LeanLab.ExceptionalSet.UpJ200.KnapowskiSec36Split1129

namespace LeanLab.ExceptionalSet.UpJ200.KnapowskiSec36Split1129
open Real Finset DirichletCharacter
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSplit1129
open LeanLab.ExceptionalSet.UpJ200.KnapowskiTuran1129
theorem ks1129_leaf_knapowski_display41_42_1129 :
    let fKnap1129 {m : ℕ} [NeZero m] (χ₁ χ : DirichletCharacter ℂ m) (δ₁ : ℝ) (s : ℂ) : ℂ := (χ.LFunction s * (χ * χ₁).LFunction (s + (δ₁ : ℂ)));
    let kerKnap1129 (A B : ℝ) (w : ℂ) : ℂ := (Complex.exp (A * w) * ((Complex.exp (B * w) - Complex.exp (-(B * w))) / (2 * B * w)));
    let leftIntegral824 {q : ℕ} [NeZero q] (χ₁ χ : DirichletCharacter ℂ q)
    (β α : ℝ) (ρ : ℂ) (r : ℕ) : ℂ := ((((2 * Real.pi)⁻¹ : ℝ) : ℂ) * ∫ t : ℝ,
    let w : ℂ := ((-1/2-ρ.re : ℝ) : ℂ) + t*Complex.I
    kerKnap1129 (2*α/(1-ρ.re)) (α/(1-ρ.re)) w ^ r * logDeriv (fKnap1129 χ₁ χ (1-β)) (ρ+w));
    let lamKnap1129 (m : ℕ) (ρ : ℂ) : ℝ := ((1 - ρ.re) * Real.log (m * (1 + |ρ.im|)));
    let aKnap1129 (α : ℝ) (ρ z : ℂ) : ℂ := (if z = ρ then 1 else kerKnap1129 (2 * α / (1 - ρ.re)) (α / (1 - ρ.re)) (z - ρ));
    let zeroSumKnap1129 {m : ℕ} [NeZero m] (χ₁ χ : DirichletCharacter ℂ m) (β₁ α : ℝ)
    (ρ : ℂ) (S : Set ℂ) (r : ℕ) : ℂ := (∑' z : ℂ, S.indicator
    (fun z => (analyticOrderNatAt (fKnap1129 χ₁ χ (1 - β₁)) z : ℂ) * aKnap1129 α ρ z ^ r) z);
    let JrKnap1129 {m : ℕ} [NeZero m] (χ₁ χ : DirichletCharacter ℂ m) (δ₁ α : ℝ) (ρ : ℂ)
    (r : ℕ) : ℂ := (-(((2 * Real.pi)⁻¹ : ℝ) : ℂ) * ∫ t : ℝ,
    kerKnap1129 (2 * α / (1 - ρ.re)) (α / (1 - ρ.re)) (2 + t * Complex.I) ^ r *
      logDeriv (fKnap1129 χ₁ χ δ₁) (ρ + (2 + t * Complex.I)));
    let zerosKnap1129 {m : ℕ} [NeZero m] (χ₁ χ : DirichletCharacter ℂ m) (β₁ : ℝ) : Set ℂ := ({z | z ≠ (β₁ : ℂ) ∧ -1 / 2 < z.re ∧ fKnap1129 χ₁ χ (1 - β₁) z = 0});
    ∀ c₁₂ α : ℝ, 12 ≤ c₁₂ → 1 < α →
    ∃ c₀ K : ℝ, 0 < c₀ ∧
    ∀ (m : ℕ) (_ : NeZero m) (χ₁ χ : DirichletCharacter ℂ m) (β₁ : ℝ),
      K ≤ (m : ℝ) → 1 - c₀ / Real.log m < β₁ → β₁ < 1 → χ₁ ≠ 1 → χ₁ * χ₁ = 1 →
      χ₁.LFunction (β₁ : ℂ) = 0 → χ ≠ 1 →
      ∀ ρ : ℂ, ρ ≠ (β₁ : ℂ) → fKnap1129 χ₁ χ (1 - β₁) ρ = 0 → 1 / 2 ≤ ρ.re → ρ.re < 1 →
      ∀ r : ℕ, 12 ≤ r → c₁₂ * lamKnap1129 m ρ ≤ r →
        Summable (fun z : ℂ => (zerosKnap1129 χ₁ χ β₁).indicator
          (fun z => (analyticOrderNatAt (fKnap1129 χ₁ χ (1 - β₁)) z : ℝ) *
            ‖aKnap1129 α ρ z‖ ^ r) z) ∧
        ‖zeroSumKnap1129 χ₁ χ β₁ α ρ (zerosKnap1129 χ₁ χ β₁) r‖ - 1 / α ^ r ≤
          ‖JrKnap1129 χ₁ χ (1 - β₁) α ρ r‖ := by
  intro fKnap1129 kerKnap1129 leftIntegral824 lamKnap1129 aKnap1129 zeroSumKnap1129 JrKnap1129 zerosKnap1129
  intro c α hc hα
  obtain ⟨b,hb,hregular⟩ := ks1129_leaf_knapowski_exceptional_order_824
  obtain ⟨K,hsmall⟩ := ks1129_leaf_knapowski_left_small_824
  refine ⟨min b 1,max K (Real.exp 4),lt_min hb one_pos,?_⟩
  intro q hq χ₁ χ β hK hβ hβ' hχ₁ hquad hz hχ ρ _ _ hρ hρ' r hr hrc
  have he := (le_max_right K (Real.exp 4)).trans hK
  have hqpos : (0:ℝ) < q := (Real.exp_pos _).trans_le he
  have hlog : 4 ≤ Real.log q := (Real.le_log_iff_exp_le hqpos).mpr he
  have hq2 : 2 ≤ q := by
    have H := Real.add_one_le_exp 4
    exact_mod_cast (by linarith : (2:ℝ) ≤ q)
  have hden : 0 < Real.log q := by linarith
  have h1 := div_le_div_of_nonneg_right (min_le_left b 1) hden.le
  have h2 := div_le_div_of_nonneg_right (min_le_right b 1) hden.le
  have hrec : 1/Real.log q ≤ 1/4 := by apply one_div_le_one_div_of_le <;> linarith
  have hb' : 3/4 ≤ β := by linarith
  have hX : (1:ℝ) ≤ q*(1+|ρ.im|) := by
    apply one_le_mul_of_one_le_of_one_le
    · exact_mod_cast (by omega : 1 ≤ q)
    · linarith [abs_nonneg ρ.im]
  have hl : 0 ≤ lamKnap1129 q ρ := mul_nonneg (sub_nonneg.mpr hρ'.le) (Real.log_nonneg hX)
  obtain ⟨hint,hnorm⟩ := hsmall q χ₁ χ β α ρ r ((le_max_left _ _).trans hK) hb' hβ' hα hρ hρ' hr
    ((mul_le_mul_of_nonneg_right hc hl).trans hrc)
  have H := ks1129_leaf_knapowski_shift_identity_824 χ₁ χ hq2 hχ hb' hβ' hα hρ hρ' hr
    (hregular q χ₁ χ β hq2 (by linarith) hβ' hχ₁ hquad hz hχ) hint
  refine ⟨ks1129_leaf_knapowski_residue_summable_824 χ₁ χ hq2 hχ hβ' hα hρ hρ' hr,?_⟩
  let S := zeroSumKnap1129 χ₁ χ β α ρ (zerosKnap1129 χ₁ χ β) r
  let J := JrKnap1129 χ₁ χ (1-β) α ρ r
  let Ileft := leftIntegral824 χ₁ χ β α ρ r
  change J = -S-Ileft at H
  change ‖S‖-1/α^r ≤ ‖J‖
  have hh : -S = J+Ileft := by rw [H]; ring
  have hh' := norm_add_le J Ileft
  rw [← hh,norm_neg] at hh'
  have hnorm' : ‖Ileft‖ ≤ 1 / α ^ r := hnorm
  linarith


end LeanLab.ExceptionalSet.UpJ200.KnapowskiSec36Split1129

namespace LeanLab.ExceptionalSet.UpJ200.KnapowskiSec36Split1129
open Set Filter MeasureTheory DirichletCharacter Finset Metric Complex
open scoped Topology
theorem ks1129_leaf_knapowski_height_exponent_824 {α c x δ L H r : ℝ}
    (hα : 0 < α) (hδ : 0 < δ) (hL : 0 < L) (hc : 0 ≤ c) (hr : 0 ≤ r)
    (hx : x ≤ 1 / (α * L)) (hH : H ≤ 2 * L) (hup : r ≤ c * (δ * H)) : 3 * (α / δ) * x * r ≤ 7 * c := by
  have hx' := (le_div_iff₀ (mul_pos hα hL)).mp hx
  have h1 : 3 * (α / δ) * x * r ≤ 3 * r / (δ * L) := by
    rw [le_div_iff₀ (mul_pos hδ hL)]
    field_simp [hδ.ne']
    nlinarith [mul_le_mul_of_nonneg_right hx' hr]
  apply h1.trans
  rw [div_le_iff₀ (mul_pos hδ hL)]
  nlinarith [mul_le_mul_of_nonneg_left hH (mul_nonneg hc hδ.le),
    mul_nonneg (mul_nonneg hc hδ.le) hL.le]


end LeanLab.ExceptionalSet.UpJ200.KnapowskiSec36Split1129

namespace LeanLab.ExceptionalSet.UpJ200.KnapowskiSec36Split1129
open Real Finset DirichletCharacter
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSplit1129
open LeanLab.ExceptionalSet.UpJ200.KnapowskiTuran1129
theorem ks1129_leaf_knapowski_display51_far_1129 :
    let lamKnap1129 (m : ℕ) (ρ : ℂ) : ℝ := ((1 - ρ.re) * Real.log (m * (1 + |ρ.im|)));
    let nearQKnap1129 (ρ : ℂ) : Set ℂ := ({z | |z.im - ρ.im| ≤ 1 - ρ.re ∧ 1 - 2 * (1 - ρ.re) ≤ z.re ∧ z.re ≤ 1});
    let farBoxIndex824 (ρ z : ℂ) : Bool × ℕ × ℕ := ((decide (ρ.im ≤ z.im), ⌊(ρ.re-z.re) / (1-ρ.re)⌋₊,
    ⌊|z.im-ρ.im| / (1-ρ.re)⌋₊));
    let kerKnap1129 (A B : ℝ) (w : ℂ) : ℂ := (Complex.exp (A * w) * ((Complex.exp (B * w) - Complex.exp (-(B * w))) / (2 * B * w)));
    let aKnap1129 (α : ℝ) (ρ z : ℂ) : ℂ := (if z = ρ then 1 else kerKnap1129 (2 * α / (1 - ρ.re)) (α / (1 - ρ.re)) (z - ρ));
    let fKnap1129 {m : ℕ} [NeZero m] (χ₁ χ : DirichletCharacter ℂ m) (δ₁ : ℝ) (s : ℂ) : ℂ := (χ.LFunction s * (χ * χ₁).LFunction (s + (δ₁ : ℂ)));
    let absZeroSumKnap1129 {m : ℕ} [NeZero m] (χ₁ χ : DirichletCharacter ℂ m) (β₁ α : ℝ)
    (ρ : ℂ) (S : Set ℂ) (r : ℕ) : ℝ := (∑' z : ℂ, S.indicator
    (fun z => (analyticOrderNatAt (fKnap1129 χ₁ χ (1 - β₁)) z : ℝ) * ‖aKnap1129 α ρ z‖ ^ r) z);
    let zerosKnap1129 {m : ℕ} [NeZero m] (χ₁ χ : DirichletCharacter ℂ m) (β₁ : ℝ) : Set ℂ := ({z | z ≠ (β₁ : ℂ) ∧ -1 / 2 < z.re ∧ fKnap1129 χ₁ χ (1 - β₁) z = 0});
    ∀ c₁₂ c₁₃ : ℝ, 12 ≤ c₁₂ → c₁₂ ≤ c₁₃ →
    ∃ c₂₃ : ℝ, 0 < c₂₃ ∧ ∀ α : ℝ, 1 < α → ∃ c₀ K : ℝ, 0 < c₀ ∧
    ∀ (m : ℕ) (_ : NeZero m) (χ₁ χ : DirichletCharacter ℂ m) (β₁ : ℝ),
      K ≤ (m : ℝ) → 1 - c₀ / Real.log m < β₁ → β₁ < 1 → χ₁ ≠ 1 → χ₁ * χ₁ = 1 →
      χ₁.LFunction (β₁ : ℂ) = 0 → χ ≠ 1 →
        ∀ ρ₀ : ℂ, 1 / 2 ≤ ρ₀.re → ρ₀ ≠ (β₁ : ℂ) →
          χ.LFunction ρ₀ * (χ * χ₁).LFunction (ρ₀ + ((1 - β₁ : ℝ) : ℂ)) = 0 →
          ∀ ρ' : ℂ, ρ' ≠ (β₁ : ℂ) →
            χ.LFunction ρ' * (χ * χ₁).LFunction (ρ' + ((1 - β₁ : ℝ) : ℂ)) = 0 →
            ρ₀.re ≤ ρ'.re → ρ'.re < 1 →
            |ρ'.im - ρ₀.im| ≤
              Real.exp (5 * α) * ((1 - ρ₀.re) * Real.log (m * (1 + |ρ₀.im|))) →
            (∀ s : ℂ, ρ'.re + 1 / (α * Real.log (m * (1 + |ρ₀.im|))) ≤ s.re → s.re ≤ 2 →
              |s.im - ρ'.im| ≤ Real.exp (4 * α) → s ≠ (β₁ : ℂ) →
              χ.LFunction s * (χ * χ₁).LFunction (s + ((1 - β₁ : ℝ) : ℂ)) ≠ 0) →
            ∀ r : ℕ, 12 ≤ r → c₁₂ * lamKnap1129 m ρ' ≤ r → (r : ℝ) ≤ c₁₃ * lamKnap1129 m ρ' →
              absZeroSumKnap1129 χ₁ χ β₁ α ρ'
                  (zerosKnap1129 χ₁ χ β₁ \ nearQKnap1129 ρ') r ≤
                c₂₃ * lamKnap1129 m ρ' / α ^ r := by
  intro lamKnap1129 nearQKnap1129 farBoxIndex824 kerKnap1129 aKnap1129 fKnap1129 absZeroSumKnap1129 zerosKnap1129
  classical
  intro c₁₂ c₁₃ hc₁₂ hc₁₃
  obtain ⟨C, hC, hmass⟩ := ks1129_leaf_knapowski_box_mass_824
  obtain ⟨c₀, c₈, hc₀, hc₈, hgap⟩ := ks1129_lemma_ii_of_principal1129
    LeanLab.ExceptionalSet.UpJ200.PrincipalZeroFree1129.ks1129_principal_zero_free1129
  let G := ∑' p : Bool × ℕ × ℕ, ((p.2.1 : ℝ)+2) * Real.exp (-(p.2.1 : ℝ)) *
    (((p.2.2 : ℝ)+2) / max 1 (p.2.2 : ℝ)^3)
  have hG : 0 ≤ G := tsum_nonneg fun _ => by positivity
  refine ⟨(C+1) * (1+1/c₈) * Real.exp (7*c₁₃) * (G+1), by positivity, ?_⟩
  intro α hα
  let E := Real.exp (5*α)
  refine ⟨c₀, max 2 ((1+2*E)^2), hc₀, ?_⟩
  intro m hm χ₁ χ β hK hβ hβ1 hχ₁ hquad hzero hχ ρ₀ hlo hne0 hz0 ρ hne hz hle hhi hheight hfree r hr _ hrupper
  have hm2 : (2 : ℝ) ≤ m := (le_max_left _ _).trans hK
  have hρ := hlo.trans hle
  let U := 1 + |ρ₀.im|
  let V := 1 + |ρ.im|
  let δ := 1 - ρ.re
  let X : ℝ := m * U
  let Y : ℝ := m * V
  let v := lamKnap1129 m ρ
  have hU : 1 ≤ U := by dsimp [U]; linarith [abs_nonneg ρ₀.im]
  have hV : 1 ≤ V := by dsimp [V]; linarith [abs_nonneg ρ.im]
  have hX : 1 < X := by dsimp [X]; nlinarith [mul_nonneg (show (0 : ℝ) ≤ m by positivity) (sub_nonneg.mpr hU)]
  have hx := Real.log_pos hX
  have hδ : 0 < δ := sub_pos.mpr hhi
  have hv : c₈ ≤ v := hgap m hm χ₁ χ β hβ hβ1 hχ₁ hquad hzero hχ ρ hρ hne hz
  have hvpos := hc₈.trans_le hv
  have hcmp : Real.log Y ≤ 2 * Real.log X := by
    apply (ks1129_log_compare1129 (E := E) (Real.exp_pos _).le ((le_max_right _ _).trans hK) hU hV ?_).1
    have habs : |V-U| ≤ |ρ.im-ρ₀.im| := by simpa [V,U] using abs_abs_sub_abs_le_abs_sub ρ.im ρ₀.im
    apply habs.trans (hheight.trans ?_)
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (by linarith) hx.le) (Real.exp_pos _).le
  let Z := zerosKnap1129 χ₁ χ β \ nearQKnap1129 ρ
  let M := fun z => (analyticOrderNatAt (fKnap1129 χ₁ χ (1-β)) z : ℝ)
  let K := fun z => ‖aKnap1129 α ρ z‖ ^ r
  let P := Real.exp (7*c₁₃)
  let A := C * (1+v)
  let B := P / α^r
  have ha : 0 < α := by linarith
  have hP : 0 < P := Real.exp_pos _
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hsum := ks1129_leaf_knapowski_sum_boxes_824 (Z := Z) (farBoxIndex824 ρ) M K
    (fun _ => Nat.cast_nonneg _) (fun _ => by dsimp [K]; positivity) hA hB (by
      intro s i j T hT
      have H := hmass m χ₁ χ β ρ (by exact_mod_cast hm2) hχ hβ1 hρ hhi s i j T
        (fun z h => ⟨(hT z h).1.1,(hT z h).2⟩)
      dsimp only [A,v,M]
      nlinarith only [H]) (by
      intro z hzZ
      have hz' := ks1129_leaf_knapowski_zero_re_824 χ₁ χ hβ1 hχ hzZ.1
      apply ks1129_leaf_knapowski_far_coefficient_824 hα (by linarith : 0 ≤ 7*c₁₃) hρ hhi hz'.le hzZ.2 hr
      intro hright hheight'
      have hh : z.re < ρ.re + 1 / (α * Real.log X) := by
        by_contra! hh
        exact hfree z hh (by linarith) hheight' hzZ.1.1 hzZ.1.2.2
      exact ks1129_leaf_knapowski_height_exponent_824 ha hδ hx (by linarith : 0 ≤ c₁₃) (Nat.cast_nonneg r)
        (by linarith) hcmp hrupper)
  refine hsum.2.trans ?_
  change C*(1+v)*(P/α^r)*G ≤ (C+1)*(1+1/c₈)*P*(G+1)*v/α^r
  rw [le_div_iff₀ (pow_pos ha _)]
  have hcancel : C*(1+v)*(P/α^r)*G*α^r = C*(1+v)*P*G := by field_simp
  rw [hcancel]
  have h1 : 1 ≤ (1/c₈)*v := by rw [one_div, ← div_eq_inv_mul, le_div_iff₀ hc₈]; linarith
  have hbound : 1+v ≤ (1+1/c₈)*v := by nlinarith
  calc
    _ ≤ (C+1)*((1+1/c₈)*v)*P*(G+1) := by gcongr <;> linarith
    _ = _ := by ring


end LeanLab.ExceptionalSet.UpJ200.KnapowskiSec36Split1129

namespace LeanLab.ExceptionalSet.UpJ200.KnapowskiSec36Split1129
open Real Finset DirichletCharacter
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSplit1129
open LeanLab.ExceptionalSet.UpJ200.KnapowskiTuran1129
theorem ks1129_leaf_knapowski_lemma_iii_near_1129 :
    let fKnap1129 {m : ℕ} [NeZero m] (χ₁ χ : DirichletCharacter ℂ m) (δ₁ : ℝ) (s : ℂ) : ℂ := (χ.LFunction s * (χ * χ₁).LFunction (s + (δ₁ : ℂ)));
    let lamKnap1129 (m : ℕ) (ρ : ℂ) : ℝ := ((1 - ρ.re) * Real.log (m * (1 + |ρ.im|)));
    let nearQKnap1129 (ρ : ℂ) : Set ℂ := ({z | |z.im - ρ.im| ≤ 1 - ρ.re ∧ 1 - 2 * (1 - ρ.re) ≤ z.re ∧ z.re ≤ 1});
    let zerosKnap1129 {m : ℕ} [NeZero m] (χ₁ χ : DirichletCharacter ℂ m) (β₁ : ℝ) : Set ℂ := ({z | z ≠ (β₁ : ℂ) ∧ -1 / 2 < z.re ∧ fKnap1129 χ₁ χ (1 - β₁) z = 0});
    ∃ c₉ c₀ K : ℝ, 0 < c₉ ∧ 0 < c₀ ∧
    ∀ (m : ℕ) (_ : NeZero m) (χ₁ χ : DirichletCharacter ℂ m) (β₁ : ℝ),
      K ≤ (m : ℝ) → 1 - c₀ / Real.log m < β₁ → β₁ < 1 → χ₁ ≠ 1 → χ₁ * χ₁ = 1 →
      χ₁.LFunction (β₁ : ℂ) = 0 → χ ≠ 1 →
      ∀ ρ : ℂ, ρ ≠ (β₁ : ℂ) → fKnap1129 χ₁ χ (1 - β₁) ρ = 0 → 1 / 2 ≤ ρ.re → ρ.re < 1 →
        (zerosKnap1129 χ₁ χ β₁ ∩ nearQKnap1129 ρ).Finite ∧
        1 ≤ analyticOrderNatAt (fKnap1129 χ₁ χ (1 - β₁)) ρ ∧
        ∑ᶠ z ∈ zerosKnap1129 χ₁ χ β₁ ∩ nearQKnap1129 ρ,
            (analyticOrderNatAt (fKnap1129 χ₁ χ (1 - β₁)) z : ℝ) ≤
          c₉ * lamKnap1129 m ρ := by
  intro fKnap1129 lamKnap1129 nearQKnap1129 zerosKnap1129
  classical
  obtain ⟨C, hC, hcount⟩ := ks1129_leaf_knapowski_product_square_824
  obtain ⟨c₀, c₈, hc₀, hc₈, hgap⟩ := ks1129_lemma_ii_of_principal1129
    LeanLab.ExceptionalSet.UpJ200.PrincipalZeroFree1129.ks1129_principal_zero_free1129
  refine ⟨(C + 1) * (1 + 1 / c₈), c₀, 2, by positivity, hc₀, ?_⟩
  intro m hm χ₁ χ β hm2 hβ hβ1 hχ₁ hquad hzero hχ ρ hne hz hlo hup
  have hfin := ks1129_leaf_knapowski_near_finite_824 χ₁ χ hχ hβ1 ρ
  refine ⟨hfin, ks1129_leaf_knapowski_zero_order_824 χ₁ χ hχ hβ1 hne hz, ?_⟩
  rw [finsum_mem_eq_finite_toFinset_sum _ hfin]
  have hbound := hcount m χ₁ χ β ρ.im (1 - ρ.re) (by exact_mod_cast hm2) hχ hβ1
    (sub_pos.mpr hup) hfin.toFinset (by
      intro z h
      obtain ⟨⟨hb, hre, _⟩, hi, hr, _⟩ := (Set.Finite.mem_toFinset hfin).mp h
      exact ⟨hb, max_le hre.le hr, le_min hi (by linarith)⟩)
  let v := lamKnap1129 m ρ
  have hv : c₈ ≤ v := hgap m hm χ₁ χ β hβ hβ1 hχ₁ hquad hzero hχ ρ hlo hne hz
  change _ ≤ (C + 1) * (1 + 1 / c₈) * v
  refine hbound.trans ?_
  change C * (1 + v) ≤ _
  have hone : 1 ≤ (1 / c₈) * v := by rw [one_div, ← div_eq_inv_mul, le_div_iff₀ hc₈]; linarith
  have hvpos : 0 < v := hc₈.trans_le hv
  nlinarith [mul_nonneg hC (sub_nonneg.mpr hone)]


end LeanLab.ExceptionalSet.UpJ200.KnapowskiSec36Split1129

namespace LeanLab.ExceptionalSet.UpJ200.KnapowskiTuran1129
open Real Finset DirichletCharacter
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSplit1129
open Polynomial Metric Complex
theorem ks1129_arith_allow_mono {c a b : ℝ} (hc : 0 ≤ c) (ha : 0 < a) (hab : a ≤ b) : a * Real.log (23 * (c + a) / a) ≤ b * Real.log (23 * (c + b) / b) := by
  have hderiv : ∀ x : ℝ, 0 < x → HasDerivAt (fun y : ℝ => y * Real.log (23 * (c + y) / y))
      (Real.log (23 * (c + x) / x) - c / (c + x)) x := by
    intro x hx
    have hx' : x ≠ 0 := hx.ne'
    have hnum : HasDerivAt (fun y : ℝ => 23 * (c + y)) 23 x := by
      have h2 : HasDerivAt (fun y : ℝ => c + y) 1 x := by
        simpa using (hasDerivAt_id x).const_add c
      simpa using h2.const_mul (23 : ℝ)
    have hq : HasDerivAt (fun y : ℝ => 23 * (c + y) / y) (23 / x - 23 * (c + x) / x ^ 2) x := by
      have h3 := hnum.div (hasDerivAt_id x) hx'
      simp only [id] at h3
      have hfun : ((fun y : ℝ => 23 * (c + y)) / id) = fun y => 23 * (c + y) / y := by
        funext y; rfl
      rw [hfun] at h3
      convert h3 using 1
      field_simp
    have h4 := hq.log (by positivity : 23 * (c + x) / x ≠ 0)
    have hval : (23 / x - 23 * (c + x) / x ^ 2) / (23 * (c + x) / x)
        = 1 / (c + x) - 1 / x := by
      have h1 : (0:ℝ) < 23 * (c + x) / x := by positivity
      field_simp
    rw [hval] at h4
    have h5 := (hasDerivAt_id x).mul h4
    have hfun : id * (fun y : ℝ => Real.log (23 * (c + y) / y))
        = fun y => y * Real.log (23 * (c + y) / y) := by
      funext y; rfl
    rw [hfun] at h5
    have hval2 : 1 * Real.log (23 * (c + x) / x) + id x * (1 / (c + x) - 1 / x)
        = Real.log (23 * (c + x) / x) - c / (c + x) := by
      simp only [id]
      field_simp
      ring
    rw [hval2] at h5
    exact h5
  have hcont : ContinuousOn (fun y : ℝ => y * Real.log (23 * (c + y) / y)) (Set.Ioi 0) := by
    apply ContinuousOn.mul continuousOn_id
    refine ContinuousOn.log ?_ (fun x hx => ?_)
    · exact (continuousOn_const.mul (continuousOn_const.add continuousOn_id)).div continuousOn_id
        (fun x hx => hx.ne')
    · have hx0 : (0:ℝ) < x := hx
      positivity
  have hmono : MonotoneOn (fun y : ℝ => y * Real.log (23 * (c + y) / y)) (Set.Ioi 0) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ioi 0) hcont
      (f' := fun x => Real.log (23 * (c + x) / x) - c / (c + x)) ?_ ?_
    · intro x hx
      exact (hderiv x (by simpa using hx)).hasDerivWithinAt
    · intro x hx
      have hx0 : 0 < x := by simpa using hx
      have hlog : (1:ℝ) ≤ Real.log (23 * (c + x) / x) := by
        rw [Real.le_log_iff_exp_le (by positivity)]
        have h2 : (3:ℝ) ≤ 23 * (c + x) / x := by
          rw [le_div_iff₀ hx0]
          nlinarith [mul_nonneg hc hx0.le]
        linarith [Real.exp_one_lt_three]
      have hc1 : c / (c + x) ≤ 1 := by
        rw [div_le_one (by linarith)]; linarith
      linarith
  exact hmono (Set.mem_Ioi.mpr ha) (Set.mem_Ioi.mpr (lt_of_lt_of_le ha hab)) hab


end LeanLab.ExceptionalSet.UpJ200.KnapowskiTuran1129

namespace LeanLab.ExceptionalSet.UpJ200.KnapowskiTuran1129
open Real Finset DirichletCharacter
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSplit1129
open Polynomial Metric Complex
theorem ks1129_log_arith_core {s N : ℕ} (hs : 0 < s) (hN : 0 < N) : ((s : ℝ) - 1) * Real.log (((s + N : ℕ) : ℝ) / (s : ℝ))
      + (N : ℝ) * Real.log (((s + N : ℕ) : ℝ) / (N : ℝ))
      + (3 * (N : ℝ) - 1) * Real.log 2
      ≤ (N : ℝ) * Real.log (23 * ((s + N - 1 : ℕ) : ℝ) / (N : ℝ)) := by
  have hs1 : (1:ℝ) ≤ (s:ℝ) := by exact_mod_cast hs
  have hN1 : (1:ℝ) ≤ (N:ℝ) := by exact_mod_cast hN
  have hsR : (0:ℝ) < (s:ℝ) := by linarith
  have hNR : (0:ℝ) < (N:ℝ) := by linarith
  have hWs : ((s + N : ℕ) : ℝ) = (s:ℝ) + (N:ℝ) := by push_cast; ring
  have hWs1 : ((s + N - 1 : ℕ) : ℝ) = (s:ℝ) + (N:ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ s + N)]; push_cast; ring
  by_cases h19 : 19 ≤ s + N
  · have hlog1 : Real.log (((s + N : ℕ) : ℝ) / (s:ℝ)) ≤ (N:ℝ) / (s:ℝ) := by
      have h := Real.log_le_sub_one_of_pos (x := ((s + N : ℕ) : ℝ) / (s:ℝ)) (by positivity)
      rw [hWs] at h ⊢
      have he : ((s:ℝ) + N) / (s:ℝ) - 1 = (N:ℝ) / (s:ℝ) := by
        field_simp
        ring
      linarith
    have hstep1 : ((s:ℝ) - 1) * Real.log (((s + N : ℕ) : ℝ) / (s:ℝ))
        ≤ (N:ℝ) - (N:ℝ) / (s:ℝ) := by
      have h0 : (0:ℝ) ≤ (s:ℝ) - 1 := by linarith
      calc ((s:ℝ) - 1) * Real.log (((s + N : ℕ) : ℝ) / (s:ℝ))
          ≤ ((s:ℝ) - 1) * ((N:ℝ) / (s:ℝ)) := mul_le_mul_of_nonneg_left hlog1 h0
        _ = (N:ℝ) - (N:ℝ) / (s:ℝ) := by field_simp
    have h8e : Real.log (((s + N : ℕ) : ℝ) / (N:ℝ)) + 1 + 3 * Real.log 2
        = Real.log (8 * Real.exp 1 * (((s + N : ℕ) : ℝ) / (N:ℝ))) := by
      have hW : (0:ℝ) < ((s + N : ℕ) : ℝ) / (N:ℝ) := by positivity
      rw [show (8 * Real.exp 1 * (((s + N : ℕ) : ℝ) / (N:ℝ)))
            = 8 * (Real.exp 1 * (((s + N : ℕ) : ℝ) / (N:ℝ))) by ring]
      rw [Real.log_mul (by norm_num) (by positivity),
        Real.log_mul (Real.exp_pos 1).ne' hW.ne', Real.log_exp 1]
      have h3 : Real.log 8 = 3 * Real.log 2 := by
        rw [show (8:ℝ) = 2 ^ 3 by norm_num, Real.log_pow]; norm_num
      linarith
    have hmul : (N:ℝ) * (Real.log (((s + N : ℕ) : ℝ) / (N:ℝ)) + 1 + 3 * Real.log 2)
        ≤ (N:ℝ) * Real.log (23 * ((s + N - 1 : ℕ) : ℝ) / (N:ℝ)) := by
      rw [h8e]
      apply mul_le_mul_of_nonneg_left _ hNR.le
      apply Real.log_le_log (by positivity)
      rw [hWs, hWs1]
      have hW19 : (19:ℝ) ≤ (s:ℝ) + (N:ℝ) := by exact_mod_cast h19
      have hmain : (8:ℝ) * Real.exp 1 * ((s:ℝ) + N) ≤ 23 * ((s:ℝ) + N - 1) := by
        nlinarith [Real.exp_one_lt_d9, hW19]
      have h2 : (8:ℝ) * Real.exp 1 * ((s:ℝ) + N) / (N:ℝ)
          ≤ 23 * ((s:ℝ) + N - 1) / (N:ℝ) := by
        gcongr
      simpa only [mul_div_assoc] using h2
    have hlog2 : (0:ℝ) < Real.log 2 := Real.log_pos (by norm_num)
    calc ((s:ℝ) - 1) * Real.log (((s + N : ℕ) : ℝ) / (s:ℝ))
          + (N:ℝ) * Real.log (((s + N : ℕ) : ℝ) / (N:ℝ)) + (3 * (N:ℝ) - 1) * Real.log 2
        ≤ ((N:ℝ) - (N:ℝ) / (s:ℝ)) + (N:ℝ) * Real.log (((s + N : ℕ) : ℝ) / (N:ℝ))
            + (3 * (N:ℝ) - 1) * Real.log 2 := by linarith
      _ ≤ (N:ℝ) * (Real.log (((s + N : ℕ) : ℝ) / (N:ℝ)) + 1 + 3 * Real.log 2)
            - (N:ℝ) / (s:ℝ) := by nlinarith [hlog2]
      _ ≤ (N:ℝ) * Real.log (23 * ((s + N - 1 : ℕ) : ℝ) / (N:ℝ)) - (N:ℝ) / (s:ℝ) := by
          linarith [hmul]
      _ ≤ (N:ℝ) * Real.log (23 * ((s + N - 1 : ℕ) : ℝ) / (N:ℝ)) := by
          have h0 : (0:ℝ) ≤ (N:ℝ) / (s:ℝ) := by positivity
          linarith
  · have h18 : s + N ≤ 18 := by omega
    have hs17 : s ≤ 17 := by omega
    have hN17 : N ≤ 17 := by omega
    have hpos1 : (0:ℝ) < (s:ℝ) + (N:ℝ) - 1 := by linarith
    have e1 : ((s : ℝ) - 1) * Real.log (((s + N : ℕ) : ℝ) / (s : ℝ))
        = Real.log ((((s + N : ℕ) : ℝ) / (s : ℝ)) ^ (s - 1)) := by
      rw [Real.log_pow, Nat.cast_sub hs]; ring
    have e2 : (N : ℝ) * Real.log (((s + N : ℕ) : ℝ) / (N : ℝ))
        = Real.log ((((s + N : ℕ) : ℝ) / (N : ℝ)) ^ N) := by
      rw [Real.log_pow]
    have e3 : (3 * (N : ℝ) - 1) * Real.log 2 = Real.log (2 ^ (3 * N - 1)) := by
      rw [Real.log_pow, Nat.cast_sub (by omega : 1 ≤ 3 * N)]
      push_cast
      ring
    have e4 : Real.log ((23 * ((s + N - 1 : ℕ) : ℝ) / (N : ℝ)) ^ N)
        = (N : ℝ) * Real.log (23 * ((s + N - 1 : ℕ) : ℝ) / (N : ℝ)) := by
      rw [Real.log_pow]
    have hAB : (((s + N : ℕ) : ℝ) / (s : ℝ)) ^ (s - 1)
          * ((((s + N : ℕ) : ℝ) / (N : ℝ)) ^ N) * 2 ^ (3 * N - 1)
        ≤ (23 * ((s + N - 1 : ℕ) : ℝ) / (N : ℝ)) ^ N := by
      rw [hWs, hWs1]
      interval_cases s <;> interval_cases N <;> norm_num
    have hL : ((s : ℝ) - 1) * Real.log (((s + N : ℕ) : ℝ) / (s : ℝ))
        + (N : ℝ) * Real.log (((s + N : ℕ) : ℝ) / (N : ℝ))
        + (3 * (N : ℝ) - 1) * Real.log 2
        = Real.log ((((s + N : ℕ) : ℝ) / (s : ℝ)) ^ (s - 1)
            * ((((s + N : ℕ) : ℝ) / (N : ℝ)) ^ N) * 2 ^ (3 * N - 1)) := by
      rw [e1, e2, e3, Real.log_mul (by positivity) (by positivity),
        Real.log_mul (by positivity) (by positivity)]
      try ring
    rw [hL]
    exact (Real.log_le_log (by positivity) hAB).trans (le_of_eq e4)


end LeanLab.ExceptionalSet.UpJ200.KnapowskiTuran1129

namespace LeanLab.ExceptionalSet.UpJ200.KnapowskiTuran1129
open Real Finset DirichletCharacter
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSplit1129
open Polynomial Metric Complex
theorem ks1129_arith_main {N : ℕ} (hN : 0 < N) {g M : ℝ} (hg : 0 < g) (hNM : (N : ℝ) ≤ M) : (M / (23 * (g + M))) ^ M ≤
      ((Nat.ceil g : ℝ) / ((Nat.ceil g : ℝ) + (N : ℝ))) ^ (Nat.ceil g - 1)
        * (((N : ℝ) / ((Nat.ceil g : ℝ) + (N : ℝ))) ^ N / 2 ^ (3 * N - 1)) := by
  set s : ℕ := Nat.ceil g with hsdef
  have hs : 0 < s := Nat.ceil_pos.mpr hg
  have hsR : (0:ℝ) < (s:ℝ) := by exact_mod_cast hs
  have hNR : (0:ℝ) < (N:ℝ) := by exact_mod_cast hN
  have hM1 : (0:ℝ) < M := lt_of_lt_of_le hNR hNM
  have hgs : (s:ℝ) - 1 ≤ g := by
    have h := Nat.ceil_lt_add_one (a := g) hg.le
    have h3 : (s:ℝ) < g + 1 := by
      rw [hsdef]
      exact_mod_cast h
    linarith
  have hmono1 : (N:ℝ) * Real.log (23 * (g + N) / (N:ℝ)) ≤ M * Real.log (23 * (g + M) / M) := by
    have h := ks1129_arith_allow_mono (c := g) (a := (N:ℝ)) (b := M) hg.le hNR hNM
    simpa only using h
  have hmono2 : (N:ℝ) * Real.log (23 * ((s + N - 1 : ℕ) : ℝ) / (N:ℝ))
      ≤ (N:ℝ) * Real.log (23 * (g + N) / (N:ℝ)) := by
    apply mul_le_mul_of_nonneg_left _ hNR.le
    have hc : ((s + N - 1 : ℕ) : ℝ) = (s:ℝ) + N - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ s + N)]; push_cast; ring
    rw [hc]
    have hpos1 : (0:ℝ) < (s:ℝ) + (N:ℝ) - 1 := by
      have h2 : (1:ℝ) ≤ (N:ℝ) := by exact_mod_cast hN
      have h3 : (1:ℝ) ≤ (s:ℝ) := by exact_mod_cast hs
      linarith
    apply Real.log_le_log (by positivity)
    gcongr
    linarith
  have hcore := ks1129_log_arith_core hs hN
  have hkey : ((s:ℝ) - 1) * Real.log (((s + N : ℕ) : ℝ) / (s:ℝ))
      + (N:ℝ) * Real.log (((s + N : ℕ) : ℝ) / (N:ℝ))
      + (3 * (N:ℝ) - 1) * Real.log 2 ≤ M * Real.log (23 * (g + M) / M) := by
    linarith
  have hLpos : (0:ℝ) < M / (23 * (g + M)) := by positivity
  have hRpos : (0:ℝ) < ((s:ℝ) / ((s:ℝ) + (N:ℝ))) ^ (s - 1)
      * (((N:ℝ) / ((s:ℝ) + (N:ℝ))) ^ N / 2 ^ (3 * N - 1)) := by positivity
  have hlogL : Real.log (M / (23 * (g + M))) = - Real.log (23 * (g + M) / M) := by
    rw [Real.log_div hM1.ne' (by positivity), Real.log_div (by positivity) hM1.ne']
    ring
  have hlogR : Real.log (((s:ℝ) / ((s:ℝ) + (N:ℝ))) ^ (s - 1)
        * (((N:ℝ) / ((s:ℝ) + (N:ℝ))) ^ N / 2 ^ (3 * N - 1)))
      = - (((s:ℝ) - 1) * Real.log (((s:ℝ) + (N:ℝ)) / (s:ℝ))
          + (N:ℝ) * Real.log (((s:ℝ) + (N:ℝ)) / (N:ℝ))
          + (3 * (N:ℝ) - 1) * Real.log 2) := by
    have hP : (0:ℝ) < (s:ℝ) / ((s:ℝ) + (N:ℝ)) := by positivity
    have hQ : (0:ℝ) < (N:ℝ) / ((s:ℝ) + (N:ℝ)) := by positivity
    have hZ : (0:ℝ) < 2 ^ (3 * N - 1) := by positivity
    have hSN : (0:ℝ) < (s:ℝ) + (N:ℝ) := by positivity
    have hQN : (0:ℝ) < ((N:ℝ) / ((s:ℝ) + (N:ℝ))) ^ N / 2 ^ (3 * N - 1) := by positivity
    rw [Real.log_mul (pow_ne_zero _ hP.ne') hQN.ne']
    rw [Real.log_div (pow_ne_zero _ hQ.ne') hZ.ne']
    rw [Real.log_pow, Real.log_pow, Real.log_pow]
    rw [Real.log_div hsR.ne' hSN.ne', Real.log_div hNR.ne' hSN.ne',
      Real.log_div hSN.ne' hsR.ne', Real.log_div hSN.ne' hNR.ne']
    rw [Nat.cast_sub hs]
    have hN31 : ((3 * N - 1 : ℕ) : ℝ) = 3 * (N:ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ 3 * N)]
      push_cast
      ring
    rw [hN31]
    ring
  have hsN : ((s + N : ℕ) : ℝ) = (s:ℝ) + (N:ℝ) := by push_cast; ring
  rw [hsN] at hkey
  rw [← Real.log_le_log_iff (Real.rpow_pos_of_pos hLpos M) hRpos, Real.log_rpow hLpos]
  rw [hlogL, hlogR]
  linarith


end LeanLab.ExceptionalSet.UpJ200.KnapowskiTuran1129

namespace LeanLab.ExceptionalSet.UpJ200.KnapowskiTuran1129
open Real Finset DirichletCharacter
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSplit1129
open Polynomial Metric Complex
theorem ks1129_circleNewtonCoeff_norm_le_short (z : ℕ → ℂ) (M k : ℕ) {r D : ℝ}
    (hr : 0 < r) (hD : 0 < D)
    (hgap : ∀ u : ℂ, ‖u‖ = r →
      D ≤ ‖(LeanLab.Linnik.Decomp1532b2.rootPrefix z (k + 1)).eval u‖) : ‖LeanLab.Linnik.Decomp1532b2.circleNewtonCoefficient z M r k‖ ≤ (1 / r) ^ M / D := by
  have hb : ∀ u ∈ sphere (0 : ℂ) r,
      ‖(u ^ (M + 1) * (LeanLab.Linnik.Decomp1532b2.rootPrefix z (k + 1)).eval u)⁻¹‖ ≤
        1 / (r ^ (M + 1) * D) := by
    intro u hu
    have hun : ‖u‖ = r := by simpa using hu
    rw [norm_inv, norm_mul, norm_pow, hun]
    rw [one_div]
    exact inv_anti₀ (by positivity) (mul_le_mul_of_nonneg_left (hgap u hun) (by positivity))
  have hc := circleIntegral.norm_two_pi_i_inv_smul_integral_le_of_norm_le_const hr.le hb
  have he : ‖LeanLab.Linnik.Decomp1532b2.circleNewtonCoefficient z M r k‖ ≤
      r * (1 / (r ^ (M + 1) * D)) := by
    simpa only [LeanLab.Linnik.Decomp1532b2.circleNewtonCoefficient, neg_mul, norm_neg,
      smul_eq_mul] using hc
  refine he.trans (le_of_eq ?_)
  rw [pow_succ, div_pow, one_pow]
  field_simp


end LeanLab.ExceptionalSet.UpJ200.KnapowskiTuran1129

namespace LeanLab.ExceptionalSet.UpJ200.KnapowskiTuran1129
open Real Finset DirichletCharacter
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSplit1129
open Polynomial Metric Complex
theorem ks1129_exists_radius_gap_short {n : ℕ} (a : Fin n → ℝ) {ρ δ : ℝ} (hδ : 0 < δ) : ∃ r ∈ Set.Icc ρ (ρ + δ), (δ / 2) ^ n / 2 ^ (n - 1) ≤ ∏ i, |r - a i| := by
  classical
  let p : ℝ[X] := ∏ i, (X - C (a i))
  let l : ℝ[X] := C (δ / 2) * X + C (ρ + δ / 2)
  let q : ℝ[X] := p.comp l
  have hp : p.Monic := monic_prod_X_sub_C a univ
  have hpn : p.natDegree = n := by
    dsimp [p]
    rw [natDegree_prod _ _ (fun i _ => (monic_X_sub_C (a i)).ne_zero)]
    simp
  have hcδ : (δ / 2) ≠ 0 := by positivity
  have hln : l.natDegree = 1 := natDegree_linear hcδ
  have hqn : q.natDegree = n := by simp only [q, natDegree_comp, hpn, hln, mul_one]
  have hqc : q.coeff n = (δ / 2) ^ n := by
    calc q.coeff n = q.leadingCoeff := by rw [leadingCoeff, hqn]
      _ = (δ / 2) ^ n := by
        dsimp [q]
        rw [leadingCoeff_comp (by rw [hln]; omega), hp.leadingCoeff, one_mul, hpn]
        rw [show l.leadingCoeff = (δ / 2 : ℝ) from leadingCoeff_linear hcδ]
  obtain ⟨x, hx, hval⟩ := LeanLab.Linnik.Decomp1532b2.exists_large_polynomial_value q n
    (degree_le_of_natDegree_le (by omega)) (by rw [hqc]; positivity)
  refine ⟨δ / 2 * x + (ρ + δ / 2), ⟨by nlinarith [hx.1], by nlinarith [hx.2]⟩, ?_⟩
  have he : |q.eval x| = ∏ i, |δ / 2 * x + (ρ + δ / 2) - a i| := by
    simp only [q, p, l, eval_comp, eval_add, eval_mul, eval_C, eval_X, eval_prod,
      eval_sub, abs_prod]
  rw [hqc, he] at hval
  exact hval


end LeanLab.ExceptionalSet.UpJ200.KnapowskiTuran1129

namespace LeanLab.ExceptionalSet.UpJ200.KnapowskiTuran1129
open Real Finset DirichletCharacter
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSplit1129
open Polynomial Metric Complex
theorem ks1129_prefix_circle_norm_ge_short (z : ℕ → ℂ) (n k : ℕ) {r D : ℝ}
    (hr : r ∈ Set.Icc (0 : ℝ) 1) (hz : ∀ j < n, ‖z j‖ ≤ 1)
    (hgap : D ≤ ∏ j ∈ range n, |r - ‖z j‖|) (hk : k ≤ n)
    (u : ℂ) (hu : ‖u‖ = r) : D ≤ ‖(LeanLab.Linnik.Decomp1532b2.rootPrefix z k).eval u‖ := by
  simp only [LeanLab.Linnik.Decomp1532b2.rootPrefix, eval_prod, eval_sub, eval_X, eval_C,
    norm_prod]
  calc D ≤ ∏ j ∈ range k, |r - ‖z j‖| := by
        apply hgap.trans
        exact prod_le_prod_of_subset_of_le_one₀ (range_mono hk) (fun j _ => abs_nonneg _)
          (fun j hj _ => abs_le.mpr
            ⟨by linarith [hz j (mem_range.mp hj), hr.1],
             by linarith [norm_nonneg (z j), hr.2]⟩)
    _ ≤ _ := prod_le_prod₀ (fun j _ => abs_nonneg _) (fun j _ => by
        rw [← hu]; exact abs_norm_sub_norm_le u (z j))


end LeanLab.ExceptionalSet.UpJ200.KnapowskiTuran1129

namespace LeanLab.ExceptionalSet.UpJ200.KnapowskiTuran1129
open Real Finset DirichletCharacter
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSplit1129
open Polynomial Metric Complex
theorem ks1129_turan_shift_core {n : ℕ} (hn : 0 < n) (z : Fin n → ℂ)
    (hz : ∀ i, ‖z i‖ ≤ 1) (hunit : ∃ i, ‖z i‖ = 1)
    {ρ δ : ℝ} (hρ : 0 < ρ) (hδ : 0 < δ) (hρδ : ρ + δ ≤ 1) (M : ℕ) : ∃ j : Fin n, ρ ^ M * δ ^ n / 2 ^ (3 * n - 1) ≤ ‖∑ i, z i ^ (M + 1 + j.val)‖ := by
  classical
  obtain ⟨r, hr, hgap⟩ := ks1129_exists_radius_gap_short (fun i => ‖z i‖) (ρ := ρ) (δ := δ) hδ
  have hr0 : 0 < r := lt_of_lt_of_le hρ hr.1
  have hr1 : r ≤ 1 := le_trans hr.2 hρδ
  have hDpos : 0 < (δ / 2) ^ n / 2 ^ (n - 1) := by
    have h1 : (0 : ℝ) < (δ / 2) ^ n := by positivity
    have h2 : (0 : ℝ) < 2 ^ (n - 1) := by positivity
    exact div_pos h1 h2
  let w : ℕ → ℂ := fun j => if hj : j < n then z ⟨j, hj⟩ else 0
  have hw (j : ℕ) (hj : j < n) : w j = z ⟨j, hj⟩ := dite_eq_left hj
  have hwz : ∀ j < n, ‖w j‖ ≤ 1 := fun j hj => by rw [hw j hj]; exact hz _
  have hgap' : (δ / 2) ^ n / 2 ^ (n - 1) ≤ ∏ j ∈ range n, |r - ‖w j‖| := by
    rw [prod_range]
    simpa only [w, Fin.isLt, dite_true] using hgap
  have hwcircle : ∀ j < n, ‖w j‖ ≠ r := by
    intro j hj he
    have he0 : (∏ i ∈ range n, |r - ‖w i‖|) = 0 :=
      prod_eq_zero (mem_range.mpr hj) (by rw [he]; simp)
    rw [he0] at hgap'
    exact (not_le_of_gt hDpos) hgap'
  let c : ℕ → ℂ := LeanLab.Linnik.Decomp1532b2.circleNewtonCoefficient w M r
  let P : ℂ[X] := ∑ k ∈ range n, C (c k) * LeanLab.Linnik.Decomp1532b2.rootPrefix w k
  have hPn : P.natDegree < n := LeanLab.Linnik.Decomp1532b2.newton_sum_natDegree_lt w c hn
  have hcp : ∀ k < n, ‖c k‖ ≤ (1 / ρ) ^ M / ((δ / 2) ^ n / 2 ^ (n - 1)) := by
    intro k hk
    have hgapk : ∀ u : ℂ, ‖u‖ = r →
        (δ / 2) ^ n / 2 ^ (n - 1) ≤
          ‖(LeanLab.Linnik.Decomp1532b2.rootPrefix w (k + 1)).eval u‖ :=
      fun u hu => ks1129_prefix_circle_norm_ge_short w n (k + 1) ⟨hr0.le, hr1⟩ hwz hgap' (by omega) u hu
    refine (ks1129_circleNewtonCoeff_norm_le_short w M k hr0 hDpos hgapk).trans ?_
    gcongr
    exact hr.1
  let J : Finset (Fin n) := univ.filter (fun i => r < ‖z i‖)
  have hJne : J.Nonempty :=
    LeanLab.Linnik.Decomp1532b2.radius_outer_nonempty z hunit hr1 hDpos hgap
  have hident : ∀ i : Fin n, z i ^ (M + 1) * (∑ j : Fin n, P.coeff j.val * z i ^ j.val) =
      if i ∈ J then 1 else 0 := by
    intro i
    have hp : (∑ j : Fin n, P.coeff j.val * z i ^ j.val) = P.eval (z i) := by
      rw [← sum_range (fun j : ℕ => P.coeff j * z i ^ j)]
      exact (eval_eq_sum_range' hPn (z i)).symm
    rw [hp]
    have hi := LeanLab.Linnik.Decomp1532b2.circle_newton_interpolates w M n hr0 hwcircle i.val i.isLt
    rw [hw i.val i.isLt] at hi
    simpa only [J, mem_filter, mem_univ, true_and, P, eval_finsetSum, eval_mul, eval_C, c]
      using hi
  have hB : 0 < 2 ^ (3 * n - 1) / (ρ ^ M * δ ^ n) := by
    have h1 : (0 : ℝ) < ρ ^ M := by positivity
    have h2 : (0 : ℝ) < δ ^ n := by positivity
    positivity
  have hcoeff : (∑ j : Fin n, ‖P.coeff j.val‖) ≤ 2 ^ (3 * n - 1) / (ρ ^ M * δ ^ n) := by
    have hb := LeanLab.Linnik.Decomp1532b2.newton_sum_coeff_norm w c n (by positivity :
      (0 : ℝ) ≤ (1 / ρ) ^ M / ((δ / 2) ^ n / 2 ^ (n - 1))) hwz hcp
    have h2 : (∑ j : Fin n, ‖P.coeff j.val‖) ≤
        (1 / ρ) ^ M / ((δ / 2) ^ n / 2 ^ (n - 1)) * 2 ^ n := by
      rw [← sum_range (fun j : ℕ => ‖P.coeff j‖)]
      exact hb
    refine h2.trans (le_of_eq ?_)
    have h3 : (2 : ℝ) ^ (3 * n - 1) = 2 ^ (2 * n - 1) * 2 ^ n := by
      rw [← pow_add]
      congr 1
      omega
    have hd : (δ / 2) ^ n = δ ^ n / 2 ^ n := by rw [div_pow]
    have hρ : (1 / ρ) ^ M = 1 / ρ ^ M := by rw [div_pow, one_pow]
    rw [hd, hρ, h3]
    field_simp
    rw [← pow_add]
    congr 1
    omega
  have hJeq : ‖∑ i : Fin n, (1 : ℂ) * z i ^ (M + 1) * ∑ j : Fin n, P.coeff j.val * z i ^ j.val‖
      = (J.card : ℝ) := by
    have h1 : (∑ i : Fin n, (1 : ℂ) * z i ^ (M + 1) * ∑ j : Fin n, P.coeff j.val * z i ^ j.val)
        = (J.card : ℂ) := by
      simp_rw [one_mul, hident]
      simp only [sum_ite_mem, sum_const, nsmul_eq_mul, mul_one]
      simp [univ_inter]
    rw [h1, Complex.norm_natCast]
  have hcard : (1 : ℝ) ≤ (J.card : ℝ) := by
    exact_mod_cast Nat.succ_le_iff.mpr hJne.card_pos
  obtain ⟨j, hj⟩ := LeanLab.Linnik.Decomp1532b.power_sum_lower_bound_of_interpolant hn z
    (fun _ => 1) (fun j => P.coeff j.val) M hB hcoeff (le_of_eq hJeq.symm)
  have hj' : (J.card : ℝ) / (2 ^ (3 * n - 1) / (ρ ^ M * δ ^ n)) ≤
      ‖∑ i, z i ^ (M + 1 + j.val)‖ := by
    simpa using hj
  have hBpos : 0 < 2 ^ (3 * n - 1) / (ρ ^ M * δ ^ n) := hB
  have h2 : (1 : ℝ) / (2 ^ (3 * n - 1) / (ρ ^ M * δ ^ n)) ≤
      (J.card : ℝ) / (2 ^ (3 * n - 1) / (ρ ^ M * δ ^ n)) := by
    gcongr
  have h3 : (1 : ℝ) / (2 ^ (3 * n - 1) / (ρ ^ M * δ ^ n)) = ρ ^ M * δ ^ n / 2 ^ (3 * n - 1) := by
    field_simp
  refine ⟨j, ?_⟩
  rw [← h3]
  exact h2.trans hj'


end LeanLab.ExceptionalSet.UpJ200.KnapowskiTuran1129

namespace LeanLab.ExceptionalSet.UpJ200.KnapowskiTuran1129
open Real Finset DirichletCharacter
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSplit1129
open Polynomial Metric Complex
theorem ks1129_leaf_turan_second_main1129 {N : ℕ} (hN : 0 < N) (z : Fin N → ℂ)
    (hz : Antitone fun i => ‖z i‖) (g M : ℝ) (hg : 0 < g) (hNM : (N : ℝ) ≤ M) : ∃ κ : ℕ, g ≤ κ ∧ (κ : ℝ) ≤ g + M ∧
      (M / (23 * (g + M))) ^ M * ‖z ⟨0, hN⟩‖ ^ κ ≤ ‖∑ i, z i ^ κ‖ := by
  classical
  have hNe : NeZero N := ⟨hN.ne'⟩
  haveI := hNe
  by_cases hR : ‖z ⟨0, hN⟩‖ = 0
  · have hzero : ∀ i : Fin N, z i = 0 := by
      intro i
      have h1 : ‖z i‖ ≤ ‖z ⟨0, hN⟩‖ := hz (Fin.zero_le i)
      rw [hR] at h1
      exact norm_eq_zero.mp (le_antisymm h1 (norm_nonneg _))
    have hκ : 0 < Nat.ceil g := Nat.ceil_pos.mpr hg
    refine ⟨Nat.ceil g, Nat.le_ceil g, ?_, ?_⟩
    · have h2 : ((Nat.ceil g : ℕ) : ℝ) < g + 1 := Nat.ceil_lt_add_one hg.le
      have h3 : (1:ℝ) ≤ M := le_trans (by exact_mod_cast hN) hNM
      linarith
    · have hsum : (∑ i, z i ^ Nat.ceil g) = 0 := by
        apply Finset.sum_eq_zero
        intro i _
        rw [hzero i]
        exact zero_pow hκ.ne'
      rw [hsum, norm_zero, hR, zero_pow hκ.ne', mul_zero]
  · have hRpos : 0 < ‖z ⟨0, hN⟩‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hR)
    have hNR : (0:ℝ) < (N:ℝ) := by exact_mod_cast hN
    set s : ℕ := Nat.ceil g with hsdef
    have hs : 0 < s := Nat.ceil_pos.mpr hg
    have hsR : (0:ℝ) < (s:ℝ) := by exact_mod_cast hs
    set w : Fin N → ℂ := fun i => z i / ((‖z ⟨0, hN⟩‖ : ℝ) : ℂ) with hwdef
    have hwz : ∀ i, ‖w i‖ ≤ 1 := by
      intro i
      have h1 : ‖z i‖ ≤ ‖z ⟨0, hN⟩‖ := hz (Fin.zero_le i)
      rw [hwdef]
      simp only [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hRpos]
      rw [div_le_one hRpos]
      exact h1
    have hw1 : ∃ i, ‖w i‖ = 1 := by
      refine ⟨⟨0, hN⟩, ?_⟩
      rw [hwdef]
      simp only [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hRpos]
      exact div_self hRpos.ne'
    have hρ : 0 < (s:ℝ) / ((s:ℝ) + (N:ℝ)) := by positivity
    have hδ : 0 < (N:ℝ) / ((s:ℝ) + (N:ℝ)) := by positivity
    have hρδ : (s:ℝ) / ((s:ℝ) + (N:ℝ)) + (N:ℝ) / ((s:ℝ) + (N:ℝ)) ≤ 1 := by
      rw [← add_div, div_le_one (by positivity)]
    obtain ⟨j, hj⟩ := ks1129_turan_shift_core hN w hwz hw1 hρ hδ hρδ (s - 1)
    have hexp : s - 1 + 1 + j.val = s + j.val := by omega
    rw [hexp] at hj
    refine ⟨s + j.val, ?_, ?_, ?_⟩
    · have h1 := Nat.le_ceil g
      have h2 : ((s:ℕ):ℝ) ≤ ((s + j.val : ℕ) : ℝ) := by
        exact_mod_cast Nat.le_add_right s j.val
      linarith
    · have h2g : (s:ℝ) - 1 ≤ g := by
        have h := Nat.ceil_lt_add_one (a := g) hg.le
        have h3 : (s:ℝ) < g + 1 := by rw [hsdef]; exact_mod_cast h
        linarith
      have h3j : ((j.val : ℕ) : ℝ) ≤ (N:ℝ) - 1 := by
        have h4 : j.val < N := j.isLt
        have h5 : (j.val : ℝ) + 1 ≤ (N:ℝ) := by exact_mod_cast Nat.succ_le_of_lt h4
        linarith
      have h4 : ((s + j.val : ℕ) : ℝ) = (s:ℝ) + (j.val : ℝ) := by push_cast; try ring
      rw [h4]
      linarith
    · have hsum : (∑ i, w i ^ (s + j.val))
          = (∑ i, z i ^ (s + j.val)) / ((‖z ⟨0, hN⟩‖ : ℝ) : ℂ) ^ (s + j.val) := by
        rw [hwdef]
        simp only [div_pow]
        rw [Finset.sum_div]
      have hnorm : ‖∑ i, w i ^ (s + j.val)‖
          = ‖∑ i, z i ^ (s + j.val)‖ / ‖z ⟨0, hN⟩‖ ^ (s + j.val) := by
        rw [hsum, norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hRpos]
      rw [hnorm] at hj
      have hRk : 0 < ‖z ⟨0, hN⟩‖ ^ (s + j.val) := pow_pos hRpos _
      have harith := ks1129_arith_main hN hg hNM
      have harith' : (M / (23 * (g + M))) ^ M
          ≤ ((s:ℝ) / ((s:ℝ) + (N:ℝ))) ^ (s - 1)
              * (((N:ℝ) / ((s:ℝ) + (N:ℝ))) ^ N) / 2 ^ (3 * N - 1) := by
        refine harith.trans (le_of_eq ?_)
        ring
      have h2 : ((s:ℝ) / ((s:ℝ) + (N:ℝ))) ^ (s - 1)
          * (((N:ℝ) / ((s:ℝ) + (N:ℝ))) ^ N) / 2 ^ (3 * N - 1) * ‖z ⟨0, hN⟩‖ ^ (s + j.val)
          ≤ ‖∑ i, z i ^ (s + j.val)‖ := by
        have h5 := (le_div_iff₀ hRk).mp hj
        linarith
      calc (M / (23 * (g + M))) ^ M * ‖z ⟨0, hN⟩‖ ^ (s + j.val)
          ≤ ((s:ℝ) / ((s:ℝ) + (N:ℝ))) ^ (s - 1)
              * (((N:ℝ) / ((s:ℝ) + (N:ℝ))) ^ N) / 2 ^ (3 * N - 1) * ‖z ⟨0, hN⟩‖ ^ (s + j.val) := by
            apply mul_le_mul_of_nonneg_right harith' (by positivity)
        _ ≤ ‖∑ i, z i ^ (s + j.val)‖ := h2



end LeanLab.ExceptionalSet.UpJ200.KnapowskiTuran1129

namespace LeanLab.ExceptionalSet.UpJ200.KnapowskiSec36Split1129
open Real Finset DirichletCharacter
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSplit1129
open LeanLab.ExceptionalSet.UpJ200.KnapowskiTuran1129
theorem ks1129_knapowski_sections3to6_824 :
    let primePowSum1129 {m : ℕ} (χ₁ : DirichletCharacter ℂ m)
    (δ a b X : ℝ) : ℝ := (∑ n ∈ (Finset.Icc ⌈X ^ a⌉₊ ⌊X ^ b⌋₊).filter IsPrimePow,
    (1 + (χ₁ ((n : ℕ) : ZMod m)).re * (n : ℝ) ^ (-δ)) / (n : ℝ));
    ∃ α c₀ a b c K : ℝ,
    1 < α ∧ 0 < c₀ ∧ 12 ≤ a ∧ a ≤ b ∧ 0 < c ∧
    ∀ (m : ℕ) (_ : NeZero m) (χ₁ χ : DirichletCharacter ℂ m) (β₁ : ℝ),
      K ≤ (m : ℝ) → 1 - c₀ / Real.log m < β₁ → β₁ < 1 → χ₁ ≠ 1 → χ₁ * χ₁ = 1 →
      χ₁.LFunction (β₁ : ℂ) = 0 → χ ≠ 1 →
        ∀ ρ₀ : ℂ, 1 / 2 ≤ ρ₀.re → ρ₀ ≠ (β₁ : ℂ) →
          χ.LFunction ρ₀ * (χ * χ₁).LFunction (ρ₀ + ((1 - β₁ : ℝ) : ℂ)) = 0 →
          ∀ ρ' : ℂ, ρ' ≠ (β₁ : ℂ) →
            χ.LFunction ρ' * (χ * χ₁).LFunction (ρ' + ((1 - β₁ : ℝ) : ℂ)) = 0 →
            ρ₀.re ≤ ρ'.re →
            |ρ'.im - ρ₀.im| ≤
              Real.exp (5 * α) * ((1 - ρ₀.re) * Real.log (m * (1 + |ρ₀.im|))) →
            (∀ s : ℂ, ρ'.re + 1 / (α * Real.log (m * (1 + |ρ₀.im|))) ≤ s.re → s.re ≤ 2 →
              |s.im - ρ'.im| ≤ Real.exp (4 * α) → s ≠ (β₁ : ℂ) →
              χ.LFunction s * (χ * χ₁).LFunction (s + ((1 - β₁ : ℝ) : ℂ)) ≠ 0) →
            ρ'.re ≤ 1 ∧
            Real.exp (-(c * ((1 - ρ'.re) * Real.log (m * (1 + |ρ'.im|))))) <
              primePowSum1129 χ₁ (1 - β₁) a b (m * (1 + |ρ'.im|)) := by
  intro primePowSum1129
  exact ks1129_knapowski_sections3to6_of_split1129
    LeanLab.ExceptionalSet.UpJ200.PrincipalZeroFree1129.ks1129_principal_zero_free1129
    ks1129_leaf_turan_second_main1129 ks1129_leaf_knapowski_display36_1129 ks1129_leaf_knapowski_display41_42_1129
    ks1129_leaf_knapowski_display51_far_1129 ks1129_leaf_knapowski_lemma_iii_near_1129


end LeanLab.ExceptionalSet.UpJ200.KnapowskiSec36Split1129

namespace LeanLab.ExceptionalSet.UpJ200.KnapowskiSec7Small1129
open Real Finset DirichletCharacter
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSplit1129
theorem ks1129_primePow_fiber_sum_le1129 (p : ℕ) (hp : 2 ≤ p) (L : ℝ) (hL : 0 < L)
    (T : Finset ℕ) (hT : ∀ n ∈ T, L ≤ (n : ℝ) ∧ ∃ j : ℕ, n = p ^ j) : ∑ n ∈ T, 1 / (n : ℝ) ≤ 2 / L := by
  classical
  have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have hex : ∃ j : ℕ, L ≤ (p : ℝ) ^ j := by
    obtain ⟨j, hj⟩ := pow_unbounded_of_one_lt L hp1
    exact ⟨j, hj.le⟩
  set j0 := Nat.find hex with hj0
  have hj0L : L ≤ (p : ℝ) ^ j0 := Nat.find_spec hex
  have hsub : T ⊆ (Finset.range (T.sup id + 1)).image (fun i => p ^ (j0 + i)) := by
    intro n hn
    obtain ⟨hLn, j, rfl⟩ := hT n hn
    have hj : j0 ≤ j := Nat.find_min' hex (by exact_mod_cast hLn)
    have h1 : j < p ^ j := Nat.lt_pow_self hp
    have h2 : p ^ j ≤ T.sup id := Finset.le_sup (f := id) hn
    rw [Finset.mem_image]
    refine ⟨j - j0, Finset.mem_range.mpr (by omega), ?_⟩
    congr 1; omega
  have hinj : ∀ x ∈ Finset.range (T.sup id + 1), ∀ y ∈ Finset.range (T.sup id + 1),
      p ^ (j0 + x) = p ^ (j0 + y) → x = y := by
    intro x _ y _ h
    have := Nat.pow_right_injective hp h
    omega
  calc ∑ n ∈ T, 1 / (n : ℝ)
      ≤ ∑ n ∈ (Finset.range (T.sup id + 1)).image (fun i => p ^ (j0 + i)), 1 / (n : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
    _ = ∑ i ∈ Finset.range (T.sup id + 1), 1 / ((p ^ (j0 + i) : ℕ) : ℝ) :=
        Finset.sum_image hinj
    _ ≤ ∑ i ∈ Finset.range (T.sup id + 1), 1 / L * (1 / 2 : ℝ) ^ i := by
        apply Finset.sum_le_sum
        intro i _
        have h2i : (2 : ℝ) ^ i ≤ (p : ℝ) ^ i := pow_le_pow_left₀ (by norm_num) hp2 i
        have h2pos : (0 : ℝ) < 2 ^ i := by positivity
        have e : ((p ^ (j0 + i) : ℕ) : ℝ) = (p : ℝ) ^ j0 * (p : ℝ) ^ i := by
          push_cast; rw [pow_add]
        have h3 : L * 2 ^ i ≤ (p : ℝ) ^ j0 * (p : ℝ) ^ i :=
          mul_le_mul hj0L h2i h2pos.le (by positivity)
        rw [e, one_div_pow, one_div_mul_one_div]
        exact one_div_le_one_div_of_le (by positivity) h3
    _ = 1 / L * ∑ i ∈ Finset.range (T.sup id + 1), (1 / 2 : ℝ) ^ i := by
        rw [Finset.mul_sum]
    _ ≤ 1 / L * 2 :=
        mul_le_mul_of_nonneg_left (sum_geometric_two_le _) (by positivity)
    _ = 2 / L := by ring


end LeanLab.ExceptionalSet.UpJ200.KnapowskiSec7Small1129
