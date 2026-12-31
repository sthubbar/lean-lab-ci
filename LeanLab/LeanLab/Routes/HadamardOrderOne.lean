/-
Task962. Davenport, Multiplicative Number Theory, chapter 11, pages 74 to 78.
AI wrote the Lean code. Goldbach is open.
-/
import Mathlib.Analysis.Calculus.LogDerivUniformlyOn
import Mathlib.Analysis.Normed.Module.MultipliableUniformlyOn
import Mathlib.Analysis.Complex.JensenFormula
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.BorelCaratheodory
import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

namespace LeanLab.Routes.HadamardOrderOne

open Complex Filter Set Topology
open scoped BigOperators

/-- The genus one factor for root r, from Davenport page 76. -/
private noncomputable abbrev genusOneFactor (r z : ℂ) : ℂ :=
  (1 - z / r) * Complex.exp (z / r)

/-- The genus one factor minus one is quadratic near the origin.
This is the product convergence estimate on Davenport page 76. -/
private theorem norm_genus_one_sub_one_le (w : ℂ) (hw : ‖w‖ ≤ 1) :
    ‖(1 - w) * Complex.exp w - 1‖ ≤ 3 * ‖w‖ ^ 2 := by
  calc
    ‖(1 - w) * Complex.exp w - 1‖
        = ‖(Complex.exp w - 1 - w) - w * (Complex.exp w - 1)‖ := by
          congr 1
          ring
    _ ≤ ‖Complex.exp w - 1 - w‖ + ‖w * (Complex.exp w - 1)‖ := norm_sub_le _ _
    _ ≤ ‖w‖ ^ 2 + ‖w‖ * (2 * ‖w‖) := by
          rw [norm_mul]
          exact add_le_add (Complex.norm_exp_sub_one_sub_id_le hw)
            (mul_le_mul_of_nonneg_left (Complex.norm_exp_sub_one_le hw) (norm_nonneg w))
    _ = 3 * ‖w‖ ^ 2 := by ring

/-- Inverse-square summability forces the moduli to escape every bounded set.
This is a comparison used for the product on Davenport page 76. -/
private theorem eventually_norm_gt {ι : Type*} {a : ι → ℂ}
    (ha : ∀ i, a i ≠ 0) (hsq : Summable fun i => (‖a i‖ ^ 2)⁻¹)
    {R : ℝ} (hR : 0 < R) : ∀ᶠ i in cofinite, R < ‖a i‖ := by
  have hbound : 0 < (R ^ 2)⁻¹ := by positivity
  filter_upwards [hsq.tendsto_cofinite_zero.eventually_lt_const hbound] with i hi
  by_contra! hle
  have hpos := norm_pos_iff.mpr (ha i)
  exact (not_lt_of_ge (inv_anti₀ (pow_pos hpos 2)
    (pow_le_pow_left₀ hpos.le hle 2))) hi

/-- The offset from one has a summable quadratic majorant on bounded sets.
Davenport chapter 11, page 76. -/
private theorem norm_genus_one_sub_one_le_on {r z : ℂ} {R : ℝ}
    (hr : r ≠ 0) (hz : ‖z‖ ≤ R) (hlarge : R ≤ ‖r‖) :
    ‖genusOneFactor r z - 1‖ ≤ (3 * R ^ 2) * (‖r‖ ^ 2)⁻¹ := by
  have hratio : ‖z / r‖ ≤ 1 := by
    rw [norm_div, div_le_one (norm_pos_iff.mpr hr)]
    exact hz.trans hlarge
  calc
    ‖genusOneFactor r z - 1‖ ≤ 3 * ‖z / r‖ ^ 2 := norm_genus_one_sub_one_le _ hratio
    _ = (3 * ‖z‖ ^ 2) * (‖r‖ ^ 2)⁻¹ := by
      rw [norm_div, div_pow, div_eq_mul_inv, mul_assoc]
    _ ≤ (3 * R ^ 2) * (‖r‖ ^ 2)⁻¹ := by gcongr

/-- LEAF: Davenport chapter 11, page 76, canonical product convergence.
The genus one factors converge locally uniformly on the plane if the
inverse squares of the root moduli are summable. -/
theorem leaf_canonical_product_locally_uniform {ι : Type*} {a : ι → ℂ}
    (ha : ∀ i, a i ≠ 0) (hsq : Summable fun i => (‖a i‖ ^ 2)⁻¹) :
    HasProdLocallyUniformlyOn (fun i => genusOneFactor (a i)) (fun z => ∏' i, genusOneFactor (a i) z) univ := by
  apply hasProdLocallyUniformlyOn_of_forall_compact isOpen_univ
  intro K _ hK
  obtain ⟨R, hR, hKR⟩ := hK.isBounded.exists_pos_norm_le
  have hmajorant : ∀ᶠ i in cofinite, ∀ z ∈ K,
      ‖genusOneFactor (a i) z - 1‖ ≤ (3 * R ^ 2) * (‖a i‖ ^ 2)⁻¹ := by
    filter_upwards [eventually_norm_gt ha hsq hR] with i hi z hz
    exact norm_genus_one_sub_one_le_on (ha i) (hKR z hz) hi.le
  have h := Summable.hasProdUniformlyOn_one_add (f := fun i z => genusOneFactor (a i) z - 1)
    hK (hsq.mul_left (3 * R ^ 2)) hmajorant (fun i => by fun_prop)
  simpa only [add_sub_cancel] using h

/-- The logarithmic derivative of a single factor away from its root.
This is the differentiated factor from Davenport page 77, display 6. -/
private theorem logDeriv_genus_one {a z : ℂ} (ha : a ≠ 0) (hz : z ≠ a) :
    logDeriv (genusOneFactor a) z = 1 / (z - a) + 1 / a := by
  have hza : z - a ≠ 0 := sub_ne_zero.mpr hz
  have heq : 1 - z / a = -(z - a) / a := by
    field_simp
    ring
  have hne : 1 - z / a ≠ 0 := heq ▸ div_ne_zero (neg_ne_zero.mpr hza) ha
  have hlin : HasDerivAt (fun w : ℂ => 1 - w / a) (-a⁻¹) z := by
    simpa only [id_eq, one_div] using ((hasDerivAt_id z).div_const a).const_sub 1
  have hexp : HasDerivAt (fun w : ℂ => Complex.exp (w / a))
      (Complex.exp (z / a) * a⁻¹) z := by
    simpa only [id_eq, one_div, Function.comp_def] using
      (Complex.hasDerivAt_exp (z / a)).comp z ((hasDerivAt_id z).div_const a)
  rw [logDeriv_fun_mul z hne (Complex.exp_ne_zero (z / a)) hlin.differentiableAt
    hexp.differentiableAt, logDeriv_apply, logDeriv_apply, hlin.deriv, hexp.deriv, heq]
  field_simp [ha, hza, Complex.exp_ne_zero]

/-- The paired reciprocals have a summable inverse-square majorant away from the roots.
This is the derivative comparison for Davenport page 77, display 6. -/
private theorem summable_paired_reciprocals {ι : Type*} {a : ι → ℂ}
    (ha : ∀ i, a i ≠ 0) (hsq : Summable fun i => (‖a i‖ ^ 2)⁻¹)
    {z : ℂ} (hz : ∀ i, z ≠ a i) :
    Summable (fun i => ‖1 / (z - a i) + 1 / a i‖) := by
  apply (hsq.mul_left (2 * ‖z‖)).of_norm_bounded_eventually
  have hR : 0 < 2 * ‖z‖ + 1 := by positivity
  filter_upwards [eventually_norm_gt ha hsq hR] with i hi
  have hza : z - a i ≠ 0 := sub_ne_zero.mpr (hz i)
  have hpos : 0 < ‖a i‖ := norm_pos_iff.mpr (ha i)
  have hhalf : ‖a i‖ / 2 ≤ ‖z - a i‖ := by
    rw [norm_sub_rev]
    linarith [norm_sub_norm_le (a i) z]
  have heq : 1 / (z - a i) + 1 / a i = z / ((z - a i) * a i) := by
    field_simp [ha i, hza]
    ring
  rw [norm_norm, heq, norm_div, norm_mul]
  calc
    ‖z‖ / (‖z - a i‖ * ‖a i‖) ≤ ‖z‖ / ((‖a i‖ / 2) * ‖a i‖) :=
      div_le_div_of_nonneg_left (norm_nonneg z) (by positivity)
        (mul_le_mul_of_nonneg_right hhalf hpos.le)
    _ = (2 * ‖z‖) * (‖a i‖ ^ 2)⁻¹ := by
      field_simp

/-- LEAF: Davenport chapter 11, page 77, display 6, differentiated product.
Away from the roots, the logarithmic derivative is the absolutely convergent
sum of paired reciprocals. -/
theorem leaf_logDeriv_canonical_product {ι : Type*} {a : ι → ℂ}
    (ha : ∀ i, a i ≠ 0) (hsq : Summable fun i => (‖a i‖ ^ 2)⁻¹)
    {z : ℂ} (hz : ∀ i, z ≠ a i) (hprod : (∏' i, genusOneFactor (a i) z) ≠ 0) :
    Summable (fun i => ‖1 / (z - a i) + 1 / a i‖) ∧
    logDeriv (fun w => ∏' i, genusOneFactor (a i) w) z = ∑' i, (1 / (z - a i) + 1 / a i) := by
  have hsum := summable_paired_reciprocals ha hsq hz
  refine ⟨hsum, ?_⟩
  have hterm (i : ι) : logDeriv (genusOneFactor (a i)) z = 1 / (z - a i) + 1 / a i :=
    logDeriv_genus_one (ha i) (hz i)
  simp_rw [← hterm]
  refine logDeriv_tprod_eq_tsum isOpen_univ (mem_univ z) ?_ (fun i => by fun_prop) ?_
    (leaf_canonical_product_locally_uniform ha hsq).multipliableLocallyUniformlyOn hprod
  · intro i
    refine mul_ne_zero ?_ (Complex.exp_ne_zero _)
    intro heq
    have hdiv : z / a i = 1 := by linear_combination -heq
    exact hz i (by simpa using (div_eq_iff (ha i)).mp hdiv)
  · simpa only [hterm] using hsum.of_norm

/-- A zero paired with an index below its multiplicity, from Davenport page 76. -/
private abbrev ZeroIndex (f : ℂ → ℂ) : Type :=
  Σ ρ : {ρ : ℂ // f ρ = 0}, Fin (analyticOrderNatAt f (ρ : ℂ))

/-- LEAF: Davenport chapter 11, pages 75 and 76, displays 2 and 3.
Jensen's inequality bounds the cardinality of every finite family of zero
occurrences in the disk of radius R by the logarithmic ratio at radius 2R. -/
theorem leaf_jensen_zero_count {f : ℂ → ℂ} (hf : Differentiable ℂ f) (hf0 : f 0 ≠ 0)
    {R M : ℝ} (hR : 0 < R) (hM : 1 ≤ M)
    (hbound : ∀ z : ℂ, ‖z‖ = 2 * R → ‖f z‖ ≤ M)
    (S : Finset (ZeroIndex f)) (hS : ∀ i ∈ S, ‖(i.1 : ℂ)‖ ≤ R) :
    (S.card : ℝ) ≤ Real.log (M / ‖f 0‖) / Real.log 2 := by
  classical
  let D := MeromorphicOn.divisor f (Metric.closedBall 0 |R|)
  let T := S.image Sigma.fst
  let U := T.map (Function.Embedding.subtype (fun ρ : ℂ => f ρ = 0))
  have han (r : ℝ) : AnalyticOnNhd ℂ f (Metric.closedBall 0 |r|) :=
    fun z _ => hf.analyticAt z
  have hD (u : ℂ) : 0 ≤ D u := MeromorphicOn.AnalyticOnNhd.divisor_nonneg (han R) u
  have hDfin := D.finiteSupport (isCompact_closedBall (0 : ℂ) |R|)
  have horder (ρ : {ρ : ℂ // f ρ = 0}) (hρ : ρ ∈ T) :
      D ρ = (analyticOrderNatAt f ρ : ℤ) := by
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hρ
    have hi' : (i.1 : ℂ) ∈ Metric.closedBall 0 |R| := by
      simpa [abs_of_pos hR] using hS i hi
    rw [show D i.1 = MeromorphicOn.divisor f (Metric.closedBall 0 |R|) i.1 from rfl,
      MeromorphicOn.AnalyticOnNhd.divisor_apply (han R) hi']
    cases h : analyticOrderAt f (i.1 : ℂ) using WithTop.recTopCoe with
    | top => simp [analyticOrderNatAt, h, ENat.map, ENat.toNat, WithTop.untop₀, WithTop.untopD]
    | coe n =>
      change (ENat.map (Nat.cast : ℕ → ℤ) (n : ℕ∞)).untop₀ = _
      rw [ENat.map_natCast, WithTop.untop₀_coe]
      change (n : ℤ) = (ENat.toNat (analyticOrderAt f (i.1 : ℂ)) : ℤ)
      rw [h]
      rfl
  have hcard : S.card ≤ ∑ ρ ∈ T, analyticOrderNatAt f ρ := by
    calc
      S.card ≤ (T.sigma fun ρ => (Finset.univ : Finset (Fin (analyticOrderNatAt f ρ)))).card :=
        Finset.card_le_card fun i hi => Finset.mem_sigma.mpr
          ⟨Finset.mem_image_of_mem Sigma.fst hi, Finset.mem_univ i.2⟩
      _ = _ := by simp [Finset.card_sigma]
  have hcard' : (S.card : ℤ) ≤ ∑ᶠ u, D u := by
    calc
      (S.card : ℤ) ≤ (∑ ρ ∈ T, analyticOrderNatAt f ρ : ℕ) := by exact_mod_cast hcard
      _ = ∑ ρ ∈ T, D ρ := by
        push_cast
        exact Finset.sum_congr rfl fun ρ hρ => (horder ρ hρ).symm
      _ = ∑ u ∈ U, D u := by simp [U]
      _ ≤ ∑ u ∈ U ∪ hDfin.toFinset, D u :=
        Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left fun u _ _ => hD u
      _ = ∑ᶠ u, D u := (finsum_eq_sum_of_support_subset D
        (fun u hu => Finset.mem_union_right U (hDfin.mem_toFinset.mpr hu))).symm
  have hJ := (han (2 * R)).sum_divisor_le (c := (0 : ℂ)) (r := R)
    (by simpa [abs_of_pos hR] using hR)
    (by rw [abs_of_pos hR, abs_of_pos (by positivity : 0 < 2 * R)]; linarith)
    hM hf0 (fun z hz => hbound z (by simpa [abs_of_pos (by positivity : 0 < 2 * R)] using hz))
  have hratio : 2 * R / R = 2 := by field_simp
  rw [hratio] at hJ
  exact (Int.cast_le.mpr hcard').trans hJ

/-- A polynomial bound on the number of occurrences gives summable inverse
powers with any larger exponent. Davenport chapter 11, page 76, after
display 3. This uses dyadic intervals in place of Stieltjes integration. -/
private theorem summable_inverse_power_of_count {ι : Type*} {r : ι → ℝ} {δ K α p : ℝ}
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hr : ∀ i, δ ≤ r i) (hK : 0 ≤ K) (hp : 0 < p)
    (hαp : α < p)
    (hcount : ∀ (n : ℕ) (S : Finset ι), (∀ i ∈ S, r i ≤ (2 : ℝ) ^ n) →
      (S.card : ℝ) ≤ K * ((2 : ℝ) ^ n) ^ α) :
    Summable fun i => (r i) ^ (-p) := by
  classical
  have hw (i : ι) : ∃ n : ℕ, r i ≤ (2 : ℝ) ^ n :=
    ((pow_unbounded_of_one_lt (r i) (show (1 : ℝ) < 2 by norm_num))).imp fun _ hn => hn.le
  let bucket (i : ι) := Nat.find (hw i)
  have hupper (i : ι) : r i ≤ (2 : ℝ) ^ bucket i := Nat.find_spec (hw i)
  have hlower (i : ι) : (δ / 2) * (2 : ℝ) ^ bucket i ≤ r i := by
    cases h : bucket i with
    | zero =>
      simp only [pow_zero, mul_one]
      linarith [hr i]
    | succ n =>
      have hlt : (2 : ℝ) ^ n < r i := by
        apply lt_of_not_ge
        exact Nat.find_min (hw i) (show n < bucket i by rw [h]; exact Nat.lt_succ_self n)
      rw [pow_succ]
      calc
        (δ / 2) * ((2 : ℝ) ^ n * 2) = δ * (2 : ℝ) ^ n := by ring
        _ ≤ (2 : ℝ) ^ n := by nlinarith [pow_nonneg (show (0 : ℝ) ≤ 2 by norm_num) n]
        _ ≤ r i := hlt.le
  let majorant (n : ℕ) := (K * (δ / 2) ^ (-p)) * ((2 : ℝ) ^ (α - p)) ^ n
  have hmaj (n : ℕ) : 0 ≤ majorant n := by dsimp [majorant]; positivity
  have hgeom : Summable majorant := by
    have hratio : (2 : ℝ) ^ (α - p) < 1 := by
      rw [← Real.rpow_zero (2 : ℝ)]
      exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (sub_neg.mpr hαp)
    exact (summable_geometric_of_lt_one (by positivity) hratio).mul_left _
  apply summable_of_sum_le (c := ∑' n, majorant n) (fun i => Real.rpow_nonneg (hδ.le.trans (hr i)) _)
  intro S
  let T := S.image bucket
  have hsep : (∑ n ∈ T, ∑ i ∈ S.filter (fun i => bucket i = n), (r i) ^ (-p)) =
      ∑ i ∈ S, (r i) ^ (-p) :=
    Finset.sum_fiberwise_of_maps_to (fun i hi => Finset.mem_image_of_mem bucket hi) _
  rw [← hsep]
  refine (Finset.sum_le_sum fun n _ => ?_).trans (hgeom.sum_le_tsum T (fun n _ => hmaj n))
  let D := S.filter (fun i => bucket i = n)
  have hcount' := hcount n D (fun i hi => by
    have h := (Finset.mem_filter.mp hi).2
    simpa [h] using hupper i)
  calc
    (∑ i ∈ D, (r i) ^ (-p)) ≤
        ∑ _i ∈ D, ((δ / 2) * (2 : ℝ) ^ n) ^ (-p) := by
      refine Finset.sum_le_sum fun i hi => ?_
      have h := (Finset.mem_filter.mp hi).2
      apply Real.rpow_le_rpow_of_nonpos (by positivity)
        (by simpa [h] using hlower i) (by linarith)
    _ = (D.card : ℝ) * ((δ / 2) * (2 : ℝ) ^ n) ^ (-p) := by simp
    _ ≤ K * ((2 : ℝ) ^ n) ^ α * ((δ / 2) * (2 : ℝ) ^ n) ^ (-p) :=
      mul_le_mul_of_nonneg_right hcount' (by positivity)
    _ = majorant n := by
      dsimp only [majorant]
      rw [Real.mul_rpow (by positivity : 0 ≤ δ / 2) (by positivity),
        ← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 2), mul_comm (α - p) (n : ℝ),
        Real.rpow_natCast_mul (by norm_num : (0 : ℝ) ≤ 2),
        show α - p = α + -p by ring, Real.rpow_add (by positivity)]
      ring

/-- LEAF: Davenport chapter 11, page 76, after display 3.
An entire function with the order one growth bound has summable inverse
powers of order greater than one over its zero occurrences. -/
theorem leaf_zero_inverse_power_summable (f : ℂ → ℂ) (hf : Differentiable ℂ f)
    (hf0 : f 0 ≠ 0)
    (hg : ∃ C : ℝ, 0 < C ∧ ∀ z : ℂ, ‖f z‖ ≤ C * Real.exp (C * ‖z‖ * Real.log (‖z‖ + 2)))
    {p : ℝ} (hp : 1 < p) :
    Summable fun i : ZeroIndex f => ‖(i.1 : ℂ)‖ ^ (-p) := by
  obtain ⟨C, hC, hCg⟩ := hg
  have hnear : {z | f z ≠ 0} ∈ 𝓝 (0 : ℂ) := by
    have ho : IsOpen {z : ℂ | f z ≠ 0} := isOpen_ne_fun hf.continuous continuous_const
    exact ho.mem_nhds hf0
  obtain ⟨d, hd, hball⟩ := Metric.mem_nhds_iff.mp hnear
  let δ := min d 1
  have hδ : 0 < δ := lt_min hd zero_lt_one
  have hδ1 : δ ≤ 1 := min_le_right _ _
  have hδr (i : ZeroIndex f) : δ ≤ ‖(i.1 : ℂ)‖ := by
    by_contra! hi
    have hi' : (i.1 : ℂ) ∈ Metric.ball 0 d := by
      simpa only [Metric.mem_ball, dist_zero_right] using hi.trans_le (min_le_left d 1)
    exact (hball hi') i.1.property
  let ε := (p - 1) / 2
  have hε : 0 < ε := by dsimp [ε]; linarith
  have hαp : 1 + ε < p := by dsimp [ε]; linarith
  let L := Real.log ((C + 1) / ‖f 0‖)
  let J := Real.log 4 + ε⁻¹
  have hJ : 0 ≤ J := add_nonneg (Real.log_nonneg (by norm_num)) (inv_nonneg.mpr hε.le)
  let K := (|L| + 2 * C * J) / Real.log 2
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hK : 0 ≤ K := by dsimp [K]; positivity
  refine summable_inverse_power_of_count hδ hδ1 hδr hK (by linarith) hαp ?_
  intro n S hS
  let R : ℝ := 2 ^ n
  have hR1 : 1 ≤ R := one_le_pow₀ (by norm_num)
  have hR : 0 < R := zero_lt_one.trans_le hR1
  let E := C * (2 * R) * Real.log (2 * R + 2)
  have hE : 0 ≤ E := by
    have hlog : 0 ≤ Real.log (2 * R + 2) := Real.log_nonneg (by linarith)
    dsimp [E]
    positivity
  let M := (C + 1) * Real.exp E
  have hM : 1 ≤ M := by
    have hexp : 1 ≤ Real.exp E := Real.one_le_exp hE
    dsimp [M]
    nlinarith
  have hbound (z : ℂ) (hz : ‖z‖ = 2 * R) : ‖f z‖ ≤ M := by
    calc
      ‖f z‖ ≤ C * Real.exp E := by simpa only [E, hz] using hCg z
      _ ≤ M := mul_le_mul_of_nonneg_right (by linarith) (Real.exp_nonneg _)
  have hcount := leaf_jensen_zero_count hf hf0 hR hM hbound S hS
  refine hcount.trans ?_
  have hRε : 1 ≤ R ^ ε := Real.one_le_rpow hR1 hε.le
  have hlogR : Real.log R ≤ ε⁻¹ * R ^ ε := by
    simpa only [div_eq_mul_inv, mul_comm] using Real.log_le_rpow_div hR.le hε
  have hlog4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  have hlog : Real.log (2 * R + 2) ≤ J * R ^ ε := by
    calc
      Real.log (2 * R + 2) ≤ Real.log (4 * R) := Real.log_le_log (by linarith) (by linarith)
      _ = Real.log 4 + Real.log R := Real.log_mul (by norm_num) hR.ne'
      _ ≤ Real.log 4 * R ^ ε + ε⁻¹ * R ^ ε := by
        apply add_le_add _ hlogR
        simpa only [mul_one] using mul_le_mul_of_nonneg_left hRε hlog4
      _ = J * R ^ ε := by dsimp only [J]; ring
  have hlogM : Real.log (M / ‖f 0‖) = L + E := by
    have hne0 : ‖f 0‖ ≠ 0 := norm_ne_zero_iff.mpr hf0
    have hneC : C + 1 ≠ 0 := by positivity
    simp only [M, L, Real.log_div (mul_ne_zero hneC (Real.exp_ne_zero _)) hne0,
      Real.log_mul hneC (Real.exp_ne_zero _), Real.log_exp, Real.log_div hneC hne0]
    ring
  have hRp : R ^ (1 + ε) = R * R ^ ε := by rw [Real.rpow_add hR, Real.rpow_one]
  have hRpow1 : 1 ≤ R ^ (1 + ε) := Real.one_le_rpow hR1 (by linarith)
  change Real.log (M / ‖f 0‖) / Real.log 2 ≤ K * R ^ (1 + ε)
  rw [hlogM, show K * R ^ (1 + ε) = (|L| + 2 * C * J) * R ^ (1 + ε) / Real.log 2 by
    dsimp only [K]; ring]
  apply div_le_div_of_nonneg_right _ hlog2.le
  have hL : L ≤ |L| * R ^ (1 + ε) := (le_abs_self _).trans (by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hRpow1 (abs_nonneg L))
  have hE' : E ≤ (2 * C * J) * R ^ (1 + ε) := by
    rw [hRp]
    calc
      E ≤ C * (2 * R) * (J * R ^ ε) := mul_le_mul_of_nonneg_left hlog (by positivity)
      _ = _ := by ring
  linarith [add_le_add hL hE']

/-- The genus one product is entire by its locally uniform convergence.
Davenport chapter 11, page 76, before display 4. -/
private theorem differentiable_canonical_product {ι : Type*} {a : ι → ℂ}
    (ha : ∀ i, a i ≠ 0) (hsq : Summable fun i => (‖a i‖ ^ 2)⁻¹) :
    Differentiable ℂ (fun z => ∏' i, genusOneFactor (a i) z) := by
  have h : TendstoLocallyUniformlyOn (fun S : Finset ι => fun z => ∏ i ∈ S, genusOneFactor (a i) z)
      (fun z => ∏' i, genusOneFactor (a i) z) atTop univ :=
    leaf_canonical_product_locally_uniform ha hsq
  exact differentiableOn_univ.mp
    (h.differentiableOn (Eventually.of_forall fun S => by fun_prop) isOpen_univ)

/-- A genus one product is nonzero at points off its specified roots.
Davenport chapter 11, page 76. -/
private theorem canonical_product_ne_zero {ι : Type*} {a : ι → ℂ}
    (ha : ∀ i, a i ≠ 0) (hsq : Summable fun i => (‖a i‖ ^ 2)⁻¹)
    {z : ℂ} (hz : ∀ i, z ≠ a i) : (∏' i, genusOneFactor (a i) z) ≠ 0 := by
  let R := ‖z‖ + 1
  have hR : 0 < R := by dsimp [R]; positivity
  have hzr : ‖z‖ ≤ R := by dsimp [R]; linarith
  have hsum : Summable (fun i => ‖genusOneFactor (a i) z - 1‖) := by
    apply (hsq.mul_left (3 * R ^ 2)).of_norm_bounded_eventually
    filter_upwards [eventually_norm_gt ha hsq hR] with i hi
    simpa only [norm_norm] using norm_genus_one_sub_one_le_on (ha i) hzr hi.le
  have hne (i : ι) : genusOneFactor (a i) z ≠ 0 := by
    refine mul_ne_zero ?_ (Complex.exp_ne_zero _)
    intro h
    have hdiv : z / a i = 1 := by linear_combination -h
    exact hz i (by simpa using (div_eq_iff (ha i)).mp hdiv)
  have h := tprod_one_add_ne_zero_of_summable (f := fun i => genusOneFactor (a i) z - 1)
    (fun i => by simpa only [add_sub_cancel] using hne i) hsum
  simpa only [add_sub_cancel] using h

/-- Each genus one factor has multiplicity one at its root.
Davenport chapter 11, page 76. -/
private theorem analyticOrderAt_genus_one_self {a : ℂ} (ha : a ≠ 0) :
    analyticOrderAt (genusOneFactor a) a = 1 := by
  have han : AnalyticAt ℂ (genusOneFactor a) a := by fun_prop
  apply (han.analyticOrderAt_eq_natCast (n := 1)).mpr
  refine ⟨fun w => -(Complex.exp (w / a) / a), by fun_prop,
    neg_ne_zero.mpr (div_ne_zero (Complex.exp_ne_zero _) ha), Eventually.of_forall ?_⟩
  intro w
  simp only [pow_one, smul_eq_mul]
  field_simp [ha]
  ring

/-- The canonical product over zero occurrences has the same analytic order
as the original function at each point. Davenport chapter 11, page 76. -/
private theorem canonical_product_order (f : ℂ → ℂ) (hf : Differentiable ℂ f)
    (hf0 : f 0 ≠ 0)
    (hsq : Summable fun i : ZeroIndex f => (‖(i.1 : ℂ)‖ ^ 2)⁻¹) (z : ℂ) :
    analyticOrderAt (fun w => ∏' i : ZeroIndex f, genusOneFactor (i.1 : ℂ) w) z = analyticOrderAt f z := by
  classical
  let a (i : ZeroIndex f) : ℂ := i.1
  have ha (i : ZeroIndex f) : a i ≠ 0 := by
    intro hi
    change (i.1 : ℂ) = 0 at hi
    exact hf0 (by simpa only [hi] using i.1.property)
  have hP := differentiable_canonical_product ha hsq
  by_cases hz : f z = 0
  · let ρ : {ρ : ℂ // f ρ = 0} := ⟨z, hz⟩
    let A : Set (ZeroIndex f) := {i | a i = z}
    let e : Fin (analyticOrderNatAt f z) ≃ A :=
      Equiv.ofBijective (fun n => ⟨⟨ρ, n⟩, rfl⟩) ⟨by
        intro i j hij
        have hh := congrArg (fun v : A => v.val) hij
        simpa using hh, by
        rintro ⟨⟨ρ', n⟩, hn⟩
        have heq : ρ' = ρ := Subtype.ext hn
        subst ρ'
        exact ⟨n, rfl⟩⟩
    let Q (w : ℂ) := ∏' i : ↑Aᶜ, genusOneFactor (a i) w
    let m := analyticOrderNatAt f z
    have hQ := differentiable_canonical_product (fun i : ↑Aᶜ => ha i)
      (hsq.subtype Aᶜ)
    have hQz : Q z ≠ 0 :=
      canonical_product_ne_zero (fun i : ↑Aᶜ => ha i) (hsq.subtype Aᶜ)
        (fun i hz' => i.property hz'.symm)
    have heq : (fun w => ∏' i : ZeroIndex f, genusOneFactor (a i) w) = genusOneFactor z ^ m * Q := by
      funext w
      have hA := (leaf_canonical_product_locally_uniform (fun i : A => ha i)
        (hsq.subtype A)).multipliableLocallyUniformlyOn.multipliable (mem_univ w)
      have hAc := (leaf_canonical_product_locally_uniform (fun i : ↑Aᶜ => ha i)
        (hsq.subtype Aᶜ)).multipliableLocallyUniformlyOn.multipliable (mem_univ w)
      have hp : (∏' i : A, genusOneFactor (a i) w) = genusOneFactor z w ^ m := by
        rw [← e.tprod_eq (fun i : A => genusOneFactor (a i) w), tprod_fintype]
        calc
          _ = ∏ _ : Fin m, genusOneFactor z w := Finset.prod_congr rfl fun i _ =>
            congrArg (fun b => genusOneFactor b w) (e i).property
          _ = _ := by simp
      change (∏' i : ZeroIndex f, genusOneFactor (a i) w) = genusOneFactor z w ^ m * Q w
      calc
        _ = (∏' i : A, genusOneFactor (a i) w) * Q w :=
          (Multipliable.tprod_mul_tprod_compl (s := A) (f := fun i => genusOneFactor (a i) w) hA hAc).symm
        _ = _ := by rw [hp]
    have hz0 : z ≠ 0 := fun h => hf0 (h ▸ hz)
    have hfa : AnalyticOnNhd ℂ f univ := fun w _ => hf.analyticAt w
    have hfNotTop := hfa.analyticOrderAt_ne_top_of_isPreconnected isPreconnected_univ
      (mem_univ (0 : ℂ)) (mem_univ z)
      (by rw [(hf.analyticAt 0).analyticOrderAt_eq_zero.mpr hf0]; simp)
    have hEa : AnalyticAt ℂ (genusOneFactor z) z := by fun_prop
    change analyticOrderAt (fun w => ∏' i : ZeroIndex f, genusOneFactor (a i) w) z = _
    rw [heq, analyticOrderAt_mul (hEa.pow m) (hQ.analyticAt z),
      analyticOrderAt_pow hEa, analyticOrderAt_genus_one_self hz0,
      (hQ.analyticAt z).analyticOrderAt_eq_zero.mpr hQz, add_zero, nsmul_one]
    exact Nat.cast_analyticOrderNatAt hfNotTop
  · have hne :=
      canonical_product_ne_zero ha hsq (z := z) (fun i h => hz (by simpa only [h] using i.1.property))
    rw [(hP.analyticAt z).analyticOrderAt_eq_zero.mpr hne,
      (hf.analyticAt z).analyticOrderAt_eq_zero.mpr hz]

/-- LEAF: Davenport chapter 11, page 76, display 4.
Dividing by the entire product with the same zero multiplicities gives an
entire quotient with no zeros. -/
theorem leaf_canonical_product_quotient (f : ℂ → ℂ) (hf : Differentiable ℂ f)
    (hf0 : f 0 ≠ 0)
    (hsq : Summable fun i : ZeroIndex f => (‖(i.1 : ℂ)‖ ^ 2)⁻¹) :
    ∃ g : ℂ → ℂ, Differentiable ℂ g ∧ (∀ z, g z ≠ 0) ∧
      ∀ z, f z = (∏' i : ZeroIndex f, genusOneFactor (i.1 : ℂ) z) * g z := by
  let P (z : ℂ) := ∏' i : ZeroIndex f, genusOneFactor (i.1 : ℂ) z
  let q := f / P
  let g := toMeromorphicNFOn q univ
  have hP : Differentiable ℂ P := differentiable_canonical_product
    (fun i : ZeroIndex f => fun hi => hf0 (by simpa only [hi] using i.1.property)) hsq
  have hq : MeromorphicOn q univ := fun z _ =>
    (hf.analyticAt z).meromorphicAt.div (hP.analyticAt z).meromorphicAt
  have hg := meromorphicNFOn_toMeromorphicNFOn q univ
  have hfa : AnalyticOnNhd ℂ f univ := fun w _ => hf.analyticAt w
  have hord (z : ℂ) : meromorphicOrderAt g z = 0 := by
    have hfNotTop := hfa.analyticOrderAt_ne_top_of_isPreconnected isPreconnected_univ
      (mem_univ (0 : ℂ)) (mem_univ z)
      (by rw [(hf.analyticAt 0).analyticOrderAt_eq_zero.mpr hf0]; simp)
    have hEq : analyticOrderAt P z = analyticOrderAt f z := canonical_product_order f hf hf0 hsq z
    change meromorphicOrderAt (toMeromorphicNFOn q univ) z = _
    rw [meromorphicOrderAt_toMeromorphicNFOn hq (mem_univ z),
      show q = f / P from rfl, meromorphicOrderAt_div (hf.analyticAt z).meromorphicAt
        (hP.analyticAt z).meromorphicAt, (hP.analyticAt z).meromorphicOrderAt_eq,
      (hf.analyticAt z).meromorphicOrderAt_eq, hEq, ← Nat.cast_analyticOrderNatAt hfNotTop]
    simp
  refine ⟨g, fun z => ((hg (mem_univ z)).meromorphicOrderAt_nonneg_iff_analyticAt.mp
    (hord z).ge).differentiableAt, fun z =>
      (hg (mem_univ z)).meromorphicOrderAt_eq_zero_iff.mp (hord z), ?_⟩
  intro z
  by_cases hz : P z = 0
  · have hEq : analyticOrderAt P z = analyticOrderAt f z := canonical_product_order f hf hf0 hsq z
    have hfz : f z = 0 := (hf.analyticAt z).analyticOrderAt_ne_zero.mp
      (hEq ▸ (hP.analyticAt z).analyticOrderAt_ne_zero.mpr hz)
    change f z = P z * g z
    simp [hfz, hz]
  · have han : AnalyticAt ℂ q z := (hf.analyticAt z).div (hP.analyticAt z) hz
    have heq : g z = q z := by
      change toMeromorphicNFOn q univ z = _
      rw [toMeromorphicNFOn_eq_toMeromorphicNFAt hq (mem_univ z),
        toMeromorphicNFAt_eq_self.mpr han.meromorphicNFAt]
    change f z = P z * g z
    rw [heq]
    simp [q, div_eq_mul_inv, field]

/-- LEAF: Davenport chapter 11, page 76, display 5.
The radius can avoid every excluded interval while lying a bounded distance
to the right of any prescribed radius. -/
theorem leaf_radius_avoiding_root_moduli {ι : Type*} {a : ι → ℂ}
    (ha : ∀ i, a i ≠ 0) (hsq : Summable fun i => (‖a i‖ ^ 2)⁻¹) :
    ∃ L : ℝ, 0 < L ∧ ∀ r : ℝ, ∃ R ∈ Icc r (r + L),
      ∀ i, (‖a i‖ ^ 2)⁻¹ < |R - ‖a i‖| := by
  let v (i : ι) := (‖a i‖ ^ 2)⁻¹
  have hv (i : ι) : 0 < v i := by
    dsimp [v]
    exact inv_pos.mpr (pow_pos (norm_pos_iff.mpr (ha i)) _)
  have hsupp : Function.support v = univ := by
    ext i
    simp [Function.mem_support, (hv i).ne']
  have : Countable ι := countable_univ_iff.mp (hsupp ▸ hsq.countable_support)
  let S (i : ι) := Icc (‖a i‖ - v i) (‖a i‖ + v i)
  let L := 2 * ∑' i, v i
  have hL : 0 ≤ L := mul_nonneg (by norm_num) (tsum_nonneg fun i => (hv i).le)
  have hVol : MeasureTheory.volume (⋃ i, S i) ≤ ENNReal.ofReal L := by
    calc
      MeasureTheory.volume (⋃ i, S i) ≤ ∑' i, MeasureTheory.volume (S i) :=
        MeasureTheory.measure_iUnion_le S
      _ = ENNReal.ofReal L := by
        simp only [S, Real.volume_Icc, show ∀ i, ‖a i‖ + v i - (‖a i‖ - v i) = 2 * v i
          from fun i => by ring, L]
        rw [← Summable.tsum_mul_left 2 (show Summable v from hsq)]
        exact (ENNReal.ofReal_tsum_of_nonneg (fun i => by have := hv i; positivity)
          (hsq.mul_left 2)).symm
  refine ⟨L + 1, by linarith, fun r => ?_⟩
  have hnot : ¬ Icc r (r + (L + 1)) ⊆ ⋃ i, S i := by
    intro h
    have hvle := (MeasureTheory.measure_mono h).trans hVol
    rw [Real.volume_Icc, show r + (L + 1) - r = L + 1 by ring,
      ENNReal.ofReal_le_ofReal_iff hL] at hvle
    linarith
  obtain ⟨R, hR, houtside⟩ := not_subset.mp hnot
  refine ⟨R, hR, fun i => ?_⟩
  by_contra! h
  apply houtside
  refine mem_iUnion.mpr ⟨i, ?_⟩
  exact ⟨by linarith [(abs_le.mp h).1], by linarith [(abs_le.mp h).2]⟩

/-- The logarithm grows at most as four times a fourth root on the positive
axis. This is used in the middle product estimate on Davenport page 77. -/
private theorem log_le_four_mul_quarter_power {x : ℝ} (hx : 0 < x) :
    Real.log x ≤ 4 * x ^ (1 / 4 : ℝ) := by
  calc
    Real.log x ≤ x ^ (1 / 4 : ℝ) / (1 / 4 : ℝ) :=
      Real.log_le_rpow_div hx.le (by norm_num)
    _ = 4 * x ^ (1 / 4 : ℝ) := by ring

/-- Davenport chapter 11, page 77, the three lower estimates for the factors.
A common majorant uses inverse powers of order five quarters. -/
private theorem log_norm_genus_one_lower {a z : ℂ} {R : ℝ}
    (hR : 1 ≤ R) (ha : a ≠ 0) (hz : ‖z‖ = R)
    (hsep : (‖a‖ ^ 2)⁻¹ < |R - ‖a‖|) :
    -(100 * R ^ (1 / 4 : ℝ) * (R / ‖a‖) ^ (5 / 4 : ℝ)) ≤ Real.log ‖genusOneFactor a z‖ := by
  let r := ‖a‖
  let w := z / a
  let s := ‖w‖
  have hr : 0 < r := norm_pos_iff.mpr ha
  have hRp : 0 < R := zero_lt_one.trans_le hR
  have hs : s = R / r := by rw [show s = ‖z / a‖ from rfl, norm_div, hz]
  have hsp : 0 < s := by rw [hs]; positivity
  have hRq : 1 ≤ R ^ (1 / 4 : ℝ) := Real.one_le_rpow hR (by norm_num)
  have hdist : r⁻¹ ^ 2 ≤ ‖a - z‖ := by
    rw [inv_pow]
    calc
      (r ^ 2)⁻¹ ≤ |R - r| := hsep.le
      _ ≤ ‖a - z‖ := by simpa only [r, hz, norm_sub_rev] using abs_norm_sub_norm_le z a
  have hline : 1 - w = (a - z) / a := by rw [sub_div, div_self ha]
  have hlinNorm : (r ^ 3)⁻¹ ≤ ‖1 - w‖ := by
    rw [hline, norm_div, le_div_iff₀ hr]
    calc
      (r ^ 3)⁻¹ * r = r⁻¹ ^ 2 := by field_simp [hr.ne']
      _ ≤ ‖a - z‖ := hdist
  have hlinePos : 0 < ‖1 - w‖ := (by positivity : 0 < (r ^ 3)⁻¹).trans_le hlinNorm
  have hre : -s ≤ w.re := (abs_le.mp (Complex.abs_re_le_norm w)).1
  have hlog : Real.log ‖genusOneFactor a z‖ = Real.log ‖1 - w‖ + w.re := by
    change Real.log ‖(1 - w) * Complex.exp w‖ = _
    rw [norm_mul, Complex.norm_exp, Real.log_mul hlinePos.ne' (Real.exp_ne_zero _), Real.log_exp]
  rw [← hs]
  by_cases hsmall : s ≤ 1 / 2
  · have hnorm : 1 - 3 * s ^ 2 ≤ ‖genusOneFactor a z‖ := by
      have hdiff := norm_genus_one_sub_one_le w (by change s ≤ 1; linarith)
      have hreverse := norm_sub_norm_le (1 : ℂ) (genusOneFactor a z)
      rw [norm_one, norm_sub_rev] at hreverse
      change ‖genusOneFactor a z - 1‖ ≤ 3 * s ^ 2 at hdiff
      linarith
    have hs2 : s ^ 2 ≤ 1 / 4 := by nlinarith
    have hlow : 1 / 4 ≤ 1 - 3 * s ^ 2 := by linarith
    have hpos : 0 < 1 - 3 * s ^ 2 := by linarith
    have hlogsub := Real.log_le_sub_one_of_pos (inv_pos.mpr hpos)
    rw [Real.log_inv] at hlogsub
    have hfrac : (1 - 3 * s ^ 2)⁻¹ - 1 ≤ 12 * s ^ 2 := by
      rw [show (1 - 3 * s ^ 2)⁻¹ - 1 =
          (3 * s ^ 2) / (1 - 3 * s ^ 2) by field_simp [hpos.ne']; ring]
      apply (div_le_iff₀ hpos).mpr
      nlinarith [mul_le_mul_of_nonneg_left hlow (show 0 ≤ 12 * s ^ 2 by positivity)]
    have hpow : s ^ 2 ≤ s ^ (5 / 4 : ℝ) := by
      rw [← Real.rpow_natCast s 2]
      exact Real.rpow_le_rpow_of_exponent_ge hsp (by linarith) (by norm_num)
    have hweighted : 12 * s ^ 2 ≤ 100 * R ^ (1 / 4 : ℝ) * s ^ (5 / 4 : ℝ) := by
      calc
        _ ≤ 12 * s ^ (5 / 4 : ℝ) := by gcongr
        _ ≤ _ := by gcongr; linarith
    linarith [Real.log_le_log hpos hnorm]
  · rw [hlog]
    by_cases hmid : s ≤ 2
    · have hrLE : r ≤ 2 * R := by
        have hhalf : (1 / 2 : ℝ) ≤ R / r := by rw [← hs]; linarith
        linarith [(le_div_iff₀ hr).mp hhalf]
      have hlogr : Real.log r ≤ 1 + 4 * R ^ (1 / 4 : ℝ) := by
        calc
          Real.log r ≤ Real.log (2 * R) := Real.log_le_log hr hrLE
          _ = Real.log 2 + Real.log R := Real.log_mul (by norm_num) hRp.ne'
          _ ≤ _ := by
            linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num),
              log_le_four_mul_quarter_power hRp]
      have hlogline := Real.log_le_log (show 0 < (r ^ 3)⁻¹ by positivity) hlinNorm
      rw [Real.log_inv, Real.log_pow] at hlogline
      norm_num at hlogline
      have hsPow : (1 / 4 : ℝ) ≤ s ^ (5 / 4 : ℝ) := by
        calc
          _ = (1 / 2 : ℝ) ^ (2 : ℝ) := by rw [show (2 : ℝ) = (2 : ℕ) by norm_num, Real.rpow_natCast]; norm_num
          _ ≤ (1 / 2 : ℝ) ^ (5 / 4 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by norm_num)
          _ ≤ _ := Real.rpow_le_rpow (by norm_num) (by linarith) (by norm_num)
      have hweighted : 25 * R ^ (1 / 4 : ℝ) ≤ 100 * R ^ (1 / 4 : ℝ) * s ^ (5 / 4 : ℝ) := by
        nlinarith [mul_le_mul_of_nonneg_left hsPow (show 0 ≤ 100 * R ^ (1 / 4 : ℝ) by positivity)]
      linarith
    · have hn : 1 ≤ ‖1 - w‖ := by
        have h := norm_sub_norm_le w (1 : ℂ)
        rw [norm_one, norm_sub_rev] at h
        change s - 1 ≤ ‖1 - w‖ at h
        linarith
      have hspow : s ≤ s ^ (5 / 4 : ℝ) := by
        calc
          s = s ^ (1 : ℝ) := (Real.rpow_one _).symm
          _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
      have hweighted : s ≤ 100 * R ^ (1 / 4 : ℝ) * s ^ (5 / 4 : ℝ) :=
        hspow.trans (by
          simpa only [one_mul] using mul_le_mul_of_nonneg_right
            (show 1 ≤ 100 * R ^ (1 / 4 : ℝ) by linarith) (by positivity : 0 ≤ s ^ (5 / 4 : ℝ)))
      linarith [Real.log_nonneg hn]

/-- On a circle whose radius avoids the root moduli, the product has the
lower bound obtained by summing its factor estimates. Davenport page 77. -/
private theorem log_norm_canonical_product_lower {ι : Type*} {a : ι → ℂ}
    (ha : ∀ i, a i ≠ 0) (hsq : Summable fun i => (‖a i‖ ^ 2)⁻¹)
    (hpow : Summable fun i => ‖a i‖ ^ (-(5 / 4) : ℝ))
    {R : ℝ} {z : ℂ} (hR : 1 ≤ R) (hz : ‖z‖ = R)
    (hsep : ∀ i, (‖a i‖ ^ 2)⁻¹ < |R - ‖a i‖|) :
    -(100 * R ^ (3 / 2 : ℝ) * ∑' i, ‖a i‖ ^ (-(5 / 4) : ℝ)) ≤
      Real.log ‖∏' i, genusOneFactor (a i) z‖ := by
  let u (i : ι) := genusOneFactor (a i) z - 1
  let B := 100 * R ^ (3 / 2 : ℝ)
  have hRpos : 0 < R := zero_lt_one.trans_le hR
  have habs : Summable fun i => ‖u i‖ := by
    apply (hsq.mul_left (3 * R ^ 2)).of_norm_bounded_eventually
    filter_upwards [eventually_norm_gt ha hsq hRpos] with i hi
    simpa only [u, norm_norm] using norm_genus_one_sub_one_le_on (ha i) hz.le hi.le
  have hlogs : Summable (fun i => Real.log ‖genusOneFactor (a i) z‖) := by
    simpa only [u, add_sub_cancel] using habs.summable_log_norm_one_add
  have hne (i : ι) : genusOneFactor (a i) z ≠ 0 := by
    refine mul_ne_zero ?_ (Complex.exp_ne_zero _)
    intro he
    have hef : z / a i = 1 := by linear_combination -he
    have heq : z = a i := by simpa using (div_eq_iff (ha i)).mp hef
    have h := hsep i
    rw [← heq, hz, sub_self, abs_zero] at h
    exact (not_lt_of_ge (by positivity)) h
  have hpoint (i : ι) : -B * ‖a i‖ ^ (-(5 / 4) : ℝ) ≤ Real.log ‖genusOneFactor (a i) z‖ := by
    have hEq : R ^ (1 / 4 : ℝ) * (R / ‖a i‖) ^ (5 / 4 : ℝ) =
        R ^ (3 / 2 : ℝ) * ‖a i‖ ^ (-(5 / 4) : ℝ) := by
      rw [Real.div_rpow hRpos.le (norm_nonneg _),
        div_eq_mul_inv (R ^ (5 / 4 : ℝ)) (‖a i‖ ^ (5 / 4 : ℝ)), ← mul_assoc,
        ← Real.rpow_add hRpos, Real.rpow_neg (norm_nonneg _)]
      norm_num
    rw [show -B * ‖a i‖ ^ (-(5 / 4) : ℝ) =
        -(100 * R ^ (1 / 4 : ℝ) * (R / ‖a i‖) ^ (5 / 4 : ℝ)) by
      dsimp only [B]
      rw [mul_assoc (100 : ℝ) (R ^ (1 / 4 : ℝ)), hEq]
      ring]
    exact log_norm_genus_one_lower hR (ha i) hz (hsep i)
  have hP := (leaf_canonical_product_locally_uniform ha hsq).hasProd (mem_univ z)
  rw [Multipliable.norm_tprod hP.multipliable,
    ← Real.rexp_tsum_eq_tprod (fun i => norm_pos_iff.mpr (hne i)) hlogs, Real.log_exp]
  have h := (hpow.mul_left (-B)).tsum_le_tsum hpoint hlogs
  rw [hpow.tsum_mul_left] at h
  simpa only [B, neg_mul] using h

/-- LEAF: Davenport chapter 11, page 77, the lower product bound and growth of the quotient.
The entire zero-free quotient satisfies a logarithmic growth bound of order
three halves. -/
theorem leaf_canonical_quotient_growth (f g : ℂ → ℂ) (hg : Differentiable ℂ g)
    (hg0 : ∀ z, g z ≠ 0)
    (hF : ∃ C : ℝ, 0 < C ∧ ∀ z : ℂ, ‖f z‖ ≤ C * Real.exp (C * ‖z‖ * Real.log (‖z‖ + 2)))
    (hf0 : f 0 ≠ 0)
    (hsq : Summable fun i : ZeroIndex f => (‖(i.1 : ℂ)‖ ^ 2)⁻¹)
    (hpow : Summable fun i : ZeroIndex f => ‖(i.1 : ℂ)‖ ^ (-(5 / 4) : ℝ))
    (heq : ∀ z, f z = (∏' i : ZeroIndex f, genusOneFactor (i.1 : ℂ) z) * g z) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z, Real.log ‖g z‖ ≤ C * (1 + ‖z‖) ^ (3 / 2 : ℝ) + C := by
  obtain ⟨C, hC, hF⟩ := hF
  let a (i : ZeroIndex f) : ℂ := i.1
  have ha (i : ZeroIndex f) : a i ≠ 0 := by
    intro hi
    change (i.1 : ℂ) = 0 at hi
    exact hf0 (by simpa only [hi] using i.1.property)
  obtain ⟨L, hL, hRadii⟩ := leaf_radius_avoiding_root_moduli ha hsq
  let T := ∑' i : ZeroIndex f, ‖a i‖ ^ (-(5 / 4) : ℝ)
  have hT : 0 ≤ T := tsum_nonneg fun _ => by positivity
  let D := 4 * C * (3 : ℝ) ^ (1 / 4 : ℝ) + 100 * T
  have hD : 0 ≤ D := by dsimp [D]; positivity
  let K := D * (1 + L) ^ (3 / 2 : ℝ) + |Real.log C|
  have hDK : D * (1 + L) ^ (3 / 2 : ℝ) ≤ K := le_add_of_nonneg_right (abs_nonneg _)
  have hK : 0 ≤ K := (by positivity : 0 ≤ D * (1 + L) ^ (3 / 2 : ℝ)).trans hDK
  refine ⟨K, hK, fun z => ?_⟩
  obtain ⟨R, hRb, hsep⟩ := hRadii (1 + ‖z‖)
  have hR : 1 ≤ R := by linarith [hRb.1, norm_nonneg z]
  have hRp : 0 < R := zero_lt_one.trans_le hR
  have hRlt : ‖z‖ < R := by linarith [hRb.1]
  have hb (w : ℂ) (hw : ‖w‖ = R) : Real.log ‖g w‖ ≤ D * R ^ (3 / 2 : ℝ) + |Real.log C| := by
    have hAvoid (i : ZeroIndex f) : w ≠ a i := by
      intro hi
      have h := hsep i
      rw [← hi, hw, sub_self, abs_zero] at h
      exact (not_lt_of_ge (by positivity)) h
    have hPne := canonical_product_ne_zero ha hsq hAvoid
    have hfne : f w ≠ 0 := by
      rw [heq w]
      exact mul_ne_zero hPne (hg0 w)
    have hlg := Real.log_le_log (norm_pos_iff.mpr hfne) (hF w)
    rw [Real.log_mul hC.ne' (Real.exp_ne_zero _), Real.log_exp, hw] at hlg
    have hsum := log_norm_canonical_product_lower ha hsq hpow hR hw hsep
    have hlogf : Real.log ‖f w‖ = Real.log ‖∏' i : ZeroIndex f, genusOneFactor (a i) w‖ +
        Real.log ‖g w‖ := by
      rw [heq w, norm_mul, Real.log_mul (norm_ne_zero_iff.mpr hPne)
        (norm_ne_zero_iff.mpr (hg0 w))]
    have hlogR : Real.log (R + 2) ≤ 4 * (3 : ℝ) ^ (1 / 4 : ℝ) * R ^ (1 / 4 : ℝ) := by
      calc
        _ ≤ Real.log (3 * R) := Real.log_le_log (by positivity) (by linarith)
        _ ≤ 4 * (3 * R) ^ (1 / 4 : ℝ) := log_le_four_mul_quarter_power (by positivity)
        _ = _ := by rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 3) hRp.le, mul_assoc]
    have hmain : C * R * Real.log (R + 2) ≤ (4 * C * (3 : ℝ) ^ (1 / 4 : ℝ)) * R ^ (3 / 2 : ℝ) := by
      calc
        _ ≤ C * R * (4 * (3 : ℝ) ^ (1 / 4 : ℝ) * R ^ (1 / 4 : ℝ)) :=
          mul_le_mul_of_nonneg_left hlogR (by positivity)
        _ = (4 * C * (3 : ℝ) ^ (1 / 4 : ℝ)) * R ^ (5 / 4 : ℝ) := by
          rw [show (5 / 4 : ℝ) = 1 + 1 / 4 by norm_num,
            Real.rpow_add hRp, Real.rpow_one]
          ring
        _ ≤ _ := mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_le hR (by norm_num)) (by positivity)
    rw [hlogf] at hlg
    change -(100 * R ^ (3 / 2 : ℝ) * T) ≤ _ at hsum
    dsimp only [D]
    linarith [le_abs_self (Real.log C)]
  have hmax : ‖g z‖ ≤ Real.exp (D * R ^ (3 / 2 : ℝ) + |Real.log C|) := by
    apply Complex.norm_le_of_forall_mem_frontier_norm_le
      (Metric.isBounded_ball (x := (0 : ℂ)) (r := R)) hg.diffContOnCl
    · intro w hw
      have hw' := Metric.frontier_ball_subset_sphere hw
      exact (Real.log_le_iff_le_exp (norm_pos_iff.mpr (hg0 w))).mp
        (hb w (by simpa only [Metric.mem_sphere, dist_zero_right] using hw'))
    · exact subset_closure (by simpa only [Metric.mem_ball, dist_zero_right] using hRlt)
  have hRle : R ≤ (1 + L) * (1 + ‖z‖) := by
    nlinarith [hRb.2, mul_nonneg hL.le (norm_nonneg z)]
  have hRgrow : D * R ^ (3 / 2 : ℝ) ≤
      (D * (1 + L) ^ (3 / 2 : ℝ)) * (1 + ‖z‖) ^ (3 / 2 : ℝ) := by
    rw [mul_assoc, ← Real.mul_rpow (by positivity : 0 ≤ 1 + L) (by positivity)]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hRp.le hRle (by norm_num)) hD
  have hlog := (Real.log_le_iff_le_exp (norm_pos_iff.mpr (hg0 z))).mpr hmax
  have hcoef := mul_le_mul_of_nonneg_right hDK
    (show 0 ≤ (1 + ‖z‖) ^ (3 / 2 : ℝ) by positivity)
  have hconst : |Real.log C| ≤ K := le_add_of_nonneg_left (by positivity)
  linarith

/-- LEAF: Davenport chapter 11, pages 74 and 75, used on page 77 before display 6.
A zero-free entire function with logarithmic growth of order three halves
is the exponential of an affine function. -/
theorem leaf_zero_free_exp_affine {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hne : ∀ z, f z ≠ 0)
    (hg : ∃ C : ℝ, 0 ≤ C ∧ ∀ z, Real.log ‖f z‖ ≤ C * (1 + ‖z‖) ^ (3 / 2 : ℝ) + C) :
    ∃ A B : ℂ, ∀ z, f z = Complex.exp (A + B * z) := by
  obtain ⟨C, hC, hCg⟩ := hg
  have hderiv : Differentiable ℂ (fun z => deriv f z) := by fun_prop
  have hlogDiff := hderiv.div hf hne
  obtain ⟨φ, hφ0, hφ⟩ := hlogDiff.isExactOn_univ.with_val_at (0 : ℂ) (0 : ℂ)
  have hφ' (z : ℂ) : HasDerivAt φ (deriv f z / f z) z := hφ z (mem_univ z)
  have hφd : Differentiable ℂ φ := fun z => (hφ' z).differentiableAt
  have hd (z : ℂ) : HasDerivAt (fun w => f w * Complex.exp (-φ w)) 0 z := by
    have hExp : HasDerivAt (fun w => Complex.exp (-φ w))
        (Complex.exp (-φ z) * -(deriv f z / f z)) z :=
      (Complex.hasDerivAt_exp (-φ z)).comp z (hφ' z).neg
    convert (hf z).hasDerivAt.mul hExp using 1
    field_simp [hne z]
    ring
  have hexp (z : ℂ) : f z = f 0 * Complex.exp (φ z) := by
    have hh := congrArg (fun w : ℂ => w * Complex.exp (φ z))
      (is_const_of_deriv_eq_zero (fun w => (hd w).differentiableAt)
        (fun w => (hd w).deriv) z 0)
    simpa only [hφ0, neg_zero, Complex.exp_zero, mul_one, mul_assoc, ← Complex.exp_add,
      neg_add_cancel] using hh
  let K := |C - Real.log ‖f 0‖| + 1
  have hK : 0 < K := by dsimp [K]; positivity
  have hre (z : ℂ) : (φ z).re ≤ C * (1 + ‖z‖) ^ (3 / 2 : ℝ) + K := by
    have hl := hCg z
    rw [hexp z, norm_mul, Complex.norm_exp, Real.log_mul (norm_ne_zero_iff.mpr (hne 0))
      (Real.exp_ne_zero _), Real.log_exp] at hl
    dsimp only [K]
    linarith [le_abs_self (C - Real.log ‖f 0‖)]
  let D := 2 * (C * (2 : ℝ) ^ (3 / 2 : ℝ) + K)
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hsize (z : ℂ) : ‖φ z‖ ≤ D * (1 + ‖z‖) ^ (3 / 2 : ℝ) := by
    let R := 2 * ‖z‖ + 1
    let M := C * (1 + R) ^ (3 / 2 : ℝ) + K
    have hR : 0 < R := by dsimp [R]; positivity
    have hM : 0 < M := by dsimp [M]; positivity
    have hRz : ‖z‖ < R := by dsimp [R]; linarith [norm_nonneg z]
    have hmap : MapsTo φ (Metric.ball 0 R) {w | w.re ≤ M} := by
      intro w hw
      have hw' : ‖w‖ < R := by simpa only [Metric.mem_ball, dist_zero_right] using hw
      have hpw : (1 + ‖w‖) ^ (3 / 2 : ℝ) ≤ (1 + R) ^ (3 / 2 : ℝ) :=
        Real.rpow_le_rpow (by positivity) (by linarith) (by norm_num)
      exact (hre w).trans (add_le_add (mul_le_mul_of_nonneg_left hpw hC) le_rfl)
    have hBC := Complex.borelCaratheodory_zero hM hφd.differentiableOn hmap hR
      (by simpa only [Metric.mem_ball, dist_zero_right] using hRz) hφ0
    calc
      ‖φ z‖ ≤ 2 * M * ‖z‖ / (R - ‖z‖) := hBC
      _ ≤ 2 * M := (div_le_iff₀ (by linarith)).2
        (mul_le_mul_of_nonneg_left (by dsimp [R]; linarith) (by positivity))
      _ ≤ D * (1 + ‖z‖) ^ (3 / 2 : ℝ) := by
        have hx := Real.one_le_rpow (show 1 ≤ 1 + ‖z‖ by linarith [norm_nonneg z])
          (show (0 : ℝ) ≤ 3 / 2 by norm_num)
        have h := mul_le_mul_of_nonneg_left hx hK.le
        dsimp only [M, D]
        rw [show 1 + R = 2 * (1 + ‖z‖) by dsimp [R]; ring,
          Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) (by positivity)]
        linarith
  have hsecond (y : ℂ) : iteratedDeriv 2 φ y = 0 := by
    let A := D * (2 + ‖y‖) ^ (3 / 2 : ℝ)
    have hA : 0 ≤ A := by dsimp [A]; positivity
    have hlim : Tendsto (fun r : ℝ => (2 * A) * r ^ (-(1 / 2) : ℝ)) atTop (𝓝 0) := by
      simpa only [mul_zero] using
        (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).const_mul (2 * A)
    apply norm_eq_zero.mp
    refine le_antisymm (ge_of_tendsto hlim (eventually_atTop.mpr ⟨1, fun r hr => ?_⟩))
      (norm_nonneg _)
    have hrp : 0 < r := zero_lt_one.trans_le hr
    have hsup (w : ℂ) (hw : w ∈ Metric.sphere y r) : ‖φ w‖ ≤ A * r ^ (3 / 2 : ℝ) := by
      have hw' : ‖w - y‖ = r := by simpa only [Metric.mem_sphere, dist_eq_norm] using hw
      have htri : ‖w‖ ≤ r + ‖y‖ := by simpa only [sub_add_cancel, hw'] using norm_add_le (w - y) y
      have hrad : 1 + ‖w‖ ≤ (2 + ‖y‖) * r := by
        nlinarith [mul_nonneg (sub_nonneg.mpr hr) (norm_nonneg y)]
      calc
        _ ≤ D * (1 + ‖w‖) ^ (3 / 2 : ℝ) := hsize w
        _ ≤ D * ((2 + ‖y‖) * r) ^ (3 / 2 : ℝ) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hrad (by norm_num)) hD
        _ = _ := by rw [Real.mul_rpow (by positivity : 0 ≤ 2 + ‖y‖) hrp.le]; simp [A, mul_assoc]
    have hCa : ‖iteratedDeriv 2 φ y‖ ≤ 2 * (A * r ^ (3 / 2 : ℝ)) / r ^ (2 : ℕ) := by
      simpa using Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le 2 hrp hφd.diffContOnCl hsup
    refine hCa.trans_eq ?_
    rw [← mul_assoc, mul_div_assoc,
      show r ^ (2 : ℕ) = r ^ (2 : ℝ) from (Real.rpow_natCast r 2).symm,
      ← Real.rpow_sub hrp, show (3 / 2 : ℝ) - 2 = -(1 / 2) by norm_num]
  have hφconst (z : ℂ) : deriv φ z = deriv φ 0 := by
    refine is_const_of_deriv_eq_zero (by fun_prop) (fun y => ?_) z 0
    have h := hsecond y
    change iteratedDeriv (1 + 1) φ y = 0 at h
    rwa [iteratedDeriv_succ, iteratedDeriv_one] at h
  let B := deriv φ 0
  have hlin (z : ℂ) : φ z = B * z := by
    have hh (w : ℂ) : HasDerivAt (fun t => φ t - B * t) 0 w := by
      have hm : HasDerivAt (fun t : ℂ => B * t) B w := by
        simpa only [id_eq, mul_one] using (hasDerivAt_id w).const_mul B
      have he : deriv φ w - B = 0 := sub_eq_zero.mpr (hφconst w)
      change HasDerivAt (φ - fun t : ℂ => B * t) 0 w
      simpa only [he] using (hφd w).hasDerivAt.sub hm
    have h := is_const_of_deriv_eq_zero (fun w => (hh w).differentiableAt)
      (fun w => (hh w).deriv) z 0
    simpa only [hφ0, mul_zero, sub_zero, sub_eq_zero] using h
  refine ⟨Complex.log (f 0), B, fun z => ?_⟩
  rw [hexp z, hlin z, Complex.exp_add, Complex.exp_log (hne 0)]

/-- The inverse-square case of the zero sum on Davenport page 76. -/
private theorem zero_inverse_square_summable (f : ℂ → ℂ) (hf : Differentiable ℂ f)
    (hf0 : f 0 ≠ 0)
    (hg : ∃ C : ℝ, 0 < C ∧ ∀ z : ℂ, ‖f z‖ ≤ C * Real.exp (C * ‖z‖ * Real.log (‖z‖ + 2))) :
    Summable fun i : ZeroIndex f => (‖(i.1 : ℂ)‖ ^ 2)⁻¹ := by
  have h := leaf_zero_inverse_power_summable f hf hf0 hg (p := 2) (by norm_num)
  simpa only [Real.rpow_neg (norm_nonneg _), show (2 : ℝ) = (2 : ℕ) by norm_num,
    Real.rpow_natCast] using h

/-- Davenport chapter 11, page 77, display 6.
An entire function with the order one growth bound factors into an affine
exponential and the genus one product over its zero occurrences. -/
theorem hadamard_factorization_order_one (f : ℂ → ℂ) (hf : Differentiable ℂ f)
    (hf0 : f 0 ≠ 0)
    (hg : ∃ C : ℝ, 0 < C ∧ ∀ z : ℂ, ‖f z‖ ≤ C * Real.exp (C * ‖z‖ * Real.log (‖z‖ + 2))) :
    ∃ A B : ℂ, ∀ z, f z = Complex.exp (A + B * z) * ∏' i : ZeroIndex f, genusOneFactor (i.1 : ℂ) z := by
  have hsq := zero_inverse_square_summable f hf hf0 hg
  have hpow := leaf_zero_inverse_power_summable f hf hf0 hg (p := 5 / 4) (by norm_num)
  obtain ⟨g, hgd, hgne, heq⟩ := leaf_canonical_product_quotient f hf hf0 hsq
  obtain ⟨A, B, hga⟩ := leaf_zero_free_exp_affine hgd hgne
    (leaf_canonical_quotient_growth f g hgd hgne hg hf0 hsq hpow heq)
  exact ⟨A, B, fun z => by rw [heq z, hga z, mul_comm]⟩

/-- Davenport chapter 11, page 77, display 6, differentiated off the zeros.
The zero index lists each zero as many times as its analytic order. -/
theorem hadamard_logDeriv_order_one (f : ℂ → ℂ) (hf : Differentiable ℂ f) (hf0 : f 0 ≠ 0)
    (hg : ∃ C : ℝ, 0 < C ∧ ∀ s : ℂ, ‖f s‖ ≤ C * Real.exp (C * ‖s‖ * Real.log (‖s‖ + 2))) :
    ∃ B : ℂ, ∀ s : ℂ, f s ≠ 0 →
      Summable (fun i : (Σ ρ : {ρ : ℂ // f ρ = 0}, Fin (analyticOrderNatAt f (ρ : ℂ))) =>
        1 / (s - (i.1 : ℂ)) + 1 / (i.1 : ℂ)) ∧
      logDeriv f s = B + ∑' i : (Σ ρ : {ρ : ℂ // f ρ = 0}, Fin (analyticOrderNatAt f (ρ : ℂ))),
        (1 / (s - (i.1 : ℂ)) + 1 / (i.1 : ℂ)) := by
  let a (i : ZeroIndex f) : ℂ := i.1
  have ha (i : ZeroIndex f) : a i ≠ 0 := by
    intro hi
    change (i.1 : ℂ) = 0 at hi
    exact hf0 (by simpa only [hi] using i.1.property)
  have hsq := zero_inverse_square_summable f hf hf0 hg
  obtain ⟨A, B, hga⟩ := hadamard_factorization_order_one f hf hf0 hg
  refine ⟨B, fun s hs => ?_⟩
  let P (z : ℂ) := ∏' i : ZeroIndex f, genusOneFactor (a i) z
  have hpne : P s ≠ 0 := by
    intro h
    apply hs
    have h' : (∏' i : ZeroIndex f, genusOneFactor (i.1 : ℂ) s) = 0 := h
    simpa only [h', mul_zero] using hga s
  have hsa (i : ZeroIndex f) : s ≠ a i := by
    intro hi
    change s = (i.1 : ℂ) at hi
    exact hs (hi.symm ▸ i.1.property)
  obtain ⟨hsum, hlog⟩ := leaf_logDeriv_canonical_product ha hsq hsa hpne
  refine ⟨hsum.of_norm, ?_⟩
  have hPdiff : Differentiable ℂ P := differentiable_canonical_product ha hsq
  have hAf : f = fun z => P z * Complex.exp (A + B * z) := funext fun z => by
    change f z = (∏' i : ZeroIndex f, genusOneFactor (i.1 : ℂ) z) * Complex.exp (A + B * z)
    exact (hga z).trans (mul_comm _ _)
  have hdlin : HasDerivAt (fun z => A + B * z) B s := by
    simpa using ((hasDerivAt_id s).const_mul B).const_add A
  have hExpD : HasDerivAt (fun z => Complex.exp (A + B * z))
      (Complex.exp (A + B * s) * B) s := (Complex.hasDerivAt_exp _).comp s hdlin
  have hExpLog : logDeriv (fun z => Complex.exp (A + B * z)) s = B := by
    rw [logDeriv_apply, hExpD.deriv, mul_comm, mul_div_cancel_right₀ _ (Complex.exp_ne_zero _)]
  calc
    logDeriv f s = logDeriv (fun z => P z * Complex.exp (A + B * z)) s :=
      congrArg (fun F => logDeriv F s) hAf
    _ = logDeriv P s + B := by
      rw [logDeriv_fun_mul s hpne (Complex.exp_ne_zero (A + B * s)) (hPdiff s)
        hExpD.differentiableAt, hExpLog]
    _ = _ := by
      change logDeriv P s + B = B + ∑' i : ZeroIndex f, (1 / (s - a i) + 1 / a i)
      rw [add_comm (logDeriv P s), show logDeriv P s = _ from hlog]

/-- Davenport chapter 11, page 78, the factor inequality following display 7. -/
theorem norm_genus_one_le_exp (w : ℂ) : ‖(1 - w) * Complex.exp w‖ ≤ Real.exp (2 * ‖w‖) := by
  rw [norm_mul, Complex.norm_exp, two_mul, Real.exp_add]
  have h₁ : ‖1 - w‖ ≤ Real.exp ‖w‖ := by
    calc
      _ ≤ 1 + ‖w‖ := by simpa only [norm_one] using norm_sub_le (1 : ℂ) w
      _ ≤ _ := by simpa only [add_comm] using Real.add_one_le_exp ‖w‖
  exact mul_le_mul h₁ (Real.exp_le_exp.mpr (Complex.re_le_norm w))
    (Real.exp_nonneg _) (Real.exp_nonneg _)

/-- Davenport chapter 11, page 78, display 7, on moduli at least one.
If the inverse zero moduli are summable, the entire function has exponential
type. The inequality is strict on the stated range. -/
theorem exponential_type_of_summable_inverse_zeros (f : ℂ → ℂ)
    (hf : Differentiable ℂ f) (hf0 : f 0 ≠ 0)
    (hg : ∃ C : ℝ, 0 < C ∧ ∀ z : ℂ, ‖f z‖ ≤ C * Real.exp (C * ‖z‖ * Real.log (‖z‖ + 2)))
    (hi : Summable fun i : ZeroIndex f => ‖(i.1 : ℂ)‖⁻¹) :
    ∃ C : ℝ, 0 < C ∧ ∀ z : ℂ, 1 ≤ ‖z‖ → ‖f z‖ < Real.exp (C * ‖z‖) := by
  classical
  obtain ⟨A, B, hprod⟩ := hadamard_factorization_order_one f hf hf0 hg
  let T := ∑' i : ZeroIndex f, ‖(i.1 : ℂ)‖⁻¹
  have hT : 0 ≤ T := tsum_nonneg fun _ => by positivity
  let C := |A.re| + ‖B‖ + 2 * T + 1
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C, hC, fun z hz => ?_⟩
  have hsq := zero_inverse_square_summable f hf hf0 hg
  have ha (i : ZeroIndex f) : (i.1 : ℂ) ≠ 0 := by
    intro hh
    exact hf0 (by simpa only [hh] using i.1.property)
  let a (i : ZeroIndex f) : ℂ := i.1
  have hP := (leaf_canonical_product_locally_uniform ha hsq).hasProd (mem_univ z)
  have hPnorm : ‖∏' i : ZeroIndex f, genusOneFactor (a i) z‖ ≤ Real.exp (2 * ‖z‖ * T) := by
    apply le_of_tendsto hP.norm
    filter_upwards with S
    calc
      (∏ i ∈ S, ‖genusOneFactor (a i) z‖) ≤ ∏ i ∈ S, Real.exp (2 * ‖z‖ * ‖a i‖⁻¹) := by
        apply Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
        intro i _
        have hh := norm_genus_one_le_exp (z / a i)
        rw [norm_div, div_eq_mul_inv ‖z‖ ‖a i‖, ← mul_assoc] at hh
        exact hh
      _ = Real.exp (∑ i ∈ S, 2 * ‖z‖ * ‖a i‖⁻¹) := (Real.exp_sum S _).symm
      _ ≤ Real.exp (2 * ‖z‖ * T) := by
        rw [Real.exp_le_exp, ← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left (hi.sum_le_tsum S (fun _ _ => by positivity)) (by positivity)
  rw [hprod z, norm_mul, Complex.norm_exp]
  calc
    _ ≤ Real.exp ((A + B * z).re) * Real.exp (2 * ‖z‖ * T) :=
      mul_le_mul_of_nonneg_left hPnorm (Real.exp_nonneg _)
    _ = Real.exp ((A + B * z).re + 2 * ‖z‖ * T) := (Real.exp_add _ _).symm
    _ < Real.exp (C * ‖z‖) := by
      apply Real.exp_lt_exp.mpr
      have h₁ : A.re ≤ |A.re| * ‖z‖ := (le_abs_self _).trans
        (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hz (abs_nonneg A.re))
      have h₂ : (B * z).re ≤ ‖B‖ * ‖z‖ := by
        simpa only [norm_mul] using Complex.re_le_norm (B * z)
      rw [Complex.add_re]
      dsimp only [C]
      nlinarith

end LeanLab.Routes.HadamardOrderOne
