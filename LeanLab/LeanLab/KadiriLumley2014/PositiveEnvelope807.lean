/-
P0059 arXiv 1407.7902v1, pages 8 and 9, Lemma 2.6 and displays 2.50 to 2.63.
AI wrote this Lean code. Goldbach is open.
-/
import LeanLab.KadiriLumley2014.SPLIT_Decomp92_table_endpoint_budget
import LeanLab.KadiriLumley2014.LegendreCertificates807
import Batteries.Tactic.OpenPrivate

namespace LeanLab.KadiriLumley2014.Task807

open Real Finset MeasureTheory Task64 Task92 Task259 Task399 Task796
open scoped ComplexConjugate
open LeanLab.PNTPort.ZetaZeros (ord_one_sub zeta_one_sub_eq_zero)

open private StripZero from LeanLab.KadiriLumley2014.SPLIT_Decomp92_table_endpoint_budget
open private sigma2_smoothing_sum_le_certified_count from LeanLab.KadiriLumley2014.LegendreCertificates807

/-- The reflection in the critical line preserves the ordinate. P0059 page 7 display 2.37. -/
private noncomputable def criticalReflect (ρ : StripZero) : StripZero :=
  stripZeroConjS1k ⟨1 - ρ.1, zeta_one_sub_eq_zero ρ.2.2.1 ρ.2.2.2 ρ.2.1,
    by simpa using sub_pos.mpr ρ.2.2.2, by simpa using ρ.2.2.1⟩

private theorem criticalReflect_re (ρ : StripZero) :
    (criticalReflect ρ).1.re = 1 - ρ.1.re := by simp [criticalReflect, stripZeroConjS1k]

private theorem criticalReflect_im (ρ : StripZero) :
    (criticalReflect ρ).1.im = ρ.1.im := by simp [criticalReflect, stripZeroConjS1k]

private theorem criticalReflect_involutive : Function.Involutive criticalReflect := by
  intro ρ
  apply Subtype.ext
  apply Complex.ext
  · rw [criticalReflect_re, criticalReflect_re]
    ring
  · rw [criticalReflect_im, criticalReflect_im]

private theorem criticalReflect_order (ρ : StripZero) :
    analyticOrderNatAt riemannZeta (criticalReflect ρ : ℂ) = analyticOrderNatAt riemannZeta (ρ : ℂ) := by
  have hne : 1 - ρ.1 ≠ 1 := by
    intro h
    have hr := congrArg Complex.re h
    simp at hr
    linarith [ρ.2.2.1]
  change analyticOrderNatAt riemannZeta (conj (1 - ρ.1)) = _
  rw [analyticOrderNatAt_zeta_conj_S1k hne, ord_one_sub ρ.2.2.1 ρ.2.2.2]

/-- Compare a finite positive-ordinate selection with its global nonnegative sum. -/
private theorem sum_le_positiveZeroSum (f : ℂ → ℝ) (s : Finset StripZero)
    (hs : ∀ ρ ∈ s, 0 < ρ.1.im) (hf : ∀ ρ : StripZero, 0 < ρ.1.im → 0 ≤ f ρ)
    (hsum : Summable (fun ρ : StripZero => if 0 < ρ.1.im then
      (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℝ) * f ρ else 0)) :
    ∑ ρ ∈ s, (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℝ) * f ρ ≤ positiveZeroSum f := by
  unfold positiveZeroSum
  refine le_trans ?_ (hsum.sum_le_tsum s (fun ρ => ?_))
  · exact le_of_eq (Finset.sum_congr rfl (fun ρ hρ => (ite_eq_left (hs ρ hρ)).symm))
  · intro _
    by_cases h : 0 < ρ.1.im
    · simp only [ite_eq_left h]
      exact mul_nonneg (Nat.cast_nonneg _) (hf ρ h)
    · simp [h]

/-- The two exponential coefficients at real parts in the central strip
are bounded by the reflected pair at its edges. P0059 page 8 display 2.59. -/
private theorem reflected_exp_power_le {X u b a : ℝ} (hX : 1 ≤ X) (hu : 0 ≤ u)
    (ha : a ≤ b) (hb : b ≤ 1 - a) :
    (Real.exp (u * b) + 1) * X ^ (b - 1) + (Real.exp (u * (1 - b)) + 1) * X ^ (-b) ≤
      (Real.exp (u * (1 - a)) + 1) * X ^ (-a) + (Real.exp (u * a) + 1) * X ^ (a - 1) := by
  have hX0 : 0 ≤ X := zero_le_one.trans hX
  have hY : 1 ≤ X * Real.exp u := by
    simpa only [one_mul] using mul_le_mul hX (Real.one_le_exp hu) zero_le_one hX0
  have h1 := reflected_power_le hX ha hb
  have h2 := mul_le_mul_of_nonneg_left (reflected_power_le hY ha hb) (Real.exp_pos u).le
  have h (e : ℝ) : Real.exp u * (X * Real.exp u) ^ e = Real.exp (u * (e + 1)) * X ^ e := by
    rw [Real.mul_rpow hX0 (Real.exp_pos u).le, ← Real.exp_mul]
    rw [show u * (e + 1) = u + u * e by ring, Real.exp_add]
    ring
  rw [mul_add, mul_add, h, h, h, h] at h2
  rw [show b - 1 + 1 = b by ring, show -b + 1 = 1 - b by ring,
    show -a + 1 = 1 - a by ring, show a - 1 + 1 = a by ring] at h2
  linarith only [h1, h2]

/-- The package of exponentials and powers for a reflected pair.
P0059 page 5 display 2.28 and page 8 display 2.59. -/
private theorem smoothing_pair_le {m : ℕ} {δ u X : ℝ} (hδ : 0 < δ) (hu : 0 < u) (hX : 0 ≤ X)
    (ρ : StripZero) (hγ : 0 < ρ.1.im) :
    zeroSummand m δ u X ρ + zeroSummand m δ u X (criticalReflect ρ) ≤
      higherFactor m δ / ((Real.exp u - 1) * δ ^ m) *
        ((analyticOrderNatAt riemannZeta (ρ : ℂ) : ℝ) / ρ.1.im ^ (m + 1)) *
        ((Real.exp (u * ρ.1.re) + 1) * X ^ (ρ.1.re - 1) +
          (Real.exp (u * (1 - ρ.1.re)) + 1) * X ^ (-ρ.1.re)) := by
  have ha (z : StripZero) (hz : 0 < z.1.im) :
      zeroSummand m δ u X z ≤ higherFactor m δ / ((Real.exp u - 1) * δ ^ m) *
        ((analyticOrderNatAt riemannZeta (z : ℂ) : ℝ) / z.1.im ^ (m + 1)) *
        ((Real.exp (u * z.1.re) + 1) * X ^ (z.1.re - 1)) := by
    have hG := smoothingG_norm_higher_im m hδ hu z.2.2.1 z.2.2.2.le hz
    unfold zeroSummand
    calc
      _ ≤ (analyticOrderNatAt riemannZeta (z : ℂ) : ℝ) * _ * X ^ (z.1.re - 1) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hG (Nat.cast_nonneg _)) (Real.rpow_nonneg hX _)
      _ = _ := by
        have he : Real.exp u - 1 ≠ 0 := sub_ne_zero.mpr (Real.one_lt_exp_iff.mpr hu).ne'
        field_simp [he, hδ.ne', hz.ne']
  have hρ := ha ρ hγ
  have hr := ha (criticalReflect ρ) (by rwa [criticalReflect_im])
  rw [criticalReflect_order, criticalReflect_re, criticalReflect_im,
    show 1 - ρ.1.re - 1 = -ρ.1.re by ring] at hr
  rw [mul_add]
  exact add_le_add hρ hr

/-- The complete reflected pair bounds the partial sum on either side of the line. -/
private theorem sum_le_reflection_pair {α : Type*} [DecidableEq α] (f : α → ℝ)
    (hf : ∀ x, 0 ≤ f x) {r : α → α} (hr : Function.Involutive r)
    (s : Finset α) (p : α → Prop) [DecidablePred p] :
    ∑ x ∈ s, f x ≤ ∑ x ∈ (s.filter p ∪ (s.filter (fun x => ¬ p x)).image r), (f x + f (r x)) := by
  let a := s.filter p
  let b := (s.filter (fun x => ¬ p x)).image r
  rw [← Finset.sum_filter_add_sum_filter_not s p]
  change (∑ x ∈ a, f x) + ∑ x ∈ s.filter (fun x => ¬ p x), f x ≤ _
  have he : ∑ x ∈ b, f (r x) = ∑ x ∈ s.filter (fun x => ¬ p x), f x := by
    unfold b
    rw [Finset.sum_image hr.injective.injOn]
    exact Finset.sum_congr rfl (fun x _ => congrArg f (hr x))
  rw [← he, Finset.sum_add_distrib]
  exact add_le_add (Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left (fun x _ _ => hf x))
    (Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_right (fun x _ _ => hf _))

/-- A sum on a reflection-invariant region is bounded by half the sum of pair bounds. -/
private theorem sum_le_of_reflection_pair {α : Type*} [DecidableEq α] (f B : α → ℝ)
    (hf : ∀ x, 0 ≤ f x) {r : α → α} (hr : Function.Involutive r)
    (p : α → Prop) (hp : ∀ x, p x → p (r x)) (s : Finset α) (hs : ∀ x ∈ s, p x)
    (hB : ∀ x, p x → f x + f (r x) ≤ B x)
    {C : ℝ} (hSum : ∀ t : Finset α, (∀ x ∈ t, p x) → ∑ x ∈ t, B x ≤ 2 * C) :
    ∑ x ∈ s, f x ≤ C := by
  let v := s ∪ s.image r
  have hv (x) (hx : x ∈ v) : p x := by
    rcases Finset.mem_union.mp hx with h | h
    · exact hs x h
    · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp h
      exact hp y (hs y hy)
  have hmap : v.image r = v := by
    dsimp [v]
    have hId : r ∘ r = id := funext hr
    rw [Finset.image_union, Finset.image_image, hId, Finset.image_id, Finset.union_comm]
  have hsum : ∑ x ∈ v, f (r x) = ∑ x ∈ v, f x := by
    rw [← Finset.sum_image hr.injective.injOn, hmap]
  have hh := Finset.sum_le_sum (fun x hx => hB x (hv x hx))
  rw [Finset.sum_add_distrib, hsum] at hh
  have htotal := hh.trans (hSum v hv)
  have hsmall : ∑ x ∈ s, f x ≤ ∑ x ∈ v, f x :=
    Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left (fun x _ _ => hf x)
  linarith

/-- Conjugation pairs ordinates within any condition on the real part. -/
private theorem sum_abs_height_re_le {m : ℕ} {δ u X B : ℝ} (hδ : 0 ≤ δ)
    (p q : ℝ → Prop) [DecidablePred p] [DecidablePred q] (s : Finset StripZero)
    (hbound : ∀ w : Finset StripZero, (∀ ρ ∈ w, 0 < ρ.1.im ∧ p ρ.1.im ∧ q ρ.1.re) →
      ∑ ρ ∈ w, zeroSummand m δ u X ρ ≤ B) :
    ∑ ρ ∈ s.filter (fun ρ => p |ρ.1.im| ∧ q ρ.1.re), zeroSummand m δ u X ρ ≤ 2 * B := by
  let f (ρ : StripZero) : ℝ := if q ρ.1.re then zeroSummand m δ u X ρ else 0
  have hConj (ρ : StripZero) : f (stripZeroConjS1k ρ) = f ρ := by
    simp only [f, stripZeroConjS1k, Complex.conj_re]
    split_ifs with h
    · exact zeroSummand_conj hδ ρ
    · rfl
  have hPos (w : Finset StripZero) (hw : ∀ ρ ∈ w, 0 < ρ.1.im ∧ p ρ.1.im) :
      ∑ ρ ∈ w, f ρ ≤ B := by
    unfold f
    rw [← Finset.sum_filter]
    apply hbound
    intro ρ hρ
    obtain ⟨hmem, hq⟩ := Finset.mem_filter.mp hρ
    exact ⟨(hw ρ hmem).1, (hw ρ hmem).2, hq⟩
  have h := sum_abs_ordinate_le p s f hConj hPos
  simpa only [f, ← Finset.sum_filter, Finset.filter_filter] using h

/-- P0059 page 8 displays 2.59 and 2.60.
The central high strip uses the two separate B3 coefficients. CONDITIONAL ON Rosser's count. -/
theorem central_high_sum_le {m : ℕ} {δ u X σ : ℝ} (hm : 2 ≤ m)
    (hδ : 0 < δ) (hu : 0 < u) (hX : 1 ≤ X) (hCount : RosserCountBound) (s : Finset StripZero) :
    ∑ ρ ∈ s.filter (fun ρ => (30610000000 : ℝ) < |ρ.1.im| ∧ 1 - σ ≤ ρ.1.re ∧ ρ.1.re ≤ σ),
      zeroSummand m δ u X ρ ≤
        2 * higherFactor m δ * (Real.exp (u * σ) + 1) / (δ ^ m * (Real.exp u - 1)) *
            zeroS3 m * X ^ (σ - 1) +
          2 * higherFactor m δ * (Real.exp (u * (1 - σ)) + 1) / (δ ^ m * (Real.exp u - 1)) *
            zeroS3 m * X ^ (-σ) := by
  classical
  let A := (Real.exp (u * σ) + 1) * X ^ (σ - 1) + (Real.exp (u * (1 - σ)) + 1) * X ^ (-σ)
  let K := higherFactor m δ / ((Real.exp u - 1) * δ ^ m)
  let M (ρ : StripZero) := (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℝ) / ρ.1.im ^ (m + 1)
  let p (ρ : StripZero) := (30610000000 : ℝ) < ρ.1.im ∧ 1 - σ ≤ ρ.1.re ∧ ρ.1.re ≤ σ
  have hX0 : 0 ≤ X := zero_le_one.trans hX
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hK : 0 ≤ K := by
    have hn := higherFactor_nonneg_S10 m hδ.le
    have he := sub_nonneg.mpr (Real.one_le_exp hu.le)
    dsimp [K]
    positivity
  have hReflect (ρ : StripZero) (hρ : p ρ) : p (criticalReflect ρ) := by
    obtain ⟨hg, ha, hb⟩ := hρ
    dsimp only [p]
    rw [criticalReflect_re, criticalReflect_im]
    exact ⟨hg, by linarith, by linarith⟩
  have hPair (ρ : StripZero) (hρ : p ρ) :
      zeroSummand m δ u X ρ + zeroSummand m δ u X (criticalReflect ρ) ≤ (K * A) * M ρ := by
    have hg : 0 < ρ.1.im := by linarith only [hρ.1]
    have hE := reflected_exp_power_le hX hu.le hρ.2.1 (show ρ.1.re ≤ 1 - (1 - σ) by linarith [hρ.2.2])
    rw [show 1 - (1 - σ) = σ by ring, show -(1 - σ) = σ - 1 by ring,
      show 1 - σ - 1 = -σ by ring] at hE
    refine (smoothing_pair_le hδ hu hX0 ρ hg).trans ?_
    have hM : 0 ≤ M ρ := by dsimp [M]; positivity
    change K * M ρ * _ ≤ K * A * M ρ
    rw [mul_right_comm K A (M ρ)]
    exact mul_le_mul_of_nonneg_left hE (mul_nonneg hK hM)
  have hPos (w : Finset StripZero) (hw : ∀ ρ ∈ w, 0 < ρ.1.im ∧ p ρ) :
      ∑ ρ ∈ w, zeroSummand m δ u X ρ ≤ K * A * zeroS3 m := by
    refine sum_le_of_reflection_pair _ (fun ρ => K * A * M ρ) (zeroSummand_nonneg m δ u hX0)
      criticalReflect_involutive p hReflect w (fun ρ hρ => (hw ρ hρ).2) hPair ?_
    intro t ht
    rw [← Finset.mul_sum]
    have hZ := finite_positive_power_le hm hCount t (fun ρ hρ => (ht ρ hρ).1)
    dsimp [M] at *
    have hZ0 : 0 ≤ zeroS3 m := by simpa using finite_positive_power_le hm hCount ∅ (by simp)
    linarith only [mul_le_mul_of_nonneg_left hZ (mul_nonneg hK hA), mul_nonneg (mul_nonneg hK hA) hZ0]
  have h := sum_abs_height_re_le hδ.le (fun t => (30610000000 : ℝ) < t)
    (fun b => 1 - σ ≤ b ∧ b ≤ σ) s hPos
  convert h using 1
  simp only [K, A, div_eq_mul_inv]
  ring

/-- P0059 page 9 before display 2.61. The zero-free region places the
reflection pair within the strip of width determined by its ordinate. -/
private theorem outer_reflected_power_le {X : ℝ} (hX : 1 ≤ X) (hZF : ZeroFreeRegion 5.69693)
    (ρ : StripZero) (hγ : (30610000000 : ℝ) < ρ.1.im) :
    X ^ (ρ.1.re - 1) + X ^ (-ρ.1.re) ≤
      X ^ (-1 / (5.69693 * Real.log ρ.1.im)) + X ^ (-1 + 1 / (5.69693 * Real.log 30610000000)) := by
  have h2 : 2 ≤ ρ.1.im := by linarith
  have h0 : 0 < ρ.1.im := by linarith
  let a := 1 / (5.69693 * Real.log ρ.1.im)
  have hz (z : StripZero) (he : z.1.im = ρ.1.im) : z.1.re ≤ 1 - a := by
    by_contra! hc
    apply hZF z (by simpa only [he, abs_of_pos h0] using h2) _ z.2.1
    simpa only [he, abs_of_pos h0] using hc.le
  have ha : a ≤ ρ.1.re := by
    have h := hz (criticalReflect ρ) (criticalReflect_im ρ)
    rw [criticalReflect_re] at h
    linarith
  have hp := reflected_power_le hX ha (hz ρ rfl)
  have hA : a ≤ 1 / (5.69693 * Real.log 30610000000) := by
    apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
    gcongr
  refine hp.trans (add_le_add ?_ ?_)
  · rw [show -a = -1 / (5.69693 * Real.log ρ.1.im) by simp [a, neg_div]]
  · exact Real.rpow_le_rpow_of_exponent_le hX (by linarith only [hA])

/-- P0059 page 9 displays 2.61 to 2.63. The outer high strip is bounded by
its density and weighted density sums. CONDITIONAL ON Kadiri's zero-free region and the two bounds. -/
theorem outer_high_sum_le {m : ℕ} {δ u X σ c1 c2 c3 : ℝ} (hm : 2 ≤ m)
    (hδ : 0 < δ) (hu : 0 < u) (hX : 1 ≤ X) (hZF : ZeroFreeRegion 5.69693)
    (hS4 : positiveZeroSum (fun z => if 30610000000 < z.im ∧ σ < z.re then 1 / z.im ^ (m + 1) else 0) ≤
      zeroS4 m c1 c2 c3)
    (hS5 : positiveZeroSum (fun z => if 30610000000 < z.im ∧ σ < z.re then
      X ^ (-1 / (5.69693 * Real.log z.im)) / z.im ^ (m + 1) else 0) ≤
        zeroS5 X m c1 c2 c3 * X ^ (-1 / (5.69693 * Real.log 30610000000)))
    (s : Finset StripZero) :
    ∑ ρ ∈ s.filter (fun ρ => (30610000000 : ℝ) < |ρ.1.im| ∧ (σ < ρ.1.re ∨ ρ.1.re < 1 - σ)),
      zeroSummand m δ u X ρ ≤
        2 * (Real.exp u + 1) * higherFactor m δ / ((Real.exp u - 1) * δ ^ m) *
          zeroS5 X m c1 c2 c3 * X ^ (-1 / (5.69693 * Real.log 30610000000)) +
        2 * (Real.exp u + 1) * higherFactor m δ / ((Real.exp u - 1) * δ ^ m) *
          zeroS4 m c1 c2 c3 * X ^ (-1 + 1 / (5.69693 * Real.log 30610000000)) := by
  classical
  let H : ℝ := 30610000000
  let f (ρ : StripZero) := zeroSummand m δ u X ρ
  let B := X ^ (-1 + 1 / (5.69693 * Real.log H))
  let C := zeroS5 X m c1 c2 c3 * X ^ (-1 / (5.69693 * Real.log H))
  let K := higherFactor m δ * (Real.exp u + 1) / ((Real.exp u - 1) * δ ^ m)
  let g₀ (z : ℂ) : ℝ := if H < z.im ∧ σ < z.re then 1 / z.im ^ (m + 1) else 0
  let g₁ (z : ℂ) : ℝ := if H < z.im ∧ σ < z.re then
    X ^ (-1 / (5.69693 * Real.log z.im)) / z.im ^ (m + 1) else 0
  let n (ρ : StripZero) : ℝ := analyticOrderNatAt riemannZeta (ρ : ℂ)
  have hX0 : 0 ≤ X := zero_le_one.trans hX
  have hK : 0 ≤ K := by
    have hF := higherFactor_nonneg_S10 m hδ.le
    have he := sub_nonneg.mpr (Real.one_le_exp hu.le)
    dsimp [K]
    positivity
  have hB : 0 ≤ B := Real.rpow_nonneg hX0 _
  have hs₀ : Summable (fun ρ : StripZero => if 0 < ρ.1.im then n ρ * g₀ ρ else 0) := by
    refine Summable.of_nonneg_of_le ?_ ?_ (summable_high_ordinate_powers (by omega : 1 ≤ m) (by norm_num [H] : 1 ≤ H))
    · intro ρ
      dsimp [g₀, n]
      split_ifs <;> positivity
    · intro ρ
      dsimp [g₀, n]
      by_cases h : H < ρ.1.im
      · have hp : 0 < ρ.1.im := by linarith [show H = 30610000000 from rfl]
        by_cases hq : σ < ρ.1.re
        · simp [h, hp, hq, div_eq_mul_inv]
        · simp [h, hp, hq]; positivity
      · simp [h]
  have hs₁ : Summable (fun ρ : StripZero => if 0 < ρ.1.im then n ρ * g₁ ρ else 0) := by
    convert summable_zero_free_density_tail (m := m) (σ := σ) (by omega) (H := H)
      (by norm_num [H]) hX (show (0 : ℝ) < 5.69693 by norm_num) using 1
    ext ρ
    dsimp [g₁, n]
    by_cases h : H < ρ.1.im
    · have hp : 0 < ρ.1.im := by linarith [show H = 30610000000 from rfl]
      by_cases hq : σ < ρ.1.re <;> simp [h, hp, hq, div_eq_mul_inv, mul_assoc]
    · simp [h]
  have hPair (ρ : StripZero) (hγ : H < ρ.1.im) (hσρ : σ < ρ.1.re) :
      f ρ + f (criticalReflect ρ) ≤ K * (n ρ * g₁ ρ + B * (n ρ * g₀ ρ)) := by
    have hp : 0 < ρ.1.im := by linarith [show H = 30610000000 from rfl]
    have ha := zeroSummand_le_rpow_S10 m hδ hu hX0 ρ (by rwa [abs_of_pos hp])
    have hb := zeroSummand_le_rpow_S10 m hδ hu hX0 (criticalReflect ρ) (by rwa [criticalReflect_im, abs_of_pos hp])
    rw [abs_of_pos hp] at ha
    rw [criticalReflect_order, criticalReflect_im, criticalReflect_re, abs_of_pos hp,
      show 1 - ρ.1.re - 1 = -ρ.1.re by ring] at hb
    have hpow := outer_reflected_power_le hX hZF ρ hγ
    let M := n ρ / ρ.1.im ^ (m + 1)
    have hM : 0 ≤ M := by dsimp [M, n]; positivity
    change f ρ ≤ K * M * X ^ (ρ.1.re - 1) at ha
    change f (criticalReflect ρ) ≤ K * M * X ^ (-ρ.1.re) at hb
    calc
      _ ≤ K * M * (X ^ (ρ.1.re - 1) + X ^ (-ρ.1.re)) := by linarith only [ha, hb]
      _ ≤ K * M * (X ^ (-1 / (5.69693 * Real.log ρ.1.im)) + B) :=
        mul_le_mul_of_nonneg_left hpow (mul_nonneg hK hM)
      _ = _ := by simp [M, g₀, g₁, hγ, hσρ, div_eq_mul_inv]; ring
  have hPos (w : Finset StripZero)
      (hw : ∀ ρ ∈ w, 0 < ρ.1.im ∧ H < ρ.1.im ∧ (σ < ρ.1.re ∨ ρ.1.re < 1 - σ)) :
      ∑ ρ ∈ w, f ρ ≤ K * (C + B * zeroS4 m c1 c2 c3) := by
    let p (ρ : StripZero) := σ < ρ.1.re
    let v := w.filter p ∪ (w.filter (fun ρ => ¬ p ρ)).image criticalReflect
    have hv (ρ : StripZero) (hρ : ρ ∈ v) : H < ρ.1.im ∧ p ρ := by
      rcases Finset.mem_union.mp hρ with h | h
      · obtain ⟨hwmem, hr⟩ := Finset.mem_filter.mp h
        exact ⟨(hw ρ hwmem).2.1, hr⟩
      · obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp h
        obtain ⟨hwmem, hr⟩ := Finset.mem_filter.mp hz
        obtain ⟨_, hg, hside⟩ := hw z hwmem
        have hzn := hside.resolve_left hr
        dsimp [p]
        rw [criticalReflect_im, criticalReflect_re]
        exact ⟨hg, by linarith⟩
    have hvp (ρ : StripZero) (hρ : ρ ∈ v) : 0 < ρ.1.im := by
      linarith only [(hv ρ hρ).1, show H = 30610000000 from rfl]
    have h0 := (sum_le_positiveZeroSum g₀ v hvp (fun ρ hp => by dsimp [g₀]; split_ifs <;> positivity) hs₀).trans hS4
    have h1 := (sum_le_positiveZeroSum g₁ v hvp (fun ρ hp => by dsimp [g₁]; split_ifs <;> positivity) hs₁).trans hS5
    calc
      _ ≤ ∑ ρ ∈ v, (f ρ + f (criticalReflect ρ)) :=
        sum_le_reflection_pair f (zeroSummand_nonneg m δ u hX0) criticalReflect_involutive w p
      _ ≤ ∑ ρ ∈ v, K * (n ρ * g₁ ρ + B * (n ρ * g₀ ρ)) :=
        Finset.sum_le_sum fun ρ hρ => hPair ρ (hv ρ hρ).1 (hv ρ hρ).2
      _ ≤ _ := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left (add_le_add h1 (mul_le_mul_of_nonneg_left h0 hB)) hK
  have h := sum_abs_height_re_le hδ.le (fun z => H < z)
    (fun b => σ < b ∨ b < 1 - σ) s hPos
  convert h using 1
  simp only [K, B, C, H, div_eq_mul_inv]
  ring

/-- P0059 page 5 display 2.26 and page 8 displays 2.52 to 2.55.
The reciprocal-ordinate estimate on the critical line gives the first-derivative choice. -/
private theorem finite_first_derivative_le {m : ℕ} {δ u X V C : ℝ} (hm : 0 < m)
    (hδ : 0 < δ) (hu : 0 < u) (hX : 0 ≤ X) (hRH : VerifiedHeight V)
    (p : ℝ → Prop) [DecidablePred p] (hV : ∀ t, p t → t ≤ V)
    (hM : ∀ w : Finset StripZero, (∀ ρ ∈ w, 0 < ρ.1.im ∧ p ρ.1.im) →
      ∑ ρ ∈ w, (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℝ) / ρ.1.im ≤ C)
    (s : Finset StripZero) :
    ∑ ρ ∈ s.filter (fun ρ => p |ρ.1.im|), zeroSummand m δ u X ρ ≤
      (4 * firstFactor m δ / ((Real.exp (u / 2) + 1) * δ) * C) * X ^ (-(1 / 2) : ℝ) := by
  let c := 2 * firstFactor m δ / ((Real.exp (u / 2) + 1) * δ) * X ^ (-(1 / 2) : ℝ)
  have hF : 0 ≤ firstFactor m δ := by
    unfold firstFactor
    exact div_nonneg ((by norm_num : (0 : ℝ) ≤ 2).trans (first_factor_numerator_bounds hm hδ.le).1)
      (weight_mass_pos m).le
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have he : 0 < Real.exp (u / 2) - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr (by positivity))
  have hprod : Real.exp u - 1 = (Real.exp (u / 2) - 1) * (Real.exp (u / 2) + 1) := by
    have hs : Real.exp u = Real.exp (u / 2) * Real.exp (u / 2) := by
      rw [← Real.exp_add, show u / 2 + u / 2 = u by ring]
    nlinarith only [hs]
  have hPos (w : Finset StripZero) (hw : ∀ ρ ∈ w, 0 < ρ.1.im ∧ p ρ.1.im) :
      ∑ ρ ∈ w, zeroSummand m δ u X ρ ≤ c * C := by
    calc
      _ ≤ ∑ ρ ∈ w, c * ((analyticOrderNatAt riemannZeta (ρ : ℂ) : ℝ) / ρ.1.im) := by
        apply Finset.sum_le_sum
        intro ρ hρ
        obtain ⟨hg, hp⟩ := hw ρ hρ
        have hre := hRH ρ ρ.2.1 ρ.2.2.1.le ρ.2.2.2.le hg.le (hV _ hp)
        have hG := smoothingG_norm_first hm hδ hu ρ.2.2.1 ρ.2.2.2.le hg
        rw [hre, show u * (1 / 2) = u / 2 by ring, hprod] at hG
        have hG' : ‖smoothingG m δ u ρ‖ ≤
            2 * firstFactor m δ / ((Real.exp (u / 2) + 1) * δ) / ρ.1.im := by
          refine hG.trans_eq ?_
          field_simp [he.ne', hδ.ne', hg.ne', show Real.exp (u / 2) + 1 ≠ 0 by positivity]
        unfold zeroSummand
        rw [hre, show (1 / 2 - 1 : ℝ) = -(1 / 2) by norm_num]
        calc
          _ ≤ (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℝ) * _ * X ^ (-(1 / 2) : ℝ) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hG' (Nat.cast_nonneg _)) (Real.rpow_nonneg hX _)
          _ = _ := by dsimp [c]; simp only [div_eq_mul_inv]; ring
      _ ≤ _ := by
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left (hM w hw) hc
  have h := sum_abs_ordinate_le p s _ (zeroSummand_conj hδ.le) hPos
  convert h using 1
  dsimp [c]
  ring

/-- P0059 page 8 displays 2.51 to 2.53. The first band can use the smaller
of its count and reciprocal-ordinate bounds. CONDITIONAL ON the verified height and low zero data. -/
theorem first_band_min_le {m : ℕ} {δ u X : ℝ} (hm : 0 < m) (hδ : 0 < δ) (hu : 0 < u)
    (hX : 0 ≤ X) (hRH : VerifiedHeight 1132491) (hLow : LowZeroData 1132491 2001052 11.637732363)
    (s : Finset StripZero) :
    ∑ ρ ∈ s.filter (fun ρ => |ρ.1.im| ≤ 1132491), zeroSummand m δ u X ρ ≤
      min (4 * firstFactor m δ / ((Real.exp (u / 2) + 1) * δ) * 11.637732363)
        (4 * (1 + δ / 2) / (Real.exp (u / 2) + 1) * 2001052) * X ^ (-(1 / 2) : ℝ) := by
  classical
  have hN : inclusiveCount 1132491 ≤ 2001052 := by
    refine le_trans (le_of_eq ?_) hLow.1
    unfold inclusiveCount positiveZeroSum
    apply tsum_congr
    intro ρ
    by_cases hp : 0 < ρ.1.im
    · by_cases hhi : ρ.1.im ≤ 1132491
      · have hre := hRH ρ ρ.2.1 ρ.2.2.1.le ρ.2.2.2.le hp.le hhi
        simp [hp, hre, hhi]
      · simp [hp, hhi]
    · simp [hp]
  have h0 := low_height_smoothing_sum_le (m := m) hδ.le hu hX hRH hN s
  have hM (w : Finset StripZero) (hw : ∀ ρ ∈ w, 0 < ρ.1.im ∧ ρ.1.im ≤ 1132491) :
      ∑ ρ ∈ w, (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℝ) / ρ.1.im ≤ 11.637732363 := by
    let g (z : ℂ) : ℝ := if z.re = 1 / 2 ∧ z.im ≤ 1132491 then 1 / z.im else 0
    have hs := summable_bounded_positive_zero_family 1132491 g (by
      intro ρ hρ; simp [g, hρ.not_ge])
    have h := sum_le_positiveZeroSum g w (fun ρ hρ => (hw ρ hρ).1)
      (fun ρ hp => by dsimp [g]; split_ifs <;> positivity) hs
    refine le_trans ?_ (h.trans hLow.2.2)
    apply le_of_eq
    apply Finset.sum_congr rfl
    intro ρ hρ
    obtain ⟨hp, hhi⟩ := hw ρ hρ
    have hre := hRH ρ ρ.2.1 ρ.2.2.1.le ρ.2.2.2.le hp.le hhi
    simp [g, hre, hhi, div_eq_mul_inv]
  have h1 := finite_first_derivative_le hm hδ hu hX hRH (fun t => t ≤ 1132491) (fun _ ht => ht) hM s
  rw [min_mul_of_nonneg _ _ (Real.rpow_nonneg hX _)]
  exact le_min h1 h0

/-- P0059 page 8 displays 2.54 to 2.56. The second band can use the smaller
of the reciprocal-ordinate bound and the Rosser upper count. CONDITIONAL ON the stated zero inputs. -/
theorem second_band_min_le {m : ℕ} {δ u X T : ℝ} (hm : 0 < m) (hδ : 0 < δ) (hu : 0 < u)
    (hX : 0 ≤ X) (hT : 1132491 ≤ T) (hRH : VerifiedHeight T)
    (hLow : LowZeroData 1132491 2001052 11.637732363) (hCount : RosserCountBound)
    (hS1 : positiveZeroSum (fun z => if 1132491 < z.im ∧ z.im ≤ T then 1 / z.im else 0) ≤ zeroS1 T)
    (s : Finset StripZero) :
    ∑ ρ ∈ s.filter (fun ρ => (1132491 : ℝ) < |ρ.1.im| ∧ |ρ.1.im| ≤ T), zeroSummand m δ u X ρ ≤
      min (4 * firstFactor m δ / ((Real.exp (u / 2) + 1) * δ) * zeroS1 T)
        (4 * (1 + δ / 2) / (Real.exp (u / 2) + 1) * (countMain T + countRemainder T - 2001052)) *
          X ^ (-(1 / 2) : ℝ) := by
  classical
  have hN : inclusiveCount T - inclusiveCount 1132491 ≤ countMain T + countRemainder T - 2001052 := by
    have hupp := (abs_le.mp (inclusive_rosser_bound hCount (by linarith : 2 ≤ T))).2
    have hlow := zeroCount_le_inclusive 1132491
    rw [hLow.2.1] at hlow
    linarith only [hupp, hlow]
  have hc : 0 ≤ 4 * (1 + δ / 2) / (Real.exp (u / 2) + 1) := by positivity
  have h0 := (middle_height_smoothing_sum_le (m := m) hδ.le hu hX hT hRH s).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hN hc) (Real.rpow_nonneg hX _))
  have hM (w : Finset StripZero) (hw : ∀ ρ ∈ w, 0 < ρ.1.im ∧ 1132491 < ρ.1.im ∧ ρ.1.im ≤ T) :
      ∑ ρ ∈ w, (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℝ) / ρ.1.im ≤ zeroS1 T := by
    let g (z : ℂ) : ℝ := if 1132491 < z.im ∧ z.im ≤ T then 1 / z.im else 0
    have hs := summable_bounded_positive_zero_family T g (by
      intro ρ hρ; simp [g, hρ.not_ge])
    have h := sum_le_positiveZeroSum g w (fun ρ hρ => (hw ρ hρ).1)
      (fun ρ hp => by dsimp [g]; split_ifs <;> positivity) hs
    refine le_trans ?_ (h.trans hS1)
    apply le_of_eq
    apply Finset.sum_congr rfl
    intro ρ hρ
    simp [g, (hw ρ hρ).2, div_eq_mul_inv]
  have h1 := finite_first_derivative_le hm hδ hu hX hRH (fun t => 1132491 < t ∧ t ≤ T) (fun _ ht => ht.2) hM s
  rw [min_mul_of_nonneg _ _ (Real.rpow_nonneg hX _)]
  exact le_min h1 h0

set_option linter.unusedVariables false in
/-- P0059 pages 8 and 9 Lemma 2.6. The five finite band estimates give the
six-term envelope. CONDITIONAL ON the named zero inputs and Lemma 2.5 bounds. -/
theorem lemma2_6_positive_certified {m : ℕ} {δ u X T1 σ c1 c2 c3 : ℝ}
    (hm : 2 ≤ m) (hδ : 0 < δ) (hδ1 : δ ≤ 0.0001) (hu : 0 < u) (hu1 : u ≤ 0.0001)
    (hδu : δ = m * u) (hX : 10 < X) (hT0 : 1132491 ≤ T1) (hTH : T1 ≤ 30610000000)
    (hσ : 3 / 5 < σ) (hσ1 : σ < 1)
    (hRH : VerifiedHeight 30610000000) (hLow : LowZeroData 1132491 2001052 11.637732363)
    (hZF : ZeroFreeRegion 5.69693) (hCount : RosserCountBound)
    (hDensity : DensityBound σ c1 c2 c3) (hc1 : 0 ≤ c1) (hc2 : 0 ≤ c2)
    (hlog : Real.log X < 5.69693 * m * (Real.log 30610000000) ^ 2)
    (hS : Lemma25Bounds m T1 X σ c1 c2 c3) :
    zeroError m δ u X ≤ rosserZeroEnvelope m δ u X T1 σ c1 c2 c3 := by
  classical
  let f := zeroSummand m δ u X
  let y (ρ : StripZero) := |ρ.1.im|
  let p₀ (ρ : StripZero) := y ρ ≤ 1132491
  let p₁ (ρ : StripZero) := 1132491 < y ρ ∧ y ρ ≤ T1
  let p₂ (ρ : StripZero) := T1 < y ρ ∧ y ρ ≤ 30610000000
  let p₃ (ρ : StripZero) := 30610000000 < y ρ ∧ 1 - σ ≤ ρ.1.re ∧ ρ.1.re ≤ σ
  let p₄ (ρ : StripZero) := 30610000000 < y ρ ∧ (σ < ρ.1.re ∨ ρ.1.re < 1 - σ)
  have hX0 : 0 ≤ X := by linarith
  have hX1 : 1 ≤ X := by linarith
  have hm0 : 0 < m := by omega
  have hRH₀ : VerifiedHeight 1132491 :=
    fun z hz h0 h1 hi h => hRH z hz h0 h1 hi (h.trans (by norm_num))
  have hRH₁ : VerifiedHeight T1 :=
    fun z hz h0 h1 hi h => hRH z hz h0 h1 hi (h.trans hTH)
  have hs (s : Finset StripZero) : ∑ ρ ∈ s, f ρ ≤ rosserZeroEnvelope m δ u X T1 σ c1 c2 c3 := by
    have h0 := first_band_min_le hm0 hδ hu hX0 hRH₀ hLow s
    have h1 := second_band_min_le hm0 hδ hu hX0 hT0 hRH₁ hLow hCount hS.1 s
    have h2 := sigma2_smoothing_sum_le_certified_count hm hδ hu hX0 hT0 hTH hRH hCount s
    have h3 := central_high_sum_le (σ := σ) hm hδ hu hX1 hCount s
    have h4 := outer_high_sum_le hm hδ hu hX1 hZF hS.2.2.2.1 hS.2.2.2.2 s
    have hsplit : ∑ ρ ∈ s, f ρ = (∑ ρ ∈ s.filter p₀, f ρ) + (∑ ρ ∈ s.filter p₁, f ρ) +
        (∑ ρ ∈ s.filter p₂, f ρ) + (∑ ρ ∈ s.filter p₃, f ρ) + ∑ ρ ∈ s.filter p₄, f ρ := by
      simp only [Finset.sum_filter, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro ρ _
      rcases le_or_gt (y ρ) 1132491 with h | h
      · simp only [p₀, p₁, p₂, p₃, p₄, h, ite_true, not_lt.mpr h, false_and,
          not_lt.mpr (h.trans hT0), not_lt.mpr (h.trans (by norm_num : (1132491 : ℝ) ≤ 30610000000)),
          ite_false, add_zero]
      rcases le_or_gt (y ρ) T1 with h' | h'
      · simp only [p₀, p₁, p₂, p₃, p₄, h.not_ge, ite_false, h, h', true_and, ite_true,
          not_lt.mpr h', not_lt.mpr (h'.trans hTH), false_and, zero_add, add_zero]
      rcases le_or_gt (y ρ) 30610000000 with h'' | h''
      · simp only [p₀, p₁, p₂, p₃, p₄, h.not_ge, ite_false, h, h'.not_ge, and_false, h', h'',
          true_and, ite_true, not_lt.mpr h'', false_and, zero_add, add_zero]
      by_cases hc : 1 - σ ≤ ρ.1.re ∧ ρ.1.re ≤ σ
      · have he : ¬ (σ < ρ.1.re ∨ ρ.1.re < 1 - σ) := not_or.mpr ⟨hc.2.not_gt, hc.1.not_gt⟩
        simp only [p₀, p₁, p₂, p₃, p₄, h.not_ge, ite_false, h, h'.not_ge, and_false, h', h''.not_ge,
          h'', true_and, hc, he, zero_add, add_zero, ite_true]
      · have he : σ < ρ.1.re ∨ ρ.1.re < 1 - σ := by
          rw [not_and_or] at hc
          exact hc.symm.imp lt_of_not_ge lt_of_not_ge
        simp only [p₀, p₁, p₂, p₃, p₄, h.not_ge, ite_false, h, h'.not_ge, and_false, h', h''.not_ge,
          h'', true_and, hc, he, zero_add, add_zero, ite_true]
    rw [hsplit]
    have hent := add_le_add (add_le_add (add_le_add (add_le_add h0 h1) h2) h3) h4
    convert hent using 1
    unfold rosserZeroEnvelope
    ring
  have hnonneg : 0 ≤ rosserZeroEnvelope m δ u X T1 σ c1 c2 c3 := by simpa using hs ∅
  exact tsum_le_of_sum_le' hnonneg hs

end LeanLab.KadiriLumley2014.Task807
