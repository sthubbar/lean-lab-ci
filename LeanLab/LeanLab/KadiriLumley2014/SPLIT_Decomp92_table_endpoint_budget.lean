/-
P0059 arXiv 1407.7902v1, pages 7 to 9, displays 2.47 and 2.59 to 2.64.
Reflection of zeros in the original height argument. AI wrote this Lean code.
Binary Goldbach is open.
-/
import LeanLab.KadiriLumley2014.EndpointPhase772
import LeanLab.KadiriLumley2014.ZeroTail259

namespace LeanLab.KadiriLumley2014.Task796

open Real Set MeasureTheory Finset Task64 Task92 Task259 Task399
open LeanLab.PNTPort.ZetaZeros (ord_one_sub zeta_one_sub_eq_zero)

/-- The open critical-strip zero index of display 2.19 on page 4. -/
private abbrev StripZero : Type := {z : ℂ // riemannZeta z = 0 ∧ 0 < z.re ∧ z.re < 1}

/-- LEAF. Page 8 before display 2.50 and page 9 before display 2.61.
The pair of real powers is bounded by the pair at the edges of the strip.
Class EASY. -/
theorem reflected_power_le {X b a : ℝ} (hX : 1 ≤ X) (ha : a ≤ b) (hb : b ≤ 1 - a) :
    X ^ (b - 1) + X ^ (-b) ≤ X ^ (-a) + X ^ (a - 1) := by
  have hx : 0 < X := zero_lt_one.trans_le hX
  have h₁ := Real.rpow_le_rpow_of_exponent_le hX (show b - 1 ≤ -a by linarith)
  have h₂ := Real.rpow_le_rpow_of_exponent_le hX (show -b ≤ -a by linarith)
  have hprod := mul_nonneg (sub_nonneg.mpr h₁) (sub_nonneg.mpr h₂)
  have heq : X ^ (b - 1) * X ^ (-b) = X ^ (-a) * X ^ (a - 1) := by
    rw [← Real.rpow_add hx, ← Real.rpow_add hx]
    congr 1
    ring
  have hcancel : X ^ (-a) * (X ^ (b - 1) + X ^ (-b)) ≤
      X ^ (-a) * (X ^ (-a) + X ^ (a - 1)) := by
    nlinarith only [hprod, heq]
  exact le_of_mul_le_mul_left hcancel (Real.rpow_pos_of_pos hx _)

/-- LEAF. Page 7 display 2.47. The positive ordinate power sum also bounds
finite sums over selected zeros. CONDITIONAL ON the Rosser count. Class MEDIUM. -/
theorem finite_positive_power_le {m : ℕ} (hm : 2 ≤ m) (hCount : RosserCountBound)
    (s : Finset StripZero) (h : ∀ ρ ∈ s, (30610000000 : ℝ) < ρ.1.im) :
    ∑ ρ ∈ s, (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℝ) / ρ.1.im ^ (m + 1) ≤ zeroS3 m := by
  let f (ρ : StripZero) : ℝ := if (30610000000 : ℝ) < ρ.1.im then
    (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℝ) / ρ.1.im ^ (m + 1) else 0
  have hs : Summable f := summable_high_ordinate_powers (by omega : 1 ≤ m) (by norm_num)
  have hnn : ∀ ρ, 0 ≤ f ρ := by
    intro ρ
    unfold f
    split_ifs with ht
    · have : 0 < ρ.1.im := by linarith
      positivity
    · exact le_rfl
  have ht : ∑' ρ : StripZero, f ρ = positiveZeroSum
      (fun z => if (30610000000 : ℝ) < z.im then 1 / z.im ^ (m + 1) else 0) := by
    unfold positiveZeroSum
    apply tsum_congr
    intro ρ
    by_cases hρ : (30610000000 : ℝ) < ρ.1.im
    · have hp : 0 < ρ.1.im := by linarith
      simp [f, hρ, hp, div_eq_mul_inv]
    · simp [f, hρ]
  calc
    _ = ∑ ρ ∈ s, f ρ := Finset.sum_congr rfl (fun ρ hρ => by simp [f, h ρ hρ])
    _ ≤ ∑' ρ : StripZero, f ρ := hs.sum_le_tsum s (fun ρ _ => hnn ρ)
    _ ≤ _ := ht.le.trans (power_tail hm hCount)

/-- LEAF. Page 8 before display 2.50. Pair the strip zeros under the
functional equation in any band specified by the absolute ordinate.
Class MEDIUM. -/
theorem finite_reflected_smoothing_le {m : ℕ} {δ u X C R : ℝ}
    (hδ : 0 < δ) (hu : 0 < u) (hX : 1 ≤ X)
    (p : ℝ → Prop) [DecidablePred p]
    (hp : ∀ t, p t → 0 < t) (hR0 : 0 ≤ R)
    (hR : ∀ ρ : StripZero, p |ρ.1.im| → X ^ (ρ.1.re - 1) + X ^ (-ρ.1.re) ≤ R)
    (hC : ∀ s : Finset StripZero,
      (∀ ρ ∈ s, 0 < ρ.1.im ∧ p ρ.1.im) →
      ∑ ρ ∈ s, (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℝ) / ρ.1.im ^ (m + 1) ≤ C)
    (s : Finset StripZero) :
    ∑ ρ ∈ s.filter (fun ρ => p |ρ.1.im|), zeroSummand m δ u X ρ ≤
      higherFactor m δ * (Real.exp u + 1) / ((Real.exp u - 1) * δ ^ m) * (C * R) := by
  classical
  let reflect (ρ : StripZero) : StripZero := ⟨1 - ρ.1, zeta_one_sub_eq_zero ρ.2.2.1 ρ.2.2.2 ρ.2.1,
    by simpa using sub_pos.mpr ρ.2.2.2, by simpa using ρ.2.2.1⟩
  have hinv : Function.Involutive reflect := by
    intro ρ
    apply Subtype.ext
    change 1 - (1 - ρ.1) = ρ.1
    ring
  have him (ρ : StripZero) : |(reflect ρ).1.im| = |ρ.1.im| := by simp [reflect]
  let f (ρ : StripZero) : ℝ := zeroSummand m δ u X ρ
  let M (ρ : StripZero) : ℝ := (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℝ) / |ρ.1.im| ^ (m + 1)
  let K := higherFactor m δ * (Real.exp u + 1) / ((Real.exp u - 1) * δ ^ m)
  have hX0 : 0 ≤ X := zero_le_one.trans hX
  have hK : 0 ≤ K := by
    have := higherFactor_nonneg_S10 m hδ.le
    have := sub_nonneg.mpr (Real.one_le_exp hu.le)
    dsimp [K]
    positivity
  let t := s.filter (fun ρ => p |ρ.1.im|)
  let v := t ∪ t.image reflect
  have hv (ρ : StripZero) (hρ : ρ ∈ v) : p |ρ.1.im| := by
    rcases Finset.mem_union.mp hρ with hρ | hρ
    · exact (Finset.mem_filter.mp hρ).2
    · obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hρ
      rw [him]
      exact (Finset.mem_filter.mp hz).2
  have hmap : v.image reflect = v := by
    dsimp [v]
    have hId : reflect ∘ reflect = id := funext hinv
    rw [Finset.image_union, Finset.image_image, hId, Finset.image_id, Finset.union_comm]
  have hsum : ∑ ρ ∈ v, f (reflect ρ) = ∑ ρ ∈ v, f ρ := by
    rw [← Finset.sum_image hinv.injective.injOn, hmap]
  have hpair (ρ : StripZero) (hρ : ρ ∈ v) : f ρ + f (reflect ρ) ≤ K * R * M ρ := by
    have hγ := hp _ (hv ρ hρ)
    have hγ' : 0 < |(reflect ρ).1.im| := by rwa [him]
    have h₁ := zeroSummand_le_rpow_S10 m hδ hu hX0 ρ hγ
    have h₂ := zeroSummand_le_rpow_S10 m hδ hu hX0 (reflect ρ) hγ'
    have he : (reflect ρ).1.re - 1 = -ρ.1.re := by simp [reflect]
    have hM : M (reflect ρ) = M ρ := by
      dsimp [M]
      rw [him]
      rw [show (reflect ρ : ℂ) = 1 - ρ.1 from rfl, ord_one_sub ρ.2.2.1 ρ.2.2.2]
    change f ρ ≤ K * M ρ * X ^ (ρ.1.re - 1) at h₁
    change f (reflect ρ) ≤ K * M (reflect ρ) * X ^ ((reflect ρ).1.re - 1) at h₂
    rw [he, hM] at h₂
    calc
      _ ≤ K * M ρ * (X ^ (ρ.1.re - 1) + X ^ (-ρ.1.re)) := by nlinarith only [h₁, h₂]
      _ ≤ _ := by
        simpa only [mul_right_comm K (M ρ) R] using
          mul_le_mul_of_nonneg_left (hR ρ (hv ρ hρ)) (mul_nonneg hK (show 0 ≤ M ρ by positivity))
  have hvM : ∑ ρ ∈ v, M ρ ≤ 2 * C := by
    have hconj (ρ : StripZero) : M (stripZeroConjS1k ρ) = M ρ := by
      have hn : (ρ : ℂ) ≠ 1 := fun he => (ne_of_lt ρ.2.2.2) (by rw [he]; simp)
      simp only [M, stripZeroConjS1k, Complex.conj_im, abs_neg]
      rw [analyticOrderNatAt_zeta_conj_S1k hn]
    have h := sum_abs_ordinate_le p v M hconj (fun w hw => by
      calc
        _ = ∑ ρ ∈ w, (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℝ) / ρ.1.im ^ (m + 1) :=
          Finset.sum_congr rfl (fun ρ hρ => by simp [M, abs_of_pos (hw ρ hρ).1])
        _ ≤ C := hC w hw)
    rwa [Finset.filter_true_of_mem hv] at h
  have hdom : ∑ ρ ∈ t, f ρ ≤ ∑ ρ ∈ v, f ρ :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_union_left) (fun ρ _ _ =>
      zeroSummand_nonneg m δ u hX0 ρ)
  have htotal := Finset.sum_le_sum (fun ρ hρ => hpair ρ hρ)
  rw [Finset.sum_add_distrib, hsum, ← Finset.mul_sum] at htotal
  have hfinal := htotal.trans (mul_le_mul_of_nonneg_left hvM (mul_nonneg hK hR0))
  change ∑ ρ ∈ t, f ρ ≤ K * (C * R)
  nlinarith only [hdom, hfinal]

/-- LEAF. Page 9 before display 2.61. Up to three times the original verified
height, the zero-free region places both real parts in the strip with margin
one divided by 144. CONDITIONAL ON Kadiri's zero-free region. Class MEDIUM. -/
theorem original_height_reflected_strip (hregion : ZeroFreeRegion 5.69693)
    (ρ : StripZero) (hlo : (30610000000 : ℝ) < |ρ.1.im|)
    (hhi : |ρ.1.im| ≤ 91830000000) :
    (1 / 144 : ℝ) ≤ ρ.1.re ∧ ρ.1.re ≤ 1 - 1 / 144 := by
  have hlog : Real.log (91830000000 : ℝ) ≤ 25.25 := by
    rw [Real.log_le_iff_le_exp (by norm_num), show (25.25 : ℝ) = (25 : ℕ) + 1 / 4 by norm_num,
      Real.exp_add, ← Real.exp_one_pow]
    have he := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2.7182818283) Real.exp_one_gt_d9.le 25
    have hf := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4) 5
    exact (by norm_num [Finset.sum_range_succ, Nat.factorial] : (91830000000 : ℝ) ≤
      (2.7182818283 : ℝ) ^ 25 * (∑ j ∈ Finset.range 5, (1 / 4 : ℝ) ^ j / (j.factorial : ℝ))).trans
      (mul_le_mul he hf (by norm_num [Finset.sum_range_succ, Nat.factorial]) (by positivity))
  have hpos : 0 < Real.log |ρ.1.im| := Real.log_pos (by linarith)
  have hden : 0 < 5.69693 * Real.log |ρ.1.im| := by positivity
  have hden' : 5.69693 * Real.log |ρ.1.im| ≤ 144 := by
    have hl := (Real.log_le_log (by positivity : 0 < |ρ.1.im|) hhi).trans hlog
    linarith
  have hs : (1 / 144 : ℝ) ≤ 1 / (5.69693 * Real.log |ρ.1.im|) :=
    one_div_le_one_div_of_le hden hden'
  have h₂ : 2 ≤ |ρ.1.im| := by linarith
  have hu : ρ.1.re < 1 - 1 / (5.69693 * Real.log |ρ.1.im|) :=
    lt_of_not_ge (fun hf => hregion ρ.1 h₂ hf ρ.2.1)
  have hmirror := zeta_one_sub_eq_zero ρ.2.2.1 ρ.2.2.2 ρ.2.1
  have hv : (1 - ρ.1).re < 1 - 1 / (5.69693 * Real.log |ρ.1.im|) := by
    apply lt_of_not_ge
    intro hf
    exact hregion (1 - ρ.1) (by simpa using h₂) (by simpa using hf) hmirror
  simp only [Complex.sub_re, Complex.one_re] at hv
  constructor <;> linarith

/-- LEAF. Page 7 display 2.47. The degree-two reciprocal sum bounds the
far tail after any higher cutoff. CONDITIONAL ON the Rosser count. Class MEDIUM. -/
private theorem far_power_sum_le_of_cutoff {m : ℕ} (hm : 2 ≤ m) {V : ℝ}
    (hV : 30610000000 ≤ V) (hCount : RosserCountBound)
    (s : Finset StripZero) (h : ∀ ρ ∈ s, V < ρ.1.im) :
    ∑ ρ ∈ s, (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℝ) / ρ.1.im ^ (m + 1) ≤
      zeroS3 2 / V ^ (m - 2) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
  rw [Nat.add_sub_cancel_left]
  have hsum := finite_positive_power_le (m := 2) (by decide) hCount s
    (fun ρ hρ => by linarith [h ρ hρ])
  have hV0 : 0 ≤ V := by linarith
  calc
    _ ≤ ∑ ρ ∈ s, ((analyticOrderNatAt riemannZeta (ρ : ℂ) : ℝ) / ρ.1.im ^ 3) /
        V ^ k := by
      apply Finset.sum_le_sum
      intro ρ hρ
      have hp : 0 < ρ.1.im := by linarith [h ρ hρ]
      rw [show 2 + k + 1 = 3 + k by omega, pow_add, ← div_div]
      exact div_le_div_of_nonneg_left (by positivity) (by positivity)
        (pow_le_pow_left₀ hV0 (h ρ hρ).le _)
    _ = (∑ ρ ∈ s, (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℝ) / ρ.1.im ^ 3) /
        V ^ k := by simp only [div_eq_mul_inv, Finset.sum_mul]
    _ ≤ _ := div_le_div_of_nonneg_right hsum (by positivity)

/-- LEAF. Page 7 display 2.47. Above three times the verified height,
use degree two for the sum and the remaining reciprocal powers for decay.
CONDITIONAL ON the Rosser count. Class MEDIUM. -/
theorem far_power_sum_le {m : ℕ} (hm : 2 ≤ m) (hCount : RosserCountBound)
    (s : Finset StripZero) (h : ∀ ρ ∈ s, (91830000000 : ℝ) < ρ.1.im) :
    ∑ ρ ∈ s, (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℝ) / ρ.1.im ^ (m + 1) ≤
      zeroS3 2 / (91830000000 : ℝ) ^ (m - 2) :=
  far_power_sum_le_of_cutoff hm (by norm_num) hCount s h

/-- LEAF. Pages 7 to 9, displays 2.47 and 2.59 to 2.64. A bound for
the reflected powers on the first band controls the full tail together
with the far reciprocal sum. CONDITIONAL ON Rosser's count. Class MEDIUM. -/
private theorem smoothing_tail_le_of_band {m : ℕ} (hm : 2 ≤ m) {δ u X V R : ℝ}
    (hδ : 0 < δ) (hu : 0 < u) (hX : 1 ≤ X) (hV : 30610000000 ≤ V) (hR0 : 0 ≤ R)
    (hNear : ∀ ρ : StripZero, (30610000000 : ℝ) < |ρ.1.im| → |ρ.1.im| ≤ V →
      X ^ (ρ.1.re - 1) + X ^ (-ρ.1.re) ≤ R)
    (hCount : RosserCountBound) (s : Finset StripZero) :
    ∑ ρ ∈ s.filter (fun ρ => ¬ |ρ.1.im| ≤ (30610000000 : ℝ)), zeroSummand m δ u X ρ ≤
      higherFactor m δ * (Real.exp u + 1) / ((Real.exp u - 1) * δ ^ m) *
        (zeroS3 m * R +
          zeroS3 2 / V ^ (m - 2) * (1 + X⁻¹)) := by
  classical
  let p (t : ℝ) := (30610000000 : ℝ) < t ∧ t ≤ V
  let q (t : ℝ) := V < t
  have hp := finite_reflected_smoothing_le (m := m) hδ hu hX p
    (fun t ht => by have := ht.1; linarith) hR0 (fun ρ hρ => hNear ρ hρ.1 hρ.2)
    (fun t ht => finite_positive_power_le hm hCount t (fun ρ hρ => (ht ρ hρ).2.1)) s
  have hq := finite_reflected_smoothing_le (m := m) hδ hu hX q
    (fun t ht => by dsimp [q] at ht; linarith) (show 0 ≤ 1 + X⁻¹ by positivity)
    (fun ρ _ => by
      simpa [Real.rpow_neg_one] using reflected_power_le hX ρ.2.2.1.le (by simpa using ρ.2.2.2.le))
    (fun t ht => far_power_sum_le_of_cutoff hm hV hCount t (fun ρ hρ => (ht ρ hρ).2)) s
  have hsplit : ∑ ρ ∈ s.filter (fun ρ => ¬ |ρ.1.im| ≤ (30610000000 : ℝ)), zeroSummand m δ u X ρ =
      (∑ ρ ∈ s.filter (fun ρ => p |ρ.1.im|), zeroSummand m δ u X ρ) +
        ∑ ρ ∈ s.filter (fun ρ => q |ρ.1.im|), zeroSummand m δ u X ρ := by
    simp only [Finset.sum_filter, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro ρ _
    by_cases h₁ : (30610000000 : ℝ) < |ρ.1.im|
    · by_cases h₂ : |ρ.1.im| ≤ V <;> simp [p, q, h₁, h₂, not_lt.mpr]
    · have h₂ : |ρ.1.im| ≤ V := by linarith
      simp [p, q, h₁, h₂, not_lt.mpr]
  rw [hsplit, mul_add]
  exact add_le_add hp hq

/-- LEAF. Pages 7 to 9, displays 2.47 and 2.59 to 2.64. The upper tail of the
actual smoothing sum from a strip bound in the first band and the full strip
in the second. CONDITIONAL ON the Rosser count. Class MEDIUM. -/
private theorem smoothing_tail_le_of_reflected_strip {m : ℕ} (hm : 2 ≤ m) {δ u X : ℝ}
    (hδ : 0 < δ) (hu : 0 < u) (hX : 1 ≤ X)
    (hStrip : ∀ ρ : StripZero, (30610000000 : ℝ) < |ρ.1.im| → |ρ.1.im| ≤ 91830000000 →
      (1 / 144 : ℝ) ≤ ρ.1.re ∧ ρ.1.re ≤ 1 - 1 / 144)
    (hCount : RosserCountBound) (s : Finset StripZero) :
    ∑ ρ ∈ s.filter (fun ρ => ¬ |ρ.1.im| ≤ (30610000000 : ℝ)), zeroSummand m δ u X ρ ≤
      higherFactor m δ * (Real.exp u + 1) / ((Real.exp u - 1) * δ ^ m) *
        (zeroS3 m * (X ^ (-(1 / 144) : ℝ) + X ^ ((1 / 144 : ℝ) - 1)) +
          zeroS3 2 / (91830000000 : ℝ) ^ (m - 2) * (1 + X⁻¹)) :=
  smoothing_tail_le_of_band hm hδ hu hX (by norm_num)
    (by positivity) (fun ρ hLo hHi =>
      let ⟨h1, h2⟩ := hStrip ρ hLo hHi
      reflected_power_le hX h1 h2) hCount s

/-- LEAF. Pages 7 to 9, displays 2.47 and 2.59 to 2.64. The upper tail of the
actual smoothing sum using the original height and no zero-density premise.
CONDITIONAL ON the explicit zero-free region and Rosser count. Class MEDIUM. -/
theorem original_height_smoothing_tail_le {m : ℕ} (hm : 2 ≤ m) {δ u X : ℝ}
    (hδ : 0 < δ) (hu : 0 < u) (hX : 1 ≤ X)
    (hregion : ZeroFreeRegion 5.69693) (hCount : RosserCountBound) (s : Finset StripZero) :
    ∑ ρ ∈ s.filter (fun ρ => ¬ |ρ.1.im| ≤ (30610000000 : ℝ)), zeroSummand m δ u X ρ ≤
      higherFactor m δ * (Real.exp u + 1) / ((Real.exp u - 1) * δ ^ m) *
        (zeroS3 m * (X ^ (-(1 / 144) : ℝ) + X ^ ((1 / 144 : ℝ) - 1)) +
          zeroS3 2 / (91830000000 : ℝ) ^ (m - 2) * (1 + X⁻¹)) :=
  smoothing_tail_le_of_reflected_strip hm hδ hu hX
    (original_height_reflected_strip hregion) hCount s

/-- The first twelve exponential series terms used in the table certificates. -/
private def expSeriesQ (x : ℚ) : ℚ :=
  ∑ j ∈ Finset.range 12, x ^ j / (j.factorial : ℚ)

/-- LEAF. Page 13 Table 2. A nonnegative exponential certificate gives a lower
bound for the exponential. Class EASY. -/
private theorem expSeriesQ_le_exp {x : ℚ} (hx : 0 ≤ x) :
    (expSeriesQ x : ℝ) ≤ Real.exp (x : ℝ) := by
  unfold expSeriesQ
  push_cast
  exact Real.sum_le_exp_of_nonneg (by exact_mod_cast hx) _

/-- LEAF. Page 7 display 2.42 at the height in Theorem 3.2. Class MEDIUM. -/
theorem zeroS3_rational_bound {m : ℕ} (hm : 0 < m) :
    zeroS3 m ≤ ((0.159156 : ℝ) * ((1 + (m : ℝ) * 22.31) / (m : ℝ) ^ 2) +
      18 / 30610000000) / (30610000000 : ℝ) ^ m := by
  let H : ℝ := 30610000000
  let l := Real.log H
  let z := Real.log (H / (2 * π))
  have hH : 0 < H := by norm_num [H]
  have hπ : 0 < (2 * π : ℝ) := by positivity
  have hl : 1 ≤ l := by
    rw [show l = Real.log H from rfl, Real.le_log_iff_exp_le hH]
    exact (Real.exp_one_lt_three.le.trans (by norm_num [H]))
  have hz : 1 ≤ z := by
    rw [show z = Real.log (H / (2 * π)) from rfl, Real.le_log_iff_exp_le (by positivity)]
    apply Real.exp_one_lt_three.le.trans
    rw [le_div_iff₀ hπ]
    linarith [Real.pi_lt_four, show H = 30610000000 from rfl]
  have hl25 : l ≤ 25 := by
    dsimp [l]
    rw [Real.log_le_iff_le_exp hH, show (25 : ℝ) = ((25 : ℕ) : ℝ) by norm_num, ← Real.exp_one_pow]
    exact (by norm_num [H] : H ≤ (2.7182818283 : ℝ) ^ 25).trans
      (pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_d9.le 25)
  have hll : Real.log l ≤ 4 := by
    rw [Real.log_le_iff_le_exp (by linarith), show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, ← Real.exp_one_pow]
    exact hl25.trans ((by norm_num : (25 : ℝ) ≤ 2.7182818283 ^ 4).trans
      (pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_d9.le 4))
  have hz' : z ≤ 22.31 := by
    have h := log_ratio_le_of_exp_series (k := 22) hH (by norm_num : (0 : ℝ) ≤ 0.31)
      (by norm_num [H, Finset.sum_range_succ, Nat.factorial])
    norm_num [z, H] at h ⊢
    exact h
  have hq : countQ H ≤ 1 / 10 ^ 9 := by
    change (0.137 * l + 0.443) / (H * l * z) ≤ _
    rw [div_le_iff₀ (show 0 < H * l * z by positivity)]
    have hh := mul_le_mul_of_nonneg_left hz (show 0 ≤ H * l by positivity)
    nlinarith only [hl, hh, show H = 30610000000 from rfl]
  have hA : 1 / (2 * π) + countQ H ≤ (0.159156 : ℝ) := by
    have hp : 1 / (2 * π) ≤ (0.159155 : ℝ) := by
      rw [div_le_iff₀ hπ]
      linarith [Real.pi_gt_d6]
    linarith
  have hR : 2 * countRemainder H ≤ 18 := by
    change 2 * (0.137 * l + 0.443 * Real.log l + 1.588) ≤ 18
    linarith
  have hm0 : 0 < (m : ℝ) := by exact_mod_cast hm
  have hI : (1 + (m : ℝ) * z) / ((m : ℝ) ^ 2 * H ^ m) ≤
      (1 + (m : ℝ) * 22.31) / ((m : ℝ) ^ 2 * H ^ m) := by gcongr
  have hIn : 0 ≤ (1 + (m : ℝ) * z) / ((m : ℝ) ^ 2 * H ^ m) := by positivity
  change (1 / (2 * π) + countQ H) * ((1 + (m : ℝ) * z) / ((m : ℝ) ^ 2 * H ^ m)) +
    2 * countRemainder H / H ^ (m + 1) ≤ _
  calc
    _ ≤ 0.159156 * ((1 + (m : ℝ) * 22.31) / ((m : ℝ) ^ 2 * H ^ m)) + 18 / H ^ (m + 1) :=
      add_le_add (mul_le_mul hA hI hIn (by norm_num)) (div_le_div_of_nonneg_right hR (by positivity))
    _ = _ := by change _ = _ / H ^ m; rw [pow_succ]; ring

/-- LEAF. Page 13 Table 2. Logarithm bounds for the first threshold. Class EASY. -/
theorem log_first_table_threshold :
    (42.8328 : ℝ) ≤ Real.log (4 * 10 ^ 18) ∧ Real.log (4 * 10 ^ 18) ≤ 42.8329 := by
  have hN : (0 : ℝ) < 4 * 10 ^ 18 := by norm_num
  constructor
  · rw [Real.le_log_iff_exp_le hN, show (42.8328 : ℝ) = (42 : ℕ) + 0.8328 by norm_num,
      Real.exp_add, ← Real.exp_one_pow]
    have he := pow_le_pow_left₀ (Real.exp_pos 1).le Real.exp_one_lt_d9.le 42
    have hf := Real.exp_bound' (n := 12) (by norm_num : (0 : ℝ) ≤ 0.8328) (by norm_num) (by decide)
    refine (mul_le_mul he hf (Real.exp_pos _).le (by positivity)).trans ?_
    norm_num [Finset.sum_range_succ, Nat.factorial]
  · rw [Real.log_le_iff_le_exp hN, show (42.8329 : ℝ) = (42 : ℕ) + 0.8329 by norm_num,
      Real.exp_add, ← Real.exp_one_pow]
    have he := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2.7182818283) Real.exp_one_gt_d9.le 42
    have hf := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 0.8329) 12
    refine le_trans ?_ (mul_le_mul he hf (by norm_num [Finset.sum_range_succ, Nat.factorial]) (by positivity))
    norm_num [Finset.sum_range_succ, Nat.factorial]

/-- Certified upper bound for the endpoint tail mass divided by the full mass. -/
private def tailMassUpperQ : ℕ → ℚ
  | 0 => 0.031834 | 43 => 0.033175 | 44 => 0.03273 | 45 => 0.034183
  | 46 => 0.036702 | 47 => 0.044342 | 48 => 0.049011 | 49 => 0.045823
  | 50 => 0.055139 | 51 => 0.077081 | 52 => 0.117104 | 53 => 0.165979
  | 54 => 0.206809 | 55 => 0.236382 | 56 => 0.256134 | 57 => 0.270234
  | 58 => 0.27992 | 59 => 0.28796 | 60 => 0.29307 | 150 => 0.41459
  | _ => 0

/-- The certified below-height bounds, expressed as rationals for arithmetic. -/
private def lowZeroBudgetQ : ℕ → ℚ
  | 0 => 0.87365 | 43 => 0.86243 | 44 => 0.87728 | 45 => 0.87370
  | 46 => 0.86170 | 47 => 0.82114 | 48 => 0.80417 | 49 => 0.82689
  | 50 => 0.78883 | 51 => 0.70380 | 52 => 0.55704 | 53 => 0.38332
  | 54 => 0.24688 | 55 => 0.15243 | 56 => 0.09459 | 57 => 0.05741
  | 58 => 0.03530 | 59 => 0.02142 | 60 => 0.01300 | 150 => 0.00002
  | _ => 0

/-- Integer and fractional parts of an upper bound for the negative log of u. -/
private def logUCert : ℕ → ℕ × ℚ
  | 0 => (18, 0.75477) | 43 => (18, 0.82147) | 44 => (19, 0.36659)
  | 45 => (19, 0.87925) | 46 => (20, 0.37439) | 47 => (20, 0.83111)
  | 48 => (21, 0.32942) | 49 => (21, 0.88761) | 50 => (22, 0.36086)
  | 51 => (22, 0.76763) | 52 => (23, 0.05105) | 53 => (23, 0.18643)
  | 54 => (23, 0.25109) | 55 => (23, 0.27021) | 56 => (23, 0.29496)
  | 57 => (23, 0.29541) | 58 => (23, 0.31027) | 59 => (23, 0.31049)
  | 60 => (23, 0.31071) | 150 => (23, 0.33780)
  | _ => (0, 0)

/-- A rational lower bound for the square root of the normalized row endpoint. -/
private def squareRootLowerQ (r : PrintedRow) : ℚ :=
  if r.logIndex = 0 then 1999000000
  else (if r.logIndex % 2 = 0 then 0.999 else 1.648) * (2718 / 1000) ^ (r.logIndex / 2)

/-- Lower bound for the logarithm of the row threshold. -/
private def logThresholdLowerQ (r : PrintedRow) : ℚ :=
  if r.logIndex = 0 then 42.8328 else r.logIndex

/-- Upper bound for the logarithm of the row threshold. -/
private def logThresholdUpperQ (r : PrintedRow) : ℚ :=
  if r.logIndex = 0 then 42.8329 else r.logIndex

/-- Lower bound for the logarithm of the normalized row endpoint. -/
private def logEndpointLowerQ (r : PrintedRow) : ℚ := logThresholdLowerQ r - 1 / 100

/-- Lower bound for the logarithm in the Brun Titchmarsh denominator. -/
private def logBrunTitchmarshLowerQ (r : PrintedRow) : ℚ :=
  logThresholdLowerQ r - r.uQ - r.deltaQ - ((logUCert r.logIndex).1 : ℚ) - (logUCert r.logIndex).2

/-- A rational lower bound for the square root in the derivative estimate. -/
private def derivativeRootLowerQ (m : ℕ) : ℚ := Nat.sqrt (10 ^ 8 * (2 * m + 1)) / 10000

/-- The rational upper bound for the positive reciprocal power sum above H. -/
private def zeroS3UpperQ (m : ℕ) : ℚ :=
  (0.159156 * ((1 + (m : ℚ) * 22.31) / (m : ℚ) ^ 2) + 18 / 30610000000) / 30610000000 ^ m

/-- Upper bound for the smoothing coefficient from Lemma 3.1. -/
private def smoothingCoefficientQ (r : PrintedRow) : ℚ :=
  1.000001 * ((2 * r.m + 1).factorial : ℚ) / ((r.m.factorial : ℚ) * derivativeRootLowerQ r.m) *
    2.000001 / (r.uQ * r.deltaQ ^ r.m)

/-- Upper bound for the reflected power pair in the near part of the tail. -/
private def nearReflectedPowerQ (r : PrintedRow) : ℚ :=
  1 / expSeriesQ (logEndpointLowerQ r / 144) + 1 / 10 ^ 9

/-- Upper bound for the smoothing tail above the original verified height. -/
private def smoothingTailUpperQ (r : PrintedRow) : ℚ :=
  smoothingCoefficientQ r * (zeroS3UpperQ r.m * nearReflectedPowerQ r +
    zeroS3UpperQ 2 / 91830000000 ^ (r.m - 2) * (1 + 1 / 10 ^ 18))

set_option maxHeartbeats 16000000 in
/-- LEAF. Page 9 display 2.64 and page 13 Table 2. The rational comparisons
that certify the original height budget on all twenty rows. Class MEDIUM. -/
private theorem row_certificate_facts : ∀ r : PrintedRow, r ∈ tableTwo →
    (10 ^ 9 : ℚ) ≤ squareRootLowerQ r ∧ 0 ≤ logEndpointLowerQ r ∧
    (squareRootLowerQ r) ^ 2 * (1 + r.deltaQ) ≤
      (if r.logIndex = 0 then 4 * 10 ^ 18 else (2718 / 1000) ^ r.logIndex) * (1 - r.uQ) ∧
    0 ≤ (logUCert r.logIndex).2 ∧
    1 / r.uQ ≤ (2.7182818283 : ℚ) ^ (logUCert r.logIndex).1 * expSeriesQ (logUCert r.logIndex).2 ∧
    0 < logBrunTitchmarshLowerQ r ∧ r.uQ ≤ 1 / 10 ^ 8 ∧
    0 < derivativeRootLowerQ r.m ∧ (derivativeRootLowerQ r.m) ^ 2 ≤ 2 * r.m + 1 ∧
    ((1 + r.deltaQ) ^ (2 * r.m + 3) - 1) / (r.deltaQ * (2 * (r.m : ℚ) + 3)) ≤ (1.000001 : ℚ) ^ 2 ∧
    0 < expSeriesQ (logEndpointLowerQ r / 144) ∧
    2 * (∑ k ∈ Finset.range (r.m + 1), (-1 : ℚ) ^ k *
      ((r.m.factorial / (k.factorial * (r.m - k).factorial) : ℕ) : ℚ) *
      ((r.aQ + 1 / 10000) ^ (r.m + k + 1) / ((r.m + k + 1 : ℕ) : ℚ))) *
      ((2 * r.m + 1).factorial : ℚ) ≤ tailMassUpperQ r.logIndex * (r.m.factorial : ℚ) ^ 2 ∧
    (0.00205022 : ℚ) / (r.uQ * squareRootLowerQ r) +
      2 * (1 + r.deltaQ) * logThresholdUpperQ r * tailMassUpperQ r.logIndex / logBrunTitchmarshLowerQ r +
      1 / (2 * (squareRootLowerQ r) ^ 4) <
        1 + r.deltaQ / 2 - (lowZeroBudgetQ r.logIndex + smoothingTailUpperQ r + 1 / 2500) := by
  decide +kernel

/-- LEAF. Page 2 display 2.1 and page 13 Table 2. The row certificate
bounds its threshold logarithm and the square root of the normalized endpoint.
Class MEDIUM. -/
private theorem row_endpoint_bounds {r : PrintedRow} (hr : r ∈ tableTwo) :
    (0 : ℝ) < r.threshold ∧ (logThresholdLowerQ r : ℝ) ≤ Real.log r.threshold ∧
    Real.log r.threshold ≤ (logThresholdUpperQ r : ℝ) ∧
    (squareRootLowerQ r : ℝ) ^ 2 ≤ rowEndpointX r := by
  obtain ⟨hδ, hu, hu2⟩ := row_reals_S10f hr
  have h1 : (r.uQ : ℝ) < 1 := by linarith
  have hsq := (row_certificate_facts r hr).2.2.1
  by_cases hz : r.logIndex = 0
  · rw [ite_eq_left hz] at hsq
    have hthr : r.threshold = 4 * 10 ^ 18 := by norm_num [PrintedRow.threshold, hz, evenBase]
    refine ⟨by rw [hthr]; norm_num, ?_, ?_, sq_le_endpoint_row0_S1k hz hδ.le hu h1 ?_⟩
    · simpa [hthr, logThresholdLowerQ, hz] using log_first_table_threshold.1
    · simpa [hthr, logThresholdUpperQ, hz] using log_first_table_threshold.2
    · have h := (Rat.cast_le (K := ℝ)).mpr hsq
      push_cast at h
      exact h
  · rw [ite_eq_right hz] at hsq
    have hthr : r.threshold = Real.exp (r.logIndex : ℝ) := by simp [PrintedRow.threshold, hz]
    refine ⟨by rw [hthr]; positivity, ?_, ?_, sq_le_endpoint_S10f hz hδ.le hu h1 ?_⟩
    · simp [hthr, logThresholdLowerQ, hz]
    · simp [hthr, logThresholdUpperQ, hz]
    · have h := (Rat.cast_le (K := ℝ)).mpr hsq
      push_cast at h
      exact h

/-- LEAF. Page 2 display 2.1. The logarithmic bounds for the normalized
endpoint and the enlarged Brun Titchmarsh denominator. Class MEDIUM. -/
private theorem row_log_bounds {r : PrintedRow} (hr : r ∈ tableTwo) :
    (logEndpointLowerQ r : ℝ) ≤ Real.log (rowEndpointX r) ∧
    (logBrunTitchmarshLowerQ r : ℝ) ≤ Real.log (rowEndpointX r * (Real.exp r.uQ - 1)) := by
  obtain ⟨hδ, hu, _⟩ := row_reals_S10f hr
  obtain ⟨hT0, hTlo, _, hsq⟩ := row_endpoint_bounds hr
  obtain ⟨hs, _, _, hf, hcert, _, hu8, _⟩ := row_certificate_facts r hr
  have hs' : (10 ^ 9 : ℝ) ≤ squareRootLowerQ r := by exact_mod_cast hs
  let X := rowEndpointX r
  have hX : 0 < X := (show (0 : ℝ) < (squareRootLowerQ r : ℝ) ^ 2 from by positivity).trans_le hsq
  have hlogX : Real.log X = Real.log r.threshold - (r.uQ : ℝ) - Real.log (1 + (r.deltaQ : ℝ)) := by
    unfold X rowEndpointX
    rw [Real.log_div hT0.ne' (by positivity), Real.log_mul (Real.exp_ne_zero _) (by positivity), Real.log_exp]
    ring
  have hδ' : Real.log (1 + (r.deltaQ : ℝ)) ≤ r.deltaQ := by
    linarith [Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < 1 + (r.deltaQ : ℝ))]
  have hδ1 : (r.deltaQ : ℝ) ≤ 0.0001 := by
    have h := (Rat.cast_le (K := ℝ)).mpr (table_small_steps r hr).2.1
    norm_num at h ⊢
    exact h
  have hu8' : (r.uQ : ℝ) ≤ 1 / 10 ^ 8 := by
    have h := (Rat.cast_le (K := ℝ)).mpr hu8
    norm_num at h ⊢
    exact h
  let c := logUCert r.logIndex
  have hExpU : 1 / (r.uQ : ℝ) ≤ Real.exp ((c.1 : ℝ) + (c.2 : ℝ)) := by
    rw [Real.exp_add, ← Real.exp_one_pow]
    refine (show 1 / (r.uQ : ℝ) ≤ (2.7182818283 : ℝ) ^ c.1 * (expSeriesQ c.2 : ℝ) by
      have h := (Rat.cast_le (K := ℝ)).mpr hcert
      push_cast at h
      exact h).trans ?_
    have hseries := expSeriesQ_le_exp hf
    have hn : 0 ≤ (expSeriesQ c.2 : ℝ) := by
      unfold expSeriesQ
      push_cast
      exact Finset.sum_nonneg (fun _ _ => by
        have : (0 : ℝ) ≤ c.2 := by exact_mod_cast hf
        positivity)
    exact mul_le_mul (pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_d9.le _) hseries hn (by positivity)
  have hlogu : -((c.1 : ℝ) + (c.2 : ℝ)) ≤ Real.log (r.uQ : ℝ) := by
    rw [Real.le_log_iff_exp_le hu, Real.exp_neg]
    simpa only [one_div, inv_inv] using inv_anti₀ (by positivity : 0 < 1 / (r.uQ : ℝ)) hExpU
  have huE : (r.uQ : ℝ) ≤ Real.exp r.uQ - 1 := by linarith [Real.add_one_le_exp (r.uQ : ℝ)]
  have hE := hu.trans_le huE
  have huLog := Real.log_le_log hu huE
  constructor
  · unfold logEndpointLowerQ
    push_cast
    rw [hlogX]
    linarith
  · unfold logBrunTitchmarshLowerQ
    push_cast
    rw [Real.log_mul hX.ne' hE.ne', hlogX]
    dsimp [c] at hlogu
    linarith

/-- LEAF. Page 10 Lemma 3.1. The smoothing coefficient is below its
rational allowance on every Table 2 row. Class MEDIUM. -/
private theorem row_smoothing_coefficient_le {r : PrintedRow} (hr : r ∈ tableTwo) :
    higherFactor r.m r.deltaQ * (Real.exp r.uQ + 1) /
      ((Real.exp r.uQ - 1) * (r.deltaQ : ℝ) ^ r.m) ≤ (smoothingCoefficientQ r : ℝ) := by
  let δ : ℝ := r.deltaQ
  let u : ℝ := r.uQ
  let j : ℝ := derivativeRootLowerQ r.m
  obtain ⟨_, _, _, _, _, _, hu8, hj, hj2, hQ, _, _, _⟩ := row_certificate_facts r hr
  obtain ⟨hδ, hu, _⟩ := row_reals_S10f hr
  have hj' : 0 < j := by
    change (0 : ℝ) < (derivativeRootLowerQ r.m : ℝ)
    exact_mod_cast hj
  have hj2' : j ^ 2 ≤ 2 * (r.m : ℝ) + 1 := by
    have h := (Rat.cast_le (K := ℝ)).mpr hj2
    push_cast at h
    exact h
  have hF : higherFactor r.m δ ≤ 1.000001 * ((2 * r.m + 1).factorial : ℝ) / (r.m.factorial * j) := by
    refine (higher_factor_bound r.m hδ).trans ?_
    have hQ' : ((1 + δ) ^ (2 * r.m + 3) - 1) / (δ * (2 * (r.m : ℝ) + 3)) ≤ (1.000001 : ℝ) ^ 2 := by
      have h := (Rat.cast_le (K := ℝ)).mpr hQ
      push_cast at h
      exact h
    have hq0 : (0 : ℝ) ≤ 1.000001 := by norm_num
    have hroot := Real.sqrt_le_iff.mpr ⟨hq0, hQ'⟩
    have hjs := Real.le_sqrt_of_sq_le hj2'
    unfold lambdaHigher
    exact div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_right hroot (by positivity))
      (by positivity) (mul_le_mul_of_nonneg_left hjs (by positivity))
  have hF0 := higherFactor_nonneg_S10 r.m hδ.le
  have hu8' : u ≤ 1 / 10 ^ 8 := by
    have h := (Rat.cast_le (K := ℝ)).mpr hu8
    norm_num at h ⊢
    exact h
  have he : Real.exp u + 1 ≤ 2.000001 := by
    have hp := Real.exp_bound_div_one_sub_of_interval (by norm_num : (0 : ℝ) ≤ 1 / 10 ^ 8)
      (by norm_num : (1 / 10 ^ 8 : ℝ) < 1)
    have h := (Real.exp_le_exp.mpr hu8').trans hp
    norm_num at h
    linarith
  have huE : u ≤ Real.exp u - 1 := by linarith [Real.add_one_le_exp u]
  show higherFactor r.m δ * (Real.exp u + 1) / ((Real.exp u - 1) * δ ^ r.m) ≤
      (smoothingCoefficientQ r : ℝ)
  unfold smoothingCoefficientQ
  push_cast
  apply div_le_div₀ (by positivity) (mul_le_mul hF he (by positivity) (hF0.trans hF)) (by positivity)
  exact mul_le_mul_of_nonneg_right huE (by positivity)

/-- LEAF. Pages 7 to 9, displays 2.47 and 2.59 to 2.64. The reflected tail
at each row endpoint fits its rational budget given the intermediate strip.
CONDITIONAL ON the Rosser count. Class MEDIUM. -/
private theorem row_smoothing_tail_le {r : PrintedRow} (hr : r ∈ tableTwo)
    (hStrip : ∀ ρ : StripZero, (30610000000 : ℝ) < |ρ.1.im| → |ρ.1.im| ≤ 91830000000 →
      (1 / 144 : ℝ) ≤ ρ.1.re ∧ ρ.1.re ≤ 1 - 1 / 144)
    (hCount : RosserCountBound) (s : Finset StripZero) :
    ∑ ρ ∈ s.filter (fun ρ => ¬ |ρ.1.im| ≤ (30610000000 : ℝ)),
      zeroSummand r.m r.deltaQ r.uQ (rowEndpointX r) ρ ≤ (smoothingTailUpperQ r : ℝ) := by
  let X := rowEndpointX r
  let δ : ℝ := r.deltaQ
  let u : ℝ := r.uQ
  obtain ⟨hs, hL, _, _, _, _, _, _, _, _, hseries, _, _⟩ := row_certificate_facts r hr
  have hs' : (10 ^ 9 : ℝ) ≤ squareRootLowerQ r := by exact_mod_cast hs
  have hsq := (row_endpoint_bounds hr).2.2.2
  have hXlarge : (10 ^ 18 : ℝ) ≤ X := by
    have hh := (pow_le_pow_left₀ (by norm_num) hs' 2).trans hsq
    norm_num at hh ⊢
    exact hh
  have hx : 0 < X := by linarith
  have hx1 : 1 ≤ X := by linarith
  have hm := (tableTwo_parameters r hr).1
  obtain ⟨hδ, hu, _⟩ := row_reals_S10f hr
  have hK := row_smoothing_coefficient_le hr
  have hK0 : 0 ≤ higherFactor r.m δ * (Real.exp u + 1) / ((Real.exp u - 1) * δ ^ r.m) := by
    have := sub_nonneg.mpr (Real.one_le_exp hu.le)
    have := higherFactor_nonneg_S10 r.m hδ.le
    positivity
  have hZ (k : ℕ) (hk : 0 < k) : zeroS3 k ≤ (zeroS3UpperQ k : ℝ) := by
    unfold zeroS3UpperQ
    push_cast
    exact zeroS3_rational_bound hk
  have hZ0 (k : ℕ) (hk : 2 ≤ k) : 0 ≤ zeroS3 k := by
    simpa using finite_positive_power_le hk hCount ∅ (by simp)
  have hL' := (row_log_bounds hr).1
  have hseries' : (0 : ℝ) < expSeriesQ (logEndpointLowerQ r / 144) := by exact_mod_cast hseries
  have hA : X ^ (-(1 / 144) : ℝ) ≤ (expSeriesQ (logEndpointLowerQ r / 144) : ℝ)⁻¹ := by
    calc
      _ = (Real.exp (Real.log X / 144))⁻¹ := by
        rw [Real.rpow_def_of_pos hx, ← Real.exp_neg]
        congr 1
        ring
      _ ≤ _ := by
        refine inv_anti₀ hseries' ((expSeriesQ_le_exp (div_nonneg hL (by norm_num))).trans ?_)
        push_cast
        exact Real.exp_le_exp.mpr (by dsimp [X]; linarith)
  have hB : X ^ ((1 / 144 : ℝ) - 1) ≤ 1 / 10 ^ 9 := by
    refine (Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num : (1 / 144 : ℝ) - 1 ≤ -(1 / 2))).trans ?_
    rw [Real.rpow_neg hx.le, ← Real.sqrt_eq_rpow, one_div]
    exact inv_anti₀ (by norm_num) (hs'.trans (Real.le_sqrt_of_sq_le hsq))
  have hNear : X ^ (-(1 / 144) : ℝ) + X ^ ((1 / 144 : ℝ) - 1) ≤ (nearReflectedPowerQ r : ℝ) := by
    unfold nearReflectedPowerQ
    push_cast
    simpa only [one_div] using add_le_add hA hB
  have hFar : 1 + X⁻¹ ≤ 1 + 1 / 10 ^ 18 := by
    rw [one_div]
    exact add_le_add le_rfl (inv_anti₀ (by norm_num) hXlarge)
  have hNc : 0 ≤ X ^ (-(1 / 144) : ℝ) + X ^ ((1 / 144 : ℝ) - 1) := by positivity
  have hFc : 0 ≤ 1 + X⁻¹ := by positivity
  have hP := div_le_div_of_nonneg_right (hZ 2 (by decide)) (show 0 ≤ (91830000000 : ℝ) ^ (r.m - 2) by positivity)
  have hNear' := mul_le_mul (hZ r.m (by omega)) hNear hNc ((hZ0 r.m hm).trans (hZ r.m (by omega)))
  have hFar' := mul_le_mul hP hFar hFc (by exact (div_nonneg (hZ0 2 (by decide)) (by positivity)).trans hP)
  have hSum := add_le_add hNear' hFar'
  refine (smoothing_tail_le_of_reflected_strip hm hδ hu hx1 hStrip hCount s).trans ?_
  unfold smoothingTailUpperQ
  push_cast
  exact mul_le_mul hK hSum (add_nonneg (mul_nonneg (hZ0 r.m hm) hNc)
    (mul_nonneg (div_nonneg (hZ0 2 (by decide)) (by positivity)) hFc)) (hK0.trans hK)

/-- LEAF. Page 13 Table 2. The rational below-height allowance is the one
from the already certified middle and third band estimates. Class EASY. -/
private theorem low_zero_budget_eq {r : PrintedRow} (hr : r ∈ tableTwo) :
    (lowZeroBudgetQ r.logIndex : ℝ) =
      if r.logIndex ≤ 57 then lowRowEnvelopeBudgetS1k r.logIndex else highRowEnvelopeBudgetS10 r.logIndex := by
  simp only [tableTwo, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    norm_num [lowZeroBudgetQ, lowRowEnvelopeBudgetS1k, highRowEnvelopeBudgetS10]

/-- LEAF. Page 9 display 2.64 and page 13 Table 2. The rationally bounded
zero sum leaves a normalized margin above one divided by 2500 on every row.
Class MEDIUM. -/
private theorem original_height_numeric_budget {r : PrintedRow} (hr : r ∈ tableTwo) :
    (2.05022 * 10 ^ (-3 : ℤ)) * Real.sqrt (rowEndpointX r) +
      tailCoefficient r.deltaQ r.uQ (rowEndpointX r) * tailMass r.m ((r.aQ : ℝ) + 1 / 10000) /
        (∫ t in (0 : ℝ)..1, weight r.m t) + (r.uQ : ℝ) / (2 * rowEndpointX r) <
      (Real.exp r.uQ - 1) * rowEndpointX r *
        (1 + (r.deltaQ : ℝ) / 2 - ((lowZeroBudgetQ r.logIndex : ℝ) + (smoothingTailUpperQ r : ℝ) + 1 / 2500)) := by
  let δ : ℝ := r.deltaQ
  let u : ℝ := r.uQ
  let X := rowEndpointX r
  let L := Real.log r.threshold
  let c : ℝ := tailMassUpperQ r.logIndex
  let s : ℝ := squareRootLowerQ r
  let ell : ℝ := logBrunTitchmarshLowerQ r
  let R := tailMass r.m ((r.aQ : ℝ) + 1 / 10000) / (∫ t in (0 : ℝ)..1, weight r.m t)
  let B := (lowZeroBudgetQ r.logIndex : ℝ) + (smoothingTailUpperQ r : ℝ) + 1 / 2500
  obtain ⟨hs, hL, _, _, _, hell, _, _, _, _, _, hratio, hnum⟩ := row_certificate_facts r hr
  obtain ⟨hδ, hu, _⟩ := row_reals_S10f hr
  obtain ⟨hT, hLlo, hLhi, hsX⟩ := row_endpoint_bounds hr
  have hthr : Real.exp u * X * (1 + δ) = Real.exp L := by
    rw [show L = Real.log r.threshold from rfl, Real.exp_log hT]
    unfold X rowEndpointX
    change Real.exp u * (r.threshold / (Real.exp u * (1 + δ))) * (1 + δ) = r.threshold
    calc
      _ = (r.threshold / (Real.exp u * (1 + δ))) * (Real.exp u * (1 + δ)) := by ring
      _ = _ := div_mul_cancel₀ _ (by positivity)
  have hs' : (10 ^ 9 : ℝ) ≤ s := by
    change (10 ^ 9 : ℝ) ≤ (squareRootLowerQ r : ℝ)
    exact_mod_cast hs
  have hL' : (0 : ℝ) ≤ (logEndpointLowerQ r : ℝ) := by exact_mod_cast hL
  have hL0 : 0 ≤ L := by
    unfold logEndpointLowerQ at hL'
    push_cast at hL'
    dsimp [L]
    linarith
  have hell' : 0 < ell := by
    change (0 : ℝ) < (logBrunTitchmarshLowerQ r : ℝ)
    exact_mod_cast hell
  have ha := (tableTwo_rounding_arithmetic r hr).1.2.2.2
  have ha0 : (0 : ℝ) ≤ (r.aQ : ℝ) + 1 / 10000 := by
    have h : (0 : ℝ) ≤ r.aQ := by exact_mod_cast ha.1
    linarith
  have ha2 : (r.aQ : ℝ) + 1 / 10000 ≤ 1 / 2 := by
    have h := (Rat.cast_le (K := ℝ)).mpr ha.2.1
    push_cast at h
    exact h
  have hR0 : 0 ≤ R := (tailMass_ratio_bounds r.m ha0 ha2).1
  have hR : R ≤ c := by
    have h := tail_ratio_le_of_rat_S10e r.m (r.aQ + 1 / 10000) (tailMassUpperQ r.logIndex) hratio
    push_cast at h
    exact h
  have hmono : 2 * (1 + δ) * L * c / ell ≤ 2 * (1 + δ) * (logThresholdUpperQ r : ℝ) * c / ell := by
    apply div_le_div_of_nonneg_right _ hell'.le
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hLhi (by positivity)) (hR0.trans hR)
  have hnum' : (0.00205022 : ℝ) / (u * s) +
      2 * (1 + δ) * (logThresholdUpperQ r : ℝ) * c / ell + 1 / (2 * s ^ 4) < 1 + δ / 2 - B := by
    have h := (Rat.cast_lt (K := ℝ)).mpr hnum
    push_cast at h
    exact h
  have hout := budget_generic_S10e (K := 0.00205022) (B := B) (by norm_num) hu hδ.le
    (show 0 < s by linarith) hsX hthr hell' (row_log_bounds hr).2 hL0 hR0 hR
    (by linarith only [hnum', hmono])
  have homega : (2.05022 * 10 ^ (-3 : ℤ) : ℝ) = 0.00205022 := by norm_num
  rw [mul_div_assoc, homega]
  exact hout

/-- Page 9 display 2.64 and page 13 Table 2. A common endpoint assembly from
a finite tail estimate. CONDITIONAL ON Platt's original verified height
and Rosser's count. -/
private theorem table_endpoint_budget_of_tail_budget {r : PrintedRow} (hr : r ∈ tableTwo)
    (hHeight : VerifiedHeight 30610000000)
    (hRosser : RosserCountBound)
    (hHigh : ∀ s : Finset StripZero,
      ∑ ρ ∈ s.filter (fun ρ => ¬ |ρ.1.im| ≤ (30610000000 : ℝ)),
        zeroSummand r.m r.deltaQ r.uQ (rowEndpointX r) ρ ≤ (smoothingTailUpperQ r : ℝ)) :
    (2.05022 * 10 ^ (-3 : ℤ)) * Real.sqrt (rowEndpointX r) +
      tailCoefficient r.deltaQ r.uQ (rowEndpointX r) * tailMass r.m ((r.aQ : ℝ) + 1 / 10000) /
        (∫ t in (0 : ℝ)..1, weight r.m t) + (r.uQ : ℝ) / (2 * rowEndpointX r) <
      (Real.exp r.uQ - 1) * rowEndpointX r *
        (1 + (r.deltaQ : ℝ) / 2 - zeroError r.m r.deltaQ r.uQ (rowEndpointX r)) := by
  classical
  let B := (lowZeroBudgetQ r.logIndex : ℝ) + (smoothingTailUpperQ r : ℝ)
  have hLow (s : Finset StripZero) := endpoint_low_height_envelope_of_rosser_height hr hHeight hRosser s
  have hB : 0 ≤ B := add_nonneg (by simpa [low_zero_budget_eq hr] using hLow ∅) (by simpa using hHigh ∅)
  have hZ : zeroError r.m r.deltaQ r.uQ (rowEndpointX r) ≤ B := by
    unfold zeroError
    refine tsum_le_of_sum_le' hB (fun s => ?_)
    rw [← Finset.sum_filter_add_sum_filter_not s (fun ρ => |ρ.1.im| ≤ (30610000000 : ℝ))]
    exact add_le_add (by simpa [low_zero_budget_eq hr] using hLow s) (hHigh s)
  have hu := (row_reals_S10f hr).2.1
  have hE := sub_nonneg.mpr (Real.one_le_exp hu.le)
  have hX := (sq_nonneg (squareRootLowerQ r : ℝ)).trans (row_endpoint_bounds hr).2.2.2
  exact (original_height_numeric_budget hr).trans_le
    (mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg hE hX))

/-- Page 9 display 2.64 and page 13 Table 2, using the actual zero sum at each
row endpoint. CONDITIONAL ON Platt's original verified height, Kadiri's
zero-free region and Rosser's explicit count. -/
theorem table_endpoint_budget_of_original_verifications {r : PrintedRow} (hr : r ∈ tableTwo)
    (hHeight : VerifiedHeight 30610000000) (hRegion : ZeroFreeRegion 5.69693)
    (hRosser : RosserCountBound) :
    (2.05022 * 10 ^ (-3 : ℤ)) * Real.sqrt (rowEndpointX r) +
      tailCoefficient r.deltaQ r.uQ (rowEndpointX r) * tailMass r.m ((r.aQ : ℝ) + 1 / 10000) /
        (∫ t in (0 : ℝ)..1, weight r.m t) + (r.uQ : ℝ) / (2 * rowEndpointX r) <
      (Real.exp r.uQ - 1) * rowEndpointX r *
        (1 + (r.deltaQ : ℝ) / 2 - zeroError r.m r.deltaQ r.uQ (rowEndpointX r)) :=
  table_endpoint_budget_of_tail_budget hr hHeight hRosser
    (row_smoothing_tail_le hr (original_height_reflected_strip hRegion) hRosser)

/-- Page 11 Theorem 3.2 part a applies to absolute ordinates by
conjugation. CONDITIONAL ON the verified height. -/
private theorem strip_zero_re_half_of_verified_height {V : ℝ} (hHeight : VerifiedHeight V)
    (ρ : StripZero) (hρ : |ρ.1.im| ≤ V) : ρ.1.re = 1 / 2 := by
  by_cases hIm : 0 ≤ ρ.1.im
  · exact hHeight ρ.1 ρ.2.1 ρ.2.2.1.le ρ.2.2.2.le hIm
      (by simpa [abs_of_nonneg hIm] using hρ)
  · have hImNegative : ρ.1.im < 0 := lt_of_not_ge hIm
    let hc := stripZeroConjS1k ρ
    have hp : 0 ≤ hc.1.im := by
      simpa [hc, stripZeroConjS1k] using neg_nonneg.mpr hImNegative.le
    have hlim : hc.1.im ≤ V := by
      simpa [hc, stripZeroConjS1k, abs_of_neg hImNegative] using hρ
    simpa [hc, stripZeroConjS1k] using
      hHeight hc.1 hc.2.1 hc.2.2.1.le hc.2.2.2.le hp hlim

/-- Page 9 display 2.64 and page 13 Table 2. A verification through three
times the original height suffices with the same arithmetic certificate.
CONDITIONAL ON that verified height and Rosser's count. -/
theorem table_endpoint_budget_of_verified_height_91830000000 {r : PrintedRow} (hr : r ∈ tableTwo)
    (hHeight : VerifiedHeight 91830000000)
    (hRosser : RosserCountBound) :
    (2.05022 * 10 ^ (-3 : ℤ)) * Real.sqrt (rowEndpointX r) +
      tailCoefficient r.deltaQ r.uQ (rowEndpointX r) * tailMass r.m ((r.aQ : ℝ) + 1 / 10000) /
        (∫ t in (0 : ℝ)..1, weight r.m t) + (r.uQ : ℝ) / (2 * rowEndpointX r) <
      (Real.exp r.uQ - 1) * rowEndpointX r *
        (1 + (r.deltaQ : ℝ) / 2 - zeroError r.m r.deltaQ r.uQ (rowEndpointX r)) := by
  have hOriginal : VerifiedHeight 30610000000 :=
    fun z hz ha hb hc hd => hHeight z hz ha hb hc (hd.trans (by norm_num))
  refine table_endpoint_budget_of_tail_budget hr hOriginal hRosser
    (row_smoothing_tail_le hr (fun ρ _ hρ => ?_) hRosser)
  rw [strip_zero_re_half_of_verified_height hHeight ρ hρ]
  norm_num

set_option maxHeartbeats 8000000 in
/-- LEAF. Page 9 display 2.64 and page 13 Table 2. The shorter verified
height gives an upper allowance below the existing rational tail budget.
Class MEDIUM. -/
private theorem shorter_height_tail_certificate : ∀ r : PrintedRow, r ∈ tableTwo →
    smoothingCoefficientQ r * (zeroS3UpperQ r.m * (2 / squareRootLowerQ r) +
      zeroS3UpperQ 2 / 45915000000 ^ (r.m - 2) * (1 + 1 / 10 ^ 18)) ≤
        smoothingTailUpperQ r := by
  decide +kernel

/-- LEAF. Pages 7 to 9, displays 2.47 and 2.59 to 2.64. The critical line
bound through 45915000000 fits the same endpoint tail allowance.
CONDITIONAL ON that verified height and Rosser's count. Class MEDIUM. -/
private theorem row_smoothing_tail_le_of_verified_height_45915000000
    {r : PrintedRow} (hr : r ∈ tableTwo) (hHeight : VerifiedHeight 45915000000)
    (hCount : RosserCountBound) (s : Finset StripZero) :
    ∑ ρ ∈ s.filter (fun ρ => ¬ |ρ.1.im| ≤ (30610000000 : ℝ)),
      zeroSummand r.m r.deltaQ r.uQ (rowEndpointX r) ρ ≤ (smoothingTailUpperQ r : ℝ) := by
  let X := rowEndpointX r
  let δ : ℝ := r.deltaQ
  let u : ℝ := r.uQ
  let C : ℝ := squareRootLowerQ r
  have hs : (10 ^ 9 : ℝ) ≤ C := by
    change (10 ^ 9 : ℝ) ≤ (squareRootLowerQ r : ℝ)
    exact_mod_cast (row_certificate_facts r hr).1
  have hs0 : 0 < C := by linarith
  have hsq : C ^ 2 ≤ X := (row_endpoint_bounds hr).2.2.2
  have hXlarge : (10 ^ 18 : ℝ) ≤ X := by
    have hh := (pow_le_pow_left₀ (by norm_num) hs 2).trans hsq
    norm_num at hh ⊢
    exact hh
  have hx : 0 < X := by linarith
  have hx1 : 1 ≤ X := by linarith
  have hm := (tableTwo_parameters r hr).1
  obtain ⟨hδ, hu, _⟩ := row_reals_S10f hr
  have hNear (ρ : StripZero) (hρ : |ρ.1.im| ≤ (45915000000 : ℝ)) :
      X ^ (ρ.1.re - 1) + X ^ (-ρ.1.re) ≤ 2 / C := by
    rw [strip_zero_re_half_of_verified_height hHeight ρ hρ,
      show (1 / 2 - 1 : ℝ) = -(1 / 2) by norm_num, Real.rpow_neg hx.le, ← Real.sqrt_eq_rpow]
    have h := inv_anti₀ hs0 (Real.le_sqrt_of_sq_le hsq)
    rw [div_eq_mul_inv]
    linarith only [h]
  have hScalar (k : ℕ) (hk : 2 ≤ k) : 0 ≤ zeroS3 k ∧ zeroS3 k ≤ (zeroS3UpperQ k : ℝ) := by
    refine ⟨?_, ?_⟩
    · simpa using finite_positive_power_le hk hCount ∅ (by simp)
    · unfold zeroS3UpperQ
      push_cast
      exact zeroS3_rational_bound (by omega)
  have hFar : 1 + X⁻¹ ≤ 1 + 1 / 10 ^ 18 := by
    rw [one_div]
    exact add_le_add le_rfl (inv_anti₀ (by norm_num) hXlarge)
  have hPower := div_le_div_of_nonneg_right (hScalar 2 (by decide)).2
    (show 0 ≤ (45915000000 : ℝ) ^ (r.m - 2) by positivity)
  have hProduct := mul_le_mul hPower hFar (by positivity)
    ((div_nonneg (hScalar 2 (by decide)).1 (by positivity)).trans hPower)
  have hBudget := add_le_add
    (mul_le_mul_of_nonneg_right (hScalar r.m hm).2 (show 0 ≤ 2 / C by positivity)) hProduct
  have hCoeff := row_smoothing_coefficient_le hr
  have hCoeff0 : 0 ≤ higherFactor r.m δ * (Real.exp u + 1) / ((Real.exp u - 1) * δ ^ r.m) := by
    have := sub_nonneg.mpr (Real.one_le_exp hu.le)
    have := higherFactor_nonneg_S10 r.m hδ.le
    positivity
  have hNum := (Rat.cast_le (K := ℝ)).mpr (shorter_height_tail_certificate r hr)
  push_cast at hNum
  refine (smoothing_tail_le_of_band (R := 2 / C) (V := 45915000000) hm hδ hu hx1
    (by norm_num) (by positivity) (fun ρ _ hρ => hNear ρ hρ) hCount s).trans ?_
  exact (mul_le_mul hCoeff hBudget
    (add_nonneg (by have := (hScalar r.m hm).1; positivity)
      (by have := (hScalar 2 (by decide)).1; positivity)) (hCoeff0.trans hCoeff)).trans hNum

/-- Page 9 display 2.64 and page 13 Table 2. Verification through one and
a half times the original height suffices for the actual endpoint budget.
CONDITIONAL ON that verified height and Rosser's count. -/
theorem table_endpoint_budget_of_verified_height_45915000000 {r : PrintedRow} (hr : r ∈ tableTwo)
    (hHeight : VerifiedHeight 45915000000)
    (hRosser : RosserCountBound) :
    (2.05022 * 10 ^ (-3 : ℤ)) * Real.sqrt (rowEndpointX r) +
      tailCoefficient r.deltaQ r.uQ (rowEndpointX r) * tailMass r.m ((r.aQ : ℝ) + 1 / 10000) /
        (∫ t in (0 : ℝ)..1, weight r.m t) + (r.uQ : ℝ) / (2 * rowEndpointX r) <
      (Real.exp r.uQ - 1) * rowEndpointX r *
        (1 + (r.deltaQ : ℝ) / 2 - zeroError r.m r.deltaQ r.uQ (rowEndpointX r)) :=
  table_endpoint_budget_of_tail_budget hr
    (fun z hz ha hb hc hd => hHeight z hz ha hb hc (hd.trans (by norm_num))) hRosser
    (row_smoothing_tail_le_of_verified_height_45915000000 hr hHeight hRosser)

end LeanLab.KadiriLumley2014.Task796
