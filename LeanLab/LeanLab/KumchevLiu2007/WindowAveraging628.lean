/-
The finite window averaging device on page 25 of Saffari and Vaughan 1977.
Kumchev and Liu 2007 invoke it on page 6 before display 20.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.KumchevLiu2007.Eq33RouteD
import Mathlib.MeasureTheory.Integral.Prod

namespace LeanLab.KumchevLiu2007.BlockSplit628

open MeasureTheory Real Set
open scoped Topology

/-- Saffari and Vaughan page 25, the integrability of the energies on
bounded intervals. The increment of a bounded square window prefix is bounded. -/
private theorem bounded_interval_integrable {g : ℝ → ℝ} (hg : Measurable g)
    (C : ℝ) (hC : ∀ x, ‖g x‖ ≤ C) (a b : ℝ) : IntervalIntegrable g volume a b := by
  apply intervalIntegrable_iff.mpr
  exact IntegrableOn.of_bound (measure_Ioc_lt_top (a := min a b) (b := max a b)) hg.aestronglyMeasurable C
    (Filter.Eventually.of_forall hC)

set_option maxHeartbeats 1200000 in
/-- Saffari and Vaughan page 25, display 6.21, on the positive interval
from a to b. A fixed increment of length h is bounded in mean square by
an average of relative increments. The bounded prefix is constant at
and beyond b, so the second shifted window adds no upper endpoint term. -/
theorem fixed_window_average_le {a b h K : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hh : 0 < h) (_hhb : h ≤ b)
    (F : ℝ → ℂ) (hF : Measurable F) (hFK : ∀ t, ‖F t‖ ≤ K)
    (hEnd : ∀ t, b ≤ t → F t = F b) :
    h * (∫ t in a..b, ‖F (t + h) - F t‖ ^ 2) ≤
      4 * b * (∫ δ in h / (2 * b)..(3 * h / a),
        ∫ t in a..b, ‖F (t + δ * t) - F t‖ ^ 2) := by
  let E : ℝ → ℝ → ℝ := fun t u => ‖F (t + u) - F t‖ ^ 2
  let low : ℝ := h / (2 * b)
  let high : ℝ := 3 * h / a
  let J : ℝ → ℝ := fun x => ∫ δ in low..high, E x (δ * x)
  have hb : 0 < b := ha.trans_le hab
  have hlow : 0 < low := by dsimp [low]; positivity
  have hlowhigh : low ≤ high := by
    dsimp [low, high]
    rw [div_le_div_iff₀ (by positivity) ha]
    nlinarith [mul_le_mul_of_nonneg_left hab hh.le]
  have hEmeas : Measurable (Function.uncurry E) := by
    dsimp [Function.uncurry, E]
    fun_prop
  have hE0 : ∀ x u, 0 ≤ E x u := by intros; exact sq_nonneg _
  have hEbound : ∀ x u, ‖E x u‖ ≤ (2 * K) ^ 2 := by
    intro x u
    rw [Real.norm_of_nonneg (hE0 x u)]
    apply pow_le_pow_left₀ (norm_nonneg _)
    calc
      _ ≤ ‖F (x + u)‖ + ‖F x‖ := norm_sub_le _ _
      _ ≤ _ := by linarith [hFK (x + u), hFK x]
  have hEint {f g : ℝ → ℝ} (hf : Measurable f) (hg : Measurable g) (u v : ℝ) :
      IntervalIntegrable (fun x => E (f x) (g x)) volume u v :=
    bounded_interval_integrable (hEmeas.comp (hf.prodMk hg)) _ (fun _ => hEbound _ _) _ _
  have hJ0 : ∀ x, 0 ≤ J x :=
    fun x => intervalIntegral.integral_nonneg hlowhigh (fun δ _ => hE0 x (δ * x))
  have hJm2 : Measurable (fun v : ℝ × ℝ => E v.1 (v.2 * v.1)) :=
    hEmeas.comp (measurable_fst.prodMk (measurable_snd.mul measurable_fst))
  have hJm : Measurable J := by
    simp only [J, intervalIntegral.integral_of_le hlowhigh]
    exact hJm2.stronglyMeasurable.integral_prod_right'.measurable
  have hJbd : ∀ x, ‖J x‖ ≤ (high - low) * (2 * K) ^ 2 := by
    intro x
    rw [Real.norm_of_nonneg (hJ0 x)]
    have hm := intervalIntegral.integral_mono_on hlowhigh
      (hEint (measurable_const (a := x)) (measurable_id.mul measurable_const) low high)
      (intervalIntegrable_const (c := (2 * K) ^ 2))
      (fun δ _ => (Real.le_norm_self _).trans (hEbound x (δ * x)))
    simpa only [J, intervalIntegral.integral_const, smul_eq_mul, Pi.mul_apply, id_eq] using hm
  have hJint : ∀ u v, IntervalIntegrable J volume u v :=
    bounded_interval_integrable hJm _ hJbd
  have hJ_end : ∀ x, b ≤ x → J x = 0 := by
    intro x hx
    have hz (δ : ℝ) (hδ : δ ∈ uIcc low high) : E x (δ * x) = 0 := by
      rw [uIcc_of_le hlowhigh] at hδ
      have hδ0 : 0 ≤ δ := hlow.le.trans hδ.1
      have hx0 : 0 ≤ x := hb.le.trans hx
      have hxs : b ≤ x + δ * x := hx.trans (le_add_of_nonneg_right (mul_nonneg hδ0 hx0))
      simp [E, hEnd x hx, hEnd _ hxs]
    dsimp [J]
    rw [intervalIntegral.integral_congr hz, intervalIntegral.integral_zero]
  have hchange {x l r : ℝ} (hx : 0 < x) :
      (∫ u in l..r, E x u) = x * (∫ δ in (l / x)..(r / x), E x (δ * x)) := by
    have he (u : ℝ) : E x (u * x⁻¹ * x) = E x u := by rw [mul_assoc, inv_mul_cancel₀ hx.ne', mul_one]
    have hc := intervalIntegral.integral_comp_mul_right
      (fun δ => E x (δ * x)) (a := l) (b := r) (inv_ne_zero hx.ne')
    simpa only [he, inv_inv, div_eq_mul_inv, smul_eq_mul] using hc
  have hlocal {x l r : ℝ} (hx : x ∈ Icc a b)
      (hl : h ≤ l) (hlr : l ≤ r) (hr : r ≤ 3 * h) :
      (∫ u in l..r, E x u) ≤ b * J x := by
    have hx0 : 0 < x := ha.trans_le hx.1
    have h1 : low ≤ l / x := by
      dsimp [low]
      rw [div_le_div_iff₀ (by positivity) hx0]
      nlinarith [mul_le_mul_of_nonneg_left hx.2 hh.le,
        mul_le_mul_of_nonneg_right hl (show 0 ≤ 2 * b by positivity)]
    have h2 : r / x ≤ high := by
      dsimp [high]
      rw [div_le_div_iff₀ hx0 ha]
      nlinarith [mul_le_mul_of_nonneg_left hx.1 (show 0 ≤ 3 * h by positivity),
        mul_le_mul_of_nonneg_right hr ha.le]
    rw [hchange hx0]
    have hbnd := intervalIntegral.integral_mono_interval h1
      (div_le_div_of_nonneg_right hlr hx0.le) h2
      (Filter.Eventually.of_forall (fun δ => hE0 x (δ * x)))
      (hEint (measurable_const (a := x)) (measurable_id.mul measurable_const) low high)
    exact (mul_le_mul_of_nonneg_left hbnd hx0.le).trans
      (mul_le_mul_of_nonneg_right hx.2 (hJ0 x))
  have haverage (x : ℝ) (hx : x ∈ Icc a b) :
      h * E x h ≤ 2 * b * (J x + J (x + h)) := by
    have hdiff (u : ℝ) :
        E x h ≤ 2 * (E x u + E (x + h) (u - h)) := by
      have he : F (x + u) - F x - (F (x + h + (u - h)) - F (x + h)) =
          F (x + h) - F x := by
        rw [show x + h + (u - h) = x + u by ring]
        abel
      have hn := Eq33RouteD.norm_sub_sq_le (F (x + u) - F x)
        (F (x + h + (u - h)) - F (x + h))
      rw [he] at hn
      dsimp [E]
      linarith
    have hu1 := hEint (measurable_const (a := x)) measurable_id (2 * h) (3 * h)
    have hu2 := hEint (measurable_const (a := x + h))
      (measurable_id.sub (measurable_const (a := h))) (2 * h) (3 * h)
    have hi := intervalIntegral.integral_mono_on (show 2 * h ≤ 3 * h by linarith)
      (intervalIntegrable_const (c := E x h)) ((hu1.add hu2).const_mul 2)
      (fun u _ => hdiff u)
    rw [intervalIntegral.integral_const, smul_eq_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_add hu1 hu2] at hi
    have h1 := hlocal hx (show h ≤ 2 * h by linarith) (show 2 * h ≤ 3 * h by linarith) le_rfl
    have h2 : (∫ u in 2 * h..3 * h, E (x + h) (u - h)) ≤ b * J (x + h) := by
      rw [intervalIntegral.integral_comp_sub_right]
      rw [show (2 * h - h) = h by ring, show (3 * h - h) = 2 * h by ring]
      by_cases hxh : x + h ≤ b
      · exact hlocal ⟨hx.1.trans (le_add_of_nonneg_right hh.le), hxh⟩
          le_rfl (by linarith) (by linarith)
      · have hx' : b ≤ x + h := (lt_of_not_ge hxh).le
        have hz (u : ℝ) (hu : u ∈ uIcc h (2 * h)) : E (x + h) u = 0 := by
          rw [uIcc_of_le (show h ≤ 2 * h by linarith)] at hu
          have hxu : b ≤ x + h + u := by linarith [hu.1]
          simp [E, hEnd _ hx', hEnd _ hxu]
        rw [intervalIntegral.integral_congr hz, intervalIntegral.integral_zero,
          hJ_end _ hx', mul_zero]
    change (3 * h - 2 * h) * E x h ≤
      2 * ((∫ u in 2 * h..3 * h, E x u) + ∫ u in 2 * h..3 * h, E (x + h) (u - h)) at hi
    linarith
  have hJshift : (∫ t in a..b, J (t + h)) ≤ ∫ t in a..b, J t := by
    rw [intervalIntegral.integral_comp_add_right]
    have hsub := intervalIntegral.integral_mono_interval
      (show a ≤ a + h by linarith) (show a + h ≤ b + h by linarith) le_rfl
      (Filter.Eventually.of_forall hJ0) (hJint a (b + h))
    have hend : (∫ t in b..(b + h), J t) = 0 := by
      have hz (t : ℝ) (ht : t ∈ uIcc b (b + h)) : J t = 0 := by
        rw [uIcc_of_le (show b ≤ b + h by linarith)] at ht
        exact hJ_end t ht.1
      rw [intervalIntegral.integral_congr hz, intervalIntegral.integral_zero]
    rw [← intervalIntegral.integral_add_adjacent_intervals (hJint a b) (hJint b (b + h)),
      hend, add_zero] at hsub
    exact hsub
  have hJshiftInt := bounded_interval_integrable
    (hJm.comp (measurable_id.add measurable_const)) _ (fun x => hJbd (x + h)) a b
  have hbound := intervalIntegral.integral_mono_on hab
    ((hEint measurable_id measurable_const a b).const_mul h)
    (((hJint a b).add hJshiftInt).const_mul (2 * b))
    haverage
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add (hJint a b) hJshiftInt] at hbound
  have hJswap : (∫ t in a..b, J t) = ∫ δ in low..high, ∫ t in a..b, E t (δ * t) := by
    simp only [J, intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hlowhigh]
    exact integral_integral_swap (Integrable.of_bound hJm2.aestronglyMeasurable _
      (Filter.Eventually.of_forall fun v => hEbound v.1 (v.2 * v.1)))
  rw [← hJswap]
  change h * (∫ t in a..b, E t h) ≤
    2 * b * ((∫ t in a..b, J t) + ∫ t in a..b, J (t + h)) at hbound
  calc
    _ ≤ _ := hbound
    _ ≤ 2 * b * ((∫ t in a..b, J t) + ∫ t in a..b, J t) :=
      mul_le_mul_of_nonneg_left (add_le_add le_rfl hJshift) (by positivity)
    _ = _ := by ring

/-- Saffari and Vaughan page 24 before display 6.21. Subdivide a fixed
window into N equal parts. Cauchy gives a factor N squared after integrating
and translating the subwindows. The bounded prefix is constant beyond b. -/
theorem fixed_window_energy_multiple_le {a b h K : ℝ} (hab : a ≤ b) (hh : 0 ≤ h)
    (F : ℝ → ℂ) (hF : Measurable F) (hFK : ∀ t, ‖F t‖ ≤ K)
    (hEnd : ∀ t, b ≤ t → F t = F b) (N : ℕ) :
    (∫ t in a..b, ‖F (t + (N : ℝ) * h) - F t‖ ^ 2) ≤
      (N : ℝ) ^ 2 * ∫ t in a..b, ‖F (t + h) - F t‖ ^ 2 := by
  let e : ℝ → ℝ → ℝ := fun t v => ‖F (t + v) - F t‖ ^ 2
  have eMeas (u v : ℝ) : Measurable (fun t => e (t + u) v) := by
    dsimp [e]
    fun_prop
  have eBound (t v : ℝ) : ‖e t v‖ ≤ (2 * K) ^ 2 := by
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ _).trans
      (by linarith [hFK (t + v), hFK t])) 2
  have eInt (u v l r : ℝ) : IntervalIntegrable (fun t => e (t + u) v) volume l r :=
    bounded_interval_integrable (eMeas u v) _ (fun t => eBound (t + u) v) l r
  have eInt0 (v l r : ℝ) : IntervalIntegrable (fun t => e t v) volume l r := by
    simpa only [add_zero] using eInt 0 v l r
  have eShift (u : ℝ) (hu : 0 ≤ u) :
      (∫ t in a..b, e (t + u) h) ≤ ∫ t in a..b, e t h := by
    rw [intervalIntegral.integral_comp_add_right (fun t => e t h) u]
    have hm := intervalIntegral.integral_mono_interval (show a ≤ a + u by linarith)
      (show a + u ≤ b + u by linarith) le_rfl
      (Filter.Eventually.of_forall (fun t => sq_nonneg ‖F (t + h) - F t‖))
      (eInt0 h a (b + u))
    have hz (t : ℝ) (ht : t ∈ uIcc b (b + u)) : e t h = 0 := by
      rw [uIcc_of_le (show b ≤ b + u by linarith)] at ht
      simp [e, hEnd t ht.1, hEnd (t + h) (by linarith [ht.1])]
    have hend : (∫ t in b..(b + u), e t h) = 0 := by
      rw [intervalIntegral.integral_congr hz, intervalIntegral.integral_zero]
    rw [← intervalIntegral.integral_add_adjacent_intervals (eInt0 h a b) (eInt0 h b _),
      hend, add_zero] at hm
    exact hm
  have hpt (t : ℝ) : e t ((N : ℝ) * h) ≤
      (N : ℝ) * ∑ i ∈ Finset.range N, e (t + (i : ℝ) * h) h := by
    have htel : F (t + (N : ℝ) * h) - F t = ∑ i ∈ Finset.range N,
        (F (t + (i : ℝ) * h + h) - F (t + (i : ℝ) * h)) := by
      have ht := (Finset.sum_range_sub (fun i : ℕ => F (t + (i : ℝ) * h)) N).symm
      simpa only [Nat.cast_zero, zero_mul, add_zero, Nat.cast_add, Nat.cast_one,
        add_mul, one_mul, ← add_assoc] using ht
    dsimp [e]
    rw [htel]
    refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans ?_
    simpa only [Finset.card_range] using
      (sq_sum_le_card_mul_sum_sq (f := fun i : ℕ =>
        ‖F (t + (i : ℝ) * h + h) - F (t + (i : ℝ) * h)‖) (s := Finset.range N))
  have hs : IntervalIntegrable (fun t => ∑ i ∈ Finset.range N, e (t + (i : ℝ) * h) h) volume a b := by
    convert IntervalIntegrable.sum (Finset.range N) (fun i _ => eInt ((i : ℝ) * h) h a b)
      using 1
    ext t
    rw [Finset.sum_apply]
  calc
    _ ≤ ∫ t in a..b, (N : ℝ) * ∑ i ∈ Finset.range N, e (t + (i : ℝ) * h) h :=
      intervalIntegral.integral_mono_on hab (eInt0 _ a b) (hs.const_mul _)
        (fun t _ => hpt t)
    _ = (N : ℝ) * ∑ i ∈ Finset.range N, ∫ t in a..b, e (t + (i : ℝ) * h) h := by
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_finsetSum (fun i _ => eInt _ _ a b)]
    _ ≤ (N : ℝ) * ∑ _i ∈ Finset.range N, ∫ t in a..b, e t h :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => eShift ((i : ℝ) * h)
        (by positivity)) (Nat.cast_nonneg N)
    _ = _ := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      ring

/-- P0088 page 6 before display 20 and Saffari and Vaughan page 25.
Uniform relative window energy up to R over Y bounds the additive
window energy of length R over two on the interior. The edge before
Y over four is a separate term. -/
theorem square_window_interior_transfer {Y R K M : ℝ} (hY : 0 < Y)
    (hR : 0 < R) (hRY : R ≤ Y) (hM : 0 ≤ M)
    (F : ℝ → ℂ) (hF : Measurable F) (hFK : ∀ t, ‖F t‖ ≤ K)
    (hEnd : ∀ t, Y ≤ t → F t = F Y)
    (hRel : ∀ δ : ℝ, 0 < δ → δ ≤ R / Y →
      (∫ t in Y / 4..Y, ‖F (t + δ * t) - F t‖ ^ 2) ≤ M) :
    (∫ t in Y / 4..Y, ‖F (t + R / 2) - F t‖ ^ 2) ≤ 1728 * M := by
  let h := R / 12
  have hh : 0 < h := by dsimp [h]; positivity
  have hAvg := fixed_window_average_le (a := Y / 4) (b := Y) (h := h)
    (by positivity) (by linarith) hh (by dsimp [h]; linarith) F hF hFK hEnd
  have hEq : 3 * h / (Y / 4) = R / Y := by dsimp [h]; field_simp; ring
  rw [hEq] at hAvg
  have hLo : 0 < h / (2 * Y) := by positivity
  have hLe : h / (2 * Y) ≤ R / Y := by
    rw [div_le_div_iff₀ (by positivity) hY]
    dsimp [h]
    nlinarith
  have hMeas : Measurable (fun p : ℝ × ℝ => ‖F (p.2 + p.1 * p.2) - F p.2‖ ^ 2) := by
    fun_prop
  let e := fun δ : ℝ => ∫ t in Y / 4..Y, ‖F (t + δ * t) - F t‖ ^ 2
  have he_m : Measurable e := by
    simp only [e, intervalIntegral.integral_of_le (show Y / 4 ≤ Y by linarith)]
    exact hMeas.stronglyMeasurable.integral_prod_right'.measurable
  have hEbound : ∀ δ : ℝ, ‖e δ‖ ≤ (Y - Y / 4) * (2 * K) ^ 2 := by
    intro δ
    have hY' : Y / 4 ≤ Y := by linarith
    have he0 : 0 ≤ e δ := intervalIntegral.integral_nonneg hY'
      (fun _ _ => sq_nonneg _)
    rw [Real.norm_of_nonneg he0]
    have hpt (t : ℝ) : ‖F (t + δ * t) - F t‖ ^ 2 ≤ (2 * K) ^ 2 := by
      exact pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ _).trans
        (by linarith [hFK (t + δ * t), hFK t])) 2
    have hi : IntervalIntegrable (fun t => ‖F (t + δ * t) - F t‖ ^ 2) volume (Y / 4) Y :=
      bounded_interval_integrable (by fun_prop) _ (fun t => by
        rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hpt t) _ _
    have hb := intervalIntegral.integral_mono_on hY' hi intervalIntegrable_const (fun t _ => hpt t)
    simpa only [e, intervalIntegral.integral_const, smul_eq_mul] using hb
  have hOuter : (∫ δ in h / (2 * Y)..(R / Y), e δ) ≤ (R / Y) * M := by
    have hi := bounded_interval_integrable he_m _ hEbound (h / (2 * Y)) (R / Y)
    calc
      _ ≤ ∫ _δ in h / (2 * Y)..(R / Y), M :=
        intervalIntegral.integral_mono_on hLe hi intervalIntegrable_const
          (fun δ hδ => hRel δ (hLo.trans_le hδ.1) hδ.2)
      _ = (R / Y - h / (2 * Y)) * M := by
        rw [intervalIntegral.integral_const, smul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right (sub_le_self _ hLo.le) hM
  have hinner : (∫ t in Y / 4..Y, ‖F (t + h) - F t‖ ^ 2) ≤ 48 * M := by
    have hg := hAvg.trans (mul_le_mul_of_nonneg_left hOuter (by positivity : 0 ≤ 4 * Y))
    apply (mul_le_mul_iff_right₀ hh).mp
    convert hg using 1
    dsimp [h]
    field_simp
    ring
  have hlong := fixed_window_energy_multiple_le (a := Y / 4) (b := Y) (h := h)
    (by linarith) hh.le F hF hFK hEnd 6
  have h6 : (6 : ℝ) * h = R / 2 := by dsimp [h]; ring
  norm_num only [Nat.cast_ofNat, h6, Nat.reducePow] at hlong
  calc
    _ ≤ (6 : ℝ) ^ 2 * (∫ t in Y / 4..Y, ‖F (t + h) - F t‖ ^ 2) := by simpa only [show (6 : ℝ) ^ 2 = 36 by norm_num] using hlong
    _ ≤ 6 ^ 2 * (48 * M) := mul_le_mul_of_nonneg_left hinner (by norm_num)
    _ = _ := by ring

#print axioms bounded_interval_integrable

end LeanLab.KumchevLiu2007.BlockSplit628
