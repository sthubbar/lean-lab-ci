import LeanLab.Halupczok2012.Split398aMinor
import Mathlib.MeasureTheory.Integral.Prod

/-!
Saffari and Vaughan 1977 page 25 display 6.21 and its use in
Perelli Pintz 1993 page 48 display 24.
https://doi.org/10.1112/jlms/s2-47.1.41
AI wrote the Lean code. Goldbach is open.
-/

namespace LeanLab.Halupczok2012.Split398aMinor

open MeasureTheory Real Set
open scoped Topology

/-- A bounded measurable energy is integrable on a finite interval. -/
private theorem bounded_interval_integrable {g : ℝ → ℝ} (hg : Measurable g)
    (C : ℝ) (hC : ∀ x, ‖g x‖ ≤ C) (a b : ℝ) : IntervalIntegrable g volume a b := by
  apply intervalIntegrable_iff.mpr
  exact IntegrableOn.of_bound (measure_Ioc_lt_top (a := min a b) (b := max a b)) hg.aestronglyMeasurable C
    (Filter.Eventually.of_forall hC)

set_option maxHeartbeats 1200000 in
/-- Saffari and Vaughan 1977 page 25 display 6.21. A fixed increment
on a smaller interval is controlled by an average of relative increments
on an interval that also contains the translated smaller interval. -/
theorem fixed_window_average_on_larger_interval {a b c h K : ℝ}
    (ha : 0 < a) (hab : a ≤ b) (hh : 0 < h) (hbc : b + h ≤ c)
    (F : ℝ → ℂ) (hF : Measurable F) (hFK : ∀ t, ‖F t‖ ≤ K) :
    h * (∫ t in a..b, ‖F (t + h) - F t‖ ^ 2) ≤
      4 * c * (∫ δ in h / (2 * c)..(3 * h / a),
        ∫ t in a..c, ‖F (t + δ * t) - F t‖ ^ 2) := by
  let E : ℝ → ℝ → ℝ := fun t u => ‖F (t + u) - F t‖ ^ 2
  let low : ℝ := h / (2 * c)
  let high : ℝ := 3 * h / a
  let J : ℝ → ℝ := fun x => ∫ δ in low..high, E x (δ * x)
  have hac : a ≤ c := by linarith
  have hc : 0 < c := ha.trans_le hac
  have hlow : 0 < low := by dsimp [low]; positivity
  have hlowhigh : low ≤ high := by
    dsimp [low, high]
    rw [div_le_div_iff₀ (by positivity) ha]
    nlinarith [mul_le_mul_of_nonneg_left hac hh.le]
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
  have hchange {x l r : ℝ} (hx : 0 < x) :
      (∫ u in l..r, E x u) = x * (∫ δ in (l / x)..(r / x), E x (δ * x)) := by
    have he (u : ℝ) : E x (u * x⁻¹ * x) = E x u := by rw [mul_assoc, inv_mul_cancel₀ hx.ne', mul_one]
    have hc := intervalIntegral.integral_comp_mul_right
      (fun δ => E x (δ * x)) (a := l) (b := r) (inv_ne_zero hx.ne')
    simpa only [he, inv_inv, div_eq_mul_inv, smul_eq_mul] using hc
  have hlocal {x l r : ℝ} (hx : x ∈ Icc a c)
      (hl : h ≤ l) (hlr : l ≤ r) (hr : r ≤ 3 * h) :
      (∫ u in l..r, E x u) ≤ c * J x := by
    have hx0 : 0 < x := ha.trans_le hx.1
    have h1 : low ≤ l / x := by
      dsimp [low]
      rw [div_le_div_iff₀ (by positivity) hx0]
      nlinarith [mul_le_mul_of_nonneg_left hx.2 hh.le,
        mul_le_mul_of_nonneg_right hl (show 0 ≤ 2 * c by positivity)]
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
      h * E x h ≤ 2 * c * (J x + J (x + h)) := by
    have hdiff (u : ℝ) :
        E x h ≤ 2 * (E x u + E (x + h) (u - h)) := by
      have he : F (x + u) - F x - (F (x + h + (u - h)) - F (x + h)) =
          F (x + h) - F x := by
        rw [show x + h + (u - h) = x + u by ring]
        abel
      let u₁ := F (x + u) - F x
      let u₂ := F (x + h + (u - h)) - F (x + h)
      have hn := pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le u₁ u₂) 2
      have hs := sq_nonneg (‖u₁‖ - ‖u₂‖)
      rw [show u₁ - u₂ = F (x + h) - F x from he] at hn
      change ‖F (x + h) - F x‖ ^ 2 ≤ 2 * (‖u₁‖ ^ 2 + ‖u₂‖ ^ 2)
      nlinarith
    have hu1 := hEint (measurable_const (a := x)) measurable_id (2 * h) (3 * h)
    have hu2 := hEint (measurable_const (a := x + h))
      (measurable_id.sub (measurable_const (a := h))) (2 * h) (3 * h)
    have hi := intervalIntegral.integral_mono_on (show 2 * h ≤ 3 * h by linarith)
      (intervalIntegrable_const (c := E x h)) ((hu1.add hu2).const_mul 2)
      (fun u _ => hdiff u)
    rw [intervalIntegral.integral_const, smul_eq_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_add hu1 hu2] at hi
    have h1 := hlocal ⟨hx.1, by linarith [hx.2]⟩ (show h ≤ 2 * h by linarith) (show 2 * h ≤ 3 * h by linarith) le_rfl
    have h2 : (∫ u in 2 * h..3 * h, E (x + h) (u - h)) ≤ c * J (x + h) := by
      rw [intervalIntegral.integral_comp_sub_right]
      rw [show (2 * h - h) = h by ring, show (3 * h - h) = 2 * h by ring]
      exact hlocal ⟨hx.1.trans (le_add_of_nonneg_right hh.le), by linarith [hx.2]⟩
        le_rfl (by linarith) (by linarith)
    change (3 * h - 2 * h) * E x h ≤
      2 * ((∫ u in 2 * h..3 * h, E x u) + ∫ u in 2 * h..3 * h, E (x + h) (u - h)) at hi
    linarith
  have hJbase : (∫ t in a..b, J t) ≤ ∫ t in a..c, J t :=
    intervalIntegral.integral_mono_interval le_rfl hab (by linarith)
      (Filter.Eventually.of_forall hJ0) (hJint a c)
  have hJshift : (∫ t in a..b, J (t + h)) ≤ ∫ t in a..c, J t := by
    rw [intervalIntegral.integral_comp_add_right]
    exact intervalIntegral.integral_mono_interval (by linarith) (by linarith) hbc
      (Filter.Eventually.of_forall hJ0) (hJint a c)
  have hJshiftInt := bounded_interval_integrable
    (hJm.comp (measurable_id.add measurable_const)) _ (fun x => hJbd (x + h)) a b
  have hbound := intervalIntegral.integral_mono_on hab
    ((hEint measurable_id measurable_const a b).const_mul h)
    (((hJint a b).add hJshiftInt).const_mul (2 * c))
    haverage
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add (hJint a b) hJshiftInt] at hbound
  have hJswap : (∫ t in a..c, J t) = ∫ δ in low..high, ∫ t in a..c, E t (δ * t) := by
    simp only [J, intervalIntegral.integral_of_le hac, intervalIntegral.integral_of_le hlowhigh]
    exact integral_integral_swap (Integrable.of_bound hJm2.aestronglyMeasurable _
      (Filter.Eventually.of_forall fun v => hEbound v.1 (v.2 * v.1)))
  rw [← hJswap]
  change h * (∫ t in a..b, E t h) ≤
    2 * c * ((∫ t in a..b, J t) + ∫ t in a..b, J (t + h)) at hbound
  calc
    _ ≤ _ := hbound
    _ ≤ 2 * c * ((∫ t in a..c, J t) + ∫ t in a..c, J t) :=
      mul_le_mul_of_nonneg_left (add_le_add hJbase hJshift) (by positivity)
    _ = _ := by ring


open Finset
open scoped Classical ArithmeticFunction.vonMangoldt

set_option maxHeartbeats 1600000 in
/-- Perelli Pintz 1993 page 48 display 24. Apply the relative window
average on dyadic intervals and bound the truncation at Y directly. -/
theorem leaf_B12_proved : StmtB12 := by
  refine ⟨108, by norm_num, ?_⟩
  intro Y h V q _ χ hh hY hV hrel
  have hh0 : 0 < h := by linarith
  have hY1 : 1 ≤ Y := by linarith
  have hY0 : 0 < Y := by linarith
  let d := h / 2
  have hd : 0 < d := by positivity
  let S := kRange 0 (4 * Y)
  let a (n : ℕ) : ℂ := (Λ n : ℂ) * χ (n : ZMod q) - deltaChi χ
  let F (x : ℝ) : ℂ := ∑ n ∈ S, if (n : ℝ) ≤ x then a n else 0
  let K : ℝ := ∑ n ∈ S, ‖a n‖
  have hF : Measurable F := by
    unfold F
    exact Finset.measurable_sum _ fun n _ =>
      Measurable.ite (measurableSet_le measurable_const measurable_id)
        measurable_const measurable_const
  have hFK (x : ℝ) : ‖F x‖ ≤ K := by
    unfold F K
    refine (norm_sum_le _ _).trans (sum_le_sum fun n _ => ?_)
    split_ifs <;> simp
  have hFsum (x w : ℝ) (hw : 0 ≤ w) :
      F (x + w) - F x =
        ∑ n ∈ S.filter (fun n : ℕ => x < (n : ℝ) ∧ (n : ℝ) ≤ x + w), a n := by
    unfold F
    rw [← sum_sub_distrib, sum_filter]
    apply sum_congr rfl
    intro n _
    by_cases hn : (n : ℝ) ≤ x
    · simp [hn, hn.trans (le_add_of_nonneg_right hw), not_lt_of_ge hn]
    · simp [hn, lt_of_not_ge hn]
  have hFshort (x θ : ℝ) (hx : 0 ≤ x) (hθ : 0 ≤ θ)
      (hxθ : x + θ * x ≤ 4 * Y) :
      F (x + θ * x) - F x = shortDelta χ x θ := by
    rw [hFsum x (θ * x) (mul_nonneg hθ hx)]
    unfold shortDelta
    apply sum_congr _ fun _ _ => rfl
    ext n
    simp only [S, mem_filter, Fourier398.window_mem, zero_add]
    constructor
    · exact fun hn => hn.2
    · exact fun hn => ⟨⟨hx.trans_lt hn.1, hn.2.trans hxθ⟩, hn⟩
  have hFwin (x : ℝ) (hx : 0 ≤ x) (hxd : x + d ≤ Y) :
      F (x + d) - F x = winSum Y χ x d := by
    rw [hFsum x d hd.le]
    unfold winSum
    apply sum_congr _ fun _ _ => rfl
    ext n
    simp only [S, mem_filter, Fourier398.window_mem, zero_add]
    constructor
    · rintro ⟨⟨hn, _⟩, hnx, hnd⟩
      exact ⟨⟨hn, hnd.trans hxd⟩, hnx, hnd⟩
    · rintro ⟨⟨hn, hnY⟩, hnx, hnd⟩
      exact ⟨⟨hn, hnY.trans (by linarith)⟩, hnx, hnd⟩
  let E (x : ℝ) : ℝ := ‖F (x + d) - F x‖ ^ 2
  have hE : Measurable E := by dsimp [E]; fun_prop
  have hE0 (x : ℝ) : 0 ≤ E x := sq_nonneg _
  have hEbound (x : ℝ) : ‖E x‖ ≤ (2 * K) ^ 2 := by
    rw [Real.norm_of_nonneg (hE0 x)]
    exact pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ _).trans (by linarith [hFK (x + d), hFK x])) 2
  have hEi : ∀ a b, IntervalIntegrable E volume a b :=
    bounded_interval_integrable hE _ hEbound
  have hblock (M : ℝ) (hM : 50 * h ≤ M) (hMY : M ≤ Y / 2) :
      (∫ x in M..2 * M, E x) ≤ 36 * V := by
    have hM0 : 0 < M := by linarith
    let lo := d / (6 * M)
    let hi := 3 * d / M
    have hlo : 0 ≤ lo := by dsimp [lo]; positivity
    have hhi : lo ≤ hi := by
      dsimp [lo, hi]
      rw [div_le_div_iff₀ (by positivity) hM0]
      nlinarith
    let G (δ : ℝ) : ℝ := ∫ x in M..3 * M, ‖F (x + δ * x) - F x‖ ^ 2
    have hG (δ : ℝ) (hδ : δ ∈ Set.Icc lo hi) : G δ ≤ V := by
      have hδlo : h / (64 * M) ≤ δ := by
        refine le_trans ?_ hδ.1
        dsimp [lo, d]
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith
      have hδhi : δ ≤ 4 * h / M := by
        refine hδ.2.trans ?_
        exact div_le_div_of_nonneg_right (by dsimp [d]; linarith) hM0.le
      have hδ0 := hlo.trans hδ.1
      dsimp only [G]
      rw [intervalIntegral.integral_of_le (by linarith : M ≤ 3 * M), ← integral_Icc_eq_integral_Ioc]
      refine le_trans (le_of_eq (setIntegral_congr_fun measurableSet_Icc fun x hx => ?_))
        (hrel M δ hM hMY hδlo hδhi)
      have hx0 : 0 ≤ x := hM0.le.trans hx.1
      have hxt : δ * x ≤ 9 * d := by
        calc
          _ ≤ hi * (3 * M) := mul_le_mul hδ.2 hx.2 hx0 (hlo.trans hhi)
          _ = _ := by dsimp [hi]; field_simp; norm_num
      rw [hFshort x δ hx0 hδ0 (by dsimp [d] at hxt; linarith [hx.2])]
    have hGmeas : Measurable G := by
      have he : Measurable (fun p : ℝ × ℝ => ‖F (p.2 + p.1 * p.2) - F p.2‖ ^ 2) := by fun_prop
      dsimp only [G]
      simp_rw [intervalIntegral.integral_of_le (by linarith : M ≤ 3 * M)]
      exact he.stronglyMeasurable.integral_prod_right'.measurable
    have hGint : IntervalIntegrable G volume lo hi := by
      refine bounded_interval_integrable hGmeas ((3 * M - M) * (2 * K) ^ 2) (fun δ => ?_) _ _
      dsimp only [G]
      rw [mul_comm (3 * M - M), ← abs_of_nonneg (show 0 ≤ 3 * M - M by linarith)]
      apply intervalIntegral.norm_integral_le_of_norm_le_const
      intro x _
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ _).trans
        (by linarith [hFK (x + δ * x), hFK x])) 2
    have hGavg : (∫ δ in lo..hi, G δ) ≤ (3 * d / M) * V := by
      have hmono := intervalIntegral.integral_mono_on hhi hGint intervalIntegrable_const hG
      rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
      exact hmono.trans (mul_le_mul_of_nonneg_right (by dsimp [hi]; linarith) hV)
    have hav := fixed_window_average_on_larger_interval
      (a := M) (b := 2 * M) (c := 3 * M) (h := d) hM0 (by linarith) hd
      (by dsimp [d]; linarith) F hF hFK
    have hav' : d * (∫ x in M..2 * M, E x) ≤ 4 * (3 * M) * ∫ δ in lo..hi, G δ := by
      simpa only [lo, hi, G, E, show (2 : ℝ) * (3 * M) = 6 * M by ring] using hav
    apply (mul_le_mul_iff_right₀ hd).mp
    refine hav'.trans ((mul_le_mul_of_nonneg_left hGavg (by positivity)).trans_eq ?_)
    field_simp
    ring
  let r := Y / (100 * h)
  have hr1 : 1 ≤ r := (one_le_div (by positivity)).mpr hY
  let n := Nat.log 2 ⌊r⌋₊
  have hnlo : (2 : ℝ) ^ n ≤ r :=
    (by exact_mod_cast Nat.pow_log_le_self 2 (by have := (Nat.one_le_floor_iff r).mpr hr1; omega :
      ⌊r⌋₊ ≠ 0) : (2 : ℝ) ^ n ≤ (⌊r⌋₊ : ℝ)).trans (Nat.floor_le (by linarith))
  have hnhi : r < (2 : ℝ) ^ (n + 1) := by
    have h : r < ((2 ^ (n + 1) : ℕ) : ℝ) :=
      Nat.lt_of_floor_lt (Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) ⌊r⌋₊)
    exact_mod_cast h
  let b (j : ℕ) := Y / (2 : ℝ) ^ j
  have hb0 : b 0 = Y := by simp [b]
  have hbStep (j : ℕ) : b j = 2 * b (j + 1) := by
    dsimp [b]
    rw [pow_succ]
    field_simp
  have hbn : b (n + 1) ≤ 100 * h := by
    dsimp [b]
    exact (div_le_iff₀ (by positivity)).mpr
      (by have := (div_lt_iff₀ (by positivity : 0 < 100 * h)).mp hnhi; linarith)
  have hbBand (j : ℕ) (hj : j < n + 1) : 50 * h ≤ b (j + 1) ∧ b (j + 1) ≤ Y / 2 := by
    constructor
    · have hs : (2 : ℝ) ^ j ≤ (2 : ℝ) ^ n := pow_le_pow_right₀ (by norm_num) (by omega)
      dsimp [b]
      rw [pow_succ, le_div_iff₀ (by positivity)]
      have hN' := (le_div_iff₀ (by positivity : 0 < 100 * h)).mp (hs.trans hnlo)
      nlinarith
    · dsimp [b]
      exact div_le_div_of_nonneg_left hY0.le (by norm_num)
        (by simpa only [pow_one] using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega : 1 ≤ j + 1))
  have hwhole : (∫ x in 100 * h..Y, E x) ≤ (n + 1 : ℝ) * (36 * V) := by
    have hsplit := intervalIntegral.sum_integral_adjacent_intervals (a := b) (n := n + 1)
      (fun j _ => hEi (b j) (b (j + 1)))
    have heq : (∑ j ∈ range (n + 1), ∫ x in b (j + 1)..b j, E x) = ∫ x in b (n + 1)..b 0, E x := by
      calc
        _ = ∑ j ∈ range (n + 1), -(∫ x in b j..b (j + 1), E x) :=
          sum_congr rfl fun j _ => intervalIntegral.integral_symm (b j) (b (j + 1))
        _ = _ := by rw [sum_neg_distrib, hsplit, intervalIntegral.integral_symm (b 0) (b (n + 1))]
    rw [hb0] at heq
    calc
      _ ≤ ∫ x in b (n + 1)..Y, E x :=
        intervalIntegral.integral_mono_interval hbn hY le_rfl
          (Filter.Eventually.of_forall hE0) (hEi _ _)
      _ ≤ ∑ _j ∈ range (n + 1), 36 * V := by
        rw [← heq]
        exact sum_le_sum fun j hj => by
          conv_lhs => rw [hbStep j]
          exact hblock _ (hbBand j (mem_range.mp hj)).1 (hbBand j (mem_range.mp hj)).2
      _ = _ := by rw [sum_const, nsmul_eq_mul, card_range]; push_cast; rfl
  have hLY : 1 ≤ Real.log Y := by
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos 1) ((show Real.exp 1 ≤ 3 by linarith [Real.exp_one_lt_d9]).trans (by linarith))
  have hnlog : (n : ℝ) + 1 ≤ 3 * Real.log Y := by
    have hrY : r ≤ Y := div_le_self hY0.le (by linarith)
    have hL := Real.log_le_log (show (0 : ℝ) < 2 ^ n by positivity) (hnlo.trans hrY)
    rw [Real.log_pow] at hL
    have h2 : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
    nlinarith [mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  let W (x : ℝ) := ‖winSum Y χ x d‖ ^ 2
  let Cw := (d + 1) * (Real.log Y + 1)
  have hWm : Measurable W := by
    unfold W winSum
    apply Measurable.pow_const
    apply Measurable.norm
    simp_rw [sum_filter]
    exact Finset.measurable_sum _ fun n _ =>
      Measurable.ite ((measurableSet_lt measurable_id measurable_const).inter
        (measurableSet_le measurable_const (measurable_id.add_const d)))
        measurable_const measurable_const
  have hWi : ∀ a b, IntervalIntegrable W volume a b := by
    refine bounded_interval_integrable hWm (Cw ^ 2) (fun x => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) (win_norm_le Y χ x d hY1 hd.le) 2
  let t := max (100 * h) (Y - d)
  have htl : 100 * h ≤ t := le_max_left _ _
  have htY : t ≤ Y := max_le hY (by linarith)
  have hWmain : (∫ x in 100 * h..t, W x) ≤ ∫ x in 100 * h..Y, E x := by
    by_cases hcase : 100 * h ≤ Y - d
    · have ht : t = Y - d := max_eq_right hcase
      have he : (∫ x in 100 * h..t, W x) = ∫ x in 100 * h..t, E x := by
        apply intervalIntegral.integral_congr
        intro x hx
        rw [uIcc_of_le htl] at hx
        have hx0 : 0 ≤ x := by linarith [hx.1]
        have hxd : x + d ≤ Y := by linarith [hx.2, ht]
        simp only [W, E, hFwin x hx0 hxd]
      rw [he]
      exact intervalIntegral.integral_mono_interval le_rfl htl htY
        (Filter.Eventually.of_forall hE0) (hEi _ _)
    · have ht : t = 100 * h := max_eq_left (le_of_not_ge hcase)
      rw [ht, intervalIntegral.integral_same]
      exact intervalIntegral.integral_nonneg hY (fun x _ => hE0 x)
  have hWedge : (∫ x in t..Y, W x) ≤ 4 * h ^ 3 * Real.log Y ^ 2 := by
    rw [intervalIntegral.integral_of_le htY, ← integral_Icc_eq_integral_Ioc]
    refine (win_int_le Y χ t Y d hY1 hd.le htY).trans ?_
    have hCw : Cw ≤ 2 * h * Real.log Y := by
      calc
        _ ≤ h * (2 * Real.log Y) := mul_le_mul (by dsimp [d]; linarith)
          (by linarith) (by positivity) hh0.le
        _ = _ := by ring
    have hedge : Y - t ≤ h := by
      have := le_max_right (100 * h) (Y - d)
      dsimp [d, t] at *
      linarith
    calc
      _ ≤ (2 * h * Real.log Y) ^ 2 * h := by
        exact mul_le_mul (pow_le_pow_left₀ (by positivity) hCw 2)
          hedge (by linarith) (by positivity)
      _ = _ := by ring
  change (∫ x in Set.Icc (100 * h) Y, W x) ≤ 108 * Real.log Y * V + 108 * h ^ 3 * Real.log Y ^ 2
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hY,
    ← intervalIntegral.integral_add_adjacent_intervals (hWi _ _) (hWi _ _)]
  calc
    _ ≤ ((n : ℝ) + 1) * (36 * V) + 4 * h ^ 3 * Real.log Y ^ 2 :=
      add_le_add (hWmain.trans hwhole) hWedge
    _ ≤ (3 * Real.log Y) * (36 * V) + 108 * h ^ 3 * Real.log Y ^ 2 := by gcongr; norm_num
    _ = _ := by ring

end LeanLab.Halupczok2012.Split398aMinor
