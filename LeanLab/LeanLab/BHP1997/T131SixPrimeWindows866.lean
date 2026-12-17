/-
P0069 pages 24 and 42. Sum the window estimate for the last prime in C5.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.BHP1997.T131C5Boundary866
import LeanLab.BHP1997.T131PrimeWindow866
import LeanLab.BHP1997.Decomp312c

namespace LeanLab.BHP1997.T131SixPrimeWindows866

open Filter Decomp312c

/-- P0069 pages 24 and 42. Summing the counts in the windows for the
last prime replaces them by a reciprocal-product sum, with an error
bounded by the reciprocal mass of the first five factors. -/
theorem final_prime_windows_sum_error {ι : Type*} {a : ℝ} (ha : 0 < a) (A : ℝ) :
    ∃ C X : ℝ, 0 ≤ C ∧ ∀ x : ℝ, X ≤ x → ∀ (S : Finset ι) (m : ι → ℝ),
      (∀ i ∈ S, 0 < m i) →
      (∀ i ∈ S, x ^ a ≤ (x - referenceWidth x) / m i) →
      |(∑ i ∈ S, (((Finset.Ioc ⌊(x - referenceWidth x) / m i⌋₊ ⌊x / m i⌋₊).filter
          Nat.Prime).card : ℝ)) -
        referenceWidth x * ∑ i ∈ S, 1 / (m i * Real.log (x / m i))| ≤
        C * referenceWidth x * Real.log x ^ (-A) * ∑ i ∈ S, 1 / m i := by
  obtain ⟨C, T, hC, hT⟩ := T131PrimeWindow866.last_prime_window_error ha A
  refine ⟨C, max T 2, hC, fun x hx S m hm hscale => ?_⟩
  have hx0 : 0 < x := lt_of_lt_of_le (by norm_num) ((le_max_right _ _).trans hx)
  let y := referenceWidth x
  let count (i : ι) : ℝ :=
    ((Finset.Ioc ⌊(x - y) / m i⌋₊ ⌊x / m i⌋₊).filter Nat.Prime).card
  let model (i : ι) := y * (1 / (m i * Real.log (x / m i)))
  change |(∑ i ∈ S, count i) - y * ∑ i ∈ S, 1 / (m i * Real.log (x / m i))| ≤
    C * y * Real.log x ^ (-A) * ∑ i ∈ S, 1 / m i
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]
  change |∑ i ∈ S, (count i - model i)| ≤ _
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i hi => ?_)
  have hmi := hm i hi
  have hU : (x - y) / m i ≤ x / m i :=
    div_le_div_of_nonneg_right (sub_le_self x (referenceWidth_pos hx0).le) hmi.le
  have heq : x / m i - (x - y) / m i = (x / m i) *
      Real.exp (-3 * Real.log x ^ (1 / 3 : ℝ)) := by
    dsimp [y, referenceWidth]
    ring
  have hx1 : 1 < x := lt_of_lt_of_le (by norm_num) ((le_max_right T 2).trans hx)
  have hv1 : 1 < x / m i := (Real.one_lt_rpow hx1 ha).trans_le ((hscale i hi).trans hU)
  have hvL := (Real.log_pos hv1).ne'
  have hc := hT x ((le_max_left _ _).trans hx) ((x - y) / m i) (x / m i)
    (hscale i hi) hU heq.le
  have hmEq : (x / m i - (x - y) / m i) / Real.log (x / m i) = model i := by
    dsimp [model]
    field_simp [hmi.ne', hvL]
    ring
  rw [hmEq] at hc
  change |count i - model i| ≤ _ at hc
  exact hc.trans_eq (by dsimp [y, referenceWidth]; ring)

/-- P0069 pages 24 and 42. Imposing the order on the last prime changes
its count only if its lower order cutoff crosses the reference window. -/
theorem final_prime_window_order_loss {x y : ℝ} {m k : ℕ} (hy : 0 ≤ y)
    (hyx : y ≤ x) (hm : 0 < m) (hmy : (m : ℝ) ≤ y) :
    let L := ⌊x - y⌋₊ / m
    let U := ⌊x⌋₊ / m
    let n : ℝ := ((Finset.Ioc L U).filter Nat.Prime).card
    let n' : ℝ := ((Finset.Ioc (max L (k - 1)) U).filter Nat.Prime).card
    0 ≤ n - n' ∧ n - n' ≤ if x - y ≤ (m : ℝ) * k then 2 * y / m else 0 := by
  let L := ⌊x - y⌋₊ / m
  let U := ⌊x⌋₊ / m
  let S := (Finset.Ioc L U).filter Nat.Prime
  let S' := (Finset.Ioc (max L (k - 1)) U).filter Nat.Prime
  change 0 ≤ (S.card : ℝ) - S'.card ∧
    (S.card : ℝ) - S'.card ≤ if x - y ≤ (m : ℝ) * k then 2 * y / m else 0
  have hsub : S' ⊆ S := by
    apply Finset.filter_subset_filter
    intro p hp
    obtain ⟨hl, hu⟩ := Finset.mem_Ioc.mp hp
    exact Finset.mem_Ioc.mpr ⟨(le_max_left _ _).trans_lt hl, hu⟩
  refine ⟨sub_nonneg.mpr (by exact_mod_cast Finset.card_le_card hsub), ?_⟩
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hL : L = ⌊(x - y) / (m : ℝ)⌋₊ := (Nat.floor_div_natCast _ _).symm
  have hU : U = ⌊x / (m : ℝ)⌋₊ := (Nat.floor_div_natCast _ _).symm
  by_cases h : x - y ≤ (m : ℝ) * k
  · rw [ite_eq_left h]
    have hLU : L ≤ U := by
      rw [hL, hU]
      exact Nat.floor_mono (div_le_div_of_nonneg_right (sub_le_self x hy) hm0.le)
    have hc : (S.card : ℝ) ≤ (U : ℝ) - (L : ℝ) := by
      have hcard : S.card ≤ U - L := by
        rw [← Nat.card_Ioc]
        exact Finset.card_filter_le ..
      simpa only [Nat.cast_sub hLU] using (Nat.cast_le.mpr hcard : (S.card : ℝ) ≤ (↑(U - L) : ℝ))
    have hu : (U : ℝ) ≤ x / (m : ℝ) := by
      rw [hU]
      exact Nat.floor_le (div_nonneg (hy.trans hyx) hm0.le)
    have hl : (x - y) / (m : ℝ) < (L : ℝ) + 1 := by
      rw [hL]
      exact Nat.lt_floor_add_one _
    have hdiff : x / (m : ℝ) - (x - y) / (m : ℝ) = y / (m : ℝ) := by ring
    have hsize : 1 ≤ y / (m : ℝ) := (le_div_iff₀ hm0).mpr (by simpa using hmy)
    have hcard0 : 0 ≤ (S'.card : ℝ) := Nat.cast_nonneg _
    rw [mul_div_assoc]
    linarith
  · rw [ite_eq_right h]
    have hkL : k ≤ L := by
      rw [hL]
      apply Nat.le_floor
      apply (le_div_iff₀ hm0).2
      rw [mul_comm]
      exact (lt_of_not_ge h).le
    have he : S' = S := by
      change (Finset.Ioc (max L (k - 1)) U).filter Nat.Prime =
        (Finset.Ioc L U).filter Nat.Prime
      rw [max_eq_left ((Nat.sub_le _ _).trans hkL)]
    rw [he, sub_self]



/-- P0069 page 24 below display 4.2. At its reference width, the reciprocal
mass in each clipped fifth-factor band saves every power of the logarithm. -/
theorem final_prime_order_band_log_saving {a : ℝ} (ha : 0 < a) (A : ℝ) :
    ∃ X : ℝ, ∀ x : ℝ, X ≤ x → ∀ m : ℝ, 0 < m → x ^ a ≤ Real.sqrt (x / m) →
      ∀ S : Finset ℕ, (∀ n ∈ S,
        x - referenceWidth x ≤ m * (n : ℝ) ^ 2 ∧ m * (n : ℝ) ^ 2 ≤ x) →
      ∑ n ∈ S, (1 : ℝ) / n ≤ 4 * Real.log x ^ (-A) := by
  have hroot : Tendsto (fun x : ℝ => Real.log x ^ (1 / 3 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num)).comp Real.tendsto_log_atTop
  have he := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (3 * A) 3 (by norm_num)).comp hroot
  have hexp : ∀ᶠ x : ℝ in atTop,
      Real.log x ^ A * Real.exp (-3 * Real.log x ^ (1 / 3 : ℝ)) ≤ 1 := by
    filter_upwards [he.eventually (ge_mem_nhds zero_lt_one),
      eventually_gt_atTop (1 : ℝ)] with x hx hx1
    change (Real.log x ^ (1 / 3 : ℝ)) ^ (3 * A) * Real.exp (-3 * Real.log x ^ (1 / 3 : ℝ)) ≤ 1 at hx
    rwa [← Real.rpow_mul (Real.log_nonneg hx1.le),
      show (1 / 3 : ℝ) * (3 * A) = A by ring] at hx
  obtain ⟨X, hX⟩ := eventually_atTop.mp (hexp.and ((isLittleO_log_rpow_rpow_atTop A ha).bound
    zero_lt_one))
  refine ⟨max X 3, fun x hx m hm hmlo S hS => ?_⟩
  have hx3 : 3 ≤ x := (le_max_right _ _).trans hx
  have hx0 : 0 < x := by linarith
  have hlog := Real.log_pos (show 1 < x by linarith)
  have hlogpow := Real.rpow_pos_of_pos hlog A
  have hxp := Real.rpow_pos_of_pos hx0 a
  obtain ⟨hE, hA⟩ := hX x ((le_max_left _ _).trans hx)
  have hE' : referenceWidth x / x ≤ Real.log x ^ (-A) := by
    rw [referenceWidth, mul_comm x, mul_div_cancel_right₀ _ hx0.ne',
      Real.rpow_neg hlog.le, ← one_div, le_div_iff₀ hlogpow, mul_comm]
    exact hE
  have hA' : 1 / Real.sqrt (x / m) ≤ Real.log x ^ (-A) := by
    have hp : Real.log x ^ A ≤ x ^ a := by
      simpa only [one_mul, Real.norm_of_nonneg hlogpow.le, Real.norm_of_nonneg hxp.le] using hA
    rw [Real.rpow_neg hlog.le, ← one_div]
    exact one_div_le_one_div_of_le hlogpow (hp.trans hmlo)
  have h := LeanLab.BHP1997.T131C5Boundary866.last_factor_clip_reciprocal_sum
    hx0 (referenceWidth_pos hx0).le (referenceWidth_lt_half_x hx3).le hm S hS
  rw [show 2 / Real.sqrt (x / m) = 2 * (1 / Real.sqrt (x / m)) by ring] at h
  linarith


/-- P0069 pages 24 and 42. A logarithmic bound on the reciprocal mass of the
first four factors transfers the clipped fifth-factor saving to the full sum. -/
theorem final_prime_order_band_sum_log_saving {ι : Type*} {a : ℝ} (ha : 0 < a) (A : ℝ) :
    ∃ X : ℝ, ∀ x : ℝ, X ≤ x → ∀ (R : Finset ι) (m : ι → ℝ) (S : ι → Finset ℕ) (D : ℝ),
      (∀ t ∈ R, 0 < m t) →
      (∑ t ∈ R, 1 / m t) ≤ D * Real.log x ^ (4 : ℝ) →
      (∀ t ∈ R, ∀ n ∈ S t, x ^ a ≤ (n : ℝ) ∧
        x - referenceWidth x ≤ m t * (n : ℝ) ^ 2 ∧ m t * (n : ℝ) ^ 2 ≤ x) →
      ∑ t ∈ R, ∑ n ∈ S t, (1 : ℝ) / (m t * n) ≤ 4 * D * Real.log x ^ (-A) := by
  obtain ⟨X, hX⟩ := final_prime_order_band_log_saving ha (A + 4)
  refine ⟨max X 2, fun x hx R m S D hm hR hS => ?_⟩
  have hx1 : 1 < x := (show (1 : ℝ) < 2 by norm_num).trans_le ((le_max_right _ _).trans hx)
  have hx0 := zero_lt_one.trans hx1
  have hL := Real.log_pos hx1
  have hsmall (t : ι) (ht : t ∈ R) : ∑ n ∈ S t, (1 : ℝ) / n ≤
      4 * Real.log x ^ (-(A + 4)) := by
    by_cases he : (S t).Nonempty
    · obtain ⟨n, hn⟩ := he
      have hz : (n : ℝ) ≤ Real.sqrt (x / m t) := by
        rw [← sq_le_sq₀ (Nat.cast_nonneg _) (Real.sqrt_nonneg _),
          Real.sq_sqrt (div_nonneg hx0.le (hm t ht).le), le_div_iff₀ (hm t ht), mul_comm]
        exact (hS t ht n hn).2.2
      exact hX x ((le_max_left _ _).trans hx) (m t) (hm t ht)
        ((hS t ht n hn).1.trans hz) (S t) (fun n hn => (hS t ht n hn).2)
    · rw [Finset.not_nonempty_iff_eq_empty.mp he, Finset.sum_empty]
      positivity
  calc
    _ = ∑ t ∈ R, (1 / m t) * ∑ n ∈ S t, (1 : ℝ) / n := by
      apply Finset.sum_congr rfl
      intro t _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro n _
      rw [one_div_mul_one_div]
    _ ≤ ∑ t ∈ R, (1 / m t) * (4 * Real.log x ^ (-(A + 4))) :=
      Finset.sum_le_sum fun t ht => mul_le_mul_of_nonneg_left (hsmall t ht)
        (one_div_nonneg.mpr (hm t ht).le)
    _ ≤ (D * Real.log x ^ (4 : ℝ)) * (4 * Real.log x ^ (-(A + 4))) := by
      rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right hR (by positivity)
    _ = _ := by
      rw [show (D * Real.log x ^ (4 : ℝ)) * (4 * Real.log x ^ (-(A + 4))) =
        4 * D * (Real.log x ^ (4 : ℝ) * Real.log x ^ (-(A + 4))) by ring,
        ← Real.rpow_add hL, show (4 : ℝ) + -(A + 4) = -A by ring]


/-- P0069 pages 24 and 42. For prefix products bounded by the reference
width, the total number removed by the final ordering condition is negligible
at every power of the logarithm. -/
theorem final_prime_window_order_total_loss {ι : Type*} {a : ℝ} (ha : 0 < a) (A : ℝ) :
    ∃ X : ℝ, ∀ x : ℝ, X ≤ x → ∀ (R : Finset ι) (m : ι → ℕ) (S : ι → Finset ℕ) (D : ℝ),
      (∀ t ∈ R, 0 < m t) → (∑ t ∈ R, 1 / (m t : ℝ)) ≤ D * Real.log x ^ (4 : ℝ) →
      (∀ t ∈ R, ∀ n ∈ S t, x ^ a ≤ (n : ℝ) ∧ (m t : ℝ) * (n : ℝ) ^ 2 ≤ x ∧
        ((m t * n : ℕ) : ℝ) ≤ referenceWidth x) →
      let uncut (t : ι) (n : ℕ) : ℝ :=
        ((Finset.Ioc (⌊x - referenceWidth x⌋₊ / (m t * n)) (⌊x⌋₊ / (m t * n))).filter Nat.Prime).card
      let cut (t : ι) (n : ℕ) : ℝ :=
        ((Finset.Ioc (max (⌊x - referenceWidth x⌋₊ / (m t * n)) (n - 1))
          (⌊x⌋₊ / (m t * n))).filter Nat.Prime).card
      ∑ t ∈ R, ∑ n ∈ S t, (uncut t n - cut t n) ≤
        8 * D * referenceWidth x * Real.log x ^ (-A) := by
  obtain ⟨X, hX⟩ := final_prime_order_band_sum_log_saving (ι := ι) ha A
  refine ⟨max X 3, fun x hx R m S D hm hR hS => ?_⟩
  intro uncut cut
  have hx3 : 3 ≤ x := (le_max_right _ _).trans hx
  have hx0 : 0 < x := by linarith
  let y := referenceWidth x
  have hy : 0 ≤ y := (referenceWidth_pos hx0).le
  have hyx : y ≤ x := referenceWidth_le_x (by linarith)
  let bad (t : ι) := (S t).filter (fun n : ℕ => x - y ≤ (m t : ℝ) * (n : ℝ) ^ 2)
  have hb (t : ι) (ht : t ∈ R) (n : ℕ) (hn : n ∈ bad t) :
      x ^ a ≤ (n : ℝ) ∧ x - y ≤ (m t : ℝ) * (n : ℝ) ^ 2 ∧ (m t : ℝ) * (n : ℝ) ^ 2 ≤ x := by
    have ⟨hnS, hnC⟩ := Finset.mem_filter.mp hn
    exact ⟨(hS t ht n hnS).1, hnC, (hS t ht n hnS).2.1⟩
  have hsum := hX x ((le_max_left _ _).trans hx) R (fun t => (m t : ℝ)) bad D
    (fun t ht => by exact_mod_cast hm t ht) hR hb
  have hpoint (t : ι) (ht : t ∈ R) (n : ℕ) (hn : n ∈ S t) :
      uncut t n - cut t n ≤ if x - y ≤ (m t : ℝ) * (n : ℝ) ^ 2 then
        2 * y * (1 / ((m t : ℝ) * n)) else 0 := by
    have hn0 : 0 < n := by
      have h := (Real.rpow_pos_of_pos hx0 a).trans_le (hS t ht n hn).1
      exact_mod_cast h
    have hz := (final_prime_window_order_loss (k := n) hy hyx (Nat.mul_pos (hm t ht) hn0)
      (hS t ht n hn).2.2).2
    change uncut t n - cut t n ≤ if x - y ≤ ((m t * n : ℕ) : ℝ) * n then
      2 * y / ((m t * n : ℕ) : ℝ) else 0 at hz
    rw [Nat.cast_mul, show (m t : ℝ) * n * n = (m t : ℝ) * (n : ℝ) ^ 2 by ring, div_eq_mul_one_div] at hz
    exact hz
  calc
    _ ≤ ∑ t ∈ R, ∑ n ∈ S t, if x - y ≤ (m t : ℝ) * (n : ℝ) ^ 2 then
        2 * y * (1 / ((m t : ℝ) * n)) else 0 :=
      Finset.sum_le_sum fun t ht => Finset.sum_le_sum fun n hn => hpoint t ht n hn
    _ = (2 * y) * ∑ t ∈ R, ∑ n ∈ bad t, 1 / ((m t : ℝ) * n) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro t _
      rw [← Finset.sum_filter, Finset.mul_sum]
    _ ≤ (2 * y) * (4 * D * Real.log x ^ (-A)) := mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = _ := by dsimp [y]; ring

/-- P0069 page 42. The five-factor tuple sums can be grouped by the
first four factors, with the fifth coordinate summed in each fibre. -/
theorem sum_c5_group_by_prefix (T : Finset (Fin 5 → ℕ)) (F : (Fin 5 → ℕ) → ℝ) :
    let head (p : Fin 5 → ℕ) := fun i : Fin 4 => p i.castSucc
    let last (p : Fin 5 → ℕ) := p (Fin.last 4)
    (∑ p ∈ T, F p) = ∑ t ∈ T.image head,
      ∑ n ∈ (T.filter (fun p => head p = t)).image last, F (Fin.snoc t n) := by
  classical
  intro head last
  rw [← Finset.sum_fiberwise_of_maps_to (g := head) (t := T.image head)
    (fun p hp => Finset.mem_image_of_mem head hp) F]
  apply Finset.sum_congr rfl
  intro t ht
  have hinj : Set.InjOn last (↑(T.filter (fun p => head p = t))) := by
    intro p hp q hq h
    have e := (Finset.mem_filter.mp hp).2.trans (Finset.mem_filter.mp hq).2.symm
    funext i
    exact Fin.lastCases h (fun j => congrFun e j) i
  rw [Finset.sum_image hinj]
  apply Finset.sum_congr rfl
  intro p hp
  rw [← (Finset.mem_filter.mp hp).2]
  change F p = F (Fin.snoc (Fin.init p) (p (Fin.last 4)))
  rw [Fin.snoc_init_self]


/-- P0069 pages 24 and 42. The ordered prime completion counts are
approximated by the reciprocal-product main term with arbitrary log saving. -/
theorem c5_ordered_prime_completion_error {a : ℝ} (ha : 0 < a) (A D₄ D₅ : ℝ)
    (h₄ : 0 ≤ D₄) (h₅ : 0 ≤ D₅) :
    ∃ C X : ℝ, 0 ≤ C ∧ ∀ x : ℝ, X ≤ x → ∀ T : Finset (Fin 5 → ℕ),
      let m (p : Fin 5 → ℕ) := ∏ i, p i
      (∀ p ∈ T, ∀ i, 0 < p i) →
      (∀ p ∈ T, x ^ a ≤ (p (Fin.last 4) : ℝ) ∧
        (m p : ℝ) * (p (Fin.last 4) : ℝ) ≤ x ∧
        (m p : ℝ) ≤ referenceWidth x ∧ x ^ a ≤ (x - referenceWidth x) / (m p : ℝ)) →
      (∑ t ∈ T.image (fun p => Fin.init p), 1 / (∏ i, (t i : ℝ))) ≤ D₄ * Real.log x ^ (4 : ℝ) →
      (∑ p ∈ T, 1 / (m p : ℝ)) ≤ D₅ * Real.log x ^ (5 : ℝ) →
      |(∑ p ∈ T, (((Finset.Ioc (max (⌊x - referenceWidth x⌋₊ / m p) (p (Fin.last 4) - 1))
        (⌊x⌋₊ / m p)).filter Nat.Prime).card : ℝ)) -
        referenceWidth x * ∑ p ∈ T, 1 / ((m p : ℝ) * Real.log (x / (m p : ℝ)))| ≤
          C * referenceWidth x * Real.log x ^ (-A) := by
  obtain ⟨C, X₁, hC, hX₁⟩ := final_prime_windows_sum_error (ι := Fin 5 → ℕ) ha (A + 5)
  obtain ⟨X₂, hX₂⟩ := final_prime_window_order_total_loss (ι := Fin 4 → ℕ) ha A
  refine ⟨8 * D₄ + C * D₅, max (max X₁ X₂) 3, by positivity, fun x hx T => ?_⟩
  intro m hpositive hfactor hsum₄ hsum₅
  have hx12 : max X₁ X₂ ≤ x := (le_max_left _ _).trans hx
  have hx3 : 3 ≤ x := (le_max_right _ _).trans hx
  have hx0 : 0 < x := by linarith
  have hlog := Real.log_pos (show 1 < x by linarith)
  let y := referenceWidth x
  have hy : 0 ≤ y := (referenceWidth_pos hx0).le
  have hyx : y ≤ x := referenceWidth_le_x (by linarith)
  have hm (p : Fin 5 → ℕ) (hp : p ∈ T) : 0 < m p :=
    Finset.prod_pos fun i _ => hpositive p hp i
  let uncut (p : Fin 5 → ℕ) : ℝ :=
    ((Finset.Ioc (⌊x - y⌋₊ / m p) (⌊x⌋₊ / m p)).filter Nat.Prime).card
  let cut (p : Fin 5 → ℕ) : ℝ :=
    ((Finset.Ioc (max (⌊x - y⌋₊ / m p) (p (Fin.last 4) - 1)) (⌊x⌋₊ / m p)).filter Nat.Prime).card
  let model := y * ∑ p ∈ T, 1 / ((m p : ℝ) * Real.log (x / (m p : ℝ)))
  have hmodel : |(∑ p ∈ T, uncut p) - model| ≤ C * D₅ * y * Real.log x ^ (-A) := by
    have he := hX₁ x ((le_max_left _ _).trans hx12) T (fun p => (m p : ℝ))
      (fun p hp => by exact_mod_cast hm p hp) (fun p hp => (hfactor p hp).2.2.2)
    simp only [Nat.floor_div_natCast] at he
    change |(∑ p ∈ T, uncut p) - model| ≤ C * y * Real.log x ^ (-(A + 5)) *
      ∑ p ∈ T, 1 / (m p : ℝ) at he
    refine he.trans ((mul_le_mul_of_nonneg_left hsum₅ (by positivity)).trans_eq ?_)
    rw [show C * y * Real.log x ^ (-(A + 5)) * (D₅ * Real.log x ^ (5 : ℝ)) =
      C * D₅ * y * (Real.log x ^ (-(A + 5)) * Real.log x ^ (5 : ℝ)) by ring,
      ← Real.rpow_add hlog, show -(A + 5) + (5 : ℝ) = -A by ring]
  let R := T.image (fun p => Fin.init p)
  let S (t : Fin 4 → ℕ) := (T.filter (fun p => Fin.init p = t)).image (fun p => p (Fin.last 4))
  let m₄ (t : Fin 4 → ℕ) := ∏ i, t i
  have hR₄ (t : Fin 4 → ℕ) (ht : t ∈ R) : 0 < m₄ t := by
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp ht
    exact Finset.prod_pos fun i _ => hpositive p hp i.castSucc
  have hR₅ (t : Fin 4 → ℕ) (n : ℕ) (hn : n ∈ S t) : Fin.snoc t n ∈ T := by
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hn
    have ⟨hp₁, hp₂⟩ := Finset.mem_filter.mp hp
    rwa [← hp₂, Fin.snoc_init_self]
  have hsplit (t : Fin 4 → ℕ) (n : ℕ) : m (Fin.snoc t n) = m₄ t * n := by
    change (∏ i, Fin.snoc t n i) = m₄ t * n
    rw [Fin.prod_univ_castSucc]
    simp only [m₄, Fin.snoc_castSucc, Fin.snoc_last]
  have hRfac (t : Fin 4 → ℕ) (_ : t ∈ R) (n : ℕ) (hn : n ∈ S t) :
      x ^ a ≤ (n : ℝ) ∧ (m₄ t : ℝ) * (n : ℝ) ^ 2 ≤ x ∧
        ((m₄ t * n : ℕ) : ℝ) ≤ y := by
    have h := hfactor (Fin.snoc t n) (hR₅ t n hn)
    rw [hsplit, Fin.snoc_last, Nat.cast_mul] at h
    refine ⟨h.1, ?_, by simpa only [Nat.cast_mul, y] using h.2.2.1⟩
    nlinarith only [h.2.1]
  have hRsum : (∑ t ∈ R, 1 / (m₄ t : ℝ)) ≤ D₄ * Real.log x ^ (4 : ℝ) := by
    simpa only [m₄, Nat.cast_prod] using hsum₄
  have horder := hX₂ x ((le_max_right _ _).trans hx12) R m₄ S D₄ hR₄ hRsum hRfac
  have hloss : (∑ p ∈ T, uncut p) - (∑ p ∈ T, cut p) ≤ 8 * D₄ * y * Real.log x ^ (-A) := by
    rw [← Finset.sum_sub_distrib, sum_c5_group_by_prefix T (fun p => uncut p - cut p)]
    change (∑ t ∈ R, ∑ n ∈ S t, (uncut (Fin.snoc t n) - cut (Fin.snoc t n))) ≤ _
    simpa only [uncut, cut, hsplit, Fin.snoc_last] using horder
  have hloss0 : 0 ≤ (∑ p ∈ T, uncut p) - (∑ p ∈ T, cut p) := by
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_nonneg
    intro p hp
    exact (final_prime_window_order_loss (k := p (Fin.last 4)) hy hyx (hm p hp) (hfactor p hp).2.2.1).1
  change |(∑ p ∈ T, cut p) - model| ≤ _
  calc
    _ ≤ |(∑ p ∈ T, cut p) - (∑ p ∈ T, uncut p)| + |(∑ p ∈ T, uncut p) - model| := by
      rw [show (∑ p ∈ T, cut p) - model =
        ((∑ p ∈ T, cut p) - (∑ p ∈ T, uncut p)) + ((∑ p ∈ T, uncut p) - model) by ring]
      exact abs_add_le _ _
    _ ≤ (8 * D₄ * y * Real.log x ^ (-A)) + C * D₅ * y * Real.log x ^ (-A) := by
      rw [abs_sub_comm (∑ p ∈ T, cut p), abs_of_nonneg hloss0]
      exact add_le_add hloss hmodel
    _ = _ := by dsimp [y]; ring

end LeanLab.BHP1997.T131SixPrimeWindows866
