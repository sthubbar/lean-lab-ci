/-
P0059, Kadiri and Lumley 2014, arXiv 1407.7902v1, page 5 display 2.21, page 9 display 2.58 and
page 10, the Rodrigues form of the m-th derivative of the weight. ROUTE BURST S1 burst-20261209,
unit S1-01. Rigorous form of the quadrature behind envelopeFLowS3, "mpmath quadrature between the
interior roots of the m-th derivative": the factor F = higherFactor m delta of display 2.21 equals
(2m+1)!/m! times the integral over [0,1] of |(1 + delta t)^(m+1) P_m(t)|, P_m the shifted
Legendre polynomial. Given m + 1 rational brackets of the m simple roots of P_m, each with a sign
change, the m roots are isolated, so on the gaps between brackets the integrand has one sign and
its integral is the exact difference of the antiderivative, and on each bracket the integrand is
at most the sum of the absolute coefficients. This file proves that reduction and the
coefficient list arithmetic it uses; the per row certificates are checked by the kernel in
EnvelopeFRowsA.lean to EnvelopeFRowsD.lean. AI wrote this Lean code. Goldbach is open.
-/
import LeanLab.KadiriLumley2014.EnvelopeFCertDefs
import LeanLab.KadiriLumley2014.WeightHigherFactor
import LeanLab.KadiriLumley2014.Rodrigues
import LeanLab.KadiriLumley2014.WeightMass
import LeanLab.KadiriLumley2014.TableRounding

namespace LeanLab.KadiriLumley2014.Task92.FCert
open Real Set MeasureTheory Finset intervalIntegral
open Task64

/-- The absolute Rodrigues integral on page 10 with the derivative normalization, the proof of
higherFactor_eq_shiftedLegendre_integral of EndpointCauchyAudit772.lean repeated here so that the
certificate files import only the light weight modules. -/
theorem higherFactor_rodrigues_integral (m : ℕ) (δ : ℝ) :
    higherFactor m δ = (4 : ℝ) ^ m * m.factorial *
      (∫ t in (0 : ℝ)..1, (1 + δ * t) ^ (m + 1) * |shiftedLegendreValue m t|) /
      (∫ t in (0 : ℝ)..1, weight m t) := by
  have hfactor : (0 : ℝ) ≤ (4 : ℝ) ^ m * m.factorial := by positivity
  have heq : (fun t : ℝ => (1 + δ * t) ^ (m + 1) * |iteratedDeriv m (weight m) t|) =
      fun t => ((4 : ℝ) ^ m * m.factorial) *
        ((1 + δ * t) ^ (m + 1) * |shiftedLegendreValue m t|) := by
    funext t
    rw [weight_rodrigues, abs_mul, abs_of_nonneg hfactor]
    ring
  unfold higherFactor
  rw [heq, intervalIntegral.integral_const_mul]

/-! ### Coefficient lists, lowest degree first -/

/-- Real value of a rational coefficient list, Horner form. -/
noncomputable def lev : List ℚ → ℝ → ℝ
  | [], _ => 0
  | a :: l, t => (a : ℝ) + t * lev l t

theorem qev_cast (l : List ℚ) (x : ℚ) : ((qev l x : ℚ) : ℝ) = lev l (x : ℝ) := by
  induction l with
  | nil => simp [qev, lev]
  | cons a l ih => simp [qev, lev, ih]

theorem lev_ladd (l r : List ℚ) (t : ℝ) : lev (ladd l r) t = lev l t + lev r t := by
  induction l generalizing r with
  | nil => simp [ladd, lev]
  | cons a l ih =>
    cases r with
    | nil => simp [ladd, lev]
    | cons b r => simp only [ladd, lev, ih]; push_cast; ring

theorem lev_lsmul (c : ℚ) (l : List ℚ) (t : ℝ) : lev (lsmul c l) t = c * lev l t := by
  induction l with
  | nil => simp [lsmul, lev]
  | cons a l ih =>
    simp only [lsmul, List.map_cons, lev] at ih ⊢
    rw [ih]; push_cast; ring

theorem lev_lmul (l r : List ℚ) (t : ℝ) : lev (lmul l r) t = lev l t * lev r t := by
  induction l with
  | nil => simp [lmul, lev]
  | cons a l ih => simp only [lmul, lev_ladd, lev_lsmul, lev, ih]; push_cast; ring

theorem lev_lpow (l : List ℚ) (n : ℕ) (t : ℝ) : lev (lpow l n) t = lev l t ^ n := by
  induction n with
  | zero => simp [lpow, lev]
  | succ n ih => rw [lpow, lev_lmul, ih, pow_succ]

theorem hasDerivAt_lantiAux (l : List ℚ) (k : ℕ) (t : ℝ) :
    HasDerivAt (fun x : ℝ => x ^ (k + 1) * lev (lantiAux k l) x) (t ^ k * lev l t) t := by
  induction l generalizing k with
  | nil =>
    simp only [lantiAux, lev, mul_zero]
    exact hasDerivAt_const _ _
  | cons a l ih =>
    have h1 := ih (k + 1)
    have h2 : HasDerivAt (fun x : ℝ => ((a / (k + 1) : ℚ) : ℝ) * x ^ (k + 1))
        (((a / (k + 1) : ℚ) : ℝ) * ((k + 1 : ℕ) * t ^ k)) t :=
      (hasDerivAt_pow (k + 1) t).const_mul _
    have h3 := h2.add h1
    convert h3 using 1
    · funext x
      simp only [Pi.add_apply, lantiAux, lev]
      ring
    · simp only [lev]
      push_cast
      have hk : (k : ℝ) + 1 ≠ 0 := by positivity
      field_simp
      ring

theorem hasDerivAt_lanti (l : List ℚ) (t : ℝ) :
    HasDerivAt (lev (lanti l)) (lev l t) t := by
  have h := hasDerivAt_lantiAux l 0 t
  simp only [zero_add, pow_one, pow_zero, one_mul] at h
  convert h using 1
  funext x
  simp [lanti, lev]

theorem continuous_lev (l : List ℚ) : Continuous (lev l) := by
  induction l with
  | nil => simp only [lev]; exact continuous_const
  | cons a l ih => simp only [lev]; exact continuous_const.add (continuous_id.mul ih)

/-- Coefficient bound on the unit interval. -/
theorem abs_lev_le (l : List ℚ) {t : ℝ} (ht : |t| ≤ 1) :
    |lev l t| ≤ lev (l.map abs) 1 := by
  induction l with
  | nil => simp [lev]
  | cons a l ih =>
    simp only [lev, List.map_cons, one_mul]
    calc |(a : ℝ) + t * lev l t| ≤ |(a : ℝ)| + |t| * |lev l t| := by
          rw [← abs_mul]; exact abs_add_le _ _
      _ ≤ |(a : ℝ)| + 1 * lev (l.map abs) 1 := by
          have := mul_le_mul ht ih (abs_nonneg _) zero_le_one
          linarith
      _ = ((|a| : ℚ) : ℝ) + lev (l.map abs) 1 := by push_cast; ring

theorem lev_append (l r : List ℚ) (t : ℝ) :
    lev (l ++ r) t = lev l t + t ^ l.length * lev r t := by
  induction l with
  | nil => simp [lev]
  | cons a l ih => simp only [List.cons_append, lev, ih, List.length_cons, pow_succ]; ring

theorem lev_map_range (f : ℕ → ℚ) (n : ℕ) (t : ℝ) :
    lev ((List.range n).map f) t = ∑ k ∈ Finset.range n, (f k : ℝ) * t ^ k := by
  induction n with
  | zero => simp [lev]
  | succ n ih =>
    rw [List.range_succ, List.map_append, lev_append, ih, Finset.sum_range_succ]
    simp [lev]
    ring

theorem lev_legC (m : ℕ) (t : ℝ) : lev (legC m) t = shiftedLegendreValue m t := by
  rw [legC, lev_map_range, shiftedLegendreValue, Polynomial.shiftedLegendre,
    Polynomial.map_sum, Polynomial.eval_finsetSum]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  simp

/-! ### Sign pattern and root isolation -/

theorem exists_root_of_mul_neg {f : ℝ → ℝ} (hf : Continuous f) {a b : ℝ} (hab : a ≤ b)
    (h : f a * f b < 0) : ∃ r ∈ Ioo a b, f r = 0 := by
  have hfa : f a ≠ 0 := fun h0 => by simp [h0] at h
  have hfb : f b ≠ 0 := fun h0 => by simp [h0] at h
  have hIcc : ∃ r ∈ Icc a b, f r = 0 := by
    rcases lt_or_gt_of_ne hfa with ha | ha
    · have hb : 0 < f b := by
        by_contra hb; push_neg at hb; nlinarith [mul_nonneg_of_nonpos_of_nonpos ha.le hb]
      exact intermediate_value_Icc hab hf.continuousOn ⟨ha.le, hb.le⟩
    · have hb : f b < 0 := by
        by_contra hb; push_neg at hb; nlinarith [mul_nonneg ha.le hb]
      exact intermediate_value_Icc' hab hf.continuousOn ⟨hb.le, ha.le⟩
  obtain ⟨r, hr, hr0⟩ := hIcc
  refine ⟨r, ⟨lt_of_le_of_ne hr.1 ?_, lt_of_le_of_ne hr.2 ?_⟩, hr0⟩
  · rintro rfl; exact hfa hr0
  · rintro rfl; exact hfb hr0

/-- A nonzero real polynomial of degree at most n with n disjoint sign change brackets has no
root outside the open brackets. -/
theorem eval_ne_zero_of_brackets (p : Polynomial ℝ) (hp : p ≠ 0) (n : ℕ)
    (hdeg : p.natDegree ≤ n) (a b : ℕ → ℝ) (hab : ∀ i < n, a i ≤ b i)
    (hord : ∀ i j, i < j → j < n → b i ≤ a j)
    (hsgn : ∀ i < n, p.eval (a i) * p.eval (b i) < 0)
    {t : ℝ} (ht : ∀ k < n, t ≤ a k ∨ b k ≤ t) : p.eval t ≠ 0 := by
  classical
  intro h0
  have hc : Continuous (fun x => p.eval x) := p.continuous
  have hr : ∀ i, ∃ r : ℝ, i < n → r ∈ Ioo (a i) (b i) ∧ p.eval r = 0 := by
    intro i
    by_cases hi : i < n
    · obtain ⟨r, hr, hr0⟩ := exists_root_of_mul_neg hc (hab i hi) (hsgn i hi)
      exact ⟨r, fun _ => ⟨hr, hr0⟩⟩
    · exact ⟨0, fun h => absurd h hi⟩
  choose r hr using hr
  have hinj : Set.InjOn r (Finset.range n : Set ℕ) := by
    intro i hi j hj hij
    simp only [Finset.coe_range, Set.mem_Iio] at hi hj
    by_contra hne
    rcases lt_or_gt_of_ne hne with h | h
    · have := (hr i hi).1.2.trans_le ((hord i j h hj).trans_lt (hr j hj).1.1).le
      linarith [(hr j hj).1.1, (hord i j h hj), (hr i hi).1.2]
    · linarith [(hr j hj).1.2, (hord j i h hi), (hr i hi).1.1]
  have htnot : t ∉ (Finset.range n).image r := by
    simp only [Finset.mem_image, Finset.mem_range, not_exists, not_and]
    intro k hk hkt
    rcases ht k hk with h | h
    · linarith [(hr k hk).1.1]
    · linarith [(hr k hk).1.2]
  have hsub : insert t ((Finset.range n).image r) ⊆ p.roots.toFinset := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_range] at hx
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hp, Polynomial.IsRoot.def]
    rcases hx with rfl | ⟨k, hk, rfl⟩
    · exact h0
    · exact (hr k hk).2
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_insert_of_notMem htnot, Finset.card_image_of_injOn hinj,
    Finset.card_range] at hcard
  have := (Multiset.toFinset_card_le p.roots).trans (Polynomial.card_roots' p)
  omega

/-! ### Interval pieces -/

theorem integral_abs_le_of_ne_zero {q Q : ℝ → ℝ} (hQ : ∀ t, HasDerivAt Q (q t) t)
    (hq : Continuous q) {u v : ℝ} (huv : u ≤ v) (hne : ∀ t ∈ Icc u v, q t ≠ 0) :
    (∫ t in u..v, |q t|) ≤ |Q v - Q u| := by
  have hu : q u ≠ 0 := hne u ⟨le_rfl, huv⟩
  have hFTC : (∫ t in u..v, q t) = Q v - Q u :=
    integral_eq_sub_of_hasDerivAt (fun t _ => hQ t) (hq.intervalIntegrable _ _)
  rcases lt_or_gt_of_ne hu with hneg | hpos
  · have hall : ∀ t ∈ Icc u v, q t < 0 := by
      intro t ht
      by_contra hc
      push_neg at hc
      obtain ⟨s, hs, hs0⟩ := intermediate_value_Icc ht.1 hq.continuousOn ⟨hneg.le, hc⟩
      exact hne s ⟨hs.1, hs.2.trans ht.2⟩ hs0
    have : (∫ t in u..v, |q t|) = ∫ t in u..v, -q t := by
      apply intervalIntegral.integral_congr
      intro t ht
      rw [Set.uIcc_of_le huv] at ht
      exact abs_of_neg (hall t ht)
    rw [this, intervalIntegral.integral_neg, hFTC]
    exact neg_le_abs _
  · have hall : ∀ t ∈ Icc u v, 0 < q t := by
      intro t ht
      by_contra hc
      push_neg at hc
      obtain ⟨s, hs, hs0⟩ := intermediate_value_Icc' ht.1 hq.continuousOn ⟨hc, hpos.le⟩
      exact hne s ⟨hs.1, hs.2.trans ht.2⟩ hs0
    have : (∫ t in u..v, |q t|) = ∫ t in u..v, q t := by
      apply intervalIntegral.integral_congr
      intro t ht
      rw [Set.uIcc_of_le huv] at ht
      exact abs_of_pos (hall t ht)
    rw [this, hFTC]
    exact le_abs_self _

theorem integral_abs_le_const {q : ℝ → ℝ} (hq : Continuous q) {u v M : ℝ} (huv : u ≤ v)
    (hM : ∀ t ∈ Icc u v, |q t| ≤ M) : (∫ t in u..v, |q t|) ≤ M * (v - u) := by
  have h := intervalIntegral.integral_mono_on huv (hq.abs.intervalIntegrable u v)
    (continuous_const.intervalIntegrable (μ := volume) u v) hM
  simpa [intervalIntegral.integral_const, smul_eq_mul, mul_comm] using h

/-- Partition into m + 1 gaps and m brackets. -/
theorem integral_abs_le_partition {q Q : ℝ → ℝ} (hQ : ∀ t, HasDerivAt Q (q t) t)
    (hq : Continuous q) (M : ℝ) (c : ℕ → ℝ) (n : ℕ)
    (hmono : ∀ j < 2 * n + 1, c j ≤ c (j + 1))
    (hgap : ∀ i ≤ n, ∀ t ∈ Icc (c (2 * i)) (c (2 * i + 1)), q t ≠ 0)
    (hM : ∀ i < n, ∀ t ∈ Icc (c (2 * i + 1)) (c (2 * i + 2)), |q t| ≤ M) :
    (∫ t in c 0..c (2 * n + 1), |q t|) ≤
      (∑ i ∈ Finset.range (n + 1), |Q (c (2 * i + 1)) - Q (c (2 * i))|) +
        ∑ i ∈ Finset.range n, M * (c (2 * i + 2) - c (2 * i + 1)) := by
  induction n with
  | zero =>
    simpa using integral_abs_le_of_ne_zero hQ hq (hmono 0 (by omega)) (hgap 0 le_rfl)
  | succ n ih =>
    have ih' := ih (fun j hj => hmono j (by omega)) (fun i hi => hgap i (by omega))
      (fun i hi => hM i (by omega))
    have hI : ∀ x y : ℝ, IntervalIntegrable (fun t => |q t|) volume x y :=
      fun x y => hq.abs.intervalIntegrable x y
    have e1 : 2 * (n + 1) + 1 = 2 * n + 3 := by ring
    rw [e1, ← intervalIntegral.integral_add_adjacent_intervals (hI _ (c (2 * n + 2))) (hI _ _),
      ← intervalIntegral.integral_add_adjacent_intervals (hI _ (c (2 * n + 1))) (hI _ _),
      Finset.sum_range_succ (fun i => |Q (c (2 * i + 1)) - Q (c (2 * i))|) (n + 1),
      Finset.sum_range_succ (fun i => M * (c (2 * i + 2) - c (2 * i + 1))) n]
    have hb : (∫ t in c (2 * n + 1)..c (2 * n + 2), |q t|) ≤ M * (c (2 * n + 2) - c (2 * n + 1)) :=
      integral_abs_le_const hq (hmono (2 * n + 1) (by omega)) (hM n (by omega))
    have hg' := hgap (n + 1) le_rfl
    rw [show 2 * (n + 1) = 2 * n + 2 by ring] at hg'
    have hg : (∫ t in c (2 * n + 2)..c (2 * n + 3), |q t|) ≤
        |Q (c (2 * n + 3)) - Q (c (2 * n + 2))| :=
      integral_abs_le_of_ne_zero hQ hq (hmono (2 * n + 2) (by omega)) hg'
    rw [show 2 * (n + 1) = 2 * n + 2 by ring, show 2 * n + 2 + 1 = 2 * n + 3 from rfl]
    linarith

/-! ### The certificate -/

theorem rsum_eq (f : ℕ → ℚ) (n : ℕ) : rsum f n = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => rfl
  | succ n ih => rw [rsum, ih, Finset.sum_range_succ]

theorem higherFactor_eq_qList (m : ℕ) (δ : ℚ) (hδ : 0 ≤ δ) :
    higherFactor m (δ : ℝ) = ((2 * m + 1).factorial / m.factorial : ℝ) *
      ∫ t in (0 : ℝ)..1, |lev (qList m δ) t| := by
  rw [higherFactor_rodrigues_integral, weight_mass]
  have hcongr : (∫ t in (0 : ℝ)..1, (1 + (δ : ℝ) * t) ^ (m + 1) * |shiftedLegendreValue m t|) =
      ∫ t in (0 : ℝ)..1, |lev (qList m δ) t| := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [Set.uIcc_of_le zero_le_one] at ht
    have hw : 0 ≤ 1 + (δ : ℝ) * t := by
      have : (0 : ℝ) ≤ δ := by exact_mod_cast hδ
      nlinarith [ht.1]
    simp only [qList, lev_lmul, lev_lpow, lev_legC, lev]
    have h1 : (((1 : ℚ) : ℝ) + t * (((δ : ℚ) : ℝ) + t * 0)) = 1 + (δ : ℝ) * t := by
      push_cast; ring
    rw [h1, abs_mul, abs_of_nonneg (pow_nonneg hw _)]
  rw [hcongr]
  have hf : (m.factorial : ℝ) ≠ 0 := by positivity
  have hf2 : ((2 * m + 1).factorial : ℝ) ≠ 0 := by positivity
  rw [show (4 : ℝ) ^ m = 2 ^ (2 * m) by rw [pow_mul]; norm_num]
  field_simp

/-- Reduction of the per row leaf to the certificate. -/
theorem higherFactor_le_of_certOK (m : ℕ) (δ : ℚ) (hδ : 0 ≤ δ) (cl : List ℚ) (E : ℚ)
    (h : certOK m δ cl E = true) : higherFactor m (δ : ℝ) ≤ E := by
  simp only [certOK, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range]
    at h
  obtain ⟨⟨⟨⟨h0, h1⟩, hmonoQ⟩, hsgnQ⟩, hE⟩ := h
  set cq : ℕ → ℚ := fun j => cl.getD j 0 with hcq
  set c : ℕ → ℝ := fun j => ((cq j : ℚ) : ℝ) with hc
  have hmono : ∀ j < 2 * m + 1, c j ≤ c (j + 1) := fun j hj => by
    simp only [hc]; exact_mod_cast hmonoQ j hj
  have hmono' : ∀ j j', j ≤ j' → j' ≤ 2 * m + 1 → c j ≤ c j' := by
    intro j j' hjj' hj'
    induction j', hjj' using Nat.le_induction with
    | base => exact le_rfl
    | succ k hk ih => exact (ih (by omega)).trans (hmono k (by omega))
  have hc0 : c 0 = 0 := by simp only [hc]; exact_mod_cast h0
  have hc1 : c (2 * m + 1) = 1 := by simp only [hc]; exact_mod_cast h1
  have hunit : ∀ j ≤ 2 * m + 1, 0 ≤ c j ∧ c j ≤ 1 := fun j hj =>
    ⟨hc0 ▸ hmono' 0 j (Nat.zero_le _) hj, hc1 ▸ hmono' j _ hj le_rfl⟩
  let p : Polynomial ℝ := (Polynomial.shiftedLegendre m).map (Int.castRingHom ℝ)
  have hpeval : ∀ t, p.eval t = lev (legC m) t := fun t => by
    rw [lev_legC]; rfl
  have hp0 : p ≠ 0 := by
    intro hp
    have := shiftedLegendreValue_zero m
    rw [shiftedLegendreValue] at this
    change p.eval 0 = 1 at this
    rw [hp] at this
    simp at this
  have hpdeg : p.natDegree ≤ m := by
    rw [Polynomial.natDegree_map_eq_of_injective (RingHom.injective_int (Int.castRingHom ℝ)),
      Polynomial.natDegree_shiftedLegendre]
  have hsgn : ∀ i < m, p.eval (c (2 * i + 1)) * p.eval (c (2 * i + 2)) < 0 := fun i hi => by
    rw [hpeval, hpeval]
    simp only [hc, ← qev_cast]
    exact_mod_cast hsgnQ i hi
  have hgapL : ∀ i ≤ m, ∀ t ∈ Icc (c (2 * i)) (c (2 * i + 1)), lev (legC m) t ≠ 0 := by
    intro i hi t ht
    rw [← hpeval]
    refine eval_ne_zero_of_brackets p hp0 m hpdeg (fun k => c (2 * k + 1)) (fun k => c (2 * k + 2))
      (fun k hk => hmono _ (by omega)) (fun k j hkj hj => hmono' _ _ (by omega) (by omega))
      hsgn ?_
    intro k hk
    by_cases hki : i ≤ k
    · left; exact ht.2.trans (hmono' _ _ (by omega) (by omega))
    · right; exact (hmono' _ _ (by omega) (by omega)).trans ht.1
  set q := qList m δ with hqdef
  have hlevq : ∀ t, lev q t = (1 + (δ : ℝ) * t) ^ (m + 1) * lev (legC m) t := fun t => by
    simp only [hqdef, qList, lev_lmul, lev_lpow, lev]; push_cast; ring
  have hgap : ∀ i ≤ m, ∀ t ∈ Icc (c (2 * i)) (c (2 * i + 1)), lev q t ≠ 0 := by
    intro i hi t ht
    rw [hlevq]
    have ht0 : 0 ≤ t := (hunit (2 * i) (by omega)).1.trans ht.1
    have : (0 : ℝ) < 1 + δ * t := by
      have : (0 : ℝ) ≤ δ := by exact_mod_cast hδ
      nlinarith
    exact mul_ne_zero (pow_ne_zero _ this.ne') (hgapL i hi t ht)
  set M : ℝ := lev (q.map abs) 1 with hM
  have hMb : ∀ i < m, ∀ t ∈ Icc (c (2 * i + 1)) (c (2 * i + 2)), |lev q t| ≤ M := by
    intro i hi t ht
    have ht0 : 0 ≤ t := (hunit (2 * i + 1) (by omega)).1.trans ht.1
    have ht1 : t ≤ 1 := ht.2.trans (hunit (2 * i + 2) (by omega)).2
    exact abs_lev_le q (abs_le.mpr ⟨by linarith, ht1⟩)
  have hpart := integral_abs_le_partition (hasDerivAt_lanti q) (continuous_lev q) M c m
    hmono hgap hMb
  rw [hc0, hc1] at hpart
  rw [higherFactor_eq_qList m δ hδ]
  have hK : (0 : ℝ) ≤ ((2 * m + 1).factorial / m.factorial : ℝ) := by positivity
  refine (mul_le_mul_of_nonneg_left hpart hK).trans ?_
  have hE' : ((certBound m δ cl : ℚ) : ℝ) ≤ (E : ℝ) := by exact_mod_cast hE
  refine le_of_eq_of_le ?_ hE'
  simp only [certBound, rsum_eq]
  push_cast [qev_cast]
  rfl

end LeanLab.KadiriLumley2014.Task92.FCert
