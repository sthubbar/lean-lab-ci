/-
Split of `Prep1122KLLemma31Cases.lemma32` into four leaves: the bilinear
reindexing identity, the square-spacing quadratic energy estimate, the
truncated divisor-power tail mass, and the unit-weight type II energy estimate.
The assembly has no sorry of its own.
-/
import LeanLab.KumchevLiu2007.Prep1122KLLemma31Cases

namespace LeanLab.KumchevLiu2007.Prep1122KLLemma31Cases

open Real Complex MeasureTheory LeanLab.KumchevLiu2007 Task556a Eq33RouteD
open scoped BigOperators Topology
attribute [local instance] Classical.propDecidable

private theorem bilinear_reindex_aux (R : Finset ℕ) (N : ℕ) (a b g : ℕ → ℂ)
    (P : ℕ → Prop) [DecidablePred P]
    (hR : ∀ m ∈ R, 0 < m) (hP : ∀ n, P n → 0 < n ∧ n ≤ N) :
    (∑ m ∈ R, ∑ k ∈ (Finset.range (N + 1)).filter (fun k => P (m * k)),
      a m * b k * g (m * k)) =
    ∑ n ∈ (Finset.range (N + 1)).filter P,
      (∑ m ∈ n.divisors.filter (fun m => m ∈ R), a m * b (n / m)) * g n := by
  classical
  let S := (Finset.range (N + 1)).filter P
  have hr (m : ℕ) (hm : m ∈ R) :
      (∑ k ∈ (Finset.range (N + 1)).filter (fun k => P (m * k)),
        a m * b k * g (m * k)) =
      ∑ n ∈ S.filter (fun n => m ∣ n), a m * b (n / m) * g n := by
    refine Finset.sum_nbij' (fun k => m * k) (fun n => n / m) ?_ ?_ ?_ ?_ ?_
    · intro k hk
      have hPk := (Finset.mem_filter.mp hk).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (hP _ hPk).2), hPk⟩, dvd_mul_right _ _⟩
    · intro n hn
      obtain ⟨hnS, hmn⟩ := Finset.mem_filter.mp hn
      have hnP := (Finset.mem_filter.mp hnS).2
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le ((Nat.div_le_self n m).trans (hP _ hnP).2)),
          by simpa only [Nat.mul_div_cancel' hmn] using hnP⟩
    · intro k _
      exact Nat.mul_div_cancel_left k (hR _ hm)
    · intro n hn
      exact Nat.mul_div_cancel' (Finset.mem_filter.mp hn).2
    · intro k _
      rw [Nat.mul_div_cancel_left k (hR _ hm)]
  change _ = ∑ n ∈ S, (∑ m ∈ n.divisors.filter (fun m => m ∈ R), a m * b (n / m)) * g n
  rw [Finset.sum_congr rfl hr]
  simp_rw [Finset.sum_mul]
  refine Finset.sum_comm' fun m n => ?_
  constructor
  · rintro ⟨hm, hn⟩
    obtain ⟨hnS, hmn⟩ := Finset.mem_filter.mp hn
    exact ⟨Finset.mem_filter.mpr
      ⟨Nat.mem_divisors.mpr ⟨hmn, (hP _ (Finset.mem_filter.mp hnS).2).1.ne'⟩, hm⟩, hnS⟩
  · rintro ⟨hm, hn⟩
    obtain ⟨hmd, hmR⟩ := Finset.mem_filter.mp hm
    exact ⟨hmR, Finset.mem_filter.mpr ⟨hn, Nat.dvd_of_mem_divisors hmd⟩⟩

/-- LEAF: the bilinear reindexing step n = m * k converting the double sum over
m in the dyadic block and k in the square window into the single sum over n in
the square window with the divisor convolution coefficient. -/
theorem leaf_reindex_double_single (x y α M t : ℝ) (hx : 0 < x) (hy : y ≤ x)
    (ht : x ≤ t) (ht2 : t ≤ 2 * x) (a b : ℕ → ℂ) :
    (∑ m ∈ (Finset.range (⌊2 * M⌋₊ + 1)).filter
        (fun m : ℕ => M ≤ (m : ℝ) ∧ (m : ℝ) < 2 * M),
      ∑ k ∈ (Finset.range (⌊Real.sqrt (3 * x)⌋₊ + 1)).filter
        (fun k : ℕ => t < ((m * k : ℕ) : ℝ) ^ 2 ∧ ((m * k : ℕ) : ℝ) ^ 2 ≤ t + y),
      a m * b k * fourier (((m * k) ^ 2 : ℕ) : ℤ) (α : AddCircle (1 : ℝ))) =
    ∑ n ∈ (Finset.range (⌊Real.sqrt (3 * x)⌋₊ + 1)).filter
        (fun n : ℕ => t < (n : ℝ) ^ 2 ∧ (n : ℝ) ^ 2 ≤ t + y),
      (∑ m ∈ n.divisors.filter (fun m : ℕ => M ≤ (m : ℝ) ∧ (m : ℝ) < 2 * M),
          a m * b (n / m)) *
        fourier ((n ^ 2 : ℕ) : ℤ) (α : AddCircle (1 : ℝ)) := by
  classical
  let R := (Finset.range (⌊2 * M⌋₊ + 1)).filter
    (fun m : ℕ => M ≤ (m : ℝ) ∧ (m : ℝ) < 2 * M)
  let N := ⌊Real.sqrt (3 * x)⌋₊
  let g (n : ℕ) := fourier ((n ^ 2 : ℕ) : ℤ) (α : AddCircle (1 : ℝ))
  let P (n : ℕ) := t < (n : ℝ) ^ 2 ∧ (n : ℝ) ^ 2 ≤ t + y
  have hR (m : ℕ) (hm : m ∈ R) : 0 < m := by
    have hm' := (Finset.mem_filter.mp hm).2
    by_contra h
    have hm0 : m = 0 := Nat.eq_zero_of_not_pos h
    subst m
    norm_num at hm'
    linarith
  have hP (n : ℕ) (hn : P n) : 0 < n ∧ n ≤ N := by
    obtain ⟨hn0, hnN⟩ := window_n_bound hx hy ht ht2 n hn
    exact ⟨Nat.pos_of_ne_zero hn0, hnN⟩
  have hfilter (n : ℕ) : n.divisors.filter (fun m => m ∈ R) =
      n.divisors.filter (fun m : ℕ => M ≤ (m : ℝ) ∧ (m : ℝ) < 2 * M) := by
    ext m
    simp only [R, Finset.mem_filter, Finset.mem_range]
    constructor
    · tauto
    · rintro ⟨hm, hM₁, hM₂⟩
      exact ⟨hm, Nat.lt_succ_of_le (Nat.le_floor hM₂.le), hM₁, hM₂⟩
  change (∑ m ∈ R, ∑ k ∈ (Finset.range (N + 1)).filter (fun k => P (m * k)),
      a m * b k * g (m * k)) = _
  rw [bilinear_reindex_aux R N a b g P hR hP]
  simp_rw [hfilter]
  rfl

private theorem square_gap_window_aux (s A H : ℝ) (m m' : ℕ) (hs : s ≤ m)
    (hmm : m ≤ m') (hA : A ≤ (m : ℝ) ^ 2) (hH : (m' : ℝ) ^ 2 < A + H) :
    ((m' : ℝ) - m) * (2 * s) < H := by
  have h' : (m : ℝ) ≤ m' := by exact_mod_cast hmm
  have hgap : ((m' : ℝ) - m) * (2 * m) ≤ (m' : ℝ) ^ 2 - (m : ℝ) ^ 2 := by
    nlinarith [sq_nonneg ((m' : ℝ) - m)]
  have hmul : ((m' : ℝ) - m) * (2 * s) ≤ ((m' : ℝ) - m) * (2 * m) :=
    mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  linarith

private theorem card_squares_window_aux (s A H : ℝ) (hs : 0 < s) (hH : 0 ≤ H)
    (S : Finset ℕ) (hS : ∀ m ∈ S, s ≤ m ∧ A ≤ (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 < A + H) :
    (S.card : ℝ) ≤ H / (2 * s) + 1 := by
  have hq : 0 ≤ H / (2 * s) := div_nonneg hH (by linarith)
  rcases S.eq_empty_or_nonempty with h | hne
  · subst h
    simp only [Finset.card_empty, Nat.cast_zero]
    linarith
  let m0 := S.min' hne
  have hm0 := hS m0 (S.min'_mem hne)
  have hsub : S ⊆ Finset.Icc m0 (m0 + ⌊H / (2 * s)⌋₊) := by
    intro m hm
    have hle : m0 ≤ m := S.min'_le m hm
    have hg := square_gap_window_aux s A H m0 m hm0.1 hle hm0.2.1 (hS m hm).2.2
    rw [Finset.mem_Icc]
    refine ⟨hle, ?_⟩
    have h1 : ((m : ℝ) - m0) ≤ H / (2 * s) := by
      rw [le_div_iff₀ (by linarith)]
      linarith
    have h2 : m - m0 ≤ ⌊H / (2 * s)⌋₊ :=
      Nat.le_floor (by rw [Nat.cast_sub hle]; exact h1)
    omega
  have hc := Finset.card_le_card hsub
  rw [Nat.card_Icc, show m0 + ⌊H / (2 * s)⌋₊ + 1 - m0 = ⌊H / (2 * s)⌋₊ + 1 by omega] at hc
  have hf := Nat.floor_le hq
  have hc' : (S.card : ℝ) ≤ ((⌊H / (2 * s)⌋₊ + 1 : ℕ) : ℝ) := by exact_mod_cast hc
  push_cast at hc'
  linarith

/-- LEAF: the square-spacing quadratic energy estimate, bounding the time
integral of the squared short window sum by the squared window length over the
square-root gap times the squared mass of the coefficients. -/
theorem leaf_window_energy_le_mass (S : Finset ℕ) (x y : ℝ) (hx : 0 < x)
    (hy : Real.sqrt x ≤ y) (c : ℕ → ℂ) :
    (∫ t in x..2*x,
      ‖∑ m ∈ S.filter (fun m : ℕ => t < (m : ℝ)^2 ∧ (m : ℝ)^2 ≤ t + y), c m‖ ^ 2) ≤
      (2 * y ^ 2 / Real.sqrt x) * ∑ m ∈ S, ‖c m‖ ^ 2 := by
  let R := Real.sqrt x
  let W (t : ℝ) (m : ℕ) := t < (m : ℝ)^2 ∧ (m : ℝ)^2 ≤ t + y
  let F (m : ℕ) (t : ℝ) := ‖∑ n ∈ ({m} : Finset ℕ).filter (W t), c n‖ ^ 2
  let K := 2 * y / R
  have hR : 0 < R := Real.sqrt_pos.mpr hx
  have hy0 : 0 ≤ y := hR.le.trans hy
  have hK : 0 ≤ K := by positivity
  have hx2 : x ≤ 2*x := by linarith
  have hFI (m : ℕ) : IntervalIntegrable (F m) volume x (2*x) :=
    Eq33RouteD.short_sum_sq_intervalIntegrable {m} c y x (2*x)
  have hI : IntervalIntegrable
      (fun t => ‖∑ m ∈ S.filter (W t), c m‖ ^ 2) volume x (2*x) :=
    Eq33RouteD.short_sum_sq_intervalIntegrable S c y x (2*x)
  have hcount (t : ℝ) (ht : t ∈ Set.Icc x (2*x)) : ((S.filter (W t)).card : ℝ) ≤ K := by
    refine (card_squares_window_aux R t (y + R) hR (by positivity) _ ?_).trans ?_
    · intro m hm
      obtain ⟨_, htm, hmy⟩ := Finset.mem_filter.mp hm
      have hm' : x ≤ (m : ℝ) ^ 2 := ht.1.trans htm.le
      refine ⟨(Real.sqrt_le_iff.mpr ⟨Nat.cast_nonneg _, hm'⟩), htm.le, ?_⟩
      exact hmy.trans_lt (by linarith)
    · have hRy : R ≤ y := hy
      dsimp [K]
      apply (le_div_iff₀ hR).mpr
      calc
        _ = (y + R) / 2 + R := by field_simp [hR.ne']
        _ ≤ _ := by linarith
  have hF (t : ℝ) : (∑ m ∈ S.filter (W t), ‖c m‖ ^ 2) = ∑ m ∈ S, F m t := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl (fun m _ => ?_)
    change (if W t m then ‖c m‖ ^ 2 else 0) = F m t
    rw [show F m t = ‖∑ n ∈ ({m} : Finset ℕ).filter (W t), c n‖ ^ 2 by rfl,
      Finset.sum_filter, Finset.sum_singleton]
    change (if W t m then ‖c m‖ ^ 2 else 0) = ‖if W t m then c m else 0‖ ^ 2
    split_ifs <;> simp
  have hpoint (t : ℝ) (ht : t ∈ Set.Icc x (2*x)) :
      ‖∑ m ∈ S.filter (W t), c m‖ ^ 2 ≤ K * ∑ m ∈ S, F m t := by
    rw [← hF]
    calc
      _ ≤ (∑ m ∈ S.filter (W t), ‖c m‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) _
      _ ≤ ((S.filter (W t)).card : ℝ) * ∑ m ∈ S.filter (W t), ‖c m‖ ^ 2 := by
        simpa using Finset.sum_mul_sq_le_sq_mul_sq (S.filter (W t))
          (fun _ => (1 : ℝ)) (fun m => ‖c m‖)
      _ ≤ _ := mul_le_mul_of_nonneg_right (hcount t ht)
        (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hFint (m : ℕ) : (∫ t in x..2*x, F m t) ≤ y * ‖c m‖ ^ 2 := by
    dsimp only [F, W]
    rw [Task674.short_sum_energy_eq_pairs _ _ y x (2*x) hx2,
      Finset.sum_singleton, Finset.sum_singleton]
    rw [Complex.mul_conj, Complex.ofReal_re, ← Complex.sq_norm]
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    refine (Task674.short_overlap_le_triangle _ _ y x (2*x)).trans_eq ?_
    simp [hy0]
  calc
    _ ≤ ∫ t in x..2*x, K * ∑ m ∈ S, F m t :=
      intervalIntegral.integral_mono_on hx2 hI
        (by simpa only [Finset.sum_apply] using
          (IntervalIntegrable.sum S (fun m _ => hFI m)).const_mul K) hpoint
    _ = K * ∑ m ∈ S, ∫ t in x..2*x, F m t := by
      rw [intervalIntegral.integral_const_mul,
        intervalIntegral.integral_finsetSum (fun m _ => hFI m)]
    _ ≤ K * ∑ m ∈ S, y * ‖c m‖ ^ 2 :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun m _ => hFint m) hK
    _ = _ := by rw [← Finset.mul_sum]; dsimp only [K, R]; ring

/-- LEAF: the truncated divisor-power tail mass estimate, bounding the squared
mass of the difference between the full divisor-bounded product and its
logarithmically truncated version by a divisor moment over the square window. -/
theorem leaf_truncation_mass (x D c M : ℝ) (hx : 4 ≤ x) (hc : 0 ≤ c)
    (r : ℕ) (hr : 4*c+3 ≤ (r : ℝ)) (a b : ℕ → ℂ)
    (ha : ∀ n, n ≠ 0 → ‖a n‖ ≤ (n.divisors.card : ℝ) ^ c)
    (hb : ∀ n, n ≠ 0 → ‖b n‖ ≤ (n.divisors.card : ℝ) ^ c) :
    let L := Real.log x
    let T := L ^ D
    let S := Finset.range (⌊Real.sqrt (3 * x)⌋₊ + 1)
    let R (n : ℕ) := n.divisors.filter (fun m : ℕ => M ≤ (m : ℝ) ∧ (m : ℝ) < 2*M)
    let keep (w : ℕ → ℂ) (n : ℕ) := if (n.divisors.card : ℝ) ≤ T then w n else 0
    let E (n : ℕ) := ∑ m ∈ R n, (a m * b (n/m) - keep a m * keep b (n/m))
    (∑ n ∈ S, ‖E n‖ ^ 2) ≤
      2 * 2 ^ (2 ^ r - 1 : ℕ) * Real.sqrt x * L ^ ((2 ^ r - 1 : ℕ) : ℝ) / T := by
  intro L T S R keep E
  have hx0 : 0 < x := by linarith
  have hL1 : 1 ≤ L := (Real.le_log_iff_exp_le hx0).mpr (by linarith [Real.exp_one_lt_three])
  have hL : 0 < L := zero_lt_one.trans_le hL1
  have hT : 0 < T := Real.rpow_pos_of_pos hL _
  have htail (n : ℕ) (hn : n ≠ 0) :
      ‖E n‖ ^ 2 ≤ (n.divisors.card : ℝ) ^ r / T := by
    let d := (n.divisors.card : ℝ)
    have hd1 : 1 ≤ d := by
      dsimp only [d]
      exact_mod_cast (show 1 ≤ n.divisors.card from
        Finset.card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr hn⟩)
    have hdivs (m : ℕ) (hm : m ∈ R n) :
        m ≠ 0 ∧ n/m ≠ 0 ∧ (m.divisors.card : ℝ) ≤ d ∧ ((n/m).divisors.card : ℝ) ≤ d := by
      have hdv := Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hm).1
      have hm0 := (Nat.pos_of_mem_divisors (Finset.mem_filter.mp hm).1).ne'
      have hq0 : n / m ≠ 0 :=
        (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hdv) (Nat.pos_of_ne_zero hm0)).ne'
      exact ⟨hm0, hq0,
        Nat.cast_le.mpr (Finset.card_le_card (Nat.divisors_subset_of_dvd hn hdv)),
        Nat.cast_le.mpr (Finset.card_le_card (Nat.divisors_subset_of_dvd hn (Nat.div_dvd_of_dvd hdv)))⟩
    by_cases hsmall : d ≤ T
    · have hz : E n = 0 := by
        apply Finset.sum_eq_zero
        intro m hm
        obtain ⟨_, _, hu, hv⟩ := hdivs m hm
        simp [keep, hu.trans hsmall, hv.trans hsmall]
      simp [hz, div_nonneg (pow_nonneg (Nat.cast_nonneg _) _) hT.le]
    · have hd : 0 ≤ d := zero_le_one.trans hd1
      have hterm (m : ℕ) (hm : m ∈ R n) :
          ‖a m * b (n/m) - keep a m * keep b (n/m)‖ ≤ d ^ (2*c) := by
        obtain ⟨hm0, hn0, hu, hv⟩ := hdivs m hm
        have hau := (ha m hm0).trans (Real.rpow_le_rpow (Nat.cast_nonneg _) hu hc)
        have hbv := (hb (n/m) hn0).trans (Real.rpow_le_rpow (Nat.cast_nonneg _) hv hc)
        have hab : ‖a m * b (n/m)‖ ≤ d ^ (2*c) := by
          rw [norm_mul, two_mul, Real.rpow_add (zero_lt_one.trans_le hd1)]
          exact mul_le_mul hau hbv (norm_nonneg _) (Real.rpow_nonneg hd _)
        by_cases hma : (m.divisors.card : ℝ) ≤ T <;>
          by_cases hmb : ((n/m).divisors.card : ℝ) ≤ T
        · simp [keep, hma, hmb, Real.rpow_nonneg hd _]
        · simpa [keep, hma, hmb] using hab
        · simpa [keep, hma, hmb] using hab
        · simpa [keep, hma, hmb] using hab
      have hc₁ : ‖E n‖ ≤ d ^ (2*c+1) := by
        calc
          _ ≤ ∑ m ∈ R n, d ^ (2*c) :=
            (norm_sum_le _ _).trans (Finset.sum_le_sum hterm)
          _ ≤ d * d ^ (2*c) := by
            simp only [Finset.sum_const, nsmul_eq_mul]
            exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Finset.card_filter_le _ _))
              (Real.rpow_nonneg hd _)
          _ = _ := by
            rw [add_comm, Real.rpow_add (zero_lt_one.trans_le hd1), Real.rpow_one]
      apply (le_div_iff₀ hT).mpr
      calc
        _ ≤ (d ^ (2*c+1)) ^ 2 * d :=
          mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hc₁ 2) (le_of_not_ge hsmall)
            hT.le (sq_nonneg _)
        _ = d ^ (4*c+3) := by
          calc
            _ = d ^ ((2*c+1) * ((2 : ℕ) : ℝ)) * d ^ (1 : ℝ) := by
              rw [Real.rpow_mul_natCast hd, Real.rpow_one]
            _ = _ := by
              rw [← Real.rpow_add (zero_lt_one.trans_le hd1)]
              congr 1
              push_cast
              ring
        _ ≤ _ := by
          rw [← Real.rpow_natCast]
          exact Real.rpow_le_rpow_of_exponent_le hd1 hr
  let N := ⌊Real.sqrt (3*x)⌋₊
  have hN : (N : ℝ) ≤ 2*Real.sqrt x := by
    calc
      _ ≤ Real.sqrt (3*x) := Nat.floor_le (Real.sqrt_nonneg _)
      _ ≤ _ := Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith [Real.sq_sqrt hx0.le]⟩
  have hNx : (N : ℝ) ≤ x := by
    refine hN.trans ?_
    have hs : 2 ≤ Real.sqrt x := Real.le_sqrt_of_sq_le (by linarith)
    nlinarith [Real.sq_sqrt hx0.le, mul_nonneg (Real.sqrt_nonneg x) (sub_nonneg.mpr hs)]
  have hlogN : 1 + Real.log (N : ℝ) ≤ 2*L := by
    by_cases hn : N = 0
    · simp [hn]
      linarith
    · have hn0 : (0 : ℝ) < N := by exact_mod_cast (Nat.pos_of_ne_zero hn)
      linarith [Real.log_le_log hn0 hNx]
  have hS : ∑ n ∈ S, ‖E n‖ ^ 2 = ∑ n ∈ Finset.Icc 1 N, ‖E n‖ ^ 2 := by
    have hrange : S = insert 0 (Finset.Icc 1 N) := by
      ext n
      change n ∈ Finset.range (N+1) ↔ n ∈ insert 0 (Finset.Icc 1 N)
      simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
      omega
    rw [hrange, Finset.sum_insert (by simp)]
    have hzero : E 0 = 0 := by simp [E, R]
    simp [hzero]
  have hpow : (2*L) ^ (2 ^ r - 1 : ℕ) =
      2 ^ (2 ^ r - 1 : ℕ) * L ^ ((2 ^ r - 1 : ℕ) : ℝ) := by
    rw [mul_pow, Real.rpow_natCast]
  rw [hS]
  calc
    _ ≤ ∑ n ∈ Finset.Icc 1 N, (n.divisors.card : ℝ)^r / T :=
      Finset.sum_le_sum fun n hn => htail n (by have := (Finset.mem_Icc.mp hn).1; omega)
    _ = (∑ n ∈ Finset.Icc 1 N, (n.divisors.card : ℝ)^r) / T := (Finset.sum_div _ _ _).symm
    _ ≤ (N : ℝ) * (1 + Real.log (N : ℝ)) ^ (2 ^ r - 1 : ℕ) / T := by
      apply div_le_div_of_nonneg_right _ hT.le
      exact BlockSplit628.liu_zhan_divisor_moment762 r N
    _ ≤ (2*Real.sqrt x) * (2*L) ^ (2 ^ r - 1 : ℕ) / T := by
      apply div_le_div_of_nonneg_right _ hT.le
      have h0 := Real.log_natCast_nonneg N
      exact mul_le_mul hN (pow_le_pow_left₀ (by linarith) hlogN _) (by positivity) (by positivity)
    _ = _ := by rw [hpow]; ring

/-- LEAF: the unit-weight type II energy estimate, the bilinear mean square for
coefficients bounded by the square of the divisor count in the single-sum
divisor-convolution form. -/
theorem leaf_unit_type_two_energy (A : ℝ) (hA : 0 < A) :
    ∃ B0 : ℝ, 0 < B0 ∧ ∀ B : ℝ, B0 ≤ B →
      ∃ C x0 : ℝ, 0 < C ∧ 2 ≤ x0 ∧ ∀ x H : ℝ, x0 ≤ x →
        Real.sqrt x ≤ H → H ≤ x → ∀ α : ℝ, ∀ q : ℕ, ∀ a : ℤ,
        IsCoprime a (q : ℤ) → Real.log x ^ B ≤ (q : ℝ) →
        (q : ℝ) ≤ H / Real.log x ^ B →
        |α - (a : ℝ) / (q : ℝ)| < 1 / (q : ℝ) ^ 2 →
        ∀ R : ℝ, Real.log x ^ B ≤ R → R ≤ H / Real.sqrt x / Real.log x ^ B →
        ∀ c d : ℕ → ℂ, (∀ m : ℕ, ‖c m‖ ≤ (m.divisors.card : ℝ) ^ 2) →
        (∀ k : ℕ, ‖d k‖ ≤ (k.divisors.card : ℝ) ^ 2) →
        (∫ t in x..2 * x,
          ‖∑ n ∈ (Finset.range (⌊Real.sqrt (3 * x)⌋₊ + 1)).filter
              (fun n : ℕ => t < (n : ℝ) ^ 2 ∧ (n : ℝ) ^ 2 ≤ t + H),
            (∑ m ∈ n.divisors.filter (fun m : ℕ => R ≤ (m : ℝ) ∧ (m : ℝ) < 2 * R),
                c m * d (n / m)) *
              fourier ((n ^ 2 : ℕ) : ℤ) (α : AddCircle (1 : ℝ))‖ ^ 2) ≤
          C * H ^ 2 / Real.log x ^ A := by
  exact BlockSplit628.cofactor_typeII628 A hA

/-- Assembly of the product-coordinate type II estimate from the unit-weight
leaf, the truncation mass leaf and the square-spacing energy leaf. -/
private theorem type_two_energy_aux (A c : ℝ) (hA : 0 < A) (hc : 0 < c) :
    ∃ B0 : ℝ, 0 < B0 ∧ ∀ B : ℝ, B0 ≤ B →
      ∃ C x0 : ℝ, 0 < C ∧ 4 ≤ x0 ∧ ∀ x y : ℝ, x0 ≤ x →
        Real.sqrt x ≤ y → y ≤ x → ∀ α : ℝ, ∀ q : ℕ, ∀ a : ℤ,
        IsCoprime a (q : ℤ) → Real.log x ^ B ≤ (q : ℝ) →
        (q : ℝ) ≤ y / Real.log x ^ B →
        |α - (a : ℝ) / (q : ℝ)| < 1 / (q : ℝ) ^ 2 →
        ∀ M : ℝ, Real.log x ^ B ≤ M → M ≤ y / Real.sqrt x / Real.log x ^ B →
        ∀ u v : ℕ → ℂ, (∀ n, n ≠ 0 → ‖u n‖ ≤ (n.divisors.card : ℝ) ^ c) →
        (∀ n, n ≠ 0 → ‖v n‖ ≤ (n.divisors.card : ℝ) ^ c) →
        (∫ t in x..2*x,
          ‖∑ n ∈ (Finset.range (⌊Real.sqrt (3*x)⌋₊ + 1)).filter
              (fun n : ℕ => t < (n : ℝ)^2 ∧ (n : ℝ)^2 ≤ t+y),
            (∑ m ∈ n.divisors.filter (fun m : ℕ => M ≤ (m : ℝ) ∧ (m : ℝ) < 2*M),
              u m * v (n/m)) *
            fourier ((n ^ 2 : ℕ) : ℤ) (α : AddCircle (1 : ℝ))‖ ^ 2) ≤
          C * y ^ 2 / Real.log x ^ A := by
  obtain ⟨r, hr⟩ := exists_nat_gt (4*c+3)
  let j : ℕ := 2 ^ r - 1
  let D := A + (j : ℝ)
  let A' := A + 4*(D*c)
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hA' : 0 < A' := by positivity
  obtain ⟨B0, hB0, h⟩ := leaf_unit_type_two_energy A' hA'
  refine ⟨B0, hB0, fun B hB => ?_⟩
  obtain ⟨C, x0, hC, _, h⟩ := h B hB
  let C' := 4 * (2 : ℝ) ^ j
  refine ⟨2*(C+C'), max x0 4, by positivity, le_max_right _ _, ?_⟩
  intro x y hx hy hyU α q a hcop hqL hqU happ M hML hMU u v hu hv
  have hx4 : 4 ≤ x := (le_max_right _ _).trans hx
  have hx0 : 0 < x := by linarith
  let L := Real.log x
  let T := L ^ D
  let K := L ^ (D*c)
  let S := Finset.range (⌊Real.sqrt (3*x)⌋₊ + 1)
  let R (n : ℕ) := n.divisors.filter (fun m : ℕ => M ≤ (m : ℝ) ∧ (m : ℝ) < 2*M)
  let keep (w : ℕ → ℂ) (n : ℕ) := if (n.divisors.card : ℝ) ≤ T then w n else 0
  let small (w : ℕ → ℂ) (n : ℕ) := if n = 0 then 0 else keep w n / (K : ℂ)
  let U (n : ℕ) := ∑ m ∈ R n, u m * v (n / m)
  let V (n : ℕ) := ∑ m ∈ R n, keep u m * keep v (n / m)
  let E (n : ℕ) := ∑ m ∈ R n, (u m * v (n / m) - keep u m * keep v (n / m))
  let W (n : ℕ) := ∑ m ∈ R n, small u m * small v (n / m)
  let phase (n : ℕ) := fourier ((n ^ 2 : ℕ) : ℤ) (α : AddCircle (1 : ℝ))
  let Q (w : ℕ → ℂ) := ∫ t in x..2*x, ‖∑ n ∈ S.filter
      (fun n : ℕ => t < (n : ℝ)^2 ∧ (n : ℝ)^2 ≤ t + y), w n * phase n‖ ^ 2
  have hL : 0 < L := Real.log_pos (by linarith)
  have hK : 0 < K := Real.rpow_pos_of_pos hL _
  have hT : 0 < T := Real.rpow_pos_of_pos hL _
  have hKL : T ^ c = K := (Real.rpow_mul hL.le _ _).symm
  have hKc : (K : ℂ) ≠ 0 := by exact_mod_cast hK.ne'
  have hsmall (w : ℕ → ℂ) (hw : ∀ n, n ≠ 0 → ‖w n‖ ≤ (n.divisors.card : ℝ) ^ c) (n : ℕ) :
      ‖small w n‖ ≤ (n.divisors.card : ℝ) ^ 2 := by
    by_cases hn : n = 0
    · simp [small, hn]
    have hτ : (1 : ℝ) ≤ n.divisors.card := by
      exact_mod_cast (show 1 ≤ n.divisors.card from
        Finset.card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr hn⟩)
    by_cases hcut : (n.divisors.card : ℝ) ≤ T
    · have hcut' := (hw n hn).trans (Real.rpow_le_rpow (Nat.cast_nonneg _) hcut hc.le)
      rw [hKL] at hcut'
      simp only [small, keep, ite_eq_right hn, ite_eq_left hcut, norm_div,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos hK]
      exact ((div_le_one hK).mpr hcut').trans (one_le_pow₀ hτ)
    · simp [small, keep, hn, hcut]
  have hkeep (w : ℕ → ℂ) (n : ℕ) (hn : n ≠ 0) : keep w n = (K : ℂ) * small w n := by
    dsimp [small]
    rw [ite_eq_right hn, mul_comm (K : ℂ), div_mul_cancel₀ _ hKc]
  have hV (n : ℕ) : V n = ((K ^ 2 : ℝ) : ℂ) * W n := by
    unfold V W
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m hm => ?_
    have hm0 := (Nat.pos_of_mem_divisors (Finset.mem_filter.mp hm).1).ne'
    have hdv := Nat.mem_divisors.mp (Finset.mem_filter.mp hm).1
    have hn0 := (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hdv.2) hdv.1)
      (Nat.pos_of_ne_zero hm0)).ne'
    rw [hkeep u m hm0, hkeep v (n/m) hn0, Complex.ofReal_pow]
    ring
  have hdiff (n : ℕ) : U n = V n + E n := by
    simp only [U, V, E, Finset.sum_sub_distrib]
    abel
  have hqW : Q W ≤ C * y ^ 2 / L ^ A' :=
    h x y ((le_max_left _ _).trans hx) hy hyU α q a hcop hqL hqU happ M hML hMU
      (small u) (small v) (hsmall u hu) (hsmall v hv)
  have hphase (n : ℕ) : ‖phase n‖ = 1 := by
    dsimp only [phase]
    rw [fourier_apply]
    exact Circle.norm_coe _
  have hQV : Q V = (K ^ 2) ^ 2 * Q W := by
    dsimp only [Q]
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t _ => ?_
    simp_rw [hV, mul_assoc, ← Finset.mul_sum, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (sq_nonneg K), mul_pow]
  have hscale : L ^ A' = L ^ A * (K ^ 2) ^ 2 := by
    dsimp only [A', K]
    rw [← pow_mul, ← Real.rpow_mul_natCast hL.le, Real.rpow_add hL]
    congr 2
    push_cast
    ring
  have hVbound : Q V ≤ C * y ^ 2 / L ^ A := by
    rw [hQV]
    refine (mul_le_mul_of_nonneg_left hqW (sq_nonneg _)).trans_eq ?_
    rw [hscale]
    field_simp [hK.ne']
  have hEbound : Q E ≤ C' * y ^ 2 / L ^ A := by
    have hmass := leaf_truncation_mass x D c M hx4 hc.le r hr.le u v hu hv
    change (∑ n ∈ S, ‖E n‖ ^ 2) ≤ 2*2^j*Real.sqrt x*L^(j : ℝ)/T at hmass
    dsimp only [Q]
    refine (leaf_window_energy_le_mass S x y hx0 hy (fun n => E n * phase n)).trans ?_
    simp_rw [norm_mul, hphase, mul_one]
    refine (mul_le_mul_of_nonneg_left hmass (by positivity)).trans_eq ?_
    dsimp only [C', T, D]
    rw [Real.rpow_add hL]
    field_simp [(Real.sqrt_pos.mpr hx0).ne',
      (Real.rpow_pos_of_pos hL (j : ℝ)).ne']
    ring
  have htri : Q U ≤ 2 * Q V + 2 * Q E := by
    dsimp only [Q]
    rw [← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add]
    · apply intervalIntegral.integral_mono_on (by linarith)
      · exact Eq33RouteD.short_sum_sq_intervalIntegrable S (fun n => U n * phase n) y x (2*x)
      · exact ((Eq33RouteD.short_sum_sq_intervalIntegrable S (fun n => V n * phase n) y x
          (2*x)).const_mul 2).add ((Eq33RouteD.short_sum_sq_intervalIntegrable S
          (fun n => E n * phase n) y x (2*x)).const_mul 2)
      · intro t _
        simp_rw [hdiff, add_mul, Finset.sum_add_distrib]
        refine (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) _).trans ?_
        nlinarith [sq_nonneg
          (‖∑ n ∈ S.filter (fun n : ℕ => t < (n : ℝ)^2 ∧ (n : ℝ)^2 ≤ t+y), V n * phase n‖ -
           ‖∑ n ∈ S.filter (fun n : ℕ => t < (n : ℝ)^2 ∧ (n : ℝ)^2 ≤ t+y), E n * phase n‖)]
    · exact (Eq33RouteD.short_sum_sq_intervalIntegrable S (fun n => V n * phase n) y x (2*x)).const_mul _
    · exact (Eq33RouteD.short_sum_sq_intervalIntegrable S (fun n => E n * phase n) y x (2*x)).const_mul _
  change Q U ≤ _
  refine htri.trans ((add_le_add (mul_le_mul_of_nonneg_left hVbound (by norm_num))
    (mul_le_mul_of_nonneg_left hEbound (by norm_num))).trans_eq ?_)
  ring

/-- Assembly. The exact statement of `lemma32`, from the four leaves above,
with no sorry of its own. -/
theorem lemma32_split (A c : ℝ) (hA : 0 < A) (hc : 0 < c) :
    ∃ B0 : ℝ, 0 < B0 ∧ ∀ B : ℝ, B0 ≤ B →
      ∃ C x0 : ℝ, 0 < C ∧ 2 ≤ x0 ∧ ∀ x y : ℝ, x0 ≤ x → Real.sqrt x ≤ y → y ≤ x →
        ∀ α : ℝ, ∀ q : ℕ, ∀ a : ℤ, IsCoprime a (q : ℤ) →
        Real.log x ^ B ≤ (q : ℝ) → (q : ℝ) ≤ y / Real.log x ^ B →
        |α - (a : ℝ) / (q : ℝ)| < 1 / (q : ℝ) ^ 2 →
        ∀ am bk : ℕ → ℂ, (∀ m : ℕ, m ≠ 0 → ‖am m‖ ≤ (m.divisors.card : ℝ) ^ c) →
        (∀ k : ℕ, k ≠ 0 → ‖bk k‖ ≤ (k.divisors.card : ℝ) ^ c) →
        ∀ M : ℝ, Real.log x ^ B ≤ M → M ≤ y / Real.sqrt x / Real.log x ^ B →
        (∫ t in x..2 * x, ‖∑ m ∈ (Finset.range (⌊2 * M⌋₊ + 1)).filter (fun m : ℕ => M ≤ (m : ℝ) ∧ (m : ℝ) < 2 * M), ∑ k ∈ (Finset.range (⌊Real.sqrt (3 * x)⌋₊ + 1)).filter (fun k : ℕ => t < ((m * k : ℕ) : ℝ) ^ 2 ∧ ((m * k : ℕ) : ℝ) ^ 2 ≤ t + y), am m * bk k * fourier (((m * k) ^ 2 : ℕ) : ℤ) (α : AddCircle (1 : ℝ))‖ ^ 2) ≤ C * y ^ 2 / Real.log x ^ A := by
  obtain ⟨B0, hB0, h⟩ := type_two_energy_aux A c hA hc
  refine ⟨B0, hB0, fun B hB => ?_⟩
  obtain ⟨C, x0, hC, hx0, h⟩ := h B hB
  refine ⟨C, x0, hC, by linarith, ?_⟩
  intro x y hx hyL hyU α q a hcop hqL hqU happ u v hu hv M hML hMU
  have hx4 : 4 ≤ x := hx0.trans hx
  have hxpos : 0 < x := by linarith
  refine le_of_eq_of_le ?_ (h x y hx hyL hyU α q a hcop hqL hqU happ M hML hMU u v hu hv)
  refine intervalIntegral.integral_congr fun t ht => ?_
  rw [Set.uIcc_of_le (by linarith)] at ht
  rw [leaf_reindex_double_single x y α M t hxpos hyU ht.1 ht.2 u v]

end LeanLab.KumchevLiu2007.Prep1122KLLemma31Cases

#print axioms LeanLab.KumchevLiu2007.Prep1122KLLemma31Cases.lemma32_split
