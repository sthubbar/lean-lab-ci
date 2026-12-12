/-
P0088 page 10 Lemma 3.2 with arbitrary fixed divisor powers.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.KumchevLiu2007.QuadraticEnergy674
import LeanLab.KumchevLiu2007.KernelSumCount1122
import LeanLab.KumchevLiu2007.SPLIT_cofactor_typeII628
import LeanLab.KumchevLiu2007.Prep1122KLLemma31Cases
import LeanLab.KumchevLiu2007.SPLIT_upper_half_bilinear_reindex
import LeanLab.KumchevLiu2007.LiuZhanDivisorMoments762
import Mathlib.Algebra.Order.Chebyshev

namespace LeanLab.KumchevLiu2007.Task791

open Filter Finset MeasureTheory BlockSplit628
open scoped BigOperators Interval Topology
attribute [local instance] Classical.propDecidable

/-- P0088 page 10 Lemma 3.2. Square spacing bounds the energy of
any error coefficient by its squared mass times twice the square
of the window length divided by square root x. -/
theorem quadratic_window_energy_le_mass (S : Finset ℕ) (x y : ℝ)
    (hx : 0 < x) (hy : Real.sqrt x ≤ y) (c : ℕ → ℂ) :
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
    refine (KernelSumCount1122.card_squares_window R t (y + R) hR (by positivity) _ ?_).trans ?_
    · intro m hm
      obtain ⟨_, htm, hmy⟩ := mem_filter.mp hm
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
    rw [sum_filter]
    refine sum_congr rfl (fun m _ => ?_)
    change (if W t m then ‖c m‖ ^ 2 else 0) = F m t
    rw [show F m t = ‖∑ n ∈ ({m} : Finset ℕ).filter (W t), c n‖ ^ 2 by rfl,
      sum_filter, sum_singleton]
    change (if W t m then ‖c m‖ ^ 2 else 0) = ‖if W t m then c m else 0‖ ^ 2
    split_ifs <;> simp
  have hpoint (t : ℝ) (ht : t ∈ Set.Icc x (2*x)) :
      ‖∑ m ∈ S.filter (W t), c m‖ ^ 2 ≤ K * ∑ m ∈ S, F m t := by
    rw [← hF]
    calc
      _ ≤ (∑ m ∈ S.filter (W t), ‖c m‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) _
      _ ≤ ((S.filter (W t)).card : ℝ) * ∑ m ∈ S.filter (W t), ‖c m‖ ^ 2 :=
        sq_sum_le_card_mul_sum_sq
      _ ≤ _ := mul_le_mul_of_nonneg_right (hcount t ht) (sum_nonneg fun _ _ => sq_nonneg _)
  have hFint (m : ℕ) : (∫ t in x..2*x, F m t) ≤ y * ‖c m‖ ^ 2 := by
    dsimp only [F, W]
    rw [Task674.short_sum_energy_eq_pairs _ _ y x (2*x) hx2, sum_singleton, sum_singleton]
    rw [Complex.mul_conj, Complex.ofReal_re, ← Complex.sq_norm]
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    refine (Task674.short_overlap_le_triangle _ _ y x (2*x)).trans_eq ?_
    simp [hy0]
  calc
    _ ≤ ∫ t in x..2*x, K * ∑ m ∈ S, F m t :=
      intervalIntegral.integral_mono_on hx2 hI
        (by simpa only [Finset.sum_apply] using (IntervalIntegrable.sum S (fun m _ => hFI m)).const_mul K) hpoint
    _ = K * ∑ m ∈ S, ∫ t in x..2*x, F m t := by
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_finsetSum (fun m _ => hFI m)]
    _ ≤ K * ∑ m ∈ S, y * ‖c m‖ ^ 2 :=
      mul_le_mul_of_nonneg_left (sum_le_sum fun m _ => hFint m) hK
    _ = _ := by rw [← mul_sum]; dsimp only [K, R]; ring

/-- P0088 page 10 Lemma 3.2. Truncating the two divisor coefficients
only changes products with a large divisor count. A higher divisor
moment bounds the squared mass of those errors. -/
theorem type_two_truncation_mass (x D c M : ℝ) (hx : 4 ≤ x) (hc : 0 ≤ c)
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
      have hdv := Nat.dvd_of_mem_divisors (mem_filter.mp hm).1
      have hm0 := (Nat.pos_of_mem_divisors (mem_filter.mp hm).1).ne'
      have hq0 : n / m ≠ 0 :=
        (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hdv) (Nat.pos_of_ne_zero hm0)).ne'
      exact ⟨hm0, hq0,
        Nat.cast_le.mpr (card_le_card (Nat.divisors_subset_of_dvd hn hdv)),
        Nat.cast_le.mpr (card_le_card (Nat.divisors_subset_of_dvd hn (Nat.div_dvd_of_dvd hdv)))⟩
    by_cases hsmall : d ≤ T
    · have hz : E n = 0 := by
        apply sum_eq_zero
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
          _ ≤ ∑ m ∈ R n, d ^ (2*c) := (norm_sum_le _ _).trans (sum_le_sum hterm)
          _ ≤ d * d ^ (2*c) := by
            simp only [sum_const, nsmul_eq_mul]
            exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_filter_le _ _))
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
    · simp [hn]; linarith
    · have hn0 : (0 : ℝ) < N := by exact_mod_cast (Nat.pos_of_ne_zero hn)
      linarith [Real.log_le_log hn0 hNx]
  have hS : ∑ n ∈ S, ‖E n‖ ^ 2 = ∑ n ∈ Icc 1 N, ‖E n‖ ^ 2 := by
    have hrange : S = insert 0 (Icc 1 N) := by
      ext n
      change n ∈ range (N+1) ↔ n ∈ insert 0 (Icc 1 N)
      simp only [mem_range, mem_insert, mem_Icc]
      omega
    rw [hrange, sum_insert (by simp)]
    have hzero : E 0 = 0 := by simp [E, R]
    simp [hzero]
  have hpow : (2*L) ^ (2 ^ r - 1 : ℕ) =
      2 ^ (2 ^ r - 1 : ℕ) * L ^ ((2 ^ r - 1 : ℕ) : ℝ) := by
    rw [mul_pow, Real.rpow_natCast]
  rw [hS]
  calc
    _ ≤ ∑ n ∈ Icc 1 N, (n.divisors.card : ℝ)^r / T :=
      sum_le_sum fun n hn => htail n (by have := (mem_Icc.mp hn).1; omega)
    _ = (∑ n ∈ Icc 1 N, (n.divisors.card : ℝ)^r) / T := (sum_div _ _ _).symm
    _ ≤ (N : ℝ) * (1 + Real.log (N : ℝ)) ^ (2 ^ r - 1 : ℕ) / T := by
      apply div_le_div_of_nonneg_right _ hT.le
      exact BlockSplit628.liu_zhan_divisor_moment762 r N
    _ ≤ (2*Real.sqrt x) * (2*L) ^ (2 ^ r - 1 : ℕ) / T := by
      apply div_le_div_of_nonneg_right _ hT.le
      have h0 := Real.log_natCast_nonneg N
      exact mul_le_mul hN (pow_le_pow_left₀ (by linarith) hlogN _) (by positivity) (by positivity)
    _ = _ := by rw [hpow]; ring

/-- P0088 page 10 Lemma 3.2, in product coordinates.
A logarithmic truncation reduces both divisor-bounded coefficients to
the unit-weight case. The discarded products are controlled by their
divisor moment and the spacing of squares. -/
theorem type_two_divisor_power_energy (A c : ℝ) (hA : 0 < A) (hc : 0 < c) :
    ∃ B0 : ℝ, 0 < B0 ∧ ∀ B : ℝ, B0 ≤ B →
      ∃ C x0 : ℝ, 0 < C ∧ 4 ≤ x0 ∧ ∀ x y : ℝ, x0 ≤ x →
        Real.sqrt x ≤ y → y ≤ x → ∀ α : ℝ, ∀ q : ℕ, ∀ a : ℤ,
        IsCoprime a (q : ℤ) → Real.log x ^ B ≤ (q : ℝ) →
        (q : ℝ) ≤ y / Real.log x ^ B →
        |α - (a : ℝ) / (q : ℝ)| < 1 / (q : ℝ) ^ 2 →
        ∀ M : ℝ, Real.log x ^ B ≤ M → M ≤ y / Real.sqrt x / Real.log x ^ B →
        ∀ u v : ℕ → ℂ, (∀ n, n ≠ 0 → ‖u n‖ ≤ (n.divisors.card : ℝ) ^ c) →
        (∀ n, n ≠ 0 → ‖v n‖ ≤ (n.divisors.card : ℝ) ^ c) →
        quadraticEnergy (Finset.range (⌊Real.sqrt (3*x)⌋₊ + 1)) y α x (2*x)
          (fun n => ∑ m ∈ n.divisors.filter (fun m : ℕ => M ≤ (m : ℝ) ∧ (m : ℝ) < 2*M),
            u m * v (n/m)) ≤ C * y ^ 2 / Real.log x ^ A := by
  obtain ⟨r, hr⟩ := exists_nat_gt (4*c+3)
  let j : ℕ := 2 ^ r - 1
  let D := A + (j : ℝ)
  let A' := A + 4*(D*c)
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hA' : 0 < A' := by positivity
  obtain ⟨B0, hB0, h⟩ := cofactor_typeII628 A' hA'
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
  let U (n : ℕ) := ∑ m ∈ R n, u m * v (n/m)
  let V (n : ℕ) := ∑ m ∈ R n, keep u m * keep v (n/m)
  let E (n : ℕ) := ∑ m ∈ R n, (u m * v (n/m) - keep u m * keep v (n/m))
  let W (n : ℕ) := ∑ m ∈ R n, small u m * small v (n/m)
  let phase (n : ℕ) := fourier ((n ^ 2 : ℕ) : ℤ) (α : AddCircle (1 : ℝ))
  let Q (w : ℕ → ℂ) := quadraticEnergy S y α x (2*x) w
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
    rw [mul_sum]
    refine sum_congr rfl fun m hm => ?_
    have hm0 := (Nat.pos_of_mem_divisors (mem_filter.mp hm).1).ne'
    have hv := Nat.mem_divisors.mp (mem_filter.mp hm).1
    have hn0 := (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hv.2) hv.1)
      (Nat.pos_of_ne_zero hm0)).ne'
    rw [hkeep u m hm0, hkeep v (n/m) hn0, Complex.ofReal_pow]
    ring
  have hdiff (n : ℕ) : U n = V n + E n := by
    simp only [U, V, E, sum_sub_distrib]
    abel
  have hqW : Q W ≤ C * y ^ 2 / L ^ A' :=
    h x y ((le_max_left _ _).trans hx) hy hyU α q a hcop hqL hqU happ M hML hMU
      (small u) (small v) (hsmall u hu) (hsmall v hv)
  have hphase (n : ℕ) : ‖phase n‖ = 1 := by
    dsimp only [phase]
    rw [fourier_apply]
    exact Circle.norm_coe _
  have hQ (w : ℕ → ℂ) : Q w =
      ∫ t in x..2*x, ‖∑ n ∈ S.filter
        (fun n : ℕ => t < (n : ℝ)^2 ∧ (n : ℝ)^2 ≤ t+y), w n * phase n‖ ^ 2 := rfl
  have hQV : Q V = (K ^ 2) ^ 2 * Q W := by
    rw [hQ V, hQ W, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t _ => ?_
    simp_rw [hV, mul_assoc, ← mul_sum, norm_mul, Complex.norm_real, Real.norm_eq_abs,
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
    have hmass := type_two_truncation_mass x D c M hx4 hc.le r hr.le u v hu hv
    change (∑ n ∈ S, ‖E n‖ ^ 2) ≤ 2*2^j*Real.sqrt x*L^(j : ℝ)/T at hmass
    rw [hQ]
    refine (quadratic_window_energy_le_mass S x y hx0 hy (fun n => E n * phase n)).trans ?_
    simp_rw [norm_mul, hphase, mul_one]
    refine (mul_le_mul_of_nonneg_left hmass (by positivity)).trans_eq ?_
    dsimp only [C', T, D]
    rw [Real.rpow_add hL]
    field_simp [(Real.sqrt_pos.mpr hx0).ne',
      (Real.rpow_pos_of_pos hL (j : ℝ)).ne']
    ring
  have htri : Q U ≤ 2 * Q V + 2 * Q E := by
    rw [hQ U, hQ V, hQ E, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add]
    · apply intervalIntegral.integral_mono_on (by linarith)
      · exact Eq33RouteD.short_sum_sq_intervalIntegrable S (fun n => U n * phase n) y x (2*x)
      · exact ((Eq33RouteD.short_sum_sq_intervalIntegrable S (fun n => V n * phase n) y x
          (2*x)).const_mul 2).add ((Eq33RouteD.short_sum_sq_intervalIntegrable S
          (fun n => E n * phase n) y x (2*x)).const_mul 2)
      · intro t _
        simp_rw [hdiff, add_mul, sum_add_distrib]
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

/-- P0088 page 10 Lemma 3.2 with both fixed divisor powers.
Regrouping the products gives the exact sealed quadratic Type II estimate. -/
theorem lemma32_clean : type_of% @Prep1122KLLemma31Cases.lemma32 := by
  intro A c hA hc
  obtain ⟨B0, hB0, h⟩ := type_two_divisor_power_energy A c hA hc
  refine ⟨B0, hB0, fun B hB => ?_⟩
  obtain ⟨C, x0, hC, hx0, h⟩ := h B hB
  refine ⟨C, x0, hC, by linarith, ?_⟩
  intro x y hx hyL hyU α q a hcop hqL hqU happ u v hu hv M hML hMU
  have hx4 : 4 ≤ x := hx0.trans hx
  have hxpos : 0 < x := by linarith
  let N := ⌊Real.sqrt (3*x)⌋₊
  let S := Finset.range (N+1)
  let R := (Finset.range (⌊2*M⌋₊ + 1)).filter (fun m : ℕ => M ≤ (m : ℝ) ∧ (m : ℝ) < 2*M)
  let χ (n : ℕ) := fourier ((n ^ 2 : ℕ) : ℤ) (α : AddCircle (1 : ℝ))
  let P (t : ℝ) (n : ℕ) := t < (n : ℝ) ^ 2 ∧ (n : ℝ) ^ 2 ≤ t + y
  let F (n : ℕ) := ∑ m ∈ n.divisors.filter (fun m : ℕ => M ≤ (m : ℝ) ∧ (m : ℝ) < 2*M), u m * v (n/m)
  have hM : 0 < M := (Real.rpow_pos_of_pos (Real.log_pos (by linarith)) _).trans_le hML
  have hR (m : ℕ) (hm : m ∈ R) : 0 < m := by
    exact_mod_cast hM.trans_le (Finset.mem_filter.mp hm).2.1
  have hP (t : ℝ) (ht : t ∈ Set.Icc x (2*x)) (n : ℕ) (hn : P t n) : 0 < n ∧ n ≤ N := by
    obtain ⟨hn0, hnN⟩ := Prep1122KLLemma31Cases.window_n_bound hxpos hyU ht.1 ht.2 n hn
    exact ⟨Nat.pos_of_ne_zero hn0, hnN⟩
  have hR' (m : ℕ) : m ∈ R ↔ M ≤ (m : ℝ) ∧ (m : ℝ) < 2*M := by
    refine ⟨fun hm => (Finset.mem_filter.mp hm).2, fun hm => ?_⟩
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor hm.2.le)), hm⟩
  refine le_of_eq_of_le ?_ (h x y hx hyL hyU α q a hcop hqL hqU happ M hML hMU u v hu hv)
  unfold quadraticEnergy
  refine intervalIntegral.integral_congr fun t ht => ?_
  rw [Set.uIcc_of_le (by linarith)] at ht
  change ‖∑ m ∈ R, ∑ k ∈ S.filter (fun k => P t (m*k)), u m * v k * χ (m*k)‖ ^ 2 =
    ‖∑ n ∈ S.filter (P t), F n * χ n‖ ^ 2
  rw [upper_half_bilinear_reindex R N u v χ (P t) hR (hP t ht)]
  simp_rw [hR']
  rfl

end LeanLab.KumchevLiu2007.Task791
