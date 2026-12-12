/-
Kumchev and Liu 2007, arXiv 0801.0130, page 10 Lemma 3.2 and display 41.
Liu and Zhan 1997, pages 381 and 382, displays 10, 13 and 14.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.KumchevLiu2007.SPLIT_upper_half_type_two
import LeanLab.KumchevLiu2007.LiuZhanDivisorMoments762
import LeanLab.KumchevLiu2007.QuadraticEnergy674
import LeanLab.KumchevLiu2007.Prep1122KLLemma31Cases
import LeanLab.KumchevLiu2007.Split1122KLLemma34M1
import LeanLab.KumchevLiu2007.SPLIT_upper_half_bilinear_reindex

namespace LeanLab.KumchevLiu2007.BlockSplit628

open MeasureTheory
open scoped BigOperators Topology
attribute [local instance] Classical.propDecidable

/-- Page 10 Lemma 3.2. Cauchy bounds a short square sum by its window
cardinality and the square mass of the coefficients. Each square lies in the
moving window for an interval of length at most y. -/
theorem short_square_energy_le_mass (S : Finset ℕ) (c : ℕ → ℂ) (x y : ℝ)
    (hx : 0 < x) (hy : 0 ≤ y) :
    (∫ t in x..2 * x,
      ‖∑ n ∈ S.filter (fun n : ℕ => t < (n : ℝ) ^ 2 ∧ (n : ℝ) ^ 2 ≤ t + y), c n‖ ^ 2) ≤
      (y / Real.sqrt x + 1) * (y * ∑ n ∈ S, ‖c n‖ ^ 2) := by
  let R := y / Real.sqrt x + 1
  let g (n : ℕ) (t : ℝ) :=
    if t < (n : ℝ) ^ 2 ∧ (n : ℝ) ^ 2 ≤ t + y then ‖c n‖ ^ 2 else 0
  have hab : x ≤ 2 * x := by linarith
  have hR : 0 ≤ R := by dsimp [R]; positivity
  have hg (n : ℕ) : IntervalIntegrable (g n) volume x (2 * x) := by
    refine (intervalIntegrable_const (c := ‖c n‖ ^ 2)).mono_fun' ?_ ?_
    · exact (Measurable.ite
        ((measurableSet_lt measurable_id measurable_const).inter
          (measurableSet_le measurable_const (measurable_id.add_const y)))
        measurable_const measurable_const).aestronglyMeasurable
    · exact Filter.Eventually.of_forall fun t => by
        dsimp [g]
        split_ifs <;> simp
  have hsum : IntervalIntegrable (fun t => ∑ n ∈ S, g n t) volume x (2 * x) := by
    convert IntervalIntegrable.sum S (fun n _ => hg n) using 1
    ext t
    rw [Finset.sum_apply]
  have hpoint (t : ℝ) (ht : t ∈ Set.Icc x (2 * x)) :
      ‖∑ n ∈ S.filter (fun n : ℕ => t < (n : ℝ) ^ 2 ∧ (n : ℝ) ^ 2 ≤ t + y), c n‖ ^ 2 ≤
        R * ∑ n ∈ S, g n t := by
    let T := S.filter (fun n : ℕ => t < (n : ℝ) ^ 2 ∧ (n : ℝ) ^ 2 ≤ t + y)
    have hcard : (T.card : ℝ) ≤ R :=
      Split1122KLLemma34M1.card_short_squares_le S x t y hx (by linarith [ht.1]) hy
    have hcs : (∑ n ∈ T, ‖c n‖) ^ 2 ≤ (T.card : ℝ) * ∑ n ∈ T, ‖c n‖ ^ 2 := by
      simpa using Finset.sum_mul_sq_le_sq_mul_sq T (fun _ => (1 : ℝ)) (fun n => ‖c n‖)
    change ‖∑ n ∈ T, c n‖ ^ 2 ≤ _
    refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans (hcs.trans ?_)
    rw [show (∑ n ∈ T, ‖c n‖ ^ 2) = ∑ n ∈ S, g n t from Finset.sum_filter _ _]
    exact mul_le_mul_of_nonneg_right hcard (Finset.sum_nonneg fun n _ => by
      dsimp [g]
      split_ifs <;> positivity)
  refine (intervalIntegral.integral_mono_on hab
    (Eq33RouteD.short_sum_sq_intervalIntegrable S c y x (2 * x)) (hsum.const_mul R) hpoint).trans ?_
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_finsetSum (fun n _ => hg n)]
  change R * _ ≤ R * _
  refine mul_le_mul_of_nonneg_left ?_ hR
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun n _ => ?_
  have hpair := Task674.short_pair_integral ((n : ℝ) ^ 2) ((n : ℝ) ^ 2) y x (2 * x)
    (‖c n‖ ^ 2) hab
  simp only [and_self] at hpair
  change (∫ t in x..2 * x, g n t) = _ at hpair
  rw [hpair]
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  exact (Task674.short_overlap_le_triangle _ _ _ _ _).trans_eq (by simp [hy])

/-- Page 10 Lemmas 3.1 and 3.2. A pointwise divisor-moment bound with the
matching logarithmic cutoff controls the energy of the discarded terms. -/
theorem short_square_divisor_tail_le (x y A : ℝ) (r : ℕ) (hr : 0 < r)
    (hx4 : 4 ≤ x) (hxy : Real.sqrt x ≤ y) (rest : ℕ → ℂ)
    (hrest : ∀ n : ℕ, ‖rest n‖ ^ 2 ≤
      (n.divisors.card : ℝ) ^ r / Real.log x ^ (A + ((2 ^ r - 1 : ℕ) : ℝ))) :
    (∫ t in x..2 * x,
      ‖∑ n ∈ (Finset.range (⌊Real.sqrt (3 * x)⌋₊ + 1)).filter
        (fun n : ℕ => t < (n : ℝ) ^ 2 ∧ (n : ℝ) ^ 2 ≤ t + y), rest n‖ ^ 2) ≤
      4 * (2 : ℝ) ^ (2 ^ r - 1 : ℕ) * y ^ 2 / Real.log x ^ A := by
  let L := Real.log x
  let R := Real.sqrt x
  let d := 2 ^ r - 1
  let J := A + (d : ℝ)
  let z := L ^ J
  let N := ⌊Real.sqrt (3 * x)⌋₊
  let S := Finset.range (N + 1)
  let win (t : ℝ) := S.filter (fun n : ℕ => t < (n : ℝ) ^ 2 ∧ (n : ℝ) ^ 2 ≤ t + y)
  have hxpos : 0 < x := by linarith
  have hR : 0 < R := Real.sqrt_pos.2 hxpos
  have hy : 0 < y := hR.trans_le hxy
  have hL : 1 ≤ L := (Real.le_log_iff_exp_le hxpos).2 (Real.exp_one_lt_three.le.trans (by linarith))
  have hLpos : 0 < L := by linarith
  have hz : 0 < z := Real.rpow_pos_of_pos hLpos _
  have hN : (N : ℝ) ≤ 2 * R := (Nat.floor_le (Real.sqrt_nonneg _)).trans (by
    change Real.sqrt (3 * x) ≤ 2 * Real.sqrt x
    rw [Real.sqrt_le_iff]
    exact ⟨by positivity, by nlinarith [Real.sq_sqrt hxpos.le]⟩)
  have hNx : (N : ℝ) ≤ x := (Nat.floor_le (Real.sqrt_nonneg _)).trans
    (Real.sqrt_le_iff.mpr ⟨hxpos.le, by nlinarith [mul_nonneg hxpos.le (show 0 ≤ x - 3 by linarith)]⟩)
  have hNpos : (0 : ℝ) < N := by
    have h1 : 1 ≤ N := Nat.le_floor (by
      norm_num only [Nat.cast_one]
      exact Real.le_sqrt_of_sq_le (by linarith))
    exact_mod_cast h1
  have hlogN : 1 + Real.log (N : ℝ) ≤ 2 * L := by
    have := Real.log_le_log hNpos hNx
    linarith
  have hlogN0 : 0 ≤ 1 + Real.log (N : ℝ) := by
    have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast Nat.succ_le_of_lt (by exact_mod_cast hNpos)
    linarith [Real.log_nonneg hN1]
  have hmass : ∑ n ∈ S, ‖rest n‖ ^ 2 ≤ 2 * (2 : ℝ) ^ d * R / L ^ A := by
    have hset : ∑ n ∈ S, (n.divisors.card : ℝ) ^ r =
        ∑ n ∈ Finset.Icc 1 N, (n.divisors.card : ℝ) ^ r := by
      symm
      apply Finset.sum_subset
      · intro n hn
        rw [Finset.mem_Icc] at hn
        exact Finset.mem_range.2 (by omega)
      · intro n hn hn'
        have hn0 : n = 0 := by
          change n ∈ Finset.range (N + 1) at hn
          rw [Finset.mem_range] at hn
          rw [Finset.mem_Icc, not_and_or] at hn'
          omega
        subst n
        simp [zero_pow hr.ne']
    calc
      _ ≤ ∑ n ∈ S, (n.divisors.card : ℝ) ^ r / z := Finset.sum_le_sum fun n _ => hrest n
      _ = (∑ n ∈ Finset.Icc 1 N, (n.divisors.card : ℝ) ^ r) / z := by rw [← Finset.sum_div, hset]
      _ ≤ ((N : ℝ) * (1 + Real.log (N : ℝ)) ^ d) / z :=
        div_le_div_of_nonneg_right (liu_zhan_divisor_moment762 r N) hz.le
      _ ≤ ((2 * R) * (2 * L) ^ d) / z := div_le_div_of_nonneg_right
        (mul_le_mul hN (pow_le_pow_left₀ hlogN0 hlogN d) (by positivity) (by positivity)) hz.le
      _ = _ := by
        dsimp only [z, J]
        rw [mul_pow, Real.rpow_add hLpos, Real.rpow_natCast]
        field_simp
  change (∫ t in x..2 * x, ‖∑ n ∈ win t, rest n‖ ^ 2) ≤ 4 * (2 : ℝ) ^ d * y ^ 2 / L ^ A
  have hyR : 1 ≤ y / R := (le_div_iff₀ hR).2 (by simpa using hxy)
  calc
    _ ≤ (y / R + 1) * (y * ∑ n ∈ S, ‖rest n‖ ^ 2) := short_square_energy_le_mass S rest x y hxpos hy.le
    _ ≤ (2 * (y / R)) * (y * (2 * (2 : ℝ) ^ d * R / L ^ A)) :=
      mul_le_mul (by linarith)
        (mul_le_mul_of_nonneg_left hmass hy.le) (by positivity) (by positivity)
    _ = _ := by
      field_simp
      norm_num

/-- Page 10 Lemma 3.2 and Liu and Zhan display 10. A product coefficient
discarded by the divisor-count cutoff has its squared norm bounded by one
higher divisor moment divided by the cutoff. -/
theorem type_two_discarded_coeff_le (n j : ℕ) (z : ℝ) (hz : 0 < z)
    (T : Finset ℕ) (hT : T ⊆ n.divisors) (a b : ℕ → ℂ)
    (ha : ∀ m ≠ 0, ‖a m‖ ≤ (m.divisors.card : ℝ) ^ j)
    (hb : ∀ k ≠ 0, ‖b k‖ ≤ (k.divisors.card : ℝ) ^ j) :
    ‖∑ m ∈ T,
      if (m.divisors.card : ℝ) ≤ z ∧ ((n / m).divisors.card : ℝ) ≤ z then 0
      else a m * b (n / m)‖ ^ 2 ≤ (n.divisors.card : ℝ) ^ (4 * j + 3) / z := by
  let d := (n.divisors.card : ℝ)
  let f (m : ℕ) :=
    if (m.divisors.card : ℝ) ≤ z ∧ ((n / m).divisors.card : ℝ) ≤ z then 0
    else a m * b (n / m)
  have hc (m : ℕ) (hm : m ∈ T) :
      0 < m ∧ 0 < n / m ∧ (m.divisors.card : ℝ) ≤ d ∧ ((n / m).divisors.card : ℝ) ≤ d := by
    have hmd := hT hm
    have hm0 := Nat.pos_of_mem_divisors hmd
    have hkm := Nat.div_pos (Nat.divisor_le hmd) hm0
    obtain ⟨hdvd, hn0⟩ := Nat.mem_divisors.mp hmd
    refine ⟨hm0, hkm, ?_, ?_⟩
    · change (m.divisors.card : ℝ) ≤ n.divisors.card
      exact_mod_cast Finset.card_le_card (Nat.divisors_subset_of_dvd hn0 hdvd)
    · change ((n / m).divisors.card : ℝ) ≤ n.divisors.card
      exact_mod_cast Finset.card_le_card
        (Nat.divisors_subset_of_dvd hn0 (Nat.div_dvd_of_dvd hdvd))
  by_cases h : d ≤ z
  · have hs : ∑ m ∈ T, f m = 0 := Finset.sum_eq_zero fun m hm =>
      ite_eq_left ⟨(hc m hm).2.2.1.trans h, (hc m hm).2.2.2.trans h⟩
    change ‖∑ m ∈ T, f m‖ ^ 2 ≤ _
    rw [hs, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0)]
    positivity
  · have hd : 0 ≤ d := Nat.cast_nonneg _
    have hsum : ‖∑ m ∈ T, f m‖ ≤ d ^ (2 * j + 1) := by
      refine (norm_sum_le _ _).trans ?_
      calc
        _ ≤ ∑ m ∈ T, d ^ (j + j) := by
          refine Finset.sum_le_sum fun m hm => ?_
          obtain ⟨hm0, hk0, hmd, hkd⟩ := hc m hm
          dsimp [f]
          split_ifs
          · rw [norm_zero]
            positivity
          · rw [norm_mul, pow_add]
            exact mul_le_mul
              ((ha m hm0.ne').trans (pow_le_pow_left₀ (Nat.cast_nonneg _) hmd j))
              ((hb (n / m) hk0.ne').trans (pow_le_pow_left₀ (Nat.cast_nonneg _) hkd j))
              (norm_nonneg _) (by positivity)
        _ = (T.card : ℝ) * d ^ (j + j) := by simp
        _ ≤ d * d ^ (j + j) := mul_le_mul_of_nonneg_right
          (by change (T.card : ℝ) ≤ n.divisors.card; exact_mod_cast Finset.card_le_card hT)
          (by positivity)
        _ = _ := by rw [two_mul, pow_succ, mul_comm]
    change ‖∑ m ∈ T, f m‖ ^ 2 ≤ d ^ (4 * j + 3) / z
    refine (pow_le_pow_left₀ (norm_nonneg _) hsum 2).trans ((le_div_iff₀ hz).2 ?_)
    calc
      _ ≤ (d ^ (2 * j + 1)) ^ 2 * d :=
        mul_le_mul_of_nonneg_left (le_of_not_ge h) (by positivity)
      _ = _ := by rw [← pow_mul, ← pow_succ]; congr 1; omega

/-- P0088 page 10 Lemma 3.2 and display 41. Both coefficient sequences may
grow as any fixed positive power of the divisor count. Group the sum by
the product and apply the bounded coefficient estimate to the truncated
sequences. Liu and Zhan display 10 controls the discarded mass. -/
theorem lemma32_grouped (A c : ℝ) (hA : 0 < A) (hc : 0 < c) :
    ∃ B0 : ℝ, 0 < B0 ∧ ∀ B : ℝ, B0 ≤ B →
      ∃ C x0 : ℝ, 0 < C ∧ 4 ≤ x0 ∧ ∀ x y : ℝ, x0 ≤ x →
        Real.sqrt x ≤ y → y ≤ x →
        ∀ α : ℝ, ∀ q : ℕ, ∀ a : ℤ, IsCoprime a (q : ℤ) →
        Real.log x ^ B ≤ (q : ℝ) → (q : ℝ) ≤ y / Real.log x ^ B →
        |α - (a : ℝ) / (q : ℝ)| < 1 / (q : ℝ) ^ 2 →
        ∀ am bk : ℕ → ℂ, (∀ m ≠ 0, ‖am m‖ ≤ (m.divisors.card : ℝ) ^ c) →
        (∀ k ≠ 0, ‖bk k‖ ≤ (k.divisors.card : ℝ) ^ c) →
        ∀ M : ℝ, Real.log x ^ B ≤ M → M ≤ y / Real.sqrt x / Real.log x ^ B →
        (∫ t in x..2 * x,
          ‖∑ n ∈ (Finset.range (⌊Real.sqrt (3 * x)⌋₊ + 1)).filter
            (fun n : ℕ => t < (n : ℝ) ^ 2 ∧ (n : ℝ) ^ 2 ≤ t + y),
            (∑ m ∈ n.divisors.filter (fun m : ℕ => M ≤ (m : ℝ) ∧ (m : ℝ) < 2 * M),
              am m * bk (n / m)) *
              fourier ((n ^ 2 : ℕ) : ℤ) (α : AddCircle (1 : ℝ))‖ ^ 2) ≤
          C * y ^ 2 / Real.log x ^ A := by
  let j := ⌈c⌉₊
  let r := 4 * j + 3
  let d := 2 ^ r - 1
  let J : ℝ := A + (d : ℝ)
  let A' : ℝ := A + (J * j) * 4
  have hJ : 0 < J := by dsimp [J]; positivity
  have hA' : 0 < A' := by dsimp [A']; positivity
  obtain ⟨B0, hB0, hTypeII⟩ := lower_half_type_two A' hA'
  refine ⟨B0, hB0, fun B hB => ?_⟩
  obtain ⟨C, x0, hC, hx0, hTypeII⟩ := hTypeII B hB
  refine ⟨2 * C + 8 * (2 : ℝ) ^ d, max x0 4, by positivity, le_max_right _ _, ?_⟩
  intro x y hx hxy hyx α q a hcop hqL hqU hα am bk ham hbk M hM hMV
  let L := Real.log x
  let R := Real.sqrt x
  let z := L ^ J
  let s := L ^ (J * j)
  let N := ⌊Real.sqrt (3 * x)⌋₊
  let S := Finset.range (N + 1)
  let T (n : ℕ) := n.divisors.filter (fun m : ℕ => M ≤ (m : ℝ) ∧ (m : ℝ) < 2 * M)
  let phase (n : ℕ) := fourier ((n ^ 2 : ℕ) : ℤ) (α : AddCircle (1 : ℝ))
  let cap (g : ℕ → ℂ) (n : ℕ) := if n ≠ 0 ∧ (n.divisors.card : ℝ) ≤ z then g n else 0
  let u (m : ℕ) := cap am m / (s : ℂ)
  let v (k : ℕ) := cap bk k / (s : ℂ)
  let full (n : ℕ) := (∑ m ∈ T n, am m * bk (n / m)) * phase n
  let small (n : ℕ) := (∑ m ∈ T n, cap am m * cap bk (n / m)) * phase n
  let rest (n : ℕ) := (∑ m ∈ T n,
    if (m.divisors.card : ℝ) ≤ z ∧ ((n / m).divisors.card : ℝ) ≤ z then 0
    else am m * bk (n / m)) * phase n
  let normalized (n : ℕ) := (∑ m ∈ T n, u m * v (n / m)) * phase n
  let win (t : ℝ) := S.filter (fun n : ℕ => t < (n : ℝ) ^ 2 ∧ (n : ℝ) ^ 2 ≤ t + y)
  have hx4 : 4 ≤ x := (le_max_right _ _).trans hx
  have hxpos : 0 < x := by linarith
  have hR : 0 < R := Real.sqrt_pos.2 hxpos
  have hy : 0 < y := hR.trans_le hxy
  have hab : x ≤ 2 * x := by linarith
  have hL : 1 ≤ L := (Real.le_log_iff_exp_le hxpos).2 (Real.exp_one_lt_three.le.trans (by linarith))
  have hLpos : 0 < L := by linarith
  have hz : 0 < z := Real.rpow_pos_of_pos hLpos _
  have hs : 0 < s := Real.rpow_pos_of_pos hLpos _
  have hncard {n : ℕ} (hn : n ≠ 0) : (1 : ℝ) ≤ n.divisors.card := by
    have h := Finset.card_pos.mpr ⟨1, Nat.mem_divisors.2 ⟨one_dvd n, hn⟩⟩
    exact_mod_cast h
  have hnat (g : ℕ → ℂ) (hg : ∀ n ≠ 0, ‖g n‖ ≤ (n.divisors.card : ℝ) ^ c)
      (n : ℕ) (hn : n ≠ 0) : ‖g n‖ ≤ (n.divisors.card : ℝ) ^ j := by
    rw [← Real.rpow_natCast]
    exact (hg n hn).trans (Real.rpow_le_rpow_of_exponent_le (hncard hn) (Nat.le_ceil c))
  have hcap (g : ℕ → ℂ) (hg : ∀ n ≠ 0, ‖g n‖ ≤ (n.divisors.card : ℝ) ^ c)
      (n : ℕ) : ‖cap g n‖ ≤ s := by
    by_cases hn : n ≠ 0 ∧ (n.divisors.card : ℝ) ≤ z
    · rw [show cap g n = g n from ite_eq_left hn]
      refine ((hnat g hg n hn.1).trans (pow_le_pow_left₀ (Nat.cast_nonneg _) hn.2 j)).trans_eq ?_
      dsimp only [z, s]
      rw [← Real.rpow_natCast, ← Real.rpow_mul hLpos.le]
    · rw [show cap g n = 0 from ite_eq_right hn, norm_zero]
      exact hs.le
  have hu (n : ℕ) : ‖u n‖ ≤ 1 := by
    dsimp only [u]
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs]
    exact (div_le_one hs).2 (hcap am ham n)
  have hv (n : ℕ) (hn : n ≠ 0) : ‖v n‖ ≤ (n.divisors.card : ℝ) := by
    dsimp only [v]
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs]
    exact ((div_le_one hs).2 (hcap bk hbk n)).trans (hncard hn)
  have hnormal :
      (∫ t in x..2 * x, ‖∑ n ∈ win t, normalized n‖ ^ 2) ≤ C * y ^ 2 / L ^ A' :=
    hTypeII x y ((le_max_left _ _).trans hx) hxy hyx α q a hcop hqL hqU hα u v hu hv M hM hMV
  have hsC : (s : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
  have hsmall (n : ℕ) : small n = (s : ℂ) ^ 2 * normalized n := by
    dsimp only [small, normalized]
    rw [← mul_assoc, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun m _ => ?_
    dsimp only [u, v]
    field_simp
  have hsmallEnergy : (∫ t in x..2 * x, ‖∑ n ∈ win t, small n‖ ^ 2) ≤
      C * y ^ 2 / L ^ A := by
    simp_rw [hsmall, ← Finset.mul_sum, norm_mul, norm_pow, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos hs, mul_pow]
    rw [intervalIntegral.integral_const_mul, ← pow_mul]
    norm_num only [Nat.reduceMul]
    refine (mul_le_mul_of_nonneg_left hnormal (by positivity)).trans_eq ?_
    have hpow : s ^ (4 : ℕ) = L ^ ((J * j) * 4) := by
      dsimp only [s]
      rw [← Real.rpow_mul_natCast hLpos.le]
      norm_num
    rw [hpow, show A' = A + (J * j) * 4 from rfl, Real.rpow_add hLpos]
    field_simp
  have hrest (n : ℕ) : ‖rest n‖ ^ 2 ≤ (n.divisors.card : ℝ) ^ r / z := by
    have hphase : ‖phase n‖ = 1 := by
      dsimp only [phase]
      rw [fourier_apply, Circle.norm_coe]
    dsimp only [rest]
    rw [norm_mul, hphase, mul_one]
    exact type_two_discarded_coeff_le n j z hz (T n) (Finset.filter_subset _ _) am bk
      (hnat am ham) (hnat bk hbk)
  have hrestEnergy := short_square_divisor_tail_le x y A r (by dsimp [r]; omega) hx4 hxy rest hrest
  have hadd (n : ℕ) : full n = small n + rest n := by
    dsimp only [full, small, rest]
    rw [← add_mul, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun m hm => ?_
    have hmd := (Finset.mem_filter.mp hm).1
    have hm0 := (Nat.pos_of_mem_divisors hmd).ne'
    have hk0 := (Nat.div_pos (Nat.divisor_le hmd) (Nat.pos_of_mem_divisors hmd)).ne'
    by_cases h1 : (m.divisors.card : ℝ) ≤ z <;>
      by_cases h2 : ((n / m).divisors.card : ℝ) ≤ z <;> simp [cap, hm0, hk0, h1, h2]
  change (∫ t in x..2 * x, ‖∑ n ∈ win t, full n‖ ^ 2) ≤ _
  calc
    _ ≤ ∫ t in x..2 * x, 2 * ‖∑ n ∈ win t, small n‖ ^ 2 + 2 * ‖∑ n ∈ win t, rest n‖ ^ 2 := by
      apply intervalIntegral.integral_mono_on hab (Eq33RouteD.short_sum_sq_intervalIntegrable S full y x (2 * x))
        (((Eq33RouteD.short_sum_sq_intervalIntegrable S small y x (2 * x)).const_mul 2).add
          ((Eq33RouteD.short_sum_sq_intervalIntegrable S rest y x (2 * x)).const_mul 2))
      intro t _
      simp_rw [hadd, Finset.sum_add_distrib]
      simpa only [sub_neg_eq_add, norm_neg] using
        Eq33RouteD.norm_sub_sq_le (∑ n ∈ win t, small n) (-(∑ n ∈ win t, rest n))
    _ = 2 * (∫ t in x..2 * x, ‖∑ n ∈ win t, small n‖ ^ 2) +
        2 * (∫ t in x..2 * x, ‖∑ n ∈ win t, rest n‖ ^ 2) := by
      rw [intervalIntegral.integral_add
        ((Eq33RouteD.short_sum_sq_intervalIntegrable S small y x (2 * x)).const_mul 2)
        ((Eq33RouteD.short_sum_sq_intervalIntegrable S rest y x (2 * x)).const_mul 2)]
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    _ ≤ 2 * (C * y ^ 2 / L ^ A) + 2 * (4 * (2 : ℝ) ^ d * y ^ 2 / L ^ A) := by gcongr
    _ = _ := by ring

/-- P0088 page 10 Lemma 3.2 and page 11 display 42. Reindex the short
bilinear sum by each product and its first divisor throughout the window. -/
theorem type_two_energy_eq_grouped (x y M α : ℝ) (hxpos : 0 < x) (hyx : y ≤ x)
    (hMpos : 0 < M) (am bk : ℕ → ℂ) :
    (∫ t in x..2 * x,
      ‖∑ m ∈ (Finset.range (⌊2 * M⌋₊ + 1)).filter
          (fun m : ℕ => M ≤ (m : ℝ) ∧ (m : ℝ) < 2 * M),
        ∑ k ∈ (Finset.range (⌊Real.sqrt (3 * x)⌋₊ + 1)).filter
          (fun k : ℕ => t < ((m * k : ℕ) : ℝ) ^ 2 ∧ ((m * k : ℕ) : ℝ) ^ 2 ≤ t + y),
        am m * bk k * fourier (((m * k) ^ 2 : ℕ) : ℤ) (α : AddCircle (1 : ℝ))‖ ^ 2) =
    (∫ t in x..2 * x,
      ‖∑ n ∈ (Finset.range (⌊Real.sqrt (3 * x)⌋₊ + 1)).filter
        (fun n : ℕ => t < (n : ℝ) ^ 2 ∧ (n : ℝ) ^ 2 ≤ t + y),
        (∑ m ∈ n.divisors.filter (fun m : ℕ => M ≤ (m : ℝ) ∧ (m : ℝ) < 2 * M),
          am m * bk (n / m)) * fourier ((n ^ 2 : ℕ) : ℤ) (α : AddCircle (1 : ℝ))‖ ^ 2) := by
  apply intervalIntegral.integral_congr
  intro t ht
  have ht' : t ∈ Set.Icc x (2 * x) := by
    rw [Set.uIcc_of_le (by linarith : x ≤ 2 * x)] at ht
    exact ht
  let R := (Finset.range (⌊2 * M⌋₊ + 1)).filter (fun m : ℕ => M ≤ (m : ℝ) ∧ (m : ℝ) < 2 * M)
  let N := ⌊Real.sqrt (3 * x)⌋₊
  let g (n : ℕ) := fourier ((n ^ 2 : ℕ) : ℤ) (α : AddCircle (1 : ℝ))
  let P (n : ℕ) := t < (n : ℝ) ^ 2 ∧ (n : ℝ) ^ 2 ≤ t + y
  have hR (m : ℕ) (hm : m ∈ R) : 0 < m := by
    have : (0 : ℝ) < m := hMpos.trans_le (Finset.mem_filter.mp hm).2.1
    exact_mod_cast this
  have hP (n : ℕ) (hn : P n) : 0 < n ∧ n ≤ N := by
    obtain ⟨h0, hN⟩ := Prep1122KLLemma31Cases.window_n_bound hxpos hyx ht'.1 ht'.2 n hn
    exact ⟨Nat.pos_of_ne_zero h0, hN⟩
  have hfilter (n : ℕ) : n.divisors.filter (fun m => m ∈ R) =
      n.divisors.filter (fun m : ℕ => M ≤ (m : ℝ) ∧ (m : ℝ) < 2 * M) := by
    ext m
    simp only [R, Finset.mem_filter, Finset.mem_range]
    constructor
    · tauto
    · rintro ⟨hm, hM₁, hM₂⟩
      exact ⟨hm, Nat.lt_succ_of_le (Nat.le_floor hM₂.le), hM₁, hM₂⟩
  have heq := upper_half_bilinear_reindex R N am bk g P hR hP
  simp_rw [hfilter] at heq
  exact congrArg (fun z : ℂ => ‖z‖ ^ 2) heq

/-- P0088 page 10 Lemma 3.2. The exact bilinear formulation of
`Prep1122KLLemma31Cases.lemma32` follows by reindexing the product form. -/
theorem lemma32_clean : type_of% @Prep1122KLLemma31Cases.lemma32 := by
  intro A c hA hc
  obtain ⟨B0, hB0, h⟩ := lemma32_grouped A c hA hc
  refine ⟨B0, hB0, fun B hB => ?_⟩
  obtain ⟨C, x0, hC, hx0, h⟩ := h B hB
  refine ⟨C, x0, hC, by linarith, ?_⟩
  intro x y hx hxy hyx α q a hcop hqL hqU hα am bk ham hbk M hM hMV
  have hxpos : 0 < x := by linarith
  have hLpos : 0 < Real.log x := Real.log_pos (by linarith)
  have hMpos : 0 < M := (Real.rpow_pos_of_pos hLpos B).trans_le hM
  rw [type_two_energy_eq_grouped x y M α hxpos hyx hMpos am bk]
  exact h x y hx hxy hyx α q a hcop hqL hqU hα am bk ham hbk M hM hMV

end LeanLab.KumchevLiu2007.BlockSplit628
