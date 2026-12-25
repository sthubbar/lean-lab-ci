/-
Decomposition of leaf_major84_noexc into provable leaf lemmas for task10158.
This file imports the target's module and opens the same namespaces.
Each leaf is one inequality, identity, or estimate strictly easier than the target.
-/
import LeanLab.ExceptionalSet.SPLIT_s5_S5_01_luzeros
import LeanLab.ExceptionalSet.MVMajorSing

namespace LeanLab.ExceptionalSet.SplitS5LuZeros
open LeanLab.ExceptionalSet
open LeanLab.ExceptionalSet.Lu2010Assembly
open LeanLab.ExceptionalSet.Lu2010Formula63
open LeanLab.ExceptionalSet.Lu2010ZeroIntegral
open LeanLab.ExceptionalSet.Lu2010Arcs
open LeanLab.ExceptionalSet.Lu2010Eq63
open Filter MeasureTheory Topology Finset Real

attribute [local instance] Classical.propDecidable

private theorem norm_ee_f8q3 (x : ℝ) : ‖Lu2010Orth.ee x‖ = 1 := by
  unfold Lu2010Orth.ee
  rw [show (2 * (Real.pi : ℂ) * Complex.I * (x : ℂ)) =
    ((2 * Real.pi * x : ℝ) : ℂ) * Complex.I by push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

private theorem ee_int_f8q3 (j : ℤ) : Lu2010Orth.ee (j : ℝ) = 1 := by
  unfold Lu2010Orth.ee
  rw [show (2 * (Real.pi : ℂ) * Complex.I * ((j : ℝ) : ℂ)) =
    (j : ℂ) * (2 * Real.pi * Complex.I) by push_cast; ring]
  exact Complex.exp_int_mul_two_pi_mul_I j

private theorem ee_period_int_f8q3 (j : ℤ) :
    Function.Periodic (fun z : ℝ => Lu2010Orth.ee ((j : ℝ) * z)) 1 := by
  intro z
  have h := Lu2010Orth.ee_add ((j : ℝ) * z) (j : ℝ)
  rw [ee_int_f8q3, mul_one] at h
  convert h using 1 <;> push_cast <;> ring

private theorem four_abs_le_norm_ee_sub_one_f8q3 {z : ℝ} (hz : |z| ≤ 1 / 2) :
    4 * |z| ≤ ‖Lu2010Orth.ee z - 1‖ := by
  have he : Lu2010Orth.ee z = Complex.exp (Complex.I * ((2 * Real.pi * z : ℝ) : ℂ)) := by
    unfold Lu2010Orth.ee
    congr 1
    push_cast
    ring
  rw [he, Complex.norm_exp_I_mul_ofReal_sub_one, norm_mul, Real.norm_eq_abs,
    Real.norm_eq_abs]
  have hpi := Real.pi_pos
  have key : 2 * |z| ≤ |Real.sin (2 * Real.pi * z / 2)| := by
    rw [show 2 * Real.pi * z / 2 = Real.pi * z by ring]
    rcases le_or_gt 0 z with h | h
    · rw [abs_of_nonneg h] at hz ⊢
      have hbound := Real.mul_le_sin (x := Real.pi * z) (by positivity) (by nlinarith)
      have e : 2 / Real.pi * (Real.pi * z) = 2 * z := by field_simp
      rw [e] at hbound
      rw [abs_of_nonneg (by linarith)]
      exact hbound
    · rw [abs_of_neg h] at hz ⊢
      have hbound := Real.mul_le_sin (x := Real.pi * -z) (by nlinarith) (by nlinarith)
      have e : 2 / Real.pi * (Real.pi * -z) = 2 * -z := by field_simp
      rw [e] at hbound
      rw [show Real.pi * z = -(Real.pi * -z) by ring, Real.sin_neg, abs_neg,
        abs_of_nonneg (by linarith)]
      exact hbound
  rw [abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  linarith

private theorem geom_sum_bound_f8q3 (A B : ℕ) (hAB : A ≤ B) (z : ℝ)
    (hz0 : 0 < |z|) (hz1 : |z| ≤ 1 / 2) :
    ‖∑ n ∈ Finset.Ioc A B, Lu2010Orth.ee (n * z)‖ ≤ 1 / (2 * |z|) := by
  set w : ℂ := Lu2010Orth.ee z with hw
  have hpow : ∀ n : ℕ, Lu2010Orth.ee (n * z) = w ^ n := by
    intro n
    rw [hw]
    unfold Lu2010Orth.ee
    rw [← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  have hw1 : ‖w‖ = 1 := by rw [hw]; exact norm_ee_f8q3 z
  have hsub := four_abs_le_norm_ee_sub_one_f8q3 hz1
  have hpos : 0 < ‖w - 1‖ := by rw [hw]; linarith
  have hne : w ≠ 1 := by
    intro h
    rw [h, sub_self, norm_zero] at hpos
    exact lt_irrefl _ hpos
  have hset : Finset.Ioc A B = Finset.Ico (A + 1) (B + 1) := by ext; simp
  simp_rw [hpow]
  rw [hset, geom_sum_Ico hne (by omega), norm_div]
  have hnum : ‖w ^ (B + 1) - w ^ (A + 1)‖ ≤ 2 := by
    calc
      _ ≤ ‖w ^ (B + 1)‖ + ‖w ^ (A + 1)‖ := norm_sub_le _ _
      _ = 2 := by rw [norm_pow, norm_pow, hw1]; norm_num
  rw [div_le_div_iff₀ hpos (by positivity)]
  nlinarith

private theorem period_pair_count_f8q3 (A B A' B' k : ℕ) :
    (∫ z in (-1 / 2 : ℝ)..(1 / 2),
      (∑ n ∈ Finset.Ioc A B, Lu2010Orth.ee (n * z)) *
      (∑ m ∈ Finset.Ioc A' B', Lu2010Orth.ee (m * z)) *
        Lu2010Orth.ee (-(k : ℝ) * z)) =
      (((Finset.Ioc A B ×ˢ Finset.Ioc A' B').filter
        (fun p : ℕ × ℕ => p.1 + p.2 = k)).card : ℂ) := by
  classical
  have hexpand (z : ℝ) :
      (∑ n ∈ Finset.Ioc A B, Lu2010Orth.ee (n * z)) *
        (∑ m ∈ Finset.Ioc A' B', Lu2010Orth.ee (m * z)) *
          Lu2010Orth.ee (-(k : ℝ) * z) =
        ∑ n ∈ Finset.Ioc A B, ∑ m ∈ Finset.Ioc A' B',
          Lu2010Orth.ee ((((n : ℤ) + m - k : ℤ) : ℝ) * z) := by
    rw [Finset.sum_mul_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro n _
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro m _
    rw [← Lu2010Orth.ee_add, ← Lu2010Orth.ee_add]
    congr 1
    push_cast
    ring
  simp_rw [hexpand]
  rw [intervalIntegral.integral_finset_sum (μ := MeasureTheory.volume)]
  swap
  · intro n _
    exact (continuous_finset_sum (Finset.Ioc A' B') fun m _ =>
      Lu2010Orth.ee_continuous (((n : ℤ) + m - k : ℤ) : ℝ)).intervalIntegrable
        (μ := MeasureTheory.volume) _ _
  have hinner (n : ℕ) :
      (∫ z in (-1 / 2 : ℝ)..(1 / 2), ∑ m ∈ Finset.Ioc A' B',
        Lu2010Orth.ee ((((n : ℤ) + m - k : ℤ) : ℝ) * z)) =
        ∑ m ∈ Finset.Ioc A' B', if n + m = k then (1 : ℂ) else 0 := by
    rw [intervalIntegral.integral_finset_sum (μ := MeasureTheory.volume)]
    swap
    · intro m _
      exact (Lu2010Orth.ee_continuous (((n : ℤ) + m - k : ℤ) : ℝ)).intervalIntegrable
        (μ := MeasureTheory.volume) _ _
    apply Finset.sum_congr rfl
    intro m _
    have h := Lu2010Orth.integral_ee ((n : ℤ) + m - k) (-1 / 2)
    norm_num only [show (-1 / 2 : ℝ) + 1 = 1 / 2 by norm_num] at h
    rw [neg_div, h]
    congr 1
    apply propext
    omega
  rw [Finset.sum_congr rfl (fun n _ => hinner n), ← Finset.sum_product', Finset.sum_boole]

private theorem pair_pointwise_f8q3 (A B A' B' k : ℕ) (hAB : A ≤ B) (hAB' : A' ≤ B')
    (z : ℝ) (hz0 : 0 < |z|) (hz1 : |z| ≤ 1 / 2) :
    ‖(∑ n ∈ Finset.Ioc A B, Lu2010Orth.ee (n * z)) *
      (∑ m ∈ Finset.Ioc A' B', Lu2010Orth.ee (m * z)) *
        Lu2010Orth.ee (-(k : ℝ) * z)‖ ≤ 1 / 4 * z ^ (-2 : ℤ) := by
  have h1 := geom_sum_bound_f8q3 A B hAB z hz0 hz1
  have h2 := geom_sum_bound_f8q3 A' B' hAB' z hz0 hz1
  rw [norm_mul, norm_mul, norm_ee_f8q3, mul_one]
  have hb : 1 / 4 * z ^ (-2 : ℤ) = (1 / (2 * |z|)) ^ 2 := by
    rw [zpow_neg, zpow_two, div_pow, mul_pow, sq_abs]
    field_simp
    norm_num
  rw [hb]
  calc
    _ ≤ (1 / (2 * |z|)) * (1 / (2 * |z|)) :=
      mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
    _ = (1 / (2 * |z|)) ^ 2 := by ring

private theorem arc_difference_f8q3 (f : ℝ → ℂ) (hc : Continuous f)
    (hp : Function.Periodic f 1)
    (hb : ∀ z : ℝ, 0 < |z| → |z| ≤ 1 / 2 → ‖f z‖ ≤ 1 / 4 * z ^ (-2 : ℤ))
    (r : ℝ) (hr0 : 0 < r) (hr1 : r ≤ 1 / 2) :
    ‖(∫ z in (-r)..r, f z) - ∫ z in (0 : ℝ)..1, f z‖ ≤ 1 / 2 * r⁻¹ := by
  have hii : ∀ a b : ℝ, IntervalIntegrable f MeasureTheory.volume a b :=
    fun a b => hc.intervalIntegrable a b
  have ht (a b : ℝ) (hab : a ≤ b) (h0 : (0 : ℝ) ∉ Set.uIcc a b)
      (hz : ∀ z ∈ Set.Ioc a b, 0 < |z| ∧ |z| ≤ 1 / 2) :
      ‖∫ z in a..b, f z‖ ≤ 1 / 4 * (a⁻¹ - b⁻¹) := by
    have hg : IntervalIntegrable (fun z : ℝ => 1 / 4 * z ^ (-2 : ℤ))
        MeasureTheory.volume a b :=
      (intervalIntegral.intervalIntegrable_zpow (Or.inr h0)).const_mul _
    refine (intervalIntegral.norm_integral_le_of_norm_le hab
      (Filter.Eventually.of_forall fun z hm => hb z (hz z hm).1 (hz z hm).2) hg).trans
        (le_of_eq ?_)
    rw [intervalIntegral.integral_const_mul, integral_zpow (Or.inr ⟨by norm_num, h0⟩)]
    norm_num
    ring
  have hsplit : (∫ z in (-(1 / 2) : ℝ)..(1 / 2), f z) =
      (∫ z in (-(1 / 2) : ℝ)..(-r), f z) + (∫ z in (-r)..r, f z) +
        ∫ z in r..(1 / 2), f z := by
    rw [intervalIntegral.integral_add_adjacent_intervals (hii _ _) (hii _ _),
      intervalIntegral.integral_add_adjacent_intervals (hii _ _) (hii _ _)]
  have hfull : (∫ z in (-(1 / 2) : ℝ)..(1 / 2), f z) = ∫ z in (0 : ℝ)..1, f z := by
    convert hp.intervalIntegral_add_eq (-(1 / 2)) 0 using 1 <;> norm_num
  have hL := ht (-(1 / 2)) (-r) (by linarith)
    (by rw [Set.uIcc_of_le (by linarith)]; intro h; simp only [Set.mem_Icc] at h; linarith)
    (by
      intro z hm
      obtain ⟨h1, h2⟩ := hm
      rw [abs_of_neg (by linarith)]
      constructor <;> linarith)
  have hR := ht r (1 / 2) hr1
    (by rw [Set.uIcc_of_le hr1]; intro h; simp only [Set.mem_Icc] at h; linarith)
    (by
      intro z hm
      obtain ⟨h1, h2⟩ := hm
      rw [abs_of_pos (by linarith)]
      constructor <;> linarith)
  have he : (∫ z in (-r)..r, f z) - ∫ z in (0 : ℝ)..1, f z =
      -(∫ z in (-(1 / 2) : ℝ)..(-r), f z) - ∫ z in r..(1 / 2), f z := by
    rw [← hfull, hsplit]
    ring
  rw [he]
  calc
    _ ≤ ‖∫ z in (-(1 / 2) : ℝ)..(-r), f z‖ + ‖∫ z in r..(1 / 2), f z‖ := by
      simpa only [norm_neg] using norm_sub_le (-(∫ z in (-(1 / 2) : ℝ)..(-r), f z)) _
    _ ≤ 1 / 4 * ((-(1 / 2))⁻¹ - (-r)⁻¹) + 1 / 4 * (r⁻¹ - (1 / 2)⁻¹) := add_le_add hL hR
    _ ≤ _ := by rw [inv_neg, inv_neg]; norm_num; linarith

private theorem truncation_pair_count_f8q3 (A B A' B' k : ℕ) (hAB : A ≤ B) (hAB' : A' ≤ B')
    (r : ℝ) (hr0 : 0 < r) (hr1 : r ≤ 1 / 2) :
    ‖(∫ z in (-r)..r,
      (∑ n ∈ Finset.Ioc A B, Lu2010Orth.ee (n * z)) *
      (∑ m ∈ Finset.Ioc A' B', Lu2010Orth.ee (m * z)) *
        Lu2010Orth.ee (-(k : ℝ) * z)) -
      (((Finset.Ioc A B ×ˢ Finset.Ioc A' B').filter
        (fun p : ℕ × ℕ => p.1 + p.2 = k)).card : ℂ)‖ ≤ 1 / 2 * r⁻¹ := by
  let f : ℝ → ℂ := fun z =>
    (∑ n ∈ Finset.Ioc A B, Lu2010Orth.ee (n * z)) *
      (∑ m ∈ Finset.Ioc A' B', Lu2010Orth.ee (m * z)) *
        Lu2010Orth.ee (-(k : ℝ) * z)
  have hsum (S : Finset ℕ) :
      Function.Periodic (fun z : ℝ => ∑ n ∈ S, Lu2010Orth.ee (n * z)) 1 := by
    intro z
    apply Finset.sum_congr rfl
    intro n _
    have h := ee_period_int_f8q3 (n : ℤ) z
    convert h using 1 <;> push_cast <;> ring
  have hp : Function.Periodic f 1 := by
    exact ((hsum _).mul (hsum _)).mul (by
      simpa only [Int.cast_neg, Int.cast_natCast] using ee_period_int_f8q3 (-(k : ℤ)))
  have hc : Continuous f := by
    dsimp [f]
    exact ((continuous_finset_sum (Finset.Ioc A B) fun n _ =>
      Lu2010Orth.ee_continuous (n : ℝ)).mul
      (continuous_finset_sum (Finset.Ioc A' B') fun m _ =>
        Lu2010Orth.ee_continuous (m : ℝ))).mul
        (Lu2010Orth.ee_continuous (-(k : ℝ)))
  have hfull : (∫ z in (0 : ℝ)..1, f z) =
      (((Finset.Ioc A B ×ˢ Finset.Ioc A' B').filter
        (fun p : ℕ × ℕ => p.1 + p.2 = k)).card : ℂ) := by
    have hshift : (∫ z in (0 : ℝ)..1, f z) = ∫ z in (-(1 / 2) : ℝ)..(1 / 2), f z := by
      convert hp.intervalIntegral_add_eq 0 (-(1 / 2)) using 1 <;> norm_num
    rw [hshift]
    dsimp [f]
    simpa only [neg_div] using period_pair_count_f8q3 A B A' B' k
  have h := arc_difference_f8q3 f hc hp (fun z hz0 hz1 =>
    pair_pointwise_f8q3 A B A' B' k hAB hAB' z hz0 hz1) r hr0 hr1
  rw [hfull] at h
  exact h

private theorem ee_eq_largeSieve_f8q3 (x : ℝ) :
    Lu2010Orth.ee x = LeanLab.PNTPort.LargeSieve.e x := by
  unfold Lu2010Orth.ee LeanLab.PNTPort.LargeSieve.e
  congr 1
  push_cast
  ring

private theorem plain_sum_eq_range_f8q3 {x y z : ℝ} {K : ℕ} (hx : x ≤ K) (hx0 : 0 ≤ x)
    (hy0 : 0 ≤ y) :
    (∑ n ∈ Finset.Ioc ⌊y⌋₊ ⌊x⌋₊, Lu2010Orth.ee (n * z)) =
      ∑ n ∈ Finset.range (K + 1),
        if y < n ∧ (n : ℝ) ≤ x then Lu2010Orth.ee (n * z) else 0 := by
  have hleft : (∑ n ∈ Finset.Ioc ⌊y⌋₊ ⌊x⌋₊, Lu2010Orth.ee (n * z)) =
      ∑ n ∈ Finset.Ioc ⌊y⌋₊ ⌊x⌋₊,
        if y < n ∧ (n : ℝ) ≤ x then Lu2010Orth.ee (n * z) else 0 := by
    apply Finset.sum_congr rfl
    intro n hn
    rw [if_pos]
    simp only [Finset.mem_Ioc] at hn
    exact ⟨(Nat.floor_lt' (by omega)).mp hn.1,
      (by exact_mod_cast hn.2 : (n : ℝ) ≤ (⌊x⌋₊ : ℕ)).trans (Nat.floor_le hx0)⟩
  rw [hleft]
  apply Finset.sum_subset
  · intro n hn
    simp only [Finset.mem_Ioc, Finset.mem_range] at hn ⊢
    have hK : ⌊x⌋₊ ≤ K := Nat.floor_le_of_le hx
    omega
  · intro n _ hn
    rw [if_neg]
    intro h
    have hn0 : n ≠ 0 := by
      intro hn
      subst n
      have hleft : (0 : ℝ) ≤ y := hy0
      have h' : y < (0 : ℝ) := by simpa using h.1
      linarith
    exact hn (Finset.mem_Ioc.mpr
      ⟨(Nat.floor_lt' hn0).mpr h.1, Nat.le_floor h.2⟩)

private theorem plain_integrand_eq_f8q3 {N k : ℕ} (hN : 3 ^ 10000 ≤ N) {t z : ℝ}
    (ht : t ∈ Set.Icc (aa N) (bb N)) :
    (∑ n ∈ Finset.Ioc ⌊t * dd N⌋₊ ⌊t * dd N + dd N⌋₊, Lu2010Orth.ee (n * z)) *
        (∑ m ∈ Finset.Ioc ⌊(N : ℝ) - t * dd N - dd N⌋₊ ⌊(N : ℝ) - t * dd N⌋₊,
          Lu2010Orth.ee (m * z)) * Lu2010Orth.ee (-(k : ℝ) * z) =
      ∑ n ∈ Finset.range (k + 2 * N + 1), ∑ m ∈ Finset.range (k + 2 * N + 1),
        (Lu2010Orth.pset N n m).indicator (fun _ => (1 : ℂ)) t *
          Lu2010Orth.ee ((((n : ℤ) + m - k : ℤ) : ℝ) * z) := by
  have hN0 : 0 < N := lt_of_lt_of_le (by positivity : 0 < 3 ^ 10000) hN
  have hd := Lu2010Lemma1.dd_pos hN0
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN0
  have ha0 : 0 ≤ aa N := by unfold aa; positivity
  have hba : (bb N - aa N) * dd N = N / 3 := bad_mul N hN0
  have had : aa N * dd N = N / 3 := by
    unfold aa dd
    rw [div_mul_eq_mul_div, ← rpow_add hN']
    norm_num
  have hbd : bb N * dd N ≤ N := by nlinarith
  have hd1 : dd N ≤ N := by
    unfold dd
    calc
      (N : ℝ) ^ (0.9999 : ℝ) ≤ (N : ℝ) ^ (1 : ℝ) :=
        rpow_le_rpow_of_exponent_le (by exact_mod_cast hN0) (by norm_num)
      _ = N := rpow_one _
  have hExp : (3 : ℝ) ≤ (N : ℝ) ^ (0.0001 : ℝ) := by
    have h3N : ((3 : ℝ) ^ (10000 : ℕ)) ≤ (N : ℝ) := by exact_mod_cast hN
    have hp := Real.rpow_le_rpow (by positivity : (0 : ℝ) ≤ (3 : ℝ) ^ (10000 : ℕ)) h3N
      (by norm_num : (0 : ℝ) ≤ 0.0001)
    have heq : ((3 : ℝ) ^ (10000 : ℕ)) ^ (0.0001 : ℝ) = 3 := by
      rw [← Real.rpow_natCast (3 : ℝ) 10000, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3)]
      norm_num
    simpa [heq] using hp
  have hNd : (N : ℝ) ^ (0.0001 : ℝ) * dd N = N := by
    unfold dd
    rw [← rpow_add hN']
    norm_num
  have hddle : dd N ≤ (N : ℝ) / 3 := by
    have h := mul_le_mul_of_nonneg_right hExp hd.le
    rw [hNd] at h
    linarith
  have hbdeq : bb N * dd N = 2 * (N : ℝ) / 3 := by
    calc
      bb N * dd N = (bb N - aa N) * dd N + aa N * dd N := by ring
      _ = 2 * (N : ℝ) / 3 := by rw [hba, had]; ring
  obtain ⟨hta, htb⟩ := ht
  have ht0 : 0 ≤ t * dd N := mul_nonneg (ha0.trans hta) hd.le
  have htb' : t * dd N ≤ bb N * dd N := mul_le_mul_of_nonneg_right htb hd.le
  have hK : (k : ℝ) + 2 * N ≥ 0 := by positivity
  have h1 : t * dd N + dd N ≤ ((k + 2 * N : ℕ) : ℝ) := by
    push_cast
    linarith [Nat.cast_nonneg (α := ℝ) k]
  have h2 : (N : ℝ) - t * dd N ≤ ((k + 2 * N : ℕ) : ℝ) := by
    push_cast
    linarith [Nat.cast_nonneg (α := ℝ) k]
  have hx10 : 0 ≤ t * dd N + dd N := add_nonneg ht0 hd.le
  have hx20 : 0 ≤ (N : ℝ) - t * dd N := by nlinarith
  have hy20 : 0 ≤ (N : ℝ) - t * dd N - dd N := by nlinarith [htb']
  rw [plain_sum_eq_range_f8q3 h1 hx10 ht0, plain_sum_eq_range_f8q3 h2 hx20 hy20,
    Finset.sum_mul_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro n _
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro m _
  simp only [Set.indicator, Lu2010Orth.pset, Set.mem_setOf_eq]
  have hee : Lu2010Orth.ee (n * z) * Lu2010Orth.ee (m * z) *
      Lu2010Orth.ee (-(k : ℝ) * z) =
      Lu2010Orth.ee ((((n : ℤ) + m - k : ℤ) : ℝ) * z) := by
    rw [← Lu2010Orth.ee_add, ← Lu2010Orth.ee_add]
    congr 1
    push_cast
    ring
  rw [← hee]
  split_ifs <;> first | (exfalso; tauto) | (push_cast; ring) | simp | tauto

private theorem aa_le_bb_f8q3 {N : ℕ} (hN : 0 < N) : aa N ≤ bb N := by
  have hddpos : 0 < dd N := Lu2010Lemma1.dd_pos hN
  have hba := bad_mul N hN
  have hnonneg : 0 ≤ bb N - aa N := by
    apply (mul_nonneg_iff_of_pos_right hddpos).mp
    rw [hba]
    positivity
  linarith

private theorem plain_intervalIntegrable_f8q3 {N k : ℕ} (hN : 3 ^ 10000 ≤ N) (z : ℝ) :
    IntervalIntegrable (fun t : ℝ =>
      (∑ n ∈ Finset.Ioc ⌊t * dd N⌋₊ ⌊t * dd N + dd N⌋₊, Lu2010Orth.ee (n * z)) *
        (∑ m ∈ Finset.Ioc ⌊(N : ℝ) - t * dd N - dd N⌋₊ ⌊(N : ℝ) - t * dd N⌋₊,
          Lu2010Orth.ee (m * z)) * Lu2010Orth.ee (-(k : ℝ) * z))
      MeasureTheory.volume (aa N) (bb N) := by
  have hN0 : 0 < N := lt_of_lt_of_le (by positivity : 0 < 3 ^ 10000) hN
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (aa_le_bb_f8q3 hN0)]
  have hint (n m : ℕ) : IntegrableOn (fun t : ℝ =>
      (Lu2010Orth.pset N n m).indicator (fun _ => (1 : ℂ)) t *
        Lu2010Orth.ee ((((n : ℤ) + m - k : ℤ) : ℝ) * z)) (Set.Ioc (aa N) (bb N)) := by
    have hc : IntegrableOn (fun _ : ℝ => (1 : ℂ)) (Set.Icc (aa N) (bb N)) :=
      integrableOn_const (by simp [Real.volume_Icc])
    exact IntegrableOn.mono_set ((hc.indicator (Lu2010Orth.pset_measurable N n m)).mul_const _)
      Set.Ioc_subset_Icc_self
  have hglobal : IntegrableOn (fun t : ℝ =>
      ∑ n ∈ Finset.range (k + 2 * N + 1), ∑ m ∈ Finset.range (k + 2 * N + 1),
        (Lu2010Orth.pset N n m).indicator (fun _ => (1 : ℂ)) t *
          Lu2010Orth.ee ((((n : ℤ) + m - k : ℤ) : ℝ) * z)) (Set.Ioc (aa N) (bb N)) :=
    integrable_finsetSum _ (fun n _ => integrable_finsetSum _ (fun m _ => hint n m))
  apply hglobal.congr
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  exact (plain_integrand_eq_f8q3 hN (Set.Ioc_subset_Icc_self ht)).symm

private theorem plain_integrableOn_prod_f8q3 {N k : ℕ} (hN : 3 ^ 10000 ≤ N) (r : ℝ) :
    IntegrableOn (Function.uncurry (fun z t : ℝ =>
      (∑ n ∈ Finset.Ioc ⌊t * dd N⌋₊ ⌊t * dd N + dd N⌋₊, Lu2010Orth.ee (n * z)) *
        (∑ m ∈ Finset.Ioc ⌊(N : ℝ) - t * dd N - dd N⌋₊ ⌊(N : ℝ) - t * dd N⌋₊,
          Lu2010Orth.ee (m * z)) * Lu2010Orth.ee (-(k : ℝ) * z)))
      (Set.uIoc (-r) r ×ˢ Set.uIoc (aa N) (bb N)) := by
  have hN0 : 0 < N := lt_of_lt_of_le (by positivity : 0 < 3 ^ 10000) hN
  rw [Set.uIoc_of_le (aa_le_bb_f8q3 hN0)]
  unfold IntegrableOn
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
  have hint (n m : ℕ) : Integrable (fun x : ℝ × ℝ =>
      (Lu2010Orth.pset N n m).indicator (fun _ => (1 : ℂ)) x.2 *
        Lu2010Orth.ee ((((n : ℤ) + m - k : ℤ) : ℝ) * x.1))
      ((MeasureTheory.volume.restrict (Set.uIoc (-r) r)).prod
        (MeasureTheory.volume.restrict (Set.Ioc (aa N) (bb N)))) := by
    have hz : IntegrableOn (fun z : ℝ =>
        Lu2010Orth.ee ((((n : ℤ) + m - k : ℤ) : ℝ) * z)) (Set.uIoc (-r) r) :=
      (Lu2010Orth.ee_continuous _).integrableOn_uIoc
    have ht : IntegrableOn (fun t : ℝ =>
        (Lu2010Orth.pset N n m).indicator (fun _ => (1 : ℂ)) t)
        (Set.Ioc (aa N) (bb N)) := by
      have hc : IntegrableOn (fun _ : ℝ => (1 : ℂ)) (Set.Icc (aa N) (bb N)) :=
        integrableOn_const (by simp [Real.volume_Icc])
      exact (hc.indicator (Lu2010Orth.pset_measurable N n m)).mono_set Set.Ioc_subset_Icc_self
    simpa only [mul_comm] using hz.mul_prod ht
  have hglobal : Integrable (Function.uncurry (fun z t : ℝ =>
      ∑ n ∈ Finset.range (k + 2 * N + 1), ∑ m ∈ Finset.range (k + 2 * N + 1),
        (Lu2010Orth.pset N n m).indicator (fun _ => (1 : ℂ)) t *
          Lu2010Orth.ee ((((n : ℤ) + m - k : ℤ) : ℝ) * z)))
      ((MeasureTheory.volume.restrict (Set.uIoc (-r) r)).prod
        (MeasureTheory.volume.restrict (Set.Ioc (aa N) (bb N)))) := by
    exact integrable_finsetSum _ (fun n _ => integrable_finsetSum _ (fun m _ => hint n m))
  apply hglobal.congr
  rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
  filter_upwards [ae_restrict_mem (measurableSet_uIoc.prod measurableSet_Ioc)] with x hx
  exact (plain_integrand_eq_f8q3 hN (Set.Ioc_subset_Icc_self hx.2)).symm

private theorem plain_swap_f8q3 {N k : ℕ} (hN : 3 ^ 10000 ≤ N) (r : ℝ) :
    (∫ z in (-r)..r, ∫ t in aa N..bb N,
      (∑ n ∈ Finset.Ioc ⌊t * dd N⌋₊ ⌊t * dd N + dd N⌋₊, Lu2010Orth.ee (n * z)) *
        (∑ m ∈ Finset.Ioc ⌊(N : ℝ) - t * dd N - dd N⌋₊ ⌊(N : ℝ) - t * dd N⌋₊,
          Lu2010Orth.ee (m * z)) * Lu2010Orth.ee (-(k : ℝ) * z)) =
      ∫ t in aa N..bb N, ∫ z in (-r)..r,
        (∑ n ∈ Finset.Ioc ⌊t * dd N⌋₊ ⌊t * dd N + dd N⌋₊, Lu2010Orth.ee (n * z)) *
          (∑ m ∈ Finset.Ioc ⌊(N : ℝ) - t * dd N - dd N⌋₊ ⌊(N : ℝ) - t * dd N⌋₊,
            Lu2010Orth.ee (m * z)) * Lu2010Orth.ee (-(k : ℝ) * z) :=
  intervalIntegral_intervalIntegral_swap (plain_integrableOn_prod_f8q3 hN r)

private theorem pair_card_formula_f8q3 (u u' v v' k : ℕ) :
    ((Finset.Ioc u u' ×ˢ Finset.Ioc v v').filter
      (fun p : ℕ × ℕ => p.1 + p.2 = k)).card =
      min u' (k - v - 1) + 1 - max (u + 1) (k - v') := by
  rw [← Nat.card_Icc (max (u + 1) (k - v')) (min u' (k - v - 1))]
  refine Finset.card_nbij' (fun p : ℕ × ℕ => p.1) (fun n => (n, k - n)) ?_ ?_ ?_ ?_
  · intro p hp
    simp only [Finset.coe_filter, Finset.mem_product, Finset.mem_Ioc, Set.mem_ofPred_eq] at hp
    simp only [Finset.coe_Icc, Set.mem_Icc]
    omega
  · intro n hn
    simp only [Finset.coe_Icc, Set.mem_Icc] at hn
    simp only [Finset.coe_filter, Finset.mem_product, Finset.mem_Ioc, Set.mem_ofPred_eq]
    omega
  · intro p hp
    simp only [Finset.coe_filter, Finset.mem_product, Finset.mem_Ioc, Set.mem_ofPred_eq] at hp
    ext <;> simp <;> omega
  · intro n hn
    simp only [Finset.coe_Icc, Set.mem_Icc] at hn
    simp

private theorem t_bounds_f8q3 {N : ℕ} (hN : 3 ^ 10000 ≤ N) {t : ℝ}
    (ht : t ∈ Set.Icc (aa N) (bb N)) :
    0 ≤ t * dd N ∧ 1 ≤ dd N ∧ t * dd N + dd N ≤ N ∧ aa N ≤ bb N := by
  have hN0 : 0 < N := lt_of_lt_of_le (by positivity : 0 < 3 ^ 10000) hN
  have hr : (0 : ℝ) < N := by exact_mod_cast hN0
  have hN1 : 1 ≤ N := hN0
  have hddpos : 0 < dd N := Lu2010Lemma1.dd_pos hN0
  have hExp : (3 : ℝ) ≤ (N : ℝ) ^ (0.0001 : ℝ) := by
    have h3N : ((3 : ℝ) ^ (10000 : ℕ)) ≤ (N : ℝ) := by exact_mod_cast hN
    have hp := Real.rpow_le_rpow (by positivity : (0 : ℝ) ≤ (3 : ℝ) ^ (10000 : ℕ)) h3N
      (by norm_num : (0 : ℝ) ≤ 0.0001)
    have heq : ((3 : ℝ) ^ (10000 : ℕ)) ^ (0.0001 : ℝ) = 3 := by
      rw [← Real.rpow_natCast (3 : ℝ) 10000, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3)]
      norm_num
    simpa [heq] using hp
  have h1 : (N : ℝ) ^ (0.0001 : ℝ) * dd N = N := by
    unfold dd
    rw [← rpow_add hr]
    norm_num
  have hddle : dd N ≤ (N : ℝ) / 3 := by
    have h := mul_le_mul_of_nonneg_right hExp hddpos.le
    rw [h1] at h
    linarith
  have hD1 : 1 ≤ dd N := Real.one_le_rpow (by exact_mod_cast hN1) (by norm_num)
  have had : aa N * dd N = (N : ℝ) / 3 := by
    unfold aa dd
    rw [div_mul_eq_mul_div, ← rpow_add hr]
    norm_num
  have hbd : bb N * dd N = 2 * (N : ℝ) / 3 := by
    have hba := bad_mul N hN0
    calc
      bb N * dd N = (bb N - aa N) * dd N + aa N * dd N := by ring
      _ = 2 * (N : ℝ) / 3 := by rw [hba, had]; ring
  have hab : aa N ≤ bb N := by
    have hba := bad_mul N hN0
    have hnonneg : 0 ≤ bb N - aa N := by
      apply (mul_nonneg_iff_of_pos_right hddpos).mp
      rw [hba]
      positivity
    linarith
  have ha0 : 0 ≤ aa N := by unfold aa; positivity
  have hx0 : 0 ≤ t * dd N := mul_nonneg (ha0.trans ht.1) hddpos.le
  have htbd : t * dd N ≤ bb N * dd N := mul_le_mul_of_nonneg_right ht.2 hddpos.le
  have hxD : t * dd N + dd N ≤ N := by nlinarith
  exact ⟨hx0, hD1, hxD, hab⟩

private theorem length_eq_f8q3 {N : ℕ} (hN : 0 < N) :
    bb N - aa N = (N : ℝ) ^ (0.0001 : ℝ) / 3 := by
  have hr : (0 : ℝ) < N := by exact_mod_cast hN
  have hddpos : 0 < dd N := Lu2010Lemma1.dd_pos hN
  have hba := bad_mul N hN
  have h1 : bb N - aa N = ((N : ℝ) / 3) / dd N := by
    rw [eq_div_iff hddpos.ne']
    exact hba
  rw [h1]
  unfold dd
  rw [show (0.0001 : ℝ) = 1 - 0.9999 by norm_num, Real.rpow_sub hr, Real.rpow_one]
  field_simp

-- END COPIED GENERIC LEMMAS

private theorem floor_add_floor_le_f8q3 {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    ⌊x⌋₊ + ⌊y⌋₊ ≤ ⌊x + y⌋₊ := by
  apply Nat.le_floor
  push_cast
  exact add_le_add (Nat.floor_le hx) (Nat.floor_le hy)

private theorem rad_le_N_f8q3 {N : ℕ} (hN : 3 ^ 10000 ≤ N) : rad N ≤ N := by
  have hN0 : 0 < N := lt_of_lt_of_le (by positivity : 0 < 3 ^ 10000) hN
  have hNr : (1 : ℝ) ≤ N := by exact_mod_cast hN0
  have hrad : rad N = ⌊(N : ℝ) ^ (0.99979 : ℝ)⌋₊ := by
    unfold rad
    rw [rad_eq N hN0]
  rw [hrad]
  have hpow : (N : ℝ) ^ (0.99979 : ℝ) ≤ (N : ℝ) := by
    calc (N : ℝ) ^ (0.99979 : ℝ) ≤ (N : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hNr (by norm_num)
      _ = (N : ℝ) := Real.rpow_one _
  have hfloor : (⌊(N : ℝ) ^ (0.99979 : ℝ)⌋₊ : ℝ) ≤ (N : ℝ) ^ (0.99979 : ℝ) :=
    Nat.floor_le (a := (N : ℝ) ^ (0.99979 : ℝ)) (Real.rpow_nonneg (by linarith : (0 : ℝ) ≤ N) _)
  exact_mod_cast hfloor.trans hpow

private theorem rad_le_rpow_f8q3 {N : ℕ} (hN : 0 < N) :
    (rad N : ℝ) ≤ (N : ℝ) ^ (0.99979 : ℝ) := by
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hrad : rad N = ⌊dd N * (N : ℝ) ^ (-0.00011 : ℝ)⌋₊ := rfl
  rw [hrad]
  have h0 : 0 ≤ dd N * (N : ℝ) ^ (-0.00011 : ℝ) := by
    unfold dd
    positivity
  refine (Nat.floor_le h0).trans ?_
  rw [show dd N * (N : ℝ) ^ (-0.00011 : ℝ) = (N : ℝ) ^ (0.99979 : ℝ) by
    unfold dd
    rw [← Real.rpow_add hNr]; norm_num]

private theorem rad_le_div_three_f8q3 {N : ℕ} (hN : 3 ^ 10000 ≤ N) :
    (rad N : ℝ) ≤ dd N / 3 := by
  have hN0 : 0 < N := lt_of_lt_of_le (by positivity : 0 < 3 ^ 10000) hN
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN0
  have hExp : (3 : ℝ) ≤ (N : ℝ) ^ (0.00011 : ℝ) := by
    have h3N : ((3 : ℝ) ^ (10000 : ℕ)) ≤ (N : ℝ) := by exact_mod_cast hN
    have hp := Real.rpow_le_rpow (by positivity : (0 : ℝ) ≤ (3 : ℝ) ^ (10000 : ℕ)) h3N
      (by norm_num : (0 : ℝ) ≤ 0.00011)
    have heq : ((3 : ℝ) ^ (10000 : ℕ)) ^ (0.00011 : ℝ) = 3 ^ (1.1 : ℝ) := by
      rw [← Real.rpow_natCast (3 : ℝ) 10000, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3)]
      norm_num
    have hge : (3 : ℝ) ≤ 3 ^ (1.1 : ℝ) := by
      calc (3 : ℝ) = 3 ^ (1 : ℝ) := (Real.rpow_one 3).symm
        _ ≤ 3 ^ (1.1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
    have h1 : ((3 : ℝ) ^ (10000 : ℕ)) ^ (0.00011 : ℝ) ≤ (N : ℝ) ^ (0.00011 : ℝ) := hp
    rw [heq] at h1
    exact hge.trans h1
  have hrpow : (N : ℝ) ^ (0.99979 : ℝ) = dd N / (N : ℝ) ^ (0.00011 : ℝ) := by
    unfold dd
    rw [show (0.99979 : ℝ) = 0.9999 - 0.00011 by norm_num, Real.rpow_sub hNr]
  have hr := rad_le_rpow_f8q3 hN0
  have hddpos : 0 ≤ dd N := (Lu2010Lemma1.dd_pos hN0).le
  calc (rad N : ℝ) ≤ (N : ℝ) ^ (0.99979 : ℝ) := hr
    _ = dd N / (N : ℝ) ^ (0.00011 : ℝ) := hrpow
    _ ≤ dd N / 3 := by
        gcongr

private theorem f2_eq_gm_f8q3 (m q : ℕ) (hq : 1 ≤ q) :
    LeanLab.ExceptionalSet.MVMajor.f2 m q = LeanLab.HeathBrown1985.gm m q := by
  open LeanLab.HeathBrown1985 LeanLab.ExceptionalSet.MVMajor in
  rw [gm_eq]
  by_cases hsq : Squarefree q
  · rw [if_pos hsq, ← (f2_mult m).prod_primeFactors hsq]
    apply Finset.prod_congr rfl
    intro p hp
    have hprime := Nat.prime_of_mem_primeFactors hp
    rw [f2_prime hprime]
    by_cases hd : p ∣ m
    · rw [if_pos hd, vloc_dvd hprime hd]
      have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hprime.two_le
      have hne : (p : ℝ) - 1 ≠ 0 := by linarith
      field_simp
    · rw [if_neg hd, vloc_not_dvd hprime hd]
  · rw [if_neg hsq]
    exact LeanLab.ExceptionalSet.MVMajor.f2_eq_zero_of_not_sqf hq hsq

private theorem gm_eq_ramanujan_f8q3 (m q : ℕ) (hq : 1 ≤ q) :
    LeanLab.HeathBrown1985.gm m q =
      (ArithmeticFunction.moebius q : ℝ) ^ 2 * LeanLab.HeathBrown1985.ramanujan q m /
        (q.totient : ℝ) ^ 2 := by
  rw [← f2_eq_gm_f8q3 m q hq]
  exact LeanLab.ExceptionalSet.MVMajor.f2_apply hq m

private theorem ramanujan_neg_sum_f8q3 {q k : ℕ} (hq : 1 ≤ q) :
    (∑ h ∈ (Finset.range q).filter (fun h => Nat.Coprime h q),
      Lu2010Orth.ee (-(k : ℝ) * ((h : ℝ) / (q : ℝ)))) =
      (LeanLab.HeathBrown1985.ramanujan q k : ℂ) := by
  have hee : ∀ h : ℕ, Lu2010Orth.ee (-(k : ℝ) * ((h : ℝ) / (q : ℝ))) =
      (starRingEnd ℂ) (LeanLab.PNTPort.LargeSieve.e ((k : ℝ) * (h : ℝ) / (q : ℝ))) := by
    intro h
    have h1 : Lu2010Orth.ee (-(k : ℝ) * ((h : ℝ) / (q : ℝ))) =
        LeanLab.PNTPort.LargeSieve.e (-((k : ℝ) * (h : ℝ) / (q : ℝ))) := by
      unfold Lu2010Orth.ee LeanLab.PNTPort.LargeSieve.e
      congr 1
      push_cast
      ring
    rw [h1, LeanLab.PNTPort.LargeSieve.e_neg]
  calc
    (∑ h ∈ (Finset.range q).filter (fun h => Nat.Coprime h q),
      Lu2010Orth.ee (-(k : ℝ) * ((h : ℝ) / (q : ℝ))))
        = ∑ h ∈ (Finset.range q).filter (fun h => Nat.Coprime h q),
            (starRingEnd ℂ) (LeanLab.PNTPort.LargeSieve.e ((k : ℝ) * (h : ℝ) / (q : ℝ))) :=
          Finset.sum_congr rfl (fun h _ => hee h)
    _ = (starRingEnd ℂ) (∑ h ∈ (Finset.range q).filter (fun h => Nat.Coprime h q),
            LeanLab.PNTPort.LargeSieve.e ((k : ℝ) * (h : ℝ) / (q : ℝ))) := by
          rw [map_sum]
    _ = (starRingEnd ℂ) ((LeanLab.HeathBrown1985.ramanujan q k : ℝ) : ℂ) := by
          rw [LeanLab.PNTPort.Vinogradov.ramanujan_sum hq k]
    _ = (LeanLab.HeathBrown1985.ramanujan q k : ℂ) := by simp

private theorem weighted_residue_f8q3 (q k : ℕ) (hq : 1 ≤ q) :
    (ArithmeticFunction.moebius q : ℂ) ^ 2 / (q.totient : ℂ) ^ 2 *
      (∑ h ∈ (Finset.range q).filter (fun h => Nat.Coprime h q),
        Lu2010Orth.ee (-(k : ℝ) * ((h : ℝ) / (q : ℝ)))) =
      ((LeanLab.HeathBrown1985.gm k q : ℝ) : ℂ) := by
  rw [ramanujan_neg_sum_f8q3 hq]
  rw [show (ArithmeticFunction.moebius q : ℂ) ^ 2 / (q.totient : ℂ) ^ 2 *
      (LeanLab.HeathBrown1985.ramanujan q k : ℂ) =
      (((ArithmeticFunction.moebius q : ℝ) ^ 2 * LeanLab.HeathBrown1985.ramanujan q k /
        (q.totient : ℝ) ^ 2 : ℝ) : ℂ) by push_cast; ring]
  rw [← gm_eq_ramanujan_f8q3 k q hq]

private theorem residue_factor_f8q3 (q k : ℕ) (z : ℝ) :
    (∑ h ∈ (Finset.range q).filter (fun h => Nat.Coprime h q),
      Lu2010Orth.ee (-(k : ℝ) * ((h : ℝ) / (q : ℝ) + z))) =
      (∑ h ∈ (Finset.range q).filter (fun h => Nat.Coprime h q),
        Lu2010Orth.ee (-(k : ℝ) * ((h : ℝ) / (q : ℝ)))) *
          Lu2010Orth.ee (-(k : ℝ) * z) := by
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro h _
  rw [← Lu2010Orth.ee_add]
  congr 1
  ring

private theorem modulus_factor_f8q3 (N q k : ℕ) (hq : 1 ≤ q) :
    (∑ h ∈ (Finset.range q).filter (fun h => Nat.Coprime h q),
      ∫ z in (-1 / (q * Lu2010Orth.QQ N))..(1 / (q * Lu2010Orth.QQ N)),
        ∫ t in aa N..bb N,
          (ArithmeticFunction.moebius q : ℂ) ^ 2 / (q.totient : ℂ) ^ 2 *
            (∑ n ∈ Finset.Ioc ⌊t * dd N⌋₊ ⌊t * dd N + dd N⌋₊, Lu2010Orth.ee (n * z)) *
            (∑ m ∈ Finset.Ioc ⌊(N : ℝ) - t * dd N - dd N⌋₊ ⌊(N : ℝ) - t * dd N⌋₊,
              Lu2010Orth.ee (m * z)) *
            Lu2010Orth.ee (-(k : ℝ) * ((h : ℝ) / q + z))) =
      ((LeanLab.HeathBrown1985.gm k q : ℝ) : ℂ) *
        ∫ z in (-1 / (q * Lu2010Orth.QQ N))..(1 / (q * Lu2010Orth.QQ N)),
          ∫ t in aa N..bb N,
            (∑ n ∈ Finset.Ioc ⌊t * dd N⌋₊ ⌊t * dd N + dd N⌋₊, Lu2010Orth.ee (n * z)) *
            (∑ m ∈ Finset.Ioc ⌊(N : ℝ) - t * dd N - dd N⌋₊ ⌊(N : ℝ) - t * dd N⌋₊,
              Lu2010Orth.ee (m * z)) *
            Lu2010Orth.ee (-(k : ℝ) * z) := by
  have hphase (h : ℕ) (z t : ℝ) :
      (ArithmeticFunction.moebius q : ℂ) ^ 2 / (q.totient : ℂ) ^ 2 *
          (∑ n ∈ Finset.Ioc ⌊t * dd N⌋₊ ⌊t * dd N + dd N⌋₊, Lu2010Orth.ee (n * z)) *
          (∑ m ∈ Finset.Ioc ⌊(N : ℝ) - t * dd N - dd N⌋₊ ⌊(N : ℝ) - t * dd N⌋₊,
            Lu2010Orth.ee (m * z)) *
          Lu2010Orth.ee (-(k : ℝ) * ((h : ℝ) / q + z)) =
        ((ArithmeticFunction.moebius q : ℂ) ^ 2 / (q.totient : ℂ) ^ 2 *
          Lu2010Orth.ee (-(k : ℝ) * ((h : ℝ) / q))) *
          ((∑ n ∈ Finset.Ioc ⌊t * dd N⌋₊ ⌊t * dd N + dd N⌋₊, Lu2010Orth.ee (n * z)) *
          (∑ m ∈ Finset.Ioc ⌊(N : ℝ) - t * dd N - dd N⌋₊ ⌊(N : ℝ) - t * dd N⌋₊,
            Lu2010Orth.ee (m * z)) *
          Lu2010Orth.ee (-(k : ℝ) * z)) := by
    have he : Lu2010Orth.ee (-(k : ℝ) * ((h : ℝ) / q + z)) =
        Lu2010Orth.ee (-(k : ℝ) * ((h : ℝ) / q)) * Lu2010Orth.ee (-(k : ℝ) * z) := by
      rw [← Lu2010Orth.ee_add]
      congr 1
      ring
    rw [he]
    ring
  simp_rw [hphase, intervalIntegral.integral_const_mul]
  rw [← Finset.sum_mul, ← Finset.mul_sum, weighted_residue_f8q3 q k hq]

private theorem pair_count_integrable_f8q3 (N k : ℕ) :
    IntervalIntegrable (fun t : ℝ =>
      (((Finset.Ioc ⌊t * dd N⌋₊ ⌊t * dd N + dd N⌋₊ ×ˢ
        Finset.Ioc ⌊(N : ℝ) - t * dd N - dd N⌋₊ ⌊(N : ℝ) - t * dd N⌋₊).filter
          (fun p : ℕ × ℕ => p.1 + p.2 = k)).card : ℝ))
      MeasureTheory.volume (aa N) (bb N) := by
  have hab : aa N ≤ bb N := by
    rcases Nat.eq_zero_or_pos N with rfl | hN
    · norm_num [aa, bb, dd, Real.zero_rpow]
    · exact aa_le_bb_f8q3 hN
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
  have hfu : Measurable (fun t : ℝ => ⌊t * dd N⌋₊) :=
    Nat.measurable_floor.comp (by fun_prop)
  have hfU : Measurable (fun t : ℝ => ⌊t * dd N + dd N⌋₊) :=
    Nat.measurable_floor.comp (by fun_prop)
  have hfv : Measurable (fun t : ℝ => ⌊(N : ℝ) - t * dd N - dd N⌋₊) :=
    Nat.measurable_floor.comp (by fun_prop)
  have hfV : Measurable (fun t : ℝ => ⌊(N : ℝ) - t * dd N⌋₊) :=
    Nat.measurable_floor.comp (by fun_prop)
  have hfv' : Measurable (fun t : ℝ => k - ⌊(N : ℝ) - t * dd N - dd N⌋₊) :=
    measurable_const.sub hfv
  have hfV' : Measurable (fun t : ℝ => k - ⌊(N : ℝ) - t * dd N⌋₊) :=
    measurable_const.sub hfV
  have hmeas : Measurable (fun t : ℝ =>
      (((Finset.Ioc ⌊t * dd N⌋₊ ⌊t * dd N + dd N⌋₊ ×ˢ
        Finset.Ioc ⌊(N : ℝ) - t * dd N - dd N⌋₊ ⌊(N : ℝ) - t * dd N⌋₊).filter
          (fun p : ℕ × ℕ => p.1 + p.2 = k)).card : ℝ)) := by
    simp_rw [pair_card_formula_f8q3]
    have hmain := (MeasurableEmbedding.natCast (α := ℝ)).measurable.comp
      (((hfU.min (hfv'.sub_const 1)).add_const 1).sub ((hfu.add_const 1).max hfV'))
    convert hmain using 1
    funext t
    simp only [Function.comp_apply, Pi.sub_apply]
  have hsub (t : ℝ) : ((Finset.Ioc ⌊t * dd N⌋₊ ⌊t * dd N + dd N⌋₊ ×ˢ
      Finset.Ioc ⌊(N : ℝ) - t * dd N - dd N⌋₊ ⌊(N : ℝ) - t * dd N⌋₊).filter
        (fun p : ℕ × ℕ => p.1 + p.2 = k)) ⊆ Finset.range (k + 1) ×ˢ Finset.range (k + 1) := by
    intro p hp
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Ioc, Finset.mem_range] at hp ⊢
    omega
  apply (IntegrableOn.of_bound (s := Set.Icc (aa N) (bb N)) (by simp [Real.volume_Icc])
    hmeas.aestronglyMeasurable (((k + 1) ^ 2 : ℕ) : ℝ) ?_).mono_set Set.Ioc_subset_Icc_self
  filter_upwards with t
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]
  have hc := Finset.card_le_card (hsub t)
  rw [Finset.card_product, Finset.card_range] at hc
  exact_mod_cast (show _ ≤ (k + 1) ^ 2 by simpa [pow_two] using hc)

private theorem plain_truncation_error_f8q3 {N k : ℕ} (hN : 3 ^ 10000 ≤ N)
    (r : ℝ) (hr0 : 0 < r) (hr1 : r ≤ 1 / 2) :
    ‖(∫ z in (-r)..r, ∫ t in aa N..bb N,
      (∑ n ∈ Finset.Ioc ⌊t * dd N⌋₊ ⌊t * dd N + dd N⌋₊, Lu2010Orth.ee (n * z)) *
        (∑ m ∈ Finset.Ioc ⌊(N : ℝ) - t * dd N - dd N⌋₊ ⌊(N : ℝ) - t * dd N⌋₊,
          Lu2010Orth.ee (m * z)) * Lu2010Orth.ee (-(k : ℝ) * z)) -
      (∫ t in aa N..bb N,
        (((Finset.Ioc ⌊t * dd N⌋₊ ⌊t * dd N + dd N⌋₊ ×ˢ
          Finset.Ioc ⌊(N : ℝ) - t * dd N - dd N⌋₊ ⌊(N : ℝ) - t * dd N⌋₊).filter
            (fun p : ℕ × ℕ => p.1 + p.2 = k)).card : ℂ))‖ ≤
      (bb N - aa N) / (2 * r) := by
  have hN0 : 0 < N := lt_of_lt_of_le (by positivity : 0 < 3 ^ 10000) hN
  rw [plain_swap_f8q3 hN r]
  have hrle : -r ≤ r := by linarith
  have hab : aa N ≤ bb N := aa_le_bb_f8q3 hN0
  have hprod := plain_integrableOn_prod_f8q3 (k := k) hN r
  have hprod' : Integrable (Function.uncurry (fun z t : ℝ =>
      (∑ n ∈ Finset.Ioc ⌊t * dd N⌋₊ ⌊t * dd N + dd N⌋₊, Lu2010Orth.ee (n * z)) *
        (∑ m ∈ Finset.Ioc ⌊(N : ℝ) - t * dd N - dd N⌋₊ ⌊(N : ℝ) - t * dd N⌋₊,
          Lu2010Orth.ee (m * z)) * Lu2010Orth.ee (-(k : ℝ) * z)))
      ((MeasureTheory.volume.restrict (Set.Ioc (-r) r)).prod
        (MeasureTheory.volume.restrict (Set.Ioc (aa N) (bb N)))) := by
    simpa only [IntegrableOn, Set.uIoc_of_le hrle, Set.uIoc_of_le hab,
      Measure.volume_eq_prod, Measure.prod_restrict] using hprod
  have hinner : IntervalIntegrable (fun t : ℝ => ∫ z in (-r)..r,
      (∑ n ∈ Finset.Ioc ⌊t * dd N⌋₊ ⌊t * dd N + dd N⌋₊, Lu2010Orth.ee (n * z)) *
        (∑ m ∈ Finset.Ioc ⌊(N : ℝ) - t * dd N - dd N⌋₊ ⌊(N : ℝ) - t * dd N⌋₊,
          Lu2010Orth.ee (m * z)) * Lu2010Orth.ee (-(k : ℝ) * z))
      MeasureTheory.volume (aa N) (bb N) := by
    rw [intervalIntegrable_iff, Set.uIoc_of_le hab]
    simpa only [intervalIntegral.integral_of_le hrle, IntegrableOn, Function.uncurry] using
      hprod'.integral_prod_right
  have hcount : IntervalIntegrable (fun t : ℝ =>
      (((Finset.Ioc ⌊t * dd N⌋₊ ⌊t * dd N + dd N⌋₊ ×ˢ
        Finset.Ioc ⌊(N : ℝ) - t * dd N - dd N⌋₊ ⌊(N : ℝ) - t * dd N⌋₊).filter
          (fun p : ℕ × ℕ => p.1 + p.2 = k)).card : ℂ)) MeasureTheory.volume (aa N) (bb N) := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
    have hc := pair_count_integrable_f8q3 N k
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab] at hc
    have hcomp : Integrable (fun t : ℝ =>
        (((Finset.Ioc ⌊t * dd N⌋₊ ⌊t * dd N + dd N⌋₊ ×ˢ
          Finset.Ioc ⌊(N : ℝ) - t * dd N - dd N⌋₊ ⌊(N : ℝ) - t * dd N⌋₊).filter
            (fun p : ℕ × ℕ => p.1 + p.2 = k)).card : ℂ))
        (MeasureTheory.volume.restrict (Set.Ioc (aa N) (bb N))) := hc.ofReal
    simpa only [IntegrableOn] using hcomp
  have hsub : (∫ t in aa N..bb N,
      (∫ z in (-r)..r,
        (∑ n ∈ Finset.Ioc ⌊t * dd N⌋₊ ⌊t * dd N + dd N⌋₊, Lu2010Orth.ee (n * z)) *
          (∑ m ∈ Finset.Ioc ⌊(N : ℝ) - t * dd N - dd N⌋₊ ⌊(N : ℝ) - t * dd N⌋₊,
            Lu2010Orth.ee (m * z)) * Lu2010Orth.ee (-(k : ℝ) * z)) -
        (((Finset.Ioc ⌊t * dd N⌋₊ ⌊t * dd N + dd N⌋₊ ×ˢ
          Finset.Ioc ⌊(N : ℝ) - t * dd N - dd N⌋₊ ⌊(N : ℝ) - t * dd N⌋₊).filter
            (fun p : ℕ × ℕ => p.1 + p.2 = k)).card : ℂ)) =
      (∫ t in aa N..bb N, ∫ z in (-r)..r,
        (∑ n ∈ Finset.Ioc ⌊t * dd N⌋₊ ⌊t * dd N + dd N⌋₊, Lu2010Orth.ee (n * z)) *
          (∑ m ∈ Finset.Ioc ⌊(N : ℝ) - t * dd N - dd N⌋₊ ⌊(N : ℝ) - t * dd N⌋₊,
            Lu2010Orth.ee (m * z)) * Lu2010Orth.ee (-(k : ℝ) * z)) -
      (∫ t in aa N..bb N,
        (((Finset.Ioc ⌊t * dd N⌋₊ ⌊t * dd N + dd N⌋₊ ×ˢ
          Finset.Ioc ⌊(N : ℝ) - t * dd N - dd N⌋₊ ⌊(N : ℝ) - t * dd N⌋₊).filter
            (fun p : ℕ × ℕ => p.1 + p.2 = k)).card : ℂ)) := by
    exact intervalIntegral.integral_sub hinner hcount
  rw [← hsub]
  have hbound : ‖∫ t in aa N..bb N,
      (∫ z in (-r)..r,
        (∑ n ∈ Finset.Ioc ⌊t * dd N⌋₊ ⌊t * dd N + dd N⌋₊, Lu2010Orth.ee (n * z)) *
          (∑ m ∈ Finset.Ioc ⌊(N : ℝ) - t * dd N - dd N⌋₊ ⌊(N : ℝ) - t * dd N⌋₊,
            Lu2010Orth.ee (m * z)) * Lu2010Orth.ee (-(k : ℝ) * z)) -
        (((Finset.Ioc ⌊t * dd N⌋₊ ⌊t * dd N + dd N⌋₊ ×ˢ
          Finset.Ioc ⌊(N : ℝ) - t * dd N - dd N⌋₊ ⌊(N : ℝ) - t * dd N⌋₊).filter
            (fun p : ℕ × ℕ => p.1 + p.2 = k)).card : ℂ)‖ ≤
      (bb N - aa N) * (1 / (2 * r)) := by
    have hb : ‖∫ t in aa N..bb N,
        (∫ z in (-r)..r,
          (∑ n ∈ Finset.Ioc ⌊t * dd N⌋₊ ⌊t * dd N + dd N⌋₊, Lu2010Orth.ee (n * z)) *
            (∑ m ∈ Finset.Ioc ⌊(N : ℝ) - t * dd N - dd N⌋₊ ⌊(N : ℝ) - t * dd N⌋₊,
              Lu2010Orth.ee (m * z)) * Lu2010Orth.ee (-(k : ℝ) * z)) -
          (((Finset.Ioc ⌊t * dd N⌋₊ ⌊t * dd N + dd N⌋₊ ×ˢ
            Finset.Ioc ⌊(N : ℝ) - t * dd N - dd N⌋₊ ⌊(N : ℝ) - t * dd N⌋₊).filter
              (fun p : ℕ × ℕ => p.1 + p.2 = k)).card : ℂ)‖ ≤
        (1 / (2 * r)) * |bb N - aa N| := by
      refine intervalIntegral.norm_integral_le_of_norm_le_const
        (a := aa N) (b := bb N) (C := 1 / (2 * r)) ?_
      intro t _
      have h := truncation_pair_count_f8q3
        ⌊t * dd N⌋₊ ⌊t * dd N + dd N⌋₊
        ⌊(N : ℝ) - t * dd N - dd N⌋₊ ⌊(N : ℝ) - t * dd N⌋₊ k
        (Nat.floor_le_floor (by nlinarith [Lu2010Lemma1.dd_pos hN0] : t * dd N ≤ t * dd N + dd N))
        (Nat.floor_le_floor (by nlinarith [Lu2010Lemma1.dd_pos hN0] :
          (N : ℝ) - t * dd N - dd N ≤ (N : ℝ) - t * dd N)) r hr0 hr1
      convert h using 1 <;> ring
    rw [abs_of_nonneg (sub_nonneg.mpr hab)] at hb
    simpa only [mul_comm] using hb
  rw [div_eq_mul_one_div]
  exact hbound

private theorem rad_ge_one_f8q3 {N : ℕ} (hN : 3 ^ 10000 ≤ N) : 1 ≤ rad N := by
  have hN0 : 0 < N := lt_of_lt_of_le (by positivity : 0 < 3 ^ 10000) hN
  have hNr : (1 : ℝ) ≤ N := by exact_mod_cast hN0
  have h4 : (4 : ℝ) ≤ N := by
    have : ((4 : ℕ) : ℝ) ≤ ((3 ^ 10000 : ℕ) : ℝ) := by
      exact_mod_cast (show 4 ≤ 3 ^ 10000 by
        calc (4 : ℕ) ≤ 3 ^ 2 := by norm_num
          _ ≤ 3 ^ 10000 := Nat.pow_le_pow_right (by norm_num) (by norm_num))
    exact this.trans (by exact_mod_cast hN)
  have hrad : rad N = ⌊(N : ℝ) ^ (0.99979 : ℝ)⌋₊ := by
    unfold rad; rw [rad_eq N hN0]
  rw [hrad]
  apply Nat.le_floor
  have hsq : (2 : ℝ) ≤ (N : ℝ) ^ (1 / 2 : ℝ) := by
    have h := Real.rpow_le_rpow (by positivity : (0 : ℝ) ≤ 4) h4 (by norm_num : (0 : ℝ) ≤ 1 / 2)
    have h4p : (4 : ℝ) ^ (1 / 2 : ℝ) = 2 := by
      rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, ← Real.rpow_natCast (2 : ℝ) 2,
        ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num
    rw [h4p] at h
    exact h
  have hexp : (N : ℝ) ^ (1 / 2 : ℝ) ≤ (N : ℝ) ^ (0.99979 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hNr (by norm_num)
  exact le_trans (by norm_num : ((1 : ℕ) : ℝ) ≤ (2 : ℝ)) (hsq.trans hexp)

private theorem scale_bounds_f8q3 {N : ℕ} (hN : 3 ^ 10000 ≤ N) :
    (6 : ℝ) ≤ dd N ∧ (2 : ℝ) ≤ Lu2010Orth.QQ N ∧ (1 : ℝ) ≤ PP N := by
  have hN0 : 0 < N := lt_of_lt_of_le (by positivity : 0 < 3 ^ 10000) hN
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN0
  have hbase : ((3 : ℝ) ^ (10000 : ℕ)) ≤ (N : ℝ) := by exact_mod_cast hN
  constructor
  · unfold dd
    have hp := Real.rpow_le_rpow (by positivity : (0 : ℝ) ≤ (3 : ℝ) ^ (10000 : ℕ)) hbase
      (by norm_num : (0 : ℝ) ≤ 0.9999)
    have heq : ((3 : ℝ) ^ (10000 : ℕ)) ^ (0.9999 : ℝ) = 3 ^ (9999 : ℝ) := by
      rw [← Real.rpow_natCast (3 : ℝ) 10000, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3)]
      norm_num
    have h6 : (6 : ℝ) ≤ 3 ^ (9999 : ℝ) := by
      have h1 : (6 : ℝ) ≤ (3 : ℝ) ^ (2 : ℝ) := by
        rw [show (2 : ℝ) = (2 : ℕ) by norm_num, Real.rpow_natCast]; norm_num
      have h2 : (3 : ℝ) ^ (2 : ℝ) ≤ 3 ^ (9999 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      exact le_trans h1 h2
    calc (6 : ℝ) ≤ 3 ^ (9999 : ℝ) := h6
      _ = ((3 : ℝ) ^ (10000 : ℕ)) ^ (0.9999 : ℝ) := heq.symm
      _ ≤ (N : ℝ) ^ (0.9999 : ℝ) := hp
  constructor
  · unfold Lu2010Orth.QQ
    have hp := Real.rpow_le_rpow (by positivity : (0 : ℝ) ≤ (3 : ℝ) ^ (10000 : ℕ)) hbase
      (by norm_num : (0 : ℝ) ≤ 3 / 4)
    have heq : ((3 : ℝ) ^ (10000 : ℕ)) ^ (3 / 4 : ℝ) = 3 ^ (7500 : ℝ) := by
      rw [← Real.rpow_natCast (3 : ℝ) 10000, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3)]
      norm_num
    have h2 : (2 : ℝ) ≤ 3 ^ (7500 : ℝ) := by
      have h1 : (2 : ℝ) ≤ (3 : ℝ) ^ (1 : ℝ) := by rw [Real.rpow_one]; norm_num
      exact h1.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num))
    calc (2 : ℝ) ≤ 3 ^ (7500 : ℝ) := h2
      _ = ((3 : ℝ) ^ (10000 : ℕ)) ^ (3 / 4 : ℝ) := heq.symm
      _ ≤ (N : ℝ) ^ (3 / 4 : ℝ) := hp
  · unfold PP c
    have h1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN0
    exact Real.one_le_rpow h1 (by norm_num)


private theorem nat_max_sub_cast_f8q3 {A D k : ℕ} (hDk : D ≤ k) :
    ((max (A + 1) (k - D) : ℕ) : ℝ) = max ((A : ℝ) + 1) ((k : ℝ) - (D : ℝ)) := by
  have hkD : ((k - D : ℕ) : ℝ) = (k : ℝ) - (D : ℝ) := by rw [Nat.cast_sub hDk]
  rw [Nat.max_def]
  by_cases hle : A + 1 ≤ k - D
  · have hle' : (A : ℝ) + 1 ≤ (k : ℝ) - (D : ℝ) := by
      rw [← hkD]; exact_mod_cast hle
    rw [if_pos hle, max_eq_right hle']
    exact hkD
  · have hle' : ¬ ((A : ℝ) + 1 ≤ (k : ℝ) - (D : ℝ)) := by
      intro h
      apply hle
      rw [← hkD] at h
      exact_mod_cast h
    rw [if_neg hle, max_eq_left (le_of_not_ge hle')]
    push_cast
    rfl

private theorem nat_min_succ_cast_f8q3 {B C k : ℕ} (hCk : C ≤ k) (hone : 1 ≤ k - C) :
    ((min B (k - C - 1) + 1 : ℕ) : ℝ) =
      min ((B : ℝ) + 1) ((k : ℝ) - (C : ℝ)) := by
  have hkC : ((k - C : ℕ) : ℝ) = (k : ℝ) - (C : ℝ) := by rw [Nat.cast_sub hCk]
  have hNat : min B (k - C - 1) + 1 = min (B + 1) (k - C) := by
    rcases le_total B (k - C - 1) with h | h
    · rw [min_eq_left h]
      rw [Nat.min_eq_left (by omega)]
    · have h' : k - C ≤ B + 1 := by omega
      rw [min_eq_right h]
      rw [Nat.min_eq_right h']
      omega
  rw [hNat, Nat.min_def]
  by_cases hle : B + 1 ≤ k - C
  · have hle' : (B : ℝ) + 1 ≤ (k : ℝ) - (C : ℝ) := by
      rw [← hkC]; exact_mod_cast hle
    rw [if_pos hle]
    rw [min_eq_left hle']
    push_cast
    rfl
  · have hle' : ¬ ((B : ℝ) + 1 ≤ (k : ℝ) - (C : ℝ)) := by
      intro hh
      apply hle
      rw [← hkC] at hh
      exact_mod_cast hh
    rw [if_neg hle]
    rw [min_eq_right (le_of_not_ge hle')]
    exact hkC

private theorem pair_count_lower_f8q3 {N k : ℕ} (hN : 3 ^ 10000 ≤ N) (hwin : k ∈ Win N)
    {t : ℝ} (ht : t ∈ Set.Icc (aa N) (bb N)) :
    dd N - 2 * (rad N : ℝ) - 2 ≤
      (((Finset.Ioc ⌊t * dd N⌋₊ ⌊t * dd N + dd N⌋₊ ×ˢ
        Finset.Ioc ⌊(N : ℝ) - t * dd N - dd N⌋₊ ⌊(N : ℝ) - t * dd N⌋₊).filter
        (fun p : ℕ × ℕ => p.1 + p.2 = k)).card : ℝ) := by
  classical
  set A : ℕ := ⌊t * dd N⌋₊ with hAdef
  set B : ℕ := ⌊t * dd N + dd N⌋₊ with hBdef
  set C : ℕ := ⌊(N : ℝ) - t * dd N - dd N⌋₊ with hCdef
  set D : ℕ := ⌊(N : ℝ) - t * dd N⌋₊ with hDdef
  have hN0 : 0 < N := lt_of_lt_of_le (by positivity : 0 < 3 ^ 10000) hN
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN0
  have hb := t_bounds_f8q3 hN ht
  have hx0 : 0 ≤ t * dd N := hb.1
  have hD1 : 1 ≤ dd N := hb.2.1
  have hxD : t * dd N + dd N ≤ N := hb.2.2.1
  have hddpos : 0 < dd N := Lu2010Lemma1.dd_pos hN0
  have hradN := rad_le_N_f8q3 hN
  have hraddiv := rad_le_div_three_f8q3 hN
  have hrad0 : (0 : ℝ) ≤ (rad N : ℝ) := Nat.cast_nonneg _
  have hr1 : (1 : ℝ) ≤ (rad N : ℝ) := by exact_mod_cast rad_ge_one_f8q3 hN
  have hscale := scale_bounds_f8q3 hN
  have hdd6 : (6 : ℝ) ≤ dd N := hscale.1
  have hwin' : N - rad N ≤ k ∧ k ≤ N + rad N := by
    simpa [Win] using Finset.mem_Icc.mp hwin
  have hδlo : (N : ℝ) - (rad N : ℝ) ≤ (k : ℝ) := by
    have hcast : ((N - rad N : ℕ) : ℝ) = (N : ℝ) - (rad N : ℝ) := by
      rw [Nat.cast_sub hradN]
    rw [← hcast]
    exact_mod_cast hwin'.1
  have hδhi : (k : ℝ) ≤ (N : ℝ) + (rad N : ℝ) := by exact_mod_cast hwin'.2
  have hδabs : |(k : ℝ) - (N : ℝ)| ≤ (rad N : ℝ) := by
    rw [abs_le]
    exact ⟨by linarith, by linarith⟩
  let L : ℝ := dd N - 2 * (rad N : ℝ) - 2
  have hLnonneg : 0 ≤ L := by
    dsimp only [L]
    linarith
  -- floor bounds
  have hAle : (A : ℝ) ≤ t * dd N := Nat.floor_le hx0
  have hAlt : t * dd N < (A : ℝ) + 1 := by
    have := Nat.lt_floor_add_one (t * dd N)
    exact_mod_cast this
  have hBle : (B : ℝ) ≤ t * dd N + dd N := by
    exact Nat.floor_le (by linarith)
  have hBgt : t * dd N + dd N < (B : ℝ) + 1 := by
    have := Nat.lt_floor_add_one (t * dd N + dd N)
    exact_mod_cast this
  have hy0 : 0 ≤ (N : ℝ) - t * dd N - dd N := by linarith
  have hCle : (C : ℝ) ≤ (N : ℝ) - t * dd N - dd N := Nat.floor_le hy0
  have hDle : (D : ℝ) ≤ (N : ℝ) - t * dd N := by
    exact Nat.floor_le (by linarith)
  have hDgt : (N : ℝ) - t * dd N < (D : ℝ) + 1 := by
    have := Nat.lt_floor_add_one ((N : ℝ) - t * dd N)
    exact_mod_cast this
  -- four inequalities
  have h1 : (A : ℝ) + 1 + L ≤ (B : ℝ) + 1 := by
    dsimp only [L]
    linarith [hBgt, hAle, hrad0]
  have h2 : (k : ℝ) - (D : ℝ) + L ≤ (B : ℝ) + 1 := by
    dsimp only [L]
    have hkD : (k : ℝ) - (D : ℝ) < t * dd N + (rad N : ℝ) + 1 := by linarith [hDgt, hδhi]
    have hAL : (A : ℝ) + dd N - (rad N : ℝ) ≤ (B : ℝ) := by linarith [hBgt, hAle, hr1]
    linarith [hkD, hAlt, hAL]
  have h3 : (A : ℝ) + 1 + L ≤ (k : ℝ) - (C : ℝ) := by
    dsimp only [L]
    have hkC : (k : ℝ) - (C : ℝ) ≥ t * dd N + dd N - (rad N : ℝ) := by linarith [hCle, hδlo]
    linarith [hkC, hAle, hrad0]
  have h4 : (k : ℝ) - (D : ℝ) + L ≤ (k : ℝ) - (C : ℝ) := by
    have hfloorD : (⌊dd N⌋₊ : ℝ) ≤ (D : ℝ) - (C : ℝ) := by
      have hadd := floor_add_floor_le_f8q3 hy0 hddpos.le
      have heq : (N : ℝ) - t * dd N - dd N + dd N = (N : ℝ) - t * dd N := by ring
      rw [heq] at hadd
      have hcast : ((C + ⌊dd N⌋₊ : ℕ) : ℝ) ≤ (D : ℝ) := by
        exact_mod_cast hadd
      push_cast at hcast
      linarith [hcast]
    have hfloorgt : dd N - 1 < (⌊dd N⌋₊ : ℝ) := by
      have := Nat.lt_floor_add_one (dd N)
      have h' : dd N < (⌊dd N⌋₊ : ℝ) + 1 := by exact_mod_cast this
      linarith
    dsimp only [L]
    linarith [hfloorD, hfloorgt, hrad0]
  -- combine max/min
  have hDk : D ≤ k := by
    have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN0
    have haa : (1 : ℝ) / 3 ≤ aa N := by
      unfold aa
      have h1 : (1 : ℝ) ≤ (N : ℝ) ^ (0.0001 : ℝ) := Real.one_le_rpow hN1 (by norm_num)
      linarith
    have htrad : (rad N : ℝ) ≤ t * dd N := by
      have h1 : aa N * dd N ≤ t * dd N := mul_le_mul_of_nonneg_right ht.1 hddpos.le
      have h2 : dd N / 3 ≤ aa N * dd N := by
        have := mul_le_mul_of_nonneg_right haa hddpos.le
        linarith
      linarith [hraddiv]
    have hDkR : (D : ℝ) ≤ (k : ℝ) := by linarith [hDle, hδlo, htrad]
    exact_mod_cast hDkR
  have hCk : C ≤ k := by
    have hCkR : (C : ℝ) ≤ (k : ℝ) := by linarith [hCle, hδlo, hAle, hx0, hddpos]
    exact_mod_cast hCkR
  have hkCge1 : 1 ≤ k - C := by
    have hkc : (C : ℝ) < (k : ℝ) := by linarith [hCle, hδlo, hAle, hx0, hddpos]
    have : C < k := by exact_mod_cast hkc
    omega
  have hQ1 : ((max (A + 1) (k - D) : ℕ) : ℝ) + L ≤ (B : ℝ) + 1 := by
    rw [nat_max_sub_cast_f8q3 hDk]
    rcases le_total ((A : ℝ) + 1) ((k : ℝ) - (D : ℝ)) with hle | hle
    · rw [max_eq_right hle]; exact h2
    · rw [max_eq_left hle]; exact h1
  have hQ2 : ((max (A + 1) (k - D) : ℕ) : ℝ) + L ≤ (k : ℝ) - (C : ℝ) := by
    rw [nat_max_sub_cast_f8q3 hDk]
    rcases le_total ((A : ℝ) + 1) ((k : ℝ) - (D : ℝ)) with hle | hle
    · rw [max_eq_right hle]; exact h4
    · rw [max_eq_left hle]; exact h3
  have hmaxbound : ((max (A + 1) (k - D) : ℕ) : ℝ) + L ≤
      ((min B (k - C - 1) + 1 : ℕ) : ℝ) := by
    rw [nat_min_succ_cast_f8q3 hCk hkCge1]
    exact le_min hQ1 hQ2
  have hQ_le_P : max (A + 1) (k - D) ≤ min B (k - C - 1) + 1 := by
    by_contra hlt
    push_neg at hlt
    have hQreal : ((min B (k - C - 1) + 1 : ℕ) : ℝ) < ((max (A + 1) (k - D) : ℕ) : ℝ) := by
      exact_mod_cast hlt
    linarith [hQreal, hmaxbound, hLnonneg]
  have hgoalcard : ((min B (k - C - 1) + 1 - max (A + 1) (k - D) : ℕ) : ℝ) ≥ L := by
    rw [Nat.cast_sub hQ_le_P]
    linarith [hmaxbound]
  have hcardformula := pair_card_formula_f8q3 A B C D k
  have hfilter : ((Finset.Ioc ⌊t * dd N⌋₊ ⌊t * dd N + dd N⌋₊ ×ˢ
        Finset.Ioc ⌊(N : ℝ) - t * dd N - dd N⌋₊ ⌊(N : ℝ) - t * dd N⌋₊).filter
        (fun p : ℕ × ℕ => p.1 + p.2 = k)).card =
      min B (k - C - 1) + 1 - max (A + 1) (k - D) := by
    rw [show ((Finset.Ioc ⌊t * dd N⌋₊ ⌊t * dd N + dd N⌋₊ ×ˢ
          Finset.Ioc ⌊(N : ℝ) - t * dd N - dd N⌋₊ ⌊(N : ℝ) - t * dd N⌋₊).filter
          (fun p : ℕ × ℕ => p.1 + p.2 = k)).card =
        ((Finset.Ioc A B ×ˢ Finset.Ioc C D).filter
          (fun p : ℕ × ℕ => p.1 + p.2 = k)).card from by
      rw [hAdef, hBdef, hCdef, hDdef]]
    exact hcardformula
  rw [hfilter]
  exact hgoalcard

private theorem PP_ge_two_f8q3 {N : ℕ} (hN : 3 ^ 10000 ≤ N) : (2 : ℝ) ≤ PP N := by
  have hN0 : 0 < N := lt_of_lt_of_le (by positivity : 0 < 3 ^ 10000) hN
  have hbase : ((3 : ℝ) ^ (10000 : ℕ)) ≤ (N : ℝ) := by exact_mod_cast hN
  unfold PP c
  have hp := Real.rpow_le_rpow (by positivity : (0 : ℝ) ≤ (3 : ℝ) ^ (10000 : ℕ)) hbase
    (by norm_num : (0 : ℝ) ≤ 0.1215)
  have heq : ((3 : ℝ) ^ (10000 : ℕ)) ^ (0.1215 : ℝ) = 3 ^ (1215 : ℝ) := by
    rw [← Real.rpow_natCast (3 : ℝ) 10000, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3)]
    norm_num
  have h2 : (2 : ℝ) ≤ 3 ^ (1215 : ℝ) := by
    have h1 : (2 : ℝ) ≤ (3 : ℝ) ^ (1 : ℝ) := by rw [Real.rpow_one]; norm_num
    exact h1.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num))
  calc (2 : ℝ) ≤ 3 ^ (1215 : ℝ) := h2
    _ = ((3 : ℝ) ^ (10000 : ℕ)) ^ (0.1215 : ℝ) := heq.symm
    _ ≤ (N : ℝ) ^ (0.1215 : ℝ) := hp

private theorem majorD3_eq_sum_f8q3 (N k : ℕ) :
    majorD3 N k = ∑ q ∈ Finset.Icc 1 ⌊PP N⌋₊,
      ((LeanLab.HeathBrown1985.gm k q : ℝ) : ℂ) *
        (∫ z in (-1 / (q * Lu2010Orth.QQ N))..(1 / (q * Lu2010Orth.QQ N)),
          ∫ t in aa N..bb N,
            (∑ n ∈ Finset.Ioc ⌊t * dd N⌋₊ ⌊t * dd N + dd N⌋₊, Lu2010Orth.ee (n * z)) *
            (∑ m ∈ Finset.Ioc ⌊(N : ℝ) - t * dd N - dd N⌋₊ ⌊(N : ℝ) - t * dd N⌋₊,
              Lu2010Orth.ee (m * z)) *
            Lu2010Orth.ee (-(k : ℝ) * z)) := by
  unfold majorD3
  apply Finset.sum_congr rfl
  intro q hq
  have hq1 : 1 ≤ q := (Finset.mem_Icc.mp hq).1
  exact modulus_factor_f8q3 N q k hq1

private theorem truncation_error_q_f8q3 {N k q : ℕ} (hN : 3 ^ 10000 ≤ N) (hq : 1 ≤ q) :
    ‖(∫ z in (-1 / (q * Lu2010Orth.QQ N))..(1 / (q * Lu2010Orth.QQ N)),
        ∫ t in aa N..bb N,
          (∑ n ∈ Finset.Ioc ⌊t * dd N⌋₊ ⌊t * dd N + dd N⌋₊, Lu2010Orth.ee (n * z)) *
          (∑ m ∈ Finset.Ioc ⌊(N : ℝ) - t * dd N - dd N⌋₊ ⌊(N : ℝ) - t * dd N⌋₊,
            Lu2010Orth.ee (m * z)) *
          Lu2010Orth.ee (-(k : ℝ) * z)) -
      (∫ t in aa N..bb N,
        (((Finset.Ioc ⌊t * dd N⌋₊ ⌊t * dd N + dd N⌋₊ ×ˢ
          Finset.Ioc ⌊(N : ℝ) - t * dd N - dd N⌋₊ ⌊(N : ℝ) - t * dd N⌋₊).filter
            (fun p : ℕ × ℕ => p.1 + p.2 = k)).card : ℂ))‖ ≤
      (bb N - aa N) * (q : ℝ) * Lu2010Orth.QQ N / 2 := by
  have hscale := scale_bounds_f8q3 hN
  have hQ2 : (2 : ℝ) ≤ Lu2010Orth.QQ N := hscale.2.1
  have hqpos : 0 < (q : ℝ) := by exact_mod_cast hq
  have hq1r : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hQpos : 0 < Lu2010Orth.QQ N := by linarith
  have hr0 : 0 < 1 / ((q : ℝ) * Lu2010Orth.QQ N) := by positivity
  have hr1 : 1 / ((q : ℝ) * Lu2010Orth.QQ N) ≤ 1 / 2 := by
    have hqQ : (2 : ℝ) ≤ (q : ℝ) * Lu2010Orth.QQ N := by nlinarith
    have := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 2) hqQ
    simpa using this
  have h := plain_truncation_error_f8q3 (N := N) (k := k) hN
    (r := 1 / ((q : ℝ) * Lu2010Orth.QQ N)) hr0 hr1
  have hcalc : (bb N - aa N) / (2 * (1 / ((q : ℝ) * Lu2010Orth.QQ N))) =
      (bb N - aa N) * (q : ℝ) * Lu2010Orth.QQ N / 2 := by
    field_simp
  have hneg : -(1 / ((q : ℝ) * Lu2010Orth.QQ N)) =
      -1 / ((q : ℝ) * Lu2010Orth.QQ N) := by ring
  rw [hcalc] at h
  rwa [hneg] at h

private theorem d3_error_sum_f8q3 {N k : ℕ} (hN : 3 ^ 10000 ≤ N) :
    ‖∑ q ∈ Finset.Icc 1 ⌊PP N⌋₊,
      ((LeanLab.HeathBrown1985.gm k q : ℝ) : ℂ) *
        ((∫ z in (-1 / (q * Lu2010Orth.QQ N))..(1 / (q * Lu2010Orth.QQ N)),
            ∫ t in aa N..bb N,
              (∑ n ∈ Finset.Ioc ⌊t * dd N⌋₊ ⌊t * dd N + dd N⌋₊, Lu2010Orth.ee (n * z)) *
              (∑ m ∈ Finset.Ioc ⌊(N : ℝ) - t * dd N - dd N⌋₊ ⌊(N : ℝ) - t * dd N⌋₊,
                Lu2010Orth.ee (m * z)) *
              Lu2010Orth.ee (-(k : ℝ) * z)) -
          (∫ t in aa N..bb N,
            (((Finset.Ioc ⌊t * dd N⌋₊ ⌊t * dd N + dd N⌋₊ ×ˢ
              Finset.Ioc ⌊(N : ℝ) - t * dd N - dd N⌋₊ ⌊(N : ℝ) - t * dd N⌋₊).filter
                (fun p : ℕ × ℕ => p.1 + p.2 = k)).card : ℂ)))‖ ≤
      (bb N - aa N) * Lu2010Orth.QQ N * (⌊PP N⌋₊ : ℝ) ^ 2 / 2 := by
  classical
  let F : ℕ := ⌊PP N⌋₊
  let T : ℕ → ℂ := fun q =>
    ((LeanLab.HeathBrown1985.gm k q : ℝ) : ℂ) *
      ((∫ z in (-1 / (q * Lu2010Orth.QQ N))..(1 / (q * Lu2010Orth.QQ N)),
          ∫ t in aa N..bb N,
            (∑ n ∈ Finset.Ioc ⌊t * dd N⌋₊ ⌊t * dd N + dd N⌋₊, Lu2010Orth.ee (n * z)) *
            (∑ m ∈ Finset.Ioc ⌊(N : ℝ) - t * dd N - dd N⌋₊ ⌊(N : ℝ) - t * dd N⌋₊,
              Lu2010Orth.ee (m * z)) *
            Lu2010Orth.ee (-(k : ℝ) * z)) -
        (∫ t in aa N..bb N,
          (((Finset.Ioc ⌊t * dd N⌋₊ ⌊t * dd N + dd N⌋₊ ×ˢ
            Finset.Ioc ⌊(N : ℝ) - t * dd N - dd N⌋₊ ⌊(N : ℝ) - t * dd N⌋₊).filter
              (fun p : ℕ × ℕ => p.1 + p.2 = k)).card : ℂ)))
  have hscale := scale_bounds_f8q3 hN
  have hbamul := bad_mul N (lt_of_lt_of_le (by positivity : 0 < 3 ^ 10000) hN)
  have hbanonneg : 0 ≤ bb N - aa N := by
    have hddpos := Lu2010Lemma1.dd_pos (lt_of_lt_of_le (by positivity : 0 < 3 ^ 10000) hN)
    apply (mul_nonneg_iff_of_pos_right hddpos).mp
    rw [hbamul]; positivity
  have hQpos : 0 ≤ Lu2010Orth.QQ N := by linarith [hscale.2.1]
  have hterm (q : ℕ) (hq : q ∈ Finset.Icc 1 F) : ‖T q‖ ≤
      (bb N - aa N) * (q : ℝ) * Lu2010Orth.QQ N / 2 := by
    have hq1 : 1 ≤ q := (Finset.mem_Icc.mp hq).1
    have hgm : ‖((LeanLab.HeathBrown1985.gm k q : ℝ) : ℂ)‖ ≤ 1 := by
      rw [Complex.norm_real, Real.norm_eq_abs]
      exact LeanLab.HeathBrown1985.abs_gm_le_one k q
    have htr := truncation_error_q_f8q3 (N := N) (k := k) (q := q) hN hq1
    dsimp only [T]
    rw [norm_mul]
    calc ‖((LeanLab.HeathBrown1985.gm k q : ℝ) : ℂ)‖ *
          ‖(∫ z in (-1 / (q * Lu2010Orth.QQ N))..(1 / (q * Lu2010Orth.QQ N)),
              ∫ t in aa N..bb N, _) - _‖
        ≤ 1 * ((bb N - aa N) * (q : ℝ) * Lu2010Orth.QQ N / 2) := by
          exact mul_le_mul hgm htr (norm_nonneg _) (by positivity)
      _ = (bb N - aa N) * (q : ℝ) * Lu2010Orth.QQ N / 2 := by ring
  calc ‖∑ q ∈ Finset.Icc 1 F, T q‖
      ≤ ∑ q ∈ Finset.Icc 1 F, ‖T q‖ := norm_sum_le _ _
    _ ≤ ∑ q ∈ Finset.Icc 1 F, (bb N - aa N) * (q : ℝ) * Lu2010Orth.QQ N / 2 :=
        Finset.sum_le_sum hterm
    _ = (bb N - aa N) * Lu2010Orth.QQ N / 2 * ∑ q ∈ Finset.Icc 1 F, (q : ℝ) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro q _
        ring
    _ ≤ (bb N - aa N) * Lu2010Orth.QQ N / 2 * (F : ℝ) ^ 2 := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        calc ∑ q ∈ Finset.Icc 1 F, (q : ℝ)
            ≤ ∑ _q ∈ Finset.Icc 1 F, (F : ℝ) := by
              apply Finset.sum_le_sum
              intro q hq
              exact_mod_cast (Finset.mem_Icc.mp hq).2
          _ = (F : ℝ) * (F : ℝ) := by
              rw [Finset.sum_const, nsmul_eq_mul, Nat.card_Icc]
              push_cast
              ring
          _ = (F : ℝ) ^ 2 := by ring
    _ = (bb N - aa N) * Lu2010Orth.QQ N * (⌊PP N⌋₊ : ℝ) ^ 2 / 2 := by
        dsimp only [F]; ring

private theorem integrated_pair_count_lower_f8q3 {N k : ℕ} (hN : 3 ^ 10000 ≤ N)
    (hwin : k ∈ Win N) :
    (N : ℝ) / 3 - (bb N - aa N) * (2 * (rad N : ℝ) + 2) ≤
      ∫ t in aa N..bb N,
        (((Finset.Ioc ⌊t * dd N⌋₊ ⌊t * dd N + dd N⌋₊ ×ˢ
          Finset.Ioc ⌊(N : ℝ) - t * dd N - dd N⌋₊ ⌊(N : ℝ) - t * dd N⌋₊).filter
            (fun p : ℕ × ℕ => p.1 + p.2 = k)).card : ℝ) := by
  have hN0 : 0 < N := lt_of_lt_of_le (by positivity : 0 < 3 ^ 10000) hN
  have hab := aa_le_bb_f8q3 hN0
  have hint := pair_count_integrable_f8q3 N k
  have hmono := intervalIntegral.integral_mono_on (f := fun _ : ℝ => dd N - 2 * (rad N : ℝ) - 2)
    (g := fun t : ℝ =>
      (((Finset.Ioc ⌊t * dd N⌋₊ ⌊t * dd N + dd N⌋₊ ×ˢ
        Finset.Ioc ⌊(N : ℝ) - t * dd N - dd N⌋₊ ⌊(N : ℝ) - t * dd N⌋₊).filter
          (fun p : ℕ × ℕ => p.1 + p.2 = k)).card : ℝ))
    hab intervalIntegrable_const hint
    (fun t ht => pair_count_lower_f8q3 (N := N) (k := k) hN hwin ht)
  have hid : (bb N - aa N) * (dd N - 2 * (rad N : ℝ) - 2) =
      (N : ℝ) / 3 - (bb N - aa N) * (2 * (rad N : ℝ) + 2) := by
    calc (bb N - aa N) * (dd N - 2 * (rad N : ℝ) - 2)
        = (bb N - aa N) * dd N - (bb N - aa N) * (2 * (rad N : ℝ) + 2) := by ring
      _ = (N : ℝ) / 3 - (bb N - aa N) * (2 * (rad N : ℝ) + 2) := by
          rw [bad_mul N hN0]
  simpa only [intervalIntegral.integral_const, smul_eq_mul, hid] using hmono

private theorem C0_le_one_f8q3 : LeanLab.ExceptionalSet.BG2026.C0 ≤ 1 := by
  rw [LeanLab.ExceptionalSet.Lu2010Singular.C0_eq_twinC]
  exact le_trans LeanLab.ChenExplicit.twinC_le_06614 (by norm_num)

private theorem Sing_le_two_divisors_f8q3 {k : ℕ} (hk : 1 ≤ k) :
    LeanLab.ExceptionalSet.BG2026.Sing k ≤ 2 * (k.divisors.card : ℝ) := by
  classical
  unfold LeanLab.ExceptionalSet.BG2026.Sing
  have hC0 : LeanLab.ExceptionalSet.BG2026.C0 ≤ 1 := C0_le_one_f8q3
  have hC00 : 0 ≤ LeanLab.ExceptionalSet.BG2026.C0 := LeanLab.ExceptionalSet.BG2026.C0_pos.le
  let s := k.primeFactors.filter (2 < ·)
  have hfac : ∀ p ∈ s, (0 : ℝ) ≤ 1 + 1 / ((p : ℝ) - 2) ∧
      1 + 1 / ((p : ℝ) - 2) ≤ 2 := by
    intro p hp
    have hpgt : 2 < p := (Finset.mem_filter.mp hp).2
    have hpr : (2 : ℝ) < p := by exact_mod_cast hpgt
    have hp3 : (3 : ℝ) ≤ p := by
      have : 3 ≤ p := by omega
      exact_mod_cast this
    have hpos : 0 < (p : ℝ) - 2 := by linarith
    constructor
    · positivity
    · have hle : 1 / ((p : ℝ) - 2) ≤ 1 := by
        rw [div_le_one hpos]; linarith
      linarith
  have hprod : ∏ p ∈ s, (1 + 1 / ((p : ℝ) - 2)) ≤ (2 : ℝ) ^ s.card := by
    calc (∏ p ∈ s, (1 + 1 / ((p : ℝ) - 2))) ≤ (∏ _p ∈ s, (2 : ℝ)) :=
          Finset.prod_le_prod₀ (fun p hp => (hfac p hp).1) (fun p hp => (hfac p hp).2)
      _ = (2 : ℝ) ^ s.card := by rw [Finset.prod_const]
  have hcard1 : s.card ≤ k.primeFactors.card := Finset.card_le_card (Finset.filter_subset _ _)
  have hpow2 : (2 : ℝ) ^ s.card ≤ (2 : ℝ) ^ k.primeFactors.card :=
    pow_le_pow_right₀ (by norm_num) hcard1
  have htwo : (2 : ℝ) ^ k.primeFactors.card ≤ (k.divisors.card : ℝ) :=
    LeanLab.HeathBrown1985.two_pow_le_card_divisors k hk
  have hprod2 : ∏ p ∈ s, (1 + 1 / ((p : ℝ) - 2)) ≤ (k.divisors.card : ℝ) :=
    hprod.trans (hpow2.trans htwo)
  have hprod_nonneg : 0 ≤ ∏ p ∈ s, (1 + 1 / ((p : ℝ) - 2)) :=
    Finset.prod_nonneg (fun p hp => (hfac p hp).1)
  calc (2 * LeanLab.ExceptionalSet.BG2026.C0 * ∏ p ∈ s, (1 + 1 / ((p : ℝ) - 2)))
      ≤ 2 * 1 * (k.divisors.card : ℝ) :=
        mul_le_mul (by nlinarith [hC0, hC00]) hprod2 hprod_nonneg (by norm_num)
    _ = 2 * (k.divisors.card : ℝ) := by ring

private theorem eventually_mul_rpow_le_f8q3 {a b C : ℝ} (hab : a < b) :
    ∀ᶠ N : ℕ in Filter.atTop, C * (N : ℝ) ^ a ≤ (N : ℝ) ^ b := by
  have hbd : 0 < b - a := sub_pos.mpr hab
  have ht : Tendsto (fun N : ℕ => (N : ℝ) ^ (b - a)) atTop atTop :=
    (tendsto_rpow_atTop hbd).comp tendsto_natCast_atTop_atTop
  have hN1 : ∀ᶠ N : ℕ in atTop, (1 : ℝ) ≤ (N : ℝ) := by
    filter_upwards [Filter.eventually_ge_atTop (1 : ℕ)] with N hN
    exact_mod_cast hN
  filter_upwards [ht.eventually_ge_atTop C, hN1] with N hNC hN
  have hNpos : 0 < (N : ℝ) := by linarith
  have hsplit : (N : ℝ) ^ b = (N : ℝ) ^ a * (N : ℝ) ^ (b - a) := by
    rw [← Real.rpow_add hNpos]
    congr 1
    ring
  rw [hsplit, mul_comm C ((N : ℝ) ^ a)]
  exact mul_le_mul_of_nonneg_left hNC (Real.rpow_nonneg hNpos.le a)

private theorem dd_le_third_f8q3 {N : ℕ} (hN : 3 ^ 10000 ≤ N) :
    dd N ≤ (N : ℝ) / 3 := by
  have hN0 : 0 < N := lt_of_lt_of_le (by positivity : 0 < 3 ^ 10000) hN
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN0
  have hExp : (3 : ℝ) ≤ (N : ℝ) ^ (0.0001 : ℝ) := by
    have h3N : ((3 : ℝ) ^ (10000 : ℕ)) ≤ (N : ℝ) := by exact_mod_cast hN
    have hp := Real.rpow_le_rpow (by positivity : (0 : ℝ) ≤ (3 : ℝ) ^ (10000 : ℕ)) h3N
      (by norm_num : (0 : ℝ) ≤ 0.0001)
    have heq : ((3 : ℝ) ^ (10000 : ℕ)) ^ (0.0001 : ℝ) = 3 := by
      rw [← Real.rpow_natCast (3 : ℝ) 10000, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3)]
      norm_num
    simpa [heq] using hp
  have hNd : (N : ℝ) ^ (0.0001 : ℝ) * dd N = N := by
    unfold dd
    rw [← Real.rpow_add hNr]
    norm_num
  have h := mul_le_mul_of_nonneg_right hExp (Lu2010Lemma1.dd_pos hN0).le
  rw [hNd] at h
  linarith

private theorem errA_le_f8q3 {N : ℕ} (hN : 3 ^ 10000 ≤ N) {k : ℕ} (hwin : k ∈ Win N) :
    (bb N - aa N) * (2 * (rad N : ℝ) + 2) ≤ 2 * (N : ℝ) ^ (0.99989 : ℝ) := by
  have hN0 : 0 < N := lt_of_lt_of_le (by positivity : 0 < 3 ^ 10000) hN
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN0
  have hrad1 : (1 : ℝ) ≤ (rad N : ℝ) := by exact_mod_cast rad_ge_one_f8q3 hN
  have hrad_rpow : (rad N : ℝ) ≤ (N : ℝ) ^ (0.99979 : ℝ) :=
    rad_le_rpow_f8q3 hN0
  have hlen : bb N - aa N = (N : ℝ) ^ (0.0001 : ℝ) / 3 := length_eq_f8q3 hN0
  have hba0 : 0 ≤ bb N - aa N := by rw [hlen]; positivity
  have hr2 : 2 * (rad N : ℝ) + 2 ≤ 4 * (rad N : ℝ) := by linarith
  calc (bb N - aa N) * (2 * (rad N : ℝ) + 2)
      ≤ (bb N - aa N) * (4 * (rad N : ℝ)) := by
        exact mul_le_mul_of_nonneg_left hr2 hba0
    _ = ((N : ℝ) ^ (0.0001 : ℝ) / 3) * (4 * (rad N : ℝ)) := by rw [hlen]
    _ ≤ ((N : ℝ) ^ (0.0001 : ℝ) / 3) * (4 * (N : ℝ) ^ (0.99979 : ℝ)) := by gcongr
    _ = (4 / 3) * ((N : ℝ) ^ (0.0001 : ℝ) * (N : ℝ) ^ (0.99979 : ℝ)) := by ring
    _ = (4 / 3) * ((N : ℝ) ^ (0.99989 : ℝ)) := by
        rw [← Real.rpow_add hNr]; norm_num
    _ ≤ 2 * (N : ℝ) ^ (0.99989 : ℝ) := by
        have hp : (0 : ℝ) ≤ (N : ℝ) ^ (0.99989 : ℝ) := Real.rpow_nonneg hNr.le _
        nlinarith

private theorem Sing_errA_eventually_f8q3 (Cdiv : ℝ) (hCdiv0 : 0 < Cdiv)
    (hCdiv : ∀ n : ℕ, 1 ≤ n → (n.divisors.card : ℝ) ≤
      Cdiv * (n : ℝ) ^ (((100000 : ℕ) : ℝ)⁻¹)) :
    ∀ᶠ N : ℕ in Filter.atTop, ∀ k ∈ Win N, Even k →
      LeanLab.ExceptionalSet.BG2026.Sing k *
        ((bb N - aa N) * (2 * (rad N : ℝ) + 2)) ≤ (N : ℝ) ^ (0.99995 : ℝ) := by
  have hpow := eventually_mul_rpow_le_f8q3 (a := (0.9999 : ℝ)) (b := (0.99995 : ℝ))
    (C := 8 * Cdiv) (by norm_num)
  filter_upwards [hpow, Filter.eventually_ge_atTop (3 ^ 10000 : ℕ)] with N hpowN hN k hwin hEven
  have hN0 : 0 < N := lt_of_lt_of_le (by positivity : 0 < 3 ^ 10000) hN
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN0
  have hradN := rad_le_N_f8q3 hN
  have hraddiv := rad_le_div_three_f8q3 hN
  have hddle := dd_le_third_f8q3 hN
  have hddltN : dd N < (N : ℝ) := by
    calc dd N ≤ (N : ℝ) / 3 := hddle
      _ < (N : ℝ) := by linarith
  have hradlt : (rad N : ℝ) < (N : ℝ) := by linarith
  have hradltNat : rad N < N := by exact_mod_cast hradlt
  have hwin' : N - rad N ≤ k ∧ k ≤ N + rad N := by
    simpa [Win] using Finset.mem_Icc.mp hwin
  have hk1 : 1 ≤ k := by omega
  have hk2N : k ≤ 2 * N := by
    have hradle : rad N ≤ N := by omega
    omega
  have hSing := Sing_le_two_divisors_f8q3 hk1
  have hdivk := hCdiv k hk1
  let a : ℝ := ((100000 : ℕ) : ℝ)⁻¹
  have ha : a = 0.00001 := by dsimp only [a]; norm_num
  have hdivk' : (k.divisors.card : ℝ) ≤ Cdiv * (k : ℝ) ^ a := by
    simpa only [a] using hdivk
  have hkpow : (k : ℝ) ^ a ≤ 2 * (N : ℝ) ^ a := by
    have hk2Nr : (k : ℝ) ≤ 2 * (N : ℝ) := by exact_mod_cast hk2N
    have h1 : (k : ℝ) ^ a ≤ (2 * (N : ℝ)) ^ a :=
      Real.rpow_le_rpow (Nat.cast_nonneg k) hk2Nr (by rw [ha]; norm_num)
    have h2 : (2 * (N : ℝ)) ^ a = (2 : ℝ) ^ a * (N : ℝ) ^ a :=
      Real.mul_rpow (by norm_num) hNr.le
    have h3 : (2 : ℝ) ^ a ≤ 2 := by
      have h := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
        (by rw [ha]; norm_num : a ≤ (1 : ℝ))
      simpa only [Real.rpow_one] using h
    rw [h2] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right h3 (Real.rpow_nonneg hNr.le a))
  have hSingpow : LeanLab.ExceptionalSet.BG2026.Sing k ≤
      4 * Cdiv * (N : ℝ) ^ (0.00001 : ℝ) := by
    rw [← ha]
    calc LeanLab.ExceptionalSet.BG2026.Sing k ≤ 2 * (k.divisors.card : ℝ) := hSing
      _ ≤ 2 * (Cdiv * (k : ℝ) ^ a) := by
          apply mul_le_mul_of_nonneg_left hdivk' (by norm_num)
      _ ≤ 2 * (Cdiv * (2 * (N : ℝ) ^ a)) := by
          apply mul_le_mul_of_nonneg_left
          · exact mul_le_mul_of_nonneg_left hkpow hCdiv0.le
          · norm_num
      _ = 4 * Cdiv * (N : ℝ) ^ a := by ring
  have herrA := errA_le_f8q3 hN (k := k) hwin
  have hba0 : 0 ≤ bb N - aa N := by
    rw [length_eq_f8q3 hN0]
    apply div_nonneg
    · exact Real.rpow_nonneg hNr.le _
    · norm_num
  have hmul := mul_le_mul hSingpow herrA
    (mul_nonneg hba0 (by
      have hradcast : (0 : ℝ) ≤ (rad N : ℝ) := Nat.cast_nonneg (rad N)
      linarith))
    (mul_nonneg (mul_nonneg (by norm_num) hCdiv0.le) (Real.rpow_nonneg hNr.le _))
  have hrearr : (4 * Cdiv * (N : ℝ) ^ (0.00001 : ℝ)) *
        (2 * (N : ℝ) ^ (0.99989 : ℝ)) = 8 * Cdiv * (N : ℝ) ^ (0.9999 : ℝ) := by
    have hp1 : (N : ℝ) ^ (0.9999 : ℝ) =
        (N : ℝ) ^ (0.00001 : ℝ) * (N : ℝ) ^ (0.99989 : ℝ) := by
      rw [← Real.rpow_add hNr]; norm_num
    rw [hp1]; ring
  exact (hmul.trans (le_of_eq hrearr)).trans hpowN

private theorem divisor_tail_eventually_f8q3 (Cdiv : ℝ) (hCdiv0 : 0 < Cdiv)
    (hCdiv : ∀ n : ℕ, 1 ≤ n → (n.divisors.card : ℝ) ≤
      Cdiv * (n : ℝ) ^ (((100000 : ℕ) : ℝ)⁻¹)) :
    ∀ᶠ N : ℕ in Filter.atTop, ∀ k : ℕ, 1 ≤ k → k ≤ 2 * N →
      4 * ((6 + 2 * Real.log (⌊PP N⌋₊ : ℝ)) * (k.divisors.card : ℝ) ^ 2 /
        (⌊PP N⌋₊ : ℝ)) ≤
        (10000 * (Cdiv + 1) ^ 2) * (N : ℝ) ^ (-0.1202 : ℝ) := by
  filter_upwards [Filter.eventually_ge_atTop (3 ^ 10000 : ℕ)] with N hN k hk hk2N
  have hN0 : 0 < N := lt_of_lt_of_le (by positivity : 0 < 3 ^ 10000) hN
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN0
  have hP2 : (2 : ℝ) ≤ PP N := PP_ge_two_f8q3 hN
  let F : ℕ := ⌊PP N⌋₊
  have hFle : (F : ℝ) ≤ PP N := Nat.floor_le (by linarith)
  have hFgt : PP N < (F : ℝ) + 1 := by
    have := Nat.lt_floor_add_one (PP N)
    exact_mod_cast this
  have hFge : PP N / 2 ≤ (F : ℝ) := by linarith
  have hF1nat : 1 ≤ F := by
    apply Nat.le_floor
    have h1 : (1 : ℝ) ≤ PP N := by linarith
    simpa using h1
  have hF1 : (1 : ℝ) ≤ (F : ℝ) := by exact_mod_cast hF1nat
  have hFpos : 0 < (F : ℝ) := by linarith
  have hlog := Real.log_le_rpow_div (x := (F : ℝ)) hFpos.le
    (by norm_num : (0 : ℝ) < 0.01)
  have hlog' : Real.log (F : ℝ) ≤ 100 * (F : ℝ) ^ (0.01 : ℝ) := by
    convert hlog using 1 <;> field_simp <;> norm_num
  have hFpow01_ge : (1 : ℝ) ≤ (F : ℝ) ^ (0.01 : ℝ) :=
    Real.one_le_rpow hF1 (by norm_num)
  have h6 : 6 + 2 * Real.log (F : ℝ) ≤ 206 * (F : ℝ) ^ (0.01 : ℝ) := by nlinarith
  have hFpow_le : (F : ℝ) ^ (0.01 : ℝ) ≤ (N : ℝ) ^ (0.001215 : ℝ) := by
    calc (F : ℝ) ^ (0.01 : ℝ) ≤ (PP N) ^ (0.01 : ℝ) :=
          Real.rpow_le_rpow (by linarith) hFle (by norm_num)
      _ = ((N : ℝ) ^ (0.1215 : ℝ)) ^ (0.01 : ℝ) := by
          rw [show PP N = (N : ℝ) ^ (0.1215 : ℝ) by rfl]
      _ = (N : ℝ) ^ (0.001215 : ℝ) := by
          rw [← Real.rpow_mul hNr.le]; norm_num
  have hinvF : (F : ℝ)⁻¹ ≤ 2 * (N : ℝ) ^ (-0.1215 : ℝ) := by
    calc (F : ℝ)⁻¹ ≤ (PP N / 2)⁻¹ := inv_anti₀ (by linarith) hFge
      _ = 2 * (PP N)⁻¹ := by field_simp
      _ = 2 * (N : ℝ) ^ (-0.1215 : ℝ) := by
          congr 1
          rw [show PP N = (N : ℝ) ^ (0.1215 : ℝ) by rfl, ← Real.rpow_neg hNr.le]
  have hdivF : (6 + 2 * Real.log (F : ℝ)) / (F : ℝ) ≤
      412 * (N : ℝ) ^ (-0.120285 : ℝ) := by
    rw [div_eq_mul_inv]
    have h6' : 6 + 2 * Real.log (F : ℝ) ≤ 206 * (N : ℝ) ^ (0.001215 : ℝ) :=
      h6.trans (mul_le_mul_of_nonneg_left hFpow_le (by norm_num))
    have hmul := mul_le_mul h6' hinvF (inv_nonneg.mpr hFpos.le)
      (mul_nonneg (by norm_num) (Real.rpow_nonneg hNr.le _))
    calc (6 + 2 * Real.log (F : ℝ)) * (F : ℝ)⁻¹
        ≤ (206 * (N : ℝ) ^ (0.001215 : ℝ)) * (2 * (N : ℝ) ^ (-0.1215 : ℝ)) := hmul
      _ = 412 * ((N : ℝ) ^ (0.001215 : ℝ) * (N : ℝ) ^ (-0.1215 : ℝ)) := by ring
      _ = 412 * (N : ℝ) ^ (-0.120285 : ℝ) := by
          rw [← Real.rpow_add hNr]; norm_num
  let a : ℝ := ((100000 : ℕ) : ℝ)⁻¹
  have ha : a = 0.00001 := by dsimp only [a]; norm_num
  have hdivk : (k.divisors.card : ℝ) ≤ Cdiv * (k : ℝ) ^ a := by
    simpa only [a] using hCdiv k hk
  have hkpow : (k : ℝ) ^ a ≤ 2 * (N : ℝ) ^ a := by
    have hk2Nr : (k : ℝ) ≤ 2 * (N : ℝ) := by exact_mod_cast hk2N
    have h1 : (k : ℝ) ^ a ≤ (2 * (N : ℝ)) ^ a :=
      Real.rpow_le_rpow (Nat.cast_nonneg k) hk2Nr (by rw [ha]; norm_num)
    have h2 : (2 * (N : ℝ)) ^ a = (2 : ℝ) ^ a * (N : ℝ) ^ a :=
      Real.mul_rpow (by norm_num) hNr.le
    have h3 : (2 : ℝ) ^ a ≤ 2 := by
      have h := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
        (by rw [ha]; norm_num : a ≤ (1 : ℝ))
      simpa only [Real.rpow_one] using h
    rw [h2] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right h3 (Real.rpow_nonneg hNr.le a))
  have hd : (k.divisors.card : ℝ) ^ 2 ≤ 4 * Cdiv ^ 2 * (N : ℝ) ^ (0.00002 : ℝ) := by
    have h1 := pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ (k.divisors.card : ℝ)) hdivk 2
    calc (k.divisors.card : ℝ) ^ 2 ≤ (Cdiv * (k : ℝ) ^ a) ^ 2 := h1
      _ = Cdiv ^ 2 * ((k : ℝ) ^ a) ^ 2 := by ring
      _ ≤ Cdiv ^ 2 * (2 * (N : ℝ) ^ a) ^ 2 := by
          apply mul_le_mul_of_nonneg_left
          · exact pow_le_pow_left₀ (Real.rpow_nonneg (Nat.cast_nonneg k) a) hkpow 2
          · positivity
      _ = 4 * Cdiv ^ 2 * ((N : ℝ) ^ a) ^ 2 := by ring
      _ = 4 * Cdiv ^ 2 * (N : ℝ) ^ (0.00002 : ℝ) := by
          congr 1
          have hsq : ((N : ℝ) ^ a) ^ 2 = ((N : ℝ) ^ a) ^ (2 : ℕ) := by rw [pow_two]
          rw [hsq, ← Real.rpow_natCast ((N : ℝ) ^ a) 2, ← Real.rpow_mul hNr.le]
          rw [ha]; norm_num
  have hcomb : (6 + 2 * Real.log (F : ℝ)) * (k.divisors.card : ℝ) ^ 2 / (F : ℝ) =
      ((6 + 2 * Real.log (F : ℝ)) / (F : ℝ)) * (k.divisors.card : ℝ) ^ 2 := by
    field_simp
  have hprod1 : ((6 + 2 * Real.log (F : ℝ)) / (F : ℝ)) *
        (k.divisors.card : ℝ) ^ 2 ≤
      (412 * (N : ℝ) ^ (-0.120285 : ℝ)) * (4 * Cdiv ^ 2 * (N : ℝ) ^ (0.00002 : ℝ)) := by
    apply mul_le_mul hdivF hd (sq_nonneg _) (by positivity)
  have hpowcomb : (412 * (N : ℝ) ^ (-0.120285 : ℝ)) *
        (4 * Cdiv ^ 2 * (N : ℝ) ^ (0.00002 : ℝ)) =
      1648 * Cdiv ^ 2 * (N : ℝ) ^ (-0.120265 : ℝ) := by
    have hp : (N : ℝ) ^ (-0.120265 : ℝ) =
        (N : ℝ) ^ (-0.120285 : ℝ) * (N : ℝ) ^ (0.00002 : ℝ) := by
      rw [← Real.rpow_add hNr]; norm_num
    rw [hp]; ring
  have hfinal1 : (6 + 2 * Real.log (F : ℝ)) * (k.divisors.card : ℝ) ^ 2 / (F : ℝ) ≤
      1648 * Cdiv ^ 2 * (N : ℝ) ^ (-0.120265 : ℝ) := by
    rw [hcomb]
    exact hprod1.trans (le_of_eq hpowcomb)
  have hfinal2 : 4 * ((6 + 2 * Real.log (F : ℝ)) * (k.divisors.card : ℝ) ^ 2 / (F : ℝ)) ≤
      6592 * Cdiv ^ 2 * (N : ℝ) ^ (-0.120265 : ℝ) := by
    have := mul_le_mul_of_nonneg_left hfinal1 (by norm_num : (0 : ℝ) ≤ 4)
    linarith
  have hexp_le : (N : ℝ) ^ (-0.120265 : ℝ) ≤ (N : ℝ) ^ (-0.1202 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hN0) (by norm_num)
  have hC1 : Cdiv ^ 2 ≤ (Cdiv + 1) ^ 2 := by
    have := sq_nonneg Cdiv
    nlinarith
  have hC2 : (0 : ℝ) ≤ (N : ℝ) ^ (-0.1202 : ℝ) := Real.rpow_nonneg hNr.le _
  have hconst : 6592 * Cdiv ^ 2 ≤ 10000 * (Cdiv + 1) ^ 2 := by nlinarith [hC1, hCdiv0]
  calc 4 * ((6 + 2 * Real.log (F : ℝ)) * (k.divisors.card : ℝ) ^ 2 / (F : ℝ))
      ≤ 6592 * Cdiv ^ 2 * (N : ℝ) ^ (-0.120265 : ℝ) := hfinal2
    _ ≤ 6592 * Cdiv ^ 2 * (N : ℝ) ^ (-0.1202 : ℝ) := by
        exact mul_le_mul_of_nonneg_left hexp_le (by positivity)
    _ ≤ 10000 * (Cdiv + 1) ^ 2 * (N : ℝ) ^ (-0.1202 : ℝ) := by
        exact mul_le_mul_of_nonneg_right hconst hC2

private theorem d3_error_eventually_f8q3 :
    ∀ᶠ N : ℕ in Filter.atTop, ∀ k : ℕ,
      ‖∑ q ∈ Finset.Icc 1 ⌊PP N⌋₊,
        ((LeanLab.HeathBrown1985.gm k q : ℝ) : ℂ) *
          ((∫ z in (-1 / (q * Lu2010Orth.QQ N))..(1 / (q * Lu2010Orth.QQ N)),
              ∫ t in aa N..bb N,
                (∑ n ∈ Finset.Ioc ⌊t * dd N⌋₊ ⌊t * dd N + dd N⌋₊, Lu2010Orth.ee (n * z)) *
                (∑ m ∈ Finset.Ioc ⌊(N : ℝ) - t * dd N - dd N⌋₊ ⌊(N : ℝ) - t * dd N⌋₊,
                  Lu2010Orth.ee (m * z)) *
                Lu2010Orth.ee (-(k : ℝ) * z)) -
            (∫ t in aa N..bb N,
              (((Finset.Ioc ⌊t * dd N⌋₊ ⌊t * dd N + dd N⌋₊ ×ˢ
                Finset.Ioc ⌊(N : ℝ) - t * dd N - dd N⌋₊ ⌊(N : ℝ) - t * dd N⌋₊).filter
                  (fun p : ℕ × ℕ => p.1 + p.2 = k)).card : ℂ)))‖ ≤
        (N : ℝ) ^ (0.99995 : ℝ) := by
  have hpow := eventually_mul_rpow_le_f8q3 (a := (0.9931 : ℝ)) (b := (0.99995 : ℝ))
    (C := 1) (by norm_num)
  filter_upwards [hpow, Filter.eventually_ge_atTop (3 ^ 10000 : ℕ)] with N hpowN hN k
  have hN0 : 0 < N := lt_of_lt_of_le (by positivity : 0 < 3 ^ 10000) hN
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN0
  have hbound := d3_error_sum_f8q3 (N := N) (k := k) hN
  have hscale := scale_bounds_f8q3 hN
  have hP1 : (1 : ℝ) ≤ PP N := hscale.2.2
  have hFle : (⌊PP N⌋₊ : ℝ) ≤ (N : ℝ) ^ (0.1215 : ℝ) := by
    have h := Nat.floor_le (show 0 ≤ PP N by linarith)
    simpa only [PP, c] using h
  have hba : bb N - aa N = (N : ℝ) ^ (0.0001 : ℝ) / 3 := length_eq_f8q3 hN0
  have hQ : Lu2010Orth.QQ N = (N : ℝ) ^ (3 / 4 : ℝ) := rfl
  have hprod : (bb N - aa N) * Lu2010Orth.QQ N * (⌊PP N⌋₊ : ℝ) ^ 2 / 2 ≤
      (N : ℝ) ^ (0.9931 : ℝ) := by
    rw [hba, hQ]
    have hF2 : (⌊PP N⌋₊ : ℝ) ^ 2 ≤ ((N : ℝ) ^ (0.1215 : ℝ)) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hFle 2
    have hF2eq : ((N : ℝ) ^ (0.1215 : ℝ)) ^ 2 = (N : ℝ) ^ (0.243 : ℝ) := by
      have hsq : ((N : ℝ) ^ (0.1215 : ℝ)) ^ 2 =
          ((N : ℝ) ^ (0.1215 : ℝ)) ^ (2 : ℕ) := by rw [pow_two]
      rw [hsq, ← Real.rpow_natCast ((N : ℝ) ^ (0.1215 : ℝ)) 2, ← Real.rpow_mul hNr.le]
      norm_num
    have hpos1 : (0 : ℝ) ≤ (N : ℝ) ^ (0.0001 : ℝ) / 3 := by positivity
    have hpos2 : (0 : ℝ) ≤ (N : ℝ) ^ (3 / 4 : ℝ) := Real.rpow_nonneg hNr.le _
    calc (N : ℝ) ^ (0.0001 : ℝ) / 3 * (N : ℝ) ^ (3 / 4 : ℝ) *
          (⌊PP N⌋₊ : ℝ) ^ 2 / 2
        ≤ (N : ℝ) ^ (0.0001 : ℝ) / 3 * (N : ℝ) ^ (3 / 4 : ℝ) *
            ((N : ℝ) ^ (0.1215 : ℝ)) ^ 2 / 2 := by gcongr
      _ = (1 / 6) * ((N : ℝ) ^ (0.0001 : ℝ) * (N : ℝ) ^ (3 / 4 : ℝ) *
            (N : ℝ) ^ (0.243 : ℝ)) := by rw [hF2eq]; ring
      _ = (1 / 6) * (N : ℝ) ^ (0.0001 + 3 / 4 + 0.243 : ℝ) := by
          rw [← Real.rpow_add hNr, ← Real.rpow_add hNr]
      _ = (1 / 6) * (N : ℝ) ^ (0.9931 : ℝ) := by norm_num
      _ ≤ (N : ℝ) ^ (0.9931 : ℝ) := by
          have hp : (0 : ℝ) ≤ (N : ℝ) ^ (0.9931 : ℝ) := Real.rpow_nonneg hNr.le _
          nlinarith
  have hpowN' : (N : ℝ) ^ (0.9931 : ℝ) ≤ (N : ℝ) ^ (0.99995 : ℝ) := by simpa using hpowN
  exact hbound.trans (hprod.trans hpowN')

private theorem singular_eq_Sing_f8q3 {k : ℕ} (hk : 1 ≤ k) (he : Even k) :
    LeanLab.HeathBrown1985.singular k = LeanLab.ExceptionalSet.BG2026.Sing k := by
  unfold LeanLab.HeathBrown1985.singular LeanLab.ExceptionalSet.BG2026.Sing
  rw [if_pos he, LeanLab.ExceptionalSet.Lu2010Singular.C0_eq_twinC]
  congr 1
  apply Finset.prod_congr rfl
  intro p hp
  have hpgt : 2 < p := (Finset.mem_filter.mp hp).2
  have hpr : (2 : ℝ) < p := by exact_mod_cast hpgt
  have hne : (p : ℝ) - 2 ≠ 0 := by linarith
  field_simp [hne]
  ring

private theorem majorD3_lower_test_f8q3 :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N → ∀ k ∈ Win N, Even k →
      let S := majorScale N k
      S - C * (N : ℝ) ^ (1 - 0.00005 : ℝ) ≤ (majorD3 N k).re := by
  classical
  obtain ⟨Cdiv, hCdivpos, hCdiv⟩ :=
    LeanLab.HeathBrown1985.card_divisors_le_rpow 100000 (by norm_num)
  let Ct : ℝ := 10000 * (Cdiv + 1) ^ 2
  have hCt0 : 0 < Ct := by dsimp only [Ct]; positivity
  have hEvE1 := Sing_errA_eventually_f8q3 Cdiv hCdivpos hCdiv
  have hEvE3 := d3_error_eventually_f8q3
  have hEvTail := divisor_tail_eventually_f8q3 Cdiv hCdivpos hCdiv
  have hEvTailMainPow := eventually_mul_rpow_le_f8q3
    (a := (0.8798 : ℝ)) (b := (0.99995 : ℝ)) (C := Ct / 3) (by norm_num)
  have hEvTailSmallPow := eventually_mul_rpow_le_f8q3
    (a := (-0.1202 : ℝ)) (b := (0 : ℝ)) (C := Ct) (by norm_num)
  have hEvBig : ∀ᶠ N : ℕ in Filter.atTop, 3 ^ 20000 ≤ N := Filter.eventually_ge_atTop _
  have hEv : ∀ᶠ N : ℕ in Filter.atTop,
      (3 ^ 20000 ≤ N) ∧
      (∀ k ∈ Win N, Even k →
        LeanLab.ExceptionalSet.BG2026.Sing k * ((bb N - aa N) * (2 * (rad N : ℝ) + 2)) ≤
          (N : ℝ) ^ (0.99995 : ℝ)) ∧
      (∀ k ∈ Win N, Even k →
        4 * ((6 + 2 * Real.log (⌊PP N⌋₊ : ℝ)) * (k.divisors.card : ℝ) ^ 2 /
          (⌊PP N⌋₊ : ℝ)) ≤ 1) ∧
      (∀ k ∈ Win N, Even k →
        4 * ((6 + 2 * Real.log (⌊PP N⌋₊ : ℝ)) * (k.divisors.card : ℝ) ^ 2 /
          (⌊PP N⌋₊ : ℝ)) * ((N : ℝ) / 3) ≤ (N : ℝ) ^ (0.99995 : ℝ)) ∧
      (∀ k : ℕ,
        ‖∑ q ∈ Finset.Icc 1 ⌊PP N⌋₊,
          ((LeanLab.HeathBrown1985.gm k q : ℝ) : ℂ) *
            ((∫ z in (-1 / (q * Lu2010Orth.QQ N))..(1 / (q * Lu2010Orth.QQ N)),
                ∫ t in aa N..bb N,
                  (∑ n ∈ Finset.Ioc ⌊t * dd N⌋₊ ⌊t * dd N + dd N⌋₊, Lu2010Orth.ee (n * z)) *
                  (∑ m ∈ Finset.Ioc ⌊(N : ℝ) - t * dd N - dd N⌋₊ ⌊(N : ℝ) - t * dd N⌋₊,
                    Lu2010Orth.ee (m * z)) *
                  Lu2010Orth.ee (-(k : ℝ) * z)) -
              (∫ t in aa N..bb N,
                (((Finset.Ioc ⌊t * dd N⌋₊ ⌊t * dd N + dd N⌋₊ ×ˢ
                  Finset.Ioc ⌊(N : ℝ) - t * dd N - dd N⌋₊ ⌊(N : ℝ) - t * dd N⌋₊).filter
                    (fun p : ℕ × ℕ => p.1 + p.2 = k)).card : ℂ)))‖ ≤
          (N : ℝ) ^ (0.99995 : ℝ)) := by
    filter_upwards [hEvBig, hEvE1, hEvTail, hEvTailMainPow, hEvTailSmallPow, hEvE3]
      with N hNbig20 hE1 hTail hTMP hTSP hE3
    have hNbig10 : 3 ^ 10000 ≤ N := by
      have hpow : (3 : ℕ) ^ 10000 ≤ 3 ^ 20000 :=
        Nat.pow_le_pow_right (by norm_num) (by norm_num)
      exact le_trans hpow hNbig20
    have hN0 : 0 < N := lt_of_lt_of_le (by positivity : 0 < 3 ^ 10000) hNbig10
    have hNr : (0 : ℝ) < N := by exact_mod_cast hN0
    have hradN := rad_le_N_f8q3 hNbig10
    have hddle := dd_le_third_f8q3 hNbig10
    have hddltN : dd N < (N : ℝ) := by nlinarith
    have hradlt : (rad N : ℝ) < (N : ℝ) := by
      have h := rad_le_div_three_f8q3 hNbig10
      nlinarith
    have hradltNat : rad N < N := by exact_mod_cast hradlt
    refine ⟨hNbig20, hE1, ?_, ?_, hE3⟩
    · intro k hwin hEven
      have hwin' : N - rad N ≤ k ∧ k ≤ N + rad N := by
        simpa [Win] using Finset.mem_Icc.mp hwin
      have hk1 : 1 ≤ k := by omega
      have hk2N : k ≤ 2 * N := by
        have hradle : rad N ≤ N := by omega
        omega
      have hraw := hTail k hk1 hk2N
      exact hraw.trans (by simpa only [Real.rpow_zero, Ct] using hTSP)
    · intro k hwin hEven
      have hwin' : N - rad N ≤ k ∧ k ≤ N + rad N := by
        simpa [Win] using Finset.mem_Icc.mp hwin
      have hk1 : 1 ≤ k := by omega
      have hk2N : k ≤ 2 * N := by
        have hradle : rad N ≤ N := by omega
        omega
      have hraw := hTail k hk1 hk2N
      have hraw' : 4 * ((6 + 2 * Real.log (⌊PP N⌋₊ : ℝ)) * (k.divisors.card : ℝ) ^ 2 /
          (⌊PP N⌋₊ : ℝ)) ≤ Ct * (N : ℝ) ^ (-0.1202 : ℝ) := by
        simpa only [Ct] using hraw
      have h1 : 4 * ((6 + 2 * Real.log (⌊PP N⌋₊ : ℝ)) * (k.divisors.card : ℝ) ^ 2 /
          (⌊PP N⌋₊ : ℝ)) * ((N : ℝ) / 3) ≤
          (Ct * (N : ℝ) ^ (-0.1202 : ℝ)) * ((N : ℝ) / 3) := by
        exact mul_le_mul_of_nonneg_right hraw' (by positivity)
      have hpow : (N : ℝ) ^ (-0.1202 : ℝ) * (N : ℝ) = (N : ℝ) ^ (0.8798 : ℝ) := by
        calc (N : ℝ) ^ (-0.1202 : ℝ) * (N : ℝ)
            = (N : ℝ) ^ (-0.1202 : ℝ) * (N : ℝ) ^ (1 : ℝ) := by rw [Real.rpow_one]
          _ = (N : ℝ) ^ (-0.1202 + 1 : ℝ) := by rw [← Real.rpow_add hNr]
          _ = (N : ℝ) ^ (0.8798 : ℝ) := by norm_num
      have h2 : (Ct * (N : ℝ) ^ (-0.1202 : ℝ)) * ((N : ℝ) / 3) =
          (Ct / 3) * (N : ℝ) ^ (0.8798 : ℝ) := by
        calc (Ct * (N : ℝ) ^ (-0.1202 : ℝ)) * ((N : ℝ) / 3)
            = (Ct / 3) * ((N : ℝ) ^ (-0.1202 : ℝ) * (N : ℝ)) := by ring
          _ = (Ct / 3) * (N : ℝ) ^ (0.8798 : ℝ) := by rw [hpow]
      exact (h1.trans (le_of_eq h2)).trans hTMP
  obtain ⟨N0, hN0⟩ := Filter.eventually_atTop.mp hEv
  refine ⟨10, by norm_num, N0, fun N hN k hwin hEven => ?_⟩
  obtain ⟨hNbig20, hE1, hTailOne, hTailMain, hE3⟩ := hN0 N hN
  have hNbig10 : 3 ^ 10000 ≤ N := by
    have hpow : (3 : ℕ) ^ 10000 ≤ 3 ^ 20000 :=
      Nat.pow_le_pow_right (by norm_num) (by norm_num)
    exact le_trans hpow hNbig20
  have hN0pos : 0 < N := lt_of_lt_of_le (by positivity : 0 < 3 ^ 10000) hNbig10
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN0pos
  have hscale := scale_bounds_f8q3 hNbig10
  have hP1 : (1 : ℝ) ≤ PP N := hscale.2.2
  let F : ℕ := ⌊PP N⌋₊
  have hF1 : 1 ≤ F := by
    apply Nat.le_floor
    simpa using hP1
  have hF1r : (1 : ℝ) ≤ (F : ℝ) := by exact_mod_cast hF1
  have hFpos : 0 < (F : ℝ) := by linarith
  have hradN := rad_le_N_f8q3 hNbig10
  have hddle := dd_le_third_f8q3 hNbig10
  have hddltN : dd N < (N : ℝ) := by nlinarith
  have hradlt : (rad N : ℝ) < (N : ℝ) := by
    have h := rad_le_div_three_f8q3 hNbig10
    nlinarith
  have hradltNat : rad N < N := by exact_mod_cast hradlt
  have hwin' : N - rad N ≤ k ∧ k ≤ N + rad N := by
    simpa [Win] using Finset.mem_Icc.mp hwin
  have hk1 : 1 ≤ k := by omega
  have hk2N : k ≤ 2 * N := by
    have hradle : rad N ≤ N := by omega
    omega
  have hAkR_lower := integrated_pair_count_lower_f8q3 (N := N) (k := k) hNbig10 hwin
  have herrA_le := errA_le_f8q3 hNbig10 (k := k) hwin
  have hNpow11 : (6 : ℝ) ≤ (N : ℝ) ^ (0.00011 : ℝ) := by
    have hbase : ((3 : ℝ) ^ (20000 : ℕ)) ≤ (N : ℝ) := by exact_mod_cast hNbig20
    have hp := Real.rpow_le_rpow (by positivity : (0 : ℝ) ≤ (3 : ℝ) ^ (20000 : ℕ)) hbase
      (by norm_num : (0 : ℝ) ≤ 0.00011)
    have heq : ((3 : ℝ) ^ (20000 : ℕ)) ^ (0.00011 : ℝ) = 3 ^ (2.2 : ℝ) := by
      rw [← Real.rpow_natCast (3 : ℝ) 20000, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3)]
      norm_num
    have h6 : (6 : ℝ) ≤ 3 ^ (2.2 : ℝ) := by
      have h1 : (6 : ℝ) ≤ (3 : ℝ) ^ (2 : ℝ) := by
        rw [show (2 : ℝ) = (2 : ℕ) by norm_num, Real.rpow_natCast]; norm_num
      exact h1.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num))
    have h1 : ((3 : ℝ) ^ (20000 : ℕ)) ^ (0.00011 : ℝ) ≤ (N : ℝ) ^ (0.00011 : ℝ) := hp
    rw [heq] at h1
    exact h6.trans h1
  have herrA_le_third : (bb N - aa N) * (2 * (rad N : ℝ) + 2) ≤ (N : ℝ) / 3 := by
    have hNP : (N : ℝ) ^ (0.00011 : ℝ) * (N : ℝ) ^ (0.99989 : ℝ) = (N : ℝ) := by
      rw [← Real.rpow_add hNr]; norm_num
    have hcoef : (2 : ℝ) ≤ (N : ℝ) ^ (0.00011 : ℝ) / 3 := by linarith
    calc (bb N - aa N) * (2 * (rad N : ℝ) + 2) ≤ 2 * (N : ℝ) ^ (0.99989 : ℝ) := herrA_le
      _ ≤ ((N : ℝ) ^ (0.00011 : ℝ) / 3) * (N : ℝ) ^ (0.99989 : ℝ) := by
          exact mul_le_mul_of_nonneg_right hcoef
            (Real.rpow_nonneg hNr.le 0.99989)
      _ = (N : ℝ) / 3 := by
          have h1 : (N : ℝ) ^ (0.00011 : ℝ) * (N : ℝ) ^ (0.99989 : ℝ) = (N : ℝ) := hNP
          rw [div_mul_eq_mul_div, h1]
  have hAkR_nonneg : 0 ≤ ∫ t in aa N..bb N,
      (((Finset.Ioc ⌊t * dd N⌋₊ ⌊t * dd N + dd N⌋₊ ×ˢ
        Finset.Ioc ⌊(N : ℝ) - t * dd N - dd N⌋₊ ⌊(N : ℝ) - t * dd N⌋₊).filter
          (fun p : ℕ × ℕ => p.1 + p.2 = k)).card : ℝ) := by linarith
  -- define the key pieces
  let AkR : ℝ := ∫ t in aa N..bb N,
    (((Finset.Ioc ⌊t * dd N⌋₊ ⌊t * dd N + dd N⌋₊ ×ˢ
      Finset.Ioc ⌊(N : ℝ) - t * dd N - dd N⌋₊ ⌊(N : ℝ) - t * dd N⌋₊).filter
        (fun p : ℕ × ℕ => p.1 + p.2 = k)).card : ℝ)
  let AkC : ℂ := ∫ t in aa N..bb N,
    (((Finset.Ioc ⌊t * dd N⌋₊ ⌊t * dd N + dd N⌋₊ ×ˢ
      Finset.Ioc ⌊(N : ℝ) - t * dd N - dd N⌋₊ ⌊(N : ℝ) - t * dd N⌋₊).filter
        (fun p : ℕ × ℕ => p.1 + p.2 = k)).card : ℂ)
  let Iq : ℕ → ℂ := fun q =>
    ∫ z in (-1 / (q * Lu2010Orth.QQ N))..(1 / (q * Lu2010Orth.QQ N)),
      ∫ t in aa N..bb N,
        (∑ n ∈ Finset.Ioc ⌊t * dd N⌋₊ ⌊t * dd N + dd N⌋₊, Lu2010Orth.ee (n * z)) *
        (∑ m ∈ Finset.Ioc ⌊(N : ℝ) - t * dd N - dd N⌋₊ ⌊(N : ℝ) - t * dd N⌋₊,
          Lu2010Orth.ee (m * z)) *
        Lu2010Orth.ee (-(k : ℝ) * z)
  let Spart : ℝ := ∑ q ∈ Finset.Icc 1 F, LeanLab.HeathBrown1985.gm k q
  let ErrC : ℂ := ∑ q ∈ Finset.Icc 1 F,
    ((LeanLab.HeathBrown1985.gm k q : ℝ) : ℂ) * (Iq q - AkC)
  have hErrBound : ‖ErrC‖ ≤ (N : ℝ) ^ (0.99995 : ℝ) := by
    have hE := hE3 k
    simpa only [ErrC, Iq, AkC, F] using hE
  have hAkC_eq : AkC = (AkR : ℂ) := by
    dsimp only [AkC, AkR]
    simp_rw [← Complex.ofReal_natCast]
    rw [intervalIntegral.integral_ofReal]
  -- main split identity
  have hsplit : majorD3 N k = ((Spart : ℝ) : ℂ) * (AkR : ℂ) + ErrC := by
    rw [show majorD3 N k = ∑ q ∈ Finset.Icc 1 F, ((LeanLab.HeathBrown1985.gm k q : ℝ) : ℂ) * Iq q by
      simpa only [F, Iq] using majorD3_eq_sum_f8q3 (N := N) (k := k)]
    calc ∑ q ∈ Finset.Icc 1 F, ((LeanLab.HeathBrown1985.gm k q : ℝ) : ℂ) * Iq q
        = ∑ q ∈ Finset.Icc 1 F,
            (((LeanLab.HeathBrown1985.gm k q : ℝ) : ℂ) * AkC +
              ((LeanLab.HeathBrown1985.gm k q : ℝ) : ℂ) * (Iq q - AkC)) := by
          apply Finset.sum_congr rfl
          intro q _
          ring
      _ = (∑ q ∈ Finset.Icc 1 F, ((LeanLab.HeathBrown1985.gm k q : ℝ) : ℂ)) * AkC + ErrC := by
          rw [Finset.sum_add_distrib, ← Finset.sum_mul]
      _ = ((Spart : ℝ) : ℂ) * (AkR : ℂ) + ErrC := by
          have hsumcast : (∑ q ∈ Finset.Icc 1 F, ((LeanLab.HeathBrown1985.gm k q : ℝ) : ℂ)) =
              ((Spart : ℝ) : ℂ) := by
            dsimp only [Spart]
            exact (map_sum Complex.ofRealCLM
              (fun q => LeanLab.HeathBrown1985.gm k q) (Finset.Icc 1 F)).symm
          rw [hsumcast, ← hAkC_eq]
  have hre_major : (majorD3 N k).re = Spart * AkR + ErrC.re := by
    rw [hsplit]
    simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
    ring
  have hErrRe : -((N : ℝ) ^ (0.99995 : ℝ)) ≤ ErrC.re := by
    have h1 := (neg_le_abs ErrC.re).trans (Complex.abs_re_le_norm ErrC)
    linarith
  let tail : ℝ := 4 * ((6 + 2 * Real.log (F : ℝ)) * (k.divisors.card : ℝ) ^ 2 / (F : ℝ))
  have hTailOne' : tail ≤ 1 := by
    dsimp only [tail]
    simpa only [F] using hTailOne k hwin hEven
  have hTailNonneg : 0 ≤ tail := by
    dsimp only [tail]
    have hlogF : 0 ≤ Real.log (F : ℝ) := Real.log_nonneg hF1r
    have hnum : 0 ≤ (6 + 2 * Real.log (F : ℝ)) * (k.divisors.card : ℝ) ^ 2 := by positivity
    have hdiv : 0 ≤ (6 + 2 * Real.log (F : ℝ)) * (k.divisors.card : ℝ) ^ 2 / (F : ℝ) :=
      div_nonneg hnum hFpos.le
    positivity
  have hTailMain' : tail * ((N : ℝ) / 3) ≤ (N : ℝ) ^ (0.99995 : ℝ) := by
    dsimp only [tail]
    simpa only [F] using hTailMain k hwin hEven
  have hSpart_ge : LeanLab.ExceptionalSet.BG2026.Sing k - tail ≤ Spart := by
    have htailabs := LeanLab.HeathBrown1985.abs_singular_sub_le k F hk1 hF1
    have hSingEq := singular_eq_Sing_f8q3 hk1 hEven
    have h1 : |LeanLab.ExceptionalSet.BG2026.Sing k - Spart| ≤ tail := by
      dsimp only [Spart, tail]
      rw [← hSingEq]
      exact htailabs
    have h2 := (abs_le.mp h1).2
    linarith
  have hSing13 : (13 / 10 : ℝ) ≤ LeanLab.ExceptionalSet.BG2026.Sing k :=
    LeanLab.ExceptionalSet.Lu2010Singular.singular_product_ge_thirteen_tenths k
  have hSpart_nonneg : 0 ≤ Spart := by linarith
  have hcoef_nonneg : 0 ≤ LeanLab.ExceptionalSet.BG2026.Sing k - tail := by linarith
  have hprod1 : (LeanLab.ExceptionalSet.BG2026.Sing k - tail) * ((N : ℝ) / 3 - (bb N - aa N) * (2 * (rad N : ℝ) + 2)) ≤
      Spart * AkR := by
    calc (LeanLab.ExceptionalSet.BG2026.Sing k - tail) * ((N : ℝ) / 3 - (bb N - aa N) * (2 * (rad N : ℝ) + 2))
        ≤ (LeanLab.ExceptionalSet.BG2026.Sing k - tail) * AkR := by
          apply mul_le_mul_of_nonneg_left ?_ hcoef_nonneg
          simpa only [AkR] using hAkR_lower
      _ ≤ Spart * AkR := by
          exact mul_le_mul_of_nonneg_right hSpart_ge hAkR_nonneg
  have herrA_nonneg : 0 ≤ (bb N - aa N) * (2 * (rad N : ℝ) + 2) := by
    have hab := aa_le_bb_f8q3 hN0pos
    have hrad0 : (0 : ℝ) ≤ (rad N : ℝ) := Nat.cast_nonneg _
    exact mul_nonneg (sub_nonneg.mpr hab) (by linarith)
  have hExpEq : (LeanLab.ExceptionalSet.BG2026.Sing k - tail) *
      ((N : ℝ) / 3 - (bb N - aa N) * (2 * (rad N : ℝ) + 2)) =
      majorScale N k - LeanLab.ExceptionalSet.BG2026.Sing k * ((bb N - aa N) * (2 * (rad N : ℝ) + 2)) -
        tail * ((N : ℝ) / 3) + tail * ((bb N - aa N) * (2 * (rad N : ℝ) + 2)) := by
    unfold majorScale
    rw [mul_assoc, bad_mul N hN0pos]
    ring
  have hStep1 : majorScale N k - LeanLab.ExceptionalSet.BG2026.Sing k * ((bb N - aa N) * (2 * (rad N : ℝ) + 2)) -
        tail * ((N : ℝ) / 3) - (N : ℝ) ^ (0.99995 : ℝ) ≤ (majorD3 N k).re := by
    have hp1 := hE1 k hwin hEven
    have hp2 := hTailMain'
    have hp3 := hErrBound
    have hprod_exp : (LeanLab.ExceptionalSet.BG2026.Sing k - tail) *
        ((N : ℝ) / 3 - (bb N - aa N) * (2 * (rad N : ℝ) + 2)) =
        majorScale N k - LeanLab.ExceptionalSet.BG2026.Sing k * ((bb N - aa N) * (2 * (rad N : ℝ) + 2)) -
          tail * ((N : ℝ) / 3) + tail * ((bb N - aa N) * (2 * (rad N : ℝ) + 2)) := hExpEq
    have htailerr_nonneg : 0 ≤ tail * ((bb N - aa N) * (2 * (rad N : ℝ) + 2)) :=
      mul_nonneg hTailNonneg herrA_nonneg
    calc majorScale N k - LeanLab.ExceptionalSet.BG2026.Sing k * ((bb N - aa N) * (2 * (rad N : ℝ) + 2)) -
          tail * ((N : ℝ) / 3) - (N : ℝ) ^ (0.99995 : ℝ)
        = (majorScale N k - LeanLab.ExceptionalSet.BG2026.Sing k * ((bb N - aa N) * (2 * (rad N : ℝ) + 2)) -
            tail * ((N : ℝ) / 3) + tail * ((bb N - aa N) * (2 * (rad N : ℝ) + 2))) -
            tail * ((bb N - aa N) * (2 * (rad N : ℝ) + 2)) - (N : ℝ) ^ (0.99995 : ℝ) := by ring
      _ ≤ (majorScale N k - LeanLab.ExceptionalSet.BG2026.Sing k * ((bb N - aa N) * (2 * (rad N : ℝ) + 2)) -
            tail * ((N : ℝ) / 3) + tail * ((bb N - aa N) * (2 * (rad N : ℝ) + 2))) - (N : ℝ) ^ (0.99995 : ℝ) := by
          linarith [htailerr_nonneg]
      _ = (LeanLab.ExceptionalSet.BG2026.Sing k - tail) *
            ((N : ℝ) / 3 - (bb N - aa N) * (2 * (rad N : ℝ) + 2)) - (N : ℝ) ^ (0.99995 : ℝ) := by
          rw [hprod_exp]
      _ ≤ Spart * AkR - (N : ℝ) ^ (0.99995 : ℝ) := by linarith [hprod1]
      _ ≤ Spart * AkR + ErrC.re := by linarith [hErrRe]
      _ = (majorD3 N k).re := by rw [hre_major]
  have hexp : (1 : ℝ) - 0.00005 = 0.99995 := by norm_num
  calc majorScale N k - (10 : ℝ) * (N : ℝ) ^ (1 - 0.00005 : ℝ)
      = majorScale N k - (10 : ℝ) * (N : ℝ) ^ (0.99995 : ℝ) := by rw [hexp]
    _ ≤ majorScale N k - LeanLab.ExceptionalSet.BG2026.Sing k * ((bb N - aa N) * (2 * (rad N : ℝ) + 2)) -
          tail * ((N : ℝ) / 3) - (N : ℝ) ^ (0.99995 : ℝ) := by
        have hp1 := hE1 k hwin hEven
        have hp2 := hTailMain'
        have hp3 := hErrBound
        -- from Step1 already; need show this RHS ≥ target -10N by hp1 hp2 hp3
        have hsum : LeanLab.ExceptionalSet.BG2026.Sing k * ((bb N - aa N) * (2 * (rad N : ℝ) + 2)) +
            tail * ((N : ℝ) / 3) + (N : ℝ) ^ (0.99995 : ℝ) ≤ 3 * (N : ℝ) ^ (0.99995 : ℝ) := by
          linarith [hp1, hp2, hp3]
        have hPnonneg : 0 ≤ (N : ℝ) ^ (0.99995 : ℝ) := Real.rpow_nonneg hNr.le _
        nlinarith [hsum, hPnonneg]
    _ ≤ (majorD3 N k).re := hStep1

/-- LEAF: The main term D3 lower bound.
For large N, the main term D3(k) is at least the major scale minus a small power-saving error.
This uses the singular series lower bound and the explicit integral formula for D3. -/
theorem LEAF_major84_d3_lower_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N → ∀ k ∈ Win N, Even k →
      let S := majorScale N k
      S - C * (N : ℝ) ^ (1 - 0.00005 : ℝ) ≤ (majorD3 N k).re := by
  exact majorD3_lower_test_f8q3

/-- LEAF: The remainder term D5 upper bound.
For large N, the norm of D5(k) is bounded by a logarithmic factor times the totient ratio.
This follows from Lu's display 83 and the totient bound. -/
theorem LEAF_major84_d5_upper_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N → ∀ k ∈ Win N, Even k →
      ‖majorD5 N k‖ ≤ C * ((k : ℝ) / (k.totient : ℝ)) * N * (Real.log N) ^ (-(1 / 2) : ℝ) := by sorry

/-- LEAF: The double zero term D4 upper bound, case 1.
For large N, ‖D4(k)‖ < S * (0.998 + E) + R where E = C * (log log N)^(-1/2) and R = ‖D6‖.
This uses the zero density estimates and the non-exceptional zero assumption. -/
theorem LEAF_major84_d4_bound_case1 :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N → ¬ SmallExc N → ∀ k ∈ Win N, Even k →
      let S := majorScale N k
      let E := C * (Real.log (Real.log N)) ^ (-(1 / 2) : ℝ)
      let R := ‖Lu2010Eq63.printed63 N (luFamily (max 1 (0 : ℝ)) N) (max 1 (0 : ℝ)) k‖
      ‖majorD4 N k‖ < S * (0.998 + E) + R := by sorry

/-- LEAF: The double zero term D4 upper bound, case 2.
For large N, ‖D4(k)‖ < S * (0.99 + E) + R as an alternative bound. -/
theorem LEAF_major84_d4_bound_case2 :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N → ¬ SmallExc N → ∀ k ∈ Win N, Even k →
      let S := majorScale N k
      let E := C * (Real.log (Real.log N)) ^ (-(1 / 2) : ℝ)
      let R := ‖Lu2010Eq63.printed63 N (luFamily (max 1 (0 : ℝ)) N) (max 1 (0 : ℝ)) k‖
      ‖majorD4 N k‖ < S * (0.99 + E) + R := by sorry

/-- LEAF: The double zero term D4 upper bound, case 3 (intermediate l).
For large N, there exists l with (log log log N)^(-1) < l ≤ 0.001 such that
‖D4(k)‖ < S * (1 - l + E) + R. -/
theorem LEAF_major84_d4_bound_case3 :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N → ¬ SmallExc N → ∀ k ∈ Win N, Even k →
      let S := majorScale N k
      let E := C * (Real.log (Real.log N)) ^ (-(1 / 2) : ℝ)
      let R := ‖Lu2010Eq63.printed63 N (luFamily (max 1 (0 : ℝ)) N) (max 1 (0 : ℝ)) k‖
      ∃ l : ℝ, (Real.log (Real.log (Real.log N)))⁻¹ < l ∧ l ≤ 0.001 ∧
        ‖majorD4 N k‖ < S * (1 - l + E) + R := by sorry

private theorem components_combined_of_inputs_k7q2
    (h3 : ∃ C : ℝ, 0 ≤ C ∧ ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N → ∀ k ∈ Win N, Even k →
      majorScale N k - C * (N : ℝ) ^ (1 - 0.00005 : ℝ) ≤ (majorD3 N k).re)
    (h5 : ∃ C : ℝ, 0 ≤ C ∧ ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N → ∀ k ∈ Win N, Even k →
      ‖majorD5 N k‖ ≤ C * ((k : ℝ) / (k.totient : ℝ)) * N * (Real.log N) ^ (-(1 / 2) : ℝ))
    (h4 : ∃ M0 : ℝ, ∀ M : ℝ, M0 ≤ M → ∃ C : ℝ, 0 ≤ C ∧ ∃ N0 : ℕ,
      ∀ N : ℕ, N0 ≤ N → ¬ SmallExc N → ∀ k ∈ Win N, Even k →
        let S := majorScale N k
        let E := C * (Real.log (Real.log N)) ^ (-(1 / 2) : ℝ)
        let R := ‖Lu2010Eq63.printed63 N (luFamily M N) M k‖
        ‖majorD4 N k‖ < S * (0.998 + E) + R ∨
          ‖majorD4 N k‖ < S * (0.99 + E) + R ∨
            ∃ l : ℝ, (Real.log (Real.log (Real.log N)))⁻¹ < l ∧ l ≤ 0.001 ∧
              ‖majorD4 N k‖ < S * (1 - l + E) + R) :
    ∃ M0 : ℝ, ∀ M : ℝ, M0 ≤ M → ∃ C : ℝ, 0 ≤ C ∧ ∃ N0 : ℕ,
      ∀ N : ℕ, N0 ≤ N → ¬ SmallExc N → ∀ k ∈ Win N, Even k →
        let S := majorScale N k
        let E := C * (Real.log (Real.log N)) ^ (-(1 / 2) : ℝ)
        let R := ‖Lu2010Eq63.printed63 N (luFamily M N) M k‖
        S - C * (N : ℝ) ^ (1 - 0.00005 : ℝ) ≤ (majorD3 N k).re ∧
          ‖majorD5 N k‖ ≤ C * ((k : ℝ) / (k.totient : ℝ)) * N * (Real.log N) ^ (-(1 / 2) : ℝ) ∧
          (‖majorD4 N k‖ < S * (0.998 + E) + R ∨ ‖majorD4 N k‖ < S * (0.99 + E) + R ∨
            ∃ l : ℝ, (Real.log (Real.log (Real.log N)))⁻¹ < l ∧ l ≤ 0.001 ∧
              ‖majorD4 N k‖ < S * (1 - l + E) + R) := by
  obtain ⟨C3, hC3, N3, h3'⟩ := h3
  obtain ⟨C5, hC5, N5, h5'⟩ := h5
  obtain ⟨M4, hM4⟩ := h4
  refine ⟨M4, fun M hM => ?_⟩
  obtain ⟨C4, hC4, N4, h4'⟩ := hM4 M hM
  refine ⟨C3 + C5 + C4, by linarith, max (max (max N3 N5) N4) 3, ?_⟩
  intro N hN hexc k hk hke
  have hN3 : N3 ≤ N := by omega
  have hN5 : N5 ≤ N := by omega
  have hN4 : N4 ≤ N := by omega
  have hD3 := h3' N hN3 k hk hke
  have hD5 := h5' N hN5 k hk hke
  have hD4 := h4' N hN4 hexc k hk hke
  dsimp only at hD3 hD5 hD4
  have hN3r : (3 : ℝ) ≤ N := by exact_mod_cast (show 3 ≤ N by omega)
  have hS : 0 ≤ majorScale N k := by
    unfold majorScale
    rw [mul_assoc, bad_mul N (by omega)]
    exact mul_nonneg (BG2026.Sing_pos k).le (by positivity)
  have hlog1 : 1 ≤ Real.log (N : ℝ) :=
    (Real.le_log_iff_exp_le (by linarith)).mpr (Real.exp_one_lt_three.le.trans hN3r)
  have hL : 0 ≤ (Real.log (Real.log N)) ^ (-(1 / 2) : ℝ) :=
    Real.rpow_nonneg (Real.log_nonneg hlog1) _
  have hC3le : C3 ≤ C3 + C5 + C4 := by linarith
  have hC5le : C5 ≤ C3 + C5 + C4 := by linarith
  have hC4le : C4 ≤ C3 + C5 + C4 := by linarith
  have hpow : 0 ≤ (N : ℝ) ^ (1 - 0.00005 : ℝ) :=
    Real.rpow_nonneg (Nat.cast_nonneg N) _
  have hD3' : majorScale N k - (C3 + C5 + C4) * (N : ℝ) ^ (1 - 0.00005 : ℝ) ≤
      (majorD3 N k).re := by
    have hmul := mul_le_mul_of_nonneg_right hC3le hpow
    linarith
  have hK : 0 ≤ ((k : ℝ) / (k.totient : ℝ)) * N * (Real.log N) ^ (-(1 / 2) : ℝ) := by
    have hratio : 0 ≤ (k : ℝ) / (k.totient : ℝ) :=
      div_nonneg (Nat.cast_nonneg k) (Nat.cast_nonneg _)
    have hlogN : 0 ≤ Real.log (N : ℝ) := by linarith
    exact mul_nonneg (mul_nonneg hratio (Nat.cast_nonneg N)) (Real.rpow_nonneg hlogN _)
  have hD5' : ‖majorD5 N k‖ ≤ (C3 + C5 + C4) * ((k : ℝ) / (k.totient : ℝ)) * N *
      (Real.log N) ^ (-(1 / 2) : ℝ) := by
    refine hD5.trans ?_
    calc C5 * ((k : ℝ) / (k.totient : ℝ)) * N * (Real.log N) ^ (-(1 / 2) : ℝ)
        = C5 * (((k : ℝ) / (k.totient : ℝ)) * N * (Real.log N) ^ (-(1 / 2) : ℝ)) := by ring
      _ ≤ (C3 + C5 + C4) * (((k : ℝ) / (k.totient : ℝ)) * N * (Real.log N) ^ (-(1 / 2) : ℝ)) :=
          mul_le_mul_of_nonneg_right hC5le hK
      _ = (C3 + C5 + C4) * ((k : ℝ) / (k.totient : ℝ)) * N * (Real.log N) ^ (-(1 / 2) : ℝ) := by ring
  have hD4' : ‖majorD4 N k‖ <
      majorScale N k * (0.998 + (C3 + C5 + C4) * (Real.log (Real.log N)) ^ (-(1 / 2) : ℝ)) +
        ‖Lu2010Eq63.printed63 N (luFamily M N) M k‖ ∨
      ‖majorD4 N k‖ <
      majorScale N k * (0.99 + (C3 + C5 + C4) * (Real.log (Real.log N)) ^ (-(1 / 2) : ℝ)) +
        ‖Lu2010Eq63.printed63 N (luFamily M N) M k‖ ∨
      ∃ l : ℝ, (Real.log (Real.log (Real.log N)))⁻¹ < l ∧ l ≤ 0.001 ∧
        ‖majorD4 N k‖ <
          majorScale N k * (1 - l + (C3 + C5 + C4) * (Real.log (Real.log N)) ^ (-(1 / 2) : ℝ)) +
            ‖Lu2010Eq63.printed63 N (luFamily M N) M k‖ := by
    have hmul : C4 * (Real.log (Real.log N)) ^ (-(1 / 2) : ℝ) ≤
        (C3 + C5 + C4) * (Real.log (Real.log N)) ^ (-(1 / 2) : ℝ) :=
      mul_le_mul_of_nonneg_right hC4le hL
    rcases hD4 with hA | hB | ⟨l, hlτ, hl001, hC⟩
    · refine Or.inl ?_
      have hSterm : majorScale N k * (0.998 + C4 * (Real.log (Real.log N)) ^ (-(1 / 2) : ℝ)) ≤
          majorScale N k * (0.998 + (C3 + C5 + C4) * (Real.log (Real.log N)) ^ (-(1 / 2) : ℝ)) :=
        mul_le_mul_of_nonneg_left (by linarith) hS
      linarith
    · refine Or.inr (Or.inl ?_)
      have hSterm : majorScale N k * (0.99 + C4 * (Real.log (Real.log N)) ^ (-(1 / 2) : ℝ)) ≤
          majorScale N k * (0.99 + (C3 + C5 + C4) * (Real.log (Real.log N)) ^ (-(1 / 2) : ℝ)) :=
        mul_le_mul_of_nonneg_left (by linarith) hS
      linarith
    · refine Or.inr (Or.inr ⟨l, hlτ, hl001, ?_⟩)
      have hSterm : majorScale N k * (1 - l + C4 * (Real.log (Real.log N)) ^ (-(1 / 2) : ℝ)) ≤
          majorScale N k * (1 - l + (C3 + C5 + C4) * (Real.log (Real.log N)) ^ (-(1 / 2) : ℝ)) :=
        mul_le_mul_of_nonneg_left (by linarith) hS
      linarith
  exact ⟨hD3', hD5', hD4'⟩

/-- LEAF: Combined component bounds for the non-exceptional case.
Combines the D3, D4, D5 bounds into the format required by leaf_major84_of_components. -/
theorem LEAF_major84_components_combined :
    ∃ M0 : ℝ, ∀ M : ℝ, M0 ≤ M → ∃ C : ℝ, 0 ≤ C ∧ ∃ N0 : ℕ,
      ∀ N : ℕ, N0 ≤ N → ¬ SmallExc N → ∀ k ∈ Win N, Even k →
        let S := majorScale N k
        let E := C * (Real.log (Real.log N)) ^ (-(1 / 2) : ℝ)
        let R := ‖Lu2010Eq63.printed63 N (luFamily M N) M k‖
        S - C * (N : ℝ) ^ (1 - 0.00005 : ℝ) ≤ (majorD3 N k).re ∧
          ‖majorD5 N k‖ ≤ C * ((k : ℝ) / (k.totient : ℝ)) * N * (Real.log N) ^ (-(1 / 2) : ℝ) ∧
          (‖majorD4 N k‖ < S * (0.998 + E) + R ∨ ‖majorD4 N k‖ < S * (0.99 + E) + R ∨
            ∃ l : ℝ, (Real.log (Real.log (Real.log N)))⁻¹ < l ∧ l ≤ 0.001 ∧
              ‖majorD4 N k‖ < S * (1 - l + E) + R) := by sorry

/-- ASSEMBLY: The main statement leaf_major84_noexc derived from the leaf lemmas.
This is the exact statement from SPLIT_s5_S5_01_luzeros.lean with no placeholders. -/
theorem leaf_major84_noexc_F10158 :
    ∃ M0 : ℝ, ∀ M : ℝ, M0 ≤ M → ∃ Cerr0 : ℝ, ∀ Cerr : ℝ, Cerr0 ≤ Cerr → ∃ N0 : ℕ,
      ∀ N : ℕ, N0 ≤ N → ¬ SmallExc N → ∀ k ∈ Win N, Even k →
        LeanLab.ExceptionalSet.BG2026.Sing k * (bb N - aa N) * dd N *
          ((Real.log (Real.log (Real.log N)))⁻¹ - Cerr * (Real.log (Real.log N)) ^ (-(1 / 2) : ℝ))
          - ‖Lu2010Eq63.printed63 N (luFamily M N) M k‖ < (Lu2010Arcs.D1c N k).re := by
  have h_main : ∃ M0 : ℝ, ∀ M : ℝ, M0 ≤ M → ∃ Cerr0 : ℝ, ∀ Cerr : ℝ, Cerr0 ≤ Cerr → ∃ N0 : ℕ,
      ∀ N : ℕ, N0 ≤ N → ¬ SmallExc N → ∀ k ∈ Win N, Even k →
        majorScale N k *
          ((Real.log (Real.log (Real.log N)))⁻¹ - Cerr * (Real.log (Real.log N)) ^ (-(1 / 2) : ℝ))
          - ‖Lu2010Eq63.printed63 N (luFamily M N) M k‖ < (Lu2010Arcs.D1c N k).re := by
    obtain ⟨M0, hM0⟩ := LEAF_major84_components_combined
    refine ⟨M0, fun M hM => ?_⟩
    obtain ⟨C, hC, N0, hcomponents⟩ := hM0 M hM
    have hL : Tendsto (fun N : ℕ => Real.log (Real.log (Real.log N))) atTop atTop :=
      Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp
        (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop))
    obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp (hL.eventually_ge_atTop 500)
    obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp leaf_major84_d3_normalized
    refine ⟨4 * C + 3 * C / BG2026.C0, fun Cerr hCerr => ⟨max (max N0 N₁) (max N₂ 3), ?_⟩⟩
    intro N hN hexc k hk hke
    obtain ⟨h29, h83, h64⟩ := hcomponents N (by omega) hexc k hk hke
    have hS : 0 ≤ majorScale N k := by
      unfold majorScale
      rw [mul_assoc, bad_mul N (by omega)]
      exact mul_nonneg (BG2026.Sing_pos k).le (by positivity)
    have hτ : (Real.log (Real.log (Real.log N)))⁻¹ ≤ 0.002 := by
      have hx := inv_anti₀ (by norm_num : (0 : ℝ) < 500) (hN₁ N (by omega))
      exact hx.trans_eq (by norm_num)
    have hN3 : (3 : ℝ) ≤ N := by exact_mod_cast (show 3 ≤ N by omega)
    have hlogN : 1 ≤ Real.log (N : ℝ) :=
      (Real.le_log_iff_exp_le (by linarith)).mpr (Real.exp_one_lt_three.le.trans hN3)
    have h29norm := hN₂ N (by omega) k C hC
    have h83norm := leaf_major84_d5_normalized (by omega) hke hC h83
    have h4 := leaf_major84_case_margin hS hτ h64
    have h4re := (neg_le_abs (majorD4 N k).re).trans (Complex.abs_re_le_norm (majorD4 N k))
    have h5re := (neg_le_abs (majorD5 N k).re).trans (Complex.abs_re_le_norm (majorD5 N k))
    have herr := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right hCerr
        (Real.rpow_nonneg (Real.log_nonneg hlogN) (-(1 / 2) : ℝ))) hS
    have h27 : Lu2010Arcs.D1c N k = majorD3 N k + majorD4 N k + majorD5 N k := leaf_major_decomposition N k
    simp only [h27, Complex.add_re] at *
    nlinarith only [h29, h29norm, h83norm, h4, h4re, h5re, herr]
  obtain ⟨M0, hM0⟩ := h_main
  refine ⟨M0, fun M hM => ?_⟩
  obtain ⟨Cerr0, hCerr0⟩ := hM0 M hM
  refine ⟨Cerr0, fun Cerr hCerr => ?_⟩
  obtain ⟨N0, hN0⟩ := hCerr0 Cerr hCerr
  refine ⟨N0, fun N hN hexc k hk hke => ?_⟩
  have h₁ := hN0 N hN hexc k hk hke
  simp only [majorScale] at h₁ ⊢
  <;> simp_all [mul_assoc]
  <;> linarith

end LeanLab.ExceptionalSet.SplitS5LuZeros
