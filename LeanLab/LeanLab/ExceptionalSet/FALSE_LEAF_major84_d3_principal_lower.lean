/-
FALSE certificate for LEAF_major84_d3_principal_lower of
ExceptionalSet/SPLIT_LEAF_major84_d3_lower_bound.

The leaf claims the principal modulus q = 1 part of majorD3 has real part at least
majorScale N k minus C N^(1 - 0.00005), for all large even k in Win N. The principal
part is the single q = 1 integral, whose truncation error is bounded by N^(3/4+0.0001)
and whose pair count is at most N/3 + o(N). On the other hand majorScale contains the
full singular series, which is at least 13/10. Taking N = 2^j and k = N therefore makes
the claimed lower bound exceed the actual principal term by about N/10, contradicting
the statement for large N.

AI wrote this Lean code. Binary Goldbach is open.
-/
import LeanLab.ExceptionalSet.SPLIT_LEAF_major84_d3_lower_bound

namespace LeanLab.ExceptionalSet.SplitS5LuZeros
open LeanLab.ExceptionalSet
open LeanLab.ExceptionalSet.Lu2010Assembly
open LeanLab.ExceptionalSet.Lu2010Formula63
open LeanLab.ExceptionalSet.Lu2010ZeroIntegral
open LeanLab.ExceptionalSet.Lu2010Arcs
open LeanLab.ExceptionalSet.Lu2010Eq63
open Filter MeasureTheory Topology Finset Real

attribute [local instance] Classical.propDecidable

private theorem norm_ee_h8n4q (x : ℝ) : ‖Lu2010Orth.ee x‖ = 1 := by
  unfold Lu2010Orth.ee
  rw [show (2 * (Real.pi : ℂ) * Complex.I * (x : ℂ)) =
    ((2 * Real.pi * x : ℝ) : ℂ) * Complex.I by push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

private theorem ee_int_h8n4q (j : ℤ) : Lu2010Orth.ee (j : ℝ) = 1 := by
  unfold Lu2010Orth.ee
  rw [show (2 * (Real.pi : ℂ) * Complex.I * ((j : ℝ) : ℂ)) =
    (j : ℂ) * (2 * Real.pi * Complex.I) by push_cast; ring]
  exact Complex.exp_int_mul_two_pi_mul_I j

private theorem ee_period_int_h8n4q (j : ℤ) :
    Function.Periodic (fun z : ℝ => Lu2010Orth.ee ((j : ℝ) * z)) 1 := by
  intro z
  have h := Lu2010Orth.ee_add ((j : ℝ) * z) (j : ℝ)
  rw [ee_int_h8n4q, mul_one] at h
  convert h using 1 <;> push_cast <;> ring

private theorem four_abs_le_norm_ee_sub_one_h8n4q {z : ℝ} (hz : |z| ≤ 1 / 2) :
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

private theorem geom_sum_bound_h8n4q (A B : ℕ) (hAB : A ≤ B) (z : ℝ)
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
  have hw1 : ‖w‖ = 1 := by rw [hw]; exact norm_ee_h8n4q z
  have hsub := four_abs_le_norm_ee_sub_one_h8n4q hz1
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

private theorem period_pair_count_h8n4q (A B A' B' k : ℕ) :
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

private theorem pair_pointwise_h8n4q (A B A' B' k : ℕ) (hAB : A ≤ B) (hAB' : A' ≤ B')
    (z : ℝ) (hz0 : 0 < |z|) (hz1 : |z| ≤ 1 / 2) :
    ‖(∑ n ∈ Finset.Ioc A B, Lu2010Orth.ee (n * z)) *
      (∑ m ∈ Finset.Ioc A' B', Lu2010Orth.ee (m * z)) *
        Lu2010Orth.ee (-(k : ℝ) * z)‖ ≤ 1 / 4 * z ^ (-2 : ℤ) := by
  have h1 := geom_sum_bound_h8n4q A B hAB z hz0 hz1
  have h2 := geom_sum_bound_h8n4q A' B' hAB' z hz0 hz1
  rw [norm_mul, norm_mul, norm_ee_h8n4q, mul_one]
  have hb : 1 / 4 * z ^ (-2 : ℤ) = (1 / (2 * |z|)) ^ 2 := by
    rw [zpow_neg, zpow_two, div_pow, mul_pow, sq_abs]
    field_simp
    norm_num
  rw [hb]
  calc
    _ ≤ (1 / (2 * |z|)) * (1 / (2 * |z|)) :=
      mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
    _ = (1 / (2 * |z|)) ^ 2 := by ring

private theorem arc_difference_h8n4q (f : ℝ → ℂ) (hc : Continuous f)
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

private theorem truncation_pair_count_h8n4q (A B A' B' k : ℕ) (hAB : A ≤ B) (hAB' : A' ≤ B')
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
    have h := ee_period_int_h8n4q (n : ℤ) z
    convert h using 1 <;> push_cast <;> ring
  have hp : Function.Periodic f 1 := by
    exact ((hsum _).mul (hsum _)).mul (by
      simpa only [Int.cast_neg, Int.cast_natCast] using ee_period_int_h8n4q (-(k : ℤ)))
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
    simpa only [neg_div] using period_pair_count_h8n4q A B A' B' k
  have h := arc_difference_h8n4q f hc hp (fun z hz0 hz1 =>
    pair_pointwise_h8n4q A B A' B' k hAB hAB' z hz0 hz1) r hr0 hr1
  rw [hfull] at h
  exact h

private theorem plain_sum_eq_range_h8n4q {x y z : ℝ} {K : ℕ} (hx : x ≤ K) (hx0 : 0 ≤ x)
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
      have hlt : y < (0 : ℝ) := by simpa using h.1
      have : (0 : ℝ) < 0 := hy0.trans_lt hlt
      exact lt_irrefl _ this
    exact hn (Finset.mem_Ioc.mpr
      ⟨(Nat.floor_lt' hn0).mpr h.1, Nat.le_floor h.2⟩)

private theorem plain_integrand_eq_h8n4q {N k : ℕ} (hN : 3 ^ 10000 ≤ N) {t z : ℝ}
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
  rw [plain_sum_eq_range_h8n4q h1 hx10 ht0, plain_sum_eq_range_h8n4q h2 hx20 hy20,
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

private theorem aa_le_bb_h8n4q {N : ℕ} (hN : 0 < N) : aa N ≤ bb N := by
  have hddpos : 0 < dd N := Lu2010Lemma1.dd_pos hN
  have hba := bad_mul N hN
  have hnonneg : 0 ≤ bb N - aa N := by
    apply (mul_nonneg_iff_of_pos_right hddpos).mp
    rw [hba]
    positivity
  linarith

private theorem plain_intervalIntegrable_h8n4q {N k : ℕ} (hN : 3 ^ 10000 ≤ N) (z : ℝ) :
    IntervalIntegrable (fun t : ℝ =>
      (∑ n ∈ Finset.Ioc ⌊t * dd N⌋₊ ⌊t * dd N + dd N⌋₊, Lu2010Orth.ee (n * z)) *
        (∑ m ∈ Finset.Ioc ⌊(N : ℝ) - t * dd N - dd N⌋₊ ⌊(N : ℝ) - t * dd N⌋₊,
          Lu2010Orth.ee (m * z)) * Lu2010Orth.ee (-(k : ℝ) * z))
      MeasureTheory.volume (aa N) (bb N) := by
  have hN0 : 0 < N := lt_of_lt_of_le (by positivity : 0 < 3 ^ 10000) hN
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (aa_le_bb_h8n4q hN0)]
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
  exact (plain_integrand_eq_h8n4q hN (Set.Ioc_subset_Icc_self ht)).symm

private theorem plain_integrableOn_prod_h8n4q {N k : ℕ} (hN : 3 ^ 10000 ≤ N) (r : ℝ) :
    IntegrableOn (Function.uncurry (fun z t : ℝ =>
      (∑ n ∈ Finset.Ioc ⌊t * dd N⌋₊ ⌊t * dd N + dd N⌋₊, Lu2010Orth.ee (n * z)) *
        (∑ m ∈ Finset.Ioc ⌊(N : ℝ) - t * dd N - dd N⌋₊ ⌊(N : ℝ) - t * dd N⌋₊,
          Lu2010Orth.ee (m * z)) * Lu2010Orth.ee (-(k : ℝ) * z)))
      (Set.uIoc (-r) r ×ˢ Set.uIoc (aa N) (bb N)) := by
  have hN0 : 0 < N := lt_of_lt_of_le (by positivity : 0 < 3 ^ 10000) hN
  rw [Set.uIoc_of_le (aa_le_bb_h8n4q hN0)]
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
  exact (plain_integrand_eq_h8n4q hN (Set.Ioc_subset_Icc_self hx.2)).symm

private theorem plain_swap_h8n4q {N k : ℕ} (hN : 3 ^ 10000 ≤ N) (r : ℝ) :
    (∫ z in (-r)..r, ∫ t in aa N..bb N,
      (∑ n ∈ Finset.Ioc ⌊t * dd N⌋₊ ⌊t * dd N + dd N⌋₊, Lu2010Orth.ee (n * z)) *
        (∑ m ∈ Finset.Ioc ⌊(N : ℝ) - t * dd N - dd N⌋₊ ⌊(N : ℝ) - t * dd N⌋₊,
          Lu2010Orth.ee (m * z)) * Lu2010Orth.ee (-(k : ℝ) * z)) =
      ∫ t in aa N..bb N, ∫ z in (-r)..r,
        (∑ n ∈ Finset.Ioc ⌊t * dd N⌋₊ ⌊t * dd N + dd N⌋₊, Lu2010Orth.ee (n * z)) *
          (∑ m ∈ Finset.Ioc ⌊(N : ℝ) - t * dd N - dd N⌋₊ ⌊(N : ℝ) - t * dd N⌋₊,
            Lu2010Orth.ee (m * z)) * Lu2010Orth.ee (-(k : ℝ) * z) :=
  intervalIntegral_intervalIntegral_swap (plain_integrableOn_prod_h8n4q hN r)

private theorem pair_card_formula_h8n4q (u u' v v' k : ℕ) :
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

private theorem lattice_lower_h8n4q (N : ℕ) (x D : ℝ) (hx : 0 ≤ x) (hD : 1 ≤ D)
    (hxD : x + D ≤ N) :
    D - 2 ≤ (((Finset.Ioc ⌊x⌋₊ ⌊x + D⌋₊ ×ˢ
      Finset.Ioc ⌊(N : ℝ) - x - D⌋₊ ⌊(N : ℝ) - x⌋₊).filter
        (fun p : ℕ × ℕ => p.1 + p.2 = N)).card : ℝ) := by
  rw [pair_card_formula_h8n4q]
  have hN0 : (0 : ℝ) ≤ N := by positivity
  have hxN : x ≤ N := by linarith
  have hN1 : 1 ≤ N := by exact_mod_cast (show (1 : ℝ) ≤ N by linarith)
  have huU : ⌊x⌋₊ ≤ ⌊x + D⌋₊ := Nat.floor_le_floor (by linarith)
  have hvV : ⌊(N : ℝ) - x - D⌋₊ ≤ ⌊(N : ℝ) - x⌋₊ :=
    Nat.floor_le_floor (by linarith)
  have hvN : ⌊(N : ℝ) - x⌋₊ ≤ N := by
    apply Nat.le_trans (Nat.floor_le_of_le (by linarith : (N : ℝ) - x ≤ N)) le_rfl
  have hvN1 : ⌊(N : ℝ) - x - D⌋₊ ≤ N - 1 := by
    have h : ((⌊(N : ℝ) - x - D⌋₊ : ℕ) : ℝ) ≤ (N : ℝ) - 1 :=
      (Nat.floor_le (by linarith : 0 ≤ (N : ℝ) - x - D)).trans (by linarith)
    exact_mod_cast h
  have hNv : 0 < N - ⌊(N : ℝ) - x - D⌋₊ := by omega
  have hNv_eq : N - ⌊(N : ℝ) - x - D⌋₊ - 1 + 1 =
      N - ⌊(N : ℝ) - x - D⌋₊ := by omega
  have hu : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le hx
  have hu' : x < (⌊x⌋₊ : ℝ) + 1 := by exact_mod_cast Nat.lt_floor_add_one x
  have hU : (⌊x + D⌋₊ : ℝ) ≤ x + D := Nat.floor_le (by linarith)
  have hU' : x + D < (⌊x + D⌋₊ : ℝ) + 1 := by exact_mod_cast Nat.lt_floor_add_one (x + D)
  have hv : (⌊(N : ℝ) - x - D⌋₊ : ℝ) ≤ (N : ℝ) - x - D :=
    Nat.floor_le (by linarith)
  have hv' : (N : ℝ) - x - D < (⌊(N : ℝ) - x - D⌋₊ : ℝ) + 1 := by
    exact_mod_cast Nat.lt_floor_add_one ((N : ℝ) - x - D)
  have hV : (⌊(N : ℝ) - x⌋₊ : ℝ) ≤ (N : ℝ) - x := Nat.floor_le (by linarith)
  have hV' : (N : ℝ) - x < (⌊(N : ℝ) - x⌋₊ : ℝ) + 1 := by
    exact_mod_cast Nat.lt_floor_add_one ((N : ℝ) - x)
  have hVcast : ((N - ⌊(N : ℝ) - x⌋₊ : ℕ) : ℝ) = (N : ℝ) - ⌊(N : ℝ) - x⌋₊ := by
    rw [Nat.cast_sub hvN]
  have hvcast : ((N - ⌊(N : ℝ) - x - D⌋₊ : ℕ) : ℝ) =
      (N : ℝ) - ⌊(N : ℝ) - x - D⌋₊ := by
    rw [Nat.cast_sub (by omega)]
  have hLcases : max (⌊x⌋₊ + 1) (N - ⌊(N : ℝ) - x⌋₊) =
      ⌊x⌋₊ + 1 ∨ max (⌊x⌋₊ + 1) (N - ⌊(N : ℝ) - x⌋₊) = N - ⌊(N : ℝ) - x⌋₊ :=
    max_choice _ _
  have hUcases : min ⌊x + D⌋₊ (N - ⌊(N : ℝ) - x - D⌋₊ - 1) = ⌊x + D⌋₊ ∨
      min ⌊x + D⌋₊ (N - ⌊(N : ℝ) - x - D⌋₊ - 1) = N - ⌊(N : ℝ) - x - D⌋₊ - 1 :=
    min_choice _ _
  rcases hLcases with hL | hL <;> rcases hUcases with hUc | hUc
  · rw [hL, hUc]
    have hcard : ⌊x⌋₊ + 1 ≤ ⌊x + D⌋₊ + 1 := by omega
    rw [Nat.cast_sub hcard]
    push_cast
    linarith
  · rw [hL, hUc, hNv_eq]
    have hreal : ((⌊x⌋₊ + 1 : ℕ) : ℝ) ≤ ((N - ⌊(N : ℝ) - x - D⌋₊ : ℕ) : ℝ) := by
      rw [hvcast]
      push_cast
      linarith
    have hcard : ⌊x⌋₊ + 1 ≤ N - ⌊(N : ℝ) - x - D⌋₊ := by exact_mod_cast hreal
    rw [Nat.cast_sub hcard, hvcast]
    push_cast
    linarith
  · rw [hL, hUc]
    have hreal : (N : ℝ) ≤ (⌊x + D⌋₊ : ℝ) + (⌊(N : ℝ) - x⌋₊ : ℝ) + 1 := by
      push_cast
      linarith
    have hnat : N ≤ ⌊x + D⌋₊ + ⌊(N : ℝ) - x⌋₊ + 1 := by exact_mod_cast hreal
    have hcard : N - ⌊(N : ℝ) - x⌋₊ ≤ ⌊x + D⌋₊ + 1 := by omega
    rw [Nat.cast_sub hcard, hVcast]
    push_cast
    linarith
  · rw [hL, hUc, hNv_eq]
    have hcard : N - ⌊(N : ℝ) - x⌋₊ ≤ N - ⌊(N : ℝ) - x - D⌋₊ := by omega
    rw [Nat.cast_sub hcard, hVcast, hvcast]
    push_cast
    linarith

private theorem t_bounds_h8n4q {N : ℕ} (hN : 3 ^ 10000 ≤ N) {t : ℝ}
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

private theorem length_eq_h8n4q {N : ℕ} (hN : 0 < N) :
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

private theorem lattice_count_integrable_h8n4q (N : ℕ) :
    IntervalIntegrable (fun t : ℝ =>
      (((Finset.Ioc ⌊t * dd N⌋₊ ⌊t * dd N + dd N⌋₊ ×ˢ
        Finset.Ioc ⌊(N : ℝ) - t * dd N - dd N⌋₊ ⌊(N : ℝ) - t * dd N⌋₊).filter
          (fun p : ℕ × ℕ => p.1 + p.2 = N)).card : ℝ))
      MeasureTheory.volume (aa N) (bb N) := by
  have hab : aa N ≤ bb N := by
    rcases Nat.eq_zero_or_pos N with rfl | hN
    · norm_num [aa, bb, dd, Real.zero_rpow]
    · exact aa_le_bb_h8n4q hN
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
  have hfu : Measurable (fun t : ℝ => ⌊t * dd N⌋₊) :=
    Nat.measurable_floor.comp (by fun_prop)
  have hfU : Measurable (fun t : ℝ => ⌊t * dd N + dd N⌋₊) :=
    Nat.measurable_floor.comp (by fun_prop)
  have hfv : Measurable (fun t : ℝ => ⌊(N : ℝ) - t * dd N - dd N⌋₊) :=
    Nat.measurable_floor.comp (by fun_prop)
  have hfV : Measurable (fun t : ℝ => ⌊(N : ℝ) - t * dd N⌋₊) :=
    Nat.measurable_floor.comp (by fun_prop)
  have hfv' : Measurable (fun t : ℝ => N - ⌊(N : ℝ) - t * dd N - dd N⌋₊) :=
    measurable_const.sub hfv
  have hfV' : Measurable (fun t : ℝ => N - ⌊(N : ℝ) - t * dd N⌋₊) :=
    measurable_const.sub hfV
  have hmeas : Measurable (fun t : ℝ =>
      (((Finset.Ioc ⌊t * dd N⌋₊ ⌊t * dd N + dd N⌋₊ ×ˢ
        Finset.Ioc ⌊(N : ℝ) - t * dd N - dd N⌋₊ ⌊(N : ℝ) - t * dd N⌋₊).filter
          (fun p : ℕ × ℕ => p.1 + p.2 = N)).card : ℝ)) := by
    simp_rw [pair_card_formula_h8n4q]
    have hmin : Measurable (fun t : ℝ =>
        min ⌊t * dd N + dd N⌋₊ (N - ⌊(N : ℝ) - t * dd N - dd N⌋₊ - 1)) :=
      hfU.min (hfv'.sub_const 1)
    have hmax : Measurable (fun t : ℝ =>
        max (⌊t * dd N⌋₊ + 1) (N - ⌊(N : ℝ) - t * dd N⌋₊)) :=
      (hfu.add_const 1).max hfV'
    have hsubm : Measurable (fun t : ℝ =>
        min ⌊t * dd N + dd N⌋₊ (N - ⌊(N : ℝ) - t * dd N - dd N⌋₊ - 1) + 1 -
          max (⌊t * dd N⌋₊ + 1) (N - ⌊(N : ℝ) - t * dd N⌋₊)) :=
      (hmin.add_const 1).sub hmax
    exact (MeasurableEmbedding.natCast (α := ℝ)).measurable.comp hsubm
  have hsub (t : ℝ) : ((Finset.Ioc ⌊t * dd N⌋₊ ⌊t * dd N + dd N⌋₊ ×ˢ
      Finset.Ioc ⌊(N : ℝ) - t * dd N - dd N⌋₊ ⌊(N : ℝ) - t * dd N⌋₊).filter
        (fun p : ℕ × ℕ => p.1 + p.2 = N)) ⊆ Finset.range (N + 1) ×ˢ Finset.range (N + 1) := by
    intro p hp
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Ioc, Finset.mem_range] at hp ⊢
    omega
  apply (IntegrableOn.of_bound (s := Set.Icc (aa N) (bb N)) (by simp [Real.volume_Icc])
    hmeas.aestronglyMeasurable (((N + 1) ^ 2 : ℕ) : ℝ) ?_).mono_set Set.Ioc_subset_Icc_self
  filter_upwards with t
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]
  have hc := Finset.card_le_card (hsub t)
  rw [Finset.card_product, Finset.card_range] at hc
  exact_mod_cast (show _ ≤ (N + 1) ^ 2 by simpa [pow_two] using hc)

private theorem plain_truncation_error_h8n4q {N : ℕ} (hN : 3 ^ 10000 ≤ N) (q : ℕ)
    (r : ℝ) (hr0 : 0 < r) (hr1 : r ≤ 1 / 2) :
    ‖(∫ z in (-r)..r, ∫ t in aa N..bb N,
      (∑ n ∈ Finset.Ioc ⌊t * dd N⌋₊ ⌊t * dd N + dd N⌋₊, Lu2010Orth.ee (n * z)) *
        (∑ m ∈ Finset.Ioc ⌊(N : ℝ) - t * dd N - dd N⌋₊ ⌊(N : ℝ) - t * dd N⌋₊,
          Lu2010Orth.ee (m * z)) * Lu2010Orth.ee (-(N : ℝ) * z)) -
      (∫ t in aa N..bb N,
        (((Finset.Ioc ⌊t * dd N⌋₊ ⌊t * dd N + dd N⌋₊ ×ˢ
          Finset.Ioc ⌊(N : ℝ) - t * dd N - dd N⌋₊ ⌊(N : ℝ) - t * dd N⌋₊).filter
            (fun p : ℕ × ℕ => p.1 + p.2 = N)).card : ℂ))‖ ≤
      (bb N - aa N) / (2 * r) := by
  have hN0 : 0 < N := lt_of_lt_of_le (by positivity : 0 < 3 ^ 10000) hN
  rw [plain_swap_h8n4q hN r]
  have hrle : -r ≤ r := by linarith
  have hab : aa N ≤ bb N := aa_le_bb_h8n4q hN0
  have hprod := plain_integrableOn_prod_h8n4q (k := N) hN r
  have hprod' : Integrable (Function.uncurry (fun z t : ℝ =>
      (∑ n ∈ Finset.Ioc ⌊t * dd N⌋₊ ⌊t * dd N + dd N⌋₊, Lu2010Orth.ee (n * z)) *
        (∑ m ∈ Finset.Ioc ⌊(N : ℝ) - t * dd N - dd N⌋₊ ⌊(N : ℝ) - t * dd N⌋₊,
          Lu2010Orth.ee (m * z)) * Lu2010Orth.ee (-(N : ℝ) * z)))
      ((MeasureTheory.volume.restrict (Set.Ioc (-r) r)).prod
        (MeasureTheory.volume.restrict (Set.Ioc (aa N) (bb N)))) := by
    simpa only [IntegrableOn, Set.uIoc_of_le hrle, Set.uIoc_of_le hab,
      Measure.volume_eq_prod, Measure.prod_restrict] using hprod
  have hinner : IntervalIntegrable (fun t : ℝ => ∫ z in (-r)..r,
      (∑ n ∈ Finset.Ioc ⌊t * dd N⌋₊ ⌊t * dd N + dd N⌋₊, Lu2010Orth.ee (n * z)) *
        (∑ m ∈ Finset.Ioc ⌊(N : ℝ) - t * dd N - dd N⌋₊ ⌊(N : ℝ) - t * dd N⌋₊,
          Lu2010Orth.ee (m * z)) * Lu2010Orth.ee (-(N : ℝ) * z))
      MeasureTheory.volume (aa N) (bb N) := by
    rw [intervalIntegrable_iff, Set.uIoc_of_le hab]
    simpa only [intervalIntegral.integral_of_le hrle, IntegrableOn, Function.uncurry] using
      hprod'.integral_prod_right
  have hcount : IntervalIntegrable (fun t : ℝ =>
      (((Finset.Ioc ⌊t * dd N⌋₊ ⌊t * dd N + dd N⌋₊ ×ˢ
        Finset.Ioc ⌊(N : ℝ) - t * dd N - dd N⌋₊ ⌊(N : ℝ) - t * dd N⌋₊).filter
          (fun p : ℕ × ℕ => p.1 + p.2 = N)).card : ℂ)) MeasureTheory.volume (aa N) (bb N) := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
    have hc := lattice_count_integrable_h8n4q N
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab] at hc
    have hc' : Integrable (fun t : ℝ =>
        ((((Finset.Ioc ⌊t * dd N⌋₊ ⌊t * dd N + dd N⌋₊ ×ˢ
          Finset.Ioc ⌊(N : ℝ) - t * dd N - dd N⌋₊ ⌊(N : ℝ) - t * dd N⌋₊).filter
            (fun p : ℕ × ℕ => p.1 + p.2 = N)).card : ℝ) : ℂ))
        (volume.restrict (Set.Ioc (aa N) (bb N))) := hc.ofReal
    simpa only [IntegrableOn, Complex.ofReal_natCast] using hc' 
  have hsub : (∫ t in aa N..bb N,
      (∫ z in (-r)..r,
        (∑ n ∈ Finset.Ioc ⌊t * dd N⌋₊ ⌊t * dd N + dd N⌋₊, Lu2010Orth.ee (n * z)) *
          (∑ m ∈ Finset.Ioc ⌊(N : ℝ) - t * dd N - dd N⌋₊ ⌊(N : ℝ) - t * dd N⌋₊,
            Lu2010Orth.ee (m * z)) * Lu2010Orth.ee (-(N : ℝ) * z)) -
        (((Finset.Ioc ⌊t * dd N⌋₊ ⌊t * dd N + dd N⌋₊ ×ˢ
          Finset.Ioc ⌊(N : ℝ) - t * dd N - dd N⌋₊ ⌊(N : ℝ) - t * dd N⌋₊).filter
            (fun p : ℕ × ℕ => p.1 + p.2 = N)).card : ℂ)) =
      (∫ t in aa N..bb N, ∫ z in (-r)..r,
        (∑ n ∈ Finset.Ioc ⌊t * dd N⌋₊ ⌊t * dd N + dd N⌋₊, Lu2010Orth.ee (n * z)) *
          (∑ m ∈ Finset.Ioc ⌊(N : ℝ) - t * dd N - dd N⌋₊ ⌊(N : ℝ) - t * dd N⌋₊,
            Lu2010Orth.ee (m * z)) * Lu2010Orth.ee (-(N : ℝ) * z)) -
      (∫ t in aa N..bb N,
        (((Finset.Ioc ⌊t * dd N⌋₊ ⌊t * dd N + dd N⌋₊ ×ˢ
          Finset.Ioc ⌊(N : ℝ) - t * dd N - dd N⌋₊ ⌊(N : ℝ) - t * dd N⌋₊).filter
            (fun p : ℕ × ℕ => p.1 + p.2 = N)).card : ℂ)) := by
    exact intervalIntegral.integral_sub hinner hcount
  rw [← hsub]
  have hbound : ‖∫ t in aa N..bb N,
      (∫ z in (-r)..r,
        (∑ n ∈ Finset.Ioc ⌊t * dd N⌋₊ ⌊t * dd N + dd N⌋₊, Lu2010Orth.ee (n * z)) *
          (∑ m ∈ Finset.Ioc ⌊(N : ℝ) - t * dd N - dd N⌋₊ ⌊(N : ℝ) - t * dd N⌋₊,
            Lu2010Orth.ee (m * z)) * Lu2010Orth.ee (-(N : ℝ) * z)) -
        (((Finset.Ioc ⌊t * dd N⌋₊ ⌊t * dd N + dd N⌋₊ ×ˢ
          Finset.Ioc ⌊(N : ℝ) - t * dd N - dd N⌋₊ ⌊(N : ℝ) - t * dd N⌋₊).filter
            (fun p : ℕ × ℕ => p.1 + p.2 = N)).card : ℂ)‖ ≤
      (bb N - aa N) * (1 / (2 * r)) := by
    have habs : |bb N - aa N| = bb N - aa N :=
      abs_of_nonneg (sub_nonneg.mpr hab)
    rw [mul_comm (bb N - aa N) (1 / (2 * r)), ← habs]
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro t ht
    have htc := truncation_pair_count_h8n4q _ _ _ _ N
      (Nat.floor_le_floor (by nlinarith [Lu2010Lemma1.dd_pos hN0] : t * dd N ≤ t * dd N + dd N))
      (Nat.floor_le_floor (by nlinarith [Lu2010Lemma1.dd_pos hN0] :
        (N : ℝ) - t * dd N - dd N ≤ (N : ℝ) - t * dd N)) r hr0 hr1
    have heq : (1 / 2 * r⁻¹ : ℝ) = 1 / (2 * r) := by
      field_simp
    rwa [heq] at htc
  convert hbound using 1 <;> ring



private theorem PP_ge_two_h8n4q {N : ℕ} (hN : 3 ^ 10000 ≤ N) : (2 : ℝ) ≤ PP N := by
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

private theorem QQ_ge_two_h8n4q {N : ℕ} (hN : 3 ^ 10000 ≤ N) : (2 : ℝ) ≤ Lu2010Orth.QQ N := by
  unfold Lu2010Orth.QQ
  have h16nat : (16 : ℕ) ≤ 3 ^ 10000 := by
    calc (16 : ℕ) ≤ 3 ^ 3 := by norm_num
      _ ≤ 3 ^ 10000 := Nat.pow_le_pow_right (by norm_num) (by norm_num)
  have h16 : (16 : ℝ) ≤ (N : ℝ) := by
    exact_mod_cast (le_trans h16nat hN)
  have hp := Real.rpow_le_rpow (by norm_num : (0 : ℝ) ≤ 16) h16
    (by norm_num : (0 : ℝ) ≤ 3 / 4)
  have heq : (16 : ℝ) ^ (3 / 4 : ℝ) = 8 := by
    rw [show (16 : ℝ) = (2 : ℝ) ^ 4 by norm_num, ← Real.rpow_natCast (2 : ℝ) 4,
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  rw [heq] at hp
  linarith

private theorem pair_count_pointwise_upper_h8n4q {N : ℕ} (hN : 3 ^ 10000 ≤ N) {t : ℝ}
    (ht : t ∈ Set.Icc (aa N) (bb N)) :
    (((Finset.Ioc ⌊t * dd N⌋₊ ⌊t * dd N + dd N⌋₊ ×ˢ
      Finset.Ioc ⌊(N : ℝ) - t * dd N - dd N⌋₊ ⌊(N : ℝ) - t * dd N⌋₊).filter
        (fun p : ℕ × ℕ => p.1 + p.2 = N)).card : ℝ) ≤ dd N + 1 := by
  classical
  have hN0 : 0 < N := lt_of_lt_of_le (by positivity : 0 < 3 ^ 10000) hN
  have hddpos : 0 < dd N := Lu2010Lemma1.dd_pos hN0
  let I : Finset ℕ := Finset.Ioc ⌊t * dd N⌋₊ ⌊t * dd N + dd N⌋₊
  let P : Finset (ℕ × ℕ) :=
    (Finset.Ioc ⌊t * dd N⌋₊ ⌊t * dd N + dd N⌋₊ ×ˢ
      Finset.Ioc ⌊(N : ℝ) - t * dd N - dd N⌋₊ ⌊(N : ℝ) - t * dd N⌋₊).filter
        (fun p : ℕ × ℕ => p.1 + p.2 = N)
  have hmap : ∀ p ∈ P, p.1 ∈ I := by
    intro p hp
    exact (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1
  have hinj : Set.InjOn (fun p : ℕ × ℕ => p.1) (↑P : Set (ℕ × ℕ)) := by
    intro p hp q hq hpq
    have hp' : p.1 + p.2 = N := (Finset.mem_filter.mp hp).2
    have hq' : q.1 + q.2 = N := (Finset.mem_filter.mp hq).2
    simp only at hpq
    ext
    · exact hpq
    · omega
  have himage : P.image Prod.fst ⊆ I := by
    intro n hn
    rcases Finset.mem_image.mp hn with ⟨p, hp, rfl⟩
    exact hmap p hp
  have hcard_le : P.card ≤ I.card := by
    calc P.card = (P.image Prod.fst).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ I.card := Finset.card_le_card himage
  have hAB : ⌊t * dd N⌋₊ ≤ ⌊t * dd N + dd N⌋₊ :=
    Nat.floor_le_floor (by linarith)
  have ha0 : 0 ≤ aa N := by unfold aa; positivity
  have ht0 : 0 ≤ t := le_trans ha0 ht.1
  have hx1 : 0 ≤ t * dd N + dd N := by positivity
  have hBle : ((⌊t * dd N + dd N⌋₊ : ℕ) : ℝ) ≤ t * dd N + dd N :=
    Nat.floor_le hx1
  have hAlt : t * dd N < (⌊t * dd N⌋₊ : ℝ) + 1 :=
    Nat.lt_floor_add_one (t * dd N)
  have hreal_le : ((⌊t * dd N + dd N⌋₊ - ⌊t * dd N⌋₊ : ℕ) : ℝ) ≤ dd N + 1 := by
    rw [Nat.cast_sub hAB]
    linarith
  calc (((P.card : ℕ) : ℝ) ≤ (I.card : ℝ)) := by exact_mod_cast hcard_le
    _ = ((⌊t * dd N + dd N⌋₊ - ⌊t * dd N⌋₊ : ℕ) : ℝ) := by
        simp [I]
    _ ≤ dd N + 1 := hreal_le

private theorem integrated_lattice_upper_h8n4q {N : ℕ} (hN : 3 ^ 10000 ≤ N) :
    (∫ t in aa N..bb N,
      (((Finset.Ioc ⌊t * dd N⌋₊ ⌊t * dd N + dd N⌋₊ ×ˢ
        Finset.Ioc ⌊(N : ℝ) - t * dd N - dd N⌋₊ ⌊(N : ℝ) - t * dd N⌋₊).filter
          (fun p : ℕ × ℕ => p.1 + p.2 = N)).card : ℝ)) ≤
      (N : ℝ) / 3 + (bb N - aa N) := by
  have hN0 : 0 < N := lt_of_lt_of_le (by positivity : 0 < 3 ^ 10000) hN
  have hmono := intervalIntegral.integral_mono_on
    (f := fun t : ℝ =>
      (((Finset.Ioc ⌊t * dd N⌋₊ ⌊t * dd N + dd N⌋₊ ×ˢ
        Finset.Ioc ⌊(N : ℝ) - t * dd N - dd N⌋₊ ⌊(N : ℝ) - t * dd N⌋₊).filter
          (fun p : ℕ × ℕ => p.1 + p.2 = N)).card : ℝ))
    (g := fun _ : ℝ => dd N + 1)
    (aa_le_bb_h8n4q hN0)
    (lattice_count_integrable_h8n4q N)
    intervalIntegrable_const
    (fun t ht => pair_count_pointwise_upper_h8n4q hN ht)
  have hid : (bb N - aa N) * (dd N + 1) = (N : ℝ) / 3 + (bb N - aa N) := by
    rw [mul_add, mul_one, bad_mul N hN0]
  simpa only [intervalIntegral.integral_const, smul_eq_mul, hid] using hmono

private theorem principal_part_eq_integral_h8n4q {N k : ℕ} (hPP : 1 ≤ ⌊PP N⌋₊) :
    (∑ q ∈ (Finset.Icc 1 ⌊PP N⌋₊).filter (fun q => q = 1),
      ∑ h ∈ (Finset.range q).filter (fun h => Nat.Coprime h q),
        ∫ z in (-1 / (q * Lu2010Orth.QQ N))..(1 / (q * Lu2010Orth.QQ N)),
          ∫ t in aa N..bb N,
            (ArithmeticFunction.moebius q : ℂ) ^ 2 / (q.totient : ℂ) ^ 2 *
              (∑ n ∈ Finset.Ioc ⌊t * dd N⌋₊ ⌊t * dd N + dd N⌋₊, Lu2010Orth.ee (n * z)) *
              (∑ m ∈ Finset.Ioc ⌊(N : ℝ) - t * dd N - dd N⌋₊ ⌊(N : ℝ) - t * dd N⌋₊,
                Lu2010Orth.ee (m * z)) *
              Lu2010Orth.ee (-(k : ℝ) * ((h : ℝ) / q + z))) =
      (∫ z in (-1 / Lu2010Orth.QQ N)..(1 / Lu2010Orth.QQ N),
        ∫ t in aa N..bb N,
          (∑ n ∈ Finset.Ioc ⌊t * dd N⌋₊ ⌊t * dd N + dd N⌋₊, Lu2010Orth.ee (n * z)) *
            (∑ m ∈ Finset.Ioc ⌊(N : ℝ) - t * dd N - dd N⌋₊ ⌊(N : ℝ) - t * dd N⌋₊,
              Lu2010Orth.ee (m * z)) *
            Lu2010Orth.ee (-(k : ℝ) * z)) := by
  classical
  have hfilter : (Finset.Icc 1 ⌊PP N⌋₊).filter (fun q => q = 1) = {1} := by
    ext q
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨h1, _⟩, rfl⟩
      rfl
    · rintro rfl
      exact ⟨⟨le_rfl, hPP⟩, rfl⟩
  have hrange : (Finset.range 1).filter (fun h => Nat.Coprime h 1) = {0} := by
    ext h
    simp
  rw [hfilter, Finset.sum_singleton, hrange, Finset.sum_singleton]
  simp only [Nat.cast_one, one_mul]
  apply intervalIntegral.integral_congr
  intro z _
  apply intervalIntegral.integral_congr
  intro t _
  have hmu : (ArithmeticFunction.moebius 1 : ℂ) ^ 2 / (Nat.totient 1 : ℂ) ^ 2 = 1 := by
    rw [ArithmeticFunction.moebius_apply_one]
    simp
  have h0 : (((0 : ℕ) : ℝ) / (1 : ℝ)) = 0 := by norm_num
  simp only [hmu, one_mul, h0, zero_add]


private theorem principal_false_h8n4q :
    ¬ ∃ C : ℝ, 0 ≤ C ∧ ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N → ∀ k ∈ Win N, Even k →
      let S := majorScale N k
      S - C * (N : ℝ) ^ (1 - 0.00005 : ℝ) ≤
        (∑ q ∈ (Finset.Icc 1 ⌊PP N⌋₊).filter (fun q => q = 1),
          ∑ h ∈ (Finset.range q).filter (fun h => Nat.Coprime h q),
            ∫ z in (-1 / (q * Lu2010Orth.QQ N))..(1 / (q * Lu2010Orth.QQ N)),
              ∫ t in aa N..bb N,
                (ArithmeticFunction.moebius q : ℂ) ^ 2 / (q.totient : ℂ) ^ 2 *
                  (∑ n ∈ Finset.Ioc ⌊t * dd N⌋₊ ⌊t * dd N + dd N⌋₊, Lu2010Orth.ee (n * z)) *
                  (∑ m ∈ Finset.Ioc ⌊(N : ℝ) - t * dd N - dd N⌋₊ ⌊(N : ℝ) - t * dd N⌋₊,
                    Lu2010Orth.ee (m * z)) *
                  Lu2010Orth.ee (-(k : ℝ) * ((h : ℝ) / q + z))).re := by
  classical
  rintro ⟨C, hC, N0, hbound⟩
  have hNtop : Filter.Tendsto (fun j : ℕ => ((2 ^ j : ℕ) : ℝ)) Filter.atTop Filter.atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_pow_atTop_atTop_of_one_lt (by norm_num))
  obtain ⟨x1, hx1, hCpow⟩ := LeanLab.ExceptionalSet.BG2026.eventually_le_rpow
    (a := 0.99995) (b := 1) (K := 40 * (C + 2)) (by norm_num) (by positivity)
  suffices h : ∀ᶠ j : ℕ in Filter.atTop, False by
    obtain ⟨j, hj⟩ := h.exists
    exact hj
  filter_upwards [hNtop.eventually_ge_atTop (3 ^ 10000), hNtop.eventually_ge_atTop (N0 : ℝ),
    hNtop.eventually_ge_atTop x1] with j hNbig hN0R hN1R
  set N : ℕ := 2 ^ j with hNdef
  have hN0 : 0 < N := by positivity
  have hNbig' : 3 ^ 10000 ≤ N := by exact_mod_cast hNbig
  have hr : (0 : ℝ) < N := by exact_mod_cast hN0
  have hNgeN0 : N0 ≤ N := by exact_mod_cast hN0R
  have hN1 : 1 ≤ N := hN0
  have hEven : Even N := by
    have h2le3 : 2 ≤ 3 ^ 10000 := by
      calc 2 ≤ 3 ^ 1 := by norm_num
        _ ≤ 3 ^ 10000 := Nat.pow_le_pow_right (by norm_num) (by norm_num)
    have hjne : j ≠ 0 := by
      intro hj
      have hN1eq : N = 1 := by rw [hNdef, hj]; rfl
      omega
    rw [hNdef]
    exact (Nat.even_pow' hjne).2 even_two
  have hWin : N ∈ Win N := by simp [Win]
  have hPP : 1 ≤ ⌊PP N⌋₊ := by
    apply Nat.le_floor
    exact_mod_cast (show (1 : ℝ) ≤ PP N by
      have := PP_ge_two_h8n4q hNbig'; linarith)
  have hQ2 : (2 : ℝ) ≤ Lu2010Orth.QQ N := QQ_ge_two_h8n4q hNbig'
  have hQpos : 0 < Lu2010Orth.QQ N := by linarith
  let r : ℝ := 1 / Lu2010Orth.QQ N
  have hr0 : 0 < r := by dsimp [r]; positivity
  have hr1 : r ≤ 1 / 2 := by
    dsimp [r]
    exact one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 2) hQ2
  have htr := plain_truncation_error_h8n4q hNbig' 1 r hr0 hr1
  let pairC : ℂ := ∫ t in aa N..bb N,
    (((Finset.Ioc ⌊t * dd N⌋₊ ⌊t * dd N + dd N⌋₊ ×ˢ
      Finset.Ioc ⌊(N : ℝ) - t * dd N - dd N⌋₊ ⌊(N : ℝ) - t * dd N⌋₊).filter
        (fun p : ℕ × ℕ => p.1 + p.2 = N)).card : ℂ)
  let Iq : ℂ := ∫ z in (-1 : ℝ) / Lu2010Orth.QQ N..(1 : ℝ) / Lu2010Orth.QQ N,
    ∫ t in aa N..bb N,
      (∑ n ∈ Finset.Ioc ⌊t * dd N⌋₊ ⌊t * dd N + dd N⌋₊, Lu2010Orth.ee (n * z)) *
        (∑ m ∈ Finset.Ioc ⌊(N : ℝ) - t * dd N - dd N⌋₊ ⌊(N : ℝ) - t * dd N⌋₊,
          Lu2010Orth.ee (m * z)) *
        Lu2010Orth.ee (-(N : ℝ) * z)
  have hneg : -r = (-1 : ℝ) / Lu2010Orth.QQ N := by
    dsimp [r]; rw [neg_div]
  have hrhs : (bb N - aa N) / (2 * r) = (bb N - aa N) * Lu2010Orth.QQ N / 2 := by
    dsimp [r]
    field_simp
  have htrIq : ‖Iq - pairC‖ ≤ (bb N - aa N) * Lu2010Orth.QQ N / 2 := by
    have htr' := htr
    rw [hneg, hrhs] at htr'
    have hrdef : r = (1 : ℝ) / Lu2010Orth.QQ N := rfl
    rw [hrdef] at htr'
    dsimp [Iq, pairC]
    exact htr'
  have hpair_norm : ‖pairC‖ ≤ (N : ℝ) / 3 + (bb N - aa N) := by
    dsimp [pairC]
    have hN0 : 0 < N := by exact_mod_cast hr
    have hab : aa N ≤ bb N := aa_le_bb_h8n4q hN0
    have h1 := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := aa N) (b := bb N) (C := dd N + 1)
      (f := fun t : ℝ =>
        (((Finset.Ioc ⌊t * dd N⌋₊ ⌊t * dd N + dd N⌋₊ ×ˢ
          Finset.Ioc ⌊(N : ℝ) - t * dd N - dd N⌋₊ ⌊(N : ℝ) - t * dd N⌋₊).filter
            (fun p : ℕ × ℕ => p.1 + p.2 = N)).card : ℂ))
      (fun t ht => by
        rw [Set.uIoc_of_le hab] at ht
        rw [Complex.norm_natCast]
        exact pair_count_pointwise_upper_h8n4q hNbig' (Set.Ioc_subset_Icc_self ht))
    rw [abs_of_nonneg (sub_nonneg.mpr hab)] at h1
    have hid : (dd N + 1) * (bb N - aa N) = (N : ℝ) / 3 + (bb N - aa N) := by
      calc (dd N + 1) * (bb N - aa N) = dd N * (bb N - aa N) + (bb N - aa N) := by ring
        _ = (bb N - aa N) * dd N + (bb N - aa N) := by rw [mul_comm]
        _ = (N : ℝ) / 3 + (bb N - aa N) := by rw [bad_mul N hN0]
    exact h1.trans_eq hid
  have hIq_upper : ‖Iq‖ ≤ (N : ℝ) / 3 + 2 * (N : ℝ) ^ (0.99995 : ℝ) := by
    have h1 : ‖Iq‖ ≤ ‖Iq - pairC‖ + ‖pairC‖ := by
      have h := norm_add_le (Iq - pairC) pairC
      simpa using h
    have hsum := add_le_add htrIq hpair_norm
    have hba_le : bb N - aa N ≤ (N : ℝ) ^ (0.99995 : ℝ) := by
      rw [length_eq_h8n4q (lt_of_lt_of_le (by positivity : 0 < 3 ^ 10000) hNbig')]
      have hN0 : 0 < N := lt_of_lt_of_le (by positivity : 0 < 3 ^ 10000) hNbig'
      have hrN : (0 : ℝ) < N := by exact_mod_cast hN0
      have hle : (N : ℝ) ^ (0.0001 : ℝ) ≤ (N : ℝ) ^ (0.99995 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hN0) (by norm_num)
      have hp : 0 ≤ (N : ℝ) ^ (0.0001 : ℝ) := Real.rpow_nonneg hrN.le _
      nlinarith
    have herr_le' : (bb N - aa N) * Lu2010Orth.QQ N / 2 ≤ (N : ℝ) ^ (0.99995 : ℝ) := by
      rw [length_eq_h8n4q (lt_of_lt_of_le (by positivity : 0 < 3 ^ 10000) hNbig')]
      have hN0 : 0 < N := lt_of_lt_of_le (by positivity : 0 < 3 ^ 10000) hNbig'
      have hrN : (0 : ℝ) < N := by exact_mod_cast hN0
      have hQdef : Lu2010Orth.QQ N = (N : ℝ) ^ (3 / 4 : ℝ) := rfl
      rw [hQdef]
      have hprod : (N : ℝ) ^ (0.0001 : ℝ) / 3 * (N : ℝ) ^ (3 / 4 : ℝ) / 2 =
          (1 / 6 : ℝ) * (N : ℝ) ^ (0.7501 : ℝ) := by
        rw [show (0.7501 : ℝ) = 0.0001 + 3 / 4 by norm_num, Real.rpow_add hrN]
        ring
      rw [hprod]
      have hle : (N : ℝ) ^ (0.7501 : ℝ) ≤ (N : ℝ) ^ (0.99995 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hN0) (by norm_num)
      have hp : 0 ≤ (N : ℝ) ^ (0.7501 : ℝ) := Real.rpow_nonneg hrN.le _
      nlinarith
    exact h1.trans (hsum.trans (by linarith [hba_le, herr_le']))
  have hP_upper : (∫ z in (-1 : ℝ) / Lu2010Orth.QQ N..(1 : ℝ) / Lu2010Orth.QQ N,
      ∫ t in aa N..bb N,
        (∑ n ∈ Finset.Ioc ⌊t * dd N⌋₊ ⌊t * dd N + dd N⌋₊, Lu2010Orth.ee (n * z)) *
          (∑ m ∈ Finset.Ioc ⌊(N : ℝ) - t * dd N - dd N⌋₊ ⌊(N : ℝ) - t * dd N⌋₊,
            Lu2010Orth.ee (m * z)) *
          Lu2010Orth.ee (-(N : ℝ) * z)).re ≤
      (N : ℝ) / 3 + 2 * (N : ℝ) ^ (0.99995 : ℝ) := by
    have hre : (∫ z in (-1 : ℝ) / Lu2010Orth.QQ N..(1 : ℝ) / Lu2010Orth.QQ N,
      ∫ t in aa N..bb N,
        (∑ n ∈ Finset.Ioc ⌊t * dd N⌋₊ ⌊t * dd N + dd N⌋₊, Lu2010Orth.ee (n * z)) *
          (∑ m ∈ Finset.Ioc ⌊(N : ℝ) - t * dd N - dd N⌋₊ ⌊(N : ℝ) - t * dd N⌋₊,
            Lu2010Orth.ee (m * z)) *
          Lu2010Orth.ee (-(N : ℝ) * z)).re ≤ ‖Iq‖ := by
      have h := (le_abs_self (∫ z in (-1 : ℝ) / Lu2010Orth.QQ N..(1 : ℝ) / Lu2010Orth.QQ N,
        ∫ t in aa N..bb N,
          (∑ n ∈ Finset.Ioc ⌊t * dd N⌋₊ ⌊t * dd N + dd N⌋₊, Lu2010Orth.ee (n * z)) *
            (∑ m ∈ Finset.Ioc ⌊(N : ℝ) - t * dd N - dd N⌋₊ ⌊(N : ℝ) - t * dd N⌋₊,
              Lu2010Orth.ee (m * z)) *
            Lu2010Orth.ee (-(N : ℝ) * z)).re).trans (Complex.abs_re_le_norm Iq)
      exact h
    exact hre.trans hIq_upper
  have hmajor_ge : (13 / 10 : ℝ) * ((N : ℝ) / 3) ≤ majorScale N N := by
    unfold majorScale
    rw [mul_assoc, bad_mul N hN0]
    have hSing := LeanLab.ExceptionalSet.Lu2010Singular.singular_product_ge_thirteen_tenths N
    exact mul_le_mul_of_nonneg_right hSing (by positivity)
  have hb := hbound N hNgeN0 N hWin hEven
  dsimp only at hb
  have hPeq := principal_part_eq_integral_h8n4q (N := N) (k := N) hPP
  rw [hPeq] at hb
  have hExp : (1 - 0.00005 : ℝ) = 0.99995 := by norm_num
  rw [hExp] at hb
  have hCbig_le := hCpow (N : ℝ) hN1R
  rw [Real.rpow_one] at hCbig_le
  have hpowpos : 0 < (N : ℝ) ^ (0.99995 : ℝ) := Real.rpow_pos_of_pos hr _
  have hCbig_norm : (C + 2) * (N : ℝ) ^ (0.99995 : ℝ) ≤ (N : ℝ) / 40 := by
    have htmp : (40 : ℝ) * ((C + 2) * (N : ℝ) ^ (0.99995 : ℝ)) ≤ (N : ℝ) := by
      have h := hCbig_le
      ring_nf at h ⊢
      exact h
    have htmp2 := mul_le_mul_of_nonneg_left htmp (by norm_num : (0 : ℝ) ≤ 1 / 40)
    have hnorm : (1 / 40 : ℝ) * (40 * ((C + 2) * (N : ℝ) ^ (0.99995 : ℝ))) =
        (C + 2) * (N : ℝ) ^ (0.99995 : ℝ) := by ring
    have hnorm2 : (1 / 40 : ℝ) * (N : ℝ) = (N : ℝ) / 40 := by ring
    rwa [hnorm, hnorm2] at htmp2
  have hCbound : C * (N : ℝ) ^ (0.99995 : ℝ) ≤ (N : ℝ) / 40 := by
    have hCle : C ≤ C + 2 := le_add_of_nonneg_right (by norm_num)
    have hle1 : C * (N : ℝ) ^ (0.99995 : ℝ) ≤ (C + 2) * (N : ℝ) ^ (0.99995 : ℝ) :=
      mul_le_mul_of_nonneg_right hCle hpowpos.le
    exact hle1.trans hCbig_norm
  have h2bound : 2 * (N : ℝ) ^ (0.99995 : ℝ) ≤ (N : ℝ) / 40 := by
    have h2le : (2 : ℝ) ≤ C + 2 := by
      simpa using add_le_add_right hC 2
    exact (mul_le_mul_of_nonneg_right h2le hpowpos.le).trans hCbig_norm
  have hlow : (49 / 120 : ℝ) * (N : ℝ) ≤
      majorScale N N - C * (N : ℝ) ^ (0.99995 : ℝ) := by
    have heq1 : (13 / 10 : ℝ) * ((N : ℝ) / 3) = (13 / 30 : ℝ) * (N : ℝ) := by ring
    rw [heq1] at hmajor_ge
    have hsub := sub_le_sub hmajor_ge hCbound
    have hnorm : (13 / 30 : ℝ) * (N : ℝ) - (N : ℝ) / 40 = (49 / 120 : ℝ) * (N : ℝ) := by ring
    rwa [hnorm] at hsub
  have hup : (∫ z in (-1 : ℝ) / Lu2010Orth.QQ N..(1 : ℝ) / Lu2010Orth.QQ N,
      ∫ t in aa N..bb N,
        (∑ n ∈ Finset.Ioc ⌊t * dd N⌋₊ ⌊t * dd N + dd N⌋₊, Lu2010Orth.ee (n * z)) *
          (∑ m ∈ Finset.Ioc ⌊(N : ℝ) - t * dd N - dd N⌋₊ ⌊(N : ℝ) - t * dd N⌋₊,
            Lu2010Orth.ee (m * z)) *
          Lu2010Orth.ee (-(N : ℝ) * z)).re ≤ (43 / 120 : ℝ) * (N : ℝ) := by
    have hsum : (N : ℝ) / 3 + 2 * (N : ℝ) ^ (0.99995 : ℝ) ≤
        (N : ℝ) / 3 + (N : ℝ) / 40 := add_le_add (le_refl _) h2bound
    have hnorm : (N : ℝ) / 3 + (N : ℝ) / 40 = (43 / 120 : ℝ) * (N : ℝ) := by ring
    exact hP_upper.trans (hsum.trans_eq hnorm)
  have hchain : (49 / 120 : ℝ) * (N : ℝ) ≤ (43 / 120 : ℝ) * (N : ℝ) :=
    hlow.trans (hb.trans hup)
  have hposdiff : (0 : ℝ) < ((49 / 120 : ℝ) - 43 / 120) * (N : ℝ) :=
    mul_pos (by norm_num) hr
  have hnonpos : ((49 / 120 : ℝ) - 43 / 120) * (N : ℝ) ≤ 0 := by
    rw [sub_mul]
    exact sub_nonpos.mpr hchain
  exact (not_lt_of_ge hnonpos) hposdiff

/-- The target leaf `LEAF_major84_d3_principal_lower` is false: the principal modulus
q = 1 part is only the single-modulus integral, whose real part is at most `N/3 + o(N)`,
whereas `majorScale` carries the full singular series, at least `(13/10) N/3`. -/
theorem not_LEAF_major84_d3_principal_lower :
    ¬ (type_of% @LeanLab.ExceptionalSet.SplitS5LuZeros.LEAF_major84_d3_principal_lower) := by
  exact principal_false_h8n4q

end LeanLab.ExceptionalSet.SplitS5LuZeros
