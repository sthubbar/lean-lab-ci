/-
OPUS-EXCS. Refutation of the leaf `LEAF_major84_d5_nonprincipal_d3_estimate` of
ExceptionalSet/SPLIT_LEAF_major84_d5_nonprincipal_remainder.lean, line 26.

The leaf bounds the nonprincipal moduli part of the main term D3 by
`C * (k / phi k) * N * (log N)^(-1/2)`. The same sum was already shown to have real
part at least `N / 20` at `N = 2^j`, `k = N`, for all large `j`, in
FALSE_LEAF_major84_d3_nonprincipal_upper.lean, which refutes the power saving leaf
LEAF_major84_d3_nonprincipal_upper. At `k = N = 2^j` the factor `k / phi k` is `2`
and `(log N)^(-1/2)` tends to zero, so the bound here is `o(N)` as well and fails.

VERBATIM COPY. The module of that refutation imports the 926 module closure of
SPLIT_LEAF_major84_d3_lower_bound, too long to build here. Its helper lemmas use only
Lu2010Assembly, Lu2010Orth, HeathBrown1985, BG2026, Lu2010Singular, MVMajorSing and
PNTPort, so they are copied here unchanged, lines 25 to 1217 of that file, under
small imports. The last step is rewritten for the bound of this leaf. The statement
is the target copied verbatim under a negation. AI wrote this file.
-/
import LeanLab.ExceptionalSet.Lu2010Assembly
import LeanLab.ExceptionalSet.Lu2010Orth
import LeanLab.ExceptionalSet.Lu2010Singular
import LeanLab.ExceptionalSet.BG2026Prop81MPR
import LeanLab.ExceptionalSet.BhowmikGrimmelt2026
import LeanLab.ExceptionalSet.MVMajorSing
import LeanLab.HeathBrown1985.SingularSeries
import LeanLab.PNTPort.Vinogradov.SingSeries
import LeanLab.PNTPort.LargeSieve.Basic

namespace LeanLab.ExceptionalSet.OpusEXCS.D3Tail
open LeanLab.ExceptionalSet
open LeanLab.ExceptionalSet.Lu2010Assembly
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

private theorem ee_eq_largeSieve_h8n4q (x : ℝ) :
    Lu2010Orth.ee x = LeanLab.PNTPort.LargeSieve.e x := by
  unfold Lu2010Orth.ee LeanLab.PNTPort.LargeSieve.e
  congr 1
  push_cast
  ring

private theorem f2_eq_gm_h8n4q (m q : ℕ) (hq : 1 ≤ q) :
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

private theorem gm_eq_ramanujan_h8n4q (m q : ℕ) (hq : 1 ≤ q) :
    LeanLab.HeathBrown1985.gm m q =
      (ArithmeticFunction.moebius q : ℝ) ^ 2 * LeanLab.HeathBrown1985.ramanujan q m /
        (q.totient : ℝ) ^ 2 := by
  rw [← f2_eq_gm_h8n4q m q hq]
  exact LeanLab.ExceptionalSet.MVMajor.f2_apply hq m

private theorem ramanujan_neg_sum_h8n4q {q k : ℕ} (hq : 1 ≤ q) :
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

private theorem weighted_residue_h8n4q (q k : ℕ) (hq : 1 ≤ q) :
    (ArithmeticFunction.moebius q : ℂ) ^ 2 / (q.totient : ℂ) ^ 2 *
      (∑ h ∈ (Finset.range q).filter (fun h => Nat.Coprime h q),
        Lu2010Orth.ee (-(k : ℝ) * ((h : ℝ) / q))) =
      (LeanLab.HeathBrown1985.gm k q : ℂ) := by
  rw [ramanujan_neg_sum_h8n4q hq]
  rw [show (ArithmeticFunction.moebius q : ℂ) ^ 2 / (q.totient : ℂ) ^ 2 *
      (LeanLab.HeathBrown1985.ramanujan q k : ℂ) =
      (((ArithmeticFunction.moebius q : ℝ) ^ 2 * LeanLab.HeathBrown1985.ramanujan q k /
        (q.totient : ℝ) ^ 2 : ℝ) : ℂ) by push_cast; ring]
  rw [← gm_eq_ramanujan_h8n4q k q hq]

private theorem residue_factor_h8n4q (q k : ℕ) (z : ℝ) :
    (∑ h ∈ (Finset.range q).filter (fun h => Nat.Coprime h q),
      Lu2010Orth.ee (-(k : ℝ) * ((h : ℝ) / q + z))) =
      (∑ h ∈ (Finset.range q).filter (fun h => Nat.Coprime h q),
        Lu2010Orth.ee (-(k : ℝ) * ((h : ℝ) / q))) *
          Lu2010Orth.ee (-(k : ℝ) * z) := by
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro h _
  rw [← Lu2010Orth.ee_add]
  congr 1
  ring

private theorem sum_moduli_ne_one_h8n4q (X : ℕ) (hX : 1 ≤ X) (f : ℕ → ℝ) :
    (∑ q ∈ Finset.Icc 1 X, f q) = f 1 +
      ∑ q ∈ (Finset.Icc 1 X).filter (fun q => q ≠ 1), f q := by
  classical
  have hset : (Finset.Icc 1 X).filter (fun q => q ≠ 1) = (Finset.Icc 1 X).erase 1 := by
    ext q
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_erase]
    constructor
    · rintro ⟨⟨h1, h2⟩, hne⟩
      exact ⟨hne, h1, h2⟩
    · rintro ⟨hne, h1, h2⟩
      exact ⟨⟨h1, h2⟩, hne⟩
  rw [hset]
  have hmem : 1 ∈ Finset.Icc 1 X := Finset.mem_Icc.mpr ⟨le_rfl, hX⟩
  rw [← Finset.sum_erase_add _ _ hmem, add_comm]

private theorem gm_term_one_h8n4q (k : ℕ) :
    LeanLab.HeathBrown1985.gm k 1 = 1 := by
  exact LeanLab.HeathBrown1985.gm_one k

private theorem singular_eq_Sing_h8n4q {k : ℕ} (hk : 1 ≤ k) (he : Even k) :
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

private theorem singular_tail_nonprincipal_h8n4q (k X : ℕ) (hk : 1 ≤ k) (hX : 1 ≤ X) :
    |LeanLab.HeathBrown1985.singular k - 1 -
      ∑ q ∈ (Finset.Icc 1 X).filter (fun q => q ≠ 1),
        LeanLab.HeathBrown1985.gm k q| ≤
      4 * ((6 + 2 * Real.log X) * (k.divisors.card : ℝ) ^ 2 / X) := by
  have htail := LeanLab.HeathBrown1985.abs_singular_sub_le k X hk hX
  have hsplit := sum_moduli_ne_one_h8n4q X hX (LeanLab.HeathBrown1985.gm k)
  rw [hsplit, gm_term_one_h8n4q] at htail
  convert htail using 1 <;> ring

private theorem singular_nonprincipal_lower_h8n4q (k X : ℕ) (hk : 1 ≤ k) (he : Even k)
    (hX : 1 ≤ X) :
    (3 / 10 : ℝ) - 4 * ((6 + 2 * Real.log X) * (k.divisors.card : ℝ) ^ 2 / X) ≤
      ∑ q ∈ (Finset.Icc 1 X).filter (fun q => q ≠ 1),
        LeanLab.HeathBrown1985.gm k q := by
  have htail := singular_tail_nonprincipal_h8n4q k X hk hX
  have hseries : (13 / 10 : ℝ) ≤ LeanLab.HeathBrown1985.singular k := by
    rw [singular_eq_Sing_h8n4q hk he]
    exact LeanLab.ExceptionalSet.Lu2010Singular.singular_product_ge_thirteen_tenths k
  have habs := le_abs_self (LeanLab.HeathBrown1985.singular k - 1 -
    ∑ q ∈ (Finset.Icc 1 X).filter (fun q => q ≠ 1),
      LeanLab.HeathBrown1985.gm k q)
  linarith

private theorem modulus_factor_h8n4q (N q k : ℕ) (hq : 1 ≤ q) :
    (∑ h ∈ (Finset.range q).filter (fun h => Nat.Coprime h q),
      ∫ z in (-1 / (q * Lu2010Orth.QQ N))..(1 / (q * Lu2010Orth.QQ N)),
        ∫ t in aa N..bb N,
          (ArithmeticFunction.moebius q : ℂ) ^ 2 / (q.totient : ℂ) ^ 2 *
            (∑ n ∈ Finset.Ioc ⌊t * dd N⌋₊ ⌊t * dd N + dd N⌋₊, Lu2010Orth.ee (n * z)) *
            (∑ m ∈ Finset.Ioc ⌊(N : ℝ) - t * dd N - dd N⌋₊ ⌊(N : ℝ) - t * dd N⌋₊,
              Lu2010Orth.ee (m * z)) *
            Lu2010Orth.ee (-(k : ℝ) * ((h : ℝ) / q + z))) =
      (LeanLab.HeathBrown1985.gm k q : ℂ) *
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
  rw [← Finset.sum_mul, ← Finset.mul_sum, weighted_residue_h8n4q q k hq]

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

private theorem integrated_lattice_lower_h8n4q {N : ℕ} (hN : 3 ^ 10000 ≤ N) :
    (N : ℝ) / 3 - 2 * (bb N - aa N) ≤
      ∫ t in aa N..bb N,
        (((Finset.Ioc ⌊t * dd N⌋₊ ⌊t * dd N + dd N⌋₊ ×ˢ
          Finset.Ioc ⌊(N : ℝ) - t * dd N - dd N⌋₊ ⌊(N : ℝ) - t * dd N⌋₊).filter
            (fun p : ℕ × ℕ => p.1 + p.2 = N)).card : ℝ) := by
  have hN0 : 0 < N := lt_of_lt_of_le (by positivity : 0 < 3 ^ 10000) hN
  have hmono := intervalIntegral.integral_mono_on
    (f := fun _ : ℝ => dd N - 2)
    (g := fun t : ℝ =>
      (((Finset.Ioc ⌊t * dd N⌋₊ ⌊t * dd N + dd N⌋₊ ×ˢ
        Finset.Ioc ⌊(N : ℝ) - t * dd N - dd N⌋₊ ⌊(N : ℝ) - t * dd N⌋₊).filter
          (fun p : ℕ × ℕ => p.1 + p.2 = N)).card : ℝ))
    (aa_le_bb_h8n4q hN0) intervalIntegrable_const (lattice_count_integrable_h8n4q N) (fun t ht => ?_)
  · have hid : (bb N - aa N) * (dd N - 2) = (N : ℝ) / 3 - 2 * (bb N - aa N) := by
      rw [mul_sub, bad_mul N (lt_of_lt_of_le (by positivity : 0 < 3 ^ 10000) hN)]
      ring
    simpa only [intervalIntegral.integral_const, smul_eq_mul, hid] using hmono
  · have hb := t_bounds_h8n4q hN ht
    exact lattice_lower_h8n4q N (t * dd N) (dd N) hb.1 hb.2.1 hb.2.2.1

private theorem d3_decomposition_h8n4q (N X : ℕ) :
    (∑ q ∈ (Finset.Icc 1 X).filter (fun q => q ≠ 1),
      ∑ h ∈ (Finset.range q).filter (fun h => Nat.Coprime h q),
        ∫ z in (-1 / (q * Lu2010Orth.QQ N))..(1 / (q * Lu2010Orth.QQ N)),
          ∫ t in aa N..bb N,
            (ArithmeticFunction.moebius q : ℂ) ^ 2 / (q.totient : ℂ) ^ 2 *
              (∑ n ∈ Finset.Ioc ⌊t * dd N⌋₊ ⌊t * dd N + dd N⌋₊, Lu2010Orth.ee (n * z)) *
              (∑ m ∈ Finset.Ioc ⌊(N : ℝ) - t * dd N - dd N⌋₊ ⌊(N : ℝ) - t * dd N⌋₊,
                Lu2010Orth.ee (m * z)) * Lu2010Orth.ee (-(N : ℝ) * ((h : ℝ) / q + z))) =
      (∑ q ∈ (Finset.Icc 1 X).filter (fun q => q ≠ 1),
        (LeanLab.HeathBrown1985.gm N q : ℂ) *
          (∫ t in aa N..bb N,
            (((Finset.Ioc ⌊t * dd N⌋₊ ⌊t * dd N + dd N⌋₊ ×ˢ
              Finset.Ioc ⌊(N : ℝ) - t * dd N - dd N⌋₊ ⌊(N : ℝ) - t * dd N⌋₊).filter
                (fun p : ℕ × ℕ => p.1 + p.2 = N)).card : ℂ))) +
      ∑ q ∈ (Finset.Icc 1 X).filter (fun q => q ≠ 1),
        (LeanLab.HeathBrown1985.gm N q : ℂ) *
          ((∫ z in (-1 / (q * Lu2010Orth.QQ N))..(1 / (q * Lu2010Orth.QQ N)),
            ∫ t in aa N..bb N,
              (∑ n ∈ Finset.Ioc ⌊t * dd N⌋₊ ⌊t * dd N + dd N⌋₊, Lu2010Orth.ee (n * z)) *
              (∑ m ∈ Finset.Ioc ⌊(N : ℝ) - t * dd N - dd N⌋₊ ⌊(N : ℝ) - t * dd N⌋₊,
                Lu2010Orth.ee (m * z)) * Lu2010Orth.ee (-(N : ℝ) * z)) -
            (∫ t in aa N..bb N,
              (((Finset.Ioc ⌊t * dd N⌋₊ ⌊t * dd N + dd N⌋₊ ×ˢ
                Finset.Ioc ⌊(N : ℝ) - t * dd N - dd N⌋₊ ⌊(N : ℝ) - t * dd N⌋₊).filter
                  (fun p : ℕ × ℕ => p.1 + p.2 = N)).card : ℂ))) := by
  rw [Finset.sum_congr rfl (fun q hq => modulus_factor_h8n4q N q N (by
    have hq' := (Finset.mem_filter.mp hq).1
    exact (Finset.mem_Icc.mp hq').1))]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro q _
  ring

private theorem d3_error_bound_h8n4q {N : ℕ} (hN : 3 ^ 10000 ≤ N) :
    ‖∑ q ∈ (Finset.Icc 1 ⌊PP N⌋₊).filter (fun q => q ≠ 1),
      (LeanLab.HeathBrown1985.gm N q : ℂ) *
        ((∫ z in (-1 / (q * Lu2010Orth.QQ N))..(1 / (q * Lu2010Orth.QQ N)),
          ∫ t in aa N..bb N,
            (∑ n ∈ Finset.Ioc ⌊t * dd N⌋₊ ⌊t * dd N + dd N⌋₊, Lu2010Orth.ee (n * z)) *
            (∑ m ∈ Finset.Ioc ⌊(N : ℝ) - t * dd N - dd N⌋₊ ⌊(N : ℝ) - t * dd N⌋₊,
              Lu2010Orth.ee (m * z)) * Lu2010Orth.ee (-(N : ℝ) * z)) -
          (∫ t in aa N..bb N,
            (((Finset.Ioc ⌊t * dd N⌋₊ ⌊t * dd N + dd N⌋₊ ×ˢ
              Finset.Ioc ⌊(N : ℝ) - t * dd N - dd N⌋₊ ⌊(N : ℝ) - t * dd N⌋₊).filter
                (fun p : ℕ × ℕ => p.1 + p.2 = N)).card : ℂ)))‖ ≤
      (N : ℝ) ^ (0.9931 : ℝ) := by
  classical
  have hN0 : 0 < N := lt_of_lt_of_le (by positivity : 0 < 3 ^ 10000) hN
  let S := (Finset.Icc 1 ⌊PP N⌋₊).filter (fun q => q ≠ 1)
  have hQ0 : 0 < Lu2010Orth.QQ N := rpow_pos_of_pos (by exact_mod_cast hN0) _
  have hQ1 : (1 : ℝ) ≤ Lu2010Orth.QQ N :=
    Real.one_le_rpow (by exact_mod_cast hN0) (by norm_num)
  have hlen0 : 0 ≤ bb N - aa N := sub_nonneg.mpr (aa_le_bb_h8n4q hN0)
  have hterm (q : ℕ) (hq : q ∈ S) :
      ‖(LeanLab.HeathBrown1985.gm N q : ℂ) *
        ((∫ z in (-1 / (q * Lu2010Orth.QQ N))..(1 / (q * Lu2010Orth.QQ N)),
          ∫ t in aa N..bb N,
            (∑ n ∈ Finset.Ioc ⌊t * dd N⌋₊ ⌊t * dd N + dd N⌋₊, Lu2010Orth.ee (n * z)) *
            (∑ m ∈ Finset.Ioc ⌊(N : ℝ) - t * dd N - dd N⌋₊ ⌊(N : ℝ) - t * dd N⌋₊,
              Lu2010Orth.ee (m * z)) * Lu2010Orth.ee (-(N : ℝ) * z)) -
          (∫ t in aa N..bb N,
            (((Finset.Ioc ⌊t * dd N⌋₊ ⌊t * dd N + dd N⌋₊ ×ˢ
              Finset.Ioc ⌊(N : ℝ) - t * dd N - dd N⌋₊ ⌊(N : ℝ) - t * dd N⌋₊).filter
                (fun p : ℕ × ℕ => p.1 + p.2 = N)).card : ℂ)))‖ ≤
        (bb N - aa N) * q * Lu2010Orth.QQ N / 2 := by
    have hqS := Finset.mem_filter.mp hq
    have hq1 : 1 ≤ q := (Finset.mem_Icc.mp hqS.1).1
    have hq2 : 2 ≤ q := by omega
    have hr0 : 0 < 1 / ((q : ℝ) * Lu2010Orth.QQ N) := by positivity
    have hr1 : 1 / ((q : ℝ) * Lu2010Orth.QQ N) ≤ 1 / 2 := by
      rw [div_le_iff₀ (by positivity)]
      have hq2r : (2 : ℝ) ≤ q := by exact_mod_cast hq2
      nlinarith
    have he := by simpa only [neg_div] using plain_truncation_error_h8n4q hN q _ hr0 hr1
    have hτ : |LeanLab.HeathBrown1985.gm N q| ≤ 1 :=
      LeanLab.HeathBrown1985.abs_gm_le_one N q
    rw [neg_div, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    calc
      _ ≤ 1 * ((bb N - aa N) / (2 * (1 / ((q : ℝ) * Lu2010Orth.QQ N)))) :=
        mul_le_mul hτ he (norm_nonneg _) (by positivity)
      _ = (bb N - aa N) * q * Lu2010Orth.QQ N / 2 := by
        field_simp
  calc
    _ ≤ ∑ q ∈ S, ‖(LeanLab.HeathBrown1985.gm N q : ℂ) *
        ((∫ z in (-1 / (q * Lu2010Orth.QQ N))..(1 / (q * Lu2010Orth.QQ N)),
          ∫ t in aa N..bb N,
            (∑ n ∈ Finset.Ioc ⌊t * dd N⌋₊ ⌊t * dd N + dd N⌋₊, Lu2010Orth.ee (n * z)) *
            (∑ m ∈ Finset.Ioc ⌊(N : ℝ) - t * dd N - dd N⌋₊ ⌊(N : ℝ) - t * dd N⌋₊,
              Lu2010Orth.ee (m * z)) * Lu2010Orth.ee (-(N : ℝ) * z)) -
          (∫ t in aa N..bb N,
            (((Finset.Ioc ⌊t * dd N⌋₊ ⌊t * dd N + dd N⌋₊ ×ˢ
              Finset.Ioc ⌊(N : ℝ) - t * dd N - dd N⌋₊ ⌊(N : ℝ) - t * dd N⌋₊).filter
                (fun p : ℕ × ℕ => p.1 + p.2 = N)).card : ℂ)))‖ := norm_sum_le _ _
    _ ≤ ∑ q ∈ S, (bb N - aa N) * q * Lu2010Orth.QQ N / 2 :=
      Finset.sum_le_sum hterm
    _ = (bb N - aa N) * Lu2010Orth.QQ N / 2 * ∑ q ∈ S, (q : ℝ) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro q _
      ring
    _ ≤ (bb N - aa N) * Lu2010Orth.QQ N / 2 * (⌊PP N⌋₊ : ℝ) ^ 2 := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      calc
        (∑ q ∈ S, (q : ℝ)) ≤ ∑ _q ∈ S, (⌊PP N⌋₊ : ℝ) := by
          apply Finset.sum_le_sum
          intro q hq
          have hq' := Finset.mem_filter.mp hq
          exact_mod_cast (Finset.mem_Icc.mp hq'.1).2
        _ = (S.card : ℝ) * (⌊PP N⌋₊ : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (⌊PP N⌋₊ : ℝ) * (⌊PP N⌋₊ : ℝ) := by
          apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
          have hc : S.card ≤ ⌊PP N⌋₊ := by
            have h := Finset.card_le_card (Finset.filter_subset (fun q => q ≠ 1)
              (Finset.Icc 1 ⌊PP N⌋₊))
            simpa [S, Nat.card_Icc] using h
          exact_mod_cast hc
        _ = (⌊PP N⌋₊ : ℝ) ^ 2 := by ring
    _ ≤ (bb N - aa N) * Lu2010Orth.QQ N / 2 * (PP N) ^ 2 := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact pow_le_pow_left₀ (Nat.cast_nonneg _)
        (Nat.floor_le (Real.rpow_nonneg (Nat.cast_nonneg N) _)) 2
    _ ≤ (N : ℝ) ^ (0.9931 : ℝ) := by
      rw [length_eq_h8n4q hN0]
      have hExp : (N : ℝ) ^ (0.0001 : ℝ) / 3 * Lu2010Orth.QQ N * (PP N) ^ 2 / 2 =
          (1 / 6 : ℝ) * (N : ℝ) ^ (0.9931 : ℝ) := by
        unfold Lu2010Orth.QQ PP c
        rw [← Real.rpow_natCast ((N : ℝ) ^ (0.1215 : ℝ)) 2,
          ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ N)]
        calc
          _ = (1 / 6 : ℝ) * ((N : ℝ) ^ (0.0001 : ℝ) * (N : ℝ) ^ (3 / 4 : ℝ) *
              (N : ℝ) ^ (0.1215 * (2 : ℕ) : ℝ)) := by ring
          _ = (1 / 6 : ℝ) * (N : ℝ) ^ (0.0001 + (3 / 4 : ℝ) + (0.1215 * (2 : ℕ) : ℝ)) := by
            rw [Real.rpow_add (by exact_mod_cast hN0 : (0 : ℝ) < N),
              Real.rpow_add (by exact_mod_cast hN0 : (0 : ℝ) < N)]
          _ = (1 / 6 : ℝ) * (N : ℝ) ^ (0.9931 : ℝ) := by norm_num
      calc
        _ = (N : ℝ) ^ (0.0001 : ℝ) / 3 * Lu2010Orth.QQ N * (PP N) ^ 2 / 2 := by ring
        _ = (1 / 6 : ℝ) * (N : ℝ) ^ (0.9931 : ℝ) := hExp
        _ ≤ (N : ℝ) ^ (0.9931 : ℝ) := by
          have hp : 0 ≤ (N : ℝ) ^ (0.9931 : ℝ) := Real.rpow_nonneg (Nat.cast_nonneg _) _
          nlinarith

private theorem eventually_j_add_one_le_pow_h8n4q {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ j : ℕ in Filter.atTop, ((j + 1 : ℕ) : ℝ) ≤ ((2 ^ j : ℕ) : ℝ) ^ ε := by
  obtain ⟨x0, hx0, hK⟩ := LeanLab.ExceptionalSet.BG2026.eventually_le_rpow
    (a := ε / 2) (b := ε) (K := 2 / (Real.log 2 * (ε / 2))) (by linarith) (by positivity)
  have hpow : Filter.Tendsto (fun j : ℕ => ((2 ^ j : ℕ) : ℝ)) Filter.atTop Filter.atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_pow_atTop_atTop_of_one_lt (by norm_num))
  filter_upwards [hpow.eventually_ge_atTop x0, eventually_ge_atTop 1] with j hj hj1
  have hlog : Real.log ((2 ^ j : ℕ) : ℝ) = (j : ℝ) * Real.log 2 := by
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using Real.log_pow (2 : ℝ) j
  have hlogbound := Real.log_le_rpow_div (x := ((2 ^ j : ℕ) : ℝ)) (by positivity)
    (ε := ε / 2) (by positivity)
  rw [hlog] at hlogbound
  have hb : (j : ℝ) * Real.log 2 * (ε / 2) ≤ ((2 ^ j : ℕ) : ℝ) ^ (ε / 2) := by
    calc
      _ ≤ (((2 ^ j : ℕ) : ℝ) ^ (ε / 2) / (ε / 2)) * (ε / 2) :=
        mul_le_mul_of_nonneg_right hlogbound (by positivity)
      _ = ((2 ^ j : ℕ) : ℝ) ^ (ε / 2) := by field_simp
  calc
    ((j + 1 : ℕ) : ℝ) ≤ 2 * (j : ℝ) := by
      have hj1r : (1 : ℝ) ≤ j := by exact_mod_cast hj1
      push_cast
      linarith
    _ = (2 / (Real.log 2 * (ε / 2))) * ((j : ℝ) * Real.log 2 * (ε / 2)) := by
      field_simp
    _ ≤ (2 / (Real.log 2 * (ε / 2))) * (((2 ^ j : ℕ) : ℝ) ^ (ε / 2)) := by
      exact mul_le_mul_of_nonneg_left hb (by positivity)
    _ ≤ ((2 ^ j : ℕ) : ℝ) ^ ε := hK _ hj

private theorem singular_tail_small_eventually_h8n4q :
    ∀ᶠ j : ℕ in Filter.atTop,
      4 * ((6 + 2 * Real.log ⌊PP (2 ^ j)⌋₊) * (((2 ^ j).divisors.card : ℝ) ^ 2) /
        (⌊PP (2 ^ j)⌋₊ : ℝ)) ≤ 1 / 100 := by
  have hNtop : Filter.Tendsto (fun j : ℕ => ((2 ^ j : ℕ) : ℝ)) Filter.atTop Filter.atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_pow_atTop_atTop_of_one_lt (by norm_num))
  have hPtop : Filter.Tendsto (fun j : ℕ => PP (2 ^ j)) Filter.atTop Filter.atTop := by
    have h := (tendsto_rpow_atTop (show (0 : ℝ) < c by norm_num [c])).comp hNtop
    simpa [PP, c, Function.comp_def] using h
  obtain ⟨x1, hx1, hsmall⟩ := LeanLab.ExceptionalSet.BG2026.eventually_le_rpow
    (a := -0.118285) (b := 0) (K := 164800) (by norm_num) (by norm_num)
  filter_upwards [hNtop.eventually_ge_atTop x1, hPtop.eventually_ge_atTop 2,
    eventually_j_add_one_le_pow_h8n4q (by norm_num : (0 : ℝ) < 0.001)] with j hj hP hjpow
  set N : ℕ := 2 ^ j with hNdef
  set X : ℕ := ⌊PP N⌋₊ with hXdef
  change 4 * ((6 + 2 * Real.log X) * (N.divisors.card : ℝ) ^ 2 / (X : ℝ)) ≤ 1 / 100
  have hNpos : 0 < N := by positivity
  have hr : (0 : ℝ) < N := by exact_mod_cast hNpos
  have hX2 : 2 ≤ X := by
    rw [hXdef]
    exact Nat.le_floor (by exact_mod_cast hP)
  have hXpos : (0 : ℝ) < X := by exact_mod_cast (show 0 < X by omega)
  have hXge : PP N / 2 ≤ (X : ℝ) := by
    have hlt := Nat.lt_floor_add_one (PP N)
    rw [← hXdef] at hlt
    push_cast at hlt
    nlinarith
  have hXle : (X : ℝ) ≤ PP N := Nat.floor_le (by positivity)
  have hX1 : (1 : ℝ) ≤ X := by linarith
  have hlog : Real.log X ≤ 100 * (X : ℝ) ^ (0.01 : ℝ) := by
    have h := Real.log_le_rpow_div (x := (X : ℝ)) hXpos.le (by norm_num : (0 : ℝ) < 0.01)
    convert h using 1 <;> field_simp <;> norm_num
  have hXpow1 : (1 : ℝ) ≤ (X : ℝ) ^ (0.01 : ℝ) :=
    Real.one_le_rpow hX1 (by norm_num)
  have hlog6 : 6 + 2 * Real.log X ≤ 206 * (X : ℝ) ^ (0.01 : ℝ) := by nlinarith
  have hcard : N.divisors.card = j + 1 := by
    rw [hNdef, Nat.divisors_prime_pow Nat.prime_two]
    simp
  have hstep1 : 4 * ((6 + 2 * Real.log X) * (N.divisors.card : ℝ) ^ 2 / (X : ℝ)) ≤
      824 * ((j + 1 : ℕ) : ℝ) ^ 2 * (X : ℝ) ^ (-0.99 : ℝ) := by
    have hcoef : 0 ≤ 4 * (N.divisors.card : ℝ) ^ 2 / (X : ℝ) := by positivity
    calc
      _ = (6 + 2 * Real.log X) * (4 * (N.divisors.card : ℝ) ^ 2 / (X : ℝ)) := by ring
      _ ≤ (206 * (X : ℝ) ^ (0.01 : ℝ)) * (4 * (N.divisors.card : ℝ) ^ 2 / (X : ℝ)) :=
        mul_le_mul_of_nonneg_right hlog6 hcoef
      _ = 824 * ((j + 1 : ℕ) : ℝ) ^ 2 * (X : ℝ) ^ (-0.99 : ℝ) := by
        rw [hcard, show (-0.99 : ℝ) = 0.01 - 1 by norm_num, Real.rpow_sub hXpos]
        push_cast
        field_simp
        ring_nf
        rw [Real.rpow_one]
  have hXpow : (X : ℝ) ^ (-0.99 : ℝ) ≤ (PP N / 2) ^ (-0.99 : ℝ) :=
    Real.rpow_le_rpow_of_nonpos (by positivity : (0 : ℝ) < PP N / 2) hXge (by norm_num)
  have hhalf : (PP N / 2) ^ (-0.99 : ℝ) ≤ 2 * (PP N) ^ (-0.99 : ℝ) := by
    rw [Real.div_rpow (by positivity : (0 : ℝ) ≤ PP N) (by norm_num : (0 : ℝ) ≤ 2)]
    have h2pow : (2 : ℝ) ^ (0.99 : ℝ) ≤ 2 := by
      calc
        (2 : ℝ) ^ (0.99 : ℝ) ≤ (2 : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        _ = 2 := Real.rpow_one _
    have h2neg : (1 : ℝ) ≤ 2 * (2 : ℝ) ^ (-0.99 : ℝ) := by
      rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
      have hp : (0 : ℝ) < (2 : ℝ) ^ (0.99 : ℝ) := Real.rpow_pos_of_pos (by norm_num) _
      rw [← div_eq_mul_inv, le_div_iff₀ hp]
      nlinarith
    have hden : (0 : ℝ) < (2 : ℝ) ^ (-0.99 : ℝ) := Real.rpow_pos_of_pos (by norm_num) _
    apply (div_le_iff₀ hden).mpr
    have hPPnonneg : 0 ≤ (PP N) ^ (-0.99 : ℝ) := Real.rpow_nonneg (by positivity) _
    nlinarith
  have hPPpow : (PP N) ^ (-0.99 : ℝ) = (N : ℝ) ^ (-0.120285 : ℝ) := by
    unfold PP c
    rw [← Real.rpow_mul (Nat.cast_nonneg N)]
    norm_num
  have hJ : ((j + 1 : ℕ) : ℝ) ^ 2 ≤ (N : ℝ) ^ (0.002 : ℝ) := by
    have h := pow_le_pow_left₀ (Nat.cast_nonneg _) hjpow 2
    have heq : ((N : ℝ) ^ (0.001 : ℝ)) ^ 2 = (N : ℝ) ^ (0.002 : ℝ) := by
      rw [← Real.rpow_natCast ((N : ℝ) ^ (0.001 : ℝ)) 2, ← Real.rpow_mul hr.le]
      norm_num
    rw [heq] at h
    exact h
  calc
    _ ≤ 824 * ((j + 1 : ℕ) : ℝ) ^ 2 * (X : ℝ) ^ (-0.99 : ℝ) := hstep1
    _ ≤ 824 * ((j + 1 : ℕ) : ℝ) ^ 2 * (PP N / 2) ^ (-0.99 : ℝ) := by
      exact mul_le_mul_of_nonneg_left hXpow (by positivity)
    _ ≤ 824 * ((j + 1 : ℕ) : ℝ) ^ 2 * (2 * (PP N) ^ (-0.99 : ℝ)) := by
      exact mul_le_mul_of_nonneg_left hhalf (by positivity)
    _ = 1648 * ((j + 1 : ℕ) : ℝ) ^ 2 * (PP N) ^ (-0.99 : ℝ) := by ring
    _ = 1648 * ((j + 1 : ℕ) : ℝ) ^ 2 * (N : ℝ) ^ (-0.120285 : ℝ) := by rw [hPPpow]
    _ ≤ 1648 * (N : ℝ) ^ (0.002 : ℝ) * (N : ℝ) ^ (-0.120285 : ℝ) := by
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hJ (by positivity : (0 : ℝ) ≤ 1648))
        (by positivity : (0 : ℝ) ≤ (N : ℝ) ^ (-0.120285 : ℝ))
    _ = 1648 * (N : ℝ) ^ (-0.118285 : ℝ) := by
      calc
        _ = 1648 * (N : ℝ) ^ (0.002 + (-0.120285 : ℝ)) := by rw [Real.rpow_add hr]; ring
        _ = _ := by norm_num
    _ ≤ 1 / 100 := by
      have hs := hsmall N hj
      rw [Real.rpow_zero] at hs
      nlinarith

theorem not_LEAF_major84_d5_nonprincipal_d3_estimate :
    ¬ (∃ C : ℝ, 0 ≤ C ∧ ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N → ∀ k ∈ Win N, Even k →
      ‖∑ q ∈ (Finset.Icc 1 ⌊PP N⌋₊).filter (fun q => q ≠ 1),
        ∑ h ∈ (Finset.range q).filter (fun h => Nat.Coprime h q),
          ∫ z in (-1 / (q * Lu2010Orth.QQ N))..(1 / (q * Lu2010Orth.QQ N)),
            ∫ t in aa N..bb N,
              (ArithmeticFunction.moebius q : ℂ) ^ 2 / (q.totient : ℂ) ^ 2 *
                (∑ n ∈ Finset.Ioc ⌊t * dd N⌋₊ ⌊t * dd N + dd N⌋₊, Lu2010Orth.ee (n * z)) *
                (∑ m ∈ Finset.Ioc ⌊(N : ℝ) - t * dd N - dd N⌋₊ ⌊(N : ℝ) - t * dd N⌋₊,
                  Lu2010Orth.ee (m * z)) *
                Lu2010Orth.ee (-(k : ℝ) * ((h : ℝ) / q + z))‖ ≤
        C * ((k : ℝ) / (k.totient : ℝ)) * N * (Real.log N) ^ (-(1 / 2) : ℝ)) := by
  classical
  rintro ⟨C, hC, N0, hbound⟩
  have hNtop : Filter.Tendsto (fun j : ℕ => ((2 ^ j : ℕ) : ℝ)) Filter.atTop Filter.atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_pow_atTop_atTop_of_one_lt (by norm_num))
  have hPtop : Filter.Tendsto (fun j : ℕ => PP (2 ^ j)) Filter.atTop Filter.atTop := by
    have h := (tendsto_rpow_atTop (show (0 : ℝ) < c by norm_num [c])).comp hNtop
    simpa [PP, c, Function.comp_def] using h
  obtain ⟨x1, hx1, herr⟩ := LeanLab.ExceptionalSet.BG2026.eventually_le_rpow
    (a := 0.9931) (b := 1) (K := 1000) (by norm_num) (by norm_num)
  obtain ⟨x2, hx2, hlen⟩ := LeanLab.ExceptionalSet.BG2026.eventually_le_rpow
    (a := 0.0001) (b := 1) (K := 1000) (by norm_num) (by norm_num)
  have hlogtop : Filter.Tendsto (fun j : ℕ => Real.log ((2 ^ j : ℕ) : ℝ)) Filter.atTop
      Filter.atTop := Real.tendsto_log_atTop.comp hNtop
  have hLsmall : ∀ᶠ j : ℕ in Filter.atTop,
      Real.log ((2 ^ j : ℕ) : ℝ) ^ (-(1 / 2) : ℝ) < 1 / (40 * (C + 1)) := by
    have h := ((tendsto_rpow_neg_atTop (show (0 : ℝ) < 1 / 2 by norm_num)).comp
      hlogtop).eventually (gt_mem_nhds (show (0 : ℝ) < 1 / (40 * (C + 1)) by positivity))
    simpa [Function.comp_def] using h
  suffices h : ∀ᶠ j : ℕ in Filter.atTop, False by
    obtain ⟨j, hj⟩ := h.exists
    exact hj
  filter_upwards [hNtop.eventually_ge_atTop (3 ^ 10000), hNtop.eventually_ge_atTop (N0 : ℝ),
    hNtop.eventually_ge_atTop x1, hNtop.eventually_ge_atTop x2,
    hLsmall, hPtop.eventually_ge_atTop 2,
    singular_tail_small_eventually_h8n4q, eventually_ge_atTop 1]
    with j hNbig hN0R hN01 hN2 hN3 hP hTail hj1
  set N : ℕ := 2 ^ j with hNdef
  have hN0 : 0 < N := by positivity
  have hNbig' : 3 ^ 10000 ≤ N := by exact_mod_cast hNbig
  have hr : (0 : ℝ) < N := by exact_mod_cast hN0
  have hNgeN0 : N0 ≤ N := by exact_mod_cast hN0R
  have hN1 : 1 ≤ N := hN0
  have hEven : Even N := by rw [hNdef]; exact (Nat.even_pow' (by omega)).2 even_two
  have hWin : N ∈ Win N := by simp [Win]
  have hX : 1 ≤ ⌊PP N⌋₊ := by
    apply Nat.le_floor
    exact_mod_cast (show (1 : ℝ) ≤ PP N by linarith)
  have herrN := herr N hN01
  have hlenN := hlen N hN2
  have hb := hbound N hNgeN0 N hWin hEven
  let D : ℂ := ∑ q ∈ (Finset.Icc 1 ⌊PP N⌋₊).filter (fun q => q ≠ 1),
    ∑ h ∈ (Finset.range q).filter (fun h => Nat.Coprime h q),
      ∫ z in (-1 / (q * Lu2010Orth.QQ N))..(1 / (q * Lu2010Orth.QQ N)),
        ∫ t in aa N..bb N,
          (ArithmeticFunction.moebius q : ℂ) ^ 2 / (q.totient : ℂ) ^ 2 *
            (∑ n ∈ Finset.Ioc ⌊t * dd N⌋₊ ⌊t * dd N + dd N⌋₊, Lu2010Orth.ee (n * z)) *
            (∑ m ∈ Finset.Ioc ⌊(N : ℝ) - t * dd N - dd N⌋₊ ⌊(N : ℝ) - t * dd N⌋₊,
              Lu2010Orth.ee (m * z)) * Lu2010Orth.ee (-(N : ℝ) * ((h : ℝ) / q + z))
  let A : ℝ := ∫ t in aa N..bb N,
    (((Finset.Ioc ⌊t * dd N⌋₊ ⌊t * dd N + dd N⌋₊ ×ˢ
      Finset.Ioc ⌊(N : ℝ) - t * dd N - dd N⌋₊ ⌊(N : ℝ) - t * dd N⌋₊).filter
        (fun p : ℕ × ℕ => p.1 + p.2 = N)).card : ℝ)
  let S : ℝ := ∑ q ∈ (Finset.Icc 1 ⌊PP N⌋₊).filter (fun q => q ≠ 1),
    LeanLab.HeathBrown1985.gm N q
  let E : ℂ := ∑ q ∈ (Finset.Icc 1 ⌊PP N⌋₊).filter (fun q => q ≠ 1),
    (LeanLab.HeathBrown1985.gm N q : ℂ) *
      ((∫ z in (-1 / (q * Lu2010Orth.QQ N))..(1 / (q * Lu2010Orth.QQ N)),
        ∫ t in aa N..bb N,
          (∑ n ∈ Finset.Ioc ⌊t * dd N⌋₊ ⌊t * dd N + dd N⌋₊, Lu2010Orth.ee (n * z)) *
          (∑ m ∈ Finset.Ioc ⌊(N : ℝ) - t * dd N - dd N⌋₊ ⌊(N : ℝ) - t * dd N⌋₊,
            Lu2010Orth.ee (m * z)) * Lu2010Orth.ee (-(N : ℝ) * z)) -
        (∫ t in aa N..bb N,
          (((Finset.Ioc ⌊t * dd N⌋₊ ⌊t * dd N + dd N⌋₊ ×ˢ
            Finset.Ioc ⌊(N : ℝ) - t * dd N - dd N⌋₊ ⌊(N : ℝ) - t * dd N⌋₊).filter
              (fun p : ℕ × ℕ => p.1 + p.2 = N)).card : ℂ)))
  have hdec : D = ((S * A : ℝ) : ℂ) + E := by
    have hconv : (∫ t in aa N..bb N,
        (((Finset.Ioc ⌊t * dd N⌋₊ ⌊t * dd N + dd N⌋₊ ×ˢ
          Finset.Ioc ⌊(N : ℝ) - t * dd N - dd N⌋₊ ⌊(N : ℝ) - t * dd N⌋₊).filter
            (fun p : ℕ × ℕ => p.1 + p.2 = N)).card : ℂ)) = ((A : ℝ) : ℂ) := by
      dsimp [A]
      exact intervalIntegral.integral_ofReal
    dsimp [D, S, A, E]
    rw [d3_decomposition_h8n4q]
    rw [hconv]
    simp only [Complex.ofReal_sum, Complex.ofReal_mul]
    rw [Finset.sum_mul]
  have hEbound : ‖E‖ ≤ (N : ℝ) ^ (0.9931 : ℝ) := by
    dsimp [E]
    exact d3_error_bound_h8n4q hNbig'
  have hAlower : (N : ℝ) / 3 - 2 * (bb N - aa N) ≤ A := by
    dsimp [A]
    exact integrated_lattice_lower_h8n4q hNbig'
  have hSlower : (3 / 10 : ℝ) - 4 * ((6 + 2 * Real.log ⌊PP N⌋₊) *
      (N.divisors.card : ℝ) ^ 2 / ⌊PP N⌋₊) ≤ S := by
    dsimp [S]
    exact singular_nonprincipal_lower_h8n4q N _ hN1 hEven hX
  have hSpos : 0 ≤ S := by linarith
  have hSmain : (29 / 100 : ℝ) ≤ S := by linarith
  have hmul : S * ((N : ℝ) / 3 - 2 * (bb N - aa N)) ≤ S * A :=
    mul_le_mul_of_nonneg_left hAlower hSpos
  have hEre : -‖E‖ ≤ E.re := by
    have h := (neg_le_abs E.re).trans (Complex.abs_re_le_norm E)
    linarith
  have hreal : S * A - (N : ℝ) ^ (0.9931 : ℝ) ≤ D.re := by
    rw [hdec]
    simp only [Complex.add_re, Complex.ofReal_re]
    linarith
  have hBnonneg : 0 ≤ (N : ℝ) / 3 - 2 * (bb N - aa N) := by
    rw [length_eq_h8n4q hN0]
    have hsplit : (N : ℝ) = (N : ℝ) ^ (0.0001 : ℝ) * (N : ℝ) ^ (0.9999 : ℝ) := by
      rw [← Real.rpow_add hr]
      norm_num
    have hbase : ((3 : ℝ) ^ (10000 : ℕ)) ≤ (N : ℝ) := by exact_mod_cast hNbig'
    have hp := Real.rpow_le_rpow (by positivity : (0 : ℝ) ≤ (3 : ℝ) ^ (10000 : ℕ)) hbase
      (by norm_num : (0 : ℝ) ≤ 0.9999)
    have heq : ((3 : ℝ) ^ (10000 : ℕ)) ^ (0.9999 : ℝ) = 3 ^ (9999 : ℝ) := by
      rw [← Real.rpow_natCast (3 : ℝ) 10000, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3)]
      norm_num
    have h39 : (2 : ℝ) ≤ 3 ^ (9999 : ℝ) := by
      have h1 : (2 : ℝ) ≤ (3 : ℝ) ^ (1 : ℝ) := by rw [Real.rpow_one]; norm_num
      exact h1.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num))
    have hge2 : (2 : ℝ) ≤ (N : ℝ) ^ (0.9999 : ℝ) := by
      rw [heq] at hp
      exact h39.trans hp
    have hpow0 : 0 ≤ (N : ℝ) ^ (0.0001 : ℝ) := Real.rpow_nonneg hr.le _
    have hNge : 2 * (N : ℝ) ^ (0.0001 : ℝ) ≤ (N : ℝ) := by
      calc 2 * (N : ℝ) ^ (0.0001 : ℝ)
          ≤ (N : ℝ) ^ (0.9999 : ℝ) * (N : ℝ) ^ (0.0001 : ℝ) :=
            mul_le_mul_of_nonneg_right hge2 hpow0
        _ = (N : ℝ) ^ (0.0001 : ℝ) * (N : ℝ) ^ (0.9999 : ℝ) := by ring
        _ = (N : ℝ) := hsplit.symm
    have hdiv : 2 * ((N : ℝ) ^ (0.0001 : ℝ) / 3) ≤ (N : ℝ) / 3 := by
      have h := mul_le_mul_of_nonneg_left hNge (by norm_num : (0 : ℝ) ≤ (1 / 3 : ℝ))
      calc 2 * ((N : ℝ) ^ (0.0001 : ℝ) / 3)
          = (1 / 3 : ℝ) * (2 * (N : ℝ) ^ (0.0001 : ℝ)) := by ring
        _ ≤ (1 / 3 : ℝ) * (N : ℝ) := h
        _ = (N : ℝ) / 3 := by ring
    exact sub_nonneg.mpr hdiv
  have hmul2 : (29 / 100 : ℝ) * ((N : ℝ) / 3 - 2 * (bb N - aa N)) ≤
      S * ((N : ℝ) / 3 - 2 * (bb N - aa N)) :=
    mul_le_mul_of_nonneg_right hSmain hBnonneg
  have hDN : (N : ℝ) / 20 ≤ D.re := by
    rw [length_eq_h8n4q hN0] at hmul hmul2 hBnonneg
    have hstep : (29 / 100 : ℝ) * ((N : ℝ) / 3 - 2 * ((N : ℝ) ^ (0.0001 : ℝ) / 3)) ≤ S * A :=
      hmul2.trans hmul
    have hstep2 : S * A + ((N : ℝ) ^ (0.9931 : ℝ) * 0) - (N : ℝ) ^ (0.9931 : ℝ) ≤ D.re := by
      have := hreal
      linarith
    -- error terms bounded by linear margin using herrN and hlenN
    have hE1 : (N : ℝ) ^ (0.9931 : ℝ) ≤ (N : ℝ) / 1000 := by
      have h := herrN
      rw [Real.rpow_one] at h
      calc (N : ℝ) ^ (0.9931 : ℝ)
          = (1 / 1000 : ℝ) * (1000 * (N : ℝ) ^ (0.9931 : ℝ)) := by ring
        _ ≤ (1 / 1000 : ℝ) * (N : ℝ) :=
            mul_le_mul_of_nonneg_left h (by norm_num)
        _ = (N : ℝ) / 1000 := by ring
    have hE2 : (N : ℝ) ^ (0.0001 : ℝ) ≤ (N : ℝ) / 1000 := by
      have h := hlenN
      rw [Real.rpow_one] at h
      calc (N : ℝ) ^ (0.0001 : ℝ)
          = (1 / 1000 : ℝ) * (1000 * (N : ℝ) ^ (0.0001 : ℝ)) := by ring
        _ ≤ (1 / 1000 : ℝ) * (N : ℝ) :=
            mul_le_mul_of_nonneg_left h (by norm_num)
        _ = (N : ℝ) / 1000 := by ring
    have hL : (29 / 100 : ℝ) * ((N : ℝ) / 3 - 2 * ((N : ℝ) ^ (0.0001 : ℝ) / 3)) -
        (N : ℝ) ^ (0.9931 : ℝ) ≤ D.re := by
      have h1 := sub_le_sub_right hstep ((N : ℝ) ^ (0.9931 : ℝ))
      exact h1.trans hreal
    have hstep_exp : (29 / 100 : ℝ) * ((N : ℝ) / 3 - 2 * ((N : ℝ) ^ (0.0001 : ℝ) / 3)) -
        (N : ℝ) ^ (0.9931 : ℝ) = (29 / 300 : ℝ) * (N : ℝ) -
          (29 / 150 : ℝ) * (N : ℝ) ^ (0.0001 : ℝ) - (N : ℝ) ^ (0.9931 : ℝ) := by ring
    have hfin : (N : ℝ) / 20 ≤ (29 / 300 : ℝ) * (N : ℝ) -
          (29 / 150 : ℝ) * (N : ℝ) ^ (0.0001 : ℝ) - (N : ℝ) ^ (0.9931 : ℝ) := by
      have h1 : (29 / 150 : ℝ) * (N : ℝ) ^ (0.0001 : ℝ) ≤
          (29 / 150 : ℝ) * ((N : ℝ) / 1000) :=
        mul_le_mul_of_nonneg_left hE2 (by norm_num)
      have h2 : (N : ℝ) / 20 ≤ (29 / 300 : ℝ) * (N : ℝ) -
          (29 / 150 : ℝ) * ((N : ℝ) / 1000) - (N : ℝ) / 1000 := by
        have hnonneg : 0 ≤ ((29 / 300 : ℝ) - (29 / 150 : ℝ) / 1000 - 1 / 1000 - 1 / 20) *
            (N : ℝ) := mul_nonneg (by norm_num) hr.le
        have heq : (29 / 300 : ℝ) * (N : ℝ) - (29 / 150 : ℝ) * ((N : ℝ) / 1000) -
            (N : ℝ) / 1000 - (N : ℝ) / 20 =
            ((29 / 300 : ℝ) - (29 / 150 : ℝ) / 1000 - 1 / 1000 - 1 / 20) * (N : ℝ) := by ring
        have hnonneg' : 0 ≤ (29 / 300 : ℝ) * (N : ℝ) - (29 / 150 : ℝ) * ((N : ℝ) / 1000) -
            (N : ℝ) / 1000 - (N : ℝ) / 20 := by
          rw [heq]
          exact hnonneg
        exact sub_nonneg.mp hnonneg'
      have hA : (29 / 300 : ℝ) * (N : ℝ) - (29 / 150 : ℝ) * ((N : ℝ) / 1000) ≤
          (29 / 300 : ℝ) * (N : ℝ) - (29 / 150 : ℝ) * ((N : ℝ) ^ (0.0001 : ℝ)) :=
        sub_le_sub_left h1 ((29 / 300 : ℝ) * (N : ℝ))
      have hA' : (29 / 300 : ℝ) * (N : ℝ) - (29 / 150 : ℝ) * ((N : ℝ) / 1000) - (N : ℝ) / 1000 ≤
          (29 / 300 : ℝ) * (N : ℝ) - (29 / 150 : ℝ) * ((N : ℝ) ^ (0.0001 : ℝ)) -
            (N : ℝ) / 1000 :=
        sub_le_sub_right hA ((N : ℝ) / 1000)
      have hQ : (29 / 300 : ℝ) * (N : ℝ) - (29 / 150 : ℝ) * ((N : ℝ) ^ (0.0001 : ℝ)) -
            (N : ℝ) / 1000 ≤
          (29 / 300 : ℝ) * (N : ℝ) - (29 / 150 : ℝ) * ((N : ℝ) ^ (0.0001 : ℝ)) -
            (N : ℝ) ^ (0.9931 : ℝ) :=
        sub_le_sub_left hE1 ((29 / 300 : ℝ) * (N : ℝ) - (29 / 150 : ℝ) * ((N : ℝ) ^ (0.0001 : ℝ)))
      exact h2.trans (hA'.trans hQ)
    have hL2 : (29 / 300 : ℝ) * (N : ℝ) -
        (29 / 150 : ℝ) * (N : ℝ) ^ (0.0001 : ℝ) - (N : ℝ) ^ (0.9931 : ℝ) ≤ D.re := by
      rwa [hstep_exp] at hL
    exact hfin.trans hL2
  have hDnorm : D.re ≤ ‖D‖ := (le_abs_self D.re).trans (Complex.abs_re_le_norm D)
  have hDbound : ‖D‖ ≤ C * ((N : ℝ) / (N.totient : ℝ)) * N * (Real.log N) ^ (-(1 / 2) : ℝ) := by
    dsimp [D] at hb ⊢
    exact hb
  have hj0 : 0 < j := by omega
  have htot : ((N : ℝ) / (N.totient : ℝ)) = 2 := by
    have ht : N.totient = 2 ^ (j - 1) := by
      rw [hNdef, Nat.totient_prime_pow Nat.prime_two hj0]; simp
    have hN2 : (N : ℝ) = 2 * (2 ^ (j - 1) : ℕ) := by
      rw [hNdef]
      have : j = (j - 1) + 1 := by omega
      conv_lhs => rw [this]
      push_cast; ring
    rw [ht, hN2]
    have : ((2 ^ (j - 1) : ℕ) : ℝ) ≠ 0 := by positivity
    field_simp
  rw [htot] at hDbound
  have hL0 : 0 ≤ (Real.log N) ^ (-(1 / 2) : ℝ) := by
    apply Real.rpow_nonneg
    exact Real.log_nonneg (by exact_mod_cast hN1)
  have hLlt : (Real.log N) ^ (-(1 / 2) : ℝ) < 1 / (40 * (C + 1)) := by
    have h := hN3
    rw [hNdef]
    exact h
  have hCL : C * (Real.log N) ^ (-(1 / 2) : ℝ) < 1 / 40 := by
    have h1 : C * (Real.log N) ^ (-(1 / 2) : ℝ) ≤ (C + 1) * (Real.log N) ^ (-(1 / 2) : ℝ) :=
      mul_le_mul_of_nonneg_right (by linarith) hL0
    have h2 : (C + 1) * (Real.log N) ^ (-(1 / 2) : ℝ) < (C + 1) * (1 / (40 * (C + 1))) :=
      mul_lt_mul_of_pos_left hLlt (by linarith)
    have h3 : (C + 1) * (1 / (40 * (C + 1))) = 1 / 40 := by
      field_simp
    linarith
  have hCbig : C * 2 * N * (Real.log N) ^ (-(1 / 2) : ℝ) < (N : ℝ) / 20 := by
    have : C * 2 * N * (Real.log N) ^ (-(1 / 2) : ℝ) =
        2 * (N : ℝ) * (C * (Real.log N) ^ (-(1 / 2) : ℝ)) := by ring
    rw [this]
    have h := mul_lt_mul_of_pos_left hCL (show (0 : ℝ) < 2 * (N : ℝ) by positivity)
    linarith
  exact not_le_of_gt (lt_of_le_of_lt hDbound hCbig) (hDN.trans hDnorm)

#print axioms not_LEAF_major84_d5_nonprincipal_d3_estimate

end LeanLab.ExceptionalSet.OpusEXCS.D3Tail
