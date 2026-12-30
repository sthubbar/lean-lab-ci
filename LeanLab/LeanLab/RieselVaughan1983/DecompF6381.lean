import LeanLab.RieselVaughan1983.Decomp93
import LeanLab.RieselVaughan1983.Lemma4From393
import LeanLab.RieselVaughan1983.DecompF6381AuxV9n4c
import LeanLab.RieselVaughan1983.DecompF6381AuxK7q2
import LeanLab.task10053.S106SplitDecomp93Leaves

/-! Split of the weighted lower leaf `Decomp93.weighted_lower`.
Riesel and Vaughan 1983, Ark. Mat. 21, page 53 Lemma 4 and page 54,
with the constant brackets of page 47 equations 2.20 to 2.22.
The assembly below has no sorry; it uses the leaves via `lemma4_of`.
AI wrote the Lean code. Binary Goldbach is OPEN.
-/

namespace LeanLab.RieselVaughan1983.DecompF6381
open Real
open LeanLab.RieselVaughan1983.Decomp93
open LeanLab.RieselVaughan1983.Lemma4From393
open MeasureTheory Finset
open LeanLab.RieselVaughan1983.Lemma2
open LeanLab.RieselVaughan1983.Lemma3
noncomputable section

-- helper: log x <= (x-1)/sqrt x for x >= 1
private lemma f6381_log_le_sqrt_sub (x : ℝ) (hx : 1 ≤ x) :
    Real.log x ≤ Real.sqrt x - 1 / Real.sqrt x := by
  have hx0 : 0 < x := by linarith
  set y : ℝ := Real.sqrt x with hy
  have hy1 : 1 ≤ y := by rw [hy]; exact Real.one_le_sqrt.mpr hx
  have hy0 : 0 < y := by linarith
  have hsq : y ^ 2 = x := by rw [hy]; exact Real.sq_sqrt hx0.le
  have hlog : Real.log x = 2 * Real.log y := by
    rw [← hsq, Real.log_pow]; norm_num
  have hderiv : ∀ t ∈ Set.Ici (1 : ℝ),
      HasDerivAt (fun t : ℝ => t - t⁻¹ - 2 * Real.log t)
        (1 + (t ^ 2)⁻¹ - 2 * t⁻¹) t := by
    intro t ht
    have ht1 : (1 : ℝ) ≤ t := Set.mem_Ici.mp ht
    have ht0 : 0 < t := by linarith
    have h1 : HasDerivAt (fun t : ℝ => t) 1 t := hasDerivAt_id t
    have h2 : HasDerivAt (fun t : ℝ => t⁻¹) (-(t ^ 2)⁻¹) t := by
      simpa using hasDerivAt_inv ht0.ne'
    have h3 : HasDerivAt (fun t : ℝ => 2 * Real.log t) (2 * t⁻¹) t := by
      have := (hasDerivAt_log ht0.ne').const_mul 2
      simpa [mul_comm] using this
    convert (h1.sub h2).sub h3 using 1
    ring
  have hnonneg : ∀ t ∈ Set.Ici (1 : ℝ), 0 ≤ 1 + (t ^ 2)⁻¹ - 2 * t⁻¹ := by
    intro t ht
    have ht1 : (1 : ℝ) ≤ t := Set.mem_Ici.mp ht
    have ht0 : t ≠ 0 := by linarith
    have h : 1 + (t ^ 2)⁻¹ - 2 * t⁻¹ = (t - 1) ^ 2 / t ^ 2 := by
      field_simp
      ring
    rw [h]; positivity
  have hcont : ContinuousOn (fun t : ℝ => t - t⁻¹ - 2 * Real.log t) (Set.Ici (1 : ℝ)) := by
    apply ContinuousOn.sub
    · apply ContinuousOn.sub continuousOn_id
      exact continuousOn_inv₀.mono (fun t ht => by
        have ht1 : (1 : ℝ) ≤ t := Set.mem_Ici.mp ht
        exact ne_of_gt (by linarith))
    · exact (continuousOn_log.mono (fun t ht => by
        have ht1 : (1 : ℝ) ≤ t := Set.mem_Ici.mp ht
        exact ne_of_gt (by linarith))).const_mul 2
  have hmono : MonotoneOn (fun t : ℝ => t - t⁻¹ - 2 * Real.log t) (Set.Ici (1 : ℝ)) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici (1 : ℝ)) hcont
    · intro t ht
      rw [interior_Ici] at ht
      have ht1 : (1 : ℝ) ≤ t := le_of_lt (Set.mem_Ioi.mp ht)
      exact (hderiv t (Set.mem_Ici.mpr ht1)).hasDerivWithinAt
    · intro t ht
      rw [interior_Ici] at ht
      have ht1 : (1 : ℝ) ≤ t := le_of_lt (Set.mem_Ioi.mp ht)
      exact hnonneg t (Set.mem_Ici.mpr ht1)
  have h := hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hy1) hy1
  simp only at h
  have e1 : (1 : ℝ) - (1 : ℝ)⁻¹ - 2 * Real.log 1 = 0 := by simp
  rw [e1] at h
  rw [hlog]
  have e2 : y - y⁻¹ = y - 1 / y := by rw [inv_eq_one_div]
  rw [e2] at h
  linarith

private lemma f6381_a0Term_le_rpow (n : ℕ) (hn : 2 ≤ n) :
    a0Term n ≤ (n : ℝ) ^ (-(3 / 2 : ℝ)) := by
  have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  by_cases hp : n.Prime
  · have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
    have hn1' : (0 : ℝ) < (n : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith
    have hlog := f6381_log_le_sqrt_sub (n : ℝ) hn1
    unfold a0Term
    rw [if_pos hp]
    have hsqrt : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn0
    have hlog' : Real.log (n : ℝ) ≤ ((n : ℝ) - 1) / Real.sqrt (n : ℝ) := by
      have e : Real.sqrt (n : ℝ) - 1 / Real.sqrt (n : ℝ) =
          ((n : ℝ) - 1) / Real.sqrt (n : ℝ) := by
        have hs2 : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) :=
          Real.mul_self_sqrt hn0.le
        field_simp
        nlinarith [hs2]
      rwa [e] at hlog
    calc Real.log (n : ℝ) / ((n : ℝ) * ((n : ℝ) - 1))
        ≤ (((n : ℝ) - 1) / Real.sqrt (n : ℝ)) / ((n : ℝ) * ((n : ℝ) - 1)) := by
          exact div_le_div_of_nonneg_right hlog' (mul_pos hn0 hn1').le
      _ = 1 / ((n : ℝ) * Real.sqrt (n : ℝ)) := by
          field_simp
      _ = (n : ℝ) ^ (-(3 / 2 : ℝ)) := by
          rw [Real.rpow_neg hn0.le]
          have e : (n : ℝ) ^ (3 / 2 : ℝ) = (n : ℝ) * Real.sqrt (n : ℝ) := by
            rw [show (3 / 2 : ℝ) = (1 / 2 : ℝ) + 1 by norm_num,
              Real.rpow_add hn0, Real.rpow_one, Real.sqrt_eq_rpow]
            ring
          rw [e, one_div]
  · unfold a0Term
    rw [if_neg hp]
    exact Real.rpow_nonneg hn0.le _

private lemma f6381_tsum_nat_add_rpow_le (N : ℕ) (hN : 1 ≤ N) (s : ℝ) (hs : 1 < s) :
    (∑' k : ℕ, (((k + N + 1 : ℕ) : ℝ)) ^ (-s)) ≤
      ((N : ℝ) ^ (1 - s)) / (s - 1) := by
  have hs' : 0 < s := by linarith
  have hsummable : Summable (fun k : ℕ => (((k + N + 1 : ℕ) : ℝ)) ^ (-s)) := by
    have h := (Real.summable_nat_rpow.mpr (by linarith : -s < -1))
    have h2 := (summable_nat_add_iff (N + 1)).mpr h
    simpa [Nat.add_assoc] using h2
  have hpart : ∀ m : ℕ,
      (∑ k ∈ Finset.range m, (((k + N + 1 : ℕ) : ℝ)) ^ (-s)) ≤
        ((N : ℝ) ^ (1 - s)) / (s - 1) := by
    intro m
    have hanti : AntitoneOn (fun t : ℝ => t ^ (-s))
        (Set.Icc (N : ℝ) ((N : ℝ) + m)) := by
      intro x hx y hy hxy
      have hx0 : 0 < x := by
        have hN' : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
        linarith [hx.1]
      have hy0 : 0 < y := lt_of_lt_of_le hx0 hxy
      change y ^ (-s) ≤ x ^ (-s)
      rw [Real.rpow_neg hx0.le, Real.rpow_neg hy0.le]
      exact (inv_le_inv₀ (Real.rpow_pos_of_pos hy0 s) (Real.rpow_pos_of_pos hx0 s)).mpr
        (Real.rpow_le_rpow hx0.le hxy hs'.le)
    have h := hanti.sum_le_integral (x₀ := (N : ℝ)) (a := m)
    have hrewrite : (∑ k ∈ Finset.range m, (((k + N + 1 : ℕ) : ℝ)) ^ (-s)) =
        ∑ i ∈ Finset.range m, ((N : ℝ) + ((i + 1 : ℕ) : ℝ)) ^ (-s) := by
      apply Finset.sum_congr rfl
      intro i hi
      congr 1
      push_cast
      ring
    rw [hrewrite]
    refine h.trans ?_
    have hcont : ContinuousOn (fun x : ℝ => x ^ (-s))
        (Set.uIcc (N : ℝ) ((N : ℝ) + m)) := by
      apply continuousOn_id.rpow_const
      intro x hx
      have hN' : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
      have hx0 : 0 < x := by
        rw [Set.uIcc_of_le (by have := Nat.cast_nonneg m (α := ℝ); linarith)] at hx
        linarith [hx.1]
      exact Or.inl hx0.ne'
    have hint : IntervalIntegrable (fun x : ℝ => x ^ (-s)) volume (N : ℝ) ((N : ℝ) + m) :=
      hcont.intervalIntegrable
    have hnot : (0 : ℝ) ∉ Set.uIcc (N : ℝ) ((N : ℝ) + m) := by
      rw [Set.uIcc_of_le (by have := Nat.cast_nonneg m (α := ℝ); linarith)]
      intro hmem
      have hN' : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
      linarith [hmem.1]
    have hval := integral_rpow (a := (N : ℝ)) (b := (N : ℝ) + m) (r := -s)
      (Or.inr ⟨by linarith, by simpa using hnot⟩)
    rw [hval]
    have hs1 : 0 < s - 1 := by linarith
    have heq : (((N : ℝ) + m) ^ (-s + 1) - (N : ℝ) ^ (-s + 1)) / (-s + 1)
        = ((N : ℝ) ^ (1 - s) - ((N : ℝ) + m) ^ (1 - s)) / (s - 1) := by
      have h1 : -s + 1 = -(s - 1) := by ring
      have h2 : 1 - s = -(s - 1) := by ring
      have hs1ne : s - 1 ≠ 0 := hs1.ne'
      rw [h1, h2]
      field_simp [hs1ne]
      ring
    rw [heq]
    apply div_le_div_of_nonneg_right _ hs1.le
    have hpos : 0 ≤ ((N : ℝ) + m) ^ (1 - s) :=
      Real.rpow_nonneg (by positivity) _
    linarith

  have htend := hsummable.hasSum.tendsto_sum_nat
  exact le_of_tendsto htend (Filter.Eventually.of_forall hpart)

private lemma f6381_A0_le_two : A0 ≤ 2 := by
  have hsplit := a0Term_summable.sum_add_tsum_nat_add 2
  have h0 : a0Term 0 = 0 := by simp [a0Term]
  have h1 : a0Term 1 = 0 := by simp [a0Term]
  have hA0 : A0 = ∑' n : ℕ, a0Term n := A0_hasSum.tsum_eq.symm
  have hlead : (∑ n ∈ Finset.range 2, a0Term n) = 0 := by
    simp [Finset.sum_range_succ, h0, h1]
  have htail : ∑' k : ℕ, a0Term (k + 2) ≤
      ∑' k : ℕ, (((k + 2 : ℕ) : ℝ)) ^ (-(3 / 2 : ℝ)) := by
    have hs : Summable (fun k : ℕ => (((k + 2 : ℕ) : ℝ)) ^ (-(3 / 2 : ℝ))) := by
      have h := (Real.summable_nat_rpow.mpr (by norm_num : -(3 / 2 : ℝ) < -1))
      have h2 := (summable_nat_add_iff 2).mpr h
      simpa [Nat.add_assoc] using h2
    have hs2 : Summable (fun k : ℕ => a0Term (k + 2)) := by
      have := (summable_nat_add_iff 2).mpr a0Term_summable
      simpa using this
    exact hs2.tsum_le_tsum (fun k => f6381_a0Term_le_rpow (k + 2) (by omega)) hs
  have hint := f6381_tsum_nat_add_rpow_le 1 (by norm_num) (3 / 2 : ℝ) (by norm_num)
  have hint' : (∑' k : ℕ, (((k + 2 : ℕ) : ℝ)) ^ (-(3 / 2 : ℝ))) ≤ 2 := by
    have h := hint
    have e : (((1 : ℕ) : ℝ) ^ (1 - (3 / 2 : ℝ))) / ((3 / 2 : ℝ) - 1) = 2 := by norm_num
    rw [e] at h
    simpa [Nat.add_assoc] using h
  rw [hA0, ← hsplit, hlead, zero_add]
  exact htail.trans hint'

private lemma f6381_a2Term_two_le : a2Term 2 ≤ (1925 / 1000 : ℝ) := by
  have h := Real.log_two_lt_d9
  have h0 := Real.log_two_gt_d9
  unfold a2Term
  rw [if_pos Nat.prime_two]
  norm_num
  have hl0 : 0 ≤ Real.log 2 := by linarith
  have hsq : Real.log 2 ^ 2 ≤ ((0.6931471808 : ℝ)) ^ 2 :=
    (sq_le_sq₀ hl0 (by norm_num)).2 h.le
  nlinarith [hsq]

private lemma f6381_a2Term_three_le : a2Term 3 ≤ (155 / 100 : ℝ) := by
  have h := Real.log_three_lt_d9
  have h0 := Real.log_three_gt_d9
  unfold a2Term
  rw [if_pos Nat.prime_three]
  norm_num
  have hl0 : 0 ≤ Real.log 3 := by linarith
  have hsq : Real.log 3 ^ 2 ≤ ((1.0986122888 : ℝ)) ^ 2 :=
    (sq_le_sq₀ hl0 (by norm_num)).2 h.le
  nlinarith [hsq]

private lemma f6381_a2Term_five_le : a2Term 5 ≤ (101 / 100 : ℝ) := by
  have h := Real.log_five_lt_d9
  have h0 := Real.log_five_gt_d9
  unfold a2Term
  rw [if_pos Nat.prime_five]
  norm_num
  have hl0 : 0 ≤ Real.log 5 := by linarith
  have hsq : Real.log 5 ^ 2 ≤ ((1.6094379126 : ℝ)) ^ 2 :=
    (sq_le_sq₀ hl0 (by norm_num)).2 h.le
  nlinarith [hsq]

private lemma f6381_log_seven_lt : Real.log 7 ≤ (1959 / 1000 : ℝ) := by
  have hmul : Real.log 7 = Real.log (7 / 6) + Real.log 6 := by
    rw [← Real.log_mul (by norm_num) (by norm_num)]
    congr 1; norm_num
  have h67 : Real.log (7 / 6) ≤ 7 / 6 - 1 := by
    have hpos : (0 : ℝ) < 7 / 6 := by norm_num
    have := Real.log_le_sub_one_of_pos hpos
    linarith
  have h6 : Real.log 6 = Real.log 2 + Real.log 3 := by
    rw [show (6 : ℝ) = 2 * 3 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
  have h2 := Real.log_two_lt_d9
  have h3 := Real.log_three_lt_d9
  rw [hmul, h6]
  linarith

private lemma f6381_a2Term_seven_le : a2Term 7 ≤ (71 / 100 : ℝ) := by
  have h := f6381_log_seven_lt
  have h0 : (0 : ℝ) < Real.log 7 := Real.log_pos (by norm_num)
  unfold a2Term
  rw [if_pos Nat.prime_seven]
  norm_num
  have hl0 : 0 ≤ Real.log 7 := h0.le
  have hsq : Real.log 7 ^ 2 ≤ ((1959 / 1000 : ℝ)) ^ 2 :=
    (sq_le_sq₀ hl0 (by norm_num)).2 h
  nlinarith [hsq]

private lemma f6381_a2Term_small_sum_le_six :
    (∑ n ∈ Finset.range 9, a2Term n) ≤ 6 := by
  have h0 : a2Term 0 = 0 := by unfold a2Term; rw [if_neg (by decide)]
  have h1 : a2Term 1 = 0 := by unfold a2Term; rw [if_neg (by decide)]
  have h4 : a2Term 4 = 0 := by unfold a2Term; rw [if_neg (by decide)]
  have h6 : a2Term 6 = 0 := by unfold a2Term; rw [if_neg (by decide)]
  have h8 : a2Term 8 = 0 := by unfold a2Term; rw [if_neg (by decide)]
  have hsum : (∑ n ∈ Finset.range 9, a2Term n) =
      a2Term 0 + a2Term 1 + a2Term 2 + a2Term 3 + a2Term 4 + a2Term 5 +
        a2Term 6 + a2Term 7 + a2Term 8 := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    ring
  rw [hsum, h0, h1, h4, h6, h8]
  have h2 := f6381_a2Term_two_le
  have h3 := f6381_a2Term_three_le
  have h5 := f6381_a2Term_five_le
  have h7 := f6381_a2Term_seven_le
  have hnn2 : 0 ≤ a2Term 2 := a2Term_nonneg 2
  have hnn3 : 0 ≤ a2Term 3 := a2Term_nonneg 3
  have hnn5 : 0 ≤ a2Term 5 := a2Term_nonneg 5
  have hnn7 : 0 ≤ a2Term 7 := a2Term_nonneg 7
  linarith

private lemma f6381_A2_le_222 : A2 ≤ 222 := by
  have hA2 : A2 = ∑' n : ℕ, a2Term n := A2_hasSum.tsum_eq.symm
  have hsplit := a2Term_summable.sum_add_tsum_nat_add 9
  have htail : (∑' k : ℕ, a2Term (k + 9)) ≤ 216 := by
    have hs : Summable (fun k : ℕ => a2Term (k + 9)) := by
      have := (summable_nat_add_iff 9).mpr a2Term_summable
      simpa using this
    have hmaj : Summable (fun k : ℕ => 576 * (((k + 9 : ℕ) : ℝ)) ^ (-(5 / 3 : ℝ))) := by
      have h := (Real.summable_nat_rpow.mpr (by norm_num : -(5 / 3 : ℝ) < -1)).mul_left 576
      have h2 := (summable_nat_add_iff 9).mpr h
      simpa [Nat.add_assoc] using h2
    have hcomp : (∑' k : ℕ, a2Term (k + 9)) ≤
        ∑' k : ℕ, 576 * (((k + 9 : ℕ) : ℝ)) ^ (-(5 / 3 : ℝ)) := by
      apply hs.tsum_le_tsum
      · intro k
        exact a2Term_le (k + 9)
      · exact hmaj
    have hint := f6381_tsum_nat_add_rpow_le 8 (by norm_num) (5 / 3 : ℝ) (by norm_num)
    have h8 : (((8 : ℕ) : ℝ) ^ (1 - (5 / 3 : ℝ))) / ((5 / 3 : ℝ) - 1) = 3 / 8 := by
      have hpow : ((8 : ℕ) : ℝ) ^ (2 / 3 : ℝ) = 4 := by
        have e : ((8 : ℕ) : ℝ) = (2 : ℝ) ^ 3 := by norm_num
        rw [e, ← Real.rpow_natCast_mul (by positivity : (0 : ℝ) ≤ 2) 3 (2 / 3 : ℝ)]
        norm_num
      have e1 : 1 - (5 / 3 : ℝ) = -(2 / 3) := by norm_num
      have hbase : (0 : ℝ) ≤ ((8 : ℕ) : ℝ) := by positivity
      rw [e1, Real.rpow_neg hbase, hpow]
      norm_num
    have hbound : (∑' k : ℕ, 576 * (((k + 9 : ℕ) : ℝ)) ^ (-(5 / 3 : ℝ))) ≤ 216 := by
      rw [tsum_mul_left]
      rw [h8] at hint
      nlinarith [hint]
    exact hcomp.trans hbound
  rw [hA2, ← hsplit]
  have hsmall := f6381_a2Term_small_sum_le_six
  linarith

private lemma f6381_rpow_one_third_ge {p : ℕ} {r : ℝ} (hr0 : 0 ≤ r)
    (hr : r ^ 3 ≤ (p : ℝ)) : r ≤ (p : ℝ) ^ (1 / 3 : ℝ) := by
  have h := (Real.le_rpow_inv_iff_of_pos (x := r) (y := (p : ℝ)) (z := (3 : ℝ))
    hr0 (Nat.cast_nonneg p) (by norm_num : (0 : ℝ) < 3))
  rw [show (3 : ℝ)⁻¹ = (1 / 3 : ℝ) by norm_num] at h
  have h3 : r ^ (3 : ℝ) = r ^ 3 := Real.rpow_natCast r 3
  rw [h3] at h
  exact h.mpr hr

private lemma f6381_rpow_one_third_sq_ge {p : ℕ} {r : ℝ} (hr0 : 0 ≤ r)
    (hr : r ^ 3 ≤ (p : ℝ)) :
    r ^ 2 ≤ ((p : ℝ) ^ (1 / 3 : ℝ)) ^ 2 :=
  pow_le_pow_left₀ hr0 (f6381_rpow_one_third_ge hr0 hr) 2

private lemma f6381_localMass_two_ge : (168 / 100 : ℝ) ≤ localMass 2 := by
  have h4 : (158 / 100 : ℝ) ≤ ((4 : ℕ) : ℝ) ^ (1 / 3 : ℝ) := by
    apply f6381_rpow_one_third_ge (by norm_num)
    norm_num
  have h8 : ((8 : ℕ) : ℝ) ^ (1 / 3 : ℝ) = 2 := by
    have h := Real.pow_rpow_inv_natCast (x := (2 : ℝ)) (n := 3) (by positivity) (by norm_num)
    have e1 : ((8 : ℕ) : ℝ) = (2 : ℝ) ^ 3 := by norm_num
    have e2 : (1 / 3 : ℝ) = ((3 : ℕ) : ℝ)⁻¹ := by norm_num
    rw [e1, e2]
    exact h
  unfold localMass mass
  rw [show (2 : ℕ) ^ 2 = 4 by norm_num, show (2 : ℕ) ^ 3 = 8 by norm_num]
  rw [g_two, g_four, g_eight, h8]
  norm_num
  nlinarith [h4]

private lemma f6381_localMass_three_ge : (512 / 100 : ℝ) ≤ localMass 3 := by
  have h1 : (144 / 100 : ℝ) ≤ ((3 : ℕ) : ℝ) ^ (1 / 3 : ℝ) := by
    apply f6381_rpow_one_third_ge (by norm_num)
    norm_num
  have h1sq : ((144 / 100 : ℝ)) ^ 2 ≤
      (((3 : ℕ) : ℝ) ^ (1 / 3 : ℝ)) ^ 2 :=
    pow_le_pow_left₀ (by norm_num) h1 2
  have hsq0 : (0 : ℝ) ≤ ((3 : ℕ) : ℝ) ^ (1 / 3 : ℝ) :=
    Real.rpow_nonneg (by positivity) _
  unfold localMass mass
  rw [g_odd_prime 3 Nat.prime_three (by norm_num),
    g_odd_prime_sq 3 Nat.prime_three (by norm_num),
    g_odd_prime_cube 3 Nat.prime_three (by norm_num)]
  rw [root_pow 3 2, root_pow 3 3, root_cube 3]
  norm_num
  nlinarith [h1, h1sq, hsq0]

private lemma f6381_localMass_five_ge : (124 / 100 : ℝ) ≤ localMass 5 := by
  have h1 : (170 / 100 : ℝ) ≤ ((5 : ℕ) : ℝ) ^ (1 / 3 : ℝ) := by
    apply f6381_rpow_one_third_ge (by norm_num)
    norm_num
  have h1sq : ((170 / 100 : ℝ)) ^ 2 ≤
      (((5 : ℕ) : ℝ) ^ (1 / 3 : ℝ)) ^ 2 :=
    pow_le_pow_left₀ (by norm_num) h1 2
  have hsq0 : (0 : ℝ) ≤ ((5 : ℕ) : ℝ) ^ (1 / 3 : ℝ) :=
    Real.rpow_nonneg (by positivity) _
  unfold localMass mass
  rw [g_odd_prime 5 Nat.prime_five (by norm_num),
    g_odd_prime_sq 5 Nat.prime_five (by norm_num),
    g_odd_prime_cube 5 Nat.prime_five (by norm_num)]
  rw [root_pow 5 2, root_pow 5 3, root_cube 5]
  norm_num
  nlinarith [h1, h1sq, hsq0]

private lemma f6381_localMass_seven_ge : (61 / 100 : ℝ) ≤ localMass 7 := by
  have h1 : (191 / 100 : ℝ) ≤ ((7 : ℕ) : ℝ) ^ (1 / 3 : ℝ) := by
    apply f6381_rpow_one_third_ge (by norm_num)
    norm_num
  have h1sq : ((191 / 100 : ℝ)) ^ 2 ≤
      (((7 : ℕ) : ℝ) ^ (1 / 3 : ℝ)) ^ 2 :=
    pow_le_pow_left₀ (by norm_num) h1 2
  have hsq0 : (0 : ℝ) ≤ ((7 : ℕ) : ℝ) ^ (1 / 3 : ℝ) :=
    Real.rpow_nonneg (by positivity) _
  unfold localMass mass
  rw [g_odd_prime 7 Nat.prime_seven (by norm_num),
    g_odd_prime_sq 7 Nat.prime_seven (by norm_num),
    g_odd_prime_cube 7 Nat.prime_seven (by norm_num)]
  rw [root_pow 7 2, root_pow 7 3, root_cube 7]
  norm_num
  nlinarith [h1, h1sq, hsq0]

private lemma f6381_H_eq_tsum_mass : H (-(1 / 3 : ℝ)) = ∑' n : ℕ, mass n := by
  simp [H, mass]

private lemma f6381_H_ge_55 : (55 : ℝ) ≤ H (-(1 / 3 : ℝ)) := by
  have hsmooth := smooth_mass_hasSum 8
  have hind := (hasSum_subtype_iff_indicator
    (f := mass) (s := (((8 : ℕ).smoothNumbers : Set ℕ)))).mp hsmooth
  have hle : (∑' n : ℕ, ((8 : ℕ).smoothNumbers : Set ℕ).indicator mass n) ≤
      ∑' n : ℕ, mass n :=
    hind.summable.tsum_le_tsum (fun n => by
      by_cases h : n ∈ ((8 : ℕ).smoothNumbers : Set ℕ)
      · rw [Set.indicator_of_mem h]
      · rw [Set.indicator_of_notMem h]
        exact mass_nonneg n) mass_summable
  rw [hind.tsum_eq] at hle
  rw [f6381_H_eq_tsum_mass]
  have hpb : (8 : ℕ).primesBelow = {2, 3, 5, 7} := by decide
  have hprod : (55 : ℝ) ≤ ∏ p ∈ (8 : ℕ).primesBelow, (1 + localMass p) := by
    rw [hpb]
    rw [Finset.prod_insert (by decide : (2 : ℕ) ∉ ({3, 5, 7} : Finset ℕ)),
      Finset.prod_insert (by decide : (3 : ℕ) ∉ ({5, 7} : Finset ℕ)),
      Finset.prod_insert (by decide : (5 : ℕ) ∉ ({7} : Finset ℕ)),
      Finset.prod_singleton]
    have h2 : (268 / 100 : ℝ) ≤ 1 + localMass 2 := by linarith [f6381_localMass_two_ge]
    have h3 : (612 / 100 : ℝ) ≤ 1 + localMass 3 := by linarith [f6381_localMass_three_ge]
    have h5 : (224 / 100 : ℝ) ≤ 1 + localMass 5 := by linarith [f6381_localMass_five_ge]
    have h7 : (161 / 100 : ℝ) ≤ 1 + localMass 7 := by linarith [f6381_localMass_seven_ge]
    have h2n : 0 ≤ 1 + localMass 2 := by linarith [localMass_nonneg 2]
    have h3n : 0 ≤ 1 + localMass 3 := by linarith [localMass_nonneg 3]
    have h5n : 0 ≤ 1 + localMass 5 := by linarith [localMass_nonneg 5]
    have h7n : 0 ≤ 1 + localMass 7 := by linarith [localMass_nonneg 7]
    have hp57 : (224 / 100 : ℝ) * (161 / 100) ≤
        (1 + localMass 5) * (1 + localMass 7) :=
      mul_le_mul h5 h7 (by norm_num) h5n
    have hp357 : (612 / 100 : ℝ) * ((224 / 100 : ℝ) * (161 / 100)) ≤
        (1 + localMass 3) * ((1 + localMass 5) * (1 + localMass 7)) :=
      mul_le_mul h3 hp57 (by norm_num) h3n
    have hpall : (268 / 100 : ℝ) * ((612 / 100 : ℝ) * ((224 / 100 : ℝ) * (161 / 100))) ≤
        (1 + localMass 2) * ((1 + localMass 3) * ((1 + localMass 5) * (1 + localMass 7))) :=
      mul_le_mul h2 hp357 (by norm_num) h2n
    norm_num at hpall ⊢
    linarith [hpall]
  exact hprod.trans hle

private lemma f6381_A3_le : A3 ≤ 11034 / 1000 := by
  have hA0 := f6381_A0_le_two
  have hgl := gamma_gt_sharp
  have hgu := gamma_lt
  have hA1 : A1 = Real.log 2 / 2 + 2 * A0 := rfl
  have hl2 := Real.log_two_lt_d9
  unfold A3
  rw [hA1]
  linarith

private lemma f6381_A3_nonneg : 0 ≤ A3 := by
  have hgl := gamma_gt_sharp
  have hA1 := A1_pos
  unfold A3
  linarith

private lemma f6381_A3_sq_div_le : A3 ^ 2 / 4 ≤ 3044 / 100 := by
  have hA3 := f6381_A3_le
  have h0 := f6381_A3_nonneg
  norm_num at hA3 ⊢
  nlinarith [hA3, h0]

private lemma f6381_abs_A4_le : |A4| ≤ 300 := by
  have hA3n := f6381_A3_nonneg
  have hA2 := f6381_A2_le_222
  have hA2n : 0 ≤ A2 := A2_nonneg
  have hgl := gamma_gt_sharp
  have hgu := gamma_lt
  have hb := LeanLab.RieselVaughan1983.StieltjesCert.stieltjes1_bounds
  have hA3sq := f6381_A3_sq_div_le
  have hl2 := Real.log_two_lt_d9
  have hl20 := Real.log_two_gt_d9
  have hg0 : 0 ≤ eulerMascheroniConstant := by linarith
  have hlsq : Real.log 2 ^ 2 / 4 ≤ 121 / 1000 := by nlinarith [hl2, hl20]
  have hsqA3 : 0 ≤ A3 ^ 2 / 4 := by positivity
  have hlsq0 : 0 ≤ Real.log 2 ^ 2 / 4 := by positivity
  have h2g : 2 * eulerMascheroniConstant ^ 2 ≤ 685 / 1000 := by nlinarith [hgl, hgu, hg0]
  have h2g0 : 0 ≤ 2 * eulerMascheroniConstant ^ 2 := by positivity
  have h4g1_lo : 4 * (7 / 100 : ℝ) ≤ -(4 * stieltjes1) := by linarith [hb.2]
  have h4g1_hi : -(4 * stieltjes1) ≤ 4 * (729 / 10000 : ℝ) := by linarith [hb.1]
  rw [abs_le]
  constructor
  · unfold A4
    nlinarith [hsqA3, hA2, h2g, h4g1_lo, hlsq0]
  · unfold A4
    nlinarith [hA3sq, hA2, hA2n, h2g0, h4g1_hi, hlsq]

private lemma f6381_A5_lower : (350 : ℝ) ≤ (3 / 2) * A5 := by
  have hH := f6381_H_ge_55
  have ht := LeanLab.ChenExplicit.twinC_ge_065
  have hCt : (13 / 10 : ℝ) ≤ Ctw := by
    unfold Ctw
    linarith
  have hH0 : (0 : ℝ) ≤ H (-(1 / 3 : ℝ)) := by linarith
  have hCt0 : (0 : ℝ) ≤ Ctw := by linarith
  have hprod : (13 / 10 : ℝ) * 55 ≤ Ctw * H (-(1 / 3 : ℝ)) :=
    mul_le_mul hCt hH (by norm_num) hCt0
  unfold A5
  nlinarith [hprod]

private lemma f6381_A4_slack : |A4| + 2 ≤ (3 / 2) * A5 := by
  have hb := f6381_abs_A4_le
  have hA := f6381_A5_lower
  linarith


private lemma f6381_sum_from_zero (f : ℕ → ℝ) (hf : f 0 = 0) (x : ℝ) :
    ∑ q ∈ Icc 0 ⌊x⌋₊, f q = ∑ q ∈ Icc 1 ⌊x⌋₊, f q := by
  rw [Icc_eq_cons_Ioc (Nat.zero_le _), sum_cons, hf, zero_add,
    ← Icc_add_one_left_eq_Ioc]
  rfl

private lemma f6381_kernel_hasDerivAt (z t : ℝ) (hz : 1 ≤ z) (ht : t ∈ Set.Icc 1 z) :
    HasDerivAt (fun u : ℝ => z / (z + u)) (-z / (z + t) ^ 2) t := by
  have hzt : z + t ≠ 0 := by linarith [ht.1]
  have h := (hasDerivAt_const t z).div ((hasDerivAt_const t z).add (hasDerivAt_id t)) hzt
  change HasDerivAt (fun u : ℝ => z / (z + u))
    ((0 * (z + t) - z * (0 + 1)) / (z + t) ^ 2) t at h
  simpa only [zero_mul, zero_add, mul_one, zero_sub] using h

private lemma f6381_kernel_deriv_integrable (z : ℝ) (hz : 1 ≤ z) :
    IntegrableOn (deriv (fun u : ℝ => z / (z + u))) (Set.Icc 1 z) := by
  have hc : ContinuousOn (fun t : ℝ => -z / (z + t) ^ 2) (Set.Icc 1 z) := by
    apply continuousOn_const.div ((continuousOn_const.add continuousOn_id).pow 2)
    intro t ht
    exact pow_ne_zero 2 (by linarith [ht.1] : z + t ≠ 0)
  have hi : IntegrableOn (fun t : ℝ => -z / (z + t) ^ 2) (Set.Icc 1 z) :=
    hc.integrableOn_compact isCompact_Icc
  apply hi.congr
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  exact (f6381_kernel_hasDerivAt z t hz ht).deriv.symm

/-- The exact identity displayed before equation 3.15. -/
private theorem f6381_S2_partial_summation (z : ℝ) (hz : 1 ≤ z) :
    S2 z = S z / 2 + ∫ u in Set.Ioc 1 z, z * S u / (z + u) ^ 2 := by
  have hz0 : 0 < z := by linarith
  have h := sum_mul_eq_sub_integral_mul₀ (fun q => sieveCoeff q) (by simp) z
    (fun t ht => (f6381_kernel_hasDerivAt z t hz ht).differentiableAt)
    (f6381_kernel_deriv_integrable z hz)
  have hleft : (∑ q ∈ Icc 0 ⌊z⌋₊, (z / (z + (q : ℝ))) * sieveCoeff q) = S2 z := by
    rw [f6381_sum_from_zero _ (by simp)]
    apply sum_congr rfl
    intro q hq
    have hden : z + (q : ℝ) ≠ 0 := by positivity
    field_simp
    <;> ring
  have hright : (∫ t in Set.Ioc 1 z,
      deriv (fun u : ℝ => z / (z + u)) t * ∑ q ∈ Icc 0 ⌊t⌋₊, sieveCoeff q) =
      -(∫ t in Set.Ioc 1 z, z * S t / (z + t) ^ 2) := by
    rw [← integral_neg]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    rw [(f6381_kernel_hasDerivAt z t hz ⟨ht.1.le, ht.2⟩).deriv, f6381_sum_from_zero _ (by simp)]
    unfold S
    ring
  rw [hleft, f6381_sum_from_zero _ (by simp), hright] at h
  have he : z / (z + z) = (1 / 2 : ℝ) := by field_simp; ring
  rw [he] at h
  simpa only [S, div_eq_mul_inv, one_mul, mul_comm, sub_neg_eq_add] using h

private lemma f6381_A5_pos : 0 < A5 := by
  unfold A5
  have h := one_le_H
  have hC := Ctw_pos
  positivity

private lemma f6381_kernel_continuousOn (z : ℝ) (hz : 1 ≤ z) :
    ContinuousOn (fun u : ℝ => z / (z + u) ^ 2) (Set.Icc 1 z) := by
  apply continuousOn_const.div ((continuousOn_const.add continuousOn_id).pow 2)
  intro u hu
  exact pow_ne_zero 2 (by linarith [hu.1] : z + u ≠ 0)

private lemma f6381_kernel_S_integrable (z : ℝ) (hz : 1 ≤ z) :
    IntegrableOn (fun u : ℝ => z * S u / (z + u) ^ 2) (Set.Icc 1 z) := by
  have hk : IntegrableOn (fun u : ℝ => z / (z + u) ^ 2) (Set.Icc 1 z) :=
    (f6381_kernel_continuousOn z hz).integrableOn_compact isCompact_Icc
  have h := integrableOn_mul_sum_Icc (fun q => sieveCoeff q) (m := 1)
    (by norm_num : (0 : ℝ) ≤ 1) hk
  convert h using 1
  funext u
  unfold S
  ring

private lemma f6381_M_continuousOn (z : ℝ) : ContinuousOn M (Set.Icc 1 z) := by
  have hl : ContinuousOn Real.log (Set.Icc 1 z) := by
    apply Real.continuousOn_log.mono
    intro u hu
    simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
    linarith [hu.1]
  change ContinuousOn (fun u : ℝ => Real.log u ^ 2 + A3 * Real.log u + A4) (Set.Icc 1 z)
  exact ((hl.pow 2).add (continuousOn_const.mul hl)).add continuousOn_const

private lemma f6381_kernel_M_integrable (z : ℝ) (hz : 1 ≤ z) :
    IntegrableOn (fun u : ℝ => z * M u / (z + u) ^ 2) (Set.Icc 1 z) := by
  have h : ContinuousOn (fun u : ℝ => z / (z + u) ^ 2 * M u) (Set.Icc 1 z) :=
    (f6381_kernel_continuousOn z hz).mul (f6381_M_continuousOn z)
  have hi : IntegrableOn (fun u : ℝ => z / (z + u) ^ 2 * M u) (Set.Icc 1 z) :=
    h.integrableOn_compact isCompact_Icc
  convert hi using 1
  funext u
  ring

private lemma f6381_kernel_D_integrable (z : ℝ) (hz : 1 ≤ z) :
    IntegrableOn (fun u : ℝ => z * (2 * Ctw * S u - M u) / (z + u) ^ 2) (Set.Icc 1 z) := by
  have h := ((f6381_kernel_S_integrable z hz).const_mul (2 * Ctw)).sub (f6381_kernel_M_integrable z hz)
  apply h.congr
  filter_upwards [] with u
  dsimp
  ring

private lemma f6381_error_decomposition (z : ℝ) (hz : 1 ≤ z) :
    2 * Ctw * S2 z - M z / 2 - (∫ u in Set.Ioc 1 z, z * M u / (z + u) ^ 2) =
      (2 * Ctw * S z - M z) / 2 + ∫ u in Set.Ioc 1 z, z * (2 * Ctw * S u - M u) / (z + u) ^ 2 := by
  have hS := f6381_S2_partial_summation z hz
  have he : (∫ u in Set.Ioc 1 z, z * (2 * Ctw * S u - M u) / (z + u) ^ 2) =
      (2 * Ctw) * (∫ u in Set.Ioc 1 z, z * S u / (z + u) ^ 2) -
        (∫ u in Set.Ioc 1 z, z * M u / (z + u) ^ 2) := by
    have hfun : (fun u : ℝ => z * (2 * Ctw * S u - M u) / (z + u) ^ 2) =
        (fun u => (2 * Ctw) * (z * S u / (z + u) ^ 2) - z * M u / (z + u) ^ 2) := by
      funext u; ring
    have his : IntegrableOn (fun u : ℝ => (2 * Ctw) * (z * S u / (z + u) ^ 2))
        (Set.Icc 1 z) := (f6381_kernel_S_integrable z hz).const_mul (2 * Ctw)
    rw [hfun, integral_sub
      (his.mono_set Set.Ioc_subset_Icc_self)
      ((f6381_kernel_M_integrable z hz).mono_set Set.Ioc_subset_Icc_self), integral_const_mul]
  rw [he, hS]
  ring

private lemma f6381_power_integral (z : ℝ) (hz : 1 ≤ z) :
    (∫ u in Set.Ioc 1 z, u ^ (-(1 / 3 : ℝ))) =
      3 / 2 * ((z : ℝ) ^ (2 / 3 : ℝ) - 1) := by
  rw [← intervalIntegral.integral_of_le hz, integral_rpow (Or.inl (by norm_num : (-1 : ℝ) < -(1 / 3 : ℝ)))]
  norm_num
  ring

private lemma f6381_kernel_error_bound (z u : ℝ) (hz : 1 ≤ z) (hu : u ∈ Set.Icc 1 z) :
    |z * (2 * Ctw * S u - M u) / (z + u) ^ 2| ≤ (A5 / z) * u ^ (-(1 / 3 : ℝ)) := by
  have hz0 : 0 < z := by linarith
  have hu0 : 0 < u := by linarith [hu.1]
  have hD : |2 * Ctw * S u - M u| ≤ A5 * u ^ (-(1 / 3 : ℝ)) := by
    simpa only [M, sub_add_eq_sub_sub] using (lemma2_unconditional u hu.1).le
  have hk : z / (z + u) ^ 2 ≤ 1 / z := by
    apply (div_le_div_iff₀ (by positivity) hz0).mpr
    nlinarith
  rw [abs_div, abs_mul, abs_of_pos hz0, abs_of_nonneg (sq_nonneg (z + u))]
  calc _ = (z / (z + u) ^ 2) * |2 * Ctw * S u - M u| := by ring
    _ ≤ (1 / z) * (A5 * u ^ (-(1 / 3 : ℝ))) :=
      mul_le_mul hk hD (abs_nonneg _) (by positivity)
    _ = _ := by ring

private lemma f6381_kernel_error_integral_le (z : ℝ) (hz : 1 ≤ z) :
    |∫ u in Set.Ioc 1 z, z * (2 * Ctw * S u - M u) / (z + u) ^ 2| ≤
      A5 / z * (3 / 2 * (z ^ (2 / 3 : ℝ) - 1)) := by
  have hc : ContinuousOn (fun u : ℝ => (A5 / z) * u ^ (-(1 / 3 : ℝ))) (Set.Icc 1 z) := by
    apply continuousOn_const.mul
    apply continuousOn_id.rpow_const
    intro u hu
    exact Or.inl (by change u ≠ 0; linarith [hu.1])
  have hi : IntegrableOn (fun u : ℝ => (A5 / z) * u ^ (-(1 / 3 : ℝ))) (Set.Ioc 1 z) :=
    (hc.integrableOn_compact isCompact_Icc).mono_set Set.Ioc_subset_Icc_self
  have hd := ((f6381_kernel_D_integrable z hz).mono_set Set.Ioc_subset_Icc_self).norm
  calc _ ≤ ∫ u in Set.Ioc 1 z, |z * (2 * Ctw * S u - M u) / (z + u) ^ 2| :=
        abs_integral_le_integral_abs
    _ ≤ ∫ u in Set.Ioc 1 z, (A5 / z) * u ^ (-(1 / 3 : ℝ)) := by
        apply integral_mono_ae (by simpa only [Real.norm_eq_abs] using hd) hi
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
        exact f6381_kernel_error_bound z u hz ⟨hu.1.le, hu.2⟩
    _ = _ := by rw [integral_const_mul, f6381_power_integral z hz]

/-- Equation 3.16. -/
private theorem f6381_eq316 (z : ℝ) (hz : 1 ≤ z) :
    |2 * Ctw * S2 z - M z / 2 - (∫ u in Set.Ioc 1 z, z * M u / (z + u) ^ 2)| <
      2 * A5 * z ^ (-(1 / 3 : ℝ)) - (3 / 2) * (A5 / z) := by
  have hz0 : 0 < z := by linarith
  have hD : |2 * Ctw * S z - M z| < A5 * z ^ (-(1 / 3 : ℝ)) := by
    simpa only [M, sub_add_eq_sub_sub] using lemma2_unconditional z hz
  have hp : z ^ (2 / 3 : ℝ) / z = z ^ (-(1 / 3 : ℝ)) := by
    calc z ^ (2 / 3 : ℝ) / z = z ^ (2 / 3 : ℝ) / z ^ (1 : ℝ) := by rw [Real.rpow_one]
      _ = z ^ ((2 / 3 : ℝ) - 1) := (Real.rpow_sub hz0 _ _).symm
      _ = _ := by norm_num
  rw [f6381_error_decomposition z hz]
  calc _ ≤ |(2 * Ctw * S z - M z) / 2| + |∫ u in Set.Ioc 1 z, z * (2 * Ctw * S u - M u) / (z + u) ^ 2| := abs_add_le _ _
    _ < A5 * z ^ (-(1 / 3 : ℝ)) / 2 +
        A5 / z * (3 / 2 * (z ^ (2 / 3 : ℝ) - 1)) := by
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      exact add_lt_add_of_lt_of_le (div_lt_div_of_pos_right hD (by norm_num)) (f6381_kernel_error_integral_le z hz)
    _ = 2 * A5 * z ^ (-(1 / 3 : ℝ)) - (3 / 2) * (A5 / z) := by
      have he : A5 / z * (3 / 2 * (z ^ (2 / 3 : ℝ) - 1)) =
          3 / 2 * A5 * z ^ (-(1 / 3 : ℝ)) - 3 / 2 * A5 / z := by
        rw [← hp]; ring
      have he2 : A5 * z ^ (-(1 / 3 : ℝ)) / 2 +
          (3 / 2 * A5 * z ^ (-(1 / 3 : ℝ)) - 3 / 2 * A5 / z) =
          2 * A5 * z ^ (-(1 / 3 : ℝ)) - (3 / 2) * (A5 / z) := by ring
      rw [he, he2]

private theorem f6381_parts_identity (z : ℝ) (hz : 1 ≤ z) :
    M z / 2 + (∫ u in Set.Ioc 1 z, z * M u / (z + u) ^ 2) =
      z * A4 / (z + 1) + (∫ u in Set.Ioc 1 z, 2 * z * log u / (u * (z + u))) +
        (∫ u in Set.Ioc 1 z, z * A3 / (u * (z + u))) := by
  have hz0 : 0 < z := by linarith
  have hpos : ∀ u ∈ Set.uIcc 1 z, 0 < u := by
    intro u hu; rw [Set.uIcc_of_le hz] at hu; linarith [hu.1]
  have hMd : ∀ u ∈ Set.uIcc 1 z,
      HasDerivAt M (2 * log u * u⁻¹ + A3 * u⁻¹) u := by
    intro u hu
    have hu0 := hpos u hu
    have h := (((hasDerivAt_log hu0.ne').pow 2).add
      ((hasDerivAt_log hu0.ne').const_mul A3)).add_const A4
    have hfun : M = fun y => log y ^ 2 + A3 * log y + A4 := by
      funext y; rfl
    rw [hfun]
    convert h using 1
    push_cast
    ring
  have hvd : ∀ u ∈ Set.uIcc 1 z,
      HasDerivAt (fun u => -(z / (z + u))) (z / (z + u) ^ 2) u := by
    intro u hu
    rw [Set.uIcc_of_le hz] at hu
    have := (f6381_kernel_hasDerivAt z u hz hu).neg
    convert this using 1
    ring
  have hc1 : ContinuousOn (fun u : ℝ => 2 * log u * u⁻¹ + A3 * u⁻¹) (Set.uIcc 1 z) := by
    apply continuousOn_of_forall_continuousAt
    intro u hu
    have hu0 := (hpos u hu).ne'
    fun_prop (disch := exact hu0)
  have hc2 : ContinuousOn (fun u : ℝ => z / (z + u) ^ 2) (Set.uIcc 1 z) := by
    apply continuousOn_of_forall_continuousAt
    intro u hu
    have hu0 : (z + u) ^ 2 ≠ 0 := by have := hpos u hu; positivity
    fun_prop (disch := exact hu0)
  have hc3 : ContinuousOn (fun u : ℝ => 2 * z * log u / (u * (z + u))) (Set.uIcc 1 z) := by
    apply continuousOn_of_forall_continuousAt
    intro u hu
    have hu1 := (hpos u hu).ne'
    have hu0 : u * (z + u) ≠ 0 := by have := hpos u hu; positivity
    fun_prop (disch := assumption)
  have hc4 : ContinuousOn (fun u : ℝ => z * A3 / (u * (z + u))) (Set.uIcc 1 z) := by
    apply continuousOn_of_forall_continuousAt
    intro u hu
    have hu0 : u * (z + u) ≠ 0 := by have := hpos u hu; positivity
    fun_prop (disch := exact hu0)
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hMd hvd
    hc1.intervalIntegrable hc2.intervalIntegrable
  simp only [← intervalIntegral.integral_of_le hz]
  have e1 : (∫ u in (1 : ℝ)..z, z * M u / (z + u) ^ 2) =
      ∫ u in (1 : ℝ)..z, M u * (z / (z + u) ^ 2) := by
    congr 1; funext u; ring
  have e2 : (∫ u in (1 : ℝ)..z, (2 * log u * u⁻¹ + A3 * u⁻¹) * -(z / (z + u))) =
      -((∫ u in (1 : ℝ)..z, 2 * z * log u / (u * (z + u))) +
        ∫ u in (1 : ℝ)..z, z * A3 / (u * (z + u))) := by
    rw [← intervalIntegral.integral_add hc3.intervalIntegrable hc4.intervalIntegrable,
      ← intervalIntegral.integral_neg]
    congr 1; funext u; simp only [div_eq_mul_inv, mul_inv]; ring
  have hM1 : M 1 = A4 := by
    show log 1 ^ 2 + A3 * log 1 + A4 = A4
    simp
  have hzz : z / (z + z) = 1 / 2 := by field_simp; ring
  rw [e1, hibp, e2, hM1, hzz]
  ring

/-- Riesel and Vaughan 1983 page 53, the elementary integral of z A3 / (u (z+u))
over 1 < u ≤ z, equal to A3 times log z - log 2 + log (1 + 1/z). PROVED. -/
private theorem f6381_a3_integral (z : ℝ) (hz : 1 ≤ z) :
    (∫ u in Set.Ioc 1 z, z * A3 / (u * (z + u))) =
      A3 * (log z - log 2 + log (1 + 1 / z)) := by
  have hz0 : 0 < z := by linarith
  rw [← intervalIntegral.integral_of_le hz]
  have hcongr : Set.EqOn (fun u : ℝ => z * A3 / (u * (z + u)))
      (fun u => A3 * (u⁻¹ - (z + u)⁻¹)) (Set.uIcc 1 z) := by
    intro u hu
    rw [Set.uIcc_of_le hz] at hu
    have hu0 : 0 < u := by linarith [hu.1]
    have hzu : 0 < z + u := by linarith
    simp only
    field_simp
    ring
  rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const_mul]
  have hi1 : IntervalIntegrable (fun u : ℝ => u⁻¹) volume 1 z := by
    apply intervalIntegral.intervalIntegrable_inv
    · intro u hu; rw [Set.uIcc_of_le hz] at hu; linarith [hu.1]
    · exact continuousOn_id
  have hi2 : IntervalIntegrable (fun u : ℝ => (z + u)⁻¹) volume 1 z := by
    apply intervalIntegral.intervalIntegrable_inv
    · intro u hu; rw [Set.uIcc_of_le hz] at hu; linarith [hu.1]
    · exact (continuousOn_const.add continuousOn_id)
  rw [intervalIntegral.integral_sub hi1 hi2, integral_inv_of_pos one_pos hz0,
    intervalIntegral.integral_comp_add_left (fun u : ℝ => u⁻¹) z,
    integral_inv_of_pos (by linarith) (by linarith)]
  have h1 : (1 : ℝ) + 1 / z = (z + 1) / z := by field_simp
  rw [h1, div_one, log_div (by linarith) hz0.ne', log_div (by linarith) (by linarith),
    show z + z = 2 * z by ring, log_mul (by norm_num) hz0.ne']
  ring


/-- Page 53, partial fraction z / (u (z+u)) = 1/u - 1/(z+u) under the integral,
with integrability of both pieces on 1 < u ≤ z. PROVED. -/
private theorem f6381_s143_partial_fraction_split (z : ℝ) (hz : 1 ≤ z) :
    (∫ u in Set.Ioc 1 z, 2 * z * log u / (u * (z + u))) =
      2 * (∫ u in Set.Ioc 1 z, log u / u) - 2 * (∫ u in Set.Ioc 1 z, log u / (z + u)) := by
  simp only [← intervalIntegral.integral_of_le hz]
  have hpos : ∀ u ∈ Set.uIcc 1 z, 0 < u := by
    intro u hu; rw [Set.uIcc_of_le hz] at hu; linarith [hu.1]
  have hlog : ContinuousOn log (Set.uIcc 1 z) :=
    continuousOn_log.mono (fun u hu => (hpos u hu).ne')
  have h1 : IntervalIntegrable (fun u => log u / u) volume 1 z :=
    (hlog.div continuousOn_id (fun u hu => (hpos u hu).ne')).intervalIntegrable
  have h2 : IntervalIntegrable (fun u => log u / (z + u)) volume 1 z :=
    (hlog.div (continuousOn_const.add continuousOn_id)
      (fun u hu => by have := hpos u hu; dsimp; linarith)).intervalIntegrable
  have hcongr : (∫ u in (1:ℝ)..z, 2 * z * log u / (u * (z + u))) =
      ∫ u in (1:ℝ)..z, (2 * (log u / u) - 2 * (log u / (z + u))) := by
    apply intervalIntegral.integral_congr
    intro u hu
    have hu0 := hpos u hu
    have hzu : 0 < z + u := by linarith
    dsimp
    field_simp
    ring
  rw [hcongr, intervalIntegral.integral_sub (h1.const_mul 2) (h2.const_mul 2),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]

/-- Page 53, the elementary integral of log u / u from 1 to z is (log z)^2 / 2. PROVED. -/
private theorem f6381_s143_integral_log_div_self (z : ℝ) (hz : 1 ≤ z) :
    (∫ u in Set.Ioc 1 z, log u / u) = log z ^ 2 / 2 := by
  rw [← intervalIntegral.integral_of_le hz]
  have hpos : ∀ u ∈ Set.uIcc 1 z, 0 < u := by
    intro u hu; rw [Set.uIcc_of_le hz] at hu; linarith [hu.1]
  have hd : ∀ u ∈ Set.uIcc 1 z, HasDerivAt (fun y => log y ^ 2 / 2) (log u / u) u := by
    intro u hu
    have h := ((hasDerivAt_log (hpos u hu).ne').pow 2).div_const 2
    convert h using 1
    field_simp
    norm_num
    ring
  have hcont : ContinuousOn (fun u => log u / u) (Set.uIcc 1 z) := by
    apply ContinuousOn.div
    · exact continuousOn_log.mono (fun u hu => (hpos u hu).ne')
    · exact continuousOn_id
    · exact fun u hu => (hpos u hu).ne'
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hcont.intervalIntegrable)]
  simp

/-- Page 53, the substitution u = z t in the integral of log u / (z+u) over
1 < u ≤ z, with log (z t) = log z + log t. PROVED. -/
private theorem f6381_s143_subst_zt (z : ℝ) (hz : 1 ≤ z) :
    (∫ u in Set.Ioc 1 z, log u / (z + u)) =
      log z * (∫ t in Set.Ioc (1 / z) 1, 1 / (1 + t)) +
        (∫ t in Set.Ioc (1 / z) 1, log t / (1 + t)) := by
  have hz0 : 0 < z := by linarith
  have hle : 1 / z ≤ 1 := by rw [div_le_one hz0]; exact hz
  rw [← intervalIntegral.integral_of_le hz, ← intervalIntegral.integral_of_le hle,
    ← intervalIntegral.integral_of_le hle]
  have hpos : ∀ t ∈ Set.uIcc (1 / z) 1, 0 < t := by
    intro t ht; rw [Set.uIcc_of_le hle] at ht; have : 0 < 1 / z := by positivity
    linarith [ht.1]
  have key := intervalIntegral.integral_comp_mul_left (fun u => log u / (z + u))
    (a := 1 / z) (b := 1) hz0.ne'
  have hza : z * (1 / z) = 1 := by field_simp
  rw [hza, mul_one, smul_eq_mul] at key
  have hmain : (∫ u in (1:ℝ)..z, log u / (z + u)) = z * ∫ t in (1 / z)..1, log (z * t) / (z + z * t) := by
    rw [key]; field_simp
  rw [hmain]
  have h1 : IntervalIntegrable (fun t => 1 / (1 + t)) volume (1 / z) 1 :=
    (continuousOn_const.div (continuousOn_const.add continuousOn_id)
      (fun t ht => by have := hpos t ht; dsimp; linarith)).intervalIntegrable
  have h2 : IntervalIntegrable (fun t => log t / (1 + t)) volume (1 / z) 1 :=
    ((continuousOn_log.mono (fun t ht => (hpos t ht).ne')).div
      (continuousOn_const.add continuousOn_id)
      (fun t ht => by have := hpos t ht; dsimp; linarith)).intervalIntegrable
  have hcongr : (∫ t in (1 / z)..1, log (z * t) / (z + z * t)) =
      ∫ t in (1 / z)..1, z⁻¹ * (log z * (1 / (1 + t)) + log t / (1 + t)) := by
    apply intervalIntegral.integral_congr
    intro t ht
    have ht0 := hpos t ht
    have h1t : 0 < 1 + t := by linarith
    dsimp
    rw [log_mul hz0.ne' ht0.ne']
    field_simp
  rw [hcongr, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add (h1.const_mul _) h2, intervalIntegral.integral_const_mul]
  field_simp

/-- Page 53, the elementary integral of 1/(1+t) from 1/z to 1. PROVED. -/
private theorem f6381_s143_integral_inv_one_add (z : ℝ) (hz : 1 ≤ z) :
    (∫ t in Set.Ioc (1 / z) 1, 1 / (1 + t)) = log 2 - log (1 + 1 / z) := by
  have hz0 : 0 < z := by linarith
  have hle : 1 / z ≤ 1 := by rw [div_le_one hz0]; exact hz
  have ha : 0 < 1 / z := by positivity
  rw [← intervalIntegral.integral_of_le hle]
  have hpos : ∀ t ∈ Set.uIcc (1 / z) 1, 0 < 1 + t := by
    intro t ht; rw [Set.uIcc_of_le hle] at ht; linarith [ht.1]
  have hd : ∀ t ∈ Set.uIcc (1 / z) 1, HasDerivAt (fun y => log (1 + y)) (1 / (1 + t)) t := by
    intro t ht
    have h := ((hasDerivAt_id t).const_add 1).log (hpos t ht).ne'
    simpa [id] using h
  have hcont : ContinuousOn (fun t => 1 / (1 + t)) (Set.uIcc (1 / z) 1) :=
    continuousOn_const.div (continuousOn_const.add continuousOn_id)
      (fun t ht => (hpos t ht).ne')
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hcont.intervalIntegrable]
  norm_num

/-- Page 53, integration by parts of log t / (1+t) from 1/z to 1,
with boundary term log(1/z) log(1+1/z). PROVED. -/
private theorem f6381_s143_parts_log_div_one_add (z : ℝ) (hz : 1 ≤ z) :
    (∫ t in Set.Ioc (1 / z) 1, log t / (1 + t)) =
      log z * log (1 + 1 / z) - (∫ t in Set.Ioc (1 / z) 1, log (1 + t) / t) := by
  have hz0 : 0 < z := by linarith
  have hle : 1 / z ≤ 1 := by rw [div_le_one hz0]; exact hz
  have ha : 0 < 1 / z := by positivity
  rw [← intervalIntegral.integral_of_le hle, ← intervalIntegral.integral_of_le hle]
  have hpos : ∀ t ∈ Set.uIcc (1 / z) 1, 0 < t := by
    intro t ht; rw [Set.uIcc_of_le hle] at ht; linarith [ht.1]
  have hu : ∀ t ∈ Set.uIcc (1 / z) 1, HasDerivAt log t⁻¹ t :=
    fun t ht => hasDerivAt_log (hpos t ht).ne'
  have hv : ∀ t ∈ Set.uIcc (1 / z) 1, HasDerivAt (fun y => log (1 + y)) (1 / (1 + t)) t := by
    intro t ht
    have h := ((hasDerivAt_id t).const_add 1).log (by have := hpos t ht; simp only [id]; linarith : (1 + id t) ≠ 0)
    simpa [id] using h
  have hu' : IntervalIntegrable (fun t => t⁻¹) volume (1 / z) 1 :=
    (continuousOn_inv₀.mono (fun t ht => (hpos t ht).ne')).intervalIntegrable
  have hv' : IntervalIntegrable (fun t => 1 / (1 + t)) volume (1 / z) 1 :=
    (continuousOn_const.div (continuousOn_const.add continuousOn_id)
      (fun t ht => by have := hpos t ht; dsimp; linarith)).intervalIntegrable
  have hparts := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu hv hu' hv'
  have e1 : (∫ t in (1 / z)..1, log t / (1 + t)) =
      ∫ t in (1 / z)..1, log t * (1 / (1 + t)) := by
    congr 1; funext t; ring
  have e2 : (∫ t in (1 / z)..1, log (1 + t) / t) =
      ∫ t in (1 / z)..1, t⁻¹ * log (1 + t) := by
    congr 1; funext t; ring
  rw [e1, e2, hparts]
  simp only [log_one, zero_mul, one_div, log_inv]
  ring

/-- Page 53, additivity of the integral of log(1+t)/t over 0 < t ≤ 1, which is
integrable there since the integrand is bounded by 1. PROVED. -/
private theorem f6381_s143_integral_split_at (z : ℝ) (hz : 1 ≤ z) :
    (∫ t in Set.Ioc (1 / z) 1, log (1 + t) / t) =
      (∫ t in Set.Ioc 0 1, log (1 + t) / t) - (∫ t in Set.Ioc 0 (1 / z), log (1 + t) / t) := by
  have hz0 : 0 < z := by linarith
  have hle : 1 / z ≤ 1 := by rw [div_le_one hz0]; exact hz
  have ha : 0 < 1 / z := by positivity
  have hI : IntegrableOn (fun t : ℝ => log (1 + t) / t) (Set.Ioc 0 1) := by
    refine Measure.integrableOn_of_bounded (M := 1) measure_Ioc_lt_top.ne ?_ ?_
    · exact ((measurable_log.comp (measurable_const.add measurable_id)).div
        measurable_id).aestronglyMeasurable
    · refine (ae_restrict_iff' measurableSet_Ioc).2 (Filter.Eventually.of_forall ?_)
      intro t ht
      have ht0 : 0 < t := ht.1
      have hl0 : 0 ≤ log (1 + t) := log_nonneg (by linarith)
      have hl1 : log (1 + t) ≤ t := by
        have := log_le_sub_one_of_pos (by linarith : (0:ℝ) < 1 + t); linarith
      rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg hl0 ht0.le), div_le_one ht0]
      exact hl1
  have hab : IntervalIntegrable (fun t : ℝ => log (1 + t) / t) volume 0 (1 / z) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le ha.le).2
      (hI.mono_set (Set.Ioc_subset_Ioc_right hle))
  have hbc : IntervalIntegrable (fun t : ℝ => log (1 + t) / t) volume (1 / z) 1 :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hle).2
      (hI.mono_set (Set.Ioc_subset_Ioc_left ha.le))
  rw [← intervalIntegral.integral_of_le hle, ← intervalIntegral.integral_of_le zero_le_one,
    ← intervalIntegral.integral_of_le ha.le]
  have := intervalIntegral.integral_add_adjacent_intervals hab hbc
  linarith

/-- page 53, the series log(1+t)/t = sum (-1)^h t^h/(h+1) integrated termwise
from 0 to w, for 0 < w ≤ 1. HARD -/
private theorem f6381_s143_integral_log_one_add_div_series (w : ℝ) (hw0 : 0 < w) (hw1 : w ≤ 1) :
    (∫ t in Set.Ioc 0 w, log (1 + t) / t) =
      ∑' h : ℕ, (-1 : ℝ) ^ h * w ^ (h + 1) / ((h : ℝ) + 1) ^ 2 := by
  have h_inv_sub : ∀ (N : ℕ) (u : ℝ), 0 ≤ u →
      1 / (1 + u) - ∑ h ∈ Finset.range N, (-1 : ℝ) ^ h * u ^ h =
        (-1 : ℝ) ^ N * u ^ N / (1 + u) := by
    intro N u hu
    have h1u : (1 : ℝ) + u ≠ 0 := by linarith
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ, ← sub_sub, ih]
      field_simp
      ring
  have h_log_sub : ∀ (N : ℕ) (t : ℝ), 0 < t →
      log (1 + t) - ∑ h ∈ Finset.range N, (-1 : ℝ) ^ h * t ^ (h + 1) / ((h : ℝ) + 1) =
        ∫ u in (0 : ℝ)..t, (-1 : ℝ) ^ N * u ^ N / (1 + u) := by
    intro N t ht
    have hlog : log (1 + t) = ∫ u in (0 : ℝ)..t, 1 / (1 + u) := by
      have hderiv : ∀ u ∈ Set.uIcc (0 : ℝ) t,
          HasDerivAt (fun x : ℝ => log (1 + x)) (1 / (1 + u)) u := by
        intro u hu
        rw [Set.uIcc_of_le ht.le] at hu
        have h1u : (1 : ℝ) + u ≠ 0 := by linarith [hu.1]
        have h1 : HasDerivAt (fun x : ℝ => (1 : ℝ) + x) 1 u := by
          simpa using (hasDerivAt_id u).const_add (1 : ℝ)
        simpa [one_div] using h1.log h1u
      have hint : IntervalIntegrable (fun u : ℝ => 1 / (1 + u)) volume 0 t := by
        refine ContinuousOn.intervalIntegrable ?_
        rw [Set.uIcc_of_le ht.le]
        intro u hu
        exact (continuousAt_const.div (continuousAt_const.add continuousAt_id)
          (by show (1 : ℝ) + u ≠ 0; linarith [hu.1])).continuousWithinAt
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
      simp only [add_zero, log_one, sub_zero] at hftc
      exact hftc.symm
    have hsum : ∑ h ∈ Finset.range N, (-1 : ℝ) ^ h * t ^ (h + 1) / ((h : ℝ) + 1) =
        ∫ u in (0 : ℝ)..t, ∑ h ∈ Finset.range N, (-1 : ℝ) ^ h * u ^ h := by
      rw [intervalIntegral.integral_finsetSum]
      · refine Finset.sum_congr rfl fun h _ => ?_
        rw [intervalIntegral.integral_const_mul, integral_pow, zero_pow (Nat.succ_ne_zero h),
          sub_zero, mul_div_assoc]
      · intro h _
        exact (continuous_const.mul (continuous_pow h)).intervalIntegrable 0 t
    have hint1 : IntervalIntegrable (fun u : ℝ => 1 / (1 + u)) volume 0 t := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [Set.uIcc_of_le ht.le]
      intro u hu
      exact (continuousAt_const.div (continuousAt_const.add continuousAt_id)
        (by show (1 : ℝ) + u ≠ 0; linarith [hu.1])).continuousWithinAt
    have hint2 : IntervalIntegrable
        (fun u : ℝ => ∑ h ∈ Finset.range N, (-1 : ℝ) ^ h * u ^ h) volume 0 t := by
      refine Continuous.intervalIntegrable ?_ 0 t
      exact continuous_finsetSum _ fun h _ => continuous_const.mul (continuous_pow h)
    rw [hlog, hsum, ← intervalIntegral.integral_sub hint1 hint2]
    refine intervalIntegral.integral_congr fun u hu => ?_
    rw [Set.uIcc_of_le ht.le] at hu
    exact h_inv_sub N u hu.1
  have h_bound : ∀ (N : ℕ) (t : ℝ), 0 < t → t ≤ 1 →
      |log (1 + t) / t - ∑ h ∈ Finset.range N, (-1 : ℝ) ^ h * t ^ h / ((h : ℝ) + 1)| ≤
        1 / ((N : ℝ) + 1) := by
    intro N t ht ht1
    have hrewrite :
        log (1 + t) / t - ∑ h ∈ Finset.range N, (-1 : ℝ) ^ h * t ^ h / ((h : ℝ) + 1) =
          (log (1 + t) -
            ∑ h ∈ Finset.range N, (-1 : ℝ) ^ h * t ^ (h + 1) / ((h : ℝ) + 1)) / t := by
      rw [sub_div, Finset.sum_div]
      congr 1
      refine Finset.sum_congr rfl fun h _ => ?_
      rw [pow_succ]
      have ht0 : t ≠ 0 := ht.ne'
      field_simp
    rw [hrewrite, h_log_sub N t ht, abs_div, abs_of_pos ht]
    have habs : |∫ u in (0 : ℝ)..t, (-1 : ℝ) ^ N * u ^ N / (1 + u)| ≤
        t ^ (N + 1) / ((N : ℝ) + 1) := by
      calc |∫ u in (0 : ℝ)..t, (-1 : ℝ) ^ N * u ^ N / (1 + u)|
          ≤ ∫ u in (0 : ℝ)..t, |(-1 : ℝ) ^ N * u ^ N / (1 + u)| :=
            intervalIntegral.abs_integral_le_integral_abs ht.le
        _ ≤ ∫ u in (0 : ℝ)..t, u ^ N := by
            refine intervalIntegral.integral_mono_on ht.le ?_
              ((continuous_pow N).intervalIntegrable 0 t) ?_
            · refine ContinuousOn.intervalIntegrable ?_
              rw [Set.uIcc_of_le ht.le]
              intro u hu
              exact (((continuousAt_const.mul (continuous_pow N).continuousAt).div
                (continuousAt_const.add continuousAt_id)
                (by show (1 : ℝ) + u ≠ 0; linarith [hu.1])).abs).continuousWithinAt
            · intro u hu
              have hu0 : 0 ≤ u := hu.1
              have h1u : 1 ≤ 1 + u := by linarith
              rw [abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
                abs_of_nonneg (pow_nonneg hu0 N), abs_of_pos (by linarith : (0 : ℝ) < 1 + u)]
              exact div_le_self (pow_nonneg hu0 N) h1u
        _ = t ^ (N + 1) / ((N : ℝ) + 1) := by
            rw [integral_pow, zero_pow (Nat.succ_ne_zero N), sub_zero]
    have hdiv : |∫ u in (0 : ℝ)..t, (-1 : ℝ) ^ N * u ^ N / (1 + u)| / t ≤
        t ^ N / ((N : ℝ) + 1) := by
      have := div_le_div_of_nonneg_right habs ht.le
      refine this.trans_eq ?_
      rw [pow_succ]
      have ht0 : t ≠ 0 := ht.ne'
      field_simp
    refine hdiv.trans ?_
    exact div_le_div_of_nonneg_right (pow_le_one₀ ht.le ht1) (by positivity)
  have hI : IntegrableOn (fun t : ℝ => log (1 + t) / t) (Set.Ioc 0 w) := by
    refine Measure.integrableOn_of_bounded (M := 1) measure_Ioc_lt_top.ne ?_ ?_
    · exact ((measurable_log.comp (measurable_const.add measurable_id)).div
        measurable_id).aestronglyMeasurable
    · refine (ae_restrict_iff' measurableSet_Ioc).2 (Filter.Eventually.of_forall ?_)
      intro t ht
      have ht0 : 0 < t := ht.1
      have hl0 : 0 ≤ log (1 + t) := log_nonneg (by linarith)
      have hl1 : log (1 + t) ≤ t := by
        have := log_le_sub_one_of_pos (by linarith : (0 : ℝ) < 1 + t); linarith
      rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg hl0 ht0.le), div_le_one ht0]
      exact hl1
  have h_int_sum : ∀ N : ℕ,
      (∫ t in Set.Ioc 0 w, ∑ h ∈ Finset.range N, (-1 : ℝ) ^ h * t ^ h / ((h : ℝ) + 1)) =
        ∑ h ∈ Finset.range N, (-1 : ℝ) ^ h * w ^ (h + 1) / ((h : ℝ) + 1) ^ 2 := by
    intro N
    rw [← intervalIntegral.integral_of_le hw0.le, intervalIntegral.integral_finsetSum]
    · refine Finset.sum_congr rfl fun h _ => ?_
      rw [intervalIntegral.integral_div, intervalIntegral.integral_const_mul,
        integral_pow, zero_pow (Nat.succ_ne_zero h), sub_zero]
      have hh : (h : ℝ) + 1 ≠ 0 := by positivity
      field_simp
    · intro h _
      exact ((continuous_const.mul (continuous_pow h)).div_const _).intervalIntegrable 0 w
  have h_tendsto_int : Filter.Tendsto
      (fun N : ℕ => ∑ h ∈ Finset.range N, (-1 : ℝ) ^ h * w ^ (h + 1) / ((h : ℝ) + 1) ^ 2)
      Filter.atTop (nhds (∫ t in Set.Ioc 0 w, log (1 + t) / t)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (g := fun N : ℕ => w * ((N : ℝ) + 1)⁻¹)
      (fun _ => norm_nonneg _) (fun N => ?_) ?_
    · have hS_int : IntegrableOn
          (fun t : ℝ => ∑ h ∈ Finset.range N, (-1 : ℝ) ^ h * t ^ h / ((h : ℝ) + 1))
          (Set.Ioc 0 w) :=
        (continuous_finsetSum _ fun h _ =>
          (continuous_const.mul (continuous_pow h)).div_const _).integrableOn_Ioc
      rw [← h_int_sum N, norm_sub_rev, ← integral_sub hI hS_int]
      have hle : ‖∫ t in Set.Ioc 0 w,
          (log (1 + t) / t - ∑ h ∈ Finset.range N, (-1 : ℝ) ^ h * t ^ h / ((h : ℝ) + 1))‖ ≤
          (1 / ((N : ℝ) + 1)) * (volume (Set.Ioc 0 w)).toReal := by
        refine norm_setIntegral_le_of_norm_le_const measure_Ioc_lt_top ?_
        intro t ht
        rw [Real.norm_eq_abs]
        exact h_bound N t ht.1 (ht.2.trans hw1)
      simpa [Real.volume_Ioc, sub_zero, ENNReal.toReal_ofReal hw0.le, one_div,
        mul_comm] using hle
    · have h1 : Filter.Tendsto (fun N : ℕ => w * ((N : ℝ) + 1)⁻¹) Filter.atTop (nhds (w * 0)) := by
        refine Filter.Tendsto.const_mul w ?_
        exact tendsto_inv_atTop_zero.comp
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      simpa [mul_zero] using h1
  have h_summable : Summable (fun h : ℕ => (-1 : ℝ) ^ h * w ^ (h + 1) / ((h : ℝ) + 1) ^ 2) := by
    have hzeta : Summable (fun h : ℕ => (1 : ℝ) / ((h : ℝ) + 1) ^ 2) := by
      have h := (hasSum_nat_add_iff' 1).2 hasSum_zeta_two
      simp only [Finset.range_one, Finset.sum_singleton, Nat.cast_zero] at h
      exact (by simpa [Nat.cast_add, Nat.cast_one] using h :
        HasSum (fun h : ℕ => (1 : ℝ) / ((h : ℝ) + 1) ^ 2) (π ^ 2 / 6)).summable
    refine Summable.of_norm_bounded hzeta fun h => ?_
    rw [Real.norm_eq_abs, abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      abs_of_nonneg (pow_nonneg hw0.le _), abs_of_nonneg (sq_nonneg _)]
    exact div_le_div_of_nonneg_right (pow_le_one₀ hw0.le hw1) (sq_nonneg _)
  exact tendsto_nhds_unique h_tendsto_int h_summable.hasSum.tendsto_sum_nat

/-- Page 53, the alternating Basel value sum (-1)^h/(h+1)^2 = pi^2/12, from
zeta 2 = pi^2/6 by splitting even and odd terms. PROVED. -/
private theorem f6381_s143_alternating_basel :
    (∑' h : ℕ, (-1 : ℝ) ^ h / ((h : ℝ) + 1) ^ 2) = π ^ 2 / 12 := by
  set f : ℕ → ℝ := fun h => 1 / ((h : ℝ) + 1) ^ 2 with hf
  have hS : HasSum f (π ^ 2 / 6) := by
    have h := (hasSum_nat_add_iff' 1).2 hasSum_zeta_two
    simp only [Finset.range_one, Finset.sum_singleton, Nat.cast_zero] at h
    simpa [hf, Nat.cast_add, Nat.cast_one] using h
  have hfs : Summable f := hS.summable
  have he : Summable fun k => f (2 * k) :=
    hfs.comp_injective (fun a b h => by simpa using h)
  have ho : Summable fun k => f (2 * k + 1) :=
    hfs.comp_injective (fun a b h => by simpa using h)
  have hodd : (fun k => f (2 * k + 1)) = fun k => (1 / 4 : ℝ) * f k := by
    funext k; simp only [hf]; push_cast
    have : (0:ℝ) < (k:ℝ) + 1 := by positivity
    field_simp; ring
  set g : ℕ → ℝ := fun h => (-1 : ℝ) ^ h / ((h : ℝ) + 1) ^ 2 with hg
  have hge : (fun k => g (2 * k)) = fun k => f (2 * k) := by
    funext k; simp only [hg, hf, pow_mul]; norm_num
  have hgo : (fun k => g (2 * k + 1)) = fun k => -(1 / 4 : ℝ) * f k := by
    funext k
    have := congrFun hodd k
    simp only [hg, pow_succ, pow_mul] at this ⊢
    norm_num at this ⊢
    rw [← this]; simp only [hf]; push_cast; ring
  have hgs_e : Summable fun k => g (2 * k) := by rw [hge]; exact he
  have hgs_o : Summable fun k => g (2 * k + 1) := by rw [hgo]; exact hfs.mul_left _
  rw [← tsum_even_add_odd hgs_e hgs_o, hge, hgo, tsum_mul_left]
  have hf2 := tsum_even_add_odd he ho
  rw [hodd, tsum_mul_left, hS.tsum_eq] at hf2
  rw [hS.tsum_eq]
  linarith

/-- Page 53, (∑' h : ℕ, 2 * (-1 : ℝ) ^ h / (z ^ (h + 1) * ((h : ℝ) + 1) ^ 2)) / 2 is the series of the integral from 0 to 1/z. PROVED. -/
private theorem f6381_s143_T_half_eq (z : ℝ) (hz : 1 ≤ z) :
    (∑' h : ℕ, 2 * (-1 : ℝ) ^ h / (z ^ (h + 1) * ((h : ℝ) + 1) ^ 2)) / 2 = ∑' h : ℕ, (-1 : ℝ) ^ h * (1 / z) ^ (h + 1) / ((h : ℝ) + 1) ^ 2 := by
  have hz0 : 0 < z := by linarith
  rw [← tsum_div_const]
  congr 1
  funext h
  rw [div_pow, one_pow]
  field_simp

/-- Page 53, the integral of log(1+t)/t from 1/z to 1, assembled from the
termwise series and the alternating Basel value. -/
private theorem f6381_s143_integral_log_one_add_div (z : ℝ) (hz : 1 ≤ z) :
    (∫ t in Set.Ioc (1 / z) 1, log (1 + t) / t) = π ^ 2 / 12 - (∑' h : ℕ, 2 * (-1 : ℝ) ^ h / (z ^ (h + 1) * ((h : ℝ) + 1) ^ 2)) / 2 := by
  have hz0 : 0 < z := by linarith
  have hle : 1 / z ≤ 1 := by rw [div_le_one hz0]; exact hz
  rw [f6381_s143_integral_split_at z hz, f6381_s143_integral_log_one_add_div_series 1 one_pos le_rfl,
    f6381_s143_integral_log_one_add_div_series (1 / z) (by positivity) hle, ← f6381_s143_T_half_eq z hz]
  simp only [one_pow, mul_one]
  rw [f6381_s143_alternating_basel]

/-- Page 53, the integral of log u / (z+u) from 1 to z. -/
private theorem f6381_s143_integral_log_div_add (z : ℝ) (hz : 1 ≤ z) :
    (∫ u in Set.Ioc 1 z, log u / (z + u)) = log 2 * log z - π ^ 2 / 12 + (∑' h : ℕ, 2 * (-1 : ℝ) ^ h / (z ^ (h + 1) * ((h : ℝ) + 1) ^ 2)) / 2 := by
  rw [f6381_s143_subst_zt z hz, f6381_s143_integral_inv_one_add z hz, f6381_s143_parts_log_div_one_add z hz,
    f6381_s143_integral_log_one_add_div z hz]
  ring


/-- Helper: Riesel and Vaughan 1983 page 53, the series expansion of the integral of
2 z log u / (u (z+u)) over 1 < u ≤ z, equal to
(log z)^2 - 2 (log 2) (log z) + pi^2/6 - (∑' h : ℕ, 2 * (-1 : ℝ) ^ h / (z ^ (h + 1) * ((h : ℝ) + 1) ^ 2)). HARD. -/
private theorem f6381_log_integral_series (z : ℝ) (hz : 1 ≤ z) :
    (∫ u in Set.Ioc 1 z, 2 * z * log u / (u * (z + u))) =
      log z ^ 2 - 2 * log 2 * log z + π ^ 2 / 6 - (∑' h : ℕ, 2 * (-1 : ℝ) ^ h / (z ^ (h + 1) * ((h : ℝ) + 1) ^ 2)) := by
  rw [f6381_s143_partial_fraction_split z hz, f6381_s143_integral_log_div_self z hz,
    f6381_s143_integral_log_div_add z hz]
  ring

/-- Riesel and Vaughan 1983 page 53, the alternating series (∑' h : ℕ, 2 * (-1 : ℝ) ^ h / (z ^ (h + 1) * ((h : ℝ) + 1) ^ 2)) lies between
0 and 2/z, since its terms decrease in absolute value and alternate in sign. PROVED. -/
private theorem f6381_T_bracket (z : ℝ) (hz : 1 ≤ z) : 0 ≤ (∑' h : ℕ, 2 * (-1 : ℝ) ^ h / (z ^ (h + 1) * ((h : ℝ) + 1) ^ 2)) ∧ (∑' h : ℕ, 2 * (-1 : ℝ) ^ h / (z ^ (h + 1) * ((h : ℝ) + 1) ^ 2)) ≤ 2 / z := by
  have hz0 : 0 < z := by linarith
  set f : ℕ → ℝ := fun h => 2 / (z ^ (h + 1) * ((h : ℝ) + 1) ^ 2) with hf
  have hterm : (fun h : ℕ => 2 * (-1 : ℝ) ^ h / (z ^ (h + 1) * ((h : ℝ) + 1) ^ 2)) =
      fun h => (-1 : ℝ) ^ h * f h := by
    funext h; simp only [hf]; ring
  have hanti : Antitone f := by
    apply antitone_nat_of_succ_le
    intro h
    simp only [hf]
    apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
    have h1 : z ^ (h + 1) ≤ z ^ (h + 1 + 1) := pow_le_pow_right₀ hz (by omega)
    have h2 : ((h : ℝ) + 1) ^ 2 ≤ (((h + 1 : ℕ) : ℝ) + 1) ^ 2 := by
      have := (Nat.cast_nonneg h : (0:ℝ) ≤ h)
      push_cast; nlinarith
    exact mul_le_mul h1 h2 (by positivity) (by positivity)
  have hs0 : Summable (fun h : ℕ => 2 * (1 / ((h : ℝ) + 1) ^ 2)) := by
    have := (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr one_lt_two)
    have h2 := this.mul_left 2
    simpa [Nat.cast_add, Nat.cast_one] using h2
  have hbound : ∀ h : ℕ, ‖(-1 : ℝ) ^ h * f h‖ ≤ 2 * (1 / ((h : ℝ) + 1) ^ 2) := by
    intro h
    rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, Real.norm_eq_abs,
      abs_of_nonneg (by simp only [hf]; positivity)]
    simp only [hf]
    rw [mul_one_div]
    apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
    have : (1 : ℝ) ≤ z ^ (h + 1) := one_le_pow₀ hz
    nlinarith [sq_nonneg ((h : ℝ) + 1)]
  have hsum : Summable (fun h : ℕ => (-1 : ℝ) ^ h * f h) :=
    (hs0.of_nonneg_of_le (fun h => norm_nonneg _) hbound).of_norm
  have hlim := hsum.hasSum.tendsto_sum_nat
  have hT : (∑' h : ℕ, 2 * (-1 : ℝ) ^ h / (z ^ (h + 1) * ((h : ℝ) + 1) ^ 2)) = ∑' h : ℕ, (-1 : ℝ) ^ h * f h := by
    rw [show (fun h : ℕ => 2 * (-1 : ℝ) ^ h / (z ^ (h + 1) * ((h : ℝ) + 1) ^ 2)) = fun h => (-1 : ℝ) ^ h * f h from hterm]
  rw [hT]
  constructor
  · have := hanti.alternating_series_le_tendsto hlim 0
    simpa using this
  · have := hanti.tendsto_le_alternating_series hlim 0
    simpa [hf] using this


/-- Page 53, the closed form of the main term, from the leaves above. -/
private theorem f6381_main_term_closed_form (z : ℝ) (hz : 1 ≤ z) :
    M z / 2 + (∫ u in Set.Ioc 1 z, z * M u / (z + u) ^ 2) =
      log z ^ 2 + (A3 - 2 * log 2) * log z + A4 + π ^ 2 / 6 - A3 * log 2 - (∑' h : ℕ, 2 * (-1 : ℝ) ^ h / (z ^ (h + 1) * ((h : ℝ) + 1) ^ 2)) -
        A4 / (z + 1) + A3 * log (1 + 1 / z) := by
  have hz1 : z + 1 ≠ 0 := by linarith
  rw [f6381_parts_identity z hz, f6381_a3_integral z hz, f6381_log_integral_series z hz]
  have h : z * A4 / (z + 1) = A4 - A4 / (z + 1) := by
    field_simp
    ring
  rw [h]
  ring

private lemma f6381_lemma3_bound (z : ℝ) (hz : 1 ≤ z) :
    |2 * Ctw * S2 z - log z ^ 2 - A6one / 2 * log z - A7one / 4| <
      2 * A5 * z ^ (-(1 / 3 : ℝ)) + A3 / z := by
  have hz0 : 0 < z := by linarith
  have h316 := f6381_eq316 z hz
  have hT := f6381_T_bracket z hz
  have hlog1 : Real.log (1 + 1 / z) ≤ 1 / z := by
    have hpos : (0 : ℝ) < 1 + 1 / z := by positivity
    have := Real.log_le_sub_one_of_pos hpos
    linarith
  have hlog0 : 0 ≤ Real.log (1 + 1 / z) := Real.log_nonneg (by
    have hpos : 0 < 1 / z := by positivity
    linarith)
  have hA3n := f6381_A3_nonneg
  have hTabs : |(∑' h : ℕ, 2 * (-1 : ℝ) ^ h / (z ^ (h + 1) * ((h : ℝ) + 1) ^ 2))| ≤ 2 / z := by
    rw [abs_of_nonneg hT.1]
    exact hT.2
  have hA4abs : |A4 / (z + 1)| ≤ |A4| / z := by
    rw [abs_div, abs_of_pos (by linarith : (0 : ℝ) < z + 1)]
    exact div_le_div_of_nonneg_left (abs_nonneg A4) (by positivity) (by linarith)
  have hlogabs : |A3 * Real.log (1 + 1 / z)| ≤ A3 / z := by
    rw [abs_of_nonneg (mul_nonneg hA3n hlog0)]
    have hlog1' : Real.log (1 + 1 / z) ≤ z⁻¹ := by simpa [one_div] using hlog1
    calc A3 * Real.log (1 + 1 / z) ≤ A3 * z⁻¹ := mul_le_mul_of_nonneg_left hlog1' hA3n
      _ = A3 / z := by rw [div_eq_mul_inv]
  have hmain : |M z / 2 + (∫ u in Set.Ioc 1 z, z * M u / (z + u) ^ 2) -
      (log z ^ 2 + A6one / 2 * log z + A7one / 4)| ≤ (A3 + |A4| + 2) / z := by
    have hdiff : M z / 2 + (∫ u in Set.Ioc 1 z, z * M u / (z + u) ^ 2) -
        (log z ^ 2 + A6one / 2 * log z + A7one / 4) =
        -(∑' h : ℕ, 2 * (-1 : ℝ) ^ h / (z ^ (h + 1) * ((h : ℝ) + 1) ^ 2)) -
          A4 / (z + 1) + A3 * Real.log (1 + 1 / z) := by
      rw [f6381_main_term_closed_form z hz]
      unfold A6one A7one
      ring
    rw [hdiff]
    have htri1 : |-(∑' h : ℕ, 2 * (-1 : ℝ) ^ h / (z ^ (h + 1) * ((h : ℝ) + 1) ^ 2)) -
        A4 / (z + 1)| ≤
        |(∑' h : ℕ, 2 * (-1 : ℝ) ^ h / (z ^ (h + 1) * ((h : ℝ) + 1) ^ 2))| + |A4 / (z + 1)| := by
      have h := abs_add_le
        (-(∑' h : ℕ, 2 * (-1 : ℝ) ^ h / (z ^ (h + 1) * ((h : ℝ) + 1) ^ 2)))
        (-(A4 / (z + 1)))
      simpa [sub_eq_add_neg, abs_neg] using h
    have htri2 := abs_add_le
      (-(∑' h : ℕ, 2 * (-1 : ℝ) ^ h / (z ^ (h + 1) * ((h : ℝ) + 1) ^ 2)) -
        A4 / (z + 1))
      (A3 * Real.log (1 + 1 / z))
    have hsum : |(∑' h : ℕ, 2 * (-1 : ℝ) ^ h / (z ^ (h + 1) * ((h : ℝ) + 1) ^ 2))| +
        |A4 / (z + 1)| + |A3 * Real.log (1 + 1 / z)| ≤
        2 / z + |A4| / z + A3 / z := by
      linarith
    have heq : 2 / z + |A4| / z + A3 / z = (A3 + |A4| + 2) / z := by ring
    calc |-(∑' h : ℕ, 2 * (-1 : ℝ) ^ h / (z ^ (h + 1) * ((h : ℝ) + 1) ^ 2)) -
          A4 / (z + 1) + A3 * Real.log (1 + 1 / z)|
        ≤ |-(∑' h : ℕ, 2 * (-1 : ℝ) ^ h / (z ^ (h + 1) * ((h : ℝ) + 1) ^ 2)) -
            A4 / (z + 1)| + |A3 * Real.log (1 + 1 / z)| := htri2
      _ ≤ (|(∑' h : ℕ, 2 * (-1 : ℝ) ^ h / (z ^ (h + 1) * ((h : ℝ) + 1) ^ 2))| +
            |A4 / (z + 1)|) + |A3 * Real.log (1 + 1 / z)| := by linarith [htri1]
      _ ≤ 2 / z + |A4| / z + A3 / z := by linarith
      _ = (A3 + |A4| + 2) / z := heq
  have hdecomp : 2 * Ctw * S2 z - log z ^ 2 - A6one / 2 * log z - A7one / 4 =
      (2 * Ctw * S2 z - M z / 2 - (∫ u in Set.Ioc 1 z, z * M u / (z + u) ^ 2)) +
      (M z / 2 + (∫ u in Set.Ioc 1 z, z * M u / (z + u) ^ 2) -
        (log z ^ 2 + A6one / 2 * log z + A7one / 4)) := by ring
  rw [hdecomp]
  have hsum_abs := abs_add_le
    (2 * Ctw * S2 z - M z / 2 - (∫ u in Set.Ioc 1 z, z * M u / (z + u) ^ 2))
    (M z / 2 + (∫ u in Set.Ioc 1 z, z * M u / (z + u) ^ 2) -
      (log z ^ 2 + A6one / 2 * log z + A7one / 4))
  have hslack := f6381_A4_slack
  have hcombine : 2 * A5 * z ^ (-(1 / 3 : ℝ)) - (3 / 2) * (A5 / z) +
      (A3 + |A4| + 2) / z ≤
      2 * A5 * z ^ (-(1 / 3 : ℝ)) + A3 / z := by
    have hnum : A3 + |A4| + 2 - (3 / 2) * A5 ≤ A3 := by linarith [hslack]
    have hdiv := div_le_div_of_nonneg_right hnum hz0.le
    have e : (A3 + |A4| + 2 - (3 / 2) * A5) / z =
        (A3 + |A4| + 2) / z - (3 / 2) * (A5 / z) := by ring
    rw [e] at hdiv
    linarith
  calc |(2 * Ctw * S2 z - M z / 2 - (∫ u in Set.Ioc 1 z, z * M u / (z + u) ^ 2)) +
        (M z / 2 + (∫ u in Set.Ioc 1 z, z * M u / (z + u) ^ 2) -
          (log z ^ 2 + A6one / 2 * log z + A7one / 4))|
      ≤ |2 * Ctw * S2 z - M z / 2 - (∫ u in Set.Ioc 1 z, z * M u / (z + u) ^ 2)| +
        |M z / 2 + (∫ u in Set.Ioc 1 z, z * M u / (z + u) ^ 2) -
          (log z ^ 2 + A6one / 2 * log z + A7one / 4)| := hsum_abs
    _ < (2 * A5 * z ^ (-(1 / 3 : ℝ)) - (3 / 2) * (A5 / z)) +
        (A3 + |A4| + 2) / z := add_lt_add_of_lt_of_le h316 hmain
    _ ≤ 2 * A5 * z ^ (-(1 / 3 : ℝ)) + A3 / z := hcombine



/-- LEAF: the instance of Lemma 4 at lambda = 3/2 for x at least exp 24,
the page 53 equation 3.14 bound applied to sqrt(2/3*x).
This is the main analytic input, strictly easier than the target because it
is one application of `lemma4_of` with fixed parameters. -/
theorem lemma4_instance (x : ℝ) (hx : exp 24 ≤ x) :
    |8 * Ctw * Lemma3.S2 (sqrt (2 / 3 * x)) - log x ^ 2 - A6 (3 / 2) * log x - A7 (3 / 2)| <
      A8 (3 / 2) * x ^ (-(1 / 6 : ℝ)) + A9 (3 / 2) * x ^ (-(1 / 2 : ℝ)) := by
  have hx0 : 0 < x := lt_of_lt_of_le (exp_pos _) hx
  have hx25 : (25 : ℝ) ≤ x := by linarith [add_one_le_exp (24 : ℝ)]
  have hlam : (0 : ℝ) < 3 / 2 := by norm_num
  have hxlam : (3 / 2 : ℝ) ≤ x := by linarith
  set z : ℝ := Real.sqrt (x / (3 / 2)) with hzdef
  have hz1 : 1 ≤ z := by
    rw [hzdef]
    apply one_le_sqrt.mpr
    rw [le_div_iff₀ hlam]
    linarith
  have hz2 : Real.sqrt (2 / 3 * x) = z := by
    rw [hzdef]
    congr 1
    ring
  have h3 := f6381_lemma3_bound z hz1
  have h4 := mul_lt_mul_of_pos_left h3 (by norm_num : (0 : ℝ) < 4)
  have hpoly := Lemma4From393.main_polynomial x (3 / 2) hx0 hlam
  rw [← hzdef] at hpoly
  have heq : 8 * Ctw * Lemma3.S2 z - log x ^ 2 - A6 (3 / 2) * log x - A7 (3 / 2) =
      4 * (2 * Ctw * Lemma3.S2 z - log z ^ 2 - A6one / 2 * log z - A7one / 4) := by
    linarith [hpoly]
  have hr : 4 * (2 * A5 * z ^ (-(1 / 3 : ℝ)) + A3 / z) =
      A8 (3 / 2) * x ^ (-(1 / 6 : ℝ)) + A9 (3 / 2) * x ^ (-(1 / 2 : ℝ)) := by
    have hp1 := Lemma4From393.sqrt_div_rpow x (3 / 2) (-(1 / 3 : ℝ)) hx0 hlam
    have hp2 := Lemma4From393.sqrt_div_rpow x (3 / 2) (-1 : ℝ) hx0 hlam
    have hp1' : z ^ (-(1 / 3 : ℝ)) = (3 / 2 : ℝ) ^ (1 / 6 : ℝ) * x ^ (-(1 / 6 : ℝ)) := by
      rw [hzdef]
      rw [show (-(1 / 3 : ℝ)) / 2 = -(1 / 6 : ℝ) by norm_num,
        show -(-(1 / 3 : ℝ)) / 2 = (1 / 6 : ℝ) by norm_num] at hp1
      exact hp1
    have hp2' : z ^ (-1 : ℝ) = (3 / 2 : ℝ) ^ (1 / 2 : ℝ) * x ^ (-(1 / 2 : ℝ)) := by
      rw [hzdef]
      rw [show (-1 : ℝ) / 2 = -(1 / 2 : ℝ) by norm_num,
        show -(-1 : ℝ) / 2 = (1 / 2 : ℝ) by norm_num] at hp2
      exact hp2
    have heqA : 2 * A5 * z ^ (-(1 / 3 : ℝ)) + A3 / z =
        A8one / 4 * z ^ (-(1 / 3 : ℝ)) + A9one / 4 * z ^ (-1 : ℝ) := by
      rw [Real.rpow_neg_one]
      unfold A8one A9one
      ring
    rw [heqA, hp1', hp2']
    unfold A8one A9one A8 A9
    ring
  rw [hz2, heq, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4), ← hr]
  exact h4


private lemma atanh_bounds_f758 (z : ℝ) (hz : 0 ≤ z) (hz' : z ≤ 1 / 3) (K : ℕ) : (∑ k ∈ Finset.range K, (2 : ℝ) * (1 / (2 * (k : ℝ) + 1)) * z ^ (2 * k + 1)) ≤ Real.log (1 + z) - Real.log (1 - z) ∧ Real.log (1 + z) - Real.log (1 - z) ≤ (∑ k ∈ Finset.range K, (2 : ℝ) * (1 / (2 * (k : ℝ) + 1)) * z ^ (2 * k + 1)) + 2 * z ^ (2 * K + 1) * (1 - z ^ 2)⁻¹ := by
  have hz1 : |z| < 1 := by rw [abs_of_nonneg hz]; linarith
  have hs := Real.hasSum_log_sub_log_of_abs_lt_one hz1
  have hl := sum_le_hasSum (Finset.range K) (fun k _ => by positivity) hs
  refine ⟨hl, ?_⟩
  rw [← hasSum_nat_add_iff' K] at hs
  have hg := (hasSum_geometric_of_lt_one (sq_nonneg z)
    (show z ^ 2 < 1 by nlinarith)).mul_left (2 * z ^ (2 * K + 1))
  have hu := hasSum_le
    (f := fun k => (2 : ℝ) * (1 / (2 * ((k + K : ℕ) : ℝ) + 1)) * z ^ (2 * (k + K) + 1))
    (g := fun k => 2 * z ^ (2 * K + 1) * (z ^ 2) ^ k)
    (fun k => by
      have hp : z ^ (2 * (k + K) + 1) = z ^ (2 * K + 1) * (z ^ 2) ^ k := by rw [← pow_mul, ← pow_add]; congr 1; omega
      have hk : (1 : ℝ) / (2 * ((k + K : ℕ) : ℝ) + 1) ≤ 1 := by
        have h0 : (0 : ℝ) ≤ ((k + K : ℕ) : ℝ) := Nat.cast_nonneg _
        have hpos : (0 : ℝ) < 2 * ((k + K : ℕ) : ℝ) + 1 := by linarith
        have h1 : (1 : ℝ) ≤ 2 * ((k + K : ℕ) : ℝ) + 1 := by linarith
        exact (div_le_one hpos).mpr h1
      have hnon : 0 ≤ 2 * z ^ (2 * K + 1) * (z ^ 2) ^ k :=
        mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg hz _)) (pow_nonneg (sq_nonneg z) k)
      rw [hp]
      calc (2 : ℝ) * (1 / (2 * ((k + K : ℕ) : ℝ) + 1)) * (z ^ (2 * K + 1) * (z ^ 2) ^ k)
          = (1 / (2 * ((k + K : ℕ) : ℝ) + 1)) * (2 * z ^ (2 * K + 1) * (z ^ 2) ^ k) := by ring
        _ ≤ 1 * (2 * z ^ (2 * K + 1) * (z ^ 2) ^ k) :=
            mul_le_mul_of_nonneg_right hk hnon
        _ = 2 * z ^ (2 * K + 1) * (z ^ 2) ^ k := by ring) hs hg
  have hgeom : ∑' k : ℕ, 2 * z ^ (2 * K + 1) * (z ^ 2) ^ k = 2 * z ^ (2 * K + 1) * (1 - z ^ 2)⁻¹ := hg.tsum_eq
  linarith
private lemma log_two_bounds16_f758 : (((6931471805599453 / 10 ^ 16 : ℚ)) : ℝ) ≤ Real.log 2 ∧ Real.log 2 ≤ (((6931471805599454 / 10 ^ 16 : ℚ)) : ℝ) := by
  have h := atanh_bounds_f758 (1 / 3) (by norm_num) (by norm_num) 18
  have he : Real.log (1 + 1 / 3) - Real.log (1 - 1 / 3) = Real.log 2 := by rw [← Real.log_div (by norm_num) (by norm_num)]; congr 1; norm_num
  rw [he] at h
  have hQlo : ((6931471805599453 / 10 ^ 16 : ℚ) : ℝ) ≤ ∑ k ∈ Finset.range 18, (2 : ℝ) * (1 / (2 * (k : ℝ) + 1)) * (1 / 3 : ℝ) ^ (2 * k + 1) := by norm_num [Finset.sum_range_succ]
  have hQhi : (∑ k ∈ Finset.range 18, (2 : ℝ) * (1 / (2 * (k : ℝ) + 1)) * (1 / 3 : ℝ) ^ (2 * k + 1)) + 2 * (1 / 3 : ℝ) ^ (2 * 18 + 1) * (1 - (1 / 3 : ℝ) ^ 2)⁻¹ ≤ ((6931471805599454 / 10 ^ 16 : ℚ) : ℝ) := by norm_num [Finset.sum_range_succ]
  constructor
  · linarith [h.1, hQlo]
  · linarith [h.2, hQhi]
private lemma log_tight_f758 (m K : ℕ) (hm : 1 ≤ m) : ((Nat.log 2 m : ℝ) * ((6931471805599453 / 10 ^ 16 : ℚ) : ℝ) + (∑ k ∈ Finset.range K, (2 : ℝ) * (1 / (2 * (k : ℝ) + 1)) * (((m : ℝ) - (2 : ℝ) ^ Nat.log 2 m) / ((m : ℝ) + (2 : ℝ) ^ Nat.log 2 m)) ^ (2 * k + 1))) ≤ Real.log m ∧ Real.log m ≤ ((Nat.log 2 m : ℝ) * ((6931471805599454 / 10 ^ 16 : ℚ) : ℝ) + (∑ k ∈ Finset.range K, (2 : ℝ) * (1 / (2 * (k : ℝ) + 1)) * (((m : ℝ) - (2 : ℝ) ^ Nat.log 2 m) / ((m : ℝ) + (2 : ℝ) ^ Nat.log 2 m)) ^ (2 * k + 1)) + 2 * (1 / 3 : ℝ) ^ (2 * K + 1) * (1 - (1 / 3 : ℝ) ^ 2)⁻¹) := by
  set b := Nat.log 2 m
  set p : ℝ := (2 : ℝ) ^ b
  have hp : 0 < p := by dsimp [p]; positivity
  have hpm : p ≤ m := by dsimp [p, b]; exact_mod_cast Nat.pow_log_le_self 2 (by omega : m ≠ 0)
  have hmp : (m : ℝ) ≤ 2 * p := by
    have h := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) m
    have h' : (m : ℝ) < (2 : ℝ) ^ (Nat.log 2 m + 1) := by exact_mod_cast h
    simpa [pow_succ, p, b, mul_comm] using h'.le
  have hmc : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  set z : ℝ := ((m : ℝ) - p) / ((m : ℝ) + p)
  have hz : 0 ≤ z := div_nonneg (by linarith) (by positivity)
  have hz' : z ≤ 1 / 3 := by dsimp [z]; rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  obtain ⟨hl, hu⟩ := atanh_bounds_f758 z hz hz' K
  have heq : Real.log (1 + z) - Real.log (1 - z) = Real.log m - b * Real.log 2 := by
    have hmz : 0 < 1 - z := by linarith
    rw [← Real.log_div (by positivity) hmz.ne']
    have he : (1 + z) / (1 - z) = (m : ℝ) / p := by dsimp [z]; field_simp [hp.ne']; ring
    rw [he, Real.log_div hmc.ne' hp.ne']
    dsimp [p]; rw [Real.log_pow]
  have hlogm : Real.log m = b * Real.log 2 + (Real.log (1 + z) - Real.log (1 - z)) := by linarith
  have htail : 2 * z ^ (2 * K + 1) * (1 - z ^ 2)⁻¹ ≤ 2 * (1 / 3 : ℝ) ^ (2 * K + 1) * (1 - (1 / 3 : ℝ) ^ 2)⁻¹ := by
    have h1 : z ^ (2 * K + 1) ≤ (1 / 3 : ℝ) ^ (2 * K + 1) := pow_le_pow_left₀ hz hz' _
    have h2 : (1 - z ^ 2)⁻¹ ≤ (1 - (1 / 3 : ℝ) ^ 2)⁻¹ := by rw [inv_le_inv₀ (by nlinarith) (by norm_num)]; nlinarith
    calc 2 * z ^ (2 * K + 1) * (1 - z ^ 2)⁻¹
        ≤ 2 * (1 / 3 : ℝ) ^ (2 * K + 1) * (1 - z ^ 2)⁻¹ := by apply mul_le_mul_of_nonneg_right _ (by rw [inv_nonneg]; nlinarith); exact mul_le_mul_of_nonneg_left h1 (by norm_num)
      _ ≤ 2 * (1 / 3 : ℝ) ^ (2 * K + 1) * (1 - (1 / 3 : ℝ) ^ 2)⁻¹ := by apply mul_le_mul_of_nonneg_left h2 (by norm_num)
  obtain ⟨h2lo, h2hi⟩ := log_two_bounds16_f758
  have hb : (0 : ℝ) ≤ b := Nat.cast_nonneg b
  have hzdef : z = ((m : ℝ) - (2 : ℝ) ^ Nat.log 2 m) / ((m : ℝ) + (2 : ℝ) ^ Nat.log 2 m) := by simp [z, p, b]
  rw [hzdef]
  constructor
  · linarith [mul_le_mul_of_nonneg_left h2lo hb, hl]
  · linarith [mul_le_mul_of_nonneg_left h2hi hb, hu, htail]
private lemma log_tightQ_f758 (m K : ℕ) (hm : 1 ≤ m) : ((((Nat.log 2 m : ℚ) * (6931471805599453 / 10 ^ 16) + (∑ k ∈ Finset.range K, (2 : ℚ) * (1 / (2 * (k : ℚ) + 1)) * ((((m : ℚ) - (2 : ℚ) ^ Nat.log 2 m) / ((m : ℚ) + (2 : ℚ) ^ Nat.log 2 m)) ^ (2 * k + 1)))) : ℚ) : ℝ) ≤ Real.log m ∧ Real.log m ≤ ((((Nat.log 2 m : ℚ) * (6931471805599454 / 10 ^ 16) + (∑ k ∈ Finset.range K, (2 : ℚ) * (1 / (2 * (k : ℚ) + 1)) * ((((m : ℚ) - (2 : ℚ) ^ Nat.log 2 m) / ((m : ℚ) + (2 : ℚ) ^ Nat.log 2 m)) ^ (2 * k + 1))) + 2 * (1 / 3 : ℚ) ^ (2 * K + 1) * (1 - (1 / 3 : ℚ) ^ 2)⁻¹) : ℚ) : ℝ) := by
  have h := log_tight_f758 m K hm
  have hterm (k : ℕ) : (((2 : ℚ) * (1 / (2 * (k : ℚ) + 1)) * ((((m : ℚ) - (2 : ℚ) ^ Nat.log 2 m) / ((m : ℚ) + (2 : ℚ) ^ Nat.log 2 m)) ^ (2 * k + 1)) : ℚ) : ℝ) = (2 : ℝ) * (1 / (2 * (k : ℝ) + 1)) * (((m : ℝ) - (2 : ℝ) ^ Nat.log 2 m) / ((m : ℝ) + (2 : ℝ) ^ Nat.log 2 m)) ^ (2 * k + 1) := by push_cast; ring
  have hsum : (((∑ k ∈ Finset.range K, (2 : ℚ) * (1 / (2 * (k : ℚ) + 1)) * ((((m : ℚ) - (2 : ℚ) ^ Nat.log 2 m) / ((m : ℚ) + (2 : ℚ) ^ Nat.log 2 m)) ^ (2 * k + 1))) : ℚ) : ℝ) = ∑ k ∈ Finset.range K, (2 : ℝ) * (1 / (2 * (k : ℝ) + 1)) * (((m : ℝ) - (2 : ℝ) ^ Nat.log 2 m) / ((m : ℝ) + (2 : ℝ) ^ Nat.log 2 m)) ^ (2 * k + 1) := by rw [Rat.cast_sum]; exact Finset.sum_congr rfl (fun k _ => hterm k)
  have htail : ((2 * (1 / 3 : ℚ) ^ (2 * K + 1) * (1 - (1 / 3 : ℚ) ^ 2)⁻¹ : ℚ) : ℝ) = 2 * (1 / 3 : ℝ) ^ (2 * K + 1) * (1 - (1 / 3 : ℝ) ^ 2)⁻¹ := by push_cast; ring
  constructor
  · have e : ((((Nat.log 2 m : ℚ) * (6931471805599453 / 10 ^ 16) + (∑ k ∈ Finset.range K, (2 : ℚ) * (1 / (2 * (k : ℚ) + 1)) * ((((m : ℚ) - (2 : ℚ) ^ Nat.log 2 m) / ((m : ℚ) + (2 : ℚ) ^ Nat.log 2 m)) ^ (2 * k + 1)))) : ℚ) : ℝ) = ((Nat.log 2 m : ℝ) * ((6931471805599453 / 10 ^ 16 : ℚ) : ℝ) + ∑ k ∈ Finset.range K, (2 : ℝ) * (1 / (2 * (k : ℝ) + 1)) * (((m : ℝ) - (2 : ℝ) ^ Nat.log 2 m) / ((m : ℝ) + (2 : ℝ) ^ Nat.log 2 m)) ^ (2 * k + 1)) := by
      have hcl : ((Nat.log 2 m : ℚ) : ℝ) = (Nat.log 2 m : ℝ) := by push_cast; ring
      rw [Rat.cast_add, Rat.cast_mul, hsum, hcl]
    rw [e]; exact h.1
  · have e : ((((Nat.log 2 m : ℚ) * (6931471805599454 / 10 ^ 16) + (∑ k ∈ Finset.range K, (2 : ℚ) * (1 / (2 * (k : ℚ) + 1)) * ((((m : ℚ) - (2 : ℚ) ^ Nat.log 2 m) / ((m : ℚ) + (2 : ℚ) ^ Nat.log 2 m)) ^ (2 * k + 1))) + 2 * (1 / 3 : ℚ) ^ (2 * K + 1) * (1 - (1 / 3 : ℚ) ^ 2)⁻¹) : ℚ) : ℝ) = ((Nat.log 2 m : ℝ) * ((6931471805599454 / 10 ^ 16 : ℚ) : ℝ) + ∑ k ∈ Finset.range K, (2 : ℝ) * (1 / (2 * (k : ℝ) + 1)) * (((m : ℝ) - (2 : ℝ) ^ Nat.log 2 m) / ((m : ℝ) + (2 : ℝ) ^ Nat.log 2 m)) ^ (2 * k + 1) + 2 * (1 / 3 : ℝ) ^ (2 * K + 1) * (1 - (1 / 3 : ℝ) ^ 2)⁻¹) := by
      have hcl : ((Nat.log 2 m : ℚ) : ℝ) = (Nat.log 2 m : ℝ) := by push_cast; ring
      rw [Rat.cast_add, Rat.cast_add, Rat.cast_mul, hsum, htail, hcl]
    rw [e]; exact h.2
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private lemma harmonic4096_lower_int_f758 : (∑ k ∈ Finset.range 4096, ((10 ^ 15 : ℕ) / (k + 1))) = (8895103896964326 : ℕ) := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private lemma harmonic4096_lower_f758 : (8895103896964326 / 10 ^ 15 : ℚ) ≤ harmonic 4096 := by
  have hint := harmonic4096_lower_int_f758
  unfold harmonic
  have hle : (∑ k ∈ Finset.range 4096, (((10 ^ 15 : ℕ) / (k + 1) : ℕ) : ℚ) / 10 ^ 15) ≤ ∑ k ∈ Finset.range 4096, ((↑(k + 1) : ℚ))⁻¹ := by
    apply Finset.sum_le_sum
    intro k hk
    have hdiv : (((10 ^ 15 : ℕ) / (k + 1) : ℕ) : ℚ) ≤ (10 ^ 15 : ℚ) / (k + 1) := by
      have hm := Nat.div_mul_le_self (10 ^ 15) (k + 1)
      have hcast : ((((10 ^ 15 : ℕ) / (k + 1) : ℕ) : ℚ)) * ((k + 1 : ℕ) : ℚ) ≤ (10 ^ 15 : ℚ) := by exact_mod_cast hm
      rw [le_div_iff₀ (by positivity)]
      simpa using hcast
    calc (((10 ^ 15 : ℕ) / (k + 1) : ℕ) : ℚ) / 10 ^ 15
        = (((10 ^ 15 : ℕ) / (k + 1) : ℕ) : ℚ) * (10 ^ 15 : ℚ)⁻¹ := by rw [div_eq_mul_inv]
      _ ≤ ((10 ^ 15 : ℚ) / (k + 1)) * (10 ^ 15 : ℚ)⁻¹ := by exact mul_le_mul_of_nonneg_right hdiv (by positivity)
      _ = ((↑(k + 1) : ℚ))⁻¹ := by
          have h15 : (10 ^ 15 : ℚ) ≠ 0 := by norm_num
          field_simp [h15]
          push_cast
          ring
  have hsum_eq : (∑ k ∈ Finset.range 4096, (((10 ^ 15 : ℕ) / (k + 1) : ℕ) : ℚ) / 10 ^ 15) = (8895103896964326 / 10 ^ 15 : ℚ) := by
    calc (∑ k ∈ Finset.range 4096, (((10 ^ 15 : ℕ) / (k + 1) : ℕ) : ℚ) / 10 ^ 15)
        = (((∑ k ∈ Finset.range 4096, ((10 ^ 15 : ℕ) / (k + 1))) : ℕ) : ℚ) / 10 ^ 15 := by rw [Nat.cast_sum, Finset.sum_div]
      _ = (8895103896964326 : ℚ) / 10 ^ 15 := by rw [hint]; norm_num
      _ = (8895103896964326 / 10 ^ 15 : ℚ) := by norm_num
  linarith
private lemma gamma_lower_f758 : (1443039149831203 / 2500000000000000 : ℝ) ≤ eulerMascheroniConstant := by
  have h := LeanLab.RieselVaughan1983.emSeq_le_gamma 4095
  have hH : ((8895103896964326 / 10 ^ 15 : ℚ) : ℝ) ≤ (harmonic 4096 : ℝ) := by exact_mod_cast harmonic4096_lower_f758
  have hl : Real.log 2 ≤ ((6931471805599454 / 10 ^ 16 : ℚ) : ℝ) := log_two_bounds16_f758.2
  have he : Real.log (((4095 : ℕ) : ℝ) + 1) = 12 * Real.log 2 := by
    have h4096 : (((4095 : ℕ) : ℝ) + 1) = (4096 : ℝ) := by norm_num
    rw [h4096]
    have h2 : (4096 : ℝ) = (2 : ℝ) ^ 12 := by norm_num
    rw [h2, Real.log_pow]
    norm_num
  unfold LeanLab.RieselVaughan1983.emSeq at h
  rw [he] at h
  have h' : (harmonic 4096 : ℝ) - 12 * Real.log 2 - 1 / 8192 ≤ eulerMascheroniConstant := by convert h using 2 <;> norm_num
  have hlog2 : 12 * Real.log 2 ≤ 12 * ((6931471805599454 / 10 ^ 16 : ℚ) : ℝ) :=
    mul_le_mul_of_nonneg_left hl (by norm_num)
  have hrat : (1443039149831203 / 2500000000000000 : ℝ) ≤ ((8895103896964326 / 10 ^ 15 : ℚ) : ℝ) - 12 * ((6931471805599454 / 10 ^ 16 : ℚ) : ℝ) - 1 / 8192 := by norm_num
  linarith
private lemma rat_floor_le_cast_f758 (q : ℚ) : (((⌊q⌋ : ℤ)) : ℝ) ≤ (q : ℝ) := by have h : (((⌊q⌋ : ℤ)) : ℚ) ≤ q := Int.floor_le q; exact_mod_cast h
private lemma rat_lt_floor_add_one_cast_f758 (q : ℚ) : (q : ℝ) < (((⌊q⌋ : ℤ)) : ℝ) + 1 := by
  have h : q < (((⌊q⌋ : ℤ) + 1 : ℤ) : ℚ) := by push_cast; exact Int.lt_floor_add_one q
  have h2 : (q : ℝ) < ((((⌊q⌋ : ℤ) + 1 : ℤ)) : ℝ) := by exact_mod_cast h
  push_cast at h2 ⊢
  linarith
private lemma floor_lower_of_log_f758 (m : ℕ) (hm : 2 ≤ m) (q : ℚ) (hq : (q : ℝ) ≤ Real.log m) : (((⌊q * 10 ^ 15 / (m : ℚ) ^ 2⌋ : ℤ) : ℝ) / 10 ^ 15) ≤ Real.log m / (m : ℝ) ^ 2 := by
  have hfl := rat_floor_le_cast_f758 (q * 10 ^ 15 / (m : ℚ) ^ 2)
  have hm0 : (0 : ℝ) < (m : ℝ) ^ 2 := by
    have h2 : (2 : ℝ) ≤ m := by exact_mod_cast hm
    nlinarith
  calc (((⌊q * 10 ^ 15 / (m : ℚ) ^ 2⌋ : ℤ) : ℝ) / 10 ^ 15)
      ≤ (((q * 10 ^ 15 / (m : ℚ) ^ 2 : ℚ) : ℝ) / 10 ^ 15) :=
        div_le_div_of_nonneg_right hfl (by norm_num)
    _ = (q : ℝ) / (m : ℝ) ^ 2 := by push_cast; field_simp
    _ ≤ Real.log m / (m : ℝ) ^ 2 := div_le_div_of_nonneg_right hq hm0.le
private lemma floor_upper_of_log_f758 (m : ℕ) (hm : 2 ≤ m) (q : ℚ) (hq : Real.log m ≤ (q : ℝ)) : Real.log m / (m : ℝ) ^ 2 ≤ ((((⌊q * 10 ^ 15 / (m : ℚ) ^ 2⌋ : ℤ) : ℝ) + 1) / 10 ^ 15) := by
  have hfl := rat_lt_floor_add_one_cast_f758 (q * 10 ^ 15 / (m : ℚ) ^ 2)
  have hm0 : (0 : ℝ) < (m : ℝ) ^ 2 := by
    have h2 : (2 : ℝ) ≤ m := by exact_mod_cast hm
    nlinarith
  have h1 : Real.log m / (m : ℝ) ^ 2 ≤ (q : ℝ) / (m : ℝ) ^ 2 :=
    div_le_div_of_nonneg_right hq hm0.le
  have h2 : (q : ℝ) / (m : ℝ) ^ 2 < ((((⌊q * 10 ^ 15 / (m : ℚ) ^ 2⌋ : ℤ) : ℝ) + 1) / 10 ^ 15) := by
    have heq : (q : ℝ) / (m : ℝ) ^ 2 = (((q * 10 ^ 15 / (m : ℚ) ^ 2 : ℚ) : ℝ)) / 10 ^ 15 := by push_cast; field_simp
    rw [heq]
    exact div_lt_div_of_pos_right hfl (by norm_num)
  linarith
private lemma b_bd_2_f758 : (173286795139986 : ℝ) / 10 ^ 15 ≤ Real.log (2 : ℝ) / (2 : ℝ) ^ 2 ∧ Real.log (2 : ℝ) / (2 : ℝ) ^ 2 ≤ ((173286795140650 : ℝ) + 1) / 10 ^ 15 := by
  have hLl : (6931471805599453 / 10000000000000000 : ℚ) = ((Nat.log 2 2 : ℚ) * (6931471805599453 / 10 ^ 16) + ∑ k ∈ Finset.range 12, (2 : ℚ) * (1 / (2 * (k : ℚ) + 1)) * ((((2 : ℕ) : ℚ) - (2 : ℚ) ^ Nat.log 2 2) / (((2 : ℕ) : ℚ) + (2 : ℚ) ^ Nat.log 2 2)) ^ (2 * k + 1)) := by decide +kernel
  have hLu : (326275394865678988927780229 / 470715894135000000000000000 : ℚ) = ((Nat.log 2 2 : ℚ) * (6931471805599454 / 10 ^ 16) + (∑ k ∈ Finset.range 12, (2 : ℚ) * (1 / (2 * (k : ℚ) + 1)) * ((((2 : ℕ) : ℚ) - (2 : ℚ) ^ Nat.log 2 2) / (((2 : ℕ) : ℚ) + (2 : ℚ) ^ Nat.log 2 2)) ^ (2 * k + 1)) + 2 * (1 / 3 : ℚ) ^ (2 * 12 + 1) * (1 - (1 / 3 : ℚ) ^ 2)⁻¹) := by decide +kernel
  have hl := (log_tightQ_f758 2 12 (by norm_num)).1
  have hu := (log_tightQ_f758 2 12 (by norm_num)).2
  rw [← hLl] at hl
  rw [← hLu] at hu
  have hfl : ⌊(6931471805599453 / 10000000000000000 : ℚ) * 10 ^ 15 / (((2 : ℕ) : ℚ) ^ 2)⌋ = (173286795139986 : ℤ) := by decide +kernel
  have hfu : ⌊(326275394865678988927780229 / 470715894135000000000000000 : ℚ) * 10 ^ 15 / (((2 : ℕ) : ℚ) ^ 2)⌋ = (173286795140650 : ℤ) := by decide +kernel
  have h1 := floor_lower_of_log_f758 2 (by norm_num) (6931471805599453 / 10000000000000000 : ℚ) hl
  have h2 := floor_upper_of_log_f758 2 (by norm_num) (326275394865678988927780229 / 470715894135000000000000000 : ℚ) hu
  rw [hfl] at h1
  rw [hfu] at h2
  constructor
  · simpa using h1
  · simpa using h2
private lemma b_bd_3_f758 : (122068032074234 : ℝ) / 10 ^ 15 ≤ Real.log (3 : ℝ) / (3 : ℝ) ^ 2 ∧ Real.log (3 : ℝ) / (3 : ℝ) ^ 2 ≤ ((122068032074529 : ℝ) + 1) / 10 ^ 15 := by
  have hLl : (57443570741305562429313837229 / 52287391406250000000000000000 : ℚ) = ((Nat.log 2 3 : ℚ) * (6931471805599453 / 10 ^ 16) + ∑ k ∈ Finset.range 12, (2 : ℚ) * (1 / (2 * (k : ℚ) + 1)) * ((((3 : ℕ) : ℚ) - (2 : ℚ) ^ Nat.log 2 3) / (((3 : ℕ) : ℚ) + (2 : ℚ) ^ Nat.log 2 3)) ^ (2 * k + 1)) := by decide +kernel
  have hLu : (300440019598512603296355087819388483181 / 273472291086440930859375000000000000000 : ℚ) = ((Nat.log 2 3 : ℚ) * (6931471805599454 / 10 ^ 16) + (∑ k ∈ Finset.range 12, (2 : ℚ) * (1 / (2 * (k : ℚ) + 1)) * ((((3 : ℕ) : ℚ) - (2 : ℚ) ^ Nat.log 2 3) / (((3 : ℕ) : ℚ) + (2 : ℚ) ^ Nat.log 2 3)) ^ (2 * k + 1)) + 2 * (1 / 3 : ℚ) ^ (2 * 12 + 1) * (1 - (1 / 3 : ℚ) ^ 2)⁻¹) := by decide +kernel
  have hl := (log_tightQ_f758 3 12 (by norm_num)).1
  have hu := (log_tightQ_f758 3 12 (by norm_num)).2
  rw [← hLl] at hl
  rw [← hLu] at hu
  have hfl : ⌊(57443570741305562429313837229 / 52287391406250000000000000000 : ℚ) * 10 ^ 15 / (((3 : ℕ) : ℚ) ^ 2)⌋ = (122068032074234 : ℤ) := by decide +kernel
  have hfu : ⌊(300440019598512603296355087819388483181 / 273472291086440930859375000000000000000 : ℚ) * 10 ^ 15 / (((3 : ℕ) : ℚ) ^ 2)⌋ = (122068032074529 : ℤ) := by decide +kernel
  have h1 := floor_lower_of_log_f758 3 (by norm_num) (57443570741305562429313837229 / 52287391406250000000000000000 : ℚ) hl
  have h2 := floor_upper_of_log_f758 3 (by norm_num) (300440019598512603296355087819388483181 / 273472291086440930859375000000000000000 : ℚ) hu
  rw [hfl] at h1
  rw [hfu] at h2
  constructor
  · simpa using h1
  · simpa using h2
private lemma b_bd_4_f758 : (86643397569993 : ℝ) / 10 ^ 15 ≤ Real.log (4 : ℝ) / (4 : ℝ) ^ 2 ∧ Real.log (4 : ℝ) / (4 : ℝ) ^ 2 ≤ ((86643397570159 : ℝ) + 1) / 10 ^ 15 := by
  have hLl : (6931471805599453 / 5000000000000000 : ℚ) = ((Nat.log 2 4 : ℚ) * (6931471805599453 / 10 ^ 16) + ∑ k ∈ Finset.range 12, (2 : ℚ) * (1 / (2 * (k : ℚ) + 1)) * ((((4 : ℕ) : ℚ) - (2 : ℚ) ^ Nat.log 2 4) / (((4 : ℕ) : ℚ) + (2 : ℚ) ^ Nat.log 2 4)) ^ (2 * k + 1)) := by decide +kernel
  have hLu : (326275394865053988927780229 / 235357947067500000000000000 : ℚ) = ((Nat.log 2 4 : ℚ) * (6931471805599454 / 10 ^ 16) + (∑ k ∈ Finset.range 12, (2 : ℚ) * (1 / (2 * (k : ℚ) + 1)) * ((((4 : ℕ) : ℚ) - (2 : ℚ) ^ Nat.log 2 4) / (((4 : ℕ) : ℚ) + (2 : ℚ) ^ Nat.log 2 4)) ^ (2 * k + 1)) + 2 * (1 / 3 : ℚ) ^ (2 * 12 + 1) * (1 - (1 / 3 : ℚ) ^ 2)⁻¹) := by decide +kernel
  have hl := (log_tightQ_f758 4 12 (by norm_num)).1
  have hu := (log_tightQ_f758 4 12 (by norm_num)).2
  rw [← hLl] at hl
  rw [← hLu] at hu
  have hfl : ⌊(6931471805599453 / 5000000000000000 : ℚ) * 10 ^ 15 / (((4 : ℕ) : ℚ) ^ 2)⌋ = (86643397569993 : ℤ) := by decide +kernel
  have hfu : ⌊(326275394865053988927780229 / 235357947067500000000000000 : ℚ) * 10 ^ 15 / (((4 : ℕ) : ℚ) ^ 2)⌋ = (86643397570159 : ℤ) := by decide +kernel
  have h1 := floor_lower_of_log_f758 4 (by norm_num) (6931471805599453 / 5000000000000000 : ℚ) hl
  have h2 := floor_upper_of_log_f758 4 (by norm_num) (326275394865053988927780229 / 235357947067500000000000000 : ℚ) hu
  rw [hfl] at h1
  rw [hfu] at h2
  constructor
  · simpa using h1
  · simpa using h2
private lemma b_bd_5_f758 : (64377516497364 : ℝ) / 10 ^ 15 ≤ Real.log (5 : ℝ) / (5 : ℝ) ^ 2 ∧ Real.log (5 : ℝ) / (5 : ℝ) ^ 2 ≤ ((64377516497470 : ℝ) + 1) / 10 ^ 15 := by
  have hLl : (530379078917426916785612516832138202915545073 / 329543050290946645361490987705000000000000000 : ℚ) = ((Nat.log 2 5 : ℚ) * (6931471805599453 / 10 ^ 16) + ∑ k ∈ Finset.range 12, (2 : ℚ) * (1 / (2 * (k : ℚ) + 1)) * ((((5 : ℕ) : ℚ) - (2 : ℚ) ^ Nat.log 2 5) / (((5 : ℕ) : ℚ) + (2 : ℚ) ^ Nat.log 2 5)) ^ (2 * k + 1)) := by decide +kernel
  have hLu : (265189539459151047012849593000108637606871307 / 164771525145473322680745493852500000000000000 : ℚ) = ((Nat.log 2 5 : ℚ) * (6931471805599454 / 10 ^ 16) + (∑ k ∈ Finset.range 12, (2 : ℚ) * (1 / (2 * (k : ℚ) + 1)) * ((((5 : ℕ) : ℚ) - (2 : ℚ) ^ Nat.log 2 5) / (((5 : ℕ) : ℚ) + (2 : ℚ) ^ Nat.log 2 5)) ^ (2 * k + 1)) + 2 * (1 / 3 : ℚ) ^ (2 * 12 + 1) * (1 - (1 / 3 : ℚ) ^ 2)⁻¹) := by decide +kernel
  have hl := (log_tightQ_f758 5 12 (by norm_num)).1
  have hu := (log_tightQ_f758 5 12 (by norm_num)).2
  rw [← hLl] at hl
  rw [← hLu] at hu
  have hfl : ⌊(530379078917426916785612516832138202915545073 / 329543050290946645361490987705000000000000000 : ℚ) * 10 ^ 15 / (((5 : ℕ) : ℚ) ^ 2)⌋ = (64377516497364 : ℤ) := by decide +kernel
  have hfu : ⌊(265189539459151047012849593000108637606871307 / 164771525145473322680745493852500000000000000 : ℚ) * 10 ^ 15 / (((5 : ℕ) : ℚ) ^ 2)⌋ = (64377516497470 : ℤ) := by decide +kernel
  have h1 := floor_lower_of_log_f758 5 (by norm_num) (530379078917426916785612516832138202915545073 / 329543050290946645361490987705000000000000000 : ℚ) hl
  have h2 := floor_upper_of_log_f758 5 (by norm_num) (265189539459151047012849593000108637606871307 / 164771525145473322680745493852500000000000000 : ℚ) hu
  rw [hfl] at h1
  rw [hfu] at h2
  constructor
  · simpa using h1
  · simpa using h2
private lemma b_bd_6_f758 : (49771096367445 : ℝ) / 10 ^ 15 ≤ Real.log (6 : ℝ) / (6 : ℝ) ^ 2 ∧ Real.log (6 : ℝ) / (6 : ℝ) ^ 2 ≤ ((49771096367519 : ℝ) + 1) / 10 ^ 15 := by
  have hLl : (46843214336691031685751957677 / 26143695703125000000000000000 : ℚ) = ((Nat.log 2 6 : ℚ) * (6931471805599453 / 10 ^ 16) + ∑ k ∈ Finset.range 12, (2 : ℚ) * (1 / (2 * (k : ℚ) + 1)) * ((((6 : ℕ) : ℚ) - (2 : ℚ) ^ Nat.log 2 6) / (((6 : ℕ) : ℚ) + (2 : ℚ) ^ Nat.log 2 6)) ^ (2 * k + 1)) := by decide +kernel
  have hLu : (244998283563173911089709723619156780653 / 136736145543220465429687500000000000000 : ℚ) = ((Nat.log 2 6 : ℚ) * (6931471805599454 / 10 ^ 16) + (∑ k ∈ Finset.range 12, (2 : ℚ) * (1 / (2 * (k : ℚ) + 1)) * ((((6 : ℕ) : ℚ) - (2 : ℚ) ^ Nat.log 2 6) / (((6 : ℕ) : ℚ) + (2 : ℚ) ^ Nat.log 2 6)) ^ (2 * k + 1)) + 2 * (1 / 3 : ℚ) ^ (2 * 12 + 1) * (1 - (1 / 3 : ℚ) ^ 2)⁻¹) := by decide +kernel
  have hl := (log_tightQ_f758 6 12 (by norm_num)).1
  have hu := (log_tightQ_f758 6 12 (by norm_num)).2
  rw [← hLl] at hl
  rw [← hLu] at hu
  have hfl : ⌊(46843214336691031685751957677 / 26143695703125000000000000000 : ℚ) * 10 ^ 15 / (((6 : ℕ) : ℚ) ^ 2)⌋ = (49771096367445 : ℤ) := by decide +kernel
  have hfu : ⌊(244998283563173911089709723619156780653 / 136736145543220465429687500000000000000 : ℚ) * 10 ^ 15 / (((6 : ℕ) : ℚ) ^ 2)⌋ = (49771096367519 : ℤ) := by decide +kernel
  have h1 := floor_lower_of_log_f758 6 (by norm_num) (46843214336691031685751957677 / 26143695703125000000000000000 : ℚ) hl
  have h2 := floor_upper_of_log_f758 6 (by norm_num) (244998283563173911089709723619156780653 / 136736145543220465429687500000000000000 : ℚ) hu
  rw [hfl] at h1
  rw [hfu] at h2
  constructor
  · simpa using h1
  · simpa using h2
private lemma b_bd_7_f758 : (39712452021536 : ℝ) / 10 ^ 15 ≤ Real.log (7 : ℝ) / (7 : ℝ) ^ 2 ∧ Real.log (7 : ℝ) / (7 : ℝ) ^ 2 ≤ ((39712452021591 : ℝ) + 1) / 10 ^ 15 := by
  have hLl : (5889742350876079882340292528719916695774222177 / 3026728831100137089480862853545000000000000000 : ℚ) = ((Nat.log 2 7 : ℚ) * (6931471805599453 / 10 ^ 16) + ∑ k ∈ Finset.range 12, (2 : ℚ) * (1 / (2 * (k : ℚ) + 1)) * ((((7 : ℕ) : ℚ) - (2 : ℚ) ^ Nat.log 2 7) / (((7 : ℕ) : ℚ) + (2 : ℚ) ^ Nat.log 2 7)) ^ (2 * k + 1)) := by decide +kernel
  have hLu : (277239533692119453838424517245259199221318123367914712361 / 142472936803548442579606086107774222945857500000000000000 : ℚ) = ((Nat.log 2 7 : ℚ) * (6931471805599454 / 10 ^ 16) + (∑ k ∈ Finset.range 12, (2 : ℚ) * (1 / (2 * (k : ℚ) + 1)) * ((((7 : ℕ) : ℚ) - (2 : ℚ) ^ Nat.log 2 7) / (((7 : ℕ) : ℚ) + (2 : ℚ) ^ Nat.log 2 7)) ^ (2 * k + 1)) + 2 * (1 / 3 : ℚ) ^ (2 * 12 + 1) * (1 - (1 / 3 : ℚ) ^ 2)⁻¹) := by decide +kernel
  have hl := (log_tightQ_f758 7 12 (by norm_num)).1
  have hu := (log_tightQ_f758 7 12 (by norm_num)).2
  rw [← hLl] at hl
  rw [← hLu] at hu
  have hfl : ⌊(5889742350876079882340292528719916695774222177 / 3026728831100137089480862853545000000000000000 : ℚ) * 10 ^ 15 / (((7 : ℕ) : ℚ) ^ 2)⌋ = (39712452021536 : ℤ) := by decide +kernel
  have hfu : ⌊(277239533692119453838424517245259199221318123367914712361 / 142472936803548442579606086107774222945857500000000000000 : ℚ) * 10 ^ 15 / (((7 : ℕ) : ℚ) ^ 2)⌋ = (39712452021591 : ℤ) := by decide +kernel
  have h1 := floor_lower_of_log_f758 7 (by norm_num) (5889742350876079882340292528719916695774222177 / 3026728831100137089480862853545000000000000000 : ℚ) hl
  have h2 := floor_upper_of_log_f758 7 (by norm_num) (277239533692119453838424517245259199221318123367914712361 / 142472936803548442579606086107774222945857500000000000000 : ℚ) hu
  rw [hfl] at h1
  rw [hfu] at h2
  constructor
  · simpa using h1
  · simpa using h2
private lemma b_bd_8_f758 : (32491274088747 : ℝ) / 10 ^ 15 ≤ Real.log (8 : ℝ) / (8 : ℝ) ^ 2 ∧ Real.log (8 : ℝ) / (8 : ℝ) ^ 2 ≤ ((32491274088788 : ℝ) + 1) / 10 ^ 15 := by
  have hLl : (20794415416798359 / 10000000000000000 : ℚ) = ((Nat.log 2 8 : ℚ) * (6931471805599453 / 10 ^ 16) + ∑ k ∈ Finset.range 12, (2 : ℚ) * (1 / (2 * (k : ℚ) + 1)) * ((((8 : ℕ) : ℚ) - (2 : ℚ) ^ Nat.log 2 8) / (((8 : ℕ) : ℚ) + (2 : ℚ) ^ Nat.log 2 8)) ^ (2 * k + 1)) := by decide +kernel
  have hLu : (978826184594536966783340687 / 470715894135000000000000000 : ℚ) = ((Nat.log 2 8 : ℚ) * (6931471805599454 / 10 ^ 16) + (∑ k ∈ Finset.range 12, (2 : ℚ) * (1 / (2 * (k : ℚ) + 1)) * ((((8 : ℕ) : ℚ) - (2 : ℚ) ^ Nat.log 2 8) / (((8 : ℕ) : ℚ) + (2 : ℚ) ^ Nat.log 2 8)) ^ (2 * k + 1)) + 2 * (1 / 3 : ℚ) ^ (2 * 12 + 1) * (1 - (1 / 3 : ℚ) ^ 2)⁻¹) := by decide +kernel
  have hl := (log_tightQ_f758 8 12 (by norm_num)).1
  have hu := (log_tightQ_f758 8 12 (by norm_num)).2
  rw [← hLl] at hl
  rw [← hLu] at hu
  have hfl : ⌊(20794415416798359 / 10000000000000000 : ℚ) * 10 ^ 15 / (((8 : ℕ) : ℚ) ^ 2)⌋ = (32491274088747 : ℤ) := by decide +kernel
  have hfu : ⌊(978826184594536966783340687 / 470715894135000000000000000 : ℚ) * 10 ^ 15 / (((8 : ℕ) : ℚ) ^ 2)⌋ = (32491274088788 : ℤ) := by decide +kernel
  have h1 := floor_lower_of_log_f758 8 (by norm_num) (20794415416798359 / 10000000000000000 : ℚ) hl
  have h2 := floor_upper_of_log_f758 8 (by norm_num) (978826184594536966783340687 / 470715894135000000000000000 : ℚ) hu
  rw [hfl] at h1
  rw [hfu] at h2
  constructor
  · simpa using h1
  · simpa using h2
private lemma b_bd_9_f758 : (27126229349829 : ℝ) / 10 ^ 15 ≤ Real.log (9 : ℝ) / (9 : ℝ) ^ 2 ∧ Real.log (9 : ℝ) / (9 : ℝ) ^ 2 ≤ ((27126229349862 : ℝ) + 1) / 10 ^ 15 := by
  have hLl : (246751399085911557483931933372093703602490417175173 / 112301401336525125175114671792397470000000000000000 : ℚ) = ((Nat.log 2 9 : ℚ) * (6931471805599453 / 10 ^ 16) + ∑ k ∈ Finset.range 12, (2 : ℚ) * (1 / (2 * (k : ℚ) + 1)) * ((((9 : ℕ) : ℚ) - (2 : ℚ) ^ Nat.log 2 9) / (((9 : ℕ) : ℚ) + (2 : ℚ) ^ Nat.log 2 9)) ^ (2 * k + 1)) := by decide +kernel
  have hLu : (1290553393888083034142961001555174732189564437172357505854021 / 587356161585954537007743346487949313181798205000000000000000 : ℚ) = ((Nat.log 2 9 : ℚ) * (6931471805599454 / 10 ^ 16) + (∑ k ∈ Finset.range 12, (2 : ℚ) * (1 / (2 * (k : ℚ) + 1)) * ((((9 : ℕ) : ℚ) - (2 : ℚ) ^ Nat.log 2 9) / (((9 : ℕ) : ℚ) + (2 : ℚ) ^ Nat.log 2 9)) ^ (2 * k + 1)) + 2 * (1 / 3 : ℚ) ^ (2 * 12 + 1) * (1 - (1 / 3 : ℚ) ^ 2)⁻¹) := by decide +kernel
  have hl := (log_tightQ_f758 9 12 (by norm_num)).1
  have hu := (log_tightQ_f758 9 12 (by norm_num)).2
  rw [← hLl] at hl
  rw [← hLu] at hu
  have hfl : ⌊(246751399085911557483931933372093703602490417175173 / 112301401336525125175114671792397470000000000000000 : ℚ) * 10 ^ 15 / (((9 : ℕ) : ℚ) ^ 2)⌋ = (27126229349829 : ℤ) := by decide +kernel
  have hfu : ⌊(1290553393888083034142961001555174732189564437172357505854021 / 587356161585954537007743346487949313181798205000000000000000 : ℚ) * 10 ^ 15 / (((9 : ℕ) : ℚ) ^ 2)⌋ = (27126229349862 : ℤ) := by decide +kernel
  have h1 := floor_lower_of_log_f758 9 (by norm_num) (246751399085911557483931933372093703602490417175173 / 112301401336525125175114671792397470000000000000000 : ℚ) hl
  have h2 := floor_upper_of_log_f758 9 (by norm_num) (1290553393888083034142961001555174732189564437172357505854021 / 587356161585954537007743346487949313181798205000000000000000 : ℚ) hu
  rw [hfl] at h1
  rw [hfu] at h2
  constructor
  · simpa using h1
  · simpa using h2
private lemma b_bd_10_f758 : (23025850929940 : ℝ) / 10 ^ 15 ≤ Real.log (10 : ℝ) / (10 : ℝ) ^ 2 ∧ Real.log (10 : ℝ) / (10 : ℝ) ^ 2 ≤ ((23025850929967 : ℝ) + 1) / 10 ^ 15 := by
  have hLl : (1517601830199441691412938564352414608746635219 / 659086100581893290722981975410000000000000000 : ℚ) = ((Nat.log 2 10 : ℚ) * (6931471805599453 / 10 ^ 16) + ∑ k ∈ Finset.range 12, (2 : ℚ) * (1 / (2 * (k : ℚ) + 1)) * ((((10 : ℕ) : ℚ) - (2 : ℚ) ^ Nat.log 2 10) / (((10 : ℕ) : ℚ) + (2 : ℚ) ^ Nat.log 2 10)) ^ (2 * k + 1)) := by decide +kernel
  have hLu : (758800915100596055900860980438950912820613921 / 329543050290946645361490987705000000000000000 : ℚ) = ((Nat.log 2 10 : ℚ) * (6931471805599454 / 10 ^ 16) + (∑ k ∈ Finset.range 12, (2 : ℚ) * (1 / (2 * (k : ℚ) + 1)) * ((((10 : ℕ) : ℚ) - (2 : ℚ) ^ Nat.log 2 10) / (((10 : ℕ) : ℚ) + (2 : ℚ) ^ Nat.log 2 10)) ^ (2 * k + 1)) + 2 * (1 / 3 : ℚ) ^ (2 * 12 + 1) * (1 - (1 / 3 : ℚ) ^ 2)⁻¹) := by decide +kernel
  have hl := (log_tightQ_f758 10 12 (by norm_num)).1
  have hu := (log_tightQ_f758 10 12 (by norm_num)).2
  rw [← hLl] at hl
  rw [← hLu] at hu
  have hfl : ⌊(1517601830199441691412938564352414608746635219 / 659086100581893290722981975410000000000000000 : ℚ) * 10 ^ 15 / (((10 : ℕ) : ℚ) ^ 2)⌋ = (23025850929940 : ℤ) := by decide +kernel
  have hfu : ⌊(758800915100596055900860980438950912820613921 / 329543050290946645361490987705000000000000000 : ℚ) * 10 ^ 15 / (((10 : ℕ) : ℚ) ^ 2)⌋ = (23025850929967 : ℤ) := by decide +kernel
  have h1 := floor_lower_of_log_f758 10 (by norm_num) (1517601830199441691412938564352414608746635219 / 659086100581893290722981975410000000000000000 : ℚ) hl
  have h2 := floor_upper_of_log_f758 10 (by norm_num) (758800915100596055900860980438950912820613921 / 329543050290946645361490987705000000000000000 : ℚ) hu
  rw [hfl] at h1
  rw [hfu] at h2
  constructor
  · simpa using h1
  · simpa using h2
private lemma b_bd_11_f758 : (19817316304118 : ℝ) / 10 ^ 15 ≤ Real.log (11 : ℝ) / (11 : ℝ) ^ 2 ∧ Real.log (11 : ℝ) / (11 : ℝ) ^ 2 ≤ ((19817316304140 : ℝ) + 1) / 10 ^ 15 := by
  have hLl : (345681253632900434251339993075376052954967356901653 / 144160279873059909536300640986524670000000000000000 : ℚ) = ((Nat.log 2 11 : ℚ) * (6931471805599453 / 10 ^ 16) + ∑ k ∈ Finset.range 12, (2 : ℚ) * (1 / (2 * (k : ℚ) + 1)) * ((((11 : ℕ) : ℚ) - (2 : ℚ) ^ Nat.log 2 11) / (((11 : ℕ) : ℚ) + (2 : ℚ) ^ Nat.log 2 11)) ^ (2 * k + 1)) := by decide +kernel
  have hLu : (16271766038969866566945112080905260775988856277487581274024829 / 6785853503919923961580196946214558852528581045000000000000000 : ℚ) = ((Nat.log 2 11 : ℚ) * (6931471805599454 / 10 ^ 16) + (∑ k ∈ Finset.range 12, (2 : ℚ) * (1 / (2 * (k : ℚ) + 1)) * ((((11 : ℕ) : ℚ) - (2 : ℚ) ^ Nat.log 2 11) / (((11 : ℕ) : ℚ) + (2 : ℚ) ^ Nat.log 2 11)) ^ (2 * k + 1)) + 2 * (1 / 3 : ℚ) ^ (2 * 12 + 1) * (1 - (1 / 3 : ℚ) ^ 2)⁻¹) := by decide +kernel
  have hl := (log_tightQ_f758 11 12 (by norm_num)).1
  have hu := (log_tightQ_f758 11 12 (by norm_num)).2
  rw [← hLl] at hl
  rw [← hLu] at hu
  have hfl : ⌊(345681253632900434251339993075376052954967356901653 / 144160279873059909536300640986524670000000000000000 : ℚ) * 10 ^ 15 / (((11 : ℕ) : ℚ) ^ 2)⌋ = (19817316304118 : ℤ) := by decide +kernel
  have hfu : ⌊(16271766038969866566945112080905260775988856277487581274024829 / 6785853503919923961580196946214558852528581045000000000000000 : ℚ) * 10 ^ 15 / (((11 : ℕ) : ℚ) ^ 2)⌋ = (19817316304140 : ℤ) := by decide +kernel
  have h1 := floor_lower_of_log_f758 11 (by norm_num) (345681253632900434251339993075376052954967356901653 / 144160279873059909536300640986524670000000000000000 : ℚ) hl
  have h2 := floor_upper_of_log_f758 11 (by norm_num) (16271766038969866566945112080905260775988856277487581274024829 / 6785853503919923961580196946214558852528581045000000000000000 : ℚ) hu
  rw [hfl] at h1
  rw [hfu] at h2
  constructor
  · simpa using h1
  · simpa using h2
private lemma b_bd_12_f758 : (17256296179083 : ℝ) / 10 ^ 15 ≤ Real.log (12 : ℝ) / (12 : ℝ) ^ 2 ∧ Real.log (12 : ℝ) / (12 : ℝ) ^ 2 ≤ ((17256296179101 : ℝ) + 1) / 10 ^ 15 := by
  have hLl : (129929286605458564313693993479 / 52287391406250000000000000000 : ℚ) = ((Nat.log 2 12 : ℚ) * (6931471805599453 / 10 ^ 16) + ∑ k ∈ Finset.range 12, (2 : ℚ) * (1 / (2 * (k : ℚ) + 1)) * ((((12 : ℕ) : ℚ) - (2 : ℚ) ^ Nat.log 2 12) / (((12 : ℕ) : ℚ) + (2 : ℚ) ^ Nat.log 2 12)) ^ (2 * k + 1)) := by decide +kernel
  have hLu : (679553114654183041062483806657238639431 / 273472291086440930859375000000000000000 : ℚ) = ((Nat.log 2 12 : ℚ) * (6931471805599454 / 10 ^ 16) + (∑ k ∈ Finset.range 12, (2 : ℚ) * (1 / (2 * (k : ℚ) + 1)) * ((((12 : ℕ) : ℚ) - (2 : ℚ) ^ Nat.log 2 12) / (((12 : ℕ) : ℚ) + (2 : ℚ) ^ Nat.log 2 12)) ^ (2 * k + 1)) + 2 * (1 / 3 : ℚ) ^ (2 * 12 + 1) * (1 - (1 / 3 : ℚ) ^ 2)⁻¹) := by decide +kernel
  have hl := (log_tightQ_f758 12 12 (by norm_num)).1
  have hu := (log_tightQ_f758 12 12 (by norm_num)).2
  rw [← hLl] at hl
  rw [← hLu] at hu
  have hfl : ⌊(129929286605458564313693993479 / 52287391406250000000000000000 : ℚ) * 10 ^ 15 / (((12 : ℕ) : ℚ) ^ 2)⌋ = (17256296179083 : ℤ) := by decide +kernel
  have hfu : ⌊(679553114654183041062483806657238639431 / 273472291086440930859375000000000000000 : ℚ) * 10 ^ 15 / (((12 : ℕ) : ℚ) ^ 2)⌋ = (17256296179101 : ℤ) := by decide +kernel
  have h1 := floor_lower_of_log_f758 12 (by norm_num) (129929286605458564313693993479 / 52287391406250000000000000000 : ℚ) hl
  have h2 := floor_upper_of_log_f758 12 (by norm_num) (679553114654183041062483806657238639431 / 273472291086440930859375000000000000000 : ℚ) hu
  rw [hfl] at h1
  rw [hfu] at h2
  constructor
  · simpa using h1
  · simpa using h2
private lemma b_bd_13_f758 : (15177215132908 : ℝ) / 10 ^ 15 ≤ Real.log (13 : ℝ) / (13 : ℝ) ^ 2 ∧ Real.log (13 : ℝ) / (13 : ℝ) ^ 2 ≤ ((15177215132924 : ℝ) + 1) / 10 ^ 15 := by
  have hLl : (70208382799926515406058223567853896370158395181683753 / 27372229629285903777759779629067543670000000000000000 : ℚ) = ((Nat.log 2 13 : ℚ) * (6931471805599453 / 10 ^ 16) + ∑ k ∈ Finset.range 12, (2 : ℚ) * (1 / (2 * (k : ℚ) + 1)) * ((((13 : ℕ) : ℚ) - (2 : ℚ) ^ Nat.log 2 13) / (((13 : ℕ) : ℚ) + (2 : ℚ) ^ Nat.log 2 13)) ^ (2 * k + 1)) := by decide +kernel
  have hLu : (11701397133333201897383890784451770375098713983657809 / 4562038271547650629626629938177923945000000000000000 : ℚ) = ((Nat.log 2 13 : ℚ) * (6931471805599454 / 10 ^ 16) + (∑ k ∈ Finset.range 12, (2 : ℚ) * (1 / (2 * (k : ℚ) + 1)) * ((((13 : ℕ) : ℚ) - (2 : ℚ) ^ Nat.log 2 13) / (((13 : ℕ) : ℚ) + (2 : ℚ) ^ Nat.log 2 13)) ^ (2 * k + 1)) + 2 * (1 / 3 : ℚ) ^ (2 * 12 + 1) * (1 - (1 / 3 : ℚ) ^ 2)⁻¹) := by decide +kernel
  have hl := (log_tightQ_f758 13 12 (by norm_num)).1
  have hu := (log_tightQ_f758 13 12 (by norm_num)).2
  rw [← hLl] at hl
  rw [← hLu] at hu
  have hfl : ⌊(70208382799926515406058223567853896370158395181683753 / 27372229629285903777759779629067543670000000000000000 : ℚ) * 10 ^ 15 / (((13 : ℕ) : ℚ) ^ 2)⌋ = (15177215132908 : ℤ) := by decide +kernel
  have hfu : ⌊(11701397133333201897383890784451770375098713983657809 / 4562038271547650629626629938177923945000000000000000 : ℚ) * 10 ^ 15 / (((13 : ℕ) : ℚ) ^ 2)⌋ = (15177215132924 : ℤ) := by decide +kernel
  have h1 := floor_lower_of_log_f758 13 (by norm_num) (70208382799926515406058223567853896370158395181683753 / 27372229629285903777759779629067543670000000000000000 : ℚ) hl
  have h2 := floor_upper_of_log_f758 13 (by norm_num) (11701397133333201897383890784451770375098713983657809 / 4562038271547650629626629938177923945000000000000000 : ℚ) hu
  rw [hfl] at h1
  rw [hfu] at h2
  constructor
  · simpa using h1
  · simpa using h2
private lemma b_bd_14_f758 : (13464578212322 : ℝ) / 10 ^ 15 ≤ Real.log (14 : ℝ) / (14 : ℝ) ^ 2 ∧ Real.log (14 : ℝ) / (14 : ℝ) ^ 2 ≤ ((13464578212336 : ℝ) + 1) / 10 ^ 15 := by
  have hLl : (15975421812945277573752751744463750087322666531 / 6053457662200274178961725707090000000000000000 : ℚ) = ((Nat.log 2 14 : ℚ) * (6931471805599453 / 10 ^ 16) + ∑ k ∈ Finset.range 12, (2 : ℚ) * (1 / (2 * (k : ℚ) + 1)) * ((((14 : ℕ) : ℚ) - (2 : ℚ) ^ Nat.log 2 14) / (((14 : ℕ) : ℚ) + (2 : ℚ) ^ Nat.log 2 14)) ^ (2 * k + 1)) := by decide +kernel
  have hLu : (751988496287188672787016110882629279321965245103744137083 / 284945873607096885159212172215548445891715000000000000000 : ℚ) = ((Nat.log 2 14 : ℚ) * (6931471805599454 / 10 ^ 16) + (∑ k ∈ Finset.range 12, (2 : ℚ) * (1 / (2 * (k : ℚ) + 1)) * ((((14 : ℕ) : ℚ) - (2 : ℚ) ^ Nat.log 2 14) / (((14 : ℕ) : ℚ) + (2 : ℚ) ^ Nat.log 2 14)) ^ (2 * k + 1)) + 2 * (1 / 3 : ℚ) ^ (2 * 12 + 1) * (1 - (1 / 3 : ℚ) ^ 2)⁻¹) := by decide +kernel
  have hl := (log_tightQ_f758 14 12 (by norm_num)).1
  have hu := (log_tightQ_f758 14 12 (by norm_num)).2
  rw [← hLl] at hl
  rw [← hLu] at hu
  have hfl : ⌊(15975421812945277573752751744463750087322666531 / 6053457662200274178961725707090000000000000000 : ℚ) * 10 ^ 15 / (((14 : ℕ) : ℚ) ^ 2)⌋ = (13464578212322 : ℤ) := by decide +kernel
  have hfu : ⌊(751988496287188672787016110882629279321965245103744137083 / 284945873607096885159212172215548445891715000000000000000 : ℚ) * 10 ^ 15 / (((14 : ℕ) : ℚ) ^ 2)⌋ = (13464578212336 : ℤ) := by decide +kernel
  have h1 := floor_lower_of_log_f758 14 (by norm_num) (15975421812945277573752751744463750087322666531 / 6053457662200274178961725707090000000000000000 : ℚ) hl
  have h2 := floor_upper_of_log_f758 14 (by norm_num) (751988496287188672787016110882629279321965245103744137083 / 284945873607096885159212172215548445891715000000000000000 : ℚ) hu
  rw [hfl] at h1
  rw [hfu] at h2
  constructor
  · simpa using h1
  · simpa using h2
private lemma b_bd_15_f758 : (12035778671565 : ℝ) / 10 ^ 15 ≤ Real.log (15 : ℝ) / (15 : ℝ) ^ 2 ∧ Real.log (15 : ℝ) / (15 : ℝ) ^ 2 ≤ ((12035778671577 : ℝ) + 1) / 10 ^ 15 := by
  have hLl : (5406370996461801851236577176163940483477203295967458019 / 1996407228441098682536486953269790867410000000000000000 : ℚ) = ((Nat.log 2 15 : ℚ) * (6931471805599453 / 10 ^ 16) + ∑ k ∈ Finset.range 12, (2 : ℚ) * (1 / (2 * (k : ℚ) + 1)) * ((((15 : ℕ) : ℚ) - (2 : ℚ) ^ Nat.log 2 15) / (((15 : ℕ) : ℚ) + (2 : ℚ) ^ Nat.log 2 15)) ^ (2 * k + 1)) := by decide +kernel
  have hLu : (28276275084750486341508434802408931358848588588669161694258614563 / 10441562373258099650354810733001684111526170907115000000000000000 : ℚ) = ((Nat.log 2 15 : ℚ) * (6931471805599454 / 10 ^ 16) + (∑ k ∈ Finset.range 12, (2 : ℚ) * (1 / (2 * (k : ℚ) + 1)) * ((((15 : ℕ) : ℚ) - (2 : ℚ) ^ Nat.log 2 15) / (((15 : ℕ) : ℚ) + (2 : ℚ) ^ Nat.log 2 15)) ^ (2 * k + 1)) + 2 * (1 / 3 : ℚ) ^ (2 * 12 + 1) * (1 - (1 / 3 : ℚ) ^ 2)⁻¹) := by decide +kernel
  have hl := (log_tightQ_f758 15 12 (by norm_num)).1
  have hu := (log_tightQ_f758 15 12 (by norm_num)).2
  rw [← hLl] at hl
  rw [← hLu] at hu
  have hfl : ⌊(5406370996461801851236577176163940483477203295967458019 / 1996407228441098682536486953269790867410000000000000000 : ℚ) * 10 ^ 15 / (((15 : ℕ) : ℚ) ^ 2)⌋ = (12035778671565 : ℤ) := by decide +kernel
  have hfu : ⌊(28276275084750486341508434802408931358848588588669161694258614563 / 10441562373258099650354810733001684111526170907115000000000000000 : ℚ) * 10 ^ 15 / (((15 : ℕ) : ℚ) ^ 2)⌋ = (12035778671577 : ℤ) := by decide +kernel
  have h1 := floor_lower_of_log_f758 15 (by norm_num) (5406370996461801851236577176163940483477203295967458019 / 1996407228441098682536486953269790867410000000000000000 : ℚ) hl
  have h2 := floor_upper_of_log_f758 15 (by norm_num) (28276275084750486341508434802408931358848588588669161694258614563 / 10441562373258099650354810733001684111526170907115000000000000000 : ℚ) hu
  rw [hfl] at h1
  rw [hfu] at h2
  constructor
  · simpa using h1
  · simpa using h2
private lemma b_bd_16_f758 : (10830424696249 : ℝ) / 10 ^ 15 ≤ Real.log (16 : ℝ) / (16 : ℝ) ^ 2 ∧ Real.log (16 : ℝ) / (16 : ℝ) ^ 2 ≤ ((10830424696259 : ℝ) + 1) / 10 ^ 15 := by
  have hLl : (6931471805599453 / 2500000000000000 : ℚ) = ((Nat.log 2 16 : ℚ) * (6931471805599453 / 10 ^ 16) + ∑ k ∈ Finset.range 12, (2 : ℚ) * (1 / (2 * (k : ℚ) + 1)) * ((((16 : ℕ) : ℚ) - (2 : ℚ) ^ Nat.log 2 16) / (((16 : ℕ) : ℚ) + (2 : ℚ) ^ Nat.log 2 16)) ^ (2 * k + 1)) := by decide +kernel
  have hLu : (326275394864741488927780229 / 117678973533750000000000000 : ℚ) = ((Nat.log 2 16 : ℚ) * (6931471805599454 / 10 ^ 16) + (∑ k ∈ Finset.range 12, (2 : ℚ) * (1 / (2 * (k : ℚ) + 1)) * ((((16 : ℕ) : ℚ) - (2 : ℚ) ^ Nat.log 2 16) / (((16 : ℕ) : ℚ) + (2 : ℚ) ^ Nat.log 2 16)) ^ (2 * k + 1)) + 2 * (1 / 3 : ℚ) ^ (2 * 12 + 1) * (1 - (1 / 3 : ℚ) ^ 2)⁻¹) := by decide +kernel
  have hl := (log_tightQ_f758 16 12 (by norm_num)).1
  have hu := (log_tightQ_f758 16 12 (by norm_num)).2
  rw [← hLl] at hl
  rw [← hLu] at hu
  have hfl : ⌊(6931471805599453 / 2500000000000000 : ℚ) * 10 ^ 15 / (((16 : ℕ) : ℚ) ^ 2)⌋ = (10830424696249 : ℤ) := by decide +kernel
  have hfu : ⌊(326275394864741488927780229 / 117678973533750000000000000 : ℚ) * 10 ^ 15 / (((16 : ℕ) : ℚ) ^ 2)⌋ = (10830424696259 : ℤ) := by decide +kernel
  have h1 := floor_lower_of_log_f758 16 (by norm_num) (6931471805599453 / 2500000000000000 : ℚ) hl
  have h2 := floor_upper_of_log_f758 16 (by norm_num) (326275394864741488927780229 / 117678973533750000000000000 : ℚ) hu
  rw [hfl] at h1
  rw [hfu] at h2
  constructor
  · simpa using h1
  · simpa using h2
private lemma b_bd_17_f758 : (9803506380817 : ℝ) / 10 ^ 15 ≤ Real.log (17 : ℝ) / (17 : ℝ) ^ 2 ∧ Real.log (17 : ℝ) / (17 : ℝ) ^ 2 ≤ ((9803506380826 : ℝ) + 1) / 10 ^ 15 := by
  have hLl : (403656225718691418748890031179196173406927553626140246379 / 142472936803548442579606086107774222945857500000000000000 : ℚ) = ((Nat.log 2 17 : ℚ) * (6931471805599453 / 10 ^ 16) + ∑ k ∈ Finset.range 12, (2 : ℚ) * (1 / (2 * (k : ℚ) + 1)) * ((((17 : ℕ) : ℚ) - (2 : ℚ) ^ Nat.log 2 17) / (((17 : ℕ) : ℚ) + (2 : ℚ) ^ Nat.log 2 17)) ^ (2 * k + 1)) := by decide +kernel
  have hLu : (7475115291093885497073190180273302094556576328441285643 / 2638387718584230418140853446440263387886250000000000000 : ℚ) = ((Nat.log 2 17 : ℚ) * (6931471805599454 / 10 ^ 16) + (∑ k ∈ Finset.range 12, (2 : ℚ) * (1 / (2 * (k : ℚ) + 1)) * ((((17 : ℕ) : ℚ) - (2 : ℚ) ^ Nat.log 2 17) / (((17 : ℕ) : ℚ) + (2 : ℚ) ^ Nat.log 2 17)) ^ (2 * k + 1)) + 2 * (1 / 3 : ℚ) ^ (2 * 12 + 1) * (1 - (1 / 3 : ℚ) ^ 2)⁻¹) := by decide +kernel
  have hl := (log_tightQ_f758 17 12 (by norm_num)).1
  have hu := (log_tightQ_f758 17 12 (by norm_num)).2
  rw [← hLl] at hl
  rw [← hLu] at hu
  have hfl : ⌊(403656225718691418748890031179196173406927553626140246379 / 142472936803548442579606086107774222945857500000000000000 : ℚ) * 10 ^ 15 / (((17 : ℕ) : ℚ) ^ 2)⌋ = (9803506380817 : ℤ) := by decide +kernel
  have hfu : ⌊(7475115291093885497073190180273302094556576328441285643 / 2638387718584230418140853446440263387886250000000000000 : ℚ) * 10 ^ 15 / (((17 : ℕ) : ℚ) ^ 2)⌋ = (9803506380826 : ℤ) := by decide +kernel
  have h1 := floor_lower_of_log_f758 17 (by norm_num) (403656225718691418748890031179196173406927553626140246379 / 142472936803548442579606086107774222945857500000000000000 : ℚ) hl
  have h2 := floor_upper_of_log_f758 17 (by norm_num) (7475115291093885497073190180273302094556576328441285643 / 2638387718584230418140853446440263387886250000000000000 : ℚ) hu
  rw [hfl] at h1
  rw [hfu] at h2
  constructor
  · simpa using h1
  · simpa using h2
private lemma b_bd_18_f758 : (8920900487333 : ℝ) / 10 ^ 15 ≤ Real.log (18 : ℝ) / (18 : ℝ) ^ 2 ∧ Real.log (18 : ℝ) / (18 : ℝ) ^ 2 ≤ ((8920900487342 : ℝ) + 1) / 10 ^ 15 := by
  have hLl : (81148199698813705215002659118834173200830139058391 / 28075350334131281293778667948099367500000000000000 : ℚ) = ((Nat.log 2 18 : ℚ) * (6931471805599453 / 10 ^ 16) + ∑ k ∈ Finset.range 12, (2 : ℚ) * (1 / (2 * (k : ℚ) + 1)) * ((((18 : ℕ) : ℚ) - (2 : ℚ) ^ Nat.log 2 18) / (((18 : ℕ) : ℚ) + (2 : ℚ) ^ Nat.log 2 18)) ^ (2 * k + 1)) := by decide +kernel
  have hLu : (424419415318974782479948971985918838462749515911619168618007 / 146839040396488634251935836621987328295449551250000000000000 : ℚ) = ((Nat.log 2 18 : ℚ) * (6931471805599454 / 10 ^ 16) + (∑ k ∈ Finset.range 12, (2 : ℚ) * (1 / (2 * (k : ℚ) + 1)) * ((((18 : ℕ) : ℚ) - (2 : ℚ) ^ Nat.log 2 18) / (((18 : ℕ) : ℚ) + (2 : ℚ) ^ Nat.log 2 18)) ^ (2 * k + 1)) + 2 * (1 / 3 : ℚ) ^ (2 * 12 + 1) * (1 - (1 / 3 : ℚ) ^ 2)⁻¹) := by decide +kernel
  have hl := (log_tightQ_f758 18 12 (by norm_num)).1
  have hu := (log_tightQ_f758 18 12 (by norm_num)).2
  rw [← hLl] at hl
  rw [← hLu] at hu
  have hfl : ⌊(81148199698813705215002659118834173200830139058391 / 28075350334131281293778667948099367500000000000000 : ℚ) * 10 ^ 15 / (((18 : ℕ) : ℚ) ^ 2)⌋ = (8920900487333 : ℤ) := by decide +kernel
  have hfu : ⌊(424419415318974782479948971985918838462749515911619168618007 / 146839040396488634251935836621987328295449551250000000000000 : ℚ) * 10 ^ 15 / (((18 : ℕ) : ℚ) ^ 2)⌋ = (8920900487342 : ℤ) := by decide +kernel
  have h1 := floor_lower_of_log_f758 18 (by norm_num) (81148199698813705215002659118834173200830139058391 / 28075350334131281293778667948099367500000000000000 : ℚ) hl
  have h2 := floor_upper_of_log_f758 18 (by norm_num) (424419415318974782479948971985918838462749515911619168618007 / 146839040396488634251935836621987328295449551250000000000000 : ℚ) hu
  rw [hfl] at h1
  rw [hfu] at h2
  constructor
  · simpa using h1
  · simpa using h2
private lemma S0_lower_f758 : (-58017281286993 / 500000000000000 : ℝ) ≤ ∑ n ∈ Finset.range 8, (-1 : ℝ) ^ n * (Real.log (((n : ℝ) + 1)) / (((n : ℝ) + 1) ^ 2)) := by
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  have h2 := b_bd_2_f758
  have h3 := b_bd_3_f758
  have h4 := b_bd_4_f758
  have h5 := b_bd_5_f758
  have h6 := b_bd_6_f758
  have h7 := b_bd_7_f758
  have h8 := b_bd_8_f758
  norm_num at h2 h3 h4 h5 h6 h7 h8 ⊢
  linarith [h2.1, h2.2, h3.1, h3.2, h4.1, h4.2, h5.1, h5.2, h6.1, h6.2, h7.1, h7.2, h8.1, h8.2,
    Real.log_one]
private lemma D0_lower_f758 : (27126229349829 / 1000000000000000 : ℝ) ≤ ∑ j ∈ Finset.range 1, (-1 : ℝ) ^ j * ((0 : ℕ).choose j : ℝ) * (Real.log (((8 + j : ℕ) : ℝ) + 1) / (((8 + j : ℕ) : ℝ) + 1) ^ 2) := by simp only [Finset.sum_range_succ, Finset.sum_range_zero]; have h9 := b_bd_9_f758; simp only [Nat.choose_succ_succ, Nat.choose_zero_right, Nat.choose_zero_succ] at *; norm_num at h9 ⊢; linarith [h9.1, h9.2]
private lemma D1_lower_f758 : (4100378419861 / 1000000000000000 : ℝ) ≤ ∑ j ∈ Finset.range 2, (-1 : ℝ) ^ j * ((1 : ℕ).choose j : ℝ) * (Real.log (((8 + j : ℕ) : ℝ) + 1) / (((8 + j : ℕ) : ℝ) + 1) ^ 2) := by simp only [Finset.sum_range_succ, Finset.sum_range_zero]; have h9 := b_bd_9_f758; have h10 := b_bd_10_f758; simp only [Nat.choose_succ_succ, Nat.choose_zero_right, Nat.choose_zero_succ] at *; norm_num at h10 h9 ⊢; linarith [h9.1, h9.2, h10.1, h10.2]
private lemma D2_lower_f758 : (891843794011 / 1000000000000000 : ℝ) ≤ ∑ j ∈ Finset.range 3, (-1 : ℝ) ^ j * ((2 : ℕ).choose j : ℝ) * (Real.log (((8 + j : ℕ) : ℝ) + 1) / (((8 + j : ℕ) : ℝ) + 1) ^ 2) := by simp only [Finset.sum_range_succ, Finset.sum_range_zero]; have h9 := b_bd_9_f758; have h10 := b_bd_10_f758; have h11 := b_bd_11_f758; simp only [Nat.choose_succ_succ, Nat.choose_zero_right, Nat.choose_zero_succ] at *; norm_num at h10 h11 h9 ⊢; linarith [h9.1, h9.2, h10.1, h10.2, h11.1, h11.2]
private lemma D3_lower_f758 : (244329293177 / 1000000000000000 : ℝ) ≤ ∑ j ∈ Finset.range 4, (-1 : ℝ) ^ j * ((3 : ℕ).choose j : ℝ) * (Real.log (((8 + j : ℕ) : ℝ) + 1) / (((8 + j : ℕ) : ℝ) + 1) ^ 2) := by simp only [Finset.sum_range_succ, Finset.sum_range_zero]; have h9 := b_bd_9_f758; have h10 := b_bd_10_f758; have h11 := b_bd_11_f758; have h12 := b_bd_12_f758; simp only [Nat.choose_succ_succ, Nat.choose_zero_right, Nat.choose_zero_succ] at *; norm_num at h10 h11 h12 h9 ⊢; linarith [h9.1, h9.2, h10.1, h10.2, h11.1, h11.2, h12.1, h12.2]
private lemma D4_lower_f758 : (15750774233 / 200000000000000 : ℝ) ≤ ∑ j ∈ Finset.range 5, (-1 : ℝ) ^ j * ((4 : ℕ).choose j : ℝ) * (Real.log (((8 + j : ℕ) : ℝ) + 1) / (((8 + j : ℕ) : ℝ) + 1) ^ 2) := by simp only [Finset.sum_range_succ, Finset.sum_range_zero]; have h9 := b_bd_9_f758; have h10 := b_bd_10_f758; have h11 := b_bd_11_f758; have h12 := b_bd_12_f758; have h13 := b_bd_13_f758; simp only [Nat.choose_succ_succ, Nat.choose_zero_right, Nat.choose_zero_succ] at *; norm_num at h10 h11 h12 h13 h9 ⊢; linarith [h9.1, h9.2, h10.1, h10.2, h11.1, h11.2, h12.1, h12.2, h13.1, h13.2]
private lemma D5_lower_f758 : (1792087647 / 62500000000000 : ℝ) ≤ ∑ j ∈ Finset.range 6, (-1 : ℝ) ^ j * ((5 : ℕ).choose j : ℝ) * (Real.log (((8 + j : ℕ) : ℝ) + 1) / (((8 + j : ℕ) : ℝ) + 1) ^ 2) := by simp only [Finset.sum_range_succ, Finset.sum_range_zero]; have h9 := b_bd_9_f758; have h10 := b_bd_10_f758; have h11 := b_bd_11_f758; have h12 := b_bd_12_f758; have h13 := b_bd_13_f758; have h14 := b_bd_14_f758; simp only [Nat.choose_succ_succ, Nat.choose_zero_right, Nat.choose_zero_succ] at *; norm_num at h10 h11 h12 h13 h14 h9 ⊢; linarith [h9.1, h9.2, h10.1, h10.2, h11.1, h11.2, h12.1, h12.2, h13.1, h13.2, h14.1, h14.2]
private lemma D6_lower_f758 : (5740570457 / 500000000000000 : ℝ) ≤ ∑ j ∈ Finset.range 7, (-1 : ℝ) ^ j * ((6 : ℕ).choose j : ℝ) * (Real.log (((8 + j : ℕ) : ℝ) + 1) / (((8 + j : ℕ) : ℝ) + 1) ^ 2) := by simp only [Finset.sum_range_succ, Finset.sum_range_zero]; have h9 := b_bd_9_f758; have h10 := b_bd_10_f758; have h11 := b_bd_11_f758; have h12 := b_bd_12_f758; have h13 := b_bd_13_f758; have h14 := b_bd_14_f758; have h15 := b_bd_15_f758; simp only [Nat.choose_succ_succ, Nat.choose_zero_right, Nat.choose_zero_succ] at *; norm_num at h10 h11 h12 h13 h14 h15 h9 ⊢; linarith [h9.1, h9.2, h10.1, h10.2, h11.1, h11.2, h12.1, h12.2, h13.1, h13.2, h14.1, h14.2, h15.1, h15.2]
private lemma D7_lower_f758 : (4962155359 / 1000000000000000 : ℝ) ≤ ∑ j ∈ Finset.range 8, (-1 : ℝ) ^ j * ((7 : ℕ).choose j : ℝ) * (Real.log (((8 + j : ℕ) : ℝ) + 1) / (((8 + j : ℕ) : ℝ) + 1) ^ 2) := by simp only [Finset.sum_range_succ, Finset.sum_range_zero]; have h9 := b_bd_9_f758; have h10 := b_bd_10_f758; have h11 := b_bd_11_f758; have h12 := b_bd_12_f758; have h13 := b_bd_13_f758; have h14 := b_bd_14_f758; have h15 := b_bd_15_f758; have h16 := b_bd_16_f758; simp only [Nat.choose_succ_succ, Nat.choose_zero_right, Nat.choose_zero_succ] at *; norm_num at h10 h11 h12 h13 h14 h15 h16 h9 ⊢; linarith [h9.1, h9.2, h10.1, h10.2, h11.1, h11.2, h12.1, h12.2, h13.1, h13.2, h14.1, h14.2, h15.1, h15.2, h16.1, h16.2]
private lemma D8_lower_f758 : (1141711461 / 500000000000000 : ℝ) ≤ ∑ j ∈ Finset.range 9, (-1 : ℝ) ^ j * ((8 : ℕ).choose j : ℝ) * (Real.log (((8 + j : ℕ) : ℝ) + 1) / (((8 + j : ℕ) : ℝ) + 1) ^ 2) := by simp only [Finset.sum_range_succ, Finset.sum_range_zero]; have h9 := b_bd_9_f758; have h10 := b_bd_10_f758; have h11 := b_bd_11_f758; have h12 := b_bd_12_f758; have h13 := b_bd_13_f758; have h14 := b_bd_14_f758; have h15 := b_bd_15_f758; have h16 := b_bd_16_f758; have h17 := b_bd_17_f758; simp only [Nat.choose_succ_succ, Nat.choose_zero_right, Nat.choose_zero_succ] at *; norm_num at h10 h11 h12 h13 h14 h15 h16 h17 h9 ⊢; linarith [h9.1, h9.2, h10.1, h10.2, h11.1, h11.2, h12.1, h12.2, h13.1, h13.2, h14.1, h14.2, h15.1, h15.2, h16.1, h16.2, h17.1, h17.2]
private lemma D9_upper_f758 : (∑ j ∈ Finset.range 10, (-1 : ℝ) ^ j * ((9 : ℕ).choose j : ℝ) * (Real.log (((8 + j : ℕ) : ℝ) + 1) / (((8 + j : ℕ) : ℝ) + 1) ^ 2)) ≤ (1107170183 / 1000000000000000 : ℝ) := by simp only [Finset.sum_range_succ, Finset.sum_range_zero]; have h9 := b_bd_9_f758; have h10 := b_bd_10_f758; have h11 := b_bd_11_f758; have h12 := b_bd_12_f758; have h13 := b_bd_13_f758; have h14 := b_bd_14_f758; have h15 := b_bd_15_f758; have h16 := b_bd_16_f758; have h17 := b_bd_17_f758; have h18 := b_bd_18_f758; simp only [Nat.choose_succ_succ, Nat.choose_zero_right, Nat.choose_zero_succ] at *; norm_num at h10 h11 h12 h13 h14 h15 h16 h17 h18 h9 ⊢; linarith [h9.1, h9.2, h10.1, h10.2, h11.1, h11.2, h12.1, h12.2, h13.1, h13.2, h14.1, h14.2, h15.1, h15.2, h16.1, h16.2, h17.1, h17.2, h18.1, h18.2]
private lemma euler_step_f758 (b : ℕ → ℝ) (L : ℝ) (hb : HasSum (fun n => (-1 : ℝ) ^ n * b n) L) : HasSum (fun n => (-1 : ℝ) ^ n * (b n - b (n + 1))) (2 * L - b 0) := by
  have h1 : HasSum (fun n => (-1 : ℝ) ^ (n + 1) * b (n + 1)) (L - b 0) := by have h := (hasSum_nat_add_iff' 1).mpr hb; simpa using h
  have h2 : HasSum (fun n => (-1 : ℝ) ^ n * b (n + 1)) (b 0 - L) := by
    have h := h1.neg
    rw [neg_sub] at h
    have heq : (fun n => -((-1 : ℝ) ^ (n + 1) * b (n + 1))) = fun n => (-1 : ℝ) ^ n * b (n + 1) := by funext n; rw [pow_succ]; ring
    rw [heq] at h
    exact h
  have h3 := hb.sub h2
  have heq : (fun n => (-1 : ℝ) ^ n * b n - (-1 : ℝ) ^ n * b (n + 1)) = fun n => (-1 : ℝ) ^ n * (b n - b (n + 1)) := by funext n; ring
  rw [heq] at h3
  have hval : L - (b 0 - L) = 2 * L - b 0 := by ring
  rwa [hval] at h3
set_option maxHeartbeats 1600000 in
private lemma pascal_diff_f758 (b : ℕ → ℝ) (K n : ℕ) : (∑ j ∈ Finset.range (K + 2), (-1 : ℝ) ^ j * ((K + 1).choose j : ℝ) * b (n + j)) = (∑ j ∈ Finset.range (K + 1), (-1 : ℝ) ^ j * (K.choose j : ℝ) * b (n + j)) - (∑ j ∈ Finset.range (K + 1), (-1 : ℝ) ^ j * (K.choose j : ℝ) * b (n + 1 + j)) := by
  have hbin : ∀ j ∈ Finset.range (K + 2), (-1 : ℝ) ^ j * ((K + 1).choose j : ℝ) * b (n + j) = (-1 : ℝ) ^ j * (K.choose j : ℝ) * b (n + j) + (if j = 0 then (0 : ℝ) else (-1 : ℝ) ^ j * (K.choose (j - 1) : ℝ) * b (n + j)) := by
    intro j hj
    rw [Finset.mem_range] at hj
    by_cases h0 : j = 0
    · subst h0
      simp
    · have hcs : (K + 1).choose j = K.choose (j - 1) + K.choose j := by
        have h := Nat.choose_succ_succ K (j - 1)
        have hj1 : (j - 1).succ = j := by omega
        rw [hj1] at h
        exact h
      have hcast : ((K + 1).choose j : ℝ) = (K.choose j : ℝ) + (K.choose (j - 1) : ℝ) := by rw [hcs]; push_cast; ring
      rw [if_neg h0, hcast]
      ring
  have hL : (∑ j ∈ Finset.range (K + 2), (-1 : ℝ) ^ j * ((K + 1).choose j : ℝ) * b (n + j)) = (∑ j ∈ Finset.range (K + 2), (-1 : ℝ) ^ j * (K.choose j : ℝ) * b (n + j)) + (∑ j ∈ Finset.range (K + 2), (if j = 0 then (0 : ℝ) else (-1 : ℝ) ^ j * (K.choose (j - 1) : ℝ) * b (n + j))) := by rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl hbin
  have hA : (∑ j ∈ Finset.range (K + 2), (-1 : ℝ) ^ j * (K.choose j : ℝ) * b (n + j)) = ∑ j ∈ Finset.range (K + 1), (-1 : ℝ) ^ j * (K.choose j : ℝ) * b (n + j) := by
    rw [Finset.sum_range_succ]
    have hz : (K.choose (K + 1) : ℝ) = 0 := by rw [Nat.cast_eq_zero]; exact Nat.choose_eq_zero_of_lt (by omega)
    rw [hz]
    ring
  have hB : (∑ j ∈ Finset.range (K + 2), (if j = 0 then (0 : ℝ) else (-1 : ℝ) ^ j * (K.choose (j - 1) : ℝ) * b (n + j))) = - (∑ i ∈ Finset.range (K + 1), (-1 : ℝ) ^ i * (K.choose i : ℝ) * b (n + 1 + i)) := by
    rw [Finset.sum_range_succ']
    have hf0 : (if (0 : ℕ) = 0 then (0 : ℝ) else (-1 : ℝ) ^ (0 : ℕ) * (K.choose (0 - 1) : ℝ) * b (n + 0)) = 0 := by simp
    rw [hf0, add_zero, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [if_neg (Nat.succ_ne_zero i)]
    have hsub : i + 1 - 1 = i := by omega
    rw [hsub]
    have hpw : (-1 : ℝ) ^ (i + 1) = -((-1 : ℝ) ^ i) := by rw [pow_succ]; ring
    rw [hpw]
    ring
  rw [hL, hA, hB]
  ring
private lemma summable_D_f758 (b : ℕ → ℝ) (hb : Summable b) : ∀ k : ℕ, Summable (fun n => ∑ j ∈ Finset.range (k + 1), (-1 : ℝ) ^ j * (k.choose j : ℝ) * b (n + j)) := by
  intro k
  induction k with
  | zero =>
    simpa using hb
  | succ k ih =>
    have hshift : Summable (fun n => ∑ j ∈ Finset.range (k + 1), (-1 : ℝ) ^ j * (k.choose j : ℝ) * b (n + 1 + j)) := by have h := (summable_nat_add_iff (f := fun n => ∑ j ∈ Finset.range (k + 1), (-1 : ℝ) ^ j * (k.choose j : ℝ) * b (n + j)) 1).mpr ih; exact h.congr (fun n => by simp [add_assoc])
    exact (ih.sub hshift).congr (fun n => (pascal_diff_f758 b k n).symm)
private lemma euler_identity_f758 (b : ℕ → ℝ) (hb : Summable b) : ∀ K : ℕ, (∑' n : ℕ, (-1 : ℝ) ^ n * b n) = (∑ k ∈ Finset.range K, (1 / (2 : ℝ) ^ (k + 1)) * (∑ j ∈ Finset.range (k + 1), (-1 : ℝ) ^ j * (k.choose j : ℝ) * b (0 + j))) + (1 / (2 : ℝ) ^ K) * (∑' n : ℕ, (-1 : ℝ) ^ n * ∑ j ∈ Finset.range (K + 1), (-1 : ℝ) ^ j * (K.choose j : ℝ) * b (n + j)) := by
  intro K
  induction K with
  | zero => simp
  | succ K ih =>
    set D : ℕ → ℕ → ℝ := fun k n => ∑ j ∈ Finset.range (k + 1), (-1 : ℝ) ^ j * (k.choose j : ℝ) * b (n + j) with hD
    have hsumD : Summable (D K) := summable_D_f758 b hb K
    have hT : HasSum (fun n => (-1 : ℝ) ^ n * D K n) (∑' n, (-1 : ℝ) ^ n * D K n) :=
      hsumD.alternating.hasSum
    have hstep := euler_step_f758 (D K) (∑' n, (-1 : ℝ) ^ n * D K n) hT
    have hrec : ∀ n, D K n - D K (n + 1) = D (K + 1) n := by intro n; exact (pascal_diff_f758 b K n).symm
    have hfun : (fun n => (-1 : ℝ) ^ n * (D K n - D K (n + 1))) = fun n => (-1 : ℝ) ^ n * D (K + 1) n := by funext n; rw [hrec n]
    rw [hfun] at hstep
    have htsum : (∑' n, (-1 : ℝ) ^ n * D (K + 1) n) = 2 * (∑' n, (-1 : ℝ) ^ n * D K n) - D K 0 :=
      hstep.tsum_eq
    change (∑' n : ℕ, (-1 : ℝ) ^ n * b n) =
      (∑ k ∈ Finset.range (K + 1), (1 / (2 : ℝ) ^ (k + 1)) * D k 0) +
        (1 / (2 : ℝ) ^ (K + 1)) * (∑' n : ℕ, (-1 : ℝ) ^ n * D (K + 1) n)
    rw [ih, htsum, Finset.sum_range_succ]
    rw [show (2 : ℝ) ^ (K + 1) = 2 * 2 ^ K from pow_succ' 2 K]
    have h2K : (2 : ℝ) ^ K ≠ 0 := pow_ne_zero K (by norm_num)
    field_simp
    ring
private lemma alt_bound_f758 (c : ℕ → ℝ) (hanti : Antitone c) (hsum : Summable c) : |∑' n : ℕ, (-1 : ℝ) ^ n * c n| ≤ c 0 := by have h := alternating_series_error_bound c hanti hsum 0; simpa using h
private lemma summable_b_lin_f758 : Summable (fun n : ℕ => Real.log ((n : ℝ) + 1) / ((n : ℝ) + 1) ^ 2) := by
  have hps : Summable (fun n : ℕ => (((n : ℝ) + 1) ^ (-(7 / 4) : ℝ))) := by
    have h0 : Summable (fun n : ℕ => ((n : ℝ) ^ (-(7 / 4) : ℝ))) := by rw [Real.summable_nat_rpow]; norm_num
    have h1 := (summable_nat_add_iff (f := fun n : ℕ => ((n : ℝ) ^ (-(7 / 4) : ℝ))) 1).mpr h0
    simpa [Nat.cast_add, Nat.cast_one] using h1
  refine Summable.of_nonneg_of_le (f := fun n : ℕ => 4 * (((n : ℝ) + 1) ^ (-(7 / 4) : ℝ))) ?_ ?_ (hps.mul_left 4)
  · intro n
    have hx : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    exact div_nonneg (Real.log_nonneg hx) (by positivity)
  · intro n
    have hx : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hlog : Real.log ((n : ℝ) + 1) ≤ 4 * ((n : ℝ) + 1) ^ (1 / 4 : ℝ) := by
      have h := Real.log_le_rpow_div (le_of_lt hx) (show (0 : ℝ) < 1 / 4 by norm_num)
      calc Real.log ((n : ℝ) + 1) ≤ ((n : ℝ) + 1) ^ (1 / 4 : ℝ) / (1 / 4) := h
        _ = 4 * ((n : ℝ) + 1) ^ (1 / 4 : ℝ) := by ring
    have hdiv : 4 * (((n : ℝ) + 1) ^ (1 / 4 : ℝ)) / (((n : ℝ) + 1) ^ 2) = 4 * (((n : ℝ) + 1) ^ (-(7 / 4) : ℝ)) := by
      rw [mul_div_assoc]
      congr 1
      have h2 : (((n : ℝ) + 1) ^ 2 : ℝ) = ((n : ℝ) + 1) ^ ((2 : ℕ) : ℝ) := by rw [Real.rpow_natCast]
      rw [h2, ← Real.rpow_sub hx]
      norm_num
    calc Real.log ((n : ℝ) + 1) / ((n : ℝ) + 1) ^ 2
        ≤ 4 * (((n : ℝ) + 1) ^ (1 / 4 : ℝ)) / ((n : ℝ) + 1) ^ 2 :=
          div_le_div_of_nonneg_right hlog (by positivity)
      _ = 4 * (((n : ℝ) + 1) ^ (-(7 / 4) : ℝ)) := hdiv
private lemma iteratedDeriv_log_div_sq_f758 (j : ℕ) {x : ℝ} (hx : 0 < x) : iteratedDeriv j (fun y : ℝ => Real.log y / y ^ 2) x = (-1 : ℝ) ^ j * ((j + 1).factorial : ℝ) * (Real.log x - ((harmonic (j + 1) : ℚ) : ℝ) + 1) / x ^ (j + 2) := by
  induction j generalizing x with
  | zero =>
    simp only [iteratedDeriv_zero]
    have h1 : ((harmonic 1 : ℚ) : ℝ) = 1 := by norm_num [harmonic]
    rw [h1]
    norm_num
  | succ j ih =>
    rw [iteratedDeriv_succ]
    have heq : iteratedDeriv j (fun y : ℝ => Real.log y / y ^ 2) =ᶠ[nhds x] fun y : ℝ => (-1 : ℝ) ^ j * ((j + 1).factorial : ℝ) * (Real.log y - ((harmonic (j + 1) : ℚ) : ℝ) + 1) / y ^ (j + 2) := by filter_upwards [eventually_gt_nhds hx] with y hy; exact ih hy
    rw [heq.deriv_eq]
    set c : ℝ := ((harmonic (j + 1) : ℚ) : ℝ)
    set C : ℝ := (-1 : ℝ) ^ j * ((j + 1).factorial : ℝ)
    have hlog := Real.hasDerivAt_log hx.ne'
    have hnum : HasDerivAt (fun y : ℝ => C * (Real.log y - c + 1)) (C * (1 / x)) x := by
      have h1 : HasDerivAt (fun y : ℝ => Real.log y - c + 1) (1 / x) x := by have := (hlog.sub_const c).add_const 1; convert this using 1; ring
      exact h1.const_mul C
    have hden : HasDerivAt (fun y : ℝ => y ^ (j + 2)) (((j : ℝ) + 2) * x ^ (j + 1)) x := by
      have h := hasDerivAt_pow (j + 2) x
      refine h.congr_deriv ?_
      have h1 : j + 2 - 1 = j + 1 := by omega
      rw [h1]
      push_cast
      ring
    have hden0 : x ^ (j + 2) ≠ 0 := pow_ne_zero (j + 2) hx.ne'
    have h3 := hnum.div hden hden0
    have hderiv_eq : deriv (fun y : ℝ => C * (Real.log y - c + 1) / y ^ (j + 2)) x = deriv ((fun y : ℝ => C * (Real.log y - c + 1)) / fun y : ℝ => y ^ (j + 2)) x := by congr 1
    rw [hderiv_eq, h3.deriv]
    have hc : ((harmonic (j + 2) : ℚ) : ℝ) = ((harmonic (j + 1) : ℚ) : ℝ) + 1 / ((j : ℝ) + 2) := by rw [show j + 2 = (j + 1) + 1 by omega, harmonic_succ]; push_cast; ring
    have hfac : ((j + 2).factorial : ℝ) = ((j : ℝ) + 2) * ((j + 1).factorial : ℝ) := by rw [show j + 2 = (j + 1) + 1 by omega, Nat.factorial_succ]; push_cast; ring
    have hsign : (-1 : ℝ) ^ (j + 1) = - (-1 : ℝ) ^ j := by rw [pow_succ]; ring
    have hp2 : x ^ (j + 2) = x ^ (j + 1) * x := by rw [show j + 2 = (j + 1) + 1 by omega, pow_succ]
    have hp3 : x ^ (j + 3) = x ^ (j + 2) * x := by rw [show j + 3 = (j + 2) + 1 by omega, pow_succ]
    have hx1 : x ^ (j + 1) ≠ 0 := pow_ne_zero (j + 1) hx.ne'
    have hx2 : x ^ (j + 2) ≠ 0 := pow_ne_zero (j + 2) hx.ne'
    dsimp only [c, C]
    rw [hsign, hfac, hc, show j + 1 + 2 = j + 3 by omega, hp3, hp2]
    field_simp
    ring
private lemma differentiableAt_iteratedDeriv_log_div_sq_f758 (j : ℕ) {x : ℝ} (hx : 0 < x) : DifferentiableAt ℝ (iteratedDeriv j (fun y : ℝ => Real.log y / y ^ 2)) x := by
  have heq : iteratedDeriv j (fun y : ℝ => Real.log y / y ^ 2) =ᶠ[nhds x] fun y : ℝ => (-1 : ℝ) ^ j * ((j + 1).factorial : ℝ) * (Real.log y - ((harmonic (j + 1) : ℚ) : ℝ) + 1) / y ^ (j + 2) := by filter_upwards [eventually_gt_nhds hx] with y hy; exact iteratedDeriv_log_div_sq_f758 j hy
  have hlog : DifferentiableAt ℝ Real.log x := (Real.hasDerivAt_log hx.ne').differentiableAt
  have hnum : DifferentiableAt ℝ (fun y : ℝ => (-1 : ℝ) ^ j * ((j + 1).factorial : ℝ) * (Real.log y - ((harmonic (j + 1) : ℚ) : ℝ) + 1)) x := by exact (((hlog.sub_const _).add_const 1).const_mul _)
  have hden : DifferentiableAt ℝ (fun y : ℝ => y ^ (j + 2)) x :=
    (hasDerivAt_pow (j + 2) x).differentiableAt
  have hg : DifferentiableAt ℝ (fun y : ℝ => (-1 : ℝ) ^ j * ((j + 1).factorial : ℝ) * (Real.log y - ((harmonic (j + 1) : ℚ) : ℝ) + 1) / y ^ (j + 2)) x :=
    hnum.div hden (pow_ne_zero _ hx.ne')
  exact hg.congr_of_eventuallyEq heq
private lemma fd_pascal_f758 (h : ℝ → ℝ) (K : ℕ) (x : ℝ) : (∑ j ∈ Finset.range (K + 2), (-1 : ℝ) ^ j * ((K + 1).choose j : ℝ) * h (x + j)) = (∑ j ∈ Finset.range (K + 1), (-1 : ℝ) ^ j * (K.choose j : ℝ) * h (x + j)) - (∑ j ∈ Finset.range (K + 1), (-1 : ℝ) ^ j * (K.choose j : ℝ) * h (x + 1 + j)) := by have := pascal_diff_f758 (fun n : ℕ => h (x + n)) K 0; simpa [Nat.cast_zero, zero_add, add_assoc] using this
private lemma hasDerivAt_fd_f758 (h : ℝ → ℝ) (K : ℕ) (x : ℝ) (hh : ∀ j ≤ K, DifferentiableAt ℝ h (x + j)) : HasDerivAt (fun y : ℝ => ∑ j ∈ Finset.range (K + 1), (-1 : ℝ) ^ j * (K.choose j : ℝ) * h (y + j)) (∑ j ∈ Finset.range (K + 1), (-1 : ℝ) ^ j * (K.choose j : ℝ) * deriv h (x + j)) x := by
  refine HasDerivAt.fun_sum (u := Finset.range (K + 1))
    (A := fun j y => (-1 : ℝ) ^ j * (K.choose j : ℝ) * h (y + j))
    (A' := fun j => (-1 : ℝ) ^ j * (K.choose j : ℝ) * deriv h (x + j)) ?_
  intro j hj
  have hjle : j ≤ K := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hcomp0 := (hh j hjle).hasDerivAt.comp x (hasDerivAt_id x |>.add_const (j : ℝ))
  have hcomp : HasDerivAt (fun y : ℝ => h (y + j)) (deriv h (x + j)) x :=
    hcomp0.congr_deriv (by ring)
  exact hcomp.const_mul ((-1 : ℝ) ^ j * (K.choose j : ℝ))
private lemma iteratedDeriv_neg_deriv_f758 (h : ℝ → ℝ) (j : ℕ) (x : ℝ) : iteratedDeriv j (fun y : ℝ => - deriv h y) x = - iteratedDeriv (j + 1) h x := by
  rw [show (fun y : ℝ => - deriv h y) = - (deriv h : ℝ → ℝ) from rfl, iteratedDeriv_neg,
    iteratedDeriv_succ']
private lemma iteratedDeriv_neg_deriv_fun_f758 (h : ℝ → ℝ) (j : ℕ) : iteratedDeriv j (fun y : ℝ => - deriv h y) = fun y => - iteratedDeriv (j + 1) h y := by funext y; exact iteratedDeriv_neg_deriv_f758 h j y
private lemma fd_sign_antitone_f758 : ∀ (K N : ℕ), K + 1 ≤ N → ∀ (h : ℝ → ℝ) (X : ℝ), (∀ j ≤ N, ∀ x > X, 0 ≤ (-1 : ℝ) ^ j * iteratedDeriv j h x) → (∀ j ≤ N, ∀ x > X, DifferentiableAt ℝ (iteratedDeriv j h) x) → (∀ x > X, 0 ≤ ∑ j ∈ Finset.range (K + 1), (-1 : ℝ) ^ j * (K.choose j : ℝ) * h (x + j)) ∧ AntitoneOn (fun x => ∑ j ∈ Finset.range (K + 1), (-1 : ℝ) ^ j * (K.choose j : ℝ) * h (x + j)) (Set.Ioi X) := by
  intro K
  induction K with
  | zero =>
    intro N hK h X hder hdiff
    have hfun : (fun x : ℝ => ∑ j ∈ Finset.range (0 + 1), (-1 : ℝ) ^ j * ((0 : ℕ).choose j : ℝ) * h (x + j)) = h := by funext x; simp
    rw [hfun]
    constructor
    · intro x hx
      have h := hder 0 (Nat.zero_le N) x hx
      simpa [iteratedDeriv_zero] using h
    · have hd0 : ∀ x > X, DifferentiableAt ℝ h x := by
        intro x hx
        simpa [iteratedDeriv_zero] using hdiff 0 (Nat.zero_le N) x hx
      refine antitoneOn_of_deriv_nonpos (convex_Ioi X) ?_ ?_ ?_
      · exact fun x hx => (hd0 x hx).continuousAt.continuousWithinAt
      · rw [interior_Ioi]
        exact fun x hx => (hd0 x hx).differentiableWithinAt
      · rw [interior_Ioi]
        intro x hx
        have h := hder 1 (by omega) x hx
        rw [iteratedDeriv_one] at h
        linarith
  | succ K ih =>
    intro N hK h X hder hdiff
    have hN : K + 1 ≤ N := by omega
    obtain ⟨hpos, hanti⟩ := ih N hN h X hder hdiff
    constructor
    · intro x hx
      have hx' : X < x := hx
      rw [fd_pascal_f758 h K x]
      have hge := hanti hx (show x + 1 ∈ Set.Ioi X by simp; linarith) (by linarith)
      dsimp only at hge
      linarith
    · have hder_neg : ∀ j ≤ N - 1, ∀ x > X, 0 ≤ (-1 : ℝ) ^ j * iteratedDeriv j (fun y : ℝ => - deriv h y) x := by
        intro j hj x hx
        have hstep := hder (j + 1) (by omega) x hx
        rw [iteratedDeriv_neg_deriv_f758 h j x]
        have hs : (-1 : ℝ) ^ j * (- iteratedDeriv (j + 1) h x) = (-1 : ℝ) ^ (j + 1) * iteratedDeriv (j + 1) h x := by rw [pow_succ]; ring
        rw [hs]
        exact hstep
      have hdiff_neg : ∀ j ≤ N - 1, ∀ x > X, DifferentiableAt ℝ (iteratedDeriv j (fun y : ℝ => - deriv h y)) x := by intro j hj x hx; rw [iteratedDeriv_neg_deriv_fun_f758 h j]; exact (hdiff (j + 1) (by omega) x hx).neg
      have hKN : K + 1 ≤ N - 1 := by omega
      obtain ⟨hpos2, hanti2⟩ := ih (N - 1) hKN (fun y : ℝ => - deriv h y) X hder_neg hdiff_neg
      have hmono : ∀ x > X, ∀ y > X, x ≤ y → (∑ j ∈ Finset.range (K + 1), (-1 : ℝ) ^ j * (K.choose j : ℝ) * deriv h (x + j)) ≤ (∑ j ∈ Finset.range (K + 1), (-1 : ℝ) ^ j * (K.choose j : ℝ) * deriv h (y + j)) := by
        intro x hx y hy hxy
        have h1 := hanti2 hx hy hxy
        have e : (fun z : ℝ => ∑ j ∈ Finset.range (K + 1), (-1 : ℝ) ^ j * (K.choose j : ℝ) * (fun w : ℝ => - deriv h w) (z + j)) = fun z : ℝ => - (∑ j ∈ Finset.range (K + 1), (-1 : ℝ) ^ j * (K.choose j : ℝ) * deriv h (z + j)) := by funext z; rw [← Finset.sum_neg_distrib]; apply Finset.sum_congr rfl; intro j _; ring
        rw [e] at h1
        linarith
      have hd1 : ∀ x > X, DifferentiableAt ℝ h x := by intro x hx; simpa [iteratedDeriv_zero] using hdiff 0 (by omega) x hx
      have hfd_diff : ∀ x > X, DifferentiableAt ℝ (fun y : ℝ => ∑ j ∈ Finset.range (K + 2), (-1 : ℝ) ^ j * ((K + 1).choose j : ℝ) * h (y + j)) x := by intro x hx; have hx' : X < x := hx; exact (hasDerivAt_fd_f758 h (K + 1) x (fun j hj => hd1 (x + j) (by have h0 : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j; linarith))).differentiableAt
      refine antitoneOn_of_deriv_nonpos (convex_Ioi X) ?_ ?_ ?_
      · exact fun x hx => (hfd_diff x hx).continuousAt.continuousWithinAt
      · rw [interior_Ioi]
        exact fun x hx => (hfd_diff x hx).differentiableWithinAt
      · rw [interior_Ioi]
        intro x hx
        have hx' : X < x := hx
        have hfd : HasDerivAt (fun y : ℝ => ∑ j ∈ Finset.range (K + 2), (-1 : ℝ) ^ j * ((K + 1).choose j : ℝ) * h (y + j)) (∑ j ∈ Finset.range (K + 2), (-1 : ℝ) ^ j * ((K + 1).choose j : ℝ) * deriv h (x + j)) x :=
          hasDerivAt_fd_f758 h (K + 1) x (fun j hj => hd1 (x + j) (by have h0 : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j; linarith))
        rw [hfd.deriv, fd_pascal_f758 (deriv h) K x]
        have hle := hmono x hx (x + 1) (by simp; linarith) (by linarith)
        linarith
private lemma hasDerivAt_log_div_sq_f758 (x : ℝ) (hx : 0 < x) : HasDerivAt (fun y : ℝ => Real.log y / y ^ 2) ((1 - 2 * Real.log x) / x ^ 3) x := by
  have hlog := Real.hasDerivAt_log hx.ne'
  have hpow : HasDerivAt (fun y : ℝ => y ^ 2) (2 * x) x := by simpa using hasDerivAt_pow 2 x
  have hdiv := hlog.div hpow (pow_ne_zero 2 hx.ne')
  convert hdiv using 1
  field_simp
private lemma b_antitone_ge1_f758 : AntitoneOn (fun n : ℕ => Real.log ((n : ℝ) + 1) / ((n : ℝ) + 1) ^ 2) (Set.Ici 1) := by
  have hantiR : AntitoneOn (fun x : ℝ => Real.log x / x ^ 2) (Set.Ici 2) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici 2) ?_ ?_ ?_
    · intro x hx
      have hx2 : (2 : ℝ) ≤ x := Set.mem_Ici.mp hx
      exact (hasDerivAt_log_div_sq_f758 x (by linarith)).differentiableAt.continuousAt.continuousWithinAt
    · intro x hx
      rw [interior_Ici] at hx
      exact (hasDerivAt_log_div_sq_f758 x (by linarith [Set.mem_Ioi.mp hx])).differentiableAt.differentiableWithinAt
    · rw [interior_Ici]
      intro x hx
      have hx2 : 2 < x := Set.mem_Ioi.mp hx
      rw [(hasDerivAt_log_div_sq_f758 x (by linarith)).deriv]
      apply div_nonpos_of_nonpos_of_nonneg _ (by positivity)
      have hlog2 : (1 / 2 : ℝ) < Real.log 2 := by have h := log_two_bounds16_f758.1; norm_num at h ⊢; linarith
      have hlogx : Real.log 2 ≤ Real.log x := Real.log_le_log (by norm_num) (by linarith)
      linarith
  intro a ha c hc hle
  have ha1 : (1 : ℕ) ≤ a := Set.mem_Ici.mp ha
  have hc1 : (1 : ℕ) ≤ c := Set.mem_Ici.mp hc
  have hxa : (2 : ℝ) ≤ (a : ℝ) + 1 := by exact_mod_cast (by omega : 2 ≤ a + 1)
  have hxc : (2 : ℝ) ≤ (c : ℝ) + 1 := by exact_mod_cast (by omega : 2 ≤ c + 1)
  have hxy : (a : ℝ) + 1 ≤ (c : ℝ) + 1 := by exact_mod_cast (by omega : a + 1 ≤ c + 1)
  exact hantiR hxa hxc hxy
private lemma alt_b_nonpos_f758 : (∑' n : ℕ, (-1 : ℝ) ^ n * (Real.log ((n : ℝ) + 1) / ((n : ℝ) + 1) ^ 2)) ≤ 0 := by
  set b : ℕ → ℝ := fun n : ℕ => Real.log ((n : ℝ) + 1) / ((n : ℝ) + 1) ^ 2 with hb
  have hsum : Summable b := by rw [hb]; exact summable_b_lin_f758
  have hsum_alt : Summable (fun n : ℕ => (-1 : ℝ) ^ n * b n) := hsum.alternating
  have hcsum : Summable (fun k : ℕ => b (k + 1)) :=
    (summable_nat_add_iff (f := b) 1).mpr hsum
  have hanti : Antitone (fun k : ℕ => b (k + 1)) := by
    intro a c hac
    exact b_antitone_ge1_f758 (Set.mem_Ici.mpr (by omega : 1 ≤ a + 1))
      (Set.mem_Ici.mpr (by omega : 1 ≤ c + 1)) (by omega : a + 1 ≤ c + 1)
  have hbound := alternating_series_error_bound (fun k : ℕ => b (k + 1)) hanti hcsum 1
  have hlow := (abs_le.mp hbound).1
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, one_mul] at hlow
  have hb2le : b 2 ≤ b 1 := by
    have h := b_antitone_ge1_f758 (Set.mem_Ici.mpr (show 1 ≤ (1 : ℕ) by norm_num))
      (Set.mem_Ici.mpr (show 1 ≤ (2 : ℕ) by norm_num)) (by norm_num : (1 : ℕ) ≤ 2)
    simpa [hb] using h
  have hSc : 0 ≤ ∑' k : ℕ, (-1 : ℝ) ^ k * b (k + 1) := by linarith
  have hshift := hsum_alt.sum_add_tsum_nat_add 1
  have h0 : (-1 : ℝ) ^ 0 * b 0 = 0 := by simp [hb]
  have htot : (∑' n : ℕ, (-1 : ℝ) ^ n * b n) = ∑' k : ℕ, (-1 : ℝ) ^ (k + 1) * b (k + 1) := by have h := hshift; simp only [Finset.sum_range_succ, Finset.sum_range_zero, h0, zero_add] at h; exact h.symm
  have hneg : (∑' k : ℕ, (-1 : ℝ) ^ (k + 1) * b (k + 1)) = - ∑' k : ℕ, (-1 : ℝ) ^ k * b (k + 1) := by rw [← tsum_neg]; apply tsum_congr; intro k; rw [pow_succ]; ring
  rw [htot, hneg]
  linarith
private lemma pi_sq_recip_bound_f758 : (12 : ℝ) / Real.pi ^ 2 ≤ 1215854203709 / 10 ^ 12 := by
  have hpi := Real.pi_gt_d20
  have hpi0 : (0 : ℝ) < Real.pi := Real.pi_pos
  have hlo0 : (0 : ℝ) ≤ 314159265358979323846 / 10 ^ 20 := by norm_num
  have hsq : (314159265358979323846 / 10 ^ 20 : ℝ) ^ 2 ≤ Real.pi ^ 2 := by nlinarith [hpi, hpi0]
  have h1 : (12 : ℝ) / Real.pi ^ 2 ≤ 12 / (314159265358979323846 / 10 ^ 20 : ℝ) ^ 2 := by rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith [hsq, hpi0]
  have h2 : 12 / (314159265358979323846 / 10 ^ 20 : ℝ) ^ 2 ≤ 1215854203709 / 10 ^ 12 := by norm_num
  linarith
private lemma norm_feta_f758 (n : ℕ) : ‖((-1 : ℂ) ^ (n + 1))‖ = 1 := by rw [norm_pow]; norm_num
private lemma LSeriesSummable_eta_f758 (s : ℂ) (hs : 1 < s.re) : LSeriesSummable (fun n : ℕ => (-1 : ℂ) ^ (n + 1)) s := by refine LSeriesSummable_of_bounded_of_one_lt_re (m := 1) ?_ hs; intro n hn; rw [norm_feta_f758 n]
private lemma eta_abscissa_lt_two_f758 : LSeries.abscissaOfAbsConv (fun n : ℕ => (-1 : ℂ) ^ (n + 1)) < (2 : ℂ).re := by
  have habs : LSeries.abscissaOfAbsConv (fun n : ℕ => (-1 : ℂ) ^ (n + 1)) ≤ (1 : EReal) := by apply LSeries.abscissaOfAbsConv_le_of_le_const; refine ⟨1, ?_⟩; intro n hn; rw [norm_feta_f758 n]
  rw [show (2 : ℂ).re = 2 by norm_num]
  exact lt_of_le_of_lt habs (EReal.coe_lt_coe_iff.mpr (by norm_num : (1 : ℝ) < 2))
private lemma term_eta_even_f758 (s : ℂ) (k : ℕ) : LSeries.term (fun n : ℕ => (-1 : ℂ) ^ (n + 1)) s (2 * k) = - LSeries.term (1 : ℕ → ℂ) s (2 * k) := by
  rcases eq_or_ne k 0 with rfl | hk
  · simp [LSeries.term_zero]
  · have hn : 2 * k ≠ 0 := by omega
    rw [LSeries.term_of_ne_zero hn, LSeries.term_of_ne_zero hn]
    simp only [Pi.one_apply]
    have hpow : (-1 : ℂ) ^ (2 * k + 1) = -1 := by rw [pow_add, pow_mul]; norm_num
    rw [hpow]
    ring
private lemma term_eta_odd_f758 (s : ℂ) (k : ℕ) : LSeries.term (fun n : ℕ => (-1 : ℂ) ^ (n + 1)) s (2 * k + 1) = LSeries.term (1 : ℕ → ℂ) s (2 * k + 1) := by
  have hn : 2 * k + 1 ≠ 0 := by omega
  rw [LSeries.term_of_ne_zero hn, LSeries.term_of_ne_zero hn]
  simp only [Pi.one_apply]
  have hpow : (-1 : ℂ) ^ (2 * k + 1 + 1) = 1 := by
    have h2 : 2 * k + 1 + 1 = 2 * (k + 1) := by omega
    rw [h2, pow_mul]
    norm_num
  rw [hpow]
private lemma term_one_even_f758 (s : ℂ) (hs : s ≠ 0) (k : ℕ) : LSeries.term (1 : ℕ → ℂ) s (2 * k) = (2 : ℂ) ^ (-s) * LSeries.term (1 : ℕ → ℂ) s k := by
  rcases eq_or_ne k 0 with rfl | hk
  · simp [LSeries.term_zero]
  · have h2k : 2 * k ≠ 0 := by omega
    rw [LSeries.term_of_ne_zero h2k, LSeries.term_of_ne_zero hk]
    simp only [Pi.one_apply]
    have hcast : ((2 * k : ℕ) : ℂ) = (2 : ℂ) * (k : ℂ) := by push_cast; ring
    rw [hcast]
    have hcp : ((2 : ℂ) * (k : ℂ)) ^ s = (2 : ℂ) ^ s * (k : ℂ) ^ s := by
      have h := Complex.mul_cpow_ofReal_nonneg (a := (2 : ℝ)) (b := (k : ℝ))
        (by norm_num) (Nat.cast_nonneg k) s
      simpa using h
    rw [hcp]
    rw [Complex.cpow_neg]
    have hdiv : (1 : ℂ) / ((2 : ℂ) ^ s * (k : ℂ) ^ s) = ((2 : ℂ) ^ s)⁻¹ * ((k : ℂ) ^ s)⁻¹ := by rw [one_div, mul_inv]
    rw [hdiv, one_div]
private lemma eta_relation_f758 (s : ℂ) (hs : 1 < s.re) : LSeries (fun n : ℕ => (-1 : ℂ) ^ (n + 1)) s = (1 - (2 : ℂ) ^ (1 - s)) * riemannZeta s := by
  have hs0 : s ≠ 0 := by intro h; rw [h] at hs; norm_num at hs
  have hone : LSeriesSummable (1 : ℕ → ℂ) s := LSeriesSummable_one_iff.mpr hs
  have heta : LSeriesSummable (fun n : ℕ => (-1 : ℂ) ^ (n + 1)) s :=
    LSeriesSummable_eta_f758 s hs
  set T : ℕ → ℂ := LSeries.term (1 : ℕ → ℂ) s with hT
  have hTe : Summable (fun k : ℕ => T (2 * k)) :=
    hone.comp_injective (by intro a b h; omega)
  have hTo : Summable (fun k : ℕ => T (2 * k + 1)) :=
    hone.comp_injective (by intro a b h; change 2 * a + 1 = 2 * b + 1 at h; omega)
  have hTsplit := tsum_even_add_odd hTe hTo
  have hE : (∑' k : ℕ, T (2 * k)) = (2 : ℂ) ^ (-s) * LSeries (1 : ℕ → ℂ) s := by rw [LSeries, ← tsum_mul_left]; apply tsum_congr; intro k; exact term_one_even_f758 s hs0 k
  have hOeq : (∑' k : ℕ, T (2 * k + 1)) = LSeries (1 : ℕ → ℂ) s - (∑' k : ℕ, T (2 * k)) := by have hL1 : LSeries (1 : ℕ → ℂ) s = ∑' k : ℕ, T k := rfl; rw [hL1, ← hTsplit]; ring
  have hEvenEta : (∑' k : ℕ, LSeries.term (fun n : ℕ => (-1 : ℂ) ^ (n + 1)) s (2 * k)) = - (∑' k : ℕ, T (2 * k)) := by rw [← tsum_neg]; apply tsum_congr; intro k; exact term_eta_even_f758 s k
  have hOddEta : (∑' k : ℕ, LSeries.term (fun n : ℕ => (-1 : ℂ) ^ (n + 1)) s (2 * k + 1)) = ∑' k : ℕ, T (2 * k + 1) := by apply tsum_congr; intro k; exact term_eta_odd_f758 s k
  have hEtaSplit : (∑' k : ℕ, LSeries.term (fun n : ℕ => (-1 : ℂ) ^ (n + 1)) s (2 * k)) + (∑' k : ℕ, LSeries.term (fun n : ℕ => (-1 : ℂ) ^ (n + 1)) s (2 * k + 1)) = LSeries (fun n : ℕ => (-1 : ℂ) ^ (n + 1)) s := by
    simpa [LSeries] using tsum_even_add_odd
      (heta.comp_injective (by intro a b h; omega))
      (heta.comp_injective (by intro a b h; change 2 * a + 1 = 2 * b + 1 at h; omega))
  have hpow : (2 : ℂ) ^ (1 - s) = 2 * (2 : ℂ) ^ (-s) := by have h := Complex.cpow_add (1 : ℂ) (-s) (by norm_num : (2 : ℂ) ≠ 0); rw [show (1 : ℂ) + (-s) = 1 - s by ring] at h; rw [h, Complex.cpow_one]
  calc LSeries (fun n : ℕ => (-1 : ℂ) ^ (n + 1)) s
      = (∑' k : ℕ, LSeries.term (fun n : ℕ => (-1 : ℂ) ^ (n + 1)) s (2 * k)) +
          (∑' k : ℕ, LSeries.term (fun n : ℕ => (-1 : ℂ) ^ (n + 1)) s (2 * k + 1)) :=
        hEtaSplit.symm
    _ = -(∑' k : ℕ, T (2 * k)) + (∑' k : ℕ, T (2 * k + 1)) := by rw [hEvenEta, hOddEta]
    _ = -((2 : ℂ) ^ (-s) * LSeries (1 : ℕ → ℂ) s) +
          (LSeries (1 : ℕ → ℂ) s - (2 : ℂ) ^ (-s) * LSeries (1 : ℕ → ℂ) s) := by
        rw [hE, hOeq, hE]
    _ = (1 - (2 : ℂ) ^ (1 - s)) * riemannZeta s := by rw [← LSeries_one_eq_riemannZeta hs, hpow]; ring
private lemma eta_hasDerivAt_f758 : HasDerivAt (LSeries (fun n : ℕ => (-1 : ℂ) ^ (n + 1))) (- LSeries (LSeries.logMul (fun n : ℕ => (-1 : ℂ) ^ (n + 1))) 2) 2 :=
  LSeries_hasDerivAt eta_abscissa_lt_two_f758
private lemma zeta_hasDerivAt_f758 : HasDerivAt riemannZeta (- LSeries (LSeries.logMul (1 : ℕ → ℂ)) 2) 2 := by
  have habs : LSeries.abscissaOfAbsConv (1 : ℕ → ℂ) = 1 := LSeries.abscissaOfAbsConv_one
  have h := LSeries_hasDerivAt (f := (1 : ℕ → ℂ)) (s := (2 : ℂ))
    (by rw [habs, show (2 : ℂ).re = (2 : ℝ) by norm_num]
        exact EReal.coe_lt_coe_iff.mpr (by norm_num : (1 : ℝ) < 2))
  have hev : riemannZeta =ᶠ[nhds (2 : ℂ)] LSeries (1 : ℕ → ℂ) := by
    have hopen : IsOpen {s : ℂ | 1 < s.re} := isOpen_lt continuous_const Complex.continuous_re
    have hmem : (2 : ℂ) ∈ {s : ℂ | 1 < s.re} := by simp
    filter_upwards [hopen.mem_nhds hmem] with s hs
    exact (LSeries_one_eq_riemannZeta hs).symm
  exact h.congr_of_eventuallyEq hev
private lemma eta_deriv_eq_f758 : - LSeries (LSeries.logMul (fun n : ℕ => (-1 : ℂ) ^ (n + 1))) 2 = (1 / 2 : ℂ) * Complex.log 2 * riemannZeta 2 + (1 / 2 : ℂ) * deriv riemannZeta 2 := by
  have hη := eta_hasDerivAt_f758
  have hζ := zeta_hasDerivAt_f758
  have hneg : (1 - (2 : ℂ)) = (-1 : ℂ) := by norm_num
  have hc2 : (2 : ℂ) ^ (1 - (2 : ℂ)) = (1 / 2 : ℂ) := by rw [hneg, Complex.cpow_neg_one]; norm_num
  have hlin : HasDerivAt (fun s : ℂ => 1 - s) (-1 : ℂ) 2 := by
    have h0 := (hasDerivAt_const (x := (2 : ℂ)) (c := (1 : ℂ))).sub (hasDerivAt_id (2 : ℂ))
    convert h0 using 1
    · ext s; rfl
    · ring
  have hcpow : HasDerivAt (fun s : ℂ => (2 : ℂ) ^ (1 - s)) ((2 : ℂ) ^ (1 - (2 : ℂ)) * Complex.log 2 * (-1)) 2 :=
    hlin.const_cpow (Or.inl (by norm_num : (2 : ℂ) ≠ 0))
  have hfac : HasDerivAt (fun s : ℂ => 1 - (2 : ℂ) ^ (1 - s)) ((1 / 2 : ℂ) * Complex.log 2) 2 := by have h := (hasDerivAt_const (x := (2 : ℂ)) (c := (1 : ℂ))).sub hcpow; convert h using 1; rw [hc2]; ring
  have hprod := hfac.mul hζ
  have hprod_deriv : deriv (fun s : ℂ => (1 - (2 : ℂ) ^ (1 - s)) * riemannZeta s) 2 = deriv ((fun s : ℂ => 1 - (2 : ℂ) ^ (1 - s)) * riemannZeta) 2 := by congr 1
  have heq_deriv : deriv (LSeries (fun n : ℕ => (-1 : ℂ) ^ (n + 1))) 2 = deriv (fun s : ℂ => (1 - (2 : ℂ) ^ (1 - s)) * riemannZeta s) 2 := by
    apply Filter.EventuallyEq.deriv_eq
    have hopen : IsOpen {s : ℂ | 1 < s.re} := isOpen_lt continuous_const Complex.continuous_re
    have hmem : (2 : ℂ) ∈ {s : ℂ | 1 < s.re} := by simp
    filter_upwards [hopen.mem_nhds hmem] with s hs
    exact eta_relation_f758 s hs
  rw [hη.deriv, hprod_deriv, hprod.deriv] at heq_deriv
  have hhalf : (1 - (2 : ℂ) ^ (1 - (2 : ℂ))) = (1 / 2 : ℂ) := by rw [hc2]; norm_num
  rw [hhalf] at heq_deriv
  rw [hζ.deriv]
  exact heq_deriv
private lemma S_complex_eq_f758 : - deriv riemannZeta 2 / riemannZeta 2 = ((Real.log 2 : ℝ) : ℂ) + ((12 / Real.pi ^ 2 : ℝ) : ℂ) * LSeries (LSeries.logMul (fun n : ℕ => (-1 : ℂ) ^ (n + 1))) 2 := by
  have h := eta_deriv_eq_f758
  have hlog : Complex.log 2 = ((Real.log 2 : ℝ) : ℂ) := by simpa using (Complex.ofReal_log (by norm_num : (0 : ℝ) ≤ 2))
  have hd : deriv riemannZeta 2 = - 2 * LSeries (LSeries.logMul (fun n : ℕ => (-1 : ℂ) ^ (n + 1))) 2 - Complex.log 2 * riemannZeta 2 := by
    calc deriv riemannZeta 2
        = 2 * ((1 / 2 : ℂ) * Complex.log 2 * riemannZeta 2 +
            (1 / 2 : ℂ) * deriv riemannZeta 2) - Complex.log 2 * riemannZeta 2 := by ring
      _ = 2 * (- LSeries (LSeries.logMul (fun n : ℕ => (-1 : ℂ) ^ (n + 1))) 2) -
            Complex.log 2 * riemannZeta 2 := by rw [← h]
      _ = - 2 * LSeries (LSeries.logMul (fun n : ℕ => (-1 : ℂ) ^ (n + 1))) 2 -
            Complex.log 2 * riemannZeta 2 := by ring
  rw [hd, hlog, riemannZeta_two]
  have hp : ((Real.pi : ℂ)) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hp2 : ((Real.pi : ℂ)) ^ 2 ≠ 0 := pow_ne_zero 2 hp
  push_cast
  field_simp
  ring
private lemma eta_logmul_realsum_f758 : LSeries (LSeries.logMul (fun n : ℕ => (-1 : ℂ) ^ (n + 1))) 2 = ((∑' n : ℕ, ((-1 : ℝ) ^ n * (Real.log ((n : ℝ) + 1) / ((n : ℝ) + 1) ^ 2) : ℝ)) : ℂ) := by
  have hl : LSeries.abscissaOfAbsConv (LSeries.logMul (fun n : ℕ => (-1 : ℂ) ^ (n + 1))) < (2 : ℂ).re := by simpa [LSeries.abscissaOfAbsConv_logMul] using eta_abscissa_lt_two_f758
  have hsum_term : Summable (LSeries.term (LSeries.logMul (fun n : ℕ => (-1 : ℂ) ^ (n + 1))) 2) :=
    LSeriesSummable_of_abscissaOfAbsConv_lt_re hl
  have hL : LSeries (LSeries.logMul (fun n : ℕ => (-1 : ℂ) ^ (n + 1))) 2 = ∑' n : ℕ, LSeries.term (LSeries.logMul (fun n : ℕ => (-1 : ℂ) ^ (n + 1))) 2 (n + 1) := by rw [LSeries]; have h := hsum_term.sum_add_tsum_nat_add 1; simpa [LSeries.term_zero] using h.symm
  rw [hL]
  apply tsum_congr
  intro n
  have hn : n + 1 ≠ 0 := by omega
  rw [LSeries.term_of_ne_zero hn]
  have hlog : Complex.log ((n + 1 : ℕ) : ℂ) = ((Real.log ((n : ℝ) + 1)) : ℂ) := by
    have hreal : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by push_cast; ring
    rw [← hreal]
    exact (Complex.ofReal_log (by positivity : (0 : ℝ) ≤ ((n + 1 : ℕ) : ℝ))).symm
  have hpow_sign : (-1 : ℂ) ^ ((n + 1) + 1) = (-1 : ℂ) ^ n := by rw [show n + 1 + 1 = n + 2 by omega, pow_add, show (-1 : ℂ) ^ 2 = 1 by norm_num, mul_one]
  have hden : (((n + 1 : ℕ) : ℂ) ^ (2 : ℂ)) = ((((n : ℝ) + 1) ^ 2 : ℝ) : ℂ) := by
    rw [show (2 : ℂ) = ((2 : ℕ) : ℂ) by norm_num, Complex.cpow_natCast]
    have hreal : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by push_cast; ring
    rw [← hreal]
    push_cast
    ring
  simp only [LSeries.logMul]
  rw [hlog, hpow_sign, hden]
  push_cast
  ring
private lemma summable_vonMangoldt_div_sq_f758 : Summable (fun n : ℕ => ArithmeticFunction.vonMangoldt n / (n : ℝ) ^ 2) := by
  have htail : Summable (fun n : ℕ => ArithmeticFunction.vonMangoldt (n + 2) / (((n + 2 : ℕ) : ℝ) ^ 2)) := by
    have hps : Summable (fun n : ℕ => 4 * (((n : ℝ) + 2) ^ (-(7 / 4) : ℝ))) := by
      have h0 : Summable (fun n : ℕ => ((n : ℝ) ^ (-(7 / 4) : ℝ))) := by rw [Real.summable_nat_rpow]; norm_num
      have h1 := (summable_nat_add_iff (f := fun n : ℕ => ((n : ℝ) ^ (-(7 / 4) : ℝ))) 2).mpr h0
      have h2 : Summable (fun n : ℕ => ((n : ℝ) + 2) ^ (-(7 / 4) : ℝ)) := by refine h1.congr (fun n => ?_); push_cast; ring
      exact h2.mul_left 4
    refine Summable.of_nonneg_of_le ?_ ?_ hps
    · intro n
      exact div_nonneg ArithmeticFunction.vonMangoldt_nonneg (by positivity)
    · intro n
      have hx : (0 : ℝ) < ((n + 2 : ℕ) : ℝ) := by positivity
      have hΛ := ArithmeticFunction.vonMangoldt_le_log (n := n + 2)
      have hlog : Real.log ((n + 2 : ℕ) : ℝ) ≤ 4 * (((n + 2 : ℕ) : ℝ)) ^ (1 / 4 : ℝ) := by
        have h := Real.log_le_rpow_div hx.le (show (0 : ℝ) < 1 / 4 by norm_num)
        calc Real.log ((n + 2 : ℕ) : ℝ) ≤ ((n + 2 : ℕ) : ℝ) ^ (1 / 4 : ℝ) / (1 / 4) := h
          _ = 4 * ((n + 2 : ℕ) : ℝ) ^ (1 / 4 : ℝ) := by ring
      have hdiv : 4 * (((n + 2 : ℕ) : ℝ) ^ (1 / 4 : ℝ)) / (((n + 2 : ℕ) : ℝ) ^ 2) = 4 * (((n : ℝ) + 2) ^ (-(7 / 4) : ℝ)) := by
        have heq : ((n + 2 : ℕ) : ℝ) = (n : ℝ) + 2 := by push_cast; ring
        rw [heq]
        have hx2 : (0 : ℝ) < (n : ℝ) + 2 := by positivity
        rw [mul_div_assoc]
        congr 1
        have h2 : (((n : ℝ) + 2) ^ 2 : ℝ) = ((n : ℝ) + 2) ^ ((2 : ℕ) : ℝ) := by rw [Real.rpow_natCast]
        rw [h2, ← Real.rpow_sub hx2]
        norm_num
      calc ArithmeticFunction.vonMangoldt (n + 2) / (((n + 2 : ℕ) : ℝ) ^ 2)
          ≤ Real.log ((n + 2 : ℕ) : ℝ) / (((n + 2 : ℕ) : ℝ) ^ 2) :=
            div_le_div_of_nonneg_right hΛ (by positivity)
        _ ≤ 4 * (((n + 2 : ℕ) : ℝ) ^ (1 / 4 : ℝ)) / (((n + 2 : ℕ) : ℝ) ^ 2) :=
            div_le_div_of_nonneg_right hlog (by positivity)
        _ = 4 * (((n : ℝ) + 2) ^ (-(7 / 4) : ℝ)) := hdiv
  exact (summable_nat_add_iff (f := fun n : ℕ =>
    ArithmeticFunction.vonMangoldt n / (n : ℝ) ^ 2) 2).mp htail
private lemma vonMangoldt_tsum_eq_prime_sum_f758 : (∑' n : ℕ, ArithmeticFunction.vonMangoldt n / (n : ℝ) ^ 2) = ∑' p : ℕ, (if p.Prime then Real.log p / ((p : ℝ) ^ 2 - 1) else 0) := by
  have hsumm := summable_vonMangoldt_div_sq_f758
  have hsupp : Function.support (fun n : ℕ => ArithmeticFunction.vonMangoldt n / (n : ℝ) ^ 2) ⊆ {n | IsPrimePow n} := by
    intro n hn
    have hΛ : ArithmeticFunction.vonMangoldt n ≠ 0 := by intro h; apply hn; simp [h]
    exact ArithmeticFunction.vonMangoldt_ne_zero_iff.mp hΛ
  rw [tsum_eq_tsum_primes_of_support_subset_prime_powers hsumm hsupp]
  have hinner : ∀ p : Nat.Primes, (∑' k : ℕ, ArithmeticFunction.vonMangoldt ((p : ℕ) ^ (k + 1)) / (((p : ℕ) ^ (k + 1) : ℕ) : ℝ) ^ 2) = Real.log (p : ℝ) / (((p : ℝ) ^ 2) - 1) := by
    intro p
    have hp : Nat.Prime (p : ℕ) := p.prop
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
    have hΛp : ArithmeticFunction.vonMangoldt (p : ℕ) = Real.log (p : ℝ) :=
      ArithmeticFunction.vonMangoldt_apply_prime hp
    have hterms : (fun k : ℕ => ArithmeticFunction.vonMangoldt ((p : ℕ) ^ (k + 1)) / (((p : ℕ) ^ (k + 1) : ℕ) : ℝ) ^ 2) = fun k : ℕ => Real.log (p : ℝ) * ((((p : ℝ) ^ 2)⁻¹) ^ (k + 1)) := by
      funext k
      have hΛ : ArithmeticFunction.vonMangoldt ((p : ℕ) ^ (k + 1)) = Real.log (p : ℝ) := by rw [ArithmeticFunction.vonMangoldt_apply_pow (by omega : k + 1 ≠ 0), hΛp]
      rw [hΛ]
      push_cast
      have hsq : ((p : ℝ) ^ (k + 1)) ^ 2 = ((p : ℝ) ^ 2) ^ (k + 1) := by rw [← pow_mul, ← pow_mul]; congr 1; ring
      rw [hsq, div_eq_mul_inv, ← inv_pow]
    rw [hterms, tsum_mul_left]
    have hppos : (0 : ℝ) < (p : ℝ) ^ 2 := by positivity
    have hgt1 : (1 : ℝ) < (p : ℝ) ^ 2 := by nlinarith
    have hr0 : (0 : ℝ) ≤ ((p : ℝ) ^ 2)⁻¹ := by positivity
    have hr1 : ((p : ℝ) ^ 2)⁻¹ < 1 := by have hinvpos : 0 < ((p : ℝ) ^ 2)⁻¹ := inv_pos.mpr hppos; have hmul : ((p : ℝ) ^ 2)⁻¹ * (p : ℝ) ^ 2 = 1 := inv_mul_cancel₀ hppos.ne'; nlinarith
    have hgeom : (∑' k : ℕ, ((((p : ℝ) ^ 2)⁻¹) ^ (k + 1))) = ((p : ℝ) ^ 2 - 1)⁻¹ := by
      have hg := tsum_geometric_of_lt_one hr0 hr1
      have hshift : (∑' k : ℕ, ((((p : ℝ) ^ 2)⁻¹) ^ (k + 1))) = (((p : ℝ) ^ 2)⁻¹) * (∑' k : ℕ, ((((p : ℝ) ^ 2)⁻¹) ^ k)) := by rw [← tsum_mul_left]; apply tsum_congr; intro k; rw [pow_succ']
      rw [hshift, hg]
      have hq1 : ((p : ℝ) ^ 2) - 1 ≠ 0 := by linarith
      field_simp [hppos.ne', hq1]
    rw [hgeom, mul_comm, div_eq_mul_inv]
    ring
  have h1 : (∑' p : Nat.Primes, ∑' k : ℕ, ArithmeticFunction.vonMangoldt ((p : ℕ) ^ (k + 1)) / (((p : ℕ) ^ (k + 1) : ℕ) : ℝ) ^ 2) = ∑' p : Nat.Primes, Real.log (p : ℝ) / (((p : ℝ) ^ 2) - 1) := by apply tsum_congr; exact hinner
  rw [h1]
  have hts : (∑' p : Nat.Primes, Real.log (p : ℝ) / (((p : ℝ) ^ 2) - 1)) = ∑' p : ℕ, (if p.Prime then Real.log (p : ℝ) / (((p : ℝ) ^ 2) - 1) else 0) := by
    change (∑' x : {p : ℕ // p.Prime},
      (fun p : ℕ => Real.log (p : ℝ) / (((p : ℝ) ^ 2) - 1)) (x : ℕ)) = _
    have hsub := tsum_subtype {p : ℕ | p.Prime}
      (fun p : ℕ => Real.log (p : ℝ) / (((p : ℝ) ^ 2) - 1))
    trans ∑' p : ℕ, Set.indicator {p : ℕ | p.Prime}
        (fun p : ℕ => Real.log (p : ℝ) / (((p : ℝ) ^ 2) - 1)) p
    · exact hsub
    · apply tsum_congr
      intro p
      by_cases hp : p.Prime
      · simp [Set.indicator, hp]
      · simp [Set.indicator, hp]
  exact hts
private lemma prime_sum_eq_neg_deriv_re_f758 : (∑' p : ℕ, (if p.Prime then Real.log p / ((p : ℝ) ^ 2 - 1) else 0)) = (- deriv riemannZeta 2 / riemannZeta 2).re := by
  rw [← ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div (s := (2 : ℂ)) (by norm_num)]
  have hsummable : Summable (LSeries.term (fun n : ℕ => ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ)) 2) :=
    ArithmeticFunction.LSeriesSummable_vonMangoldt (by norm_num)
  rw [LSeries, Complex.re_tsum hsummable]
  have hterm_re : (fun n : ℕ => (LSeries.term (fun n : ℕ => ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ)) 2 n).re) = fun n : ℕ => ArithmeticFunction.vonMangoldt n / (n : ℝ) ^ 2 := by
    funext n
    by_cases hn : n = 0
    · subst hn; simp [LSeries.term_zero]
    · rw [LSeries.term_of_ne_zero hn]
      have hden : ((n : ℂ) ^ (2 : ℂ)) = ((((n : ℝ) ^ 2 : ℝ) : ℂ)) := by rw [show (2 : ℂ) = ((2 : ℕ) : ℂ) by norm_num, Complex.cpow_natCast]; push_cast; ring
      rw [hden]
      have hcast : ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) / ((((n : ℝ) ^ 2 : ℝ) : ℂ)) = ((ArithmeticFunction.vonMangoldt n / (n : ℝ) ^ 2 : ℝ) : ℂ) := by push_cast; ring
      rw [hcast, Complex.ofReal_re]
  rw [hterm_re]
  exact (vonMangoldt_tsum_eq_prime_sum_f758).symm
private lemma B_floor_lower_f758 (n K : ℕ) (hn : 2 ≤ n) (q : ℚ) (hq : (q : ℝ) ≤ Real.log n) : (((⌊q * 10 ^ 15 / ((n : ℚ) * ((n : ℚ) ^ 2 - 1))⌋ : ℤ) : ℝ) / 10 ^ 15) ≤ Real.log n / ((n : ℝ) * ((n : ℝ) ^ 2 - 1)) := by
  have hfl := rat_floor_le_cast_f758 (q * 10 ^ 15 / ((n : ℚ) * ((n : ℚ) ^ 2 - 1)))
  have hn0 : (0 : ℝ) < (n : ℝ) * ((n : ℝ) ^ 2 - 1) := by
    have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
    nlinarith
  calc (((⌊q * 10 ^ 15 / ((n : ℚ) * ((n : ℚ) ^ 2 - 1))⌋ : ℤ) : ℝ) / 10 ^ 15)
      ≤ (((q * 10 ^ 15 / ((n : ℚ) * ((n : ℚ) ^ 2 - 1)) : ℚ) : ℝ) / 10 ^ 15) :=
        div_le_div_of_nonneg_right hfl (by norm_num)
    _ = (q : ℝ) / ((n : ℝ) * ((n : ℝ) ^ 2 - 1)) := by push_cast; field_simp
    _ ≤ Real.log n / ((n : ℝ) * ((n : ℝ) ^ 2 - 1)) :=
        div_le_div_of_nonneg_right hq hn0.le
private lemma summable_Bterm_f758 : Summable (fun p : ℕ => if p.Prime then Real.log p / ((p : ℝ) * ((p : ℝ) ^ 2 - 1)) else 0) := by
  have h := LeanLab.RieselVaughan1983.Lemma2.a0Term_summable
  refine Summable.of_nonneg_of_le ?_ ?_ h
  · intro p
    by_cases hp : p.Prime
    · rw [if_pos hp]
      have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
      have hlog0 : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by linarith)
      have hden : (0 : ℝ) < p * (p ^ 2 - 1) := by nlinarith
      exact div_nonneg hlog0 hden.le
    · rw [if_neg hp]
  · intro p
    by_cases hp : p.Prime
    · rw [if_pos hp]
      have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
      have hlog0 : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by linarith)
      have hd1 : (0 : ℝ) < p * (p - 1) := by nlinarith
      have hd2 : (0 : ℝ) < p * (p ^ 2 - 1) := by nlinarith
      have hdle : (p : ℝ) * ((p : ℝ) - 1) ≤ (p : ℝ) * ((p : ℝ) ^ 2 - 1) := by apply mul_le_mul_of_nonneg_left _ (by linarith : (0 : ℝ) ≤ (p : ℝ)); nlinarith
      have hle : Real.log (p : ℝ) / (p * (p ^ 2 - 1)) ≤ Real.log (p : ℝ) / (p * (p - 1)) := by rw [div_le_div_iff₀ hd2 hd1]; exact mul_le_mul_of_nonneg_left hdle hlog0
      have ha0 : LeanLab.RieselVaughan1983.Lemma2.a0Term p = Real.log (p : ℝ) / (p * (p - 1)) := by unfold LeanLab.RieselVaughan1983.Lemma2.a0Term; rw [if_pos hp]
      rw [ha0]
      exact hle
    · rw [if_neg hp]
      simp [LeanLab.RieselVaughan1983.Lemma2.a0Term, hp]
private lemma D89_eq_f758 : (List.range 90).filter (fun n => decide (Nat.Prime n)) = [2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89] := by decide +kernel
private lemma D89_nodup_f758 : ([2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89] : List ℕ).Nodup := by decide +kernel
private lemma B_small_list_f758 : (([2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89] : List ℕ).map (fun n => ⌊(((Nat.log 2 n : ℚ) * (6931471805599453 / 10 ^ 16) + ∑ k ∈ Finset.range 5, (2 : ℚ) * (1 / (2 * (k : ℚ) + 1)) * ((((((n) : ℕ) : ℚ) - (2 : ℚ) ^ Nat.log 2 n) / ((((n) : ℕ) : ℚ) + (2 : ℚ) ^ Nat.log 2 n)) ^ (2 * k + 1))) * 10 ^ 15 / ((((n) : ℕ) : ℚ) * ((((n) : ℕ) : ℚ) ^ 2 - 1)))⌋)).sum = (185349629918126 : ℤ) := by decide +kernel
private lemma B_small_f758 : (∑ n ∈ (Finset.Ico 2 90).filter Nat.Prime, ⌊(((Nat.log 2 n : ℚ) * (6931471805599453 / 10 ^ 16) + ∑ k ∈ Finset.range 5, (2 : ℚ) * (1 / (2 * (k : ℚ) + 1)) * ((((((n) : ℕ) : ℚ) - (2 : ℚ) ^ Nat.log 2 n) / ((((n) : ℕ) : ℚ) + (2 : ℚ) ^ Nat.log 2 n)) ^ (2 * k + 1))) * 10 ^ 15 / ((((n) : ℕ) : ℚ) * ((((n) : ℕ) : ℚ) ^ 2 - 1)))⌋) = (185349629918126 : ℤ) := by
  have hset : (Finset.Ico 2 90).filter Nat.Prime = ([2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89] : List ℕ).toFinset := by
    ext n
    simp only [Finset.mem_filter, Finset.mem_Ico, List.mem_toFinset]
    constructor
    · rintro ⟨⟨h2, h90⟩, hp⟩
      have hmem : n ∈ (List.range 90).filter (fun m => decide (Nat.Prime m)) := by rw [List.mem_filter]; exact ⟨List.mem_range.mpr (by omega), by simpa using hp⟩
      rwa [D89_eq_f758] at hmem
    · intro hmem
      have hmem2 : n ∈ (List.range 90).filter (fun m => decide (Nat.Prime m)) := by rw [D89_eq_f758]; exact hmem
      have hn90 : n < 90 := List.mem_range.mp (List.mem_filter.mp hmem2).1
      have hp : Nat.Prime n := by simpa using (List.mem_filter.mp hmem2).2
      exact ⟨⟨hp.two_le, hn90⟩, hp⟩
  rw [hset, List.sum_toFinset _ D89_nodup_f758]
  exact B_small_list_f758
private lemma D89_primes_f758 : ∀ p ∈ ([2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89] : List ℕ), Nat.Prime p := by
  intro p hp
  have hmem : p ∈ (List.range 90).filter (fun m => decide (Nat.Prime m)) := by rw [D89_eq_f758]; exact hp
  simpa using (List.mem_filter.mp hmem).2
private lemma D89_le_f758 : ∀ p ∈ ([2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89] : List ℕ), p ≤ 89 := by
  intro p hp
  have hmem : p ∈ (List.range 90).filter (fun m => decide (Nat.Prime m)) := by rw [D89_eq_f758]; exact hp
  have := List.mem_range.mp (List.mem_filter.mp hmem).1
  omega
private lemma D89_pos_f758 : ∀ p ∈ ([2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89] : List ℕ), 0 < p := by intro p hp; exact (D89_primes_f758 p hp).pos
private lemma prime_dvd_list_prod_le_f758 {q B : ℕ} (hq : q.Prime) : ∀ (l : List ℕ), (∀ a ∈ l, 0 < a ∧ a ≤ B) → q ∣ l.prod → q ≤ B := by
  intro l
  induction l with
  | nil => intro _ hd; have h1 := Nat.dvd_one.mp hd; have h2 := hq.two_le; omega
  | cons a t ih =>
    intro hle hd
    rw [List.prod_cons] at hd
    rcases hq.dvd_mul.mp hd with h | h
    · have ha := hle a (by simp)
      exact le_trans (Nat.le_of_dvd ha.1 h) ha.2
    · exact ih (fun b hb => hle b (by simp [hb])) h
private lemma mem_D89_of_prime_f758 (n : ℕ) (hn : n ≤ 89) (hp : Nat.Prime n) : n ∈ ([2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89] : List ℕ) := by
  have hmem : n ∈ (List.range 90).filter (fun m => decide (Nat.Prime m)) := by rw [List.mem_filter]; exact ⟨List.mem_range.mpr (by omega), by simpa using hp⟩
  rwa [D89_eq_f758] at hmem
private lemma M89_eq_f758 : (23768741896345550770650537601358310 : ℕ) = ([2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89] : List ℕ).prod := by decide +kernel
private lemma prime_iff_gcd_large_89_f758 (n : ℕ) (hn1 : 89 < n) (hn2 : n ≤ 8192) : Nat.Prime n ↔ Nat.gcd n 23768741896345550770650537601358310 = 1 := by
  constructor
  · intro hp
    by_contra hg
    have hpos : 0 < Nat.gcd n 23768741896345550770650537601358310 := Nat.gcd_pos_of_pos_right n (by norm_num)
    have hg1 : Nat.gcd n 23768741896345550770650537601358310 ≠ 1 := hg
    obtain ⟨q, hq, hqd⟩ := Nat.exists_prime_and_dvd hg1
    have hqn : q ∣ n := hqd.trans (Nat.gcd_dvd_left _ _)
    have hqM : q ∣ 23768741896345550770650537601358310 := hqd.trans (Nat.gcd_dvd_right _ _)
    have hq89 : q ≤ 89 := by rw [M89_eq_f758] at hqM; exact prime_dvd_list_prod_le_f758 (B := 89) hq _ (fun a ha => ⟨D89_pos_f758 a ha, D89_le_f758 a ha⟩) hqM
    have hqeq : q = n := (Nat.prime_dvd_prime_iff_eq hq hp).mp hqn
    omega
  · intro hg
    by_contra hnp
    have hpos : 0 < n := by omega
    have hmin : Nat.Prime n.minFac := Nat.minFac_prime (by omega)
    have hdv : n.minFac ∣ n := Nat.minFac_dvd n
    have hsq : n.minFac ^ 2 ≤ n := Nat.minFac_sq_le_self hpos hnp
    have hle90 : n.minFac ≤ 90 := by
      by_contra h
      have : 91 ≤ n.minFac := by omega
      nlinarith
    have hle89 : n.minFac ≤ 89 := by
      by_contra h
      have h1 : n.minFac = 90 := by omega
      rw [h1] at hmin
      norm_num at hmin
    have hminD : n.minFac ∈ ([2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89] : List ℕ) := mem_D89_of_prime_f758 n.minFac hle89 hmin
    have hmindvd : n.minFac ∣ 23768741896345550770650537601358310 := by rw [M89_eq_f758]; exact List.dvd_prod hminD
    have hgd : n.minFac ∣ Nat.gcd n 23768741896345550770650537601358310 := Nat.dvd_gcd hdv hmindvd
    rw [hg] at hgd
    have hle1 := Nat.le_of_dvd (by norm_num) hgd
    have h2 := hmin.two_le
    omega
private lemma bridge_sum_B_f758 (a len : ℕ) (ha : 90 ≤ a) (hb : a + len ≤ 8192) (F : ℕ → ℤ) : (∑ n ∈ (Finset.Ico a (a + len)).filter Nat.Prime, F n) = (((List.range len).filter (fun i => decide (Nat.gcd (a + i) 23768741896345550770650537601358310 = 1))).map (fun i => F (a + i))).sum := by
  have hnod : ((List.range len).filter (fun i => decide (Nat.gcd (a + i) 23768741896345550770650537601358310 = 1))).Nodup :=
    List.Nodup.filter _ List.nodup_range
  have hset : (((List.range len).filter (fun i => decide (Nat.gcd (a + i) 23768741896345550770650537601358310 = 1))).map (fun i => a + i)).toFinset = (Finset.Ico a (a + len)).filter Nat.Prime := by
    ext n
    simp only [List.mem_toFinset, List.mem_map, List.mem_filter, List.mem_range,
      Finset.mem_filter, Finset.mem_Ico, decide_eq_true_eq]
    constructor
    · rintro ⟨i, ⟨hi, hg⟩, rfl⟩
      exact ⟨⟨by omega, by omega⟩, (prime_iff_gcd_large_89_f758 (a + i) (by omega) (by omega)).mpr hg⟩
    · rintro ⟨⟨h1, h2⟩, hp⟩
      refine ⟨n - a, ⟨by omega, ?_⟩, by omega⟩
      have hna : a + (n - a) = n := by omega
      rw [hna]
      exact (prime_iff_gcd_large_89_f758 n (by omega) (by omega)).mp hp
  have hnod2 : (((List.range len).filter (fun i => decide (Nat.gcd (a + i) 23768741896345550770650537601358310 = 1))).map (fun i => a + i)).Nodup :=
    hnod.map (by intro x y h; change a + x = a + y at h; omega)
  rw [← hset, List.sum_toFinset F hnod2, List.map_map]
  rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma B_blk_0_f758 : (((List.range 4000).filter (fun i => decide (Nat.gcd (90 + i) 23768741896345550770650537601358310 = 1))).map (fun i => ⌊(((Nat.log 2 (90 + i) : ℚ) * (6931471805599453 / 10 ^ 16) + ∑ k ∈ Finset.range 5, (2 : ℚ) * (1 / (2 * (k : ℚ) + 1)) * (((((((90 + i)) : ℕ) : ℚ) - (2 : ℚ) ^ Nat.log 2 (90 + i)) / (((((90 + i)) : ℕ) : ℚ) + (2 : ℚ) ^ Nat.log 2 (90 + i))) ^ (2 * k + 1))) * 10 ^ 15 / (((((90 + i)) : ℕ) : ℚ) * (((((90 + i)) : ℕ) : ℚ) ^ 2 - 1)))⌋)).sum = (55957601441 : ℤ) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma B_blk_1_f758 : (((List.range 4102).filter (fun i => decide (Nat.gcd (4090 + i) 23768741896345550770650537601358310 = 1))).map (fun i => ⌊(((Nat.log 2 (4090 + i) : ℚ) * (6931471805599453 / 10 ^ 16) + ∑ k ∈ Finset.range 5, (2 : ℚ) * (1 / (2 * (k : ℚ) + 1)) * (((((((4090 + i)) : ℕ) : ℚ) - (2 : ℚ) ^ Nat.log 2 (4090 + i)) / (((((4090 + i)) : ℕ) : ℚ) + (2 : ℚ) ^ Nat.log 2 (4090 + i))) ^ (2 * k + 1))) * 10 ^ 15 / (((((4090 + i)) : ℕ) : ℚ) * (((((4090 + i)) : ℕ) : ℚ) ^ 2 - 1)))⌋)).sum = (22208101 : ℤ) := by decide +kernel
private lemma B_sum_all_f758 : (∑ n ∈ (Finset.Ico 2 8192).filter Nat.Prime, ⌊(((Nat.log 2 n : ℚ) * (6931471805599453 / 10 ^ 16) + ∑ k ∈ Finset.range 5, (2 : ℚ) * (1 / (2 * (k : ℚ) + 1)) * ((((((n) : ℕ) : ℚ) - (2 : ℚ) ^ Nat.log 2 n) / ((((n) : ℕ) : ℚ) + (2 : ℚ) ^ Nat.log 2 n)) ^ (2 * k + 1))) * 10 ^ 15 / ((((n) : ℕ) : ℚ) * ((((n) : ℕ) : ℚ) ^ 2 - 1)))⌋) = (185405609727668 : ℤ) := by
  rw [Finset.sum_filter]
  set H : ℕ → ℤ := fun n => if Nat.Prime n then ⌊(((Nat.log 2 n : ℚ) * (6931471805599453 / 10 ^ 16) + ∑ k ∈ Finset.range 5, (2 : ℚ) * (1 / (2 * (k : ℚ) + 1)) * ((((((n) : ℕ) : ℚ) - (2 : ℚ) ^ Nat.log 2 n) / ((((n) : ℕ) : ℚ) + (2 : ℚ) ^ Nat.log 2 n)) ^ (2 * k + 1))) * 10 ^ 15 / ((((n) : ℕ) : ℚ) * ((((n) : ℕ) : ℚ) ^ 2 - 1)))⌋ else 0 with hH
  have hsplit1 : (∑ n ∈ Finset.Ico 2 8192, H n) = (∑ n ∈ Finset.Ico 2 90, H n) + (∑ n ∈ Finset.Ico 90 8192, H n) :=
    (Finset.sum_Ico_consecutive H (by omega) (by omega)).symm
  have hsplit2 : (∑ n ∈ Finset.Ico 90 8192, H n) = (∑ n ∈ Finset.Ico 90 4090, H n) + (∑ n ∈ Finset.Ico 4090 8192, H n) :=
    (Finset.sum_Ico_consecutive H (by omega) (by omega)).symm
  rw [hsplit1, hsplit2]
  have hsmall : (∑ n ∈ Finset.Ico 2 90, H n) = (185349629918126 : ℤ) := by rw [hH]; rw [← Finset.sum_filter]; exact B_small_f758
  have hb0 : (∑ n ∈ Finset.Ico 90 4090, H n) = (55957601441 : ℤ) := by
    rw [hH]
    rw [← Finset.sum_filter]
    have h := bridge_sum_B_f758 90 4000 (by norm_num) (by norm_num) (fun n => ⌊(((Nat.log 2 n : ℚ) * (6931471805599453 / 10 ^ 16) + ∑ k ∈ Finset.range 5, (2 : ℚ) * (1 / (2 * (k : ℚ) + 1)) * ((((((n) : ℕ) : ℚ) - (2 : ℚ) ^ Nat.log 2 n) / ((((n) : ℕ) : ℚ) + (2 : ℚ) ^ Nat.log 2 n)) ^ (2 * k + 1))) * 10 ^ 15 / ((((n) : ℕ) : ℚ) * ((((n) : ℕ) : ℚ) ^ 2 - 1)))⌋)
    have e : (Finset.Ico 90 4090).filter Nat.Prime = (Finset.Ico 90 (90 + 4000)).filter Nat.Prime := by norm_num
    rw [e, h]
    exact B_blk_0_f758
  have hb1 : (∑ n ∈ Finset.Ico 4090 8192, H n) = (22208101 : ℤ) := by
    rw [hH]
    rw [← Finset.sum_filter]
    have h := bridge_sum_B_f758 4090 4102 (by norm_num) (by norm_num) (fun n => ⌊(((Nat.log 2 n : ℚ) * (6931471805599453 / 10 ^ 16) + ∑ k ∈ Finset.range 5, (2 : ℚ) * (1 / (2 * (k : ℚ) + 1)) * ((((((n) : ℕ) : ℚ) - (2 : ℚ) ^ Nat.log 2 n) / ((((n) : ℕ) : ℚ) + (2 : ℚ) ^ Nat.log 2 n)) ^ (2 * k + 1))) * 10 ^ 15 / ((((n) : ℕ) : ℚ) * ((((n) : ℕ) : ℚ) ^ 2 - 1)))⌋)
    have e : (Finset.Ico 4090 8192).filter Nat.Prime = (Finset.Ico 4090 (4090 + 4102)).filter Nat.Prime := by norm_num
    rw [e, h]
    exact B_blk_1_f758
  rw [hsmall, hb0, hb1]
  norm_num
private lemma A0_eq_prime_decomp_f758 : LeanLab.RieselVaughan1983.Lemma2.A0 = (∑' p : ℕ, (if p.Prime then Real.log p / ((p : ℝ) ^ 2 - 1) else 0)) + (∑' p : ℕ, (if p.Prime then Real.log p / ((p : ℝ) * ((p : ℝ) ^ 2 - 1)) else 0)) := by
  have hb := summable_Bterm_f758
  have ha := LeanLab.RieselVaughan1983.Lemma2.A0_hasSum
  have hkey : ∀ p : ℕ, p.Prime → Real.log (p : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) - Real.log (p : ℝ) / ((p : ℝ) * ((p : ℝ) ^ 2 - 1)) = Real.log (p : ℝ) / ((p : ℝ) ^ 2 - 1) := by
    intro p hp
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
    have hp0 : (p : ℝ) ≠ 0 := by linarith
    have hp1 : (p : ℝ) - 1 ≠ 0 := by linarith
    have hp1' : (p : ℝ) + 1 ≠ 0 := by linarith
    have hp2' : (p : ℝ) ^ 2 - 1 ≠ 0 := by nlinarith
    field_simp [hp0, hp1, hp1']
    ring
  have hs : Summable (fun p : ℕ => if p.Prime then Real.log p / ((p : ℝ) ^ 2 - 1) else 0) := by
    have hdiff := (LeanLab.RieselVaughan1983.Lemma2.a0Term_summable).sub hb
    refine hdiff.congr (fun p => ?_)
    by_cases hp : p.Prime
    · unfold LeanLab.RieselVaughan1983.Lemma2.a0Term
      simp only [hp, if_true]
      exact hkey p hp
    · unfold LeanLab.RieselVaughan1983.Lemma2.a0Term
      simp [hp]
  have hterm : ∀ p : ℕ, LeanLab.RieselVaughan1983.Lemma2.a0Term p = (if p.Prime then Real.log p / ((p : ℝ) ^ 2 - 1) else 0) + (if p.Prime then Real.log p / ((p : ℝ) * ((p : ℝ) ^ 2 - 1)) else 0) := by
    intro p
    by_cases hp : p.Prime
    · unfold LeanLab.RieselVaughan1983.Lemma2.a0Term
      simp only [hp, if_true]
      have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
      have hp0 : (p : ℝ) ≠ 0 := by linarith
      have hp1 : (p : ℝ) - 1 ≠ 0 := by linarith
      have hp1' : (p : ℝ) + 1 ≠ 0 := by linarith
      have h1 : (p : ℝ) ^ 2 - 1 ≠ 0 := by nlinarith
      have h2 : (p : ℝ) * ((p : ℝ) ^ 2 - 1) ≠ 0 := by positivity
      field_simp [hp0, hp1, hp1']
      ring
    · simp [hp, LeanLab.RieselVaughan1983.Lemma2.a0Term]
  rw [← ha.tsum_eq]
  simp only [hterm]
  rw [hs.tsum_add hb]
private lemma alt_sum_lower_f758 : (-51874089872099463 / 512000000000000000 : ℝ) ≤ ∑' n : ℕ, (-1 : ℝ) ^ n * (Real.log ((n : ℝ) + 1) / ((n : ℝ) + 1) ^ 2) := by
  set b : ℕ → ℝ := fun n : ℕ => Real.log ((n : ℝ) + 1) / ((n : ℝ) + 1) ^ 2 with hb
  have hsum : Summable b := by rw [hb]; exact summable_b_lin_f758
  have hsum_alt : Summable (fun n : ℕ => (-1 : ℝ) ^ n * b n) := hsum.alternating
  have hcsum : Summable (fun n : ℕ => b (8 + n)) := by have h := (summable_nat_add_iff (f := b) 8).mpr hsum; exact h.congr (fun n => by rw [add_comm])
  set c : ℕ → ℝ := fun n => b (8 + n) with hc
  have heid := euler_identity_f758 c hcsum 9
  have hder : ∀ j ≤ 10, ∀ x > 8, 0 ≤ (-1 : ℝ) ^ j * iteratedDeriv j (fun y : ℝ => Real.log y / y ^ 2) x := by
    intro j hj x hx
    rw [iteratedDeriv_log_div_sq_f758 j (by linarith)]
    have hp : (-1 : ℝ) ^ j * (-1 : ℝ) ^ j = 1 := by rw [← mul_pow]; norm_num
    have hsign2 : (-1 : ℝ) ^ j * ((-1 : ℝ) ^ j * ((j + 1).factorial : ℝ) * (Real.log x - ((harmonic (j + 1) : ℚ) : ℝ) + 1) / x ^ (j + 2)) = ((j + 1).factorial : ℝ) * (Real.log x - ((harmonic (j + 1) : ℚ) : ℝ) + 1) / x ^ (j + 2) := by
      calc (-1 : ℝ) ^ j * ((-1 : ℝ) ^ j * ((j + 1).factorial : ℝ) *
            (Real.log x - ((harmonic (j + 1) : ℚ) : ℝ) + 1) / x ^ (j + 2))
          = ((-1 : ℝ) ^ j * (-1 : ℝ) ^ j) * ((j + 1).factorial : ℝ) *
              (Real.log x - ((harmonic (j + 1) : ℚ) : ℝ) + 1) / x ^ (j + 2) := by ring
        _ = ((j + 1).factorial : ℝ) *
              (Real.log x - ((harmonic (j + 1) : ℚ) : ℝ) + 1) / x ^ (j + 2) := by
            rw [hp, one_mul]
    rw [hsign2]
    apply div_nonneg
    · apply mul_nonneg (Nat.cast_nonneg _)
      have hlogx : Real.log 8 ≤ Real.log x := Real.log_le_log (by norm_num) (by linarith)
      have hlog8 : Real.log 8 = 3 * Real.log 2 := by rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]; norm_num
      have hharm_mono : ∀ a c : ℕ, a ≤ c → harmonic a ≤ harmonic c := by
        intro a c hac
        unfold harmonic
        apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.mpr hac)
        intro i hi hni
        have h0 : (0 : ℚ) ≤ ((i + 1 : ℕ) : ℚ) := by positivity
        exact inv_nonneg.mpr h0
      have hH : ((harmonic (j + 1) : ℚ) : ℝ) ≤ (304 / 100 : ℝ) := by
        have hm : harmonic (j + 1) ≤ harmonic 11 := hharm_mono (j + 1) 11 (by omega)
        have h11 : (harmonic 11 : ℚ) < (304 / 100 : ℚ) := by norm_num [harmonic, Finset.sum_range_succ]
        have hmr : ((harmonic (j + 1) : ℚ) : ℝ) ≤ ((harmonic 11 : ℚ) : ℝ) := by exact_mod_cast hm
        have h11r : ((harmonic 11 : ℚ) : ℝ) < (304 / 100 : ℝ) := by
          have h11q : ((harmonic 11 : ℚ) : ℝ) < ((304 / 100 : ℚ) : ℝ) := by exact_mod_cast h11
          have h11eq : ((304 / 100 : ℚ) : ℝ) = (304 / 100 : ℝ) := by norm_num
          simpa [h11eq] using h11q
        linarith
      have hl2 := log_two_bounds16_f758.1
      linarith
    · positivity
  have hdiff : ∀ j ≤ 10, ∀ x > 8, DifferentiableAt ℝ (iteratedDeriv j (fun y : ℝ => Real.log y / y ^ 2)) x := by intro j hj x hx; exact differentiableAt_iteratedDeriv_log_div_sq_f758 j (by linarith)
  have hfd := fd_sign_antitone_f758 9 10 (by omega) (fun y : ℝ => Real.log y / y ^ 2) 8 hder hdiff
  set g : ℕ → ℝ := fun n : ℕ => ∑ j ∈ Finset.range 10,
      (-1 : ℝ) ^ j * ((9 : ℕ).choose j : ℝ) *
        (Real.log ((n : ℝ) + 9 + j) / ((n : ℝ) + 9 + j) ^ 2) with hg
  have hg_nonneg : ∀ n : ℕ, 0 ≤ g n := by intro n; have := hfd.1 ((n : ℝ) + 9) (by linarith [Nat.cast_nonneg (α := ℝ) n]); simpa [hg, add_assoc] using this
  have hg_anti : Antitone g := by
    intro a c hac
    have ha : (8 : ℝ) < (a : ℝ) + 9 := by linarith [Nat.cast_nonneg (α := ℝ) a]
    have hc : (8 : ℝ) < (c : ℝ) + 9 := by linarith [Nat.cast_nonneg (α := ℝ) c]
    have hle : (a : ℝ) + 9 ≤ (c : ℝ) + 9 := by exact_mod_cast (by omega : a + 9 ≤ c + 9)
    have := hfd.2 ha hc hle
    simpa [hg, add_assoc] using this
  have hgb : ∀ (n j : ℕ), (Real.log ((n : ℝ) + 9 + j) / ((n : ℝ) + 9 + j) ^ 2) = b ((n + 8) + j) := by intro n j; simp only [b]; congr 2 <;> push_cast <;> ring
  have hg_summ : Summable g := by
    have hD := summable_D_f758 b hsum 9
    have hshift := (summable_nat_add_iff (f := fun n : ℕ =>
      ∑ j ∈ Finset.range 10, (-1 : ℝ) ^ j * ((9 : ℕ).choose j : ℝ) * b (n + j)) 8).mpr hD
    refine hshift.congr (fun n => ?_)
    simp only [hg]
    apply Finset.sum_congr rfl
    intro j _
    rw [hgb n j]
  have hTbound := alt_bound_f758 g hg_anti hg_summ
  have hg0 : g 0 ≤ (1107170183 / 1000000000000000 : ℝ) := by
    have hg0eq : g 0 = ∑ j ∈ Finset.range 10, (-1 : ℝ) ^ j * ((9 : ℕ).choose j : ℝ) * (Real.log (((8 + j : ℕ) : ℝ) + 1) / (((8 + j : ℕ) : ℝ) + 1) ^ 2) := by
      simp only [hg, Nat.cast_zero, zero_add]
      apply Finset.sum_congr rfl
      intro j _
      apply congrArg (fun x : ℝ => (-1 : ℝ) ^ j * ((9 : ℕ).choose j : ℝ) * x)
      have harg : (9 : ℝ) + (j : ℝ) = (((8 + j : ℕ) : ℝ) + 1) := by push_cast; ring
      rw [harg]
    rw [hg0eq]
    exact D9_upper_f758
  have hTlow : -(1107170183 / 1000000000000000 : ℝ) ≤ ∑' n : ℕ, (-1 : ℝ) ^ n * g n := by have h1 := (abs_le.mp hTbound).1; linarith
  have hRemEq : (∑' n : ℕ, (-1 : ℝ) ^ n * ∑ j ∈ Finset.range 10, (-1 : ℝ) ^ j * ((9 : ℕ).choose j : ℝ) * c (n + j)) = ∑' n : ℕ, (-1 : ℝ) ^ n * g n := by apply tsum_congr; intro n; congr 1; simp only [hg]; apply Finset.sum_congr rfl; intro j _; congr 1; simp only [c, b]; congr 2 <;> push_cast <;> ring
  have hLsum : (∑ k ∈ Finset.range 9, (1 / (2 : ℝ) ^ (k + 1)) * (match k with | 0 => (27126229349829 / 1000000000000000 : ℝ) | 1 => (4100378419861 / 1000000000000000 : ℝ) | 2 => (891843794011 / 1000000000000000 : ℝ) | 3 => (244329293177 / 1000000000000000 : ℝ) | 4 => (15750774233 / 200000000000000 : ℝ) | 5 => (1792087647 / 62500000000000 : ℝ) | 6 => (5740570457 / 500000000000000 : ℝ) | 7 => (4962155359 / 1000000000000000 : ℝ) | 8 => (1141711461 / 500000000000000 : ℝ) | _ => 0)) = 29435965909967 / 2000000000000000 := by norm_num [Finset.sum_range_succ]
  have hsumlow : (∑ k ∈ Finset.range 9, (1 / (2 : ℝ) ^ (k + 1)) * (match k with | 0 => (27126229349829 / 1000000000000000 : ℝ) | 1 => (4100378419861 / 1000000000000000 : ℝ) | 2 => (891843794011 / 1000000000000000 : ℝ) | 3 => (244329293177 / 1000000000000000 : ℝ) | 4 => (15750774233 / 200000000000000 : ℝ) | 5 => (1792087647 / 62500000000000 : ℝ) | 6 => (5740570457 / 500000000000000 : ℝ) | 7 => (4962155359 / 1000000000000000 : ℝ) | 8 => (1141711461 / 500000000000000 : ℝ) | _ => 0)) ≤ ∑ k ∈ Finset.range 9, (1 / (2 : ℝ) ^ (k + 1)) * (∑ j ∈ Finset.range (k + 1), (-1 : ℝ) ^ j * ((k : ℕ).choose j : ℝ) * c (0 + j)) := by
    refine Finset.sum_le_sum (fun k hk => ?_)
    have hklt : k < 9 := Finset.mem_range.mp hk
    interval_cases k
    · have h := D0_lower_f758
      simpa [c, b, add_assoc] using mul_le_mul_of_nonneg_left h
        (by norm_num : (0 : ℝ) ≤ 1 / (2 : ℝ) ^ (0 + 1))
    · simpa [c, b] using mul_le_mul_of_nonneg_left D1_lower_f758
        (by norm_num : (0 : ℝ) ≤ 1 / (2 : ℝ) ^ (1 + 1))
    · simpa [c, b] using mul_le_mul_of_nonneg_left D2_lower_f758
        (by norm_num : (0 : ℝ) ≤ 1 / (2 : ℝ) ^ (2 + 1))
    · simpa [c, b] using mul_le_mul_of_nonneg_left D3_lower_f758
        (by norm_num : (0 : ℝ) ≤ 1 / (2 : ℝ) ^ (3 + 1))
    · simpa [c, b] using mul_le_mul_of_nonneg_left D4_lower_f758
        (by norm_num : (0 : ℝ) ≤ 1 / (2 : ℝ) ^ (4 + 1))
    · simpa [c, b] using mul_le_mul_of_nonneg_left D5_lower_f758
        (by norm_num : (0 : ℝ) ≤ 1 / (2 : ℝ) ^ (5 + 1))
    · simpa [c, b] using mul_le_mul_of_nonneg_left D6_lower_f758
        (by norm_num : (0 : ℝ) ≤ 1 / (2 : ℝ) ^ (6 + 1))
    · simpa [c, b] using mul_le_mul_of_nonneg_left D7_lower_f758
        (by norm_num : (0 : ℝ) ≤ 1 / (2 : ℝ) ^ (7 + 1))
    · simpa [c, b] using mul_le_mul_of_nonneg_left D8_lower_f758
        (by norm_num : (0 : ℝ) ≤ 1 / (2 : ℝ) ^ (8 + 1))
  have htail : (∑' n : ℕ, (-1 : ℝ) ^ n * c n) = (∑' n : ℕ, (-1 : ℝ) ^ n * b n) - ∑ i ∈ Finset.range 8, (-1 : ℝ) ^ i * b i := by
    have hsh : (∑' n : ℕ, (-1 : ℝ) ^ n * c n) = ∑' n : ℕ, (-1 : ℝ) ^ (n + 8) * b (n + 8) := by
      apply tsum_congr
      intro n
      simp only [c]
      rw [show 8 + n = n + 8 by omega]
      have hp : (-1 : ℝ) ^ (n + 8) = (-1 : ℝ) ^ n := by rw [pow_add]; norm_num
      rw [hp]
    rw [hsh]
    have hsplit := hsum_alt.sum_add_tsum_nat_add 8
    linarith
  have hEuler_low : (7535606165781369 / 512000000000000000 : ℝ) ≤ ∑' n : ℕ, (-1 : ℝ) ^ n * c n := by
    rw [heid, hRemEq]
    have hTmul : (1 / (2 : ℝ) ^ 9) * (-(1107170183 / 1000000000000000 : ℝ)) ≤ (1 / (2 : ℝ) ^ 9) * (∑' n : ℕ, (-1 : ℝ) ^ n * g n) :=
      mul_le_mul_of_nonneg_left hTlow (by norm_num)
    have hcalc : (7535606165781369 / 512000000000000000 : ℝ) = (∑ k ∈ Finset.range 9, (1 / (2 : ℝ) ^ (k + 1)) * (match k with | 0 => (27126229349829 / 1000000000000000 : ℝ) | 1 => (4100378419861 / 1000000000000000 : ℝ) | 2 => (891843794011 / 1000000000000000 : ℝ) | 3 => (244329293177 / 1000000000000000 : ℝ) | 4 => (15750774233 / 200000000000000 : ℝ) | 5 => (1792087647 / 62500000000000 : ℝ) | 6 => (5740570457 / 500000000000000 : ℝ) | 7 => (4962155359 / 1000000000000000 : ℝ) | 8 => (1141711461 / 500000000000000 : ℝ) | _ => 0)) + (1 / (2 : ℝ) ^ 9) * (-(1107170183 / 1000000000000000 : ℝ)) := by rw [hLsum]; norm_num
    rw [hcalc]
    exact add_le_add hsumlow hTmul
  have hS0 := S0_lower_f758
  have hS0' : (-58017281286993 / 500000000000000 : ℝ) ≤ ∑ i ∈ Finset.range 8, (-1 : ℝ) ^ i * b i := by simpa [b] using S0_lower_f758
  have hfin : (-51874089872099463 / 512000000000000000 : ℝ) ≤ (∑ i ∈ Finset.range 8, (-1 : ℝ) ^ i * b i) + (7535606165781369 / 512000000000000000 : ℝ) := by linarith
  have hAeq : (∑' n : ℕ, (-1 : ℝ) ^ n * b n) = (∑ i ∈ Finset.range 8, (-1 : ℝ) ^ i * b i) + (∑' n : ℕ, (-1 : ℝ) ^ n * c n) := by linarith [htail]
  rw [hAeq]
  linarith
private lemma S_sum_lower_f758 : (569960988 / 10 ^ 9 : ℝ) ≤ ∑' p : ℕ, (if p.Prime then Real.log p / ((p : ℝ) ^ 2 - 1) else 0) := by
  rw [prime_sum_eq_neg_deriv_re_f758, S_complex_eq_f758]
  rw [Complex.add_re, Complex.mul_re]
  simp only [Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  rw [eta_logmul_realsum_f758]
  rw [← Complex.ofReal_tsum]
  simp only [Complex.ofReal_re]
  set Ab : ℝ := ∑' n : ℕ, (-1 : ℝ) ^ n *
    (Real.log ((n : ℝ) + 1) / ((n : ℝ) + 1) ^ 2) with hAb
  have hAlow : (-51874089872099463 / 512000000000000000 : ℝ) ≤ Ab := alt_sum_lower_f758
  have hAn : Ab ≤ 0 := alt_b_nonpos_f758
  have hlog2 := log_two_bounds16_f758.1
  have hc := pi_sq_recip_bound_f758
  have hc0 : 0 ≤ (12 : ℝ) / Real.pi ^ 2 := by positivity
  have hcup0 : (0 : ℝ) ≤ 1215854203709 / 10 ^ 12 := by norm_num
  have hAlowneg : (-51874089872099463 / 512000000000000000 : ℝ) < 0 := by norm_num
  have t1 : 0 ≤ (12 : ℝ) / Real.pi ^ 2 * (Ab - (-51874089872099463 / 512000000000000000 : ℝ)) :=
    mul_nonneg hc0 (by linarith)
  have t2 : 0 ≤ (1215854203709 / 10 ^ 12 - 12 / Real.pi ^ 2) * (-(-51874089872099463 / 512000000000000000 : ℝ)) :=
    mul_nonneg (by linarith) (by norm_num)
  have hdiff : (12 : ℝ) / Real.pi ^ 2 * Ab - (1215854203709 / 10 ^ 12) * (-51874089872099463 / 512000000000000000 : ℝ) = (12 : ℝ) / Real.pi ^ 2 * (Ab - (-51874089872099463 / 512000000000000000 : ℝ)) + (1215854203709 / 10 ^ 12 - 12 / Real.pi ^ 2) * (-(-51874089872099463 / 512000000000000000 : ℝ)) := by ring
  have hprod : (12 : ℝ) / Real.pi ^ 2 * Ab ≥ (1215854203709 / 10 ^ 12) * (-51874089872099463 / 512000000000000000 : ℝ) := by linarith [t1, t2, hdiff]
  have hnum : (569960988 / 10 ^ 9 : ℝ) ≤ ((6931471805599453 / 10 ^ 16 : ℚ) : ℝ) + (1215854203709 / 10 ^ 12) * (-51874089872099463 / 512000000000000000 : ℝ) := by norm_num
  linarith
private lemma B_lower_f758 : (185405609 / 10 ^ 9 : ℝ) ≤ ∑' p : ℕ, (if p.Prime then Real.log p / ((p : ℝ) * ((p : ℝ) ^ 2 - 1)) else 0) := by
  set bterm : ℕ → ℝ := fun p => if p.Prime then
    Real.log p / ((p : ℝ) * ((p : ℝ) ^ 2 - 1)) else 0 with hbterm
  have hsumm : Summable bterm := by rw [hbterm]; exact summable_Bterm_f758
  set F : ℕ → ℤ := fun n => ⌊(((Nat.log 2 n : ℚ) * (6931471805599453 / 10 ^ 16) + ∑ k ∈ Finset.range 5, (2 : ℚ) * (1 / (2 * (k : ℚ) + 1)) * ((((n : ℚ) - (2 : ℚ) ^ Nat.log 2 n) / ((n : ℚ) + (2 : ℚ) ^ Nat.log 2 n)) ^ (2 * k + 1))) * 10 ^ 15 / ((n : ℚ) * ((n : ℚ) ^ 2 - 1)))⌋ with hF
  have hFsum : (∑ n ∈ (Finset.Ico 2 8192).filter Nat.Prime, F n) = (185405609727668 : ℤ) := by simpa [hF] using B_sum_all_f758
  have hstep : ∀ n ∈ (Finset.Ico 2 8192).filter Nat.Prime, ((F n : ℝ) / 10 ^ 15) ≤ bterm n := by
    intro n hnmem
    have hp : Nat.Prime n := (Finset.mem_filter.mp hnmem).2
    have hn2 : 2 ≤ n := (Finset.mem_Ico.mp (Finset.mem_filter.mp hnmem).1).1
    have hq : (((Nat.log 2 n : ℚ) * (6931471805599453 / 10 ^ 16) + ∑ k ∈ Finset.range 5, (2 : ℚ) * (1 / (2 * (k : ℚ) + 1)) * ((((n : ℚ) - (2 : ℚ) ^ Nat.log 2 n) / ((n : ℚ) + (2 : ℚ) ^ Nat.log 2 n)) ^ (2 * k + 1))) : ℚ) ≤ Real.log n :=
      (log_tightQ_f758 n 5 (by omega)).1
    have hfl := B_floor_lower_f758 n 5 hn2 _ hq
    simpa [hF, bterm, hp] using hfl
  have hfloor_sum : ((∑ n ∈ (Finset.Ico 2 8192).filter Nat.Prime, (F n : ℝ)) / 10 ^ 15) ≤ ∑ n ∈ (Finset.Ico 2 8192).filter Nat.Prime, bterm n := by rw [Finset.sum_div]; exact Finset.sum_le_sum (fun n hn => hstep n hn)
  have hpartial : (∑ n ∈ (Finset.Ico 2 8192).filter Nat.Prime, bterm n) ≤ ∑' n : ℕ, bterm n := by
    refine hsumm.sum_le_tsum _ ?_
    intro n hn
    by_cases hp : n.Prime
    · rw [hbterm]; simp only [hp, if_true]
      have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hp.two_le
      have hden : (0 : ℝ) < (n : ℝ) * ((n : ℝ) ^ 2 - 1) := by nlinarith
      exact div_nonneg (Real.log_nonneg (by linarith)) hden.le
    · rw [hbterm]; simp only [hp, if_false]
      exact le_rfl
  have hFre : (∑ n ∈ (Finset.Ico 2 8192).filter Nat.Prime, (F n : ℝ)) = (185405609727668 : ℤ) := by have h := congrArg (fun z : ℤ => (z : ℝ)) hFsum; simpa using h
  have hfloor_int : (((185405609727668 : ℤ) : ℝ) / 10 ^ 15) ≤ ∑ n ∈ (Finset.Ico 2 8192).filter Nat.Prime, bterm n := by rw [← hFre]; exact hfloor_sum
  have hnum : (185405609 / 10 ^ 9 : ℝ) ≤ ((185405609727668 : ℤ) : ℝ) / 10 ^ 15 := by norm_num
  change (185405609 / 10 ^ 9 : ℝ) ≤ ∑' n : ℕ, bterm n
  calc (185405609 / 10 ^ 9 : ℝ)
      ≤ ((185405609727668 : ℤ) : ℝ) / 10 ^ 15 := hnum
    _ ≤ ∑ n ∈ (Finset.Ico 2 8192).filter Nat.Prime, bterm n := hfloor_int
    _ ≤ ∑' n : ℕ, bterm n := hpartial
private lemma A0_lower_f758 : (755366597 / 10 ^ 9 : ℝ) ≤ LeanLab.RieselVaughan1983.Lemma2.A0 := by rw [A0_eq_prime_decomp_f758]; have hS := S_sum_lower_f758; have hB := B_lower_f758; linarith
private lemma a3_lower_214_f758 : (6023476 / 1000000 : ℝ) < A3 := by
  have hlin : A3 = 4 * eulerMascheroniConstant + Real.log 2 + 4 * LeanLab.RieselVaughan1983.Lemma2.A0 := by unfold A3 A1; ring
  rw [hlin]
  have hγ := gamma_lower_f758
  have hl := log_two_bounds16_f758.1
  have hA := A0_lower_f758
  linarith


/-- LEAF: page 47 equation 2.20, the lower bracket 8463433/1000000 ≤ A6 at lambda = 3/2.
Only the lower side is used. Strictly easier than the target: a numeric inequality
about the constant A6(3/2). -/
theorem leaf_A6_lower : (8463433 / 1000000 : ℝ) ≤ A6 (3 / 2) := by
  have h2 : log 2 < 0.6931471808 := Real.log_two_lt_d9
  have h3 : log 3 < 1.0986122888 := Real.log_three_lt_d9
  have hsplit : log (3 / 2 : ℝ) = log 3 - log 2 := by
    rw [log_div (by norm_num) (by norm_num)]
  unfold A6
  rw [hsplit]
  norm_num at h2 h3 ⊢
  linarith [a3_lower_214_f758]

private theorem bracket_A7_lower_of_sharp_8553
    (hA3 : A3 ≤ 602347635 / 10 ^ 8) (hA4 : 11140732 / 10 ^ 7 ≤ A4) :
    -(9260623 / 1000000 : ℝ) ≤ A7 (3 / 2) := by
  unfold A7 A7one
  have hsplit : log (3 / 2 : ℝ) = log 3 - log 2 := by
    rw [log_div (by norm_num) (by norm_num)]
  rw [hsplit]
  have p1 := Real.pi_gt_d20
  have l2a := Real.log_two_gt_d9
  have l2b := Real.log_two_lt_d9
  have l3a := Real.log_three_gt_d9
  have l3b := Real.log_three_lt_d9
  norm_num at p1 l2a l2b l3a l3b ⊢
  have hk : 0 ≤ 2 * log 2 + 2 * log 3 := by linarith
  have hm : A3 * (2 * log 2 + 2 * log 3) ≤
      (602347635 / 10 ^ 8) * (2 * log 2 + 2 * log 3) :=
    mul_le_mul_of_nonneg_right hA3 hk
  have hpi : (3.14159265358979323846 : ℝ) ^ 2 ≤ π ^ 2 := by
    have : (0 : ℝ) ≤ 3.14159265358979323846 := by norm_num
    nlinarith
  nlinarith [mul_pos (by linarith : (0 : ℝ) < log 3 - log 2)
    (by linarith : (0 : ℝ) < log 3 - log 2)]

/-- LEAF: page 47 equation 2.21, the lower bracket -(9260623/1000000) ≤ A7 at lambda = 3/2.
Only the lower side is used. Strictly easier than the target: a numeric inequality
about the constant A7(3/2). -/
theorem leaf_A7_lower : -(9260623 / 1000000 : ℝ) ≤ A7 (3 / 2) := by
  exact LeanLab.RieselVaughan1983.DecompF6381AuxK7q2.leaf_A7_lower_k7q2

private lemma rpow_inv_le_of_le_pow_8553 {x c : ℝ} {n : ℕ}
    (hn : n ≠ 0) (hx : 0 ≤ x) (hc : 0 ≤ c) (h : x ≤ c ^ n) :
    x ^ ((n : ℝ)⁻¹) ≤ c := by
  calc x ^ ((n : ℝ)⁻¹) ≤ (c ^ n) ^ ((n : ℝ)⁻¹) :=
        Real.rpow_le_rpow hx h (by positivity)
    _ = c := Real.pow_rpow_inv_natCast hc hn

private lemma three_halves_rpow_half_le_8553 :
    (3 / 2 : ℝ) ^ (1 / 2 : ℝ) ≤ 122474488 / 10 ^ 8 := by
  have h := rpow_inv_le_of_le_pow_8553
    (x := (3 / 2 : ℝ)) (c := 122474488 / 10 ^ 8) (n := 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have e : ((2 : ℕ) : ℝ)⁻¹ = (1 / 2 : ℝ) := by norm_num
  rwa [e] at h

private lemma three_halves_rpow_sixth_le_8553 :
    (3 / 2 : ℝ) ^ (1 / 6 : ℝ) ≤ 1069913194 / 10 ^ 9 := by
  have h := rpow_inv_le_of_le_pow_8553
    (x := (3 / 2 : ℝ)) (c := 1069913194 / 10 ^ 9) (n := 6)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have e : ((6 : ℕ) : ℝ)⁻¹ = (1 / 6 : ℝ) := by norm_num
  rwa [e] at h

private theorem bracket_A8_upper_of_sharp_8553
    (hC : Ctw ≤ 132032364 / 10 ^ 8)
    (hH : H (-(1 / 3 : ℝ)) ≤ 25101274 / 10 ^ 5) :
    A8 (3 / 2) ≤ (9310077 / 1000 : ℝ) := by
  unfold A8 A5
  have hs := three_halves_rpow_sixth_le_8553
  have hs0 : 0 ≤ (3 / 2 : ℝ) ^ (1 / 6 : ℝ) := by positivity
  have hC0 := Ctw_pos
  have hH1 := one_le_H
  have h1 : Ctw * H (-(1 / 3 : ℝ)) ≤
      (132032364 / 10 ^ 8) * (25101274 / 10 ^ 5) :=
    mul_le_mul hC hH (by linarith) (by norm_num)
  have h2 : Ctw * H (-(1 / 3 : ℝ)) * (3 / 2 : ℝ) ^ (1 / 6 : ℝ) ≤
      (132032364 / 10 ^ 8) * (25101274 / 10 ^ 5) * (1069913194 / 10 ^ 9) :=
    mul_le_mul h1 hs hs0 (by norm_num)
  nlinarith

/-- LEAF: page 47 equation 2.22, the upper bracket A8(3/2) ≤ 9310077/1000.
Only the upper side is used. Strictly easier than the target: a numeric inequality
about the constant A8(3/2). -/
theorem leaf_A8_upper : A8 (3 / 2) ≤ (9310077 / 1000 : ℝ) :=
  bracket_A8_upper_of_sharp_8553
    LeanLab.RieselVaughan1983.S106SplitDecomp93.Ctw_upper_sharp_le
    LeanLab.RieselVaughan1983.S106SplitDecomp93.H_neg_third_upper_sharp_le

private theorem bracket_A9_upper_of_sharp_8553
    (h : A3 ≤ 602347635 / 10 ^ 8) :
    A9 (3 / 2) ≤ (2950889 / 100000 : ℝ) := by
  unfold A9
  have hs := three_halves_rpow_half_le_8553
  have hs0 : 0 ≤ (3 / 2 : ℝ) ^ (1 / 2 : ℝ) := by positivity
  by_cases hA : 0 ≤ A3
  · have h1 : A3 * (3 / 2 : ℝ) ^ (1 / 2 : ℝ) ≤
        (602347635 / 10 ^ 8) * (122474488 / 10 ^ 8) :=
      mul_le_mul h hs hs0 (by norm_num)
    nlinarith
  · have h1 : A3 * (3 / 2 : ℝ) ^ (1 / 2 : ℝ) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (le_of_lt (not_le.mp hA)) hs0
    nlinarith

/-- LEAF: page 47 equation 2.22, the upper bracket A9(3/2) ≤ 2950889/100000.
Only the upper side is used. Strictly easier than the target: a numeric inequality
about the constant A9(3/2). -/
theorem leaf_A9_upper : A9 (3 / 2) ≤ (2950889 / 100000 : ℝ) := by
  have hA3u := A3_upper_unfolded_v9n4c
  have hA3 : A3 ≤ (602347680 / 10 ^ 8 : ℝ) := by
    have hlin : A3 = 4 * eulerMascheroniConstant + Real.log 2 +
        4 * LeanLab.RieselVaughan1983.Lemma2.A0 := by unfold A3 A1; ring
    have hA0 : LeanLab.RieselVaughan1983.Lemma2.A0 =
        ∑' p : ℕ, (if p.Prime then Real.log p / ((p : ℝ) * ((p : ℝ) - 1)) else 0) := rfl
    rw [hlin, hA0]
    exact hA3u
  unfold A9
  have h1 : A3 * (3 / 2 : ℝ) ^ (1 / 2 : ℝ) ≤ (602347680 / 10 ^ 8) * (122474488 / 10 ^ 8) :=
    mul_le_mul hA3 three_halves_rpow_half_le_8553 (by positivity) (by norm_num)
  have h2 : 4 * A3 * (3 / 2 : ℝ) ^ (1 / 2 : ℝ) ≤ 4 * ((602347680 / 10 ^ 8) * (122474488 / 10 ^ 8)) := by
    calc 4 * A3 * (3 / 2 : ℝ) ^ (1 / 2 : ℝ) = 4 * (A3 * (3 / 2 : ℝ) ^ (1 / 2 : ℝ)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h1 (by norm_num)
  have h3 : 4 * ((602347680 / 10 ^ 8) * (122474488 / 10 ^ 8)) ≤ (2950889 / 100000 : ℝ) := by norm_num
  linarith

/-- Assembly of `Decomp93.weighted_lower`, page 54, from the five leaves above.
The statement is copied character for character from `Decomp93.weighted_lower`.
No sorry in this proof. -/
theorem weighted_lower_F6381 (x : ℝ) (hx : exp 24 ≤ x) :
    lowerPolynomial x < 8 * Ctw * Lemma3.S2 (sqrt (2 / 3 * x)) := by
  have hx0 : 0 < x := lt_of_lt_of_le (exp_pos _) hx
  have hx25 : (25 : ℝ) ≤ x := by linarith [add_one_le_exp (24 : ℝ)]
  have hl : 0 ≤ log x := log_nonneg (by linarith)
  have h := (abs_lt.mp (lemma4_instance x hx)).1
  have h6x := mul_le_mul_of_nonneg_right leaf_A6_lower hl
  have h8x := mul_le_mul_of_nonneg_right leaf_A8_upper (rpow_nonneg hx0.le (-(1 / 6 : ℝ)))
  have h9x := mul_le_mul_of_nonneg_right leaf_A9_upper (rpow_nonneg hx0.le (-(1 / 2 : ℝ)))
  have h7neg : -A7 (3 / 2) ≤ 9260623 / 1000000 := by linarith [leaf_A7_lower]
  unfold lowerPolynomial
  linarith

end
end LeanLab.RieselVaughan1983.DecompF6381

#print axioms LeanLab.RieselVaughan1983.DecompF6381.weighted_lower_F6381
