/- AI wrote this Lean code for CODEX task410.
Ordinary RH Mertens input for journal Lemma 10 p. 1227.
Goldbach is open. -/
import LeanLab.BS2022GRH.Density410
import LeanLab.BS2022GRH.RH148
import LeanLab.BS2022GRH.Mertens410
import LeanLab.BS2022GRH.Reciprocal333

namespace LeanLab.BS2022GRH.Decomp410a
open Real Finset ChenThresholdGRH Filter
noncomputable section

private lemma gamma_gt_57 : (57 / 100 : ℝ) < eulerMascheroniConstant := by
  have hseq := Real.eulerMascheroniSeq_lt_eulerMascheroniConstant 100
  have hlog : Real.log (101 : ℝ) ≤ 4617 / 1000 := by
    apply (Real.log_le_iff_le_exp (by norm_num : (0 : ℝ) < 101)).mpr
    have hsum : (101 : ℝ) ≤ ∑ i ∈ Finset.range 30, (4617 / 1000 : ℝ) ^ i / i.factorial := by
      norm_num [Finset.sum_range_succ, Nat.factorial]
    exact hsum.trans (Real.sum_le_exp_of_nonneg (by norm_num) 30)
  have hh : (5187 / 1000 : ℝ) ≤ (harmonic 100 : ℝ) := by
    norm_num [harmonic, Finset.sum_range_succ]
  have : (57 / 100 : ℝ) ≤ eulerMascheroniSeq 100 := by
    unfold Real.eulerMascheroniSeq
    have : (harmonic 100 : ℝ) - Real.log (101 : ℝ) ≥ 5187 / 1000 - 4617 / 1000 := by linarith
    norm_num at this ⊢; linarith
  linarith

private lemma one_div_le_scaled (p D : ℕ) (hp : 0 < p) (hD : 0 < D) :
    (1 : ℝ) / (p : ℝ) ≤ (((D / p + 1 : ℕ)) : ℝ) / (D : ℝ) := by
  have hmod := Nat.mod_lt D hp
  have hle : D ≤ (D / p + 1) * p := by
    calc D = p * (D / p) + D % p := (Nat.div_add_mod D p).symm
      _ ≤ p * (D / p) + p := Nat.add_le_add_left hmod.le _
      _ = (D / p + 1) * p := by ring
  have hleR : (D : ℝ) ≤ (((D / p + 1 : ℕ)) : ℝ) * (p : ℝ) := by exact_mod_cast hle
  have hpR : (0 : ℝ) < p := by exact_mod_cast hp
  have hDR : (0 : ℝ) < D := by exact_mod_cast hD
  rw [div_le_div_iff₀ hpR hDR]; nlinarith

private lemma log_lo_series (a c Lb x : ℝ) (n : ℕ) (lc : ℝ) (hc : 0 < c)
    (hca : a = c * (1 - x)) (hx : |x| < 1) (hlc : lc ≤ Real.log c)
    (hbound : Lb ≤ lc - (∑ i ∈ Finset.range n, x ^ (i+1) / ((i : ℝ) + 1)) -
      |x| ^ (n + 1) / (1 - |x|)) : Lb ≤ Real.log a := by
  have hs := Real.abs_log_sub_add_sum_range_le hx n
  have h1 : -(∑ i ∈ Finset.range n, x ^ (i+1) / ((i : ℝ) + 1)) -
      |x| ^ (n + 1) / (1 - |x|) ≤ Real.log (1 - x) := by
    have := (abs_le.mp hs).1; linarith
  have hpos1 : 0 < 1 - x := by have := (abs_lt.mp hx).2; linarith
  rw [hca, Real.log_mul hc.ne' hpos1.ne']; linarith

private lemma log_smooth_le (j k l : ℕ) (Lb : ℝ)
    (hL : Lb ≤ j*(287209/414355 - 1/10^10) + k*(109861228867/100000000000 - 1/10^10) + l*(160943791243/100000000000 - 1/10^10)) :
    Lb ≤ Real.log ((2:ℝ)^j * (3:ℝ)^k * (5:ℝ)^l) := by
  have h2lo : (287209/414355 - 1/10^10 : ℝ) ≤ Real.log 2 := by
    have := (abs_le.mp Real.log_two_near_10).1; linarith
  have h3lo : (109861228867/100000000000 - 1/10^10 : ℝ) ≤ Real.log 3 := by
    have := (abs_le.mp Real.log_three_near_10).1; linarith
  have h5lo : (160943791243/100000000000 - 1/10^10 : ℝ) ≤ Real.log 5 := by
    have := (abs_le.mp Real.log_five_near_10).1; linarith
  have hc : Real.log ((2:ℝ)^j * (3:ℝ)^k * (5:ℝ)^l) =
      j * Real.log 2 + k * Real.log 3 + l * Real.log 5 := by
    rw [Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity),
      Real.log_pow, Real.log_pow, Real.log_pow]
  rw [hc]; nlinarith


private lemma sum_range_shift (x : ℝ) (n : ℕ) :
    (∑ i ∈ Finset.range (n + 1), x ^ (i + 1) / ((i : ℝ) + 1)) =
      x + ∑ j ∈ Finset.range n, x ^ (j + 2) / ((j : ℝ) + 2) := by
  rw [Finset.sum_range_succ']
  simp only [Nat.cast_zero, zero_add, pow_one, div_one]
  rw [add_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  rw [show j + 1 + 1 = j + 2 by omega]
  push_cast
  ring

private lemma correction_abs_le_series (p : ℕ) (hp : p.Prime) :
    -(Real.log (1 - 1/(p:ℝ)) + 1/(p:ℝ)) ≤
      (∑ j ∈ Finset.range 15, (1:ℝ)/(((j:ℝ)+2) * (p:ℝ)^(j+2))) +
        1/(((p:ℝ)-1) * (p:ℝ)^16) := by
  have hp2 : (2:ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hp0 : (0:ℝ) < p := by linarith
  set x : ℝ := 1/(p:ℝ) with hxdef
  have hx0 : 0 ≤ x := by positivity
  have hxlt : |x| < 1 := by
    rw [abs_of_nonneg hx0]
    exact (div_lt_one hp0).mpr (by linarith)
  have hs := Real.abs_log_sub_add_sum_range_le hxlt 16
  have hlow := (abs_le.mp hs).1
  have hsum := sum_range_shift x 15
  have hxabs : |x| = x := abs_of_nonneg hx0
  rw [hxabs] at hlow
  have hsum' : (∑ i ∈ Finset.range (15 + 1), x ^ (i + 1) / ((i : ℝ) + 1)) =
      x + ∑ j ∈ Finset.range 15, (1:ℝ)/(((j:ℝ)+2) * (p:ℝ)^(j+2)) := by
    rw [hsum]
    congr 1
    apply Finset.sum_congr rfl
    intro j hj
    simp only [x, hxdef]
    rw [one_div_pow]
    field_simp
  have htail : x ^ (16 + 1) / (1 - x) = 1/(((p:ℝ)-1) * (p:ℝ)^16) := by
    rw [hxdef, one_div_pow, one_div]
    field_simp [hp0.ne']
  rw [hsum', htail] at hlow
  linarith



private lemma exp8_gt : (2657 : ℝ) < Real.exp 8 := by
  have h : (2.7182818283 : ℝ) ^ 8 < (Real.exp 1) ^ 8 := by
    gcongr
    exact Real.exp_one_gt_d9
  have hnum : (2657 : ℝ) < (2.7182818283 : ℝ) ^ 8 := by norm_num
  have he : Real.exp 8 = (Real.exp 1) ^ 8 := by
    rw [show (8 : ℝ) = (8 : ℕ) * 1 by norm_num, Real.exp_nat_mul]
  rw [he]
  linarith


private lemma F_mono : ∀ x y : ℝ, 64 ≤ x → x ≤ y → y ≤ 2657 →
    Real.log (Real.log x) + (1/4) + (3*Real.log x + 4)/(8*π*Real.sqrt x) ≤
    Real.log (Real.log y) + (1/4) + (3*Real.log y + 4)/(8*π*Real.sqrt y) := by
  let F : ℝ → ℝ := fun x => Real.log (Real.log x) + (1/4) + (3*Real.log x + 4)/(8*π*Real.sqrt x)
  have hderiv : ∀ x ∈ Set.Icc (64:ℝ) 2657, 0 ≤ deriv F x := by
    intro x hx
    have hx0 : 0 < x := by linarith [hx.1]
    have hlogpos : 0 < Real.log x := Real.log_pos (by linarith [hx.1])
    have hlogx_nz : Real.log x ≠ 0 := hlogpos.ne'
    have hrootpos : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx0
    have hsqrtnz : Real.sqrt x ≠ 0 := hrootpos.ne'
    have hlog_le8 : Real.log x ≤ 8 := by
      rw [Real.log_le_iff_le_exp hx0]
      exact hx.2.trans exp8_gt.le
    have hsqrt_ge8 : 8 ≤ Real.sqrt x := by
      have hs := Real.sq_sqrt hx0.le
      nlinarith [Real.sqrt_nonneg x, hx.1]
    have h1 : HasDerivAt (fun y : ℝ => Real.log (Real.log y)) (1 / (x * Real.log x)) x := by
      have h := (Real.hasDerivAt_log hx0.ne').log hlogx_nz
      simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using h
    have hnum : HasDerivAt (fun y : ℝ => 3 * Real.log y + 4) (3 / x) x := by
      have h := ((Real.hasDerivAt_log hx0.ne').const_mul 3).add_const 4
      simpa [div_eq_mul_inv] using h
    have hden : HasDerivAt (fun y : ℝ => 8 * π * Real.sqrt y) (8 * π * (1 / (2 * Real.sqrt x))) x :=
      (Real.hasDerivAt_sqrt hx0.ne').const_mul (8 * π)
    have hden_nz : 8 * π * Real.sqrt x ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) (ne_of_gt Real.pi_pos)) (ne_of_gt hrootpos)
    have hquot := hnum.div hden hden_nz
    have hFder : HasDerivAt F
        (1 / (x * Real.log x) +
          ((3 / x) * (8 * π * Real.sqrt x) -
            (3 * Real.log x + 4) * (8 * π * (1 / (2 * Real.sqrt x)))) /
            (8 * π * Real.sqrt x) ^ 2) x := by
      have h := (h1.add_const (1/4)).add hquot
      convert h using 1
    rw [hFder.deriv]
    have hs2 : (Real.sqrt x) ^ 2 = x := Real.sq_sqrt hx0.le
    have hEeq : 1 / (x * Real.log x) +
          ((3 / x) * (8 * π * Real.sqrt x) -
            (3 * Real.log x + 4) * (8 * π * (1 / (2 * Real.sqrt x)))) /
            (8 * π * Real.sqrt x) ^ 2 =
        (8 * π * Real.sqrt x + Real.log x - (3/2) * (Real.log x)^2) /
          (8 * π * (Real.sqrt x)^3 * Real.log x) := by
      set s := Real.sqrt x with hsdef
      have hxs : x = s ^ 2 := by rw [hsdef, Real.sq_sqrt hx0.le]
      have hsnz : s ≠ 0 := by rw [hsdef]; exact hrootpos.ne'
      have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
      rw [hxs]
      have hlog2 : Real.log (s ^ 2) ≠ 0 := by rw [← hxs]; exact hlogx_nz
      field_simp [hlog2, hsnz, hpi]
      ring
    rw [hEeq]
    apply div_nonneg
    · have hL2 : (Real.log x)^2 ≤ 64 := by
        nlinarith [hlogpos, hlog_le8, mul_nonneg hlogpos.le (sub_nonneg.mpr hlog_le8)]
      have hpi8 : 192 ≤ 8 * π * Real.sqrt x := by
        have h := mul_le_mul (le_of_lt Real.pi_gt_three) hsqrt_ge8 (by norm_num) (le_of_lt Real.pi_pos)
        nlinarith
      nlinarith [hL2, hpi8, hlogpos]
    · positivity
  have hcont : ContinuousOn F (Set.Icc (64:ℝ) 2657) := by
    intro x hx
    have hx0 : 0 < x := by linarith [hx.1]
    have hlogpos : 0 < Real.log x := Real.log_pos (by linarith [hx.1])
    have hlogx_nz : Real.log x ≠ 0 := hlogpos.ne'
    exact ContinuousAt.continuousWithinAt (by
      simp only [F]
      fun_prop (disch := positivity))
  have hdiff : DifferentiableOn ℝ F (interior (Set.Icc (64:ℝ) 2657)) := by
    intro x hx
    have hxI := interior_subset hx
    have hx0 : 0 < x := by linarith [hxI.1]
    have hlogpos : 0 < Real.log x := Real.log_pos (by linarith [hxI.1])
    have h1 : HasDerivAt (fun y : ℝ => Real.log (Real.log y)) (1 / (x * Real.log x)) x := by
      have h := (Real.hasDerivAt_log hx0.ne').log hlogpos.ne'
      simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using h
    have hnum : HasDerivAt (fun y : ℝ => 3 * Real.log y + 4) (3 / x) x := by
      have h := ((Real.hasDerivAt_log hx0.ne').const_mul 3).add_const 4
      simpa [div_eq_mul_inv] using h
    have hden : HasDerivAt (fun y : ℝ => 8 * π * Real.sqrt y) (8 * π * (1 / (2 * Real.sqrt x))) x :=
      (Real.hasDerivAt_sqrt hx0.ne').const_mul (8 * π)
    have hquot := hnum.div hden (by positivity)
    have hFder : HasDerivAt F
        (1 / (x * Real.log x) + ((3 / x) * (8 * π * Real.sqrt x) -
            (3 * Real.log x + 4) * (8 * π * (1 / (2 * Real.sqrt x)))) /
            (8 * π * Real.sqrt x) ^ 2) x := by
      have h := (h1.add_const (1/4)).add hquot
      convert h using 1
    exact hFder.differentiableAt.differentiableWithinAt
  have hmono := monotoneOn_of_deriv_nonneg (convex_Icc (64:ℝ) 2657) hcont hdiff (fun x hx => hderiv x (interior_subset hx))
  intro x y hx hxy hy
  exact hmono ⟨hx, hxy.trans hy⟩ ⟨hx.trans hxy, hy⟩ hxy



private lemma telescope_sum_range (k N : ℕ) (hk : 0 < k) :
    (∑ i ∈ Finset.range N, ((1:ℝ)/((i:ℝ)+k) - 1/((i:ℝ)+k+1))) =
      1/(k:ℝ) - 1/((N:ℝ)+k) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ih]
    have hN : (0:ℝ) < (N:ℝ)+k := by positivity
    have hkR : (0:ℝ) < (k:ℝ) := by exact_mod_cast hk
    push_cast
    field_simp
    ring

private lemma hasSum_telescope (k : ℕ) (hk : 0 < k) :
    HasSum (fun i : ℕ => (1:ℝ)/((i:ℝ)+k) - 1/((i:ℝ)+k+1)) (1/(k:ℝ)) := by
  rw [hasSum_iff_tendsto_nat_of_nonneg]
  · have hpart : ∀ N : ℕ, (∑ i ∈ Finset.range N, ((1:ℝ)/((i:ℝ)+k) - 1/((i:ℝ)+k+1)))
        = 1/(k:ℝ) - 1/((N:ℝ)+k) := fun N => telescope_sum_range k N hk
    have htend : Tendsto (fun N : ℕ => 1/(k:ℝ) - 1/((N:ℝ)+k)) atTop (nhds (1/(k:ℝ))) := by
      have hg : Tendsto (fun N : ℕ => ((N:ℝ)+k)) atTop atTop := by
        have h1 : Tendsto (fun N : ℕ => (((N+k:ℕ)) : ℝ)) atTop atTop :=
          tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat k)
        apply h1.congr'
        filter_upwards with N
        push_cast
        ring
      have h0 : Tendsto (fun N : ℕ => 1/((N:ℝ)+k)) atTop (nhds 0) := by
        simpa using hg.const_div_atTop (1:ℝ)
      simpa using tendsto_const_nhds.sub h0
    exact htend.congr (fun N => (hpart N).symm)
  · intro i
    have hkR : (0:ℝ) < (k:ℝ) := by exact_mod_cast hk
    have h1 : (0:ℝ) < (i:ℝ)+k := by positivity
    have h2 : (0:ℝ) < (i:ℝ)+k+1 := by positivity
    have : (1:ℝ)/((i:ℝ)+k+1) ≤ 1/((i:ℝ)+k) := by
      apply one_div_le_one_div_of_le h1 (by linarith)
    linarith

private lemma tail_le (g : ℕ → ℝ) (hg_nonneg : ∀ n : ℕ, 0 ≤ g n) (hg : ∀ n : ℕ, g n ≤ 2/(n:ℝ)^2) :
    ∑' i : ℕ, g (i + 2658) ≤ 2/2657 := by
  let h : ℕ → ℝ := fun i => 2 * (1/((i:ℝ)+2657) - 1/((i:ℝ)+2658))
  have hh_nonneg : ∀ i, 0 ≤ h i := by
    intro i
    have h1 : (0:ℝ) < (i:ℝ)+2657 := by positivity
    have : (1:ℝ)/((i:ℝ)+2658) ≤ 1/((i:ℝ)+2657) :=
      one_div_le_one_div_of_le h1 (by linarith)
    dsimp [h]; linarith
  have hh_le : ∀ i, g (i+2658) ≤ h i := by
    intro i
    have h1 := hg (i+2658)
    have hn : (((i+2658:ℕ):ℝ)) = (i:ℝ)+2658 := by push_cast; ring
    rw [hn] at h1
    have hden : (0:ℝ) < (i:ℝ)+2657 := by positivity
    have hden2 : (0:ℝ) < (i:ℝ)+2658 := by positivity
    have hsq : 2/(((i:ℝ)+2658)^2) ≤ h i := by
      dsimp [h]
      have hdiff : (1:ℝ)/(((i:ℝ)+2657)*((i:ℝ)+2658)) =
          (1:ℝ)/((i:ℝ)+2657) - 1/((i:ℝ)+2658) := by
        field_simp
        ring
      rw [← hdiff]
      have hle2 : (1:ℝ)/(((i:ℝ)+2658)^2) ≤ 1/(((i:ℝ)+2657)*((i:ℝ)+2658)) := by
        apply one_div_le_one_div_of_le (by positivity) ?_
        nlinarith [hden, hden2]
      calc 2/(((i:ℝ)+2658)^2) = 2 * (1/(((i:ℝ)+2658)^2)) := by ring
        _ ≤ 2 * (1/(((i:ℝ)+2657)*((i:ℝ)+2658))) :=
          mul_le_mul_of_nonneg_left hle2 (by norm_num)
    exact h1.trans hsq
  have hsum_h : HasSum h (2/2657) := by
    have hbase := hasSum_telescope 2657 (by norm_num)
    have := hbase.mul_left 2
    convert this using 1
    · ext i
      dsimp [h]
      push_cast
      ring
    · ring
  have hh_sum : Summable h := hsum_h.summable
  have hg_sum : Summable (fun i : ℕ => g (i+2658)) :=
    Summable.of_nonneg_of_le (fun i => hg_nonneg (i+2658)) hh_le hh_sum
  have hle := Summable.tsum_le_tsum hh_le hg_sum hh_sum
  rwa [hsum_h.tsum_eq] at hle




section
variable {S : ℕ}

private lemma sum_primesLE_le_list (N b D : ℕ) (L : List ℕ) (hLprime : ∀ p ∈ L, p.Prime)
    (hLnd : L.Nodup) (hmem : ∀ p, p.Prime → p ≤ N → p ∈ L) (hb : N ≤ b) (hD : 0 < D)
    (hSint : ((L.filter (fun p => decide (p ≤ b))).map (fun p => D / p + 1)).sum = S) :
    (∑ p ∈ Nat.primesLE N, (1 : ℝ) / p) ≤ (S : ℝ) / (D : ℝ) := by
  have hsub : Nat.primesLE N ⊆ (L.filter (fun p => p ≤ b)).toFinset := by
    intro p hp
    rw [Nat.mem_primesLE] at hp
    rw [List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
    exact ⟨hmem p hp.2 hp.1, hp.1.trans hb⟩
  have h1 : (∑ p ∈ Nat.primesLE N, (1 : ℝ) / p) ≤
      ∑ p ∈ (L.filter (fun p => decide (p ≤ b))).toFinset, (1 : ℝ) / p :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub (by intro p hp hps; positivity)
  have h2 : (∑ p ∈ (L.filter (fun p => decide (p ≤ b))).toFinset, (1 : ℝ) / p) ≤
      ∑ p ∈ (L.filter (fun p => decide (p ≤ b))).toFinset, (((D / p + 1 : ℕ)) : ℝ) / (D : ℝ) := by
    apply Finset.sum_le_sum
    intro p hp
    rw [List.mem_toFinset, List.mem_filter] at hp
    exact one_div_le_scaled p D (hLprime p hp.1).pos hD
  have h3 : (∑ p ∈ (L.filter (fun p => decide (p ≤ b))).toFinset,
        (((D / p + 1 : ℕ)) : ℝ) / (D : ℝ)) = (S : ℝ) / (D : ℝ) := by
    rw [← Finset.sum_div]
    congr 1
    rw [← Nat.cast_sum]
    rw [List.sum_toFinset _ (hLnd.filter (fun p => decide (p ≤ b)))]
    rw [hSint]
  exact h1.trans (h2.trans (le_of_eq h3))

end

private lemma cover_of (a b : ℕ) (P C : List ℕ)
    (hall : (List.range (b - a + 1)).all (fun k => decide (a + k ∈ P) || decide (a + k ∈ C)) = true)
    (hcomp : ∀ n ∈ C, ¬ n.Prime) :
    ∀ n, a ≤ n → n ≤ b → n.Prime → n ∈ P := by
  intro n h1 h2 hp
  have hk : n - a < b - a + 1 := by omega
  have hmem := (List.all_eq_true.mp hall) (n - a) (List.mem_range.mpr hk)
  simp only [Bool.or_eq_true, decide_eq_true_eq] at hmem
  have hn : a + (n - a) = n := by omega
  rw [hn] at hmem
  rcases hmem with h | h
  · exact h
  · exact absurd hp (hcomp n h)

private lemma F_lower_of (a lo LL su LB : ℝ) (ha : 0 < a) (hlo1 : 1 < lo)
    (hloglo : lo ≤ Real.log a) (hLL : LL ≤ Real.log lo) (hsu : Real.sqrt a ≤ su)
    (hLB : LB ≤ LL + 1/4 + (3*lo+4)/(8*(3141593/1000000:ℝ)*su)) :
    LB ≤ Real.log (Real.log a) + 1/4 + (3*Real.log a+4)/(8*π*Real.sqrt a) := by
  have hLL' : LL ≤ Real.log (Real.log a) :=
    hLL.trans (Real.log_le_log (by linarith) hloglo)
  have hdenpos : (0:ℝ) < 8*π*Real.sqrt a := by positivity
  have hnum_nonneg : (0:ℝ) ≤ 3*Real.log a+4 := by linarith
  have hpiup_nonneg : (0:ℝ) ≤ (3141593/1000000:ℝ) := by norm_num
  have hsu_nonneg : (0:ℝ) ≤ su := le_trans (Real.sqrt_nonneg a) hsu
  have hpi : π ≤ (3141593/1000000:ℝ) := by
    have := Real.pi_lt_d6.le; norm_num at this ⊢; linarith
  have hprod := mul_le_mul hpi hsu (Real.sqrt_nonneg a) hpiup_nonneg
  have hdenle : 8*π*Real.sqrt a ≤ 8*(3141593/1000000:ℝ)*su := by nlinarith
  have hstep1 : (3*lo+4)/(8*(3141593/1000000:ℝ)*su) ≤
      (3*Real.log a+4)/(8*(3141593/1000000:ℝ)*su) := by
    apply div_le_div_of_nonneg_right _ (by positivity); linarith
  have hstep2 : (3*Real.log a+4)/(8*(3141593/1000000:ℝ)*su) ≤
      (3*Real.log a+4)/(8*π*Real.sqrt a) :=
    div_le_div_of_nonneg_left hnum_nonneg hdenpos hdenle
  have h2 := hstep1.trans hstep2
  linarith


private lemma cover_0 : ∀ n, 2 ≤ n → n ≤ 63 → n.Prime → n ∈ ([2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61] : List ℕ) :=
  cover_of 2 63 ([2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61] : List ℕ) ([4,6,8,9,10,12,14,15,16,18,20,21,22,24,25,26,27,28,30,32,33,34,35,36,38,39,40,42,44,45,46,48,49,50,51,52,54,55,56,57,58,60,62,63] : List ℕ) (by decide +kernel) (by
    simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
    norm_num)

private lemma cover_1 : ∀ n, 64 ≤ n → n ≤ 72 → n.Prime → n ∈ ([67,71] : List ℕ) :=
  cover_of 64 72 ([67,71] : List ℕ) ([64,65,66,68,69,70,72] : List ℕ) (by decide +kernel) (by
    simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
    norm_num)

private lemma cover_2 : ∀ n, 73 ≤ n → n ≤ 88 → n.Prime → n ∈ ([73,79,83] : List ℕ) :=
  cover_of 73 88 ([73,79,83] : List ℕ) ([74,75,76,77,78,80,81,82,84,85,86,87,88] : List ℕ) (by decide +kernel) (by
    simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
    norm_num)

private lemma cover_3 : ∀ n, 89 ≤ n → n ≤ 106 → n.Prime → n ∈ ([89,97,101,103] : List ℕ) :=
  cover_of 89 106 ([89,97,101,103] : List ℕ) ([90,91,92,93,94,95,96,98,99,100,102,104,105,106] : List ℕ) (by decide +kernel) (by
    simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
    norm_num)

private lemma cover_4 : ∀ n, 107 ≤ n → n ≤ 130 → n.Prime → n ∈ ([107,109,113,127] : List ℕ) :=
  cover_of 107 130 ([107,109,113,127] : List ℕ) ([108,110,111,112,114,115,116,117,118,119,120,121,122,123,124,125,126,128,129,130] : List ℕ) (by decide +kernel) (by
    simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
    norm_num)

private lemma cover_5 : ∀ n, 131 ≤ n → n ≤ 156 → n.Prime → n ∈ ([131,137,139,149,151] : List ℕ) :=
  cover_of 131 156 ([131,137,139,149,151] : List ℕ) ([132,133,134,135,136,138,140,141,142,143,144,145,146,147,148,150,152,153,154,155,156] : List ℕ) (by decide +kernel) (by
    simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
    norm_num)

private lemma cover_6 : ∀ n, 157 ≤ n → n ≤ 190 → n.Prime → n ∈ ([157,163,167,173,179,181] : List ℕ) :=
  cover_of 157 190 ([157,163,167,173,179,181] : List ℕ) ([158,159,160,161,162,164,165,166,168,169,170,171,172,174,175,176,177,178,180,182,183,184,185,186,187,188,189,190] : List ℕ) (by decide +kernel) (by
    simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
    norm_num)

private lemma cover_7 : ∀ n, 191 ≤ n → n ≤ 228 → n.Prime → n ∈ ([191,193,197,199,211,223,227] : List ℕ) :=
  cover_of 191 228 ([191,193,197,199,211,223,227] : List ℕ) ([192,194,195,196,198,200,201,202,203,204,205,206,207,208,209,210,212,213,214,215,216,217,218,219,220,221,222,224,225,226,228] : List ℕ) (by decide +kernel) (by
    simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
    norm_num)

private lemma cover_8 : ∀ n, 229 ≤ n → n ≤ 268 → n.Prime → n ∈ ([229,233,239,241,251,257,263] : List ℕ) :=
  cover_of 229 268 ([229,233,239,241,251,257,263] : List ℕ) ([230,231,232,234,235,236,237,238,240,242,243,244,245,246,247,248,249,250,252,253,254,255,256,258,259,260,261,262,264,265,266,267,268] : List ℕ) (by decide +kernel) (by
    simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
    norm_num)

private lemma cover_9 : ∀ n, 269 ≤ n → n ≤ 312 → n.Prime → n ∈ ([269,271,277,281,283,293,307,311] : List ℕ) :=
  cover_of 269 312 ([269,271,277,281,283,293,307,311] : List ℕ) ([270,272,273,274,275,276,278,279,280,282,284,285,286,287,288,289,290,291,292,294,295,296,297,298,299,300,301,302,303,304,305,306,308,309,310,312] : List ℕ) (by decide +kernel) (by
    simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
    norm_num)

private lemma cover_10 : ∀ n, 313 ≤ n → n ≤ 366 → n.Prime → n ∈ ([313,317,331,337,347,349,353,359] : List ℕ) :=
  cover_of 313 366 ([313,317,331,337,347,349,353,359] : List ℕ) ([314,315,316,318,319,320,321,322,323,324,325,326,327,328,329,330,332,333,334,335,336,338,339,340,341,342,343,344,345,346,348,350,351,352,354,355,356,357,358,360,361,362,363,364,365,366] : List ℕ) (by decide +kernel) (by
    simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
    norm_num)

private lemma cover_11 : ∀ n, 367 ≤ n → n ≤ 430 → n.Prime → n ∈ ([367,373,379,383,389,397,401,409,419,421] : List ℕ) :=
  cover_of 367 430 ([367,373,379,383,389,397,401,409,419,421] : List ℕ) ([368,369,370,371,372,374,375,376,377,378,380,381,382,384,385,386,387,388,390,391,392,393,394,395,396,398,399,400,402,403,404,405,406,407,408,410,411,412,413,414,415,416,417,418,420,422,423,424,425,426,427,428,429,430] : List ℕ) (by decide +kernel) (by
    simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
    norm_num)

private lemma cover_12 : ∀ n, 431 ≤ n → n ≤ 490 → n.Prime → n ∈ ([431,433,439,443,449,457,461,463,467,479,487] : List ℕ) :=
  cover_of 431 490 ([431,433,439,443,449,457,461,463,467,479,487] : List ℕ) ([432,434,435,436,437,438,440,441,442,444,445,446,447,448,450,451,452,453,454,455,456,458,459,460,462,464,465,466,468,469,470,471,472,473,474,475,476,477,478,480,481,482,483,484,485,486,488,489,490] : List ℕ) (by decide +kernel) (by
    simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
    norm_num)

private lemma cover_13 : ∀ n, 491 ≤ n → n ≤ 568 → n.Prime → n ∈ ([491,499,503,509,521,523,541,547,557,563] : List ℕ) :=
  cover_of 491 568 ([491,499,503,509,521,523,541,547,557,563] : List ℕ) ([492,493,494,495,496,497,498,500,501,502,504,505,506,507,508,510,511,512,513,514,515,516,517,518,519,520,522,524,525,526,527,528,529,530,531,532,533,534,535,536,537,538,539,540,542,543,544,545,546,548,549,550,551,552,553,554,555,556,558,559,560,561,562,564,565,566,567,568] : List ℕ) (by decide +kernel) (by
    simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
    norm_num)

private lemma cover_14 : ∀ n, 569 ≤ n → n ≤ 642 → n.Prime → n ∈ ([569,571,577,587,593,599,601,607,613,617,619,631,641] : List ℕ) :=
  cover_of 569 642 ([569,571,577,587,593,599,601,607,613,617,619,631,641] : List ℕ) ([570,572,573,574,575,576,578,579,580,581,582,583,584,585,586,588,589,590,591,592,594,595,596,597,598,600,602,603,604,605,606,608,609,610,611,612,614,615,616,618,620,621,622,623,624,625,626,627,628,629,630,632,633,634,635,636,637,638,639,640,642] : List ℕ) (by decide +kernel) (by
    simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
    norm_num)

private lemma cover_15 : ∀ n, 643 ≤ n → n ≤ 718 → n.Prime → n ∈ ([643,647,653,659,661,673,677,683,691,701,709] : List ℕ) :=
  cover_of 643 718 ([643,647,653,659,661,673,677,683,691,701,709] : List ℕ) ([644,645,646,648,649,650,651,652,654,655,656,657,658,660,662,663,664,665,666,667,668,669,670,671,672,674,675,676,678,679,680,681,682,684,685,686,687,688,689,690,692,693,694,695,696,697,698,699,700,702,703,704,705,706,707,708,710,711,712,713,714,715,716,717,718] : List ℕ) (by decide +kernel) (by
    simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
    norm_num)

private lemma cover_16 : ∀ n, 719 ≤ n → n ≤ 808 → n.Prime → n ∈ ([719,727,733,739,743,751,757,761,769,773,787,797] : List ℕ) :=
  cover_of 719 808 ([719,727,733,739,743,751,757,761,769,773,787,797] : List ℕ) ([720,721,722,723,724,725,726,728,729,730,731,732,734,735,736,737,738,740,741,742,744,745,746,747,748,749,750,752,753,754,755,756,758,759,760,762,763,764,765,766,767,768,770,771,772,774,775,776,777,778,779,780,781,782,783,784,785,786,788,789,790,791,792,793,794,795,796,798,799,800,801,802,803,804,805,806,807,808] : List ℕ) (by decide +kernel) (by
    simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
    norm_num)

private lemma cover_17 : ∀ n, 809 ≤ n → n ≤ 886 → n.Prime → n ∈ ([809,811,821,823,827,829,839,853,857,859,863,877,881,883] : List ℕ) :=
  cover_of 809 886 ([809,811,821,823,827,829,839,853,857,859,863,877,881,883] : List ℕ) ([810,812,813,814,815,816,817,818,819,820,822,824,825,826,828,830,831,832,833,834,835,836,837,838,840,841,842,843,844,845,846,847,848,849,850,851,852,854,855,856,858,860,861,862,864,865,866,867,868,869,870,871,872,873,874,875,876,878,879,880,882,884,885,886] : List ℕ) (by decide +kernel) (by
    simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
    norm_num)

private lemma cover_18 : ∀ n, 887 ≤ n → n ≤ 982 → n.Prime → n ∈ ([887,907,911,919,929,937,941,947,953,967,971,977] : List ℕ) :=
  cover_of 887 982 ([887,907,911,919,929,937,941,947,953,967,971,977] : List ℕ) ([888,889,890,891,892,893,894,895,896,897,898,899,900,901,902,903,904,905,906,908,909,910,912,913,914,915,916,917,918,920,921,922,923,924,925,926,927,928,930,931,932,933,934,935,936,938,939,940,942,943,944,945,946,948,949,950,951,952,954,955,956,957,958,959,960,961,962,963,964,965,966,968,969,970,972,973,974,975,976,978,979,980,981,982] : List ℕ) (by decide +kernel) (by
    simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
    norm_num)

private lemma cover_19 : ∀ n, 983 ≤ n → n ≤ 1068 → n.Prime → n ∈ ([983,991,997,1009,1013,1019,1021,1031,1033,1039,1049,1051,1061,1063] : List ℕ) :=
  cover_of 983 1068 ([983,991,997,1009,1013,1019,1021,1031,1033,1039,1049,1051,1061,1063] : List ℕ) ([984,985,986,987,988,989,990,992,993,994,995,996,998,999,1000,1001,1002,1003,1004,1005,1006,1007,1008,1010,1011,1012,1014,1015,1016,1017,1018,1020,1022,1023,1024,1025,1026,1027,1028,1029,1030,1032,1034,1035,1036,1037,1038,1040,1041,1042,1043,1044,1045,1046,1047,1048,1050,1052,1053,1054,1055,1056,1057,1058,1059,1060,1062,1064,1065,1066,1067,1068] : List ℕ) (by decide +kernel) (by
    simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
    norm_num)

private lemma cover_20 : ∀ n, 1069 ≤ n → n ≤ 1170 → n.Prime → n ∈ ([1069,1087,1091,1093,1097,1103,1109,1117,1123,1129,1151,1153,1163] : List ℕ) :=
  cover_of 1069 1170 ([1069,1087,1091,1093,1097,1103,1109,1117,1123,1129,1151,1153,1163] : List ℕ) ([1070,1071,1072,1073,1074,1075,1076,1077,1078,1079,1080,1081,1082,1083,1084,1085,1086,1088,1089,1090,1092,1094,1095,1096,1098,1099,1100,1101,1102,1104,1105,1106,1107,1108,1110,1111,1112,1113,1114,1115,1116,1118,1119,1120,1121,1122,1124,1125,1126,1127,1128,1130,1131,1132,1133,1134,1135,1136,1137,1138,1139,1140,1141,1142,1143,1144,1145,1146,1147,1148,1149,1150,1152,1154,1155,1156,1157,1158,1159,1160,1161,1162,1164,1165,1166,1167,1168,1169,1170] : List ℕ) (by decide +kernel) (by
    simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
    norm_num)

private lemma cover_21 : ∀ n, 1171 ≤ n → n ≤ 1278 → n.Prime → n ∈ ([1171,1181,1187,1193,1201,1213,1217,1223,1229,1231,1237,1249,1259,1277] : List ℕ) :=
  cover_of 1171 1278 ([1171,1181,1187,1193,1201,1213,1217,1223,1229,1231,1237,1249,1259,1277] : List ℕ) ([1172,1173,1174,1175,1176,1177,1178,1179,1180,1182,1183,1184,1185,1186,1188,1189,1190,1191,1192,1194,1195,1196,1197,1198,1199,1200,1202,1203,1204,1205,1206,1207,1208,1209,1210,1211,1212,1214,1215,1216,1218,1219,1220,1221,1222,1224,1225,1226,1227,1228,1230,1232,1233,1234,1235,1236,1238,1239,1240,1241,1242,1243,1244,1245,1246,1247,1248,1250,1251,1252,1253,1254,1255,1256,1257,1258,1260,1261,1262,1263,1264,1265,1266,1267,1268,1269,1270,1271,1272,1273,1274,1275,1276,1278] : List ℕ) (by decide +kernel) (by
    simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
    norm_num)

private lemma cover_22 : ∀ n, 1279 ≤ n → n ≤ 1398 → n.Prime → n ∈ ([1279,1283,1289,1291,1297,1301,1303,1307,1319,1321,1327,1361,1367,1373,1381] : List ℕ) :=
  cover_of 1279 1398 ([1279,1283,1289,1291,1297,1301,1303,1307,1319,1321,1327,1361,1367,1373,1381] : List ℕ) ([1280,1281,1282,1284,1285,1286,1287,1288,1290,1292,1293,1294,1295,1296,1298,1299,1300,1302,1304,1305,1306,1308,1309,1310,1311,1312,1313,1314,1315,1316,1317,1318,1320,1322,1323,1324,1325,1326,1328,1329,1330,1331,1332,1333,1334,1335,1336,1337,1338,1339,1340,1341,1342,1343,1344,1345,1346,1347,1348,1349,1350,1351,1352,1353,1354,1355,1356,1357,1358,1359,1360,1362,1363,1364,1365,1366,1368,1369,1370,1371,1372,1374,1375,1376,1377,1378,1379,1380,1382,1383,1384,1385,1386,1387,1388,1389,1390,1391,1392,1393,1394,1395,1396,1397,1398] : List ℕ) (by decide +kernel) (by
    simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
    norm_num)

private lemma cover_23 : ∀ n, 1399 ≤ n → n ≤ 1498 → n.Prime → n ∈ ([1399,1409,1423,1427,1429,1433,1439,1447,1451,1453,1459,1471,1481,1483,1487,1489,1493] : List ℕ) :=
  cover_of 1399 1498 ([1399,1409,1423,1427,1429,1433,1439,1447,1451,1453,1459,1471,1481,1483,1487,1489,1493] : List ℕ) ([1400,1401,1402,1403,1404,1405,1406,1407,1408,1410,1411,1412,1413,1414,1415,1416,1417,1418,1419,1420,1421,1422,1424,1425,1426,1428,1430,1431,1432,1434,1435,1436,1437,1438,1440,1441,1442,1443,1444,1445,1446,1448,1449,1450,1452,1454,1455,1456,1457,1458,1460,1461,1462,1463,1464,1465,1466,1467,1468,1469,1470,1472,1473,1474,1475,1476,1477,1478,1479,1480,1482,1484,1485,1486,1488,1490,1491,1492,1494,1495,1496,1497,1498] : List ℕ) (by decide +kernel) (by
    simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
    norm_num)

private lemma cover_24 : ∀ n, 1499 ≤ n → n ≤ 1606 → n.Prime → n ∈ ([1499,1511,1523,1531,1543,1549,1553,1559,1567,1571,1579,1583,1597,1601] : List ℕ) :=
  cover_of 1499 1606 ([1499,1511,1523,1531,1543,1549,1553,1559,1567,1571,1579,1583,1597,1601] : List ℕ) ([1500,1501,1502,1503,1504,1505,1506,1507,1508,1509,1510,1512,1513,1514,1515,1516,1517,1518,1519,1520,1521,1522,1524,1525,1526,1527,1528,1529,1530,1532,1533,1534,1535,1536,1537,1538,1539,1540,1541,1542,1544,1545,1546,1547,1548,1550,1551,1552,1554,1555,1556,1557,1558,1560,1561,1562,1563,1564,1565,1566,1568,1569,1570,1572,1573,1574,1575,1576,1577,1578,1580,1581,1582,1584,1585,1586,1587,1588,1589,1590,1591,1592,1593,1594,1595,1596,1598,1599,1600,1602,1603,1604,1605,1606] : List ℕ) (by decide +kernel) (by
    simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
    norm_num)

private lemma cover_25 : ∀ n, 1607 ≤ n → n ≤ 1708 → n.Prime → n ∈ ([1607,1609,1613,1619,1621,1627,1637,1657,1663,1667,1669,1693,1697,1699] : List ℕ) :=
  cover_of 1607 1708 ([1607,1609,1613,1619,1621,1627,1637,1657,1663,1667,1669,1693,1697,1699] : List ℕ) ([1608,1610,1611,1612,1614,1615,1616,1617,1618,1620,1622,1623,1624,1625,1626,1628,1629,1630,1631,1632,1633,1634,1635,1636,1638,1639,1640,1641,1642,1643,1644,1645,1646,1647,1648,1649,1650,1651,1652,1653,1654,1655,1656,1658,1659,1660,1661,1662,1664,1665,1666,1668,1670,1671,1672,1673,1674,1675,1676,1677,1678,1679,1680,1681,1682,1683,1684,1685,1686,1687,1688,1689,1690,1691,1692,1694,1695,1696,1698,1700,1701,1702,1703,1704,1705,1706,1707,1708] : List ℕ) (by decide +kernel) (by
    simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
    norm_num)

private lemma cover_26 : ∀ n, 1709 ≤ n → n ≤ 1822 → n.Prime → n ∈ ([1709,1721,1723,1733,1741,1747,1753,1759,1777,1783,1787,1789,1801,1811] : List ℕ) :=
  cover_of 1709 1822 ([1709,1721,1723,1733,1741,1747,1753,1759,1777,1783,1787,1789,1801,1811] : List ℕ) ([1710,1711,1712,1713,1714,1715,1716,1717,1718,1719,1720,1722,1724,1725,1726,1727,1728,1729,1730,1731,1732,1734,1735,1736,1737,1738,1739,1740,1742,1743,1744,1745,1746,1748,1749,1750,1751,1752,1754,1755,1756,1757,1758,1760,1761,1762,1763,1764,1765,1766,1767,1768,1769,1770,1771,1772,1773,1774,1775,1776,1778,1779,1780,1781,1782,1784,1785,1786,1788,1790,1791,1792,1793,1794,1795,1796,1797,1798,1799,1800,1802,1803,1804,1805,1806,1807,1808,1809,1810,1812,1813,1814,1815,1816,1817,1818,1819,1820,1821,1822] : List ℕ) (by decide +kernel) (by
    simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
    norm_num)

private lemma cover_27 : ∀ n, 1823 ≤ n → n ≤ 1948 → n.Prime → n ∈ ([1823,1831,1847,1861,1867,1871,1873,1877,1879,1889,1901,1907,1913,1931,1933] : List ℕ) :=
  cover_of 1823 1948 ([1823,1831,1847,1861,1867,1871,1873,1877,1879,1889,1901,1907,1913,1931,1933] : List ℕ) ([1824,1825,1826,1827,1828,1829,1830,1832,1833,1834,1835,1836,1837,1838,1839,1840,1841,1842,1843,1844,1845,1846,1848,1849,1850,1851,1852,1853,1854,1855,1856,1857,1858,1859,1860,1862,1863,1864,1865,1866,1868,1869,1870,1872,1874,1875,1876,1878,1880,1881,1882,1883,1884,1885,1886,1887,1888,1890,1891,1892,1893,1894,1895,1896,1897,1898,1899,1900,1902,1903,1904,1905,1906,1908,1909,1910,1911,1912,1914,1915,1916,1917,1918,1919,1920,1921,1922,1923,1924,1925,1926,1927,1928,1929,1930,1932,1934,1935,1936,1937,1938,1939,1940,1941,1942,1943,1944,1945,1946,1947,1948] : List ℕ) (by decide +kernel) (by
    simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
    norm_num)

private lemma cover_28 : ∀ n, 1949 ≤ n → n ≤ 2068 → n.Prime → n ∈ ([1949,1951,1973,1979,1987,1993,1997,1999,2003,2011,2017,2027,2029,2039,2053,2063] : List ℕ) :=
  cover_of 1949 2068 ([1949,1951,1973,1979,1987,1993,1997,1999,2003,2011,2017,2027,2029,2039,2053,2063] : List ℕ) ([1950,1952,1953,1954,1955,1956,1957,1958,1959,1960,1961,1962,1963,1964,1965,1966,1967,1968,1969,1970,1971,1972,1974,1975,1976,1977,1978,1980,1981,1982,1983,1984,1985,1986,1988,1989,1990,1991,1992,1994,1995,1996,1998,2000,2001,2002,2004,2005,2006,2007,2008,2009,2010,2012,2013,2014,2015,2016,2018,2019,2020,2021,2022,2023,2024,2025,2026,2028,2030,2031,2032,2033,2034,2035,2036,2037,2038,2040,2041,2042,2043,2044,2045,2046,2047,2048,2049,2050,2051,2052,2054,2055,2056,2057,2058,2059,2060,2061,2062,2064,2065,2066,2067,2068] : List ℕ) (by decide +kernel) (by
    simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
    norm_num)

private lemma cover_29 : ∀ n, 2069 ≤ n → n ≤ 2202 → n.Prime → n ∈ ([2069,2081,2083,2087,2089,2099,2111,2113,2129,2131,2137,2141,2143,2153,2161,2179] : List ℕ) :=
  cover_of 2069 2202 ([2069,2081,2083,2087,2089,2099,2111,2113,2129,2131,2137,2141,2143,2153,2161,2179] : List ℕ) ([2070,2071,2072,2073,2074,2075,2076,2077,2078,2079,2080,2082,2084,2085,2086,2088,2090,2091,2092,2093,2094,2095,2096,2097,2098,2100,2101,2102,2103,2104,2105,2106,2107,2108,2109,2110,2112,2114,2115,2116,2117,2118,2119,2120,2121,2122,2123,2124,2125,2126,2127,2128,2130,2132,2133,2134,2135,2136,2138,2139,2140,2142,2144,2145,2146,2147,2148,2149,2150,2151,2152,2154,2155,2156,2157,2158,2159,2160,2162,2163,2164,2165,2166,2167,2168,2169,2170,2171,2172,2173,2174,2175,2176,2177,2178,2180,2181,2182,2183,2184,2185,2186,2187,2188,2189,2190,2191,2192,2193,2194,2195,2196,2197,2198,2199,2200,2201,2202] : List ℕ) (by decide +kernel) (by
    simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
    norm_num)

private lemma cover_30 : ∀ n, 2203 ≤ n → n ≤ 2332 → n.Prime → n ∈ ([2203,2207,2213,2221,2237,2239,2243,2251,2267,2269,2273,2281,2287,2293,2297,2309,2311] : List ℕ) :=
  cover_of 2203 2332 ([2203,2207,2213,2221,2237,2239,2243,2251,2267,2269,2273,2281,2287,2293,2297,2309,2311] : List ℕ) ([2204,2205,2206,2208,2209,2210,2211,2212,2214,2215,2216,2217,2218,2219,2220,2222,2223,2224,2225,2226,2227,2228,2229,2230,2231,2232,2233,2234,2235,2236,2238,2240,2241,2242,2244,2245,2246,2247,2248,2249,2250,2252,2253,2254,2255,2256,2257,2258,2259,2260,2261,2262,2263,2264,2265,2266,2268,2270,2271,2272,2274,2275,2276,2277,2278,2279,2280,2282,2283,2284,2285,2286,2288,2289,2290,2291,2292,2294,2295,2296,2298,2299,2300,2301,2302,2303,2304,2305,2306,2307,2308,2310,2312,2313,2314,2315,2316,2317,2318,2319,2320,2321,2322,2323,2324,2325,2326,2327,2328,2329,2330,2331,2332] : List ℕ) (by decide +kernel) (by
    simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
    norm_num)

private lemma cover_31 : ∀ n, 2333 ≤ n → n ≤ 2436 → n.Prime → n ∈ ([2333,2339,2341,2347,2351,2357,2371,2377,2381,2383,2389,2393,2399,2411,2417,2423] : List ℕ) :=
  cover_of 2333 2436 ([2333,2339,2341,2347,2351,2357,2371,2377,2381,2383,2389,2393,2399,2411,2417,2423] : List ℕ) ([2334,2335,2336,2337,2338,2340,2342,2343,2344,2345,2346,2348,2349,2350,2352,2353,2354,2355,2356,2358,2359,2360,2361,2362,2363,2364,2365,2366,2367,2368,2369,2370,2372,2373,2374,2375,2376,2378,2379,2380,2382,2384,2385,2386,2387,2388,2390,2391,2392,2394,2395,2396,2397,2398,2400,2401,2402,2403,2404,2405,2406,2407,2408,2409,2410,2412,2413,2414,2415,2416,2418,2419,2420,2421,2422,2424,2425,2426,2427,2428,2429,2430,2431,2432,2433,2434,2435,2436] : List ℕ) (by decide +kernel) (by
    simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
    norm_num)

private lemma cover_32 : ∀ n, 2437 ≤ n → n ≤ 2550 → n.Prime → n ∈ ([2437,2441,2447,2459,2467,2473,2477,2503,2521,2531,2539,2543,2549] : List ℕ) :=
  cover_of 2437 2550 ([2437,2441,2447,2459,2467,2473,2477,2503,2521,2531,2539,2543,2549] : List ℕ) ([2438,2439,2440,2442,2443,2444,2445,2446,2448,2449,2450,2451,2452,2453,2454,2455,2456,2457,2458,2460,2461,2462,2463,2464,2465,2466,2468,2469,2470,2471,2472,2474,2475,2476,2478,2479,2480,2481,2482,2483,2484,2485,2486,2487,2488,2489,2490,2491,2492,2493,2494,2495,2496,2497,2498,2499,2500,2501,2502,2504,2505,2506,2507,2508,2509,2510,2511,2512,2513,2514,2515,2516,2517,2518,2519,2520,2522,2523,2524,2525,2526,2527,2528,2529,2530,2532,2533,2534,2535,2536,2537,2538,2540,2541,2542,2544,2545,2546,2547,2548,2550] : List ℕ) (by decide +kernel) (by
    simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
    norm_num)

private lemma cover_33 : ∀ n, 2551 ≤ n → n ≤ 2657 → n.Prime → n ∈ ([2551,2557,2579,2591,2593,2609,2617,2621,2633,2647,2657] : List ℕ) :=
  cover_of 2551 2657 ([2551,2557,2579,2591,2593,2609,2617,2621,2633,2647,2657] : List ℕ) ([2552,2553,2554,2555,2556,2558,2559,2560,2561,2562,2563,2564,2565,2566,2567,2568,2569,2570,2571,2572,2573,2574,2575,2576,2577,2578,2580,2581,2582,2583,2584,2585,2586,2587,2588,2589,2590,2592,2594,2595,2596,2597,2598,2599,2600,2601,2602,2603,2604,2605,2606,2607,2608,2610,2611,2612,2613,2614,2615,2616,2618,2619,2620,2622,2623,2624,2625,2626,2627,2628,2629,2630,2631,2632,2634,2635,2636,2637,2638,2639,2640,2641,2642,2643,2644,2645,2646,2648,2649,2650,2651,2652,2653,2654,2655,2656] : List ℕ) (by decide +kernel) (by
    simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
    norm_num)


set_option maxRecDepth 100000 in
private lemma L_prime : ∀ p ∈ ([2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251,257,263,269,271,277,281,283,293,307,311,313,317,331,337,347,349,353,359,367,373,379,383,389,397,401,409,419,421,431,433,439,443,449,457,461,463,467,479,487,491,499,503,509,521,523,541,547,557,563,569,571,577,587,593,599,601,607,613,617,619,631,641,643,647,653,659,661,673,677,683,691,701,709,719,727,733,739,743,751,757,761,769,773,787,797,809,811,821,823,827,829,839,853,857,859,863,877,881,883,887,907,911,919,929,937,941,947,953,967,971,977,983,991,997,1009,1013,1019,1021,1031,1033,1039,1049,1051,1061,1063,1069,1087,1091,1093,1097,1103,1109,1117,1123,1129,1151,1153,1163,1171,1181,1187,1193,1201,1213,1217,1223,1229,1231,1237,1249,1259,1277,1279,1283,1289,1291,1297,1301,1303,1307,1319,1321,1327,1361,1367,1373,1381,1399,1409,1423,1427,1429,1433,1439,1447,1451,1453,1459,1471,1481,1483,1487,1489,1493,1499,1511,1523,1531,1543,1549,1553,1559,1567,1571,1579,1583,1597,1601,1607,1609,1613,1619,1621,1627,1637,1657,1663,1667,1669,1693,1697,1699,1709,1721,1723,1733,1741,1747,1753,1759,1777,1783,1787,1789,1801,1811,1823,1831,1847,1861,1867,1871,1873,1877,1879,1889,1901,1907,1913,1931,1933,1949,1951,1973,1979,1987,1993,1997,1999,2003,2011,2017,2027,2029,2039,2053,2063,2069,2081,2083,2087,2089,2099,2111,2113,2129,2131,2137,2141,2143,2153,2161,2179,2203,2207,2213,2221,2237,2239,2243,2251,2267,2269,2273,2281,2287,2293,2297,2309,2311,2333,2339,2341,2347,2351,2357,2371,2377,2381,2383,2389,2393,2399,2411,2417,2423,2437,2441,2447,2459,2467,2473,2477,2503,2521,2531,2539,2543,2549,2551,2557,2579,2591,2593,2609,2617,2621,2633,2647,2657] : List ℕ), p.Prime := by
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  norm_num

private lemma L_nodup : ([2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251,257,263,269,271,277,281,283,293,307,311,313,317,331,337,347,349,353,359,367,373,379,383,389,397,401,409,419,421,431,433,439,443,449,457,461,463,467,479,487,491,499,503,509,521,523,541,547,557,563,569,571,577,587,593,599,601,607,613,617,619,631,641,643,647,653,659,661,673,677,683,691,701,709,719,727,733,739,743,751,757,761,769,773,787,797,809,811,821,823,827,829,839,853,857,859,863,877,881,883,887,907,911,919,929,937,941,947,953,967,971,977,983,991,997,1009,1013,1019,1021,1031,1033,1039,1049,1051,1061,1063,1069,1087,1091,1093,1097,1103,1109,1117,1123,1129,1151,1153,1163,1171,1181,1187,1193,1201,1213,1217,1223,1229,1231,1237,1249,1259,1277,1279,1283,1289,1291,1297,1301,1303,1307,1319,1321,1327,1361,1367,1373,1381,1399,1409,1423,1427,1429,1433,1439,1447,1451,1453,1459,1471,1481,1483,1487,1489,1493,1499,1511,1523,1531,1543,1549,1553,1559,1567,1571,1579,1583,1597,1601,1607,1609,1613,1619,1621,1627,1637,1657,1663,1667,1669,1693,1697,1699,1709,1721,1723,1733,1741,1747,1753,1759,1777,1783,1787,1789,1801,1811,1823,1831,1847,1861,1867,1871,1873,1877,1879,1889,1901,1907,1913,1931,1933,1949,1951,1973,1979,1987,1993,1997,1999,2003,2011,2017,2027,2029,2039,2053,2063,2069,2081,2083,2087,2089,2099,2111,2113,2129,2131,2137,2141,2143,2153,2161,2179,2203,2207,2213,2221,2237,2239,2243,2251,2267,2269,2273,2281,2287,2293,2297,2309,2311,2333,2339,2341,2347,2351,2357,2371,2377,2381,2383,2389,2393,2399,2411,2417,2423,2437,2441,2447,2459,2467,2473,2477,2503,2521,2531,2539,2543,2549,2551,2557,2579,2591,2593,2609,2617,2621,2633,2647,2657] : List ℕ).Nodup := by decide +kernel

private lemma L_lt : ∀ p ∈ ([2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251,257,263,269,271,277,281,283,293,307,311,313,317,331,337,347,349,353,359,367,373,379,383,389,397,401,409,419,421,431,433,439,443,449,457,461,463,467,479,487,491,499,503,509,521,523,541,547,557,563,569,571,577,587,593,599,601,607,613,617,619,631,641,643,647,653,659,661,673,677,683,691,701,709,719,727,733,739,743,751,757,761,769,773,787,797,809,811,821,823,827,829,839,853,857,859,863,877,881,883,887,907,911,919,929,937,941,947,953,967,971,977,983,991,997,1009,1013,1019,1021,1031,1033,1039,1049,1051,1061,1063,1069,1087,1091,1093,1097,1103,1109,1117,1123,1129,1151,1153,1163,1171,1181,1187,1193,1201,1213,1217,1223,1229,1231,1237,1249,1259,1277,1279,1283,1289,1291,1297,1301,1303,1307,1319,1321,1327,1361,1367,1373,1381,1399,1409,1423,1427,1429,1433,1439,1447,1451,1453,1459,1471,1481,1483,1487,1489,1493,1499,1511,1523,1531,1543,1549,1553,1559,1567,1571,1579,1583,1597,1601,1607,1609,1613,1619,1621,1627,1637,1657,1663,1667,1669,1693,1697,1699,1709,1721,1723,1733,1741,1747,1753,1759,1777,1783,1787,1789,1801,1811,1823,1831,1847,1861,1867,1871,1873,1877,1879,1889,1901,1907,1913,1931,1933,1949,1951,1973,1979,1987,1993,1997,1999,2003,2011,2017,2027,2029,2039,2053,2063,2069,2081,2083,2087,2089,2099,2111,2113,2129,2131,2137,2141,2143,2153,2161,2179,2203,2207,2213,2221,2237,2239,2243,2251,2267,2269,2273,2281,2287,2293,2297,2309,2311,2333,2339,2341,2347,2351,2357,2371,2377,2381,2383,2389,2393,2399,2411,2417,2423,2437,2441,2447,2459,2467,2473,2477,2503,2521,2531,2539,2543,2549,2551,2557,2579,2591,2593,2609,2617,2621,2633,2647,2657] : List ℕ), p ≤ 2657 := by
  have hall : ([2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251,257,263,269,271,277,281,283,293,307,311,313,317,331,337,347,349,353,359,367,373,379,383,389,397,401,409,419,421,431,433,439,443,449,457,461,463,467,479,487,491,499,503,509,521,523,541,547,557,563,569,571,577,587,593,599,601,607,613,617,619,631,641,643,647,653,659,661,673,677,683,691,701,709,719,727,733,739,743,751,757,761,769,773,787,797,809,811,821,823,827,829,839,853,857,859,863,877,881,883,887,907,911,919,929,937,941,947,953,967,971,977,983,991,997,1009,1013,1019,1021,1031,1033,1039,1049,1051,1061,1063,1069,1087,1091,1093,1097,1103,1109,1117,1123,1129,1151,1153,1163,1171,1181,1187,1193,1201,1213,1217,1223,1229,1231,1237,1249,1259,1277,1279,1283,1289,1291,1297,1301,1303,1307,1319,1321,1327,1361,1367,1373,1381,1399,1409,1423,1427,1429,1433,1439,1447,1451,1453,1459,1471,1481,1483,1487,1489,1493,1499,1511,1523,1531,1543,1549,1553,1559,1567,1571,1579,1583,1597,1601,1607,1609,1613,1619,1621,1627,1637,1657,1663,1667,1669,1693,1697,1699,1709,1721,1723,1733,1741,1747,1753,1759,1777,1783,1787,1789,1801,1811,1823,1831,1847,1861,1867,1871,1873,1877,1879,1889,1901,1907,1913,1931,1933,1949,1951,1973,1979,1987,1993,1997,1999,2003,2011,2017,2027,2029,2039,2053,2063,2069,2081,2083,2087,2089,2099,2111,2113,2129,2131,2137,2141,2143,2153,2161,2179,2203,2207,2213,2221,2237,2239,2243,2251,2267,2269,2273,2281,2287,2293,2297,2309,2311,2333,2339,2341,2347,2351,2357,2371,2377,2381,2383,2389,2393,2399,2411,2417,2423,2437,2441,2447,2459,2467,2473,2477,2503,2521,2531,2539,2543,2549,2551,2557,2579,2591,2593,2609,2617,2621,2633,2647,2657] : List ℕ).all (fun p => decide (p ≤ 2657)) = true := by decide +kernel
  intro p hp
  exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)

private lemma L_mem_prime : ∀ p, p.Prime → p ≤ 2657 → p ∈ ([2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251,257,263,269,271,277,281,283,293,307,311,313,317,331,337,347,349,353,359,367,373,379,383,389,397,401,409,419,421,431,433,439,443,449,457,461,463,467,479,487,491,499,503,509,521,523,541,547,557,563,569,571,577,587,593,599,601,607,613,617,619,631,641,643,647,653,659,661,673,677,683,691,701,709,719,727,733,739,743,751,757,761,769,773,787,797,809,811,821,823,827,829,839,853,857,859,863,877,881,883,887,907,911,919,929,937,941,947,953,967,971,977,983,991,997,1009,1013,1019,1021,1031,1033,1039,1049,1051,1061,1063,1069,1087,1091,1093,1097,1103,1109,1117,1123,1129,1151,1153,1163,1171,1181,1187,1193,1201,1213,1217,1223,1229,1231,1237,1249,1259,1277,1279,1283,1289,1291,1297,1301,1303,1307,1319,1321,1327,1361,1367,1373,1381,1399,1409,1423,1427,1429,1433,1439,1447,1451,1453,1459,1471,1481,1483,1487,1489,1493,1499,1511,1523,1531,1543,1549,1553,1559,1567,1571,1579,1583,1597,1601,1607,1609,1613,1619,1621,1627,1637,1657,1663,1667,1669,1693,1697,1699,1709,1721,1723,1733,1741,1747,1753,1759,1777,1783,1787,1789,1801,1811,1823,1831,1847,1861,1867,1871,1873,1877,1879,1889,1901,1907,1913,1931,1933,1949,1951,1973,1979,1987,1993,1997,1999,2003,2011,2017,2027,2029,2039,2053,2063,2069,2081,2083,2087,2089,2099,2111,2113,2129,2131,2137,2141,2143,2153,2161,2179,2203,2207,2213,2221,2237,2239,2243,2251,2267,2269,2273,2281,2287,2293,2297,2309,2311,2333,2339,2341,2347,2351,2357,2371,2377,2381,2383,2389,2393,2399,2411,2417,2423,2437,2441,2447,2459,2467,2473,2477,2503,2521,2531,2539,2543,2549,2551,2557,2579,2591,2593,2609,2617,2621,2633,2647,2657] : List ℕ) := by
  let L : List ℕ := [2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251,257,263,269,271,277,281,283,293,307,311,313,317,331,337,347,349,353,359,367,373,379,383,389,397,401,409,419,421,431,433,439,443,449,457,461,463,467,479,487,491,499,503,509,521,523,541,547,557,563,569,571,577,587,593,599,601,607,613,617,619,631,641,643,647,653,659,661,673,677,683,691,701,709,719,727,733,739,743,751,757,761,769,773,787,797,809,811,821,823,827,829,839,853,857,859,863,877,881,883,887,907,911,919,929,937,941,947,953,967,971,977,983,991,997,1009,1013,1019,1021,1031,1033,1039,1049,1051,1061,1063,1069,1087,1091,1093,1097,1103,1109,1117,1123,1129,1151,1153,1163,1171,1181,1187,1193,1201,1213,1217,1223,1229,1231,1237,1249,1259,1277,1279,1283,1289,1291,1297,1301,1303,1307,1319,1321,1327,1361,1367,1373,1381,1399,1409,1423,1427,1429,1433,1439,1447,1451,1453,1459,1471,1481,1483,1487,1489,1493,1499,1511,1523,1531,1543,1549,1553,1559,1567,1571,1579,1583,1597,1601,1607,1609,1613,1619,1621,1627,1637,1657,1663,1667,1669,1693,1697,1699,1709,1721,1723,1733,1741,1747,1753,1759,1777,1783,1787,1789,1801,1811,1823,1831,1847,1861,1867,1871,1873,1877,1879,1889,1901,1907,1913,1931,1933,1949,1951,1973,1979,1987,1993,1997,1999,2003,2011,2017,2027,2029,2039,2053,2063,2069,2081,2083,2087,2089,2099,2111,2113,2129,2131,2137,2141,2143,2153,2161,2179,2203,2207,2213,2221,2237,2239,2243,2251,2267,2269,2273,2281,2287,2293,2297,2309,2311,2333,2339,2341,2347,2351,2357,2371,2377,2381,2383,2389,2393,2399,2411,2417,2423,2437,2441,2447,2459,2467,2473,2477,2503,2521,2531,2539,2543,2549,2551,2557,2579,2591,2593,2609,2617,2621,2633,2647,2657]
  change ∀ p, p.Prime → p ≤ 2657 → p ∈ L

  have hsub0 : ∀ p ∈ ([2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61] : List ℕ), p ∈ L := by
    intro p hp
    have hall : ([2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61] : List ℕ).all (fun q => decide (q ∈ L)) = true := by decide +kernel
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)

  have hsub1 : ∀ p ∈ ([67,71] : List ℕ), p ∈ L := by
    intro p hp
    have hall : ([67,71] : List ℕ).all (fun q => decide (q ∈ L)) = true := by decide +kernel
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)

  have hsub2 : ∀ p ∈ ([73,79,83] : List ℕ), p ∈ L := by
    intro p hp
    have hall : ([73,79,83] : List ℕ).all (fun q => decide (q ∈ L)) = true := by decide +kernel
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)

  have hsub3 : ∀ p ∈ ([89,97,101,103] : List ℕ), p ∈ L := by
    intro p hp
    have hall : ([89,97,101,103] : List ℕ).all (fun q => decide (q ∈ L)) = true := by decide +kernel
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)

  have hsub4 : ∀ p ∈ ([107,109,113,127] : List ℕ), p ∈ L := by
    intro p hp
    have hall : ([107,109,113,127] : List ℕ).all (fun q => decide (q ∈ L)) = true := by decide +kernel
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)

  have hsub5 : ∀ p ∈ ([131,137,139,149,151] : List ℕ), p ∈ L := by
    intro p hp
    have hall : ([131,137,139,149,151] : List ℕ).all (fun q => decide (q ∈ L)) = true := by decide +kernel
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)

  have hsub6 : ∀ p ∈ ([157,163,167,173,179,181] : List ℕ), p ∈ L := by
    intro p hp
    have hall : ([157,163,167,173,179,181] : List ℕ).all (fun q => decide (q ∈ L)) = true := by decide +kernel
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)

  have hsub7 : ∀ p ∈ ([191,193,197,199,211,223,227] : List ℕ), p ∈ L := by
    intro p hp
    have hall : ([191,193,197,199,211,223,227] : List ℕ).all (fun q => decide (q ∈ L)) = true := by decide +kernel
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)

  have hsub8 : ∀ p ∈ ([229,233,239,241,251,257,263] : List ℕ), p ∈ L := by
    intro p hp
    have hall : ([229,233,239,241,251,257,263] : List ℕ).all (fun q => decide (q ∈ L)) = true := by decide +kernel
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)

  have hsub9 : ∀ p ∈ ([269,271,277,281,283,293,307,311] : List ℕ), p ∈ L := by
    intro p hp
    have hall : ([269,271,277,281,283,293,307,311] : List ℕ).all (fun q => decide (q ∈ L)) = true := by decide +kernel
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)

  have hsub10 : ∀ p ∈ ([313,317,331,337,347,349,353,359] : List ℕ), p ∈ L := by
    intro p hp
    have hall : ([313,317,331,337,347,349,353,359] : List ℕ).all (fun q => decide (q ∈ L)) = true := by decide +kernel
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)

  have hsub11 : ∀ p ∈ ([367,373,379,383,389,397,401,409,419,421] : List ℕ), p ∈ L := by
    intro p hp
    have hall : ([367,373,379,383,389,397,401,409,419,421] : List ℕ).all (fun q => decide (q ∈ L)) = true := by decide +kernel
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)

  have hsub12 : ∀ p ∈ ([431,433,439,443,449,457,461,463,467,479,487] : List ℕ), p ∈ L := by
    intro p hp
    have hall : ([431,433,439,443,449,457,461,463,467,479,487] : List ℕ).all (fun q => decide (q ∈ L)) = true := by decide +kernel
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)

  have hsub13 : ∀ p ∈ ([491,499,503,509,521,523,541,547,557,563] : List ℕ), p ∈ L := by
    intro p hp
    have hall : ([491,499,503,509,521,523,541,547,557,563] : List ℕ).all (fun q => decide (q ∈ L)) = true := by decide +kernel
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)

  have hsub14 : ∀ p ∈ ([569,571,577,587,593,599,601,607,613,617,619,631,641] : List ℕ), p ∈ L := by
    intro p hp
    have hall : ([569,571,577,587,593,599,601,607,613,617,619,631,641] : List ℕ).all (fun q => decide (q ∈ L)) = true := by decide +kernel
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)

  have hsub15 : ∀ p ∈ ([643,647,653,659,661,673,677,683,691,701,709] : List ℕ), p ∈ L := by
    intro p hp
    have hall : ([643,647,653,659,661,673,677,683,691,701,709] : List ℕ).all (fun q => decide (q ∈ L)) = true := by decide +kernel
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)

  have hsub16 : ∀ p ∈ ([719,727,733,739,743,751,757,761,769,773,787,797] : List ℕ), p ∈ L := by
    intro p hp
    have hall : ([719,727,733,739,743,751,757,761,769,773,787,797] : List ℕ).all (fun q => decide (q ∈ L)) = true := by decide +kernel
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)

  have hsub17 : ∀ p ∈ ([809,811,821,823,827,829,839,853,857,859,863,877,881,883] : List ℕ), p ∈ L := by
    intro p hp
    have hall : ([809,811,821,823,827,829,839,853,857,859,863,877,881,883] : List ℕ).all (fun q => decide (q ∈ L)) = true := by decide +kernel
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)

  have hsub18 : ∀ p ∈ ([887,907,911,919,929,937,941,947,953,967,971,977] : List ℕ), p ∈ L := by
    intro p hp
    have hall : ([887,907,911,919,929,937,941,947,953,967,971,977] : List ℕ).all (fun q => decide (q ∈ L)) = true := by decide +kernel
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)

  have hsub19 : ∀ p ∈ ([983,991,997,1009,1013,1019,1021,1031,1033,1039,1049,1051,1061,1063] : List ℕ), p ∈ L := by
    intro p hp
    have hall : ([983,991,997,1009,1013,1019,1021,1031,1033,1039,1049,1051,1061,1063] : List ℕ).all (fun q => decide (q ∈ L)) = true := by decide +kernel
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)

  have hsub20 : ∀ p ∈ ([1069,1087,1091,1093,1097,1103,1109,1117,1123,1129,1151,1153,1163] : List ℕ), p ∈ L := by
    intro p hp
    have hall : ([1069,1087,1091,1093,1097,1103,1109,1117,1123,1129,1151,1153,1163] : List ℕ).all (fun q => decide (q ∈ L)) = true := by decide +kernel
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)

  have hsub21 : ∀ p ∈ ([1171,1181,1187,1193,1201,1213,1217,1223,1229,1231,1237,1249,1259,1277] : List ℕ), p ∈ L := by
    intro p hp
    have hall : ([1171,1181,1187,1193,1201,1213,1217,1223,1229,1231,1237,1249,1259,1277] : List ℕ).all (fun q => decide (q ∈ L)) = true := by decide +kernel
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)

  have hsub22 : ∀ p ∈ ([1279,1283,1289,1291,1297,1301,1303,1307,1319,1321,1327,1361,1367,1373,1381] : List ℕ), p ∈ L := by
    intro p hp
    have hall : ([1279,1283,1289,1291,1297,1301,1303,1307,1319,1321,1327,1361,1367,1373,1381] : List ℕ).all (fun q => decide (q ∈ L)) = true := by decide +kernel
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)

  have hsub23 : ∀ p ∈ ([1399,1409,1423,1427,1429,1433,1439,1447,1451,1453,1459,1471,1481,1483,1487,1489,1493] : List ℕ), p ∈ L := by
    intro p hp
    have hall : ([1399,1409,1423,1427,1429,1433,1439,1447,1451,1453,1459,1471,1481,1483,1487,1489,1493] : List ℕ).all (fun q => decide (q ∈ L)) = true := by decide +kernel
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)

  have hsub24 : ∀ p ∈ ([1499,1511,1523,1531,1543,1549,1553,1559,1567,1571,1579,1583,1597,1601] : List ℕ), p ∈ L := by
    intro p hp
    have hall : ([1499,1511,1523,1531,1543,1549,1553,1559,1567,1571,1579,1583,1597,1601] : List ℕ).all (fun q => decide (q ∈ L)) = true := by decide +kernel
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)

  have hsub25 : ∀ p ∈ ([1607,1609,1613,1619,1621,1627,1637,1657,1663,1667,1669,1693,1697,1699] : List ℕ), p ∈ L := by
    intro p hp
    have hall : ([1607,1609,1613,1619,1621,1627,1637,1657,1663,1667,1669,1693,1697,1699] : List ℕ).all (fun q => decide (q ∈ L)) = true := by decide +kernel
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)

  have hsub26 : ∀ p ∈ ([1709,1721,1723,1733,1741,1747,1753,1759,1777,1783,1787,1789,1801,1811] : List ℕ), p ∈ L := by
    intro p hp
    have hall : ([1709,1721,1723,1733,1741,1747,1753,1759,1777,1783,1787,1789,1801,1811] : List ℕ).all (fun q => decide (q ∈ L)) = true := by decide +kernel
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)

  have hsub27 : ∀ p ∈ ([1823,1831,1847,1861,1867,1871,1873,1877,1879,1889,1901,1907,1913,1931,1933] : List ℕ), p ∈ L := by
    intro p hp
    have hall : ([1823,1831,1847,1861,1867,1871,1873,1877,1879,1889,1901,1907,1913,1931,1933] : List ℕ).all (fun q => decide (q ∈ L)) = true := by decide +kernel
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)

  have hsub28 : ∀ p ∈ ([1949,1951,1973,1979,1987,1993,1997,1999,2003,2011,2017,2027,2029,2039,2053,2063] : List ℕ), p ∈ L := by
    intro p hp
    have hall : ([1949,1951,1973,1979,1987,1993,1997,1999,2003,2011,2017,2027,2029,2039,2053,2063] : List ℕ).all (fun q => decide (q ∈ L)) = true := by decide +kernel
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)

  have hsub29 : ∀ p ∈ ([2069,2081,2083,2087,2089,2099,2111,2113,2129,2131,2137,2141,2143,2153,2161,2179] : List ℕ), p ∈ L := by
    intro p hp
    have hall : ([2069,2081,2083,2087,2089,2099,2111,2113,2129,2131,2137,2141,2143,2153,2161,2179] : List ℕ).all (fun q => decide (q ∈ L)) = true := by decide +kernel
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)

  have hsub30 : ∀ p ∈ ([2203,2207,2213,2221,2237,2239,2243,2251,2267,2269,2273,2281,2287,2293,2297,2309,2311] : List ℕ), p ∈ L := by
    intro p hp
    have hall : ([2203,2207,2213,2221,2237,2239,2243,2251,2267,2269,2273,2281,2287,2293,2297,2309,2311] : List ℕ).all (fun q => decide (q ∈ L)) = true := by decide +kernel
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)

  have hsub31 : ∀ p ∈ ([2333,2339,2341,2347,2351,2357,2371,2377,2381,2383,2389,2393,2399,2411,2417,2423] : List ℕ), p ∈ L := by
    intro p hp
    have hall : ([2333,2339,2341,2347,2351,2357,2371,2377,2381,2383,2389,2393,2399,2411,2417,2423] : List ℕ).all (fun q => decide (q ∈ L)) = true := by decide +kernel
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)

  have hsub32 : ∀ p ∈ ([2437,2441,2447,2459,2467,2473,2477,2503,2521,2531,2539,2543,2549] : List ℕ), p ∈ L := by
    intro p hp
    have hall : ([2437,2441,2447,2459,2467,2473,2477,2503,2521,2531,2539,2543,2549] : List ℕ).all (fun q => decide (q ∈ L)) = true := by decide +kernel
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)

  have hsub33 : ∀ p ∈ ([2551,2557,2579,2591,2593,2609,2617,2621,2633,2647,2657] : List ℕ), p ∈ L := by
    intro p hp
    have hall : ([2551,2557,2579,2591,2593,2609,2617,2621,2633,2647,2657] : List ℕ).all (fun q => decide (q ∈ L)) = true := by decide +kernel
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)

  intro p hp hp2657

  by_cases h0 : p ≤ 63
  · exact hsub0 p (cover_0 p (by have := hp.two_le; omega) h0 hp)

  by_cases h1 : p ≤ 72
  · exact hsub1 p (cover_1 p (by omega) h1 hp)

  by_cases h2 : p ≤ 88
  · exact hsub2 p (cover_2 p (by omega) h2 hp)

  by_cases h3 : p ≤ 106
  · exact hsub3 p (cover_3 p (by omega) h3 hp)

  by_cases h4 : p ≤ 130
  · exact hsub4 p (cover_4 p (by omega) h4 hp)

  by_cases h5 : p ≤ 156
  · exact hsub5 p (cover_5 p (by omega) h5 hp)

  by_cases h6 : p ≤ 190
  · exact hsub6 p (cover_6 p (by omega) h6 hp)

  by_cases h7 : p ≤ 228
  · exact hsub7 p (cover_7 p (by omega) h7 hp)

  by_cases h8 : p ≤ 268
  · exact hsub8 p (cover_8 p (by omega) h8 hp)

  by_cases h9 : p ≤ 312
  · exact hsub9 p (cover_9 p (by omega) h9 hp)

  by_cases h10 : p ≤ 366
  · exact hsub10 p (cover_10 p (by omega) h10 hp)

  by_cases h11 : p ≤ 430
  · exact hsub11 p (cover_11 p (by omega) h11 hp)

  by_cases h12 : p ≤ 490
  · exact hsub12 p (cover_12 p (by omega) h12 hp)

  by_cases h13 : p ≤ 568
  · exact hsub13 p (cover_13 p (by omega) h13 hp)

  by_cases h14 : p ≤ 642
  · exact hsub14 p (cover_14 p (by omega) h14 hp)

  by_cases h15 : p ≤ 718
  · exact hsub15 p (cover_15 p (by omega) h15 hp)

  by_cases h16 : p ≤ 808
  · exact hsub16 p (cover_16 p (by omega) h16 hp)

  by_cases h17 : p ≤ 886
  · exact hsub17 p (cover_17 p (by omega) h17 hp)

  by_cases h18 : p ≤ 982
  · exact hsub18 p (cover_18 p (by omega) h18 hp)

  by_cases h19 : p ≤ 1068
  · exact hsub19 p (cover_19 p (by omega) h19 hp)

  by_cases h20 : p ≤ 1170
  · exact hsub20 p (cover_20 p (by omega) h20 hp)

  by_cases h21 : p ≤ 1278
  · exact hsub21 p (cover_21 p (by omega) h21 hp)

  by_cases h22 : p ≤ 1398
  · exact hsub22 p (cover_22 p (by omega) h22 hp)

  by_cases h23 : p ≤ 1498
  · exact hsub23 p (cover_23 p (by omega) h23 hp)

  by_cases h24 : p ≤ 1606
  · exact hsub24 p (cover_24 p (by omega) h24 hp)

  by_cases h25 : p ≤ 1708
  · exact hsub25 p (cover_25 p (by omega) h25 hp)

  by_cases h26 : p ≤ 1822
  · exact hsub26 p (cover_26 p (by omega) h26 hp)

  by_cases h27 : p ≤ 1948
  · exact hsub27 p (cover_27 p (by omega) h27 hp)

  by_cases h28 : p ≤ 2068
  · exact hsub28 p (cover_28 p (by omega) h28 hp)

  by_cases h29 : p ≤ 2202
  · exact hsub29 p (cover_29 p (by omega) h29 hp)

  by_cases h30 : p ≤ 2332
  · exact hsub30 p (cover_30 p (by omega) h30 hp)

  by_cases h31 : p ≤ 2436
  · exact hsub31 p (cover_31 p (by omega) h31 hp)

  by_cases h32 : p ≤ 2550
  · exact hsub32 p (cover_32 p (by omega) h32 hp)

  · exact hsub33 p (cover_33 p (by omega) hp2657 hp)



private lemma block_0 (L : List ℕ)
    (hLprime : ∀ p ∈ L, p.Prime) (hLnd : L.Nodup)
    (hLmem : ∀ p, p.Prime → p ≤ 2657 → p ∈ L)
    (hSint : ((L.filter (fun p => decide (p ≤ 72))).map (fun p => 1000000 / p + 1)).sum = 1742880)
    (x : ℝ) (hx1 : (64:ℝ) ≤ x) (hx2 : x < ((73:ℕ):ℝ)) :
    (∑ p ∈ Nat.primesLE ⌊x⌋₊, (1:ℝ)/p) ≤
      Real.log (Real.log x) + 1/4 + (3*Real.log x+4)/(8*π*Real.sqrt x) := by
  have hx2657 : x ≤ 2657 := by
    have hx2' : x < ((73:ℕ):ℝ) := hx2
    norm_num at hx2'; linarith
  have hfloor : ⌊x⌋₊ ≤ 72 := by
    have hlt : ⌊x⌋₊ < 73 := by
      by_contra h; have : ((73:ℕ) : ℝ) ≤ (⌊x⌋₊ : ℝ) := by exact_mod_cast le_of_not_gt h
      have hxle : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le (by linarith)
      have hxb : x < ((73:ℕ) : ℝ) := hx2
      linarith
    omega
  have hS : (∑ p ∈ Nat.primesLE ⌊x⌋₊, (1:ℝ)/p) ≤ ((1742880:ℝ)/1000000) := by
    have h := sum_primesLE_le_list ⌊x⌋₊ 72 1000000 L hLprime hLnd
      (fun p hp hple => hLmem p hp (by omega)) hfloor (by norm_num) hSint
    simpa using h
  have hlogc : ((4158883/1000000):ℝ) ≤ Real.log ((2:ℝ)^6 * (3:ℝ)^0 * (5:ℝ)^0) := by apply log_smooth_le; norm_num
  have hloglo : ((25993/6250):ℝ) ≤ Real.log (64:ℝ) := by
    refine log_lo_series (64:ℝ) ((2:ℝ)^6 * (3:ℝ)^0 * (5:ℝ)^0) ((25993/6250):ℝ) (0:ℝ) 8 ((4158883/1000000):ℝ)
      (by positivity) (by norm_num) (by norm_num) hlogc ?_
    norm_num [Finset.sum_range_succ]
  have hlogc2 : ((13862943/10000000):ℝ) ≤ Real.log ((2:ℝ)^2 * (3:ℝ)^0 * (5:ℝ)^0) := by apply log_smooth_le; norm_num
  have hLL : ((35631/25000):ℝ) ≤ Real.log ((25993/6250):ℝ) := by
    refine log_lo_series ((25993/6250):ℝ) ((2:ℝ)^2 * (3:ℝ)^0 * (5:ℝ)^0) ((35631/25000):ℝ) ((-993/25000):ℝ) 8 ((13862943/10000000):ℝ)
      (by positivity) (by norm_num) (by norm_num) hlogc2 ?_
    norm_num [Finset.sum_range_succ]
  have hsu : Real.sqrt (64:ℝ) ≤ (8:ℝ) := by rw [Real.sqrt_le_iff]; constructor <;> norm_num
  have hLB := F_lower_of (64:ℝ) ((25993/6250):ℝ) ((35631/25000):ℝ) (8:ℝ) ((17571/10000):ℝ)
    (by norm_num) (by norm_num) hloglo hLL hsu (by norm_num)
  have hR : ((1742880:ℝ)/1000000) ≤ ((17571/10000):ℝ) := by norm_num
  have hmono := F_mono (64:ℝ) x (by norm_num) hx1 hx2657
  linarith

private lemma block_1 (L : List ℕ)
    (hLprime : ∀ p ∈ L, p.Prime) (hLnd : L.Nodup)
    (hLmem : ∀ p, p.Prime → p ≤ 2657 → p ∈ L)
    (hSint : ((L.filter (fun p => decide (p ≤ 88))).map (fun p => 1000000 / p + 1)).sum = 1781287)
    (x : ℝ) (hx1 : (73:ℝ) ≤ x) (hx2 : x < ((89:ℕ):ℝ)) :
    (∑ p ∈ Nat.primesLE ⌊x⌋₊, (1:ℝ)/p) ≤
      Real.log (Real.log x) + 1/4 + (3*Real.log x+4)/(8*π*Real.sqrt x) := by
  have hx2657 : x ≤ 2657 := by
    have hx2' : x < ((89:ℕ):ℝ) := hx2
    norm_num at hx2'; linarith
  have hfloor : ⌊x⌋₊ ≤ 88 := by
    have hlt : ⌊x⌋₊ < 89 := by
      by_contra h; have : ((89:ℕ) : ℝ) ≤ (⌊x⌋₊ : ℝ) := by exact_mod_cast le_of_not_gt h
      have hxle : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le (by linarith)
      have hxb : x < ((89:ℕ) : ℝ) := hx2
      linarith
    omega
  have hS : (∑ p ∈ Nat.primesLE ⌊x⌋₊, (1:ℝ)/p) ≤ ((1781287:ℝ)/1000000) := by
    have h := sum_primesLE_le_list ⌊x⌋₊ 88 1000000 L hLprime hLnd
      (fun p hp hple => hLmem p hp (by omega)) hfloor (by norm_num) hSint
    simpa using h
  have hlogc : ((42766661/10000000):ℝ) ≤ Real.log ((2:ℝ)^3 * (3:ℝ)^2 * (5:ℝ)^0) := by apply log_smooth_le; norm_num
  have hloglo : ((85809/20000):ℝ) ≤ Real.log (73:ℝ) := by
    refine log_lo_series (73:ℝ) ((2:ℝ)^3 * (3:ℝ)^2 * (5:ℝ)^0) ((85809/20000):ℝ) ((-1/72):ℝ) 8 ((42766661/10000000):ℝ)
      (by positivity) (by norm_num) (by norm_num) hlogc ?_
    norm_num [Finset.sum_range_succ]
  have hlogc2 : ((13862943/10000000):ℝ) ≤ Real.log ((2:ℝ)^2 * (3:ℝ)^0 * (5:ℝ)^0) := by apply log_smooth_le; norm_num
  have hLL : ((145639/100000):ℝ) ≤ Real.log ((85809/20000):ℝ) := by
    refine log_lo_series ((85809/20000):ℝ) ((2:ℝ)^2 * (3:ℝ)^0 * (5:ℝ)^0) ((145639/100000):ℝ) ((-5809/80000):ℝ) 8 ((13862943/10000000):ℝ)
      (by positivity) (by norm_num) (by norm_num) hlogc2 ?_
    norm_num [Finset.sum_range_succ]
  have hsu : Real.sqrt (73:ℝ) ≤ ((854401/100000):ℝ) := by rw [Real.sqrt_le_iff]; constructor <;> norm_num
  have hLB := F_lower_of (73:ℝ) ((85809/20000):ℝ) ((145639/100000):ℝ) ((854401/100000):ℝ) ((17849/10000):ℝ)
    (by norm_num) (by norm_num) hloglo hLL hsu (by norm_num)
  have hR : ((1781287:ℝ)/1000000) ≤ ((17849/10000):ℝ) := by norm_num
  have hmono := F_mono (73:ℝ) x (by norm_num) hx1 hx2657
  linarith

private lemma block_2 (L : List ℕ)
    (hLprime : ∀ p ∈ L, p.Prime) (hLnd : L.Nodup)
    (hLmem : ∀ p, p.Prime → p ≤ 2657 → p ∈ L)
    (hSint : ((L.filter (fun p => decide (p ≤ 106))).map (fun p => 1000000 / p + 1)).sum = 1822443)
    (x : ℝ) (hx1 : (89:ℝ) ≤ x) (hx2 : x < ((107:ℕ):ℝ)) :
    (∑ p ∈ Nat.primesLE ⌊x⌋₊, (1:ℝ)/p) ≤
      Real.log (Real.log x) + 1/4 + (3*Real.log x+4)/(8*π*Real.sqrt x) := by
  have hx2657 : x ≤ 2657 := by
    have hx2' : x < ((107:ℕ):ℝ) := hx2
    norm_num at hx2'; linarith
  have hfloor : ⌊x⌋₊ ≤ 106 := by
    have hlt : ⌊x⌋₊ < 107 := by
      by_contra h; have : ((107:ℕ) : ℝ) ≤ (⌊x⌋₊ : ℝ) := by exact_mod_cast le_of_not_gt h
      have hxle : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le (by linarith)
      have hxb : x < ((107:ℕ) : ℝ) := hx2
      linarith
    omega
  have hS : (∑ p ∈ Nat.primesLE ⌊x⌋₊, (1:ℝ)/p) ≤ ((1822443:ℝ)/1000000) := by
    have h := sum_primesLE_le_list ⌊x⌋₊ 106 1000000 L hLprime hLnd
      (fun p hp hple => hLmem p hp (by omega)) hfloor (by norm_num) hSint
    simpa using h
  have hlogc : ((2812381/625000):ℝ) ≤ Real.log ((2:ℝ)^1 * (3:ℝ)^2 * (5:ℝ)^1) := by apply log_smooth_le; norm_num
  have hloglo : ((448863/100000):ℝ) ≤ Real.log (89:ℝ) := by
    refine log_lo_series (89:ℝ) ((2:ℝ)^1 * (3:ℝ)^2 * (5:ℝ)^1) ((448863/100000):ℝ) ((1/90):ℝ) 8 ((2812381/625000):ℝ)
      (by positivity) (by norm_num) (by norm_num) hlogc ?_
    norm_num [Finset.sum_range_succ]
  have hlogc2 : ((16094379/10000000):ℝ) ≤ Real.log ((2:ℝ)^0 * (3:ℝ)^0 * (5:ℝ)^1) := by apply log_smooth_le; norm_num
  have hLL : ((75077/50000):ℝ) ≤ Real.log ((448863/100000):ℝ) := by
    refine log_lo_series ((448863/100000):ℝ) ((2:ℝ)^0 * (3:ℝ)^0 * (5:ℝ)^1) ((75077/50000):ℝ) ((51137/500000):ℝ) 8 ((16094379/10000000):ℝ)
      (by positivity) (by norm_num) (by norm_num) hlogc2 ?_
    norm_num [Finset.sum_range_succ]
  have hsu : Real.sqrt (89:ℝ) ≤ ((943399/100000):ℝ) := by rw [Real.sqrt_le_iff]; constructor <;> norm_num
  have hLB := F_lower_of (89:ℝ) ((448863/100000):ℝ) ((75077/50000):ℝ) ((943399/100000):ℝ) ((4563/2500):ℝ)
    (by norm_num) (by norm_num) hloglo hLL hsu (by norm_num)
  have hR : ((1822443:ℝ)/1000000) ≤ ((4563/2500):ℝ) := by norm_num
  have hmono := F_mono (89:ℝ) x (by norm_num) hx1 hx2657
  linarith

private lemma block_3 (L : List ℕ)
    (hLprime : ∀ p ∈ L, p.Prime) (hLnd : L.Nodup)
    (hLmem : ∀ p, p.Prime → p ≤ 2657 → p ∈ L)
    (hSint : ((L.filter (fun p => decide (p ≤ 130))).map (fun p => 1000000 / p + 1)).sum = 1857689)
    (x : ℝ) (hx1 : (107:ℝ) ≤ x) (hx2 : x < ((131:ℕ):ℝ)) :
    (∑ p ∈ Nat.primesLE ⌊x⌋₊, (1:ℝ)/p) ≤
      Real.log (Real.log x) + 1/4 + (3*Real.log x+4)/(8*π*Real.sqrt x) := by
  have hx2657 : x ≤ 2657 := by
    have hx2' : x < ((131:ℕ):ℝ) := hx2
    norm_num at hx2'; linarith
  have hfloor : ⌊x⌋₊ ≤ 130 := by
    have hlt : ⌊x⌋₊ < 131 := by
      by_contra h; have : ((131:ℕ) : ℝ) ≤ (⌊x⌋₊ : ℝ) := by exact_mod_cast le_of_not_gt h
      have hxle : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le (by linarith)
      have hxb : x < ((131:ℕ) : ℝ) := hx2
      linarith
    omega
  have hS : (∑ p ∈ Nat.primesLE ⌊x⌋₊, (1:ℝ)/p) ≤ ((1857689:ℝ)/1000000) := by
    have h := sum_primesLE_le_list ⌊x⌋₊ 130 1000000 L hLprime hLnd
      (fun p hp hple => hLmem p hp (by omega)) hfloor (by norm_num) hSint
    simpa using h
  have hlogc : ((731583/156250):ℝ) ≤ Real.log ((2:ℝ)^2 * (3:ℝ)^3 * (5:ℝ)^0) := by apply log_smooth_le; norm_num
  have hloglo : ((233641/50000):ℝ) ≤ Real.log (107:ℝ) := by
    refine log_lo_series (107:ℝ) ((2:ℝ)^2 * (3:ℝ)^3 * (5:ℝ)^0) ((233641/50000):ℝ) ((1/108):ℝ) 8 ((731583/156250):ℝ)
      (by positivity) (by norm_num) (by norm_num) hlogc ?_
    norm_num [Finset.sum_range_succ]
  have hlogc2 : ((16094379/10000000):ℝ) ≤ Real.log ((2:ℝ)^0 * (3:ℝ)^0 * (5:ℝ)^1) := by apply log_smooth_le; norm_num
  have hLL : ((4818/3125):ℝ) ≤ Real.log ((233641/50000):ℝ) := by
    refine log_lo_series ((233641/50000):ℝ) ((2:ℝ)^0 * (3:ℝ)^0 * (5:ℝ)^1) ((4818/3125):ℝ) ((16359/250000):ℝ) 8 ((16094379/10000000):ℝ)
      (by positivity) (by norm_num) (by norm_num) hlogc2 ?_
    norm_num [Finset.sum_range_succ]
  have hsu : Real.sqrt (107:ℝ) ≤ ((1034409/100000):ℝ) := by rw [Real.sqrt_le_iff]; constructor <;> norm_num
  have hLB := F_lower_of (107:ℝ) ((233641/50000):ℝ) ((4818/3125):ℝ) ((1034409/100000):ℝ) ((1861/1000):ℝ)
    (by norm_num) (by norm_num) hloglo hLL hsu (by norm_num)
  have hR : ((1857689:ℝ)/1000000) ≤ ((1861/1000):ℝ) := by norm_num
  have hmono := F_mono (107:ℝ) x (by norm_num) hx1 hx2657
  linarith

private lemma block_4 (L : List ℕ)
    (hLprime : ∀ p ∈ L, p.Prime) (hLnd : L.Nodup)
    (hLmem : ∀ p, p.Prime → p ≤ 2657 → p ∈ L)
    (hSint : ((L.filter (fun p => decide (p ≤ 156))).map (fun p => 1000000 / p + 1)).sum = 1893153)
    (x : ℝ) (hx1 : (131:ℝ) ≤ x) (hx2 : x < ((157:ℕ):ℝ)) :
    (∑ p ∈ Nat.primesLE ⌊x⌋₊, (1:ℝ)/p) ≤
      Real.log (Real.log x) + 1/4 + (3*Real.log x+4)/(8*π*Real.sqrt x) := by
  have hx2657 : x ≤ 2657 := by
    have hx2' : x < ((157:ℕ):ℝ) := hx2
    norm_num at hx2'; linarith
  have hfloor : ⌊x⌋₊ ≤ 156 := by
    have hlt : ⌊x⌋₊ < 157 := by
      by_contra h; have : ((157:ℕ) : ℝ) ≤ (⌊x⌋₊ : ℝ) := by exact_mod_cast le_of_not_gt h
      have hxle : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le (by linarith)
      have hxb : x < ((157:ℕ) : ℝ) := hx2
      linarith
    omega
  have hS : (∑ p ∈ Nat.primesLE ⌊x⌋₊, (1:ℝ)/p) ≤ ((1893153:ℝ)/1000000) := by
    have h := sum_primesLE_le_list ⌊x⌋₊ 156 1000000 L hLprime hLnd
      (fun p hp hple => hLmem p hp (by omega)) hfloor (by norm_num) hSint
    simpa using h
  have hlogc : ((24260151/5000000):ℝ) ≤ Real.log ((2:ℝ)^7 * (3:ℝ)^0 * (5:ℝ)^0) := by apply log_smooth_le; norm_num
  have hloglo : ((487519/100000):ℝ) ≤ Real.log (131:ℝ) := by
    refine log_lo_series (131:ℝ) ((2:ℝ)^7 * (3:ℝ)^0 * (5:ℝ)^0) ((487519/100000):ℝ) ((-3/128):ℝ) 8 ((24260151/5000000):ℝ)
      (by positivity) (by norm_num) (by norm_num) hlogc ?_
    norm_num [Finset.sum_range_succ]
  have hlogc2 : ((16094379/10000000):ℝ) ≤ Real.log ((2:ℝ)^0 * (3:ℝ)^0 * (5:ℝ)^1) := by apply log_smooth_le; norm_num
  have hLL : ((31683/20000):ℝ) ≤ Real.log ((487519/100000):ℝ) := by
    refine log_lo_series ((487519/100000):ℝ) ((2:ℝ)^0 * (3:ℝ)^0 * (5:ℝ)^1) ((31683/20000):ℝ) ((12481/500000):ℝ) 8 ((16094379/10000000):ℝ)
      (by positivity) (by norm_num) (by norm_num) hlogc2 ?_
    norm_num [Finset.sum_range_succ]
  have hsu : Real.sqrt (131:ℝ) ≤ ((1144553/100000):ℝ) := by rw [Real.sqrt_le_iff]; constructor <;> norm_num
  have hLB := F_lower_of (131:ℝ) ((487519/100000):ℝ) ((31683/20000):ℝ) ((1144553/100000):ℝ) ((4747/2500):ℝ)
    (by norm_num) (by norm_num) hloglo hLL hsu (by norm_num)
  have hR : ((1893153:ℝ)/1000000) ≤ ((4747/2500):ℝ) := by norm_num
  have hmono := F_mono (131:ℝ) x (by norm_num) hx1 hx2657
  linarith

private lemma block_5 (L : List ℕ)
    (hLprime : ∀ p ∈ L, p.Prime) (hLnd : L.Nodup)
    (hLmem : ∀ p, p.Prime → p ≤ 2657 → p ∈ L)
    (hSint : ((L.filter (fun p => decide (p ≤ 190))).map (fun p => 1000000 / p + 1)).sum = 1928540)
    (x : ℝ) (hx1 : (157:ℝ) ≤ x) (hx2 : x < ((191:ℕ):ℝ)) :
    (∑ p ∈ Nat.primesLE ⌊x⌋₊, (1:ℝ)/p) ≤
      Real.log (Real.log x) + 1/4 + (3*Real.log x+4)/(8*π*Real.sqrt x) := by
  have hx2657 : x ≤ 2657 := by
    have hx2' : x < ((191:ℕ):ℝ) := hx2
    norm_num at hx2'; linarith
  have hfloor : ⌊x⌋₊ ≤ 190 := by
    have hlt : ⌊x⌋₊ < 191 := by
      by_contra h; have : ((191:ℕ) : ℝ) ≤ (⌊x⌋₊ : ℝ) := by exact_mod_cast le_of_not_gt h
      have hxle : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le (by linarith)
      have hxb : x < ((191:ℕ) : ℝ) := hx2
      linarith
    omega
  have hS : (∑ p ∈ Nat.primesLE ⌊x⌋₊, (1:ℝ)/p) ≤ ((1928540:ℝ)/1000000) := by
    have h := sum_primesLE_le_list ⌊x⌋₊ 190 1000000 L hLprime hLnd
      (fun p hp hple => hLmem p hp (by omega)) hfloor (by norm_num) hSint
    simpa using h
  have hlogc : ((25375869/5000000):ℝ) ≤ Real.log ((2:ℝ)^5 * (3:ℝ)^0 * (5:ℝ)^1) := by apply log_smooth_le; norm_num
  have hloglo : ((63203/12500):ℝ) ≤ Real.log (157:ℝ) := by
    refine log_lo_series (157:ℝ) ((2:ℝ)^5 * (3:ℝ)^0 * (5:ℝ)^1) ((63203/12500):ℝ) ((3/160):ℝ) 8 ((25375869/5000000):ℝ)
      (by positivity) (by norm_num) (by norm_num) hlogc ?_
    norm_num [Finset.sum_range_succ]
  have hlogc2 : ((16094379/10000000):ℝ) ≤ Real.log ((2:ℝ)^0 * (3:ℝ)^0 * (5:ℝ)^1) := by apply log_smooth_le; norm_num
  have hLL : ((81031/50000):ℝ) ≤ Real.log ((63203/12500):ℝ) := by
    refine log_lo_series ((63203/12500):ℝ) ((2:ℝ)^0 * (3:ℝ)^0 * (5:ℝ)^1) ((81031/50000):ℝ) ((-703/62500):ℝ) 8 ((16094379/10000000):ℝ)
      (by positivity) (by norm_num) (by norm_num) hlogc2 ?_
    norm_num [Finset.sum_range_succ]
  have hsu : Real.sqrt (157:ℝ) ≤ ((1252997/100000):ℝ) := by rw [Real.sqrt_le_iff]; constructor <;> norm_num
  have hLB := F_lower_of (157:ℝ) ((63203/12500):ℝ) ((81031/50000):ℝ) ((1252997/100000):ℝ) ((9657/5000):ℝ)
    (by norm_num) (by norm_num) hloglo hLL hsu (by norm_num)
  have hR : ((1928540:ℝ)/1000000) ≤ ((9657/5000):ℝ) := by norm_num
  have hmono := F_mono (157:ℝ) x (by norm_num) hx1 hx2657
  linarith

private lemma block_6 (L : List ℕ)
    (hLprime : ∀ p ∈ L, p.Prime) (hLnd : L.Nodup)
    (hLmem : ∀ p, p.Prime → p ≤ 2657 → p ∈ L)
    (hSint : ((L.filter (fun p => decide (p ≤ 228))).map (fun p => 1000000 / p + 1)).sum = 1962692)
    (x : ℝ) (hx1 : (191:ℝ) ≤ x) (hx2 : x < ((229:ℕ):ℝ)) :
    (∑ p ∈ Nat.primesLE ⌊x⌋₊, (1:ℝ)/p) ≤
      Real.log (Real.log x) + 1/4 + (3*Real.log x+4)/(8*π*Real.sqrt x) := by
  have hx2657 : x ≤ 2657 := by
    have hx2' : x < ((229:ℕ):ℝ) := hx2
    norm_num at hx2'; linarith
  have hfloor : ⌊x⌋₊ ≤ 228 := by
    have hlt : ⌊x⌋₊ < 229 := by
      by_contra h; have : ((229:ℕ) : ℝ) ≤ (⌊x⌋₊ : ℝ) := by exact_mod_cast le_of_not_gt h
      have hxle : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le (by linarith)
      have hxb : x < ((229:ℕ) : ℝ) := hx2
      linarith
    omega
  have hS : (∑ p ∈ Nat.primesLE ⌊x⌋₊, (1:ℝ)/p) ≤ ((1962692:ℝ)/1000000) := by
    have h := sum_primesLE_le_list ⌊x⌋₊ 228 1000000 L hLprime hLnd
      (fun p hp hple => hLmem p hp (by omega)) hfloor (by norm_num) hSint
    simpa using h
  have hlogc : ((52574953/10000000):ℝ) ≤ Real.log ((2:ℝ)^6 * (3:ℝ)^1 * (5:ℝ)^0) := by apply log_smooth_le; norm_num
  have hloglo : ((525227/100000):ℝ) ≤ Real.log (191:ℝ) := by
    refine log_lo_series (191:ℝ) ((2:ℝ)^6 * (3:ℝ)^1 * (5:ℝ)^0) ((525227/100000):ℝ) ((1/192):ℝ) 8 ((52574953/10000000):ℝ)
      (by positivity) (by norm_num) (by norm_num) hlogc ?_
    norm_num [Finset.sum_range_succ]
  have hlogc2 : ((16094379/10000000):ℝ) ≤ Real.log ((2:ℝ)^0 * (3:ℝ)^0 * (5:ℝ)^1) := by apply log_smooth_le; norm_num
  have hLL : ((82933/50000):ℝ) ≤ Real.log ((525227/100000):ℝ) := by
    refine log_lo_series ((525227/100000):ℝ) ((2:ℝ)^0 * (3:ℝ)^0 * (5:ℝ)^1) ((82933/50000):ℝ) ((-25227/500000):ℝ) 8 ((16094379/10000000):ℝ)
      (by positivity) (by norm_num) (by norm_num) hlogc2 ?_
    norm_num [Finset.sum_range_succ]
  have hsu : Real.sqrt (191:ℝ) ≤ ((345507/25000):ℝ) := by rw [Real.sqrt_le_iff]; constructor <;> norm_num
  have hLB := F_lower_of (191:ℝ) ((525227/100000):ℝ) ((82933/50000):ℝ) ((345507/25000):ℝ) ((3931/2000):ℝ)
    (by norm_num) (by norm_num) hloglo hLL hsu (by norm_num)
  have hR : ((1962692:ℝ)/1000000) ≤ ((3931/2000):ℝ) := by norm_num
  have hmono := F_mono (191:ℝ) x (by norm_num) hx1 hx2657
  linarith

private lemma block_7 (L : List ℕ)
    (hLprime : ∀ p ∈ L, p.Prime) (hLnd : L.Nodup)
    (hLmem : ∀ p, p.Prime → p ≤ 2657 → p ∈ L)
    (hSint : ((L.filter (fun p => decide (p ≤ 268))).map (fun p => 1000000 / p + 1)).sum = 1991366)
    (x : ℝ) (hx1 : (229:ℝ) ≤ x) (hx2 : x < ((269:ℕ):ℝ)) :
    (∑ p ∈ Nat.primesLE ⌊x⌋₊, (1:ℝ)/p) ≤
      Real.log (Real.log x) + 1/4 + (3*Real.log x+4)/(8*π*Real.sqrt x) := by
  have hx2657 : x ≤ 2657 := by
    have hx2' : x < ((269:ℕ):ℝ) := hx2
    norm_num at hx2'; linarith
  have hfloor : ⌊x⌋₊ ≤ 268 := by
    have hlt : ⌊x⌋₊ < 269 := by
      by_contra h; have : ((269:ℕ) : ℝ) ≤ (⌊x⌋₊ : ℝ) := by exact_mod_cast le_of_not_gt h
      have hxle : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le (by linarith)
      have hxb : x < ((269:ℕ) : ℝ) := hx2
      linarith
    omega
  have hS : (∑ p ∈ Nat.primesLE ⌊x⌋₊, (1:ℝ)/p) ≤ ((1991366:ℝ)/1000000) := by
    have h := sum_primesLE_le_list ⌊x⌋₊ 268 1000000 L hLprime hLnd
      (fun p hp hple => hLmem p hp (by omega)) hfloor (by norm_num) hSint
    simpa using h
  have hlogc : ((13540251/2500000):ℝ) ≤ Real.log ((2:ℝ)^0 * (3:ℝ)^2 * (5:ℝ)^2) := by apply log_smooth_le; norm_num
  have hloglo : ((135843/25000):ℝ) ≤ Real.log (229:ℝ) := by
    refine log_lo_series (229:ℝ) ((2:ℝ)^0 * (3:ℝ)^2 * (5:ℝ)^2) ((135843/25000):ℝ) ((-4/225):ℝ) 8 ((13540251/2500000):ℝ)
      (by positivity) (by norm_num) (by norm_num) hlogc ?_
    norm_num [Finset.sum_range_succ]
  have hlogc2 : ((16094379/10000000):ℝ) ≤ Real.log ((2:ℝ)^0 * (3:ℝ)^0 * (5:ℝ)^1) := by apply log_smooth_le; norm_num
  have hLL : ((84631/50000):ℝ) ≤ Real.log ((135843/25000):ℝ) := by
    refine log_lo_series ((135843/25000):ℝ) ((2:ℝ)^0 * (3:ℝ)^0 * (5:ℝ)^1) ((84631/50000):ℝ) ((-10843/125000):ℝ) 8 ((16094379/10000000):ℝ)
      (by positivity) (by norm_num) (by norm_num) hlogc2 ?_
    norm_num [Finset.sum_range_succ]
  have hsu : Real.sqrt (229:ℝ) ≤ ((60531/4000):ℝ) := by rw [Real.sqrt_le_iff]; constructor <;> norm_num
  have hLB := F_lower_of (229:ℝ) ((135843/25000):ℝ) ((84631/50000):ℝ) ((60531/4000):ℝ) ((19959/10000):ℝ)
    (by norm_num) (by norm_num) hloglo hLL hsu (by norm_num)
  have hR : ((1991366:ℝ)/1000000) ≤ ((19959/10000):ℝ) := by norm_num
  have hmono := F_mono (229:ℝ) x (by norm_num) hx1 hx2657
  linarith

private lemma block_8 (L : List ℕ)
    (hLprime : ∀ p ∈ L, p.Prime) (hLnd : L.Nodup)
    (hLmem : ∀ p, p.Prime → p ≤ 2657 → p ∈ L)
    (hSint : ((L.filter (fun p => decide (p ≤ 312))).map (fun p => 1000000 / p + 1)).sum = 2019366)
    (x : ℝ) (hx1 : (269:ℝ) ≤ x) (hx2 : x < ((313:ℕ):ℝ)) :
    (∑ p ∈ Nat.primesLE ⌊x⌋₊, (1:ℝ)/p) ≤
      Real.log (Real.log x) + 1/4 + (3*Real.log x+4)/(8*π*Real.sqrt x) := by
  have hx2657 : x ≤ 2657 := by
    have hx2' : x < ((313:ℕ):ℝ) := hx2
    norm_num at hx2'; linarith
  have hfloor : ⌊x⌋₊ ≤ 312 := by
    have hlt : ⌊x⌋₊ < 313 := by
      by_contra h; have : ((313:ℕ) : ℝ) ≤ (⌊x⌋₊ : ℝ) := by exact_mod_cast le_of_not_gt h
      have hxle : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le (by linarith)
      have hxb : x < ((313:ℕ) : ℝ) := hx2
      linarith
    omega
  have hS : (∑ p ∈ Nat.primesLE ⌊x⌋₊, (1:ℝ)/p) ≤ ((2019366:ℝ)/1000000) := by
    have h := sum_primesLE_le_list ⌊x⌋₊ 312 1000000 L hLprime hLnd
      (fun p hp hple => hLmem p hp (by omega)) hfloor (by norm_num) hSint
    simpa using h
  have hlogc : ((55984219/10000000):ℝ) ≤ Real.log ((2:ℝ)^1 * (3:ℝ)^3 * (5:ℝ)^1) := by apply log_smooth_le; norm_num
  have hloglo : ((559471/100000):ℝ) ≤ Real.log (269:ℝ) := by
    refine log_lo_series (269:ℝ) ((2:ℝ)^1 * (3:ℝ)^3 * (5:ℝ)^1) ((559471/100000):ℝ) ((1/270):ℝ) 8 ((55984219/10000000):ℝ)
      (by positivity) (by norm_num) (by norm_num) hlogc ?_
    norm_num [Finset.sum_range_succ]
  have hlogc2 : ((8958797/5000000):ℝ) ≤ Real.log ((2:ℝ)^1 * (3:ℝ)^1 * (5:ℝ)^0) := by apply log_smooth_le; norm_num
  have hLL : ((86091/50000):ℝ) ≤ Real.log ((559471/100000):ℝ) := by
    refine log_lo_series ((559471/100000):ℝ) ((2:ℝ)^1 * (3:ℝ)^1 * (5:ℝ)^0) ((86091/50000):ℝ) ((40529/600000):ℝ) 8 ((8958797/5000000):ℝ)
      (by positivity) (by norm_num) (by norm_num) hlogc2 ?_
    norm_num [Finset.sum_range_succ]
  have hsu : Real.sqrt (269:ℝ) ≤ ((820061/50000):ℝ) := by rw [Real.sqrt_le_iff]; constructor <;> norm_num
  have hLB := F_lower_of (269:ℝ) ((559471/100000):ℝ) ((86091/50000):ℝ) ((820061/50000):ℝ) ((10111/5000):ℝ)
    (by norm_num) (by norm_num) hloglo hLL hsu (by norm_num)
  have hR : ((2019366:ℝ)/1000000) ≤ ((10111/5000):ℝ) := by norm_num
  have hmono := F_mono (269:ℝ) x (by norm_num) hx1 hx2657
  linarith

private lemma block_9 (L : List ℕ)
    (hLprime : ∀ p ∈ L, p.Prime) (hLnd : L.Nodup)
    (hLmem : ∀ p, p.Prime → p ≤ 2657 → p ∈ L)
    (hSint : ((L.filter (fun p => decide (p ≤ 366))).map (fun p => 1000000 / p + 1)).sum = 2043073)
    (x : ℝ) (hx1 : (313:ℝ) ≤ x) (hx2 : x < ((367:ℕ):ℝ)) :
    (∑ p ∈ Nat.primesLE ⌊x⌋₊, (1:ℝ)/p) ≤
      Real.log (Real.log x) + 1/4 + (3*Real.log x+4)/(8*π*Real.sqrt x) := by
  have hx2657 : x ≤ 2657 := by
    have hx2' : x < ((367:ℕ):ℝ) := hx2
    norm_num at hx2'; linarith
  have hfloor : ⌊x⌋₊ ≤ 366 := by
    have hlt : ⌊x⌋₊ < 367 := by
      by_contra h; have : ((367:ℕ) : ℝ) ≤ (⌊x⌋₊ : ℝ) := by exact_mod_cast le_of_not_gt h
      have hxle : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le (by linarith)
      have hxb : x < ((367:ℕ) : ℝ) := hx2
      linarith
    omega
  have hS : (∑ p ∈ Nat.primesLE ⌊x⌋₊, (1:ℝ)/p) ≤ ((2043073:ℝ)/1000000) := by
    have h := sum_primesLE_le_list ⌊x⌋₊ 366 1000000 L hLprime hLnd
      (fun p hp hple => hLmem p hp (by omega)) hfloor (by norm_num) hSint
    simpa using h
  have hlogc : ((57683209/10000000):ℝ) ≤ Real.log ((2:ℝ)^6 * (3:ℝ)^0 * (5:ℝ)^1) := by apply log_smooth_le; norm_num
  have hloglo : ((28731/5000):ℝ) ≤ Real.log (313:ℝ) := by
    refine log_lo_series (313:ℝ) ((2:ℝ)^6 * (3:ℝ)^0 * (5:ℝ)^1) ((28731/5000):ℝ) ((7/320):ℝ) 8 ((57683209/10000000):ℝ)
      (by positivity) (by norm_num) (by norm_num) hlogc ?_
    norm_num [Finset.sum_range_succ]
  have hlogc2 : ((8958797/5000000):ℝ) ≤ Real.log ((2:ℝ)^1 * (3:ℝ)^1 * (5:ℝ)^0) := by apply log_smooth_le; norm_num
  have hLL : ((174853/100000):ℝ) ≤ Real.log ((28731/5000):ℝ) := by
    refine log_lo_series ((28731/5000):ℝ) ((2:ℝ)^1 * (3:ℝ)^1 * (5:ℝ)^0) ((174853/100000):ℝ) ((423/10000):ℝ) 8 ((8958797/5000000):ℝ)
      (by positivity) (by norm_num) (by norm_num) hlogc2 ?_
    norm_num [Finset.sum_range_succ]
  have hsu : Real.sqrt (313:ℝ) ≤ ((1769181/100000):ℝ) := by rw [Real.sqrt_le_iff]; constructor <;> norm_num
  have hLB := F_lower_of (313:ℝ) ((28731/5000):ℝ) ((174853/100000):ℝ) ((1769181/100000):ℝ) ((10231/5000):ℝ)
    (by norm_num) (by norm_num) hloglo hLL hsu (by norm_num)
  have hR : ((2043073:ℝ)/1000000) ≤ ((10231/5000):ℝ) := by norm_num
  have hmono := F_mono (313:ℝ) x (by norm_num) hx1 hx2657
  linarith

private lemma block_10 (L : List ℕ)
    (hLprime : ∀ p ∈ L, p.Prime) (hLnd : L.Nodup)
    (hLmem : ∀ p, p.Prime → p ≤ 2657 → p ∈ L)
    (hSint : ((L.filter (fun p => decide (p ≤ 430))).map (fun p => 1000000 / p + 1)).sum = 2068521)
    (x : ℝ) (hx1 : (367:ℝ) ≤ x) (hx2 : x < ((431:ℕ):ℝ)) :
    (∑ p ∈ Nat.primesLE ⌊x⌋₊, (1:ℝ)/p) ≤
      Real.log (Real.log x) + 1/4 + (3*Real.log x+4)/(8*π*Real.sqrt x) := by
  have hx2657 : x ≤ 2657 := by
    have hx2' : x < ((431:ℕ):ℝ) := hx2
    norm_num at hx2'; linarith
  have hfloor : ⌊x⌋₊ ≤ 430 := by
    have hlt : ⌊x⌋₊ < 431 := by
      by_contra h; have : ((431:ℕ) : ℝ) ≤ (⌊x⌋₊ : ℝ) := by exact_mod_cast le_of_not_gt h
      have hxle : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le (by linarith)
      have hxb : x < ((431:ℕ) : ℝ) := hx2
      linarith
    omega
  have hS : (∑ p ∈ Nat.primesLE ⌊x⌋₊, (1:ℝ)/p) ≤ ((2068521:ℝ)/1000000) := by
    have h := sum_primesLE_le_list ⌊x⌋₊ 430 1000000 L hLprime hLnd
      (fun p hp hple => hLmem p hp (by omega)) hfloor (by norm_num) hSint
    simpa using h
  have hlogc : ((735763/125000):ℝ) ≤ Real.log ((2:ℝ)^3 * (3:ℝ)^2 * (5:ℝ)^1) := by apply log_smooth_le; norm_num
  have hloglo : ((73817/12500):ℝ) ≤ Real.log (367:ℝ) := by
    refine log_lo_series (367:ℝ) ((2:ℝ)^3 * (3:ℝ)^2 * (5:ℝ)^1) ((73817/12500):ℝ) ((-7/360):ℝ) 8 ((735763/125000):ℝ)
      (by positivity) (by norm_num) (by norm_num) hlogc ?_
    norm_num [Finset.sum_range_succ]
  have hlogc2 : ((8958797/5000000):ℝ) ≤ Real.log ((2:ℝ)^1 * (3:ℝ)^1 * (5:ℝ)^0) := by apply log_smooth_le; norm_num
  have hLL : ((88793/50000):ℝ) ≤ Real.log ((73817/12500):ℝ) := by
    refine log_lo_series ((73817/12500):ℝ) ((2:ℝ)^1 * (3:ℝ)^1 * (5:ℝ)^0) ((88793/50000):ℝ) ((1183/75000):ℝ) 8 ((8958797/5000000):ℝ)
      (by positivity) (by norm_num) (by norm_num) hlogc2 ?_
    norm_num [Finset.sum_range_succ]
  have hsu : Real.sqrt (367:ℝ) ≤ ((76629/4000):ℝ) := by rw [Real.sqrt_le_iff]; constructor <;> norm_num
  have hLB := F_lower_of (367:ℝ) ((73817/12500):ℝ) ((88793/50000):ℝ) ((76629/4000):ℝ) ((20709/10000):ℝ)
    (by norm_num) (by norm_num) hloglo hLL hsu (by norm_num)
  have hR : ((2068521:ℝ)/1000000) ≤ ((20709/10000):ℝ) := by norm_num
  have hmono := F_mono (367:ℝ) x (by norm_num) hx1 hx2657
  linarith

private lemma block_11 (L : List ℕ)
    (hLprime : ∀ p ∈ L, p.Prime) (hLnd : L.Nodup)
    (hLmem : ∀ p, p.Prime → p ≤ 2657 → p ∈ L)
    (hSint : ((L.filter (fun p => decide (p ≤ 490))).map (fun p => 1000000 / p + 1)).sum = 2092719)
    (x : ℝ) (hx1 : (431:ℝ) ≤ x) (hx2 : x < ((491:ℕ):ℝ)) :
    (∑ p ∈ Nat.primesLE ⌊x⌋₊, (1:ℝ)/p) ≤
      Real.log (Real.log x) + 1/4 + (3*Real.log x+4)/(8*π*Real.sqrt x) := by
  have hx2657 : x ≤ 2657 := by
    have hx2' : x < ((491:ℕ):ℝ) := hx2
    norm_num at hx2'; linarith
  have hfloor : ⌊x⌋₊ ≤ 490 := by
    have hlt : ⌊x⌋₊ < 491 := by
      by_contra h; have : ((491:ℕ) : ℝ) ≤ (⌊x⌋₊ : ℝ) := by exact_mod_cast le_of_not_gt h
      have hxle : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le (by linarith)
      have hxb : x < ((491:ℕ) : ℝ) := hx2
      linarith
    omega
  have hS : (∑ p ∈ Nat.primesLE ⌊x⌋₊, (1:ℝ)/p) ≤ ((2092719:ℝ)/1000000) := by
    have h := sum_primesLE_le_list ⌊x⌋₊ 490 1000000 L hLprime hLnd
      (fun p hp hple => hLmem p hp (by omega)) hfloor (by norm_num) hSint
    simpa using h
  have hlogc : ((12136851/2000000):ℝ) ≤ Real.log ((2:ℝ)^4 * (3:ℝ)^3 * (5:ℝ)^0) := by apply log_smooth_le; norm_num
  have hloglo : ((60661/10000):ℝ) ≤ Real.log (431:ℝ) := by
    refine log_lo_series (431:ℝ) ((2:ℝ)^4 * (3:ℝ)^3 * (5:ℝ)^0) ((60661/10000):ℝ) ((1/432):ℝ) 8 ((12136851/2000000):ℝ)
      (by positivity) (by norm_num) (by norm_num) hlogc ?_
    norm_num [Finset.sum_range_succ]
  have hlogc2 : ((8958797/5000000):ℝ) ≤ Real.log ((2:ℝ)^1 * (3:ℝ)^1 * (5:ℝ)^0) := by apply log_smooth_le; norm_num
  have hLL : ((180271/100000):ℝ) ≤ Real.log ((60661/10000):ℝ) := by
    refine log_lo_series ((60661/10000):ℝ) ((2:ℝ)^1 * (3:ℝ)^1 * (5:ℝ)^0) ((180271/100000):ℝ) ((-661/60000):ℝ) 8 ((8958797/5000000):ℝ)
      (by positivity) (by norm_num) (by norm_num) hlogc2 ?_
    norm_num [Finset.sum_range_succ]
  have hsu : Real.sqrt (431:ℝ) ≤ ((1038027/50000):ℝ) := by rw [Real.sqrt_le_iff]; constructor <;> norm_num
  have hLB := F_lower_of (431:ℝ) ((60661/10000):ℝ) ((180271/100000):ℝ) ((1038027/50000):ℝ) ((2619/1250):ℝ)
    (by norm_num) (by norm_num) hloglo hLL hsu (by norm_num)
  have hR : ((2092719:ℝ)/1000000) ≤ ((2619/1250):ℝ) := by norm_num
  have hmono := F_mono (431:ℝ) x (by norm_num) hx1 hx2657
  linarith

private lemma block_12 (L : List ℕ)
    (hLprime : ∀ p ∈ L, p.Prime) (hLnd : L.Nodup)
    (hLmem : ∀ p, p.Prime → p ≤ 2657 → p ∈ L)
    (hSint : ((L.filter (fun p => decide (p ≤ 568))).map (fun p => 1000000 / p + 1)).sum = 2111799)
    (x : ℝ) (hx1 : (491:ℝ) ≤ x) (hx2 : x < ((569:ℕ):ℝ)) :
    (∑ p ∈ Nat.primesLE ⌊x⌋₊, (1:ℝ)/p) ≤
      Real.log (Real.log x) + 1/4 + (3*Real.log x+4)/(8*π*Real.sqrt x) := by
  have hx2657 : x ≤ 2657 := by
    have hx2' : x < ((569:ℕ):ℝ) := hx2
    norm_num at hx2'; linarith
  have hfloor : ⌊x⌋₊ ≤ 568 := by
    have hlt : ⌊x⌋₊ < 569 := by
      by_contra h; have : ((569:ℕ) : ℝ) ≤ (⌊x⌋₊ : ℝ) := by exact_mod_cast le_of_not_gt h
      have hxle : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le (by linarith)
      have hxb : x < ((569:ℕ) : ℝ) := hx2
      linarith
    omega
  have hS : (∑ p ∈ Nat.primesLE ⌊x⌋₊, (1:ℝ)/p) ≤ ((2111799:ℝ)/1000000) := by
    have h := sum_primesLE_le_list ⌊x⌋₊ 568 1000000 L hLprime hLnd
      (fun p hp hple => hLmem p hp (by omega)) hfloor (by norm_num) hSint
    simpa using h
  have hlogc : ((30931043/5000000):ℝ) ≤ Real.log ((2:ℝ)^1 * (3:ℝ)^5 * (5:ℝ)^0) := by apply log_smooth_le; norm_num
  have hloglo : ((154911/25000):ℝ) ≤ Real.log (491:ℝ) := by
    refine log_lo_series (491:ℝ) ((2:ℝ)^1 * (3:ℝ)^5 * (5:ℝ)^0) ((154911/25000):ℝ) ((-5/486):ℝ) 8 ((30931043/5000000):ℝ)
      (by positivity) (by norm_num) (by norm_num) hlogc ?_
    norm_num [Finset.sum_range_succ]
  have hlogc2 : ((8958797/5000000):ℝ) ≤ Real.log ((2:ℝ)^1 * (3:ℝ)^1 * (5:ℝ)^0) := by apply log_smooth_le; norm_num
  have hLL : ((182397/100000):ℝ) ≤ Real.log ((154911/25000):ℝ) := by
    refine log_lo_series ((154911/25000):ℝ) ((2:ℝ)^1 * (3:ℝ)^1 * (5:ℝ)^0) ((182397/100000):ℝ) ((-1637/50000):ℝ) 8 ((8958797/5000000):ℝ)
      (by positivity) (by norm_num) (by norm_num) hlogc2 ?_
    norm_num [Finset.sum_range_succ]
  have hsu : Real.sqrt (491:ℝ) ≤ ((553963/25000):ℝ) := by rw [Real.sqrt_le_iff]; constructor <;> norm_num
  have hLB := F_lower_of (491:ℝ) ((154911/25000):ℝ) ((182397/100000):ℝ) ((553963/25000):ℝ) ((4229/2000):ℝ)
    (by norm_num) (by norm_num) hloglo hLL hsu (by norm_num)
  have hR : ((2111799:ℝ)/1000000) ≤ ((4229/2000):ℝ) := by norm_num
  have hmono := F_mono (491:ℝ) x (by norm_num) hx1 hx2657
  linarith

private lemma block_13 (L : List ℕ)
    (hLprime : ∀ p ∈ L, p.Prime) (hLnd : L.Nodup)
    (hLmem : ∀ p, p.Prime → p ≤ 2657 → p ∈ L)
    (hSint : ((L.filter (fun p => decide (p ≤ 642))).map (fun p => 1000000 / p + 1)).sum = 2133431)
    (x : ℝ) (hx1 : (569:ℝ) ≤ x) (hx2 : x < ((643:ℕ):ℝ)) :
    (∑ p ∈ Nat.primesLE ⌊x⌋₊, (1:ℝ)/p) ≤
      Real.log (Real.log x) + 1/4 + (3*Real.log x+4)/(8*π*Real.sqrt x) := by
  have hx2657 : x ≤ 2657 := by
    have hx2' : x < ((643:ℕ):ℝ) := hx2
    norm_num at hx2'; linarith
  have hfloor : ⌊x⌋₊ ≤ 642 := by
    have hlt : ⌊x⌋₊ < 643 := by
      by_contra h; have : ((643:ℕ) : ℝ) ≤ (⌊x⌋₊ : ℝ) := by exact_mod_cast le_of_not_gt h
      have hxle : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le (by linarith)
      have hxb : x < ((643:ℕ) : ℝ) := hx2
      linarith
    omega
  have hS : (∑ p ∈ Nat.primesLE ⌊x⌋₊, (1:ℝ)/p) ≤ ((2133431:ℝ)/1000000) := by
    have h := sum_primesLE_le_list ⌊x⌋₊ 642 1000000 L hLprime hLnd
      (fun p hp hple => hLmem p hp (by omega)) hfloor (by norm_num) hSint
    simpa using h
  have hlogc : ((15890269/2500000):ℝ) ≤ Real.log ((2:ℝ)^6 * (3:ℝ)^2 * (5:ℝ)^0) := by apply log_smooth_le; norm_num
  have hloglo : ((158597/25000):ℝ) ≤ Real.log (569:ℝ) := by
    refine log_lo_series (569:ℝ) ((2:ℝ)^6 * (3:ℝ)^2 * (5:ℝ)^0) ((158597/25000):ℝ) ((7/576):ℝ) 8 ((15890269/2500000):ℝ)
      (by positivity) (by norm_num) (by norm_num) hlogc ?_
    norm_num [Finset.sum_range_succ]
  have hlogc2 : ((8958797/5000000):ℝ) ≤ Real.log ((2:ℝ)^1 * (3:ℝ)^1 * (5:ℝ)^0) := by apply log_smooth_le; norm_num
  have hLL : ((184749/100000):ℝ) ≤ Real.log ((158597/25000):ℝ) := by
    refine log_lo_series ((158597/25000):ℝ) ((2:ℝ)^1 * (3:ℝ)^1 * (5:ℝ)^0) ((184749/100000):ℝ) ((-8597/150000):ℝ) 8 ((8958797/5000000):ℝ)
      (by positivity) (by norm_num) (by norm_num) hlogc2 ?_
    norm_num [Finset.sum_range_succ]
  have hsu : Real.sqrt (569:ℝ) ≤ ((2385373/100000):ℝ) := by rw [Real.sqrt_le_iff]; constructor <;> norm_num
  have hLB := F_lower_of (569:ℝ) ((158597/25000):ℝ) ((184749/100000):ℝ) ((2385373/100000):ℝ) ((21359/10000):ℝ)
    (by norm_num) (by norm_num) hloglo hLL hsu (by norm_num)
  have hR : ((2133431:ℝ)/1000000) ≤ ((21359/10000):ℝ) := by norm_num
  have hmono := F_mono (569:ℝ) x (by norm_num) hx1 hx2657
  linarith

private lemma block_14 (L : List ℕ)
    (hLprime : ∀ p ∈ L, p.Prime) (hLnd : L.Nodup)
    (hLmem : ∀ p, p.Prime → p ≤ 2657 → p ∈ L)
    (hSint : ((L.filter (fun p => decide (p ≤ 718))).map (fun p => 1000000 / p + 1)).sum = 2149811)
    (x : ℝ) (hx1 : (643:ℝ) ≤ x) (hx2 : x < ((719:ℕ):ℝ)) :
    (∑ p ∈ Nat.primesLE ⌊x⌋₊, (1:ℝ)/p) ≤
      Real.log (Real.log x) + 1/4 + (3*Real.log x+4)/(8*π*Real.sqrt x) := by
  have hx2657 : x ≤ 2657 := by
    have hx2' : x < ((719:ℕ):ℝ) := hx2
    norm_num at hx2'; linarith
  have hfloor : ⌊x⌋₊ ≤ 718 := by
    have hlt : ⌊x⌋₊ < 719 := by
      by_contra h; have : ((719:ℕ) : ℝ) ≤ (⌊x⌋₊ : ℝ) := by exact_mod_cast le_of_not_gt h
      have hxle : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le (by linarith)
      have hxb : x < ((719:ℕ) : ℝ) := hx2
      linarith
    omega
  have hS : (∑ p ∈ Nat.primesLE ⌊x⌋₊, (1:ℝ)/p) ≤ ((2149811:ℝ)/1000000) := by
    have h := sum_primesLE_le_list ⌊x⌋₊ 718 1000000 L hLprime hLnd
      (fun p hp hple => hLmem p hp (by omega)) hfloor (by norm_num) hSint
    simpa using h
  have hlogc : ((64614681/10000000):ℝ) ≤ Real.log ((2:ℝ)^7 * (3:ℝ)^0 * (5:ℝ)^1) := by apply log_smooth_le; norm_num
  have hloglo : ((323307/50000):ℝ) ≤ Real.log (643:ℝ) := by
    refine log_lo_series (643:ℝ) ((2:ℝ)^7 * (3:ℝ)^0 * (5:ℝ)^1) ((323307/50000):ℝ) ((-3/640):ℝ) 8 ((64614681/10000000):ℝ)
      (by positivity) (by norm_num) (by norm_num) hlogc ?_
    norm_num [Finset.sum_range_succ]
  have hlogc2 : ((8958797/5000000):ℝ) ≤ Real.log ((2:ℝ)^1 * (3:ℝ)^1 * (5:ℝ)^0) := by apply log_smooth_le; norm_num
  have hLL : ((186657/100000):ℝ) ≤ Real.log ((323307/50000):ℝ) := by
    refine log_lo_series ((323307/50000):ℝ) ((2:ℝ)^1 * (3:ℝ)^1 * (5:ℝ)^0) ((186657/100000):ℝ) ((-7769/100000):ℝ) 8 ((8958797/5000000):ℝ)
      (by positivity) (by norm_num) (by norm_num) hlogc2 ?_
    norm_num [Finset.sum_range_succ]
  have hsu : Real.sqrt (643:ℝ) ≤ ((507149/20000):ℝ) := by rw [Real.sqrt_le_iff]; constructor <;> norm_num
  have hLB := F_lower_of (643:ℝ) ((323307/50000):ℝ) ((186657/100000):ℝ) ((507149/20000):ℝ) ((5383/2500):ℝ)
    (by norm_num) (by norm_num) hloglo hLL hsu (by norm_num)
  have hR : ((2149811:ℝ)/1000000) ≤ ((5383/2500):ℝ) := by norm_num
  have hmono := F_mono (643:ℝ) x (by norm_num) hx1 hx2657
  linarith

private lemma block_15 (L : List ℕ)
    (hLprime : ∀ p ∈ L, p.Prime) (hLnd : L.Nodup)
    (hLmem : ∀ p, p.Prime → p ≤ 2657 → p ∈ L)
    (hSint : ((L.filter (fun p => decide (p ≤ 808))).map (fun p => 1000000 / p + 1)).sum = 2165733)
    (x : ℝ) (hx1 : (719:ℝ) ≤ x) (hx2 : x < ((809:ℕ):ℝ)) :
    (∑ p ∈ Nat.primesLE ⌊x⌋₊, (1:ℝ)/p) ≤
      Real.log (Real.log x) + 1/4 + (3*Real.log x+4)/(8*π*Real.sqrt x) := by
  have hx2657 : x ≤ 2657 := by
    have hx2' : x < ((809:ℕ):ℝ) := hx2
    norm_num at hx2'; linarith
  have hfloor : ⌊x⌋₊ ≤ 808 := by
    have hlt : ⌊x⌋₊ < 809 := by
      by_contra h; have : ((809:ℕ) : ℝ) ≤ (⌊x⌋₊ : ℝ) := by exact_mod_cast le_of_not_gt h
      have hxle : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le (by linarith)
      have hxb : x < ((809:ℕ) : ℝ) := hx2
      linarith
    omega
  have hS : (∑ p ∈ Nat.primesLE ⌊x⌋₊, (1:ℝ)/p) ≤ ((2165733:ℝ)/1000000) := by
    have h := sum_primesLE_le_list ⌊x⌋₊ 808 1000000 L hLprime hLnd
      (fun p hp hple => hLmem p hp (by omega)) hfloor (by norm_num) hSint
    simpa using h
  have hlogc : ((514004/78125):ℝ) ≤ Real.log ((2:ℝ)^4 * (3:ℝ)^2 * (5:ℝ)^1) := by apply log_smooth_le; norm_num
  have hloglo : ((328893/50000):ℝ) ≤ Real.log (719:ℝ) := by
    refine log_lo_series (719:ℝ) ((2:ℝ)^4 * (3:ℝ)^2 * (5:ℝ)^1) ((328893/50000):ℝ) ((1/720):ℝ) 8 ((514004/78125):ℝ)
      (by positivity) (by norm_num) (by norm_num) hlogc ?_
    norm_num [Finset.sum_range_succ]
  have hlogc2 : ((8958797/5000000):ℝ) ≤ Real.log ((2:ℝ)^1 * (3:ℝ)^1 * (5:ℝ)^0) := by apply log_smooth_le; norm_num
  have hLL : ((18837/10000):ℝ) ≤ Real.log ((328893/50000):ℝ) := by
    refine log_lo_series ((328893/50000):ℝ) ((2:ℝ)^1 * (3:ℝ)^1 * (5:ℝ)^0) ((18837/10000):ℝ) ((-9631/100000):ℝ) 8 ((8958797/5000000):ℝ)
      (by positivity) (by norm_num) (by norm_num) hlogc2 ?_
    norm_num [Finset.sum_range_succ]
  have hsu : Real.sqrt (719:ℝ) ≤ ((1340709/50000):ℝ) := by rw [Real.sqrt_le_iff]; constructor <;> norm_num
  have hLB := F_lower_of (719:ℝ) ((328893/50000):ℝ) ((18837/10000):ℝ) ((1340709/50000):ℝ) ((21689/10000):ℝ)
    (by norm_num) (by norm_num) hloglo hLL hsu (by norm_num)
  have hR : ((2165733:ℝ)/1000000) ≤ ((21689/10000):ℝ) := by norm_num
  have hmono := F_mono (719:ℝ) x (by norm_num) hx1 hx2657
  linarith

private lemma block_16 (L : List ℕ)
    (hLprime : ∀ p ∈ L, p.Prime) (hLnd : L.Nodup)
    (hLmem : ∀ p, p.Prime → p ≤ 2657 → p ∈ L)
    (hSint : ((L.filter (fun p => decide (p ≤ 886))).map (fun p => 1000000 / p + 1)).sum = 2182322)
    (x : ℝ) (hx1 : (809:ℝ) ≤ x) (hx2 : x < ((887:ℕ):ℝ)) :
    (∑ p ∈ Nat.primesLE ⌊x⌋₊, (1:ℝ)/p) ≤
      Real.log (Real.log x) + 1/4 + (3*Real.log x+4)/(8*π*Real.sqrt x) := by
  have hx2657 : x ≤ 2657 := by
    have hx2' : x < ((887:ℕ):ℝ) := hx2
    norm_num at hx2'; linarith
  have hfloor : ⌊x⌋₊ ≤ 886 := by
    have hlt : ⌊x⌋₊ < 887 := by
      by_contra h; have : ((887:ℕ) : ℝ) ≤ (⌊x⌋₊ : ℝ) := by exact_mod_cast le_of_not_gt h
      have hxle : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le (by linarith)
      have hxb : x < ((887:ℕ) : ℝ) := hx2
      linarith
    omega
  have hS : (∑ p ∈ Nat.primesLE ⌊x⌋₊, (1:ℝ)/p) ≤ ((2182322:ℝ)/1000000) := by
    have h := sum_primesLE_le_list ⌊x⌋₊ 886 1000000 L hLprime hLnd
      (fun p hp hple => hLmem p hp (by omega)) hfloor (by norm_num) hSint
    simpa using h
  have hlogc : ((33485171/5000000):ℝ) ≤ Real.log ((2:ℝ)^1 * (3:ℝ)^4 * (5:ℝ)^1) := by apply log_smooth_le; norm_num
  have hloglo : ((669579/100000):ℝ) ≤ Real.log (809:ℝ) := by
    refine log_lo_series (809:ℝ) ((2:ℝ)^1 * (3:ℝ)^4 * (5:ℝ)^1) ((669579/100000):ℝ) ((1/810):ℝ) 8 ((33485171/5000000):ℝ)
      (by positivity) (by norm_num) (by norm_num) hlogc ?_
    norm_num [Finset.sum_range_succ]
  have hlogc2 : ((8958797/5000000):ℝ) ≤ Real.log ((2:ℝ)^1 * (3:ℝ)^1 * (5:ℝ)^0) := by apply log_smooth_le; norm_num
  have hLL : ((190147/100000):ℝ) ≤ Real.log ((669579/100000):ℝ) := by
    refine log_lo_series ((669579/100000):ℝ) ((2:ℝ)^1 * (3:ℝ)^1 * (5:ℝ)^0) ((190147/100000):ℝ) ((-23193/200000):ℝ) 8 ((8958797/5000000):ℝ)
      (by positivity) (by norm_num) (by norm_num) hlogc2 ?_
    norm_num [Finset.sum_range_succ]
  have hsu : Real.sqrt (809:ℝ) ≤ ((2844293/100000):ℝ) := by rw [Real.sqrt_le_iff]; constructor <;> norm_num
  have hLB := F_lower_of (809:ℝ) ((669579/100000):ℝ) ((190147/100000):ℝ) ((2844293/100000):ℝ) ((21851/10000):ℝ)
    (by norm_num) (by norm_num) hloglo hLL hsu (by norm_num)
  have hR : ((2182322:ℝ)/1000000) ≤ ((21851/10000):ℝ) := by norm_num
  have hmono := F_mono (809:ℝ) x (by norm_num) hx1 hx2657
  linarith

private lemma block_17 (L : List ℕ)
    (hLprime : ∀ p ∈ L, p.Prime) (hLnd : L.Nodup)
    (hLmem : ∀ p, p.Prime → p ≤ 2657 → p ∈ L)
    (hSint : ((L.filter (fun p => decide (p ≤ 982))).map (fun p => 1000000 / p + 1)).sum = 2195143)
    (x : ℝ) (hx1 : (887:ℝ) ≤ x) (hx2 : x < ((983:ℕ):ℝ)) :
    (∑ p ∈ Nat.primesLE ⌊x⌋₊, (1:ℝ)/p) ≤
      Real.log (Real.log x) + 1/4 + (3*Real.log x+4)/(8*π*Real.sqrt x) := by
  have hx2657 : x ≤ 2657 := by
    have hx2' : x < ((983:ℕ):ℝ) := hx2
    norm_num at hx2'; linarith
  have hfloor : ⌊x⌋₊ ≤ 982 := by
    have hlt : ⌊x⌋₊ < 983 := by
      by_contra h; have : ((983:ℕ) : ℝ) ≤ (⌊x⌋₊ : ℝ) := by exact_mod_cast le_of_not_gt h
      have hxle : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le (by linarith)
      have hxb : x < ((983:ℕ) : ℝ) := hx2
      linarith
    omega
  have hS : (∑ p ∈ Nat.primesLE ⌊x⌋₊, (1:ℝ)/p) ≤ ((2195143:ℝ)/1000000) := by
    have h := sum_primesLE_le_list ⌊x⌋₊ 982 1000000 L hLprime hLnd
      (fun p hp hple => hLmem p hp (by omega)) hfloor (by norm_num) hSint
    simpa using h
  have hlogc : ((68023947/10000000):ℝ) ≤ Real.log ((2:ℝ)^2 * (3:ℝ)^2 * (5:ℝ)^2) := by apply log_smooth_le; norm_num
  have hloglo : ((21212/3125):ℝ) ≤ Real.log (887:ℝ) := by
    refine log_lo_series (887:ℝ) ((2:ℝ)^2 * (3:ℝ)^2 * (5:ℝ)^2) ((21212/3125):ℝ) ((13/900):ℝ) 8 ((68023947/10000000):ℝ)
      (by positivity) (by norm_num) (by norm_num) hlogc ?_
    norm_num [Finset.sum_range_succ]
  have hlogc2 : ((8958797/5000000):ℝ) ≤ Real.log ((2:ℝ)^1 * (3:ℝ)^1 * (5:ℝ)^0) := by apply log_smooth_le; norm_num
  have hLL : ((191513/100000):ℝ) ≤ Real.log ((21212/3125):ℝ) := by
    refine log_lo_series ((21212/3125):ℝ) ((2:ℝ)^1 * (3:ℝ)^1 * (5:ℝ)^0) ((191513/100000):ℝ) ((-1231/9375):ℝ) 8 ((8958797/5000000):ℝ)
      (by positivity) (by norm_num) (by norm_num) hlogc2 ?_
    norm_num [Finset.sum_range_succ]
  have hsu : Real.sqrt (887:ℝ) ≤ ((595651/20000):ℝ) := by rw [Real.sqrt_le_iff]; constructor <;> norm_num
  have hLB := F_lower_of (887:ℝ) ((21212/3125):ℝ) ((191513/100000):ℝ) ((595651/20000):ℝ) ((2747/1250):ℝ)
    (by norm_num) (by norm_num) hloglo hLL hsu (by norm_num)
  have hR : ((2195143:ℝ)/1000000) ≤ ((2747/1250):ℝ) := by norm_num
  have hmono := F_mono (887:ℝ) x (by norm_num) hx1 hx2657
  linarith

private lemma block_18 (L : List ℕ)
    (hLprime : ∀ p ∈ L, p.Prime) (hLnd : L.Nodup)
    (hLmem : ∀ p, p.Prime → p ≤ 2657 → p ∈ L)
    (hSint : ((L.filter (fun p => decide (p ≤ 1068))).map (fun p => 1000000 / p + 1)).sum = 2208809)
    (x : ℝ) (hx1 : (983:ℝ) ≤ x) (hx2 : x < ((1069:ℕ):ℝ)) :
    (∑ p ∈ Nat.primesLE ⌊x⌋₊, (1:ℝ)/p) ≤
      Real.log (Real.log x) + 1/4 + (3*Real.log x+4)/(8*π*Real.sqrt x) := by
  have hx2657 : x ≤ 2657 := by
    have hx2' : x < ((1069:ℕ):ℝ) := hx2
    norm_num at hx2'; linarith
  have hfloor : ⌊x⌋₊ ≤ 1068 := by
    have hlt : ⌊x⌋₊ < 1069 := by
      by_contra h; have : ((1069:ℕ) : ℝ) ≤ (⌊x⌋₊ : ℝ) := by exact_mod_cast le_of_not_gt h
      have hxle : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le (by linarith)
      have hxb : x < ((1069:ℕ) : ℝ) := hx2
      linarith
    omega
  have hS : (∑ p ∈ Nat.primesLE ⌊x⌋₊, (1:ℝ)/p) ≤ ((2208809:ℝ)/1000000) := by
    have h := sum_primesLE_le_list ⌊x⌋₊ 1068 1000000 L hLprime hLnd
      (fun p hp hple => hLmem p hp (by omega)) hfloor (by norm_num) hSint
    simpa using h
  have hlogc : ((34396779/5000000):ℝ) ≤ Real.log ((2:ℝ)^2 * (3:ℝ)^5 * (5:ℝ)^0) := by apply log_smooth_le; norm_num
  have hloglo : ((34453/5000):ℝ) ≤ Real.log (983:ℝ) := by
    refine log_lo_series (983:ℝ) ((2:ℝ)^2 * (3:ℝ)^5 * (5:ℝ)^0) ((34453/5000):ℝ) ((-11/972):ℝ) 8 ((34396779/5000000):ℝ)
      (by positivity) (by norm_num) (by norm_num) hlogc ?_
    norm_num [Finset.sum_range_succ]
  have hlogc2 : ((8958797/5000000):ℝ) ≤ Real.log ((2:ℝ)^1 * (3:ℝ)^1 * (5:ℝ)^0) := by apply log_smooth_le; norm_num
  have hLL : ((38603/20000):ℝ) ≤ Real.log ((34453/5000):ℝ) := by
    refine log_lo_series ((34453/5000):ℝ) ((2:ℝ)^1 * (3:ℝ)^1 * (5:ℝ)^0) ((38603/20000):ℝ) ((-4453/30000):ℝ) 8 ((8958797/5000000):ℝ)
      (by positivity) (by norm_num) (by norm_num) hlogc2 ?_
    norm_num [Finset.sum_range_succ]
  have hsu : Real.sqrt (983:ℝ) ≤ ((783821/25000):ℝ) := by rw [Real.sqrt_le_iff]; constructor <;> norm_num
  have hLB := F_lower_of (983:ℝ) ((34453/5000):ℝ) ((38603/20000):ℝ) ((783821/25000):ℝ) ((11057/5000):ℝ)
    (by norm_num) (by norm_num) hloglo hLL hsu (by norm_num)
  have hR : ((2208809:ℝ)/1000000) ≤ ((11057/5000):ℝ) := by norm_num
  have hmono := F_mono (983:ℝ) x (by norm_num) hx1 hx2657
  linarith

private lemma block_19 (L : List ℕ)
    (hLprime : ∀ p ∈ L, p.Prime) (hLnd : L.Nodup)
    (hLmem : ∀ p, p.Prime → p ≤ 2657 → p ∈ L)
    (hSint : ((L.filter (fun p => decide (p ≤ 1170))).map (fun p => 1000000 / p + 1)).sum = 2220488)
    (x : ℝ) (hx1 : (1069:ℝ) ≤ x) (hx2 : x < ((1171:ℕ):ℝ)) :
    (∑ p ∈ Nat.primesLE ⌊x⌋₊, (1:ℝ)/p) ≤
      Real.log (Real.log x) + 1/4 + (3*Real.log x+4)/(8*π*Real.sqrt x) := by
  have hx2657 : x ≤ 2657 := by
    have hx2' : x < ((1171:ℕ):ℝ) := hx2
    norm_num at hx2'; linarith
  have hfloor : ⌊x⌋₊ ≤ 1170 := by
    have hlt : ⌊x⌋₊ < 1171 := by
      by_contra h; have : ((1171:ℕ) : ℝ) ≤ (⌊x⌋₊ : ℝ) := by exact_mod_cast le_of_not_gt h
      have hxle : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le (by linarith)
      have hxb : x < ((1171:ℕ) : ℝ) := hx2
      linarith
    omega
  have hS : (∑ p ∈ Nat.primesLE ⌊x⌋₊, (1:ℝ)/p) ≤ ((2220488:ℝ)/1000000) := by
    have h := sum_primesLE_le_list ⌊x⌋₊ 1170 1000000 L hLprime hLnd
      (fun p hp hple => hLmem p hp (by omega)) hfloor (by norm_num) hSint
    simpa using h
  have hlogc : ((69847163/10000000):ℝ) ≤ Real.log ((2:ℝ)^3 * (3:ℝ)^3 * (5:ℝ)^1) := by apply log_smooth_le; norm_num
  have hloglo : ((697447/100000):ℝ) ≤ Real.log (1069:ℝ) := by
    refine log_lo_series (1069:ℝ) ((2:ℝ)^3 * (3:ℝ)^3 * (5:ℝ)^1) ((697447/100000):ℝ) ((11/1080):ℝ) 8 ((69847163/10000000):ℝ)
      (by positivity) (by norm_num) (by norm_num) hlogc ?_
    norm_num [Finset.sum_range_succ]
  have hlogc2 : ((4158883/2000000):ℝ) ≤ Real.log ((2:ℝ)^3 * (3:ℝ)^0 * (5:ℝ)^0) := by apply log_smooth_le; norm_num
  have hLL : ((7769/4000):ℝ) ≤ Real.log ((697447/100000):ℝ) := by
    refine log_lo_series ((697447/100000):ℝ) ((2:ℝ)^3 * (3:ℝ)^0 * (5:ℝ)^0) ((7769/4000):ℝ) ((102553/800000):ℝ) 8 ((4158883/2000000):ℝ)
      (by positivity) (by norm_num) (by norm_num) hlogc2 ?_
    norm_num [Finset.sum_range_succ]
  have hsu : Real.sqrt (1069:ℝ) ≤ ((3269557/100000):ℝ) := by rw [Real.sqrt_le_iff]; constructor <;> norm_num
  have hLB := F_lower_of (1069:ℝ) ((697447/100000):ℝ) ((7769/4000):ℝ) ((3269557/100000):ℝ) ((889/400):ℝ)
    (by norm_num) (by norm_num) hloglo hLL hsu (by norm_num)
  have hR : ((2220488:ℝ)/1000000) ≤ ((889/400):ℝ) := by norm_num
  have hmono := F_mono (1069:ℝ) x (by norm_num) hx1 hx2657
  linarith

private lemma block_20 (L : List ℕ)
    (hLprime : ∀ p ∈ L, p.Prime) (hLnd : L.Nodup)
    (hLmem : ∀ p, p.Prime → p ≤ 2657 → p ∈ L)
    (hSint : ((L.filter (fun p => decide (p ≤ 1278))).map (fun p => 1000000 / p + 1)).sum = 2231985)
    (x : ℝ) (hx1 : (1171:ℝ) ≤ x) (hx2 : x < ((1279:ℕ):ℝ)) :
    (∑ p ∈ Nat.primesLE ⌊x⌋₊, (1:ℝ)/p) ≤
      Real.log (Real.log x) + 1/4 + (3*Real.log x+4)/(8*π*Real.sqrt x) := by
  have hx2657 : x ≤ 2657 := by
    have hx2' : x < ((1279:ℕ):ℝ) := hx2
    norm_num at hx2'; linarith
  have hfloor : ⌊x⌋₊ ≤ 1278 := by
    have hlt : ⌊x⌋₊ < 1279 := by
      by_contra h; have : ((1279:ℕ) : ℝ) ≤ (⌊x⌋₊ : ℝ) := by exact_mod_cast le_of_not_gt h
      have hxle : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le (by linarith)
      have hxb : x < ((1279:ℕ) : ℝ) := hx2
      linarith
    omega
  have hS : (∑ p ∈ Nat.primesLE ⌊x⌋₊, (1:ℝ)/p) ≤ ((2231985:ℝ)/1000000) := by
    have h := sum_primesLE_le_list ⌊x⌋₊ 1278 1000000 L hLprime hLnd
      (fun p hp hple => hLmem p hp (by omega)) hfloor (by norm_num) hSint
    simpa using h
  have hlogc : ((17623137/2500000):ℝ) ≤ Real.log ((2:ℝ)^7 * (3:ℝ)^2 * (5:ℝ)^0) := by apply log_smooth_le; norm_num
  have hloglo : ((706561/100000):ℝ) ≤ Real.log (1171:ℝ) := by
    refine log_lo_series (1171:ℝ) ((2:ℝ)^7 * (3:ℝ)^2 * (5:ℝ)^0) ((706561/100000):ℝ) ((-19/1152):ℝ) 8 ((17623137/2500000):ℝ)
      (by positivity) (by norm_num) (by norm_num) hlogc ?_
    norm_num [Finset.sum_range_succ]
  have hlogc2 : ((4158883/2000000):ℝ) ≤ Real.log ((2:ℝ)^3 * (3:ℝ)^0 * (5:ℝ)^0) := by apply log_smooth_le; norm_num
  have hLL : ((195523/100000):ℝ) ≤ Real.log ((706561/100000):ℝ) := by
    refine log_lo_series ((706561/100000):ℝ) ((2:ℝ)^3 * (3:ℝ)^0 * (5:ℝ)^0) ((195523/100000):ℝ) ((93439/800000):ℝ) 8 ((4158883/2000000):ℝ)
      (by positivity) (by norm_num) (by norm_num) hlogc2 ?_
    norm_num [Finset.sum_range_succ]
  have hsu : Real.sqrt (1171:ℝ) ≤ ((855497/25000):ℝ) := by rw [Real.sqrt_le_iff]; constructor <;> norm_num
  have hLB := F_lower_of (1171:ℝ) ((706561/100000):ℝ) ((195523/100000):ℝ) ((855497/25000):ℝ) ((4469/2000):ℝ)
    (by norm_num) (by norm_num) hloglo hLL hsu (by norm_num)
  have hR : ((2231985:ℝ)/1000000) ≤ ((4469/2000):ℝ) := by norm_num
  have hmono := F_mono (1171:ℝ) x (by norm_num) hx1 hx2657
  linarith

private lemma block_21 (L : List ℕ)
    (hLprime : ∀ p ∈ L, p.Prime) (hLnd : L.Nodup)
    (hLmem : ∀ p, p.Prime → p ≤ 2657 → p ∈ L)
    (hSint : ((L.filter (fun p => decide (p ≤ 1398))).map (fun p => 1000000 / p + 1)).sum = 2243365)
    (x : ℝ) (hx1 : (1279:ℝ) ≤ x) (hx2 : x < ((1399:ℕ):ℝ)) :
    (∑ p ∈ Nat.primesLE ⌊x⌋₊, (1:ℝ)/p) ≤
      Real.log (Real.log x) + 1/4 + (3*Real.log x+4)/(8*π*Real.sqrt x) := by
  have hx2657 : x ≤ 2657 := by
    have hx2' : x < ((1399:ℕ):ℝ) := hx2
    norm_num at hx2'; linarith
  have hfloor : ⌊x⌋₊ ≤ 1398 := by
    have hlt : ⌊x⌋₊ < 1399 := by
      by_contra h; have : ((1399:ℕ) : ℝ) ≤ (⌊x⌋₊ : ℝ) := by exact_mod_cast le_of_not_gt h
      have hxle : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le (by linarith)
      have hxb : x < ((1399:ℕ) : ℝ) := hx2
      linarith
    omega
  have hS : (∑ p ∈ Nat.primesLE ⌊x⌋₊, (1:ℝ)/p) ≤ ((2243365:ℝ)/1000000) := by
    have h := sum_primesLE_le_list ⌊x⌋₊ 1398 1000000 L hLprime hLnd
      (fun p hp hple => hLmem p hp (by omega)) hfloor (by norm_num) hSint
    simpa using h
  have hlogc : ((71546153/10000000):ℝ) ≤ Real.log ((2:ℝ)^8 * (3:ℝ)^0 * (5:ℝ)^1) := by apply log_smooth_le; norm_num
  have hloglo : ((715383/100000):ℝ) ≤ Real.log (1279:ℝ) := by
    refine log_lo_series (1279:ℝ) ((2:ℝ)^8 * (3:ℝ)^0 * (5:ℝ)^1) ((715383/100000):ℝ) ((1/1280):ℝ) 8 ((71546153/10000000):ℝ)
      (by positivity) (by norm_num) (by norm_num) hlogc ?_
    norm_num [Finset.sum_range_succ]
  have hlogc2 : ((4158883/2000000):ℝ) ≤ Real.log ((2:ℝ)^3 * (3:ℝ)^0 * (5:ℝ)^0) := by apply log_smooth_le; norm_num
  have hLL : ((49191/25000):ℝ) ≤ Real.log ((715383/100000):ℝ) := by
    refine log_lo_series ((715383/100000):ℝ) ((2:ℝ)^3 * (3:ℝ)^0 * (5:ℝ)^0) ((49191/25000):ℝ) ((84617/800000):ℝ) 8 ((4158883/2000000):ℝ)
      (by positivity) (by norm_num) (by norm_num) hlogc2 ?_
    norm_num [Finset.sum_range_succ]
  have hsu : Real.sqrt (1279:ℝ) ≤ ((3576311/100000):ℝ) := by rw [Real.sqrt_le_iff]; constructor <;> norm_num
  have hLB := F_lower_of (1279:ℝ) ((715383/100000):ℝ) ((49191/25000):ℝ) ((3576311/100000):ℝ) ((22459/10000):ℝ)
    (by norm_num) (by norm_num) hloglo hLL hsu (by norm_num)
  have hR : ((2243365:ℝ)/1000000) ≤ ((22459/10000):ℝ) := by norm_num
  have hmono := F_mono (1279:ℝ) x (by norm_num) hx1 hx2657
  linarith

private lemma block_22 (L : List ℕ)
    (hLprime : ∀ p ∈ L, p.Prime) (hLnd : L.Nodup)
    (hLmem : ∀ p, p.Prime → p ≤ 2657 → p ∈ L)
    (hSint : ((L.filter (fun p => decide (p ≤ 1498))).map (fun p => 1000000 / p + 1)).sum = 2255090)
    (x : ℝ) (hx1 : (1399:ℝ) ≤ x) (hx2 : x < ((1499:ℕ):ℝ)) :
    (∑ p ∈ Nat.primesLE ⌊x⌋₊, (1:ℝ)/p) ≤
      Real.log (Real.log x) + 1/4 + (3*Real.log x+4)/(8*π*Real.sqrt x) := by
  have hx2657 : x ≤ 2657 := by
    have hx2' : x < ((1499:ℕ):ℝ) := hx2
    norm_num at hx2'; linarith
  have hfloor : ⌊x⌋₊ ≤ 1498 := by
    have hlt : ⌊x⌋₊ < 1499 := by
      by_contra h; have : ((1499:ℕ) : ℝ) ≤ (⌊x⌋₊ : ℝ) := by exact_mod_cast le_of_not_gt h
      have hxle : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le (by linarith)
      have hxb : x < ((1499:ℕ) : ℝ) := hx2
      linarith
    omega
  have hS : (∑ p ∈ Nat.primesLE ⌊x⌋₊, (1:ℝ)/p) ≤ ((2255090:ℝ)/1000000) := by
    have h := sum_primesLE_le_list ⌊x⌋₊ 1498 1000000 L hLprime hLnd
      (fun p hp hple => hLmem p hp (by omega)) hfloor (by norm_num) hSint
    simpa using h
  have hlogc : ((72723983/10000000):ℝ) ≤ Real.log ((2:ℝ)^5 * (3:ℝ)^2 * (5:ℝ)^1) := by apply log_smooth_le; norm_num
  have hloglo : ((724351/100000):ℝ) ≤ Real.log (1399:ℝ) := by
    refine log_lo_series (1399:ℝ) ((2:ℝ)^5 * (3:ℝ)^2 * (5:ℝ)^1) ((724351/100000):ℝ) ((41/1440):ℝ) 8 ((72723983/10000000):ℝ)
      (by positivity) (by norm_num) (by norm_num) hlogc ?_
    norm_num [Finset.sum_range_succ]
  have hlogc2 : ((4158883/2000000):ℝ) ≤ Real.log ((2:ℝ)^3 * (3:ℝ)^0 * (5:ℝ)^0) := by apply log_smooth_le; norm_num
  have hLL : ((19801/10000):ℝ) ≤ Real.log ((724351/100000):ℝ) := by
    refine log_lo_series ((724351/100000):ℝ) ((2:ℝ)^3 * (3:ℝ)^0 * (5:ℝ)^0) ((19801/10000):ℝ) ((75649/800000):ℝ) 8 ((4158883/2000000):ℝ)
      (by positivity) (by norm_num) (by norm_num) hlogc2 ?_
    norm_num [Finset.sum_range_succ]
  have hsu : Real.sqrt (1399:ℝ) ≤ ((3740321/100000):ℝ) := by rw [Real.sqrt_le_iff]; constructor <;> norm_num
  have hLB := F_lower_of (1399:ℝ) ((724351/100000):ℝ) ((19801/10000):ℝ) ((3740321/100000):ℝ) ((11287/5000):ℝ)
    (by norm_num) (by norm_num) hloglo hLL hsu (by norm_num)
  have hR : ((2255090:ℝ)/1000000) ≤ ((11287/5000):ℝ) := by norm_num
  have hmono := F_mono (1399:ℝ) x (by norm_num) hx1 hx2657
  linarith

private lemma block_23 (L : List ℕ)
    (hLprime : ∀ p ∈ L, p.Prime) (hLnd : L.Nodup)
    (hLmem : ∀ p, p.Prime → p ≤ 2657 → p ∈ L)
    (hSint : ((L.filter (fun p => decide (p ≤ 1606))).map (fun p => 1000000 / p + 1)).sum = 2264106)
    (x : ℝ) (hx1 : (1499:ℝ) ≤ x) (hx2 : x < ((1607:ℕ):ℝ)) :
    (∑ p ∈ Nat.primesLE ⌊x⌋₊, (1:ℝ)/p) ≤
      Real.log (Real.log x) + 1/4 + (3*Real.log x+4)/(8*π*Real.sqrt x) := by
  have hx2657 : x ≤ 2657 := by
    have hx2' : x < ((1607:ℕ):ℝ) := hx2
    norm_num at hx2'; linarith
  have hfloor : ⌊x⌋₊ ≤ 1606 := by
    have hlt : ⌊x⌋₊ < 1607 := by
      by_contra h; have : ((1607:ℕ) : ℝ) ≤ (⌊x⌋₊ : ℝ) := by exact_mod_cast le_of_not_gt h
      have hxle : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le (by linarith)
      have hxb : x < ((1607:ℕ) : ℝ) := hx2
      linarith
    omega
  have hS : (∑ p ∈ Nat.primesLE ⌊x⌋₊, (1:ℝ)/p) ≤ ((2264106:ℝ)/1000000) := by
    have h := sum_primesLE_le_list ⌊x⌋₊ 1606 1000000 L hLprime hLnd
      (fun p hp hple => hLmem p hp (by omega)) hfloor (by norm_num) hSint
    simpa using h
  have hlogc : ((73132203/10000000):ℝ) ≤ Real.log ((2:ℝ)^2 * (3:ℝ)^1 * (5:ℝ)^3) := by apply log_smooth_le; norm_num
  have hloglo : ((146251/20000):ℝ) ≤ Real.log (1499:ℝ) := by
    refine log_lo_series (1499:ℝ) ((2:ℝ)^2 * (3:ℝ)^1 * (5:ℝ)^3) ((146251/20000):ℝ) ((1/1500):ℝ) 8 ((73132203/10000000):ℝ)
      (by positivity) (by norm_num) (by norm_num) hlogc ?_
    norm_num [Finset.sum_range_succ]
  have hlogc2 : ((4158883/2000000):ℝ) ≤ Real.log ((2:ℝ)^3 * (3:ℝ)^0 * (5:ℝ)^0) := by apply log_smooth_le; norm_num
  have hLL : ((198959/100000):ℝ) ≤ Real.log ((146251/20000):ℝ) := by
    refine log_lo_series ((146251/20000):ℝ) ((2:ℝ)^3 * (3:ℝ)^0 * (5:ℝ)^0) ((198959/100000):ℝ) ((13749/160000):ℝ) 8 ((4158883/2000000):ℝ)
      (by positivity) (by norm_num) (by norm_num) hlogc2 ?_
    norm_num [Finset.sum_range_succ]
  have hsu : Real.sqrt (1499:ℝ) ≤ ((3871693/100000):ℝ) := by rw [Real.sqrt_le_iff]; constructor <;> norm_num
  have hLB := F_lower_of (1499:ℝ) ((146251/20000):ℝ) ((198959/100000):ℝ) ((3871693/100000):ℝ) ((11331/5000):ℝ)
    (by norm_num) (by norm_num) hloglo hLL hsu (by norm_num)
  have hR : ((2264106:ℝ)/1000000) ≤ ((11331/5000):ℝ) := by norm_num
  have hmono := F_mono (1499:ℝ) x (by norm_num) hx1 hx2657
  linarith

private lemma block_24 (L : List ℕ)
    (hLprime : ∀ p ∈ L, p.Prime) (hLnd : L.Nodup)
    (hLmem : ∀ p, p.Prime → p ≤ 2657 → p ∈ L)
    (hSint : ((L.filter (fun p => decide (p ≤ 1708))).map (fun p => 1000000 / p + 1)).sum = 2272608)
    (x : ℝ) (hx1 : (1607:ℝ) ≤ x) (hx2 : x < ((1709:ℕ):ℝ)) :
    (∑ p ∈ Nat.primesLE ⌊x⌋₊, (1:ℝ)/p) ≤
      Real.log (Real.log x) + 1/4 + (3*Real.log x+4)/(8*π*Real.sqrt x) := by
  have hx2657 : x ≤ 2657 := by
    have hx2' : x < ((1709:ℕ):ℝ) := hx2
    norm_num at hx2'; linarith
  have hfloor : ⌊x⌋₊ ≤ 1708 := by
    have hlt : ⌊x⌋₊ < 1709 := by
      by_contra h; have : ((1709:ℕ) : ℝ) ≤ (⌊x⌋₊ : ℝ) := by exact_mod_cast le_of_not_gt h
      have hxle : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le (by linarith)
      have hxb : x < ((1709:ℕ) : ℝ) := hx2
      linarith
    omega
  have hS : (∑ p ∈ Nat.primesLE ⌊x⌋₊, (1:ℝ)/p) ≤ ((2272608:ℝ)/1000000) := by
    have h := sum_primesLE_le_list ⌊x⌋₊ 1708 1000000 L hLprime hLnd
      (fun p hp hple => hLmem p hp (by omega)) hfloor (by norm_num) hSint
    simpa using h
  have hlogc : ((73777589/10000000):ℝ) ≤ Real.log ((2:ℝ)^6 * (3:ℝ)^0 * (5:ℝ)^2) := by apply log_smooth_le; norm_num
  have hloglo : ((184553/25000):ℝ) ≤ Real.log (1607:ℝ) := by
    refine log_lo_series (1607:ℝ) ((2:ℝ)^6 * (3:ℝ)^0 * (5:ℝ)^2) ((184553/25000):ℝ) ((-7/1600):ℝ) 8 ((73777589/10000000):ℝ)
      (by positivity) (by norm_num) (by norm_num) hlogc ?_
    norm_num [Finset.sum_range_succ]
  have hlogc2 : ((4158883/2000000):ℝ) ≤ Real.log ((2:ℝ)^3 * (3:ℝ)^0 * (5:ℝ)^0) := by apply log_smooth_le; norm_num
  have hLL : ((99953/50000):ℝ) ≤ Real.log ((184553/25000):ℝ) := by
    refine log_lo_series ((184553/25000):ℝ) ((2:ℝ)^3 * (3:ℝ)^0 * (5:ℝ)^0) ((99953/50000):ℝ) ((15447/200000):ℝ) 8 ((4158883/2000000):ℝ)
      (by positivity) (by norm_num) (by norm_num) hlogc2 ?_
    norm_num [Finset.sum_range_succ]
  have hsu : Real.sqrt (1607:ℝ) ≤ ((4008741/100000):ℝ) := by rw [Real.sqrt_le_iff]; constructor <;> norm_num
  have hLB := F_lower_of (1607:ℝ) ((184553/25000):ℝ) ((99953/50000):ℝ) ((4008741/100000):ℝ) ((91/40):ℝ)
    (by norm_num) (by norm_num) hloglo hLL hsu (by norm_num)
  have hR : ((2272608:ℝ)/1000000) ≤ ((91/40):ℝ) := by norm_num
  have hmono := F_mono (1607:ℝ) x (by norm_num) hx1 hx2657
  linarith

private lemma block_25 (L : List ℕ)
    (hLprime : ∀ p ∈ L, p.Prime) (hLnd : L.Nodup)
    (hLmem : ∀ p, p.Prime → p ≤ 2657 → p ∈ L)
    (hSint : ((L.filter (fun p => decide (p ≤ 1822))).map (fun p => 1000000 / p + 1)).sum = 2280575)
    (x : ℝ) (hx1 : (1709:ℝ) ≤ x) (hx2 : x < ((1823:ℕ):ℝ)) :
    (∑ p ∈ Nat.primesLE ⌊x⌋₊, (1:ℝ)/p) ≤
      Real.log (Real.log x) + 1/4 + (3*Real.log x+4)/(8*π*Real.sqrt x) := by
  have hx2657 : x ≤ 2657 := by
    have hx2' : x < ((1823:ℕ):ℝ) := hx2
    norm_num at hx2'; linarith
  have hfloor : ⌊x⌋₊ ≤ 1822 := by
    have hlt : ⌊x⌋₊ < 1823 := by
      by_contra h; have : ((1823:ℕ) : ℝ) ≤ (⌊x⌋₊ : ℝ) := by exact_mod_cast le_of_not_gt h
      have hxle : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le (by linarith)
      have hxb : x < ((1823:ℕ) : ℝ) := hx2
      linarith
    omega
  have hS : (∑ p ∈ Nat.primesLE ⌊x⌋₊, (1:ℝ)/p) ≤ ((2280575:ℝ)/1000000) := by
    have h := sum_primesLE_le_list ⌊x⌋₊ 1822 1000000 L hLprime hLnd
      (fun p hp hple => hLmem p hp (by omega)) hfloor (by norm_num) hSint
    simpa using h
  have hlogc : ((74547199/10000000):ℝ) ≤ Real.log ((2:ℝ)^6 * (3:ℝ)^3 * (5:ℝ)^0) := by apply log_smooth_le; norm_num
  have hloglo : ((372183/50000):ℝ) ≤ Real.log (1709:ℝ) := by
    refine log_lo_series (1709:ℝ) ((2:ℝ)^6 * (3:ℝ)^3 * (5:ℝ)^0) ((372183/50000):ℝ) ((19/1728):ℝ) 8 ((74547199/10000000):ℝ)
      (by positivity) (by norm_num) (by norm_num) hlogc ?_
    norm_num [Finset.sum_range_succ]
  have hlogc2 : ((4158883/2000000):ℝ) ≤ Real.log ((2:ℝ)^3 * (3:ℝ)^0 * (5:ℝ)^0) := by apply log_smooth_le; norm_num
  have hLL : ((6273/3125):ℝ) ≤ Real.log ((372183/50000):ℝ) := by
    refine log_lo_series ((372183/50000):ℝ) ((2:ℝ)^3 * (3:ℝ)^0 * (5:ℝ)^0) ((6273/3125):ℝ) ((27817/400000):ℝ) 8 ((4158883/2000000):ℝ)
      (by positivity) (by norm_num) (by norm_num) hlogc2 ?_
    norm_num [Finset.sum_range_succ]
  have hsu : Real.sqrt (1709:ℝ) ≤ ((2067003/50000):ℝ) := by rw [Real.sqrt_le_iff]; constructor <;> norm_num
  have hLB := F_lower_of (1709:ℝ) ((372183/50000):ℝ) ((6273/3125):ℝ) ((2067003/50000):ℝ) ((22827/10000):ℝ)
    (by norm_num) (by norm_num) hloglo hLL hsu (by norm_num)
  have hR : ((2280575:ℝ)/1000000) ≤ ((22827/10000):ℝ) := by norm_num
  have hmono := F_mono (1709:ℝ) x (by norm_num) hx1 hx2657
  linarith

private lemma block_26 (L : List ℕ)
    (hLprime : ∀ p ∈ L, p.Prime) (hLnd : L.Nodup)
    (hLmem : ∀ p, p.Prime → p ≤ 2657 → p ∈ L)
    (hSint : ((L.filter (fun p => decide (p ≤ 1948))).map (fun p => 1000000 / p + 1)).sum = 2288563)
    (x : ℝ) (hx1 : (1823:ℝ) ≤ x) (hx2 : x < ((1949:ℕ):ℝ)) :
    (∑ p ∈ Nat.primesLE ⌊x⌋₊, (1:ℝ)/p) ≤
      Real.log (Real.log x) + 1/4 + (3*Real.log x+4)/(8*π*Real.sqrt x) := by
  have hx2657 : x ≤ 2657 := by
    have hx2' : x < ((1949:ℕ):ℝ) := hx2
    norm_num at hx2'; linarith
  have hfloor : ⌊x⌋₊ ≤ 1948 := by
    have hlt : ⌊x⌋₊ < 1949 := by
      by_contra h; have : ((1949:ℕ) : ℝ) ≤ (⌊x⌋₊ : ℝ) := by exact_mod_cast le_of_not_gt h
      have hxle : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le (by linarith)
      have hxb : x < ((1949:ℕ) : ℝ) := hx2
      linarith
    omega
  have hS : (∑ p ∈ Nat.primesLE ⌊x⌋₊, (1:ℝ)/p) ≤ ((2288563:ℝ)/1000000) := by
    have h := sum_primesLE_le_list ⌊x⌋₊ 1948 1000000 L hLprime hLnd
      (fun p hp hple => hLmem p hp (by omega)) hfloor (by norm_num) hSint
    simpa using h
  have hlogc : ((74955419/10000000):ℝ) ≤ Real.log ((2:ℝ)^3 * (3:ℝ)^2 * (5:ℝ)^2) := by apply log_smooth_le; norm_num
  have hloglo : ((750823/100000):ℝ) ≤ Real.log (1823:ℝ) := by
    refine log_lo_series (1823:ℝ) ((2:ℝ)^3 * (3:ℝ)^2 * (5:ℝ)^2) ((750823/100000):ℝ) ((-23/1800):ℝ) 8 ((74955419/10000000):ℝ)
      (by positivity) (by norm_num) (by norm_num) hlogc ?_
    norm_num [Finset.sum_range_succ]
  have hlogc2 : ((4158883/2000000):ℝ) ≤ Real.log ((2:ℝ)^3 * (3:ℝ)^0 * (5:ℝ)^0) := by apply log_smooth_le; norm_num
  have hLL : ((201599/100000):ℝ) ≤ Real.log ((750823/100000):ℝ) := by
    refine log_lo_series ((750823/100000):ℝ) ((2:ℝ)^3 * (3:ℝ)^0 * (5:ℝ)^0) ((201599/100000):ℝ) ((49177/800000):ℝ) 8 ((4158883/2000000):ℝ)
      (by positivity) (by norm_num) (by norm_num) hlogc2 ?_
    norm_num [Finset.sum_range_succ]
  have hsu : Real.sqrt (1823:ℝ) ≤ ((4269661/100000):ℝ) := by rw [Real.sqrt_le_iff]; constructor <;> norm_num
  have hLB := F_lower_of (1823:ℝ) ((750823/100000):ℝ) ((201599/100000):ℝ) ((4269661/100000):ℝ) ((22907/10000):ℝ)
    (by norm_num) (by norm_num) hloglo hLL hsu (by norm_num)
  have hR : ((2288563:ℝ)/1000000) ≤ ((22907/10000):ℝ) := by norm_num
  have hmono := F_mono (1823:ℝ) x (by norm_num) hx1 hx2657
  linarith

private lemma block_27 (L : List ℕ)
    (hLprime : ∀ p ∈ L, p.Prime) (hLnd : L.Nodup)
    (hLmem : ∀ p, p.Prime → p ≤ 2657 → p ∈ L)
    (hSint : ((L.filter (fun p => decide (p ≤ 2068))).map (fun p => 1000000 / p + 1)).sum = 2296556)
    (x : ℝ) (hx1 : (1949:ℝ) ≤ x) (hx2 : x < ((2069:ℕ):ℝ)) :
    (∑ p ∈ Nat.primesLE ⌊x⌋₊, (1:ℝ)/p) ≤
      Real.log (Real.log x) + 1/4 + (3*Real.log x+4)/(8*π*Real.sqrt x) := by
  have hx2657 : x ≤ 2657 := by
    have hx2' : x < ((2069:ℕ):ℝ) := hx2
    norm_num at hx2'; linarith
  have hfloor : ⌊x⌋₊ ≤ 2068 := by
    have hlt : ⌊x⌋₊ < 2069 := by
      by_contra h; have : ((2069:ℕ) : ℝ) ≤ (⌊x⌋₊ : ℝ) := by exact_mod_cast le_of_not_gt h
      have hxle : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le (by linarith)
      have hxb : x < ((2069:ℕ) : ℝ) := hx2
      linarith
    omega
  have hS : (∑ p ∈ Nat.primesLE ⌊x⌋₊, (1:ℝ)/p) ≤ ((2296556:ℝ)/1000000) := by
    have h := sum_primesLE_le_list ⌊x⌋₊ 2068 1000000 L hLprime hLnd
      (fun p hp hple => hLmem p hp (by omega)) hfloor (by norm_num) hSint
    simpa using h
  have hlogc : ((75725029/10000000):ℝ) ≤ Real.log ((2:ℝ)^3 * (3:ℝ)^5 * (5:ℝ)^0) := by apply log_smooth_le; norm_num
  have hloglo : ((757507/100000):ℝ) ≤ Real.log (1949:ℝ) := by
    refine log_lo_series (1949:ℝ) ((2:ℝ)^3 * (3:ℝ)^5 * (5:ℝ)^0) ((757507/100000):ℝ) ((-5/1944):ℝ) 8 ((75725029/10000000):ℝ)
      (by positivity) (by norm_num) (by norm_num) hlogc ?_
    norm_num [Finset.sum_range_succ]
  have hlogc2 : ((4158883/2000000):ℝ) ≤ Real.log ((2:ℝ)^3 * (3:ℝ)^0 * (5:ℝ)^0) := by apply log_smooth_le; norm_num
  have hLL : ((101243/50000):ℝ) ≤ Real.log ((757507/100000):ℝ) := by
    refine log_lo_series ((757507/100000):ℝ) ((2:ℝ)^3 * (3:ℝ)^0 * (5:ℝ)^0) ((101243/50000):ℝ) ((42493/800000):ℝ) 8 ((4158883/2000000):ℝ)
      (by positivity) (by norm_num) (by norm_num) hlogc2 ?_
    norm_num [Finset.sum_range_succ]
  have hsu : Real.sqrt (1949:ℝ) ≤ ((4414749/100000):ℝ) := by rw [Real.sqrt_le_iff]; constructor <;> norm_num
  have hLB := F_lower_of (1949:ℝ) ((757507/100000):ℝ) ((101243/50000):ℝ) ((4414749/100000):ℝ) ((22989/10000):ℝ)
    (by norm_num) (by norm_num) hloglo hLL hsu (by norm_num)
  have hR : ((2296556:ℝ)/1000000) ≤ ((22989/10000):ℝ) := by norm_num
  have hmono := F_mono (1949:ℝ) x (by norm_num) hx1 hx2657
  linarith

private lemma block_28 (L : List ℕ)
    (hLprime : ∀ p ∈ L, p.Prime) (hLnd : L.Nodup)
    (hLmem : ∀ p, p.Prime → p ≤ 2657 → p ∈ L)
    (hSint : ((L.filter (fun p => decide (p ≤ 2202))).map (fun p => 1000000 / p + 1)).sum = 2304116)
    (x : ℝ) (hx1 : (2069:ℝ) ≤ x) (hx2 : x < ((2203:ℕ):ℝ)) :
    (∑ p ∈ Nat.primesLE ⌊x⌋₊, (1:ℝ)/p) ≤
      Real.log (Real.log x) + 1/4 + (3*Real.log x+4)/(8*π*Real.sqrt x) := by
  have hx2657 : x ≤ 2657 := by
    have hx2' : x < ((2203:ℕ):ℝ) := hx2
    norm_num at hx2'; linarith
  have hfloor : ⌊x⌋₊ ≤ 2202 := by
    have hlt : ⌊x⌋₊ < 2203 := by
      by_contra h; have : ((2203:ℕ) : ℝ) ≤ (⌊x⌋₊ : ℝ) := by exact_mod_cast le_of_not_gt h
      have hxle : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le (by linarith)
      have hxb : x < ((2203:ℕ) : ℝ) := hx2
      linarith
    omega
  have hS : (∑ p ∈ Nat.primesLE ⌊x⌋₊, (1:ℝ)/p) ≤ ((2304116:ℝ)/1000000) := by
    have h := sum_primesLE_le_list ⌊x⌋₊ 2202 1000000 L hLprime hLnd
      (fun p hp hple => hLmem p hp (by omega)) hfloor (by norm_num) hSint
    simpa using h
  have hlogc : ((76246189/10000000):ℝ) ≤ Real.log ((2:ℝ)^11 * (3:ℝ)^0 * (5:ℝ)^0) := by apply log_smooth_le; norm_num
  have hloglo : ((381741/50000):ℝ) ≤ Real.log (2069:ℝ) := by
    refine log_lo_series (2069:ℝ) ((2:ℝ)^11 * (3:ℝ)^0 * (5:ℝ)^0) ((381741/50000):ℝ) ((-21/2048):ℝ) 8 ((76246189/10000000):ℝ)
      (by positivity) (by norm_num) (by norm_num) hlogc ?_
    norm_num [Finset.sum_range_succ]
  have hlogc2 : ((4158883/2000000):ℝ) ≤ Real.log ((2:ℝ)^3 * (3:ℝ)^0 * (5:ℝ)^0) := by apply log_smooth_le; norm_num
  have hLL : ((203271/100000):ℝ) ≤ Real.log ((381741/50000):ℝ) := by
    refine log_lo_series ((381741/50000):ℝ) ((2:ℝ)^3 * (3:ℝ)^0 * (5:ℝ)^0) ((203271/100000):ℝ) ((18259/400000):ℝ) 8 ((4158883/2000000):ℝ)
      (by positivity) (by norm_num) (by norm_num) hlogc2 ?_
    norm_num [Finset.sum_range_succ]
  have hsu : Real.sqrt (2069:ℝ) ≤ ((4548627/100000):ℝ) := by rw [Real.sqrt_le_iff]; constructor <;> norm_num
  have hLB := F_lower_of (2069:ℝ) ((381741/50000):ℝ) ((203271/100000):ℝ) ((4548627/100000):ℝ) ((11531/5000):ℝ)
    (by norm_num) (by norm_num) hloglo hLL hsu (by norm_num)
  have hR : ((2304116:ℝ)/1000000) ≤ ((11531/5000):ℝ) := by norm_num
  have hmono := F_mono (2069:ℝ) x (by norm_num) hx1 hx2657
  linarith

private lemma block_29 (L : List ℕ)
    (hLprime : ∀ p ∈ L, p.Prime) (hLnd : L.Nodup)
    (hLmem : ∀ p, p.Prime → p ≤ 2657 → p ∈ L)
    (hSint : ((L.filter (fun p => decide (p ≤ 2332))).map (fun p => 1000000 / p + 1)).sum = 2311653)
    (x : ℝ) (hx1 : (2203:ℝ) ≤ x) (hx2 : x < ((2333:ℕ):ℝ)) :
    (∑ p ∈ Nat.primesLE ⌊x⌋₊, (1:ℝ)/p) ≤
      Real.log (Real.log x) + 1/4 + (3*Real.log x+4)/(8*π*Real.sqrt x) := by
  have hx2657 : x ≤ 2657 := by
    have hx2' : x < ((2333:ℕ):ℝ) := hx2
    norm_num at hx2'; linarith
  have hfloor : ⌊x⌋₊ ≤ 2332 := by
    have hlt : ⌊x⌋₊ < 2333 := by
      by_contra h; have : ((2333:ℕ) : ℝ) ≤ (⌊x⌋₊ : ℝ) := by exact_mod_cast le_of_not_gt h
      have hxle : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le (by linarith)
      have hxb : x < ((2333:ℕ) : ℝ) := hx2
      linarith
    omega
  have hS : (∑ p ∈ Nat.primesLE ⌊x⌋₊, (1:ℝ)/p) ≤ ((2311653:ℝ)/1000000) := by
    have h := sum_primesLE_le_list ⌊x⌋₊ 2332 1000000 L hLprime hLnd
      (fun p hp hple => hLmem p hp (by omega)) hfloor (by norm_num) hSint
    simpa using h
  have hlogc : ((3845143/500000):ℝ) ≤ Real.log ((2:ℝ)^0 * (3:ℝ)^7 * (5:ℝ)^0) := by apply log_smooth_le; norm_num
  have hloglo : ((769757/100000):ℝ) ≤ Real.log (2203:ℝ) := by
    refine log_lo_series (2203:ℝ) ((2:ℝ)^0 * (3:ℝ)^7 * (5:ℝ)^0) ((769757/100000):ℝ) ((-16/2187):ℝ) 8 ((3845143/500000):ℝ)
      (by positivity) (by norm_num) (by norm_num) hlogc ?_
    norm_num [Finset.sum_range_succ]
  have hlogc2 : ((4158883/2000000):ℝ) ≤ Real.log ((2:ℝ)^3 * (3:ℝ)^0 * (5:ℝ)^0) := by apply log_smooth_le; norm_num
  have hLL : ((20409/10000):ℝ) ≤ Real.log ((769757/100000):ℝ) := by
    refine log_lo_series ((769757/100000):ℝ) ((2:ℝ)^3 * (3:ℝ)^0 * (5:ℝ)^0) ((20409/10000):ℝ) ((30243/800000):ℝ) 8 ((4158883/2000000):ℝ)
      (by positivity) (by norm_num) (by norm_num) hlogc2 ?_
    norm_num [Finset.sum_range_succ]
  have hsu : Real.sqrt (2203:ℝ) ≤ ((4693613/100000):ℝ) := by rw [Real.sqrt_le_iff]; constructor <;> norm_num
  have hLB := F_lower_of (2203:ℝ) ((769757/100000):ℝ) ((20409/10000):ℝ) ((4693613/100000):ℝ) ((11569/5000):ℝ)
    (by norm_num) (by norm_num) hloglo hLL hsu (by norm_num)
  have hR : ((2311653:ℝ)/1000000) ≤ ((11569/5000):ℝ) := by norm_num
  have hmono := F_mono (2203:ℝ) x (by norm_num) hx1 hx2657
  linarith

private lemma block_30 (L : List ℕ)
    (hLprime : ∀ p ∈ L, p.Prime) (hLnd : L.Nodup)
    (hLmem : ∀ p, p.Prime → p ≤ 2657 → p ∈ L)
    (hSint : ((L.filter (fun p => decide (p ≤ 2436))).map (fun p => 1000000 / p + 1)).sum = 2318395)
    (x : ℝ) (hx1 : (2333:ℝ) ≤ x) (hx2 : x < ((2437:ℕ):ℝ)) :
    (∑ p ∈ Nat.primesLE ⌊x⌋₊, (1:ℝ)/p) ≤
      Real.log (Real.log x) + 1/4 + (3*Real.log x+4)/(8*π*Real.sqrt x) := by
  have hx2657 : x ≤ 2657 := by
    have hx2' : x < ((2437:ℕ):ℝ) := hx2
    norm_num at hx2'; linarith
  have hfloor : ⌊x⌋₊ ≤ 2436 := by
    have hlt : ⌊x⌋₊ < 2437 := by
      by_contra h; have : ((2437:ℕ) : ℝ) ≤ (⌊x⌋₊ : ℝ) := by exact_mod_cast le_of_not_gt h
      have hxle : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le (by linarith)
      have hxb : x < ((2437:ℕ) : ℝ) := hx2
      linarith
    omega
  have hS : (∑ p ∈ Nat.primesLE ⌊x⌋₊, (1:ℝ)/p) ≤ ((2318395:ℝ)/1000000) := by
    have h := sum_primesLE_le_list ⌊x⌋₊ 2436 1000000 L hLprime hLnd
      (fun p hp hple => hLmem p hp (by omega)) hfloor (by norm_num) hSint
    simpa using h
  have hlogc : ((3871201/500000):ℝ) ≤ Real.log ((2:ℝ)^8 * (3:ℝ)^2 * (5:ℝ)^0) := by apply log_smooth_le; norm_num
  have hloglo : ((775491/100000):ℝ) ≤ Real.log (2333:ℝ) := by
    refine log_lo_series (2333:ℝ) ((2:ℝ)^8 * (3:ℝ)^2 * (5:ℝ)^0) ((775491/100000):ℝ) ((-29/2304):ℝ) 8 ((3871201/500000):ℝ)
      (by positivity) (by norm_num) (by norm_num) hlogc ?_
    norm_num [Finset.sum_range_succ]
  have hlogc2 : ((4158883/2000000):ℝ) ≤ Real.log ((2:ℝ)^3 * (3:ℝ)^0 * (5:ℝ)^0) := by apply log_smooth_le; norm_num
  have hLL : ((6401/3125):ℝ) ≤ Real.log ((775491/100000):ℝ) := by
    refine log_lo_series ((775491/100000):ℝ) ((2:ℝ)^3 * (3:ℝ)^0 * (5:ℝ)^0) ((6401/3125):ℝ) ((24509/800000):ℝ) 8 ((4158883/2000000):ℝ)
      (by positivity) (by norm_num) (by norm_num) hlogc2 ?_
    norm_num [Finset.sum_range_succ]
  have hsu : Real.sqrt (2333:ℝ) ≤ ((2415057/50000):ℝ) := by rw [Real.sqrt_le_iff]; constructor <;> norm_num
  have hLB := F_lower_of (2333:ℝ) ((775491/100000):ℝ) ((6401/3125):ℝ) ((2415057/50000):ℝ) ((23207/10000):ℝ)
    (by norm_num) (by norm_num) hloglo hLL hsu (by norm_num)
  have hR : ((2318395:ℝ)/1000000) ≤ ((23207/10000):ℝ) := by norm_num
  have hmono := F_mono (2333:ℝ) x (by norm_num) hx1 hx2657
  linarith

private lemma block_31 (L : List ℕ)
    (hLprime : ∀ p ∈ L, p.Prime) (hLnd : L.Nodup)
    (hLmem : ∀ p, p.Prime → p ≤ 2657 → p ∈ L)
    (hSint : ((L.filter (fun p => decide (p ≤ 2550))).map (fun p => 1000000 / p + 1)).sum = 2323621)
    (x : ℝ) (hx1 : (2437:ℝ) ≤ x) (hx2 : x < ((2551:ℕ):ℝ)) :
    (∑ p ∈ Nat.primesLE ⌊x⌋₊, (1:ℝ)/p) ≤
      Real.log (Real.log x) + 1/4 + (3*Real.log x+4)/(8*π*Real.sqrt x) := by
  have hx2657 : x ≤ 2657 := by
    have hx2' : x < ((2551:ℕ):ℝ) := hx2
    norm_num at hx2'; linarith
  have hfloor : ⌊x⌋₊ ≤ 2550 := by
    have hlt : ⌊x⌋₊ < 2551 := by
      by_contra h; have : ((2551:ℕ) : ℝ) ≤ (⌊x⌋₊ : ℝ) := by exact_mod_cast le_of_not_gt h
      have hxle : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le (by linarith)
      have hxb : x < ((2551:ℕ) : ℝ) := hx2
      linarith
    omega
  have hS : (∑ p ∈ Nat.primesLE ⌊x⌋₊, (1:ℝ)/p) ≤ ((2323621:ℝ)/1000000) := by
    have h := sum_primesLE_le_list ⌊x⌋₊ 2550 1000000 L hLprime hLnd
      (fun p hp hple => hLmem p hp (by omega)) hfloor (by norm_num) hSint
    simpa using h
  have hlogc : ((15591293/2000000):ℝ) ≤ Real.log ((2:ℝ)^1 * (3:ℝ)^5 * (5:ℝ)^1) := by apply log_smooth_le; norm_num
  have hloglo : ((194963/25000):ℝ) ≤ Real.log (2437:ℝ) := by
    refine log_lo_series (2437:ℝ) ((2:ℝ)^1 * (3:ℝ)^5 * (5:ℝ)^1) ((194963/25000):ℝ) ((-7/2430):ℝ) 8 ((15591293/2000000):ℝ)
      (by positivity) (by norm_num) (by norm_num) hlogc ?_
    norm_num [Finset.sum_range_succ]
  have hlogc2 : ((4158883/2000000):ℝ) ≤ Real.log ((2:ℝ)^3 * (3:ℝ)^0 * (5:ℝ)^0) := by apply log_smooth_le; norm_num
  have hLL : ((205393/100000):ℝ) ≤ Real.log ((194963/25000):ℝ) := by
    refine log_lo_series ((194963/25000):ℝ) ((2:ℝ)^3 * (3:ℝ)^0 * (5:ℝ)^0) ((205393/100000):ℝ) ((5037/200000):ℝ) 8 ((4158883/2000000):ℝ)
      (by positivity) (by norm_num) (by norm_num) hlogc2 ?_
    norm_num [Finset.sum_range_succ]
  have hsu : Real.sqrt (2437:ℝ) ≤ ((4936599/100000):ℝ) := by rw [Real.sqrt_le_iff]; constructor <;> norm_num
  have hLB := F_lower_of (2437:ℝ) ((194963/25000):ℝ) ((205393/100000):ℝ) ((4936599/100000):ℝ) ((1163/500):ℝ)
    (by norm_num) (by norm_num) hloglo hLL hsu (by norm_num)
  have hR : ((2323621:ℝ)/1000000) ≤ ((1163/500):ℝ) := by norm_num
  have hmono := F_mono (2437:ℝ) x (by norm_num) hx1 hx2657
  linarith

private lemma block_32 (L : List ℕ)
    (hLprime : ∀ p ∈ L, p.Prime) (hLnd : L.Nodup)
    (hLmem : ∀ p, p.Prime → p ≤ 2657 → p ∈ L)
    (hSint : ((L.filter (fun p => decide (p ≤ 2656))).map (fun p => 1000000 / p + 1)).sum = 2327473)
    (x : ℝ) (hx1 : (2551:ℝ) ≤ x) (hx2 : x < ((2657:ℕ):ℝ)) :
    (∑ p ∈ Nat.primesLE ⌊x⌋₊, (1:ℝ)/p) ≤
      Real.log (Real.log x) + 1/4 + (3*Real.log x+4)/(8*π*Real.sqrt x) := by
  have hx2657 : x ≤ 2657 := by
    have hx2' : x < ((2657:ℕ):ℝ) := hx2
    norm_num at hx2'; linarith
  have hfloor : ⌊x⌋₊ ≤ 2656 := by
    have hlt : ⌊x⌋₊ < 2657 := by
      by_contra h; have : ((2657:ℕ) : ℝ) ≤ (⌊x⌋₊ : ℝ) := by exact_mod_cast le_of_not_gt h
      have hxle : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le (by linarith)
      have hxb : x < ((2657:ℕ) : ℝ) := hx2
      linarith
    omega
  have hS : (∑ p ∈ Nat.primesLE ⌊x⌋₊, (1:ℝ)/p) ≤ ((2327473:ℝ)/1000000) := by
    have h := sum_primesLE_le_list ⌊x⌋₊ 2656 1000000 L hLprime hLnd
      (fun p hp hple => hLmem p hp (by omega)) hfloor (by norm_num) hSint
    simpa using h
  have hlogc : ((627821/80000):ℝ) ≤ Real.log ((2:ℝ)^9 * (3:ℝ)^0 * (5:ℝ)^1) := by apply log_smooth_le; norm_num
  have hloglo : ((98053/12500):ℝ) ≤ Real.log (2551:ℝ) := by
    refine log_lo_series (2551:ℝ) ((2:ℝ)^9 * (3:ℝ)^0 * (5:ℝ)^1) ((98053/12500):ℝ) ((9/2560):ℝ) 8 ((627821/80000):ℝ)
      (by positivity) (by norm_num) (by norm_num) hlogc ?_
    norm_num [Finset.sum_range_succ]
  have hlogc2 : ((4158883/2000000):ℝ) ≤ Real.log ((2:ℝ)^3 * (3:ℝ)^0 * (5:ℝ)^0) := by apply log_smooth_le; norm_num
  have hLL : ((205977/100000):ℝ) ≤ Real.log ((98053/12500):ℝ) := by
    refine log_lo_series ((98053/12500):ℝ) ((2:ℝ)^3 * (3:ℝ)^0 * (5:ℝ)^0) ((205977/100000):ℝ) ((1947/100000):ℝ) 8 ((4158883/2000000):ℝ)
      (by positivity) (by norm_num) (by norm_num) hlogc2 ?_
    norm_num [Finset.sum_range_succ]
  have hsu : Real.sqrt (2551:ℝ) ≤ ((5050743/100000):ℝ) := by rw [Real.sqrt_le_iff]; constructor <;> norm_num
  have hLB := F_lower_of (2551:ℝ) ((98053/12500):ℝ) ((205977/100000):ℝ) ((5050743/100000):ℝ) ((11657/5000):ℝ)
    (by norm_num) (by norm_num) hloglo hLL hsu (by norm_num)
  have hR : ((2327473:ℝ)/1000000) ≤ ((11657/5000):ℝ) := by norm_num
  have hmono := F_mono (2551:ℝ) x (by norm_num) hx1 hx2657
  linarith


private lemma reciprocal_upper_small (x : ℝ) (hx : 64 ≤ x) (hxlt : x < 2657) :
    (∑ p ∈ Nat.primesLE ⌊x⌋₊, (1:ℝ)/p) ≤
      Real.log (Real.log x) + 1/4 + (3*Real.log x + 4)/(8*π*Real.sqrt x) := by
  let L : List ℕ := [2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251,257,263,269,271,277,281,283,293,307,311,313,317,331,337,347,349,353,359,367,373,379,383,389,397,401,409,419,421,431,433,439,443,449,457,461,463,467,479,487,491,499,503,509,521,523,541,547,557,563,569,571,577,587,593,599,601,607,613,617,619,631,641,643,647,653,659,661,673,677,683,691,701,709,719,727,733,739,743,751,757,761,769,773,787,797,809,811,821,823,827,829,839,853,857,859,863,877,881,883,887,907,911,919,929,937,941,947,953,967,971,977,983,991,997,1009,1013,1019,1021,1031,1033,1039,1049,1051,1061,1063,1069,1087,1091,1093,1097,1103,1109,1117,1123,1129,1151,1153,1163,1171,1181,1187,1193,1201,1213,1217,1223,1229,1231,1237,1249,1259,1277,1279,1283,1289,1291,1297,1301,1303,1307,1319,1321,1327,1361,1367,1373,1381,1399,1409,1423,1427,1429,1433,1439,1447,1451,1453,1459,1471,1481,1483,1487,1489,1493,1499,1511,1523,1531,1543,1549,1553,1559,1567,1571,1579,1583,1597,1601,1607,1609,1613,1619,1621,1627,1637,1657,1663,1667,1669,1693,1697,1699,1709,1721,1723,1733,1741,1747,1753,1759,1777,1783,1787,1789,1801,1811,1823,1831,1847,1861,1867,1871,1873,1877,1879,1889,1901,1907,1913,1931,1933,1949,1951,1973,1979,1987,1993,1997,1999,2003,2011,2017,2027,2029,2039,2053,2063,2069,2081,2083,2087,2089,2099,2111,2113,2129,2131,2137,2141,2143,2153,2161,2179,2203,2207,2213,2221,2237,2239,2243,2251,2267,2269,2273,2281,2287,2293,2297,2309,2311,2333,2339,2341,2347,2351,2357,2371,2377,2381,2383,2389,2393,2399,2411,2417,2423,2437,2441,2447,2459,2467,2473,2477,2503,2521,2531,2539,2543,2549,2551,2557,2579,2591,2593,2609,2617,2621,2633,2647,2657]
  have hLprime : ∀ p ∈ L, p.Prime := by change ∀ p ∈ ([2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251,257,263,269,271,277,281,283,293,307,311,313,317,331,337,347,349,353,359,367,373,379,383,389,397,401,409,419,421,431,433,439,443,449,457,461,463,467,479,487,491,499,503,509,521,523,541,547,557,563,569,571,577,587,593,599,601,607,613,617,619,631,641,643,647,653,659,661,673,677,683,691,701,709,719,727,733,739,743,751,757,761,769,773,787,797,809,811,821,823,827,829,839,853,857,859,863,877,881,883,887,907,911,919,929,937,941,947,953,967,971,977,983,991,997,1009,1013,1019,1021,1031,1033,1039,1049,1051,1061,1063,1069,1087,1091,1093,1097,1103,1109,1117,1123,1129,1151,1153,1163,1171,1181,1187,1193,1201,1213,1217,1223,1229,1231,1237,1249,1259,1277,1279,1283,1289,1291,1297,1301,1303,1307,1319,1321,1327,1361,1367,1373,1381,1399,1409,1423,1427,1429,1433,1439,1447,1451,1453,1459,1471,1481,1483,1487,1489,1493,1499,1511,1523,1531,1543,1549,1553,1559,1567,1571,1579,1583,1597,1601,1607,1609,1613,1619,1621,1627,1637,1657,1663,1667,1669,1693,1697,1699,1709,1721,1723,1733,1741,1747,1753,1759,1777,1783,1787,1789,1801,1811,1823,1831,1847,1861,1867,1871,1873,1877,1879,1889,1901,1907,1913,1931,1933,1949,1951,1973,1979,1987,1993,1997,1999,2003,2011,2017,2027,2029,2039,2053,2063,2069,2081,2083,2087,2089,2099,2111,2113,2129,2131,2137,2141,2143,2153,2161,2179,2203,2207,2213,2221,2237,2239,2243,2251,2267,2269,2273,2281,2287,2293,2297,2309,2311,2333,2339,2341,2347,2351,2357,2371,2377,2381,2383,2389,2393,2399,2411,2417,2423,2437,2441,2447,2459,2467,2473,2477,2503,2521,2531,2539,2543,2549,2551,2557,2579,2591,2593,2609,2617,2621,2633,2647,2657] : List ℕ), p.Prime; exact L_prime
  have hLnd : L.Nodup := by change ([2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251,257,263,269,271,277,281,283,293,307,311,313,317,331,337,347,349,353,359,367,373,379,383,389,397,401,409,419,421,431,433,439,443,449,457,461,463,467,479,487,491,499,503,509,521,523,541,547,557,563,569,571,577,587,593,599,601,607,613,617,619,631,641,643,647,653,659,661,673,677,683,691,701,709,719,727,733,739,743,751,757,761,769,773,787,797,809,811,821,823,827,829,839,853,857,859,863,877,881,883,887,907,911,919,929,937,941,947,953,967,971,977,983,991,997,1009,1013,1019,1021,1031,1033,1039,1049,1051,1061,1063,1069,1087,1091,1093,1097,1103,1109,1117,1123,1129,1151,1153,1163,1171,1181,1187,1193,1201,1213,1217,1223,1229,1231,1237,1249,1259,1277,1279,1283,1289,1291,1297,1301,1303,1307,1319,1321,1327,1361,1367,1373,1381,1399,1409,1423,1427,1429,1433,1439,1447,1451,1453,1459,1471,1481,1483,1487,1489,1493,1499,1511,1523,1531,1543,1549,1553,1559,1567,1571,1579,1583,1597,1601,1607,1609,1613,1619,1621,1627,1637,1657,1663,1667,1669,1693,1697,1699,1709,1721,1723,1733,1741,1747,1753,1759,1777,1783,1787,1789,1801,1811,1823,1831,1847,1861,1867,1871,1873,1877,1879,1889,1901,1907,1913,1931,1933,1949,1951,1973,1979,1987,1993,1997,1999,2003,2011,2017,2027,2029,2039,2053,2063,2069,2081,2083,2087,2089,2099,2111,2113,2129,2131,2137,2141,2143,2153,2161,2179,2203,2207,2213,2221,2237,2239,2243,2251,2267,2269,2273,2281,2287,2293,2297,2309,2311,2333,2339,2341,2347,2351,2357,2371,2377,2381,2383,2389,2393,2399,2411,2417,2423,2437,2441,2447,2459,2467,2473,2477,2503,2521,2531,2539,2543,2549,2551,2557,2579,2591,2593,2609,2617,2621,2633,2647,2657] : List ℕ).Nodup; exact L_nodup
  have hLmem : ∀ p, p.Prime → p ≤ 2657 → p ∈ L := by
    change ∀ p, p.Prime → p ≤ 2657 → p ∈ ([2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251,257,263,269,271,277,281,283,293,307,311,313,317,331,337,347,349,353,359,367,373,379,383,389,397,401,409,419,421,431,433,439,443,449,457,461,463,467,479,487,491,499,503,509,521,523,541,547,557,563,569,571,577,587,593,599,601,607,613,617,619,631,641,643,647,653,659,661,673,677,683,691,701,709,719,727,733,739,743,751,757,761,769,773,787,797,809,811,821,823,827,829,839,853,857,859,863,877,881,883,887,907,911,919,929,937,941,947,953,967,971,977,983,991,997,1009,1013,1019,1021,1031,1033,1039,1049,1051,1061,1063,1069,1087,1091,1093,1097,1103,1109,1117,1123,1129,1151,1153,1163,1171,1181,1187,1193,1201,1213,1217,1223,1229,1231,1237,1249,1259,1277,1279,1283,1289,1291,1297,1301,1303,1307,1319,1321,1327,1361,1367,1373,1381,1399,1409,1423,1427,1429,1433,1439,1447,1451,1453,1459,1471,1481,1483,1487,1489,1493,1499,1511,1523,1531,1543,1549,1553,1559,1567,1571,1579,1583,1597,1601,1607,1609,1613,1619,1621,1627,1637,1657,1663,1667,1669,1693,1697,1699,1709,1721,1723,1733,1741,1747,1753,1759,1777,1783,1787,1789,1801,1811,1823,1831,1847,1861,1867,1871,1873,1877,1879,1889,1901,1907,1913,1931,1933,1949,1951,1973,1979,1987,1993,1997,1999,2003,2011,2017,2027,2029,2039,2053,2063,2069,2081,2083,2087,2089,2099,2111,2113,2129,2131,2137,2141,2143,2153,2161,2179,2203,2207,2213,2221,2237,2239,2243,2251,2267,2269,2273,2281,2287,2293,2297,2309,2311,2333,2339,2341,2347,2351,2357,2371,2377,2381,2383,2389,2393,2399,2411,2417,2423,2437,2441,2447,2459,2467,2473,2477,2503,2521,2531,2539,2543,2549,2551,2557,2579,2591,2593,2609,2617,2621,2633,2647,2657] : List ℕ); exact L_mem_prime

  have hSint0 : ((L.filter (fun p => decide (p ≤ 72))).map (fun p => 1000000 / p + 1)).sum = 1742880 := by decide +kernel

  have hSint1 : ((L.filter (fun p => decide (p ≤ 88))).map (fun p => 1000000 / p + 1)).sum = 1781287 := by decide +kernel

  have hSint2 : ((L.filter (fun p => decide (p ≤ 106))).map (fun p => 1000000 / p + 1)).sum = 1822443 := by decide +kernel

  have hSint3 : ((L.filter (fun p => decide (p ≤ 130))).map (fun p => 1000000 / p + 1)).sum = 1857689 := by decide +kernel

  have hSint4 : ((L.filter (fun p => decide (p ≤ 156))).map (fun p => 1000000 / p + 1)).sum = 1893153 := by decide +kernel

  have hSint5 : ((L.filter (fun p => decide (p ≤ 190))).map (fun p => 1000000 / p + 1)).sum = 1928540 := by decide +kernel

  have hSint6 : ((L.filter (fun p => decide (p ≤ 228))).map (fun p => 1000000 / p + 1)).sum = 1962692 := by decide +kernel

  have hSint7 : ((L.filter (fun p => decide (p ≤ 268))).map (fun p => 1000000 / p + 1)).sum = 1991366 := by decide +kernel

  have hSint8 : ((L.filter (fun p => decide (p ≤ 312))).map (fun p => 1000000 / p + 1)).sum = 2019366 := by decide +kernel

  have hSint9 : ((L.filter (fun p => decide (p ≤ 366))).map (fun p => 1000000 / p + 1)).sum = 2043073 := by decide +kernel

  have hSint10 : ((L.filter (fun p => decide (p ≤ 430))).map (fun p => 1000000 / p + 1)).sum = 2068521 := by decide +kernel

  have hSint11 : ((L.filter (fun p => decide (p ≤ 490))).map (fun p => 1000000 / p + 1)).sum = 2092719 := by decide +kernel

  have hSint12 : ((L.filter (fun p => decide (p ≤ 568))).map (fun p => 1000000 / p + 1)).sum = 2111799 := by decide +kernel

  have hSint13 : ((L.filter (fun p => decide (p ≤ 642))).map (fun p => 1000000 / p + 1)).sum = 2133431 := by decide +kernel

  have hSint14 : ((L.filter (fun p => decide (p ≤ 718))).map (fun p => 1000000 / p + 1)).sum = 2149811 := by decide +kernel

  have hSint15 : ((L.filter (fun p => decide (p ≤ 808))).map (fun p => 1000000 / p + 1)).sum = 2165733 := by decide +kernel

  have hSint16 : ((L.filter (fun p => decide (p ≤ 886))).map (fun p => 1000000 / p + 1)).sum = 2182322 := by decide +kernel

  have hSint17 : ((L.filter (fun p => decide (p ≤ 982))).map (fun p => 1000000 / p + 1)).sum = 2195143 := by decide +kernel

  have hSint18 : ((L.filter (fun p => decide (p ≤ 1068))).map (fun p => 1000000 / p + 1)).sum = 2208809 := by decide +kernel

  have hSint19 : ((L.filter (fun p => decide (p ≤ 1170))).map (fun p => 1000000 / p + 1)).sum = 2220488 := by decide +kernel

  have hSint20 : ((L.filter (fun p => decide (p ≤ 1278))).map (fun p => 1000000 / p + 1)).sum = 2231985 := by decide +kernel

  have hSint21 : ((L.filter (fun p => decide (p ≤ 1398))).map (fun p => 1000000 / p + 1)).sum = 2243365 := by decide +kernel

  have hSint22 : ((L.filter (fun p => decide (p ≤ 1498))).map (fun p => 1000000 / p + 1)).sum = 2255090 := by decide +kernel

  have hSint23 : ((L.filter (fun p => decide (p ≤ 1606))).map (fun p => 1000000 / p + 1)).sum = 2264106 := by decide +kernel

  have hSint24 : ((L.filter (fun p => decide (p ≤ 1708))).map (fun p => 1000000 / p + 1)).sum = 2272608 := by decide +kernel

  have hSint25 : ((L.filter (fun p => decide (p ≤ 1822))).map (fun p => 1000000 / p + 1)).sum = 2280575 := by decide +kernel

  have hSint26 : ((L.filter (fun p => decide (p ≤ 1948))).map (fun p => 1000000 / p + 1)).sum = 2288563 := by decide +kernel

  have hSint27 : ((L.filter (fun p => decide (p ≤ 2068))).map (fun p => 1000000 / p + 1)).sum = 2296556 := by decide +kernel

  have hSint28 : ((L.filter (fun p => decide (p ≤ 2202))).map (fun p => 1000000 / p + 1)).sum = 2304116 := by decide +kernel

  have hSint29 : ((L.filter (fun p => decide (p ≤ 2332))).map (fun p => 1000000 / p + 1)).sum = 2311653 := by decide +kernel

  have hSint30 : ((L.filter (fun p => decide (p ≤ 2436))).map (fun p => 1000000 / p + 1)).sum = 2318395 := by decide +kernel

  have hSint31 : ((L.filter (fun p => decide (p ≤ 2550))).map (fun p => 1000000 / p + 1)).sum = 2323621 := by decide +kernel

  have hSint32 : ((L.filter (fun p => decide (p ≤ 2656))).map (fun p => 1000000 / p + 1)).sum = 2327473 := by decide +kernel

  by_cases hx0 : x < (73:ℝ)
  · exact block_0 L hLprime hLnd hLmem hSint0 x hx hx0

  by_cases hx1 : x < (89:ℝ)
  · exact block_1 L hLprime hLnd hLmem hSint1 x (by linarith) hx1

  by_cases hx2 : x < (107:ℝ)
  · exact block_2 L hLprime hLnd hLmem hSint2 x (by linarith) hx2

  by_cases hx3 : x < (131:ℝ)
  · exact block_3 L hLprime hLnd hLmem hSint3 x (by linarith) hx3

  by_cases hx4 : x < (157:ℝ)
  · exact block_4 L hLprime hLnd hLmem hSint4 x (by linarith) hx4

  by_cases hx5 : x < (191:ℝ)
  · exact block_5 L hLprime hLnd hLmem hSint5 x (by linarith) hx5

  by_cases hx6 : x < (229:ℝ)
  · exact block_6 L hLprime hLnd hLmem hSint6 x (by linarith) hx6

  by_cases hx7 : x < (269:ℝ)
  · exact block_7 L hLprime hLnd hLmem hSint7 x (by linarith) hx7

  by_cases hx8 : x < (313:ℝ)
  · exact block_8 L hLprime hLnd hLmem hSint8 x (by linarith) hx8

  by_cases hx9 : x < (367:ℝ)
  · exact block_9 L hLprime hLnd hLmem hSint9 x (by linarith) hx9

  by_cases hx10 : x < (431:ℝ)
  · exact block_10 L hLprime hLnd hLmem hSint10 x (by linarith) hx10

  by_cases hx11 : x < (491:ℝ)
  · exact block_11 L hLprime hLnd hLmem hSint11 x (by linarith) hx11

  by_cases hx12 : x < (569:ℝ)
  · exact block_12 L hLprime hLnd hLmem hSint12 x (by linarith) hx12

  by_cases hx13 : x < (643:ℝ)
  · exact block_13 L hLprime hLnd hLmem hSint13 x (by linarith) hx13

  by_cases hx14 : x < (719:ℝ)
  · exact block_14 L hLprime hLnd hLmem hSint14 x (by linarith) hx14

  by_cases hx15 : x < (809:ℝ)
  · exact block_15 L hLprime hLnd hLmem hSint15 x (by linarith) hx15

  by_cases hx16 : x < (887:ℝ)
  · exact block_16 L hLprime hLnd hLmem hSint16 x (by linarith) hx16

  by_cases hx17 : x < (983:ℝ)
  · exact block_17 L hLprime hLnd hLmem hSint17 x (by linarith) hx17

  by_cases hx18 : x < (1069:ℝ)
  · exact block_18 L hLprime hLnd hLmem hSint18 x (by linarith) hx18

  by_cases hx19 : x < (1171:ℝ)
  · exact block_19 L hLprime hLnd hLmem hSint19 x (by linarith) hx19

  by_cases hx20 : x < (1279:ℝ)
  · exact block_20 L hLprime hLnd hLmem hSint20 x (by linarith) hx20

  by_cases hx21 : x < (1399:ℝ)
  · exact block_21 L hLprime hLnd hLmem hSint21 x (by linarith) hx21

  by_cases hx22 : x < (1499:ℝ)
  · exact block_22 L hLprime hLnd hLmem hSint22 x (by linarith) hx22

  by_cases hx23 : x < (1607:ℝ)
  · exact block_23 L hLprime hLnd hLmem hSint23 x (by linarith) hx23

  by_cases hx24 : x < (1709:ℝ)
  · exact block_24 L hLprime hLnd hLmem hSint24 x (by linarith) hx24

  by_cases hx25 : x < (1823:ℝ)
  · exact block_25 L hLprime hLnd hLmem hSint25 x (by linarith) hx25

  by_cases hx26 : x < (1949:ℝ)
  · exact block_26 L hLprime hLnd hLmem hSint26 x (by linarith) hx26

  by_cases hx27 : x < (2069:ℝ)
  · exact block_27 L hLprime hLnd hLmem hSint27 x (by linarith) hx27

  by_cases hx28 : x < (2203:ℝ)
  · exact block_28 L hLprime hLnd hLmem hSint28 x (by linarith) hx28

  by_cases hx29 : x < (2333:ℝ)
  · exact block_29 L hLprime hLnd hLmem hSint29 x (by linarith) hx29

  by_cases hx30 : x < (2437:ℝ)
  · exact block_30 L hLprime hLnd hLmem hSint30 x (by linarith) hx30

  by_cases hx31 : x < (2551:ℝ)
  · exact block_31 L hLprime hLnd hLmem hSint31 x (by linarith) hx31

  · exact block_32 L hLprime hLnd hLmem hSint32 x (by linarith) hxlt




set_option maxRecDepth 100000 in
private lemma sum_Icc_telescope : (∑ n ∈ Finset.Icc (2:ℕ) 2657, ((1:ℝ)/((n:ℝ)-1) - 1/(n:ℝ))) ≤ 1 := by
  have hIcc : Finset.Icc (2:ℕ) 2657 = (Finset.range 2656).image (fun i => i + 2) := by
    ext n; simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
    constructor
    · intro ⟨h1, h2⟩; exact ⟨n - 2, by omega, by omega⟩
    · rintro ⟨i, hi, rfl⟩; constructor <;> omega
  rw [hIcc, Finset.sum_image (by intro a ha b hb h; exact Nat.add_right_cancel h)]
  have ht := telescope_sum_range 1 2656 (by norm_num)
  have heq : (∑ x ∈ Finset.range 2656, ((1:ℝ)/((((x + 2 : ℕ) : ℝ) - 1)) - 1/(((x + 2 : ℕ) : ℝ)))) =
      ∑ x ∈ Finset.range 2656, ((1:ℝ)/((x:ℝ)+1) - 1/((x:ℝ)+2)) := by
    apply Finset.sum_congr rfl; intro x hx; push_cast; ring
  rw [heq]
  have ht2 : (∑ x ∈ Finset.range 2656, ((1:ℝ)/((x:ℝ)+1) - 1/((x:ℝ)+2))) = 1 - 1/2657 := by
    convert ht using 1 <;> push_cast <;> ring
  rw [ht2]; norm_num

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private lemma mertensConstant_ge_quarter : (1/4 : ℝ) ≤ DecompC169c.mertensConstant := by
  let L : List ℕ := [2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251,257,263,269,271,277,281,283,293,307,311,313,317,331,337,347,349,353,359,367,373,379,383,389,397,401,409,419,421,431,433,439,443,449,457,461,463,467,479,487,491,499,503,509,521,523,541,547,557,563,569,571,577,587,593,599,601,607,613,617,619,631,641,643,647,653,659,661,673,677,683,691,701,709,719,727,733,739,743,751,757,761,769,773,787,797,809,811,821,823,827,829,839,853,857,859,863,877,881,883,887,907,911,919,929,937,941,947,953,967,971,977,983,991,997,1009,1013,1019,1021,1031,1033,1039,1049,1051,1061,1063,1069,1087,1091,1093,1097,1103,1109,1117,1123,1129,1151,1153,1163,1171,1181,1187,1193,1201,1213,1217,1223,1229,1231,1237,1249,1259,1277,1279,1283,1289,1291,1297,1301,1303,1307,1319,1321,1327,1361,1367,1373,1381,1399,1409,1423,1427,1429,1433,1439,1447,1451,1453,1459,1471,1481,1483,1487,1489,1493,1499,1511,1523,1531,1543,1549,1553,1559,1567,1571,1579,1583,1597,1601,1607,1609,1613,1619,1621,1627,1637,1657,1663,1667,1669,1693,1697,1699,1709,1721,1723,1733,1741,1747,1753,1759,1777,1783,1787,1789,1801,1811,1823,1831,1847,1861,1867,1871,1873,1877,1879,1889,1901,1907,1913,1931,1933,1949,1951,1973,1979,1987,1993,1997,1999,2003,2011,2017,2027,2029,2039,2053,2063,2069,2081,2083,2087,2089,2099,2111,2113,2129,2131,2137,2141,2143,2153,2161,2179,2203,2207,2213,2221,2237,2239,2243,2251,2267,2269,2273,2281,2287,2293,2297,2309,2311,2333,2339,2341,2347,2351,2357,2371,2377,2381,2383,2389,2393,2399,2411,2417,2423,2437,2441,2447,2459,2467,2473,2477,2503,2521,2531,2539,2543,2549,2551,2557,2579,2591,2593,2609,2617,2621,2633,2647,2657]
  have hLprime : ∀ p ∈ L, p.Prime := by change ∀ p ∈ ([2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251,257,263,269,271,277,281,283,293,307,311,313,317,331,337,347,349,353,359,367,373,379,383,389,397,401,409,419,421,431,433,439,443,449,457,461,463,467,479,487,491,499,503,509,521,523,541,547,557,563,569,571,577,587,593,599,601,607,613,617,619,631,641,643,647,653,659,661,673,677,683,691,701,709,719,727,733,739,743,751,757,761,769,773,787,797,809,811,821,823,827,829,839,853,857,859,863,877,881,883,887,907,911,919,929,937,941,947,953,967,971,977,983,991,997,1009,1013,1019,1021,1031,1033,1039,1049,1051,1061,1063,1069,1087,1091,1093,1097,1103,1109,1117,1123,1129,1151,1153,1163,1171,1181,1187,1193,1201,1213,1217,1223,1229,1231,1237,1249,1259,1277,1279,1283,1289,1291,1297,1301,1303,1307,1319,1321,1327,1361,1367,1373,1381,1399,1409,1423,1427,1429,1433,1439,1447,1451,1453,1459,1471,1481,1483,1487,1489,1493,1499,1511,1523,1531,1543,1549,1553,1559,1567,1571,1579,1583,1597,1601,1607,1609,1613,1619,1621,1627,1637,1657,1663,1667,1669,1693,1697,1699,1709,1721,1723,1733,1741,1747,1753,1759,1777,1783,1787,1789,1801,1811,1823,1831,1847,1861,1867,1871,1873,1877,1879,1889,1901,1907,1913,1931,1933,1949,1951,1973,1979,1987,1993,1997,1999,2003,2011,2017,2027,2029,2039,2053,2063,2069,2081,2083,2087,2089,2099,2111,2113,2129,2131,2137,2141,2143,2153,2161,2179,2203,2207,2213,2221,2237,2239,2243,2251,2267,2269,2273,2281,2287,2293,2297,2309,2311,2333,2339,2341,2347,2351,2357,2371,2377,2381,2383,2389,2393,2399,2411,2417,2423,2437,2441,2447,2459,2467,2473,2477,2503,2521,2531,2539,2543,2549,2551,2557,2579,2591,2593,2609,2617,2621,2633,2647,2657] : List ℕ), p.Prime; exact L_prime
  have hLnd : L.Nodup := by change ([2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251,257,263,269,271,277,281,283,293,307,311,313,317,331,337,347,349,353,359,367,373,379,383,389,397,401,409,419,421,431,433,439,443,449,457,461,463,467,479,487,491,499,503,509,521,523,541,547,557,563,569,571,577,587,593,599,601,607,613,617,619,631,641,643,647,653,659,661,673,677,683,691,701,709,719,727,733,739,743,751,757,761,769,773,787,797,809,811,821,823,827,829,839,853,857,859,863,877,881,883,887,907,911,919,929,937,941,947,953,967,971,977,983,991,997,1009,1013,1019,1021,1031,1033,1039,1049,1051,1061,1063,1069,1087,1091,1093,1097,1103,1109,1117,1123,1129,1151,1153,1163,1171,1181,1187,1193,1201,1213,1217,1223,1229,1231,1237,1249,1259,1277,1279,1283,1289,1291,1297,1301,1303,1307,1319,1321,1327,1361,1367,1373,1381,1399,1409,1423,1427,1429,1433,1439,1447,1451,1453,1459,1471,1481,1483,1487,1489,1493,1499,1511,1523,1531,1543,1549,1553,1559,1567,1571,1579,1583,1597,1601,1607,1609,1613,1619,1621,1627,1637,1657,1663,1667,1669,1693,1697,1699,1709,1721,1723,1733,1741,1747,1753,1759,1777,1783,1787,1789,1801,1811,1823,1831,1847,1861,1867,1871,1873,1877,1879,1889,1901,1907,1913,1931,1933,1949,1951,1973,1979,1987,1993,1997,1999,2003,2011,2017,2027,2029,2039,2053,2063,2069,2081,2083,2087,2089,2099,2111,2113,2129,2131,2137,2141,2143,2153,2161,2179,2203,2207,2213,2221,2237,2239,2243,2251,2267,2269,2273,2281,2287,2293,2297,2309,2311,2333,2339,2341,2347,2351,2357,2371,2377,2381,2383,2389,2393,2399,2411,2417,2423,2437,2441,2447,2459,2467,2473,2477,2503,2521,2531,2539,2543,2549,2551,2557,2579,2591,2593,2609,2617,2621,2633,2647,2657] : List ℕ).Nodup; exact L_nodup
  have hLmem : ∀ p, p.Prime → p ≤ 2657 → p ∈ L := by
    change ∀ p, p.Prime → p ≤ 2657 → p ∈ ([2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251,257,263,269,271,277,281,283,293,307,311,313,317,331,337,347,349,353,359,367,373,379,383,389,397,401,409,419,421,431,433,439,443,449,457,461,463,467,479,487,491,499,503,509,521,523,541,547,557,563,569,571,577,587,593,599,601,607,613,617,619,631,641,643,647,653,659,661,673,677,683,691,701,709,719,727,733,739,743,751,757,761,769,773,787,797,809,811,821,823,827,829,839,853,857,859,863,877,881,883,887,907,911,919,929,937,941,947,953,967,971,977,983,991,997,1009,1013,1019,1021,1031,1033,1039,1049,1051,1061,1063,1069,1087,1091,1093,1097,1103,1109,1117,1123,1129,1151,1153,1163,1171,1181,1187,1193,1201,1213,1217,1223,1229,1231,1237,1249,1259,1277,1279,1283,1289,1291,1297,1301,1303,1307,1319,1321,1327,1361,1367,1373,1381,1399,1409,1423,1427,1429,1433,1439,1447,1451,1453,1459,1471,1481,1483,1487,1489,1493,1499,1511,1523,1531,1543,1549,1553,1559,1567,1571,1579,1583,1597,1601,1607,1609,1613,1619,1621,1627,1637,1657,1663,1667,1669,1693,1697,1699,1709,1721,1723,1733,1741,1747,1753,1759,1777,1783,1787,1789,1801,1811,1823,1831,1847,1861,1867,1871,1873,1877,1879,1889,1901,1907,1913,1931,1933,1949,1951,1973,1979,1987,1993,1997,1999,2003,2011,2017,2027,2029,2039,2053,2063,2069,2081,2083,2087,2089,2099,2111,2113,2129,2131,2137,2141,2143,2153,2161,2179,2203,2207,2213,2221,2237,2239,2243,2251,2267,2269,2273,2281,2287,2293,2297,2309,2311,2333,2339,2341,2347,2351,2357,2371,2377,2381,2383,2389,2393,2399,2411,2417,2423,2437,2441,2447,2459,2467,2473,2477,2503,2521,2531,2539,2543,2549,2551,2557,2579,2591,2593,2609,2617,2621,2633,2647,2657] : List ℕ); exact L_mem_prime
  have hLlt : ∀ p ∈ L, p ≤ 2657 := by change ∀ p ∈ ([2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251,257,263,269,271,277,281,283,293,307,311,313,317,331,337,347,349,353,359,367,373,379,383,389,397,401,409,419,421,431,433,439,443,449,457,461,463,467,479,487,491,499,503,509,521,523,541,547,557,563,569,571,577,587,593,599,601,607,613,617,619,631,641,643,647,653,659,661,673,677,683,691,701,709,719,727,733,739,743,751,757,761,769,773,787,797,809,811,821,823,827,829,839,853,857,859,863,877,881,883,887,907,911,919,929,937,941,947,953,967,971,977,983,991,997,1009,1013,1019,1021,1031,1033,1039,1049,1051,1061,1063,1069,1087,1091,1093,1097,1103,1109,1117,1123,1129,1151,1153,1163,1171,1181,1187,1193,1201,1213,1217,1223,1229,1231,1237,1249,1259,1277,1279,1283,1289,1291,1297,1301,1303,1307,1319,1321,1327,1361,1367,1373,1381,1399,1409,1423,1427,1429,1433,1439,1447,1451,1453,1459,1471,1481,1483,1487,1489,1493,1499,1511,1523,1531,1543,1549,1553,1559,1567,1571,1579,1583,1597,1601,1607,1609,1613,1619,1621,1627,1637,1657,1663,1667,1669,1693,1697,1699,1709,1721,1723,1733,1741,1747,1753,1759,1777,1783,1787,1789,1801,1811,1823,1831,1847,1861,1867,1871,1873,1877,1879,1889,1901,1907,1913,1931,1933,1949,1951,1973,1979,1987,1993,1997,1999,2003,2011,2017,2027,2029,2039,2053,2063,2069,2081,2083,2087,2089,2099,2111,2113,2129,2131,2137,2141,2143,2153,2161,2179,2203,2207,2213,2221,2237,2239,2243,2251,2267,2269,2273,2281,2287,2293,2297,2309,2311,2333,2339,2341,2347,2351,2357,2371,2377,2381,2383,2389,2393,2399,2411,2417,2423,2437,2441,2447,2459,2467,2473,2477,2503,2521,2531,2539,2543,2549,2551,2557,2579,2591,2593,2609,2617,2621,2633,2647,2657] : List ℕ), p ≤ 2657; exact L_lt
  let g : ℕ → ℝ := fun n => if n.Prime then -(Real.log (1 - 1/(n:ℝ)) + 1/(n:ℝ)) else 0
  have hg_nonneg : ∀ n, 0 ≤ g n := by
    intro n; by_cases hn : n.Prime
    · dsimp [g]; simp only [hn, if_true]
      have hn2 : (2:ℝ) ≤ n := by exact_mod_cast hn.two_le
      have hn0 : (0:ℝ) < n := by linarith
      have hx : (1:ℝ) - 1/(n:ℝ) > 0 := by
        have : (1:ℝ)/(n:ℝ) < 1 := (div_lt_one hn0).mpr (by linarith); linarith
      have := Real.log_le_sub_one_of_pos hx
      have heq : 1 - 1/(n:ℝ) - 1 = -(1/(n:ℝ)) := by ring
      rw [heq] at this; linarith
    · dsimp [g]; simp [hn]
  have hg_le : ∀ n : ℕ, g n ≤ 2/(n:ℝ)^2 := by
    intro n; by_cases hn : n.Prime
    · have hbound := DecompC169c.mertens_correction_norm_le n hn
      have hn2 : (2:ℝ) ≤ n := by exact_mod_cast hn.two_le
      have hn0 : (0:ℝ) < n := by linarith
      have hx : (1:ℝ) - 1/(n:ℝ) > 0 := by
        have : (1:ℝ)/(n:ℝ) < 1 := (div_lt_one hn0).mpr (by linarith); linarith
      have hnonpos : Real.log (1 - 1/(n:ℝ)) + 1/(n:ℝ) ≤ 0 := by
        have := Real.log_le_sub_one_of_pos hx
        have heq : 1 - 1/(n:ℝ) - 1 = -(1/(n:ℝ)) := by ring
        rw [heq] at this; linarith
      have hgn : g n = -(Real.log (1 - 1/(n:ℝ)) + 1/(n:ℝ)) := by dsimp [g]; simp [hn]
      have hnorm : ‖Real.log (1 - 1/(n:ℝ)) + 1/(n:ℝ)‖ = -(Real.log (1 - 1/(n:ℝ)) + 1/(n:ℝ)) := by
        rw [Real.norm_eq_abs, abs_of_nonpos hnonpos]
      rw [hgn, ← hnorm]; exact hbound
    · dsimp [g]; simp only [hn, if_false]; positivity
  have hg_sum : Summable g := by
    have hs : Summable (fun n : ℕ => 2 / (n : ℝ) ^ 2) := by
      have h := (summable_one_div_nat_pow.mpr (by norm_num : 1 < (2 : ℕ))).mul_left (2 : ℝ)
      simpa only [mul_one_div] using h
    exact Summable.of_nonneg_of_le hg_nonneg hg_le hs
  have hmsub : (∑' p : {p : ℕ // p.Prime}, (Real.log (1 - 1/(p.1:ℝ)) + 1/(p.1:ℝ))) = - ∑' n : ℕ, g n := by
    have h2 : (∑' p : {p : ℕ // p.Prime}, g p.1) = ∑' n : ℕ, g n := by
      have hsub := tsum_subtype (setOf Nat.Prime) g
      calc (∑' p : {p : ℕ // p.Prime}, g p.1)
          = ∑' n : ℕ, (setOf Nat.Prime).indicator g n := hsub
        _ = ∑' n : ℕ, g n := by
          apply tsum_congr; intro n
          by_cases hn : n.Prime
          · rw [Set.indicator_of_mem (show n ∈ (setOf Nat.Prime) from hn)]
          · rw [Set.indicator_of_notMem (show n ∉ (setOf Nat.Prime) from hn)]; simp [g, hn]
    calc (∑' p : {p : ℕ // p.Prime}, (Real.log (1 - 1/(p.1:ℝ)) + 1/(p.1:ℝ)))
        = ∑' p : {p : ℕ // p.Prime}, -(g p.1) := by
          apply tsum_congr; intro p; simp [g, p.2]
      _ = - ∑' p : {p : ℕ // p.Prime}, g p.1 := by rw [tsum_neg]
      _ = - ∑' n : ℕ, g n := by rw [h2]
  have hMeq : DecompC169c.mertensConstant = eulerMascheroniConstant - ∑' n : ℕ, g n := by
    unfold DecompC169c.mertensConstant
    rw [hmsub]; ring
  have hsplit := hg_sum.sum_add_tsum_nat_add 2658
  have hfin_eq : (∑ i ∈ Finset.range 2658, g i) = ∑ p ∈ L.toFinset, g p := by
    have hsub : L.toFinset ⊆ Finset.range 2658 := by
      intro p hp
      rw [List.mem_toFinset] at hp
      rw [Finset.mem_range]
      have := hLlt p hp; omega
    symm
    apply Finset.sum_subset hsub
    intro n hn hnot
    have hnprime : ¬ n.Prime := by
      intro hpn
      apply hnot
      rw [List.mem_toFinset]
      exact hLmem n hpn (by rw [Finset.mem_range] at hn; omega)
    dsimp [g]; simp [hnprime]
  have hBfin : (∑ p ∈ L.toFinset, g p) ≤ ((31569335:ℝ) + 5760)/100000000 + 1/16384 := by
    have hstep : ∀ p ∈ L.toFinset, g p ≤
        (∑ j ∈ Finset.range 15, (1:ℝ)/(((j:ℝ)+2) * (p:ℝ)^(j+2))) +
          1/(((p:ℝ)-1) * (p:ℝ)^16) := by
      intro p hp
      have hpL : p ∈ L := List.mem_toFinset.mp hp
      have hpn := hLprime p hpL
      simpa [g, hpn] using correction_abs_le_series p hpn
    have hA := Finset.sum_le_sum hstep
    have hB : (∑ p ∈ L.toFinset, (∑ j ∈ Finset.range 15, (1:ℝ)/(((j:ℝ)+2) * (p:ℝ)^(j+2)))) ≤
        ((31569335:ℝ) + 5760)/100000000 := by
      have hT : ((L.map (fun p => (Finset.range 15).sum (fun j => 100000000 / ((j+2) * p^(j+2))))).sum) = 31569335 := by
        decide +kernel
      have hInner : ∀ p : ℕ,
          (∑ j ∈ Finset.range 15, (((100000000 / ((j+2) * p^(j+2)) + 1 : ℕ)) : ℝ)) =
            (((Finset.range 15).sum (fun j : ℕ => (100000000 / ((j+2) * p^(j+2)) : ℕ)) : ℕ) : ℝ) + 15 := by
        intro p
        have hnat : (∑ j ∈ Finset.range 15, (100000000 / ((j+2) * p^(j+2)) + 1)) =
            (∑ j ∈ Finset.range 15, (100000000 / ((j+2) * p^(j+2)) : ℕ)) + 15 := by
          rw [Finset.sum_add_distrib]; simp
        rw [← Nat.cast_sum, hnat]; push_cast; ring
      have hnum : (∑ p ∈ L.toFinset, (∑ j ∈ Finset.range 15,
            (((100000000 / ((j+2) * p^(j+2)) + 1 : ℕ)) : ℝ))) =
          (31569335:ℝ) + 5760 := by
        calc
          (∑ p ∈ L.toFinset, (∑ j ∈ Finset.range 15,
              (((100000000 / ((j+2) * p^(j+2)) + 1 : ℕ)) : ℝ)))
              = ∑ p ∈ L.toFinset, (((((Finset.range 15).sum
                  (fun j : ℕ => (100000000 / ((j+2) * p^(j+2)) : ℕ))) : ℕ) : ℝ) + (15:ℝ)) := by
                  apply Finset.sum_congr rfl; intro p hp; exact hInner p
          _ = (∑ p ∈ L.toFinset, ((((Finset.range 15).sum
                  (fun j : ℕ => (100000000 / ((j+2) * p^(j+2)) : ℕ))) : ℕ) : ℝ)) +
                (∑ p ∈ L.toFinset, (15:ℝ)) := by
                rw [← Finset.sum_add_distrib]
          _ = (31569335:ℝ) + 5760 := by
                have hcard : L.length = 384 := by rfl
                have hsum15 : (∑ p ∈ L.toFinset, (15:ℝ)) = 5760 := by
                  rw [Finset.sum_const, List.toFinset_card_of_nodup hLnd, hcard]; norm_num
                have hsumT : (∑ p ∈ L.toFinset, ((((Finset.range 15).sum
                    (fun j : ℕ => (100000000 / ((j+2) * p^(j+2)) : ℕ))) : ℕ) : ℝ)) = (31569335:ℝ) := by
                  rw [← Nat.cast_sum, List.sum_toFinset _ hLnd, hT]; norm_num
                rw [hsum15, hsumT]
      calc
        (∑ p ∈ L.toFinset, (∑ j ∈ Finset.range 15, (1:ℝ)/(((j:ℝ)+2) * (p:ℝ)^(j+2))))
          ≤ ∑ p ∈ L.toFinset, (∑ j ∈ Finset.range 15,
              (((100000000 / ((j+2) * p^(j+2)) + 1 : ℕ)) : ℝ)/100000000) := by
            apply Finset.sum_le_sum; intro p hp; apply Finset.sum_le_sum; intro j hj
            have hp0 : 0 < p := (hLprime p (List.mem_toFinset.mp hp)).pos
            have hpos : 0 < (j + 2) * p^(j+2) := by positivity
            have h := one_div_le_scaled ((j+2) * p^(j+2)) 100000000 hpos (by norm_num)
            convert h using 1; push_cast; ring
        _ = (∑ p ∈ L.toFinset, (∑ j ∈ Finset.range 15,
              (((100000000 / ((j+2) * p^(j+2)) + 1 : ℕ)) : ℝ)))/100000000 := by
            rw [Finset.sum_div]
            apply Finset.sum_congr rfl; intro p hp; rw [Finset.sum_div]
        _ = ((31569335:ℝ) + 5760)/100000000 := by rw [hnum]
    have hC : (∑ p ∈ L.toFinset, 1/(((p:ℝ)-1) * (p:ℝ)^16)) ≤ 1/16384 := by
      have hbound_each : ∀ p ∈ L.toFinset, 1/(((p:ℝ)-1) * (p:ℝ)^16) ≤
          (1/16384:ℝ) * (((1:ℝ)/((p:ℝ)-1)) - 1/(p:ℝ)) := by
        intro p hp
        have hpn := hLprime p (List.mem_toFinset.mp hp)
        have hp2 : (2:ℝ) ≤ p := by exact_mod_cast hpn.two_le
        have hp0 : (0:ℝ) < p := by linarith
        have hpm1 : (0:ℝ) < (p:ℝ)-1 := by linarith
        have hRHS : (((1:ℝ)/((p:ℝ)-1)) - 1/(p:ℝ)) = 1/(((p:ℝ)-1)*p) := by
          field_simp [hpm1.ne', hp0.ne']; ring
        rw [hRHS]
        rw [div_le_iff₀ (by positivity : (0:ℝ) < ((p:ℝ)-1)*(p:ℝ)^16)]
        have hp15 : (16384:ℝ) ≤ (p:ℝ)^15 := by
          have h2 : (2:ℝ)^15 ≤ (p:ℝ)^15 := pow_le_pow_left₀ (by norm_num) hp2 15
          norm_num at h2 ⊢; linarith
        have hmul : (1/16384:ℝ) * (1/(((p:ℝ)-1)*p)) * (((p:ℝ)-1)*(p:ℝ)^16) = (p:ℝ)^15 / 16384 := by
          field_simp [hpm1.ne', hp0.ne']
        rw [hmul, le_div_iff₀ (by norm_num : (0:ℝ) < 16384)]
        nlinarith
      have hsum1 := Finset.sum_le_sum hbound_each
      have hLsub : L.toFinset ⊆ Finset.Icc (2:ℕ) 2657 := by
        intro p hp
        rw [List.mem_toFinset] at hp
        have hpn := hLprime p hp
        rw [Finset.mem_Icc]
        constructor
        · exact hpn.two_le
        · exact hLlt p hp
      have hnonneg_p : ∀ n : ℕ, n ∈ Finset.Icc (2:ℕ) 2657 → 0 ≤ ((1:ℝ)/((n:ℝ)-1) - 1/(n:ℝ)) := by
        intro n hn
        rw [Finset.mem_Icc] at hn
        have hn2 : (2:ℝ) ≤ (n:ℝ) := by exact_mod_cast hn.1
        have hn1 : (0:ℝ) < (n:ℝ)-1 := by linarith
        have hle : (1:ℝ)/(n:ℝ) ≤ 1/((n:ℝ)-1) := by
          apply one_div_le_one_div_of_le hn1; linarith
        linarith
      have hsum2 : (∑ p ∈ L.toFinset, (((1:ℝ)/((p:ℝ)-1)) - 1/(p:ℝ))) ≤
          ∑ n ∈ Finset.Icc (2:ℕ) 2657, ((1:ℝ)/((n:ℝ)-1) - 1/(n:ℝ)) :=
        Finset.sum_le_sum_of_subset_of_nonneg hLsub (by intro n hn hns; exact hnonneg_p n hn)
      calc (∑ p ∈ L.toFinset, 1/(((p:ℝ)-1) * (p:ℝ)^16))
          ≤ ∑ p ∈ L.toFinset, (1/16384:ℝ) * (((1:ℝ)/((p:ℝ)-1)) - 1/(p:ℝ)) := hsum1
        _ = (1/16384) * (∑ p ∈ L.toFinset, (((1:ℝ)/((p:ℝ)-1)) - 1/(p:ℝ))) := by rw [Finset.mul_sum]
        _ ≤ (1/16384) * 1 := by
            apply mul_le_mul_of_nonneg_left _ (by norm_num)
            exact hsum2.trans sum_Icc_telescope
        _ = 1/16384 := by ring
    rw [Finset.sum_add_distrib] at hA
    have hC2 := add_le_add hB hC
    linarith
  have htail := tail_le g hg_nonneg hg_le
  have hB0 : (((31569335:ℝ) + 5760)/100000000 + 1/16384 + 2/2657) ≤ (32:ℝ)/100 := by norm_num
  have hgtot : (∑' n : ℕ, g n) ≤ (32:ℝ)/100 := by
    have := add_le_add hBfin htail
    linarith
  rw [hMeq]
  have hgamma := gamma_gt_57
  linarith


/-- LEAF. Schoenfeld Corollary 2 p. 340 display 6.21, upper half.
The written proof on p. 340 is used in Corollary 3 p. 341 display 6.27.
The common constant is the proved prime reciprocal limit. Restrict to x at least 64.
Source https://doi.org/10.1090/S0025-5718-1976-0457374-X. -/
theorem rh_reciprocal_upper (hRH : RiemannHypothesis) (x : ℝ) (hx : 64 ≤ x) :
    (∑ p ∈ Nat.primesLE ⌊x⌋₊, (1 : ℝ) / p) ≤
      log (log x) + DecompC169c.mertensConstant + (3 * log x + 4) / (8 * π * √x) := by
  by_cases hx2657 : 2657 ≤ x
  · have h := Reciprocal333.reciprocal_upper_of_prime_count
      PublishedInputs232.lemma1_schoenfeld hRH x hx2657
    simpa [PrimeAbel333.reciprocalSum] using h
  · have hsmall := reciprocal_upper_small x hx (lt_of_not_ge hx2657)
    have hM := mertensConstant_ge_quarter
    have hcorr : (0 : ℝ) ≤ (3 * log x + 4) / (8 * π * √x) := by
      have hx0 : 0 < x := by linarith
      have hlog : 0 < log x := log_pos (by linarith)
      positivity
    linarith

/-- The lower half of Schoenfeld Corollary 3 p. 341 display 6.23.
The finite logarithmic correction and exponential inequality are proved.
CONDITIONAL ON the sharp RH reciprocal estimate. -/
theorem rh_mertens_lower (hRH : RiemannHypothesis) (x : ℝ) (hx : 64 ≤ x) :
    exp (-eulerMascheroniConstant) / log x *
      (1 - (3 * log x + 5) / (8 * π * √x)) ≤
        ∏ p ∈ Nat.primesLE ⌊x⌋₊, (1 - 1 / (p : ℝ)) := by
  apply Mertens410.ordinary_product_lower_of_reciprocal x _ (by linarith)
  have h := rh_reciprocal_upper hRH x hx
  have he : (3 * log x + 4) / (8 * π * √x) ≤ (3 * log x + 5) / (8 * π * √x) :=
    div_le_div_of_nonneg_right (by linarith) (by positivity)
  linarith

/-- The exact sealed density_lower statement from the ordinary Mertens leaf
and the clean finite corrections. Journal Lemma 10 p. 1227.
CONDITIONAL ON the open Schoenfeld leaf. -/
theorem density_lower (n : ℕ) (hG : GRH) (hn : (4e18 : ℝ) ≤ n) (hev : Even n) :
    8 * UNfull n / log n * (1 - 0.62 * log n / (n : ℝ) ^ (1 / 16 : ℝ)) ≤
      DecompC169a.density n := by
  apply Density410.density_lower_of_mertens n hn hev
  apply rh_mertens_lower (RH148.rh_of_grh hG)
  change (64 : ℝ) ≤ (n : ℝ) ^ (1 / 8 : ℝ)
  rw [one_div]
  apply (le_rpow_inv_iff_of_pos (by norm_num : (0 : ℝ) ≤ 64)
    (Nat.cast_nonneg n) (by norm_num : (0 : ℝ) < 8)).mpr
  rw [show (8 : ℝ) = (8 : ℕ) by norm_num, rpow_natCast]
  calc
    (64 : ℝ) ^ (8 : ℕ) = 281474976710656 := by norm_num
    _ ≤ (n : ℝ) := by linarith

end
end LeanLab.BS2022GRH.Decomp410a
#print axioms LeanLab.BS2022GRH.Decomp410a.rh_mertens_lower

#print axioms LeanLab.BS2022GRH.Decomp410a.density_lower

#print axioms LeanLab.BS2022GRH.Decomp410a.rh_reciprocal_upper
