import LeanLab.HelfgottArcs.SPLIT_typeI__eq52

namespace LeanLab.HelfgottArcs.Decomp119LeavesI1
open LeanLab.HelfgottArcs.Decomp119
open Finset

private lemma x0_rpow_third_f9c2v : ((2.16e20 : ℝ) ^ ((1 : ℝ) / 3)) = 6e6 := by
  have h : (2.16e20 : ℝ) = (6e6 : ℝ) ^ (3 : ℕ) := by norm_num
  rw [h, ← Real.rpow_natCast (6e6 : ℝ) 3,
    ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 6e6)]
  norm_num

private lemma sqrt6_bounds_f9c2v :
    (2.4494 : ℝ) < Real.sqrt 6 ∧ Real.sqrt 6 < 2.4502 := by
  constructor
  · rw [Real.lt_sqrt (by norm_num)]; norm_num
  · rw [Real.sqrt_lt' (by norm_num)]; norm_num

private lemma U_x0_eq_f9c2v :
    U (2.16e20) = 3000000000 * Real.sqrt 6 := by
  unfold U
  rw [x0_rpow_third_f9c2v]
  ring

private lemma U_x0_bounds_f9c2v :
    (7348200000 : ℝ) ≤ U (2.16e20) ∧ U (2.16e20) ≤ 7350600000 := by
  have hs := sqrt6_bounds_f9c2v
  have hU := U_x0_eq_f9c2v
  constructor <;> nlinarith

private lemma q0_odd_f9c2v : Odd 4849845 := by decide

private lemma q0_moebius_f9c2v :
    (ArithmeticFunction.moebius 4849845 : ℤ) = -1 := by decide +kernel

private lemma floor_U_div_q_f9c2v :
    (4849845 * 1515 : ℕ) ≤ ⌊U (2.16e20)⌋₊ ∧
      ⌊U (2.16e20)⌋₊ < 4849845 * 1516 := by
  have hU := U_x0_bounds_f9c2v
  have hU0 : (0 : ℝ) ≤ U (2.16e20) := by linarith
  constructor
  · rw [Nat.le_floor_iff hU0]
    have h1 : ((4849845 * 1515 : ℕ) : ℝ) = 7347515175 := by norm_num
    push_cast
    norm_num
    linarith
  · rw [Nat.floor_lt hU0]
    have h1 : ((4849845 * 1516 : ℕ) : ℝ) = 7352365020 := by norm_num
    push_cast
    norm_num
    linarith

private lemma finite_pos_upper_f9c2v :
    (∑ r ∈ ((Finset.Icc 1 1515).filter
        (fun r => Odd r ∧ Nat.Coprime r 4849845 ∧
          (ArithmeticFunction.moebius r : ℤ) = -1)),
      (1000000 + r - 1) / r) ≤ 801000 := by
  decide +kernel

private lemma finite_pos_lower_f9c2v :
    (800000 : ℕ) ≤
      ∑ r ∈ ((Finset.Icc 1 1515).filter
        (fun r => Odd r ∧ Nat.Coprime r 4849845 ∧
          (ArithmeticFunction.moebius r : ℤ) = -1)),
        (1000000 : ℕ) / r := by
  decide +kernel

private lemma finite_neg_upper_f9c2v :
    (∑ r ∈ ((Finset.Icc 1 1515).filter
        (fun r => Odd r ∧ 1 < r ∧ Nat.Coprime r 4849845 ∧
          (ArithmeticFunction.moebius r : ℤ) = 1)),
      (1000000 + r - 1) / r) ≤ 17000 := by
  decide +kernel

private lemma finite_neg_lower_f9c2v :
    (16800 : ℕ) ≤
      ∑ r ∈ ((Finset.Icc 1 1515).filter
        (fun r => Odd r ∧ 1 < r ∧ Nat.Coprime r 4849845 ∧
          (ArithmeticFunction.moebius r : ℤ) = 1)),
        (1000000 : ℕ) / r := by
  decide +kernel

private lemma eta2_lattice_bounds_f9c2v
    (x m : ℝ) (hx : 0 < x) (hm : 0 < m) (hm1 : 1 ≤ m) (h4m : 4 * m ≤ x) :
    x / (2 * m) - 4 * Real.log 2 ≤
        ∑ k ∈ Finset.range (Nat.ceil x), eta2 (m * (2 * (k : ℝ) + 1) / x) ∧
      (∑ k ∈ Finset.range (Nat.ceil x), eta2 (m * (2 * (k : ℝ) + 1) / x)) ≤
        x / (2 * m) + 8 * Real.log 2 := by
  set N : ℕ := Nat.ceil x with hNdef
  set g : ℝ → ℝ := fun u : ℝ => eta2 (m * (2 * u + 1) / x) with hgdef
  have hNge : x ≤ (N : ℝ) := Nat.le_ceil x
  have hNpos : 0 < N := Nat.ceil_pos.mpr hx
  set uc : ℝ := (x / (2 * m) - 1) / 2 with hucdef
  have hx2m_ge : (2 : ℝ) ≤ x / (2 * m) := by
    rw [le_div_iff₀ (by positivity : (0 : ℝ) < 2 * m)]
    nlinarith [h4m]
  have huc_ge : (1 / 2 : ℝ) ≤ uc := by
    rw [hucdef]; linarith
  set K : ℕ := Nat.floor uc with hKdef
  have hKle_uc : (K : ℝ) ≤ uc := Nat.floor_le (by linarith)
  have huc_lt_K1 : uc < (K : ℝ) + 1 := Nat.lt_floor_add_one uc
  have hK1ltN : K + 1 < N := by
    have huc1 : (K : ℝ) + 1 ≤ uc + 1 := by linarith [huc_lt_K1.le]
    have huc_ub : uc + 1 < x := by
      rw [hucdef]
      have hdiv : x / (2 * m) ≤ x / 2 := by
        apply div_le_div_of_nonneg_left hx.le (by norm_num : (0 : ℝ) < 2)
        nlinarith [hm1]
      nlinarith [h4m, hx, hm, hm1]
    have h3 : ((K + 1 : ℕ) : ℝ) < (N : ℝ) := by
      have hcast : ((K + 1 : ℕ) : ℝ) = (K : ℝ) + 1 := by push_cast; ring
      rw [hcast]
      exact lt_of_le_of_lt huc1 (lt_of_lt_of_le huc_ub hNge)
    exact_mod_cast h3
  have hKltN : K < N := lt_trans (Nat.lt_succ_self K) hK1ltN
  have hgcont : Continuous g := by
    rw [hgdef]
    exact eta2_continuous.comp (by fun_prop : Continuous fun u : ℝ => m * (2 * u + 1) / x)
  have harg_le_of_le_uc : ∀ u ≤ uc, m * (2 * u + 1) / x ≤ 1 / 2 := by
    intro u hu
    have h1 : 2 * u + 1 ≤ x / (2 * m) := by
      have h2 := mul_le_mul_of_nonneg_left hu (by norm_num : (0 : ℝ) ≤ 2)
      rw [hucdef] at h2
      linarith
    rw [div_le_iff₀ hx]
    have h3 : (2 * u + 1) * (2 * m) ≤ x := by
      have hh := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * m)).mp h1
      linarith
    nlinarith [h3, hm]
  have harg_ge_of_ge_uc : ∀ u, uc ≤ u → (1 / 2 : ℝ) ≤ m * (2 * u + 1) / x := by
    intro u hu
    have h1 : x / (2 * m) ≤ 2 * u + 1 := by
      have h2 := mul_le_mul_of_nonneg_left hu (by norm_num : (0 : ℝ) ≤ 2)
      have h3 : 2 * uc = x / (2 * m) - 1 := by rw [hucdef]; ring
      linarith
    rw [le_div_iff₀ hx]
    have h3 : x ≤ (2 * u + 1) * (2 * m) := by
      have hh := (div_le_iff₀ (by positivity : (0 : ℝ) < 2 * m)).mp h1
      linarith
    nlinarith [h3, hm]
  have hmono : MonotoneOn g (Set.Iic uc) := by
    intro u1 hu1 u2 hu2 h12
    rw [hgdef]
    have hle2 : m * (2 * u2 + 1) / x ≤ 1 / 2 := harg_le_of_le_uc u2 hu2
    have hle1 : m * (2 * u1 + 1) / x ≤ 1 / 2 := le_trans
      (by
        apply div_le_div_of_nonneg_right _ hx.le
        nlinarith [h12, hm]) hle2
    have h12' : m * (2 * u1 + 1) / x ≤ m * (2 * u2 + 1) / x := by
      apply div_le_div_of_nonneg_right _ hx.le
      nlinarith [h12, hm]
    exact eta2_monotone_left325 hle1 hle2 h12'
  have hanti : AntitoneOn g (Set.Ici uc) := by
    intro u1 hu1 u2 hu2 h12
    rw [hgdef]
    have hge1 : (1 / 2 : ℝ) ≤ m * (2 * u1 + 1) / x := harg_ge_of_ge_uc u1 hu1
    have h12' : m * (2 * u1 + 1) / x ≤ m * (2 * u2 + 1) / x := by
      apply div_le_div_of_nonneg_right _ hx.le
      nlinarith [h12, hm]
    have hge2 : (1 / 2 : ℝ) ≤ m * (2 * u2 + 1) / x := le_trans hge1 h12'
    exact eta2_antitone_right325 hge1 hge2 h12'
  have hg0 : g 0 = 0 := by
    rw [hgdef]
    simp only [Nat.cast_zero, mul_zero, zero_add, mul_one]
    by_contra hne
    have hpos : 0 < eta2 (m / x) :=
      lt_of_le_of_ne (eta2_nonneg _) (Ne.symm hne)
    have hmem := (eta2_pos_iff (m / x)).mp hpos
    rw [Set.mem_Ioo] at hmem
    have hlt : (1 / 4 : ℝ) * x < m := (lt_div_iff₀ hx).mp hmem.1
    nlinarith [h4m, hlt]
  have hgN : g N = 0 := by
    rw [hgdef]
    apply eta2_of_gt
    have hxlt : x < m * (2 * (N : ℝ) + 1) := by
      have h1 : (2 * (N : ℝ) + 1) ≤ m * (2 * (N : ℝ) + 1) := by
        have hN0 : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hNpos
        nlinarith [hm1, hN0]
      have h2 : x < 2 * (N : ℝ) + 1 := by linarith [hNge]
      exact lt_of_lt_of_le h2 h1
    rw [lt_div_iff₀ hx]
    nlinarith [hxlt]
  have hf_support : Function.support (fun t : ℝ => eta2 (m * t / x)) ⊆
      Set.Ioc (1 : ℝ) (2 * (N : ℝ) + 1) := by
    intro t ht
    have hpos : 0 < eta2 (m * t / x) :=
      lt_of_le_of_ne (eta2_nonneg _) (Ne.symm ht)
    have hmem := (eta2_pos_iff (m * t / x)).mp hpos
    rw [Set.mem_Ioo] at hmem
    constructor
    · have hlt : (1 / 4 : ℝ) * x < m * t := (lt_div_iff₀ hx).mp hmem.1
      have ht0 : 0 < t := by
        nlinarith [hlt, h4m, hm]
      nlinarith [hlt, h4m, hm]
    · have hlt : m * t < x := by
        have := (div_lt_iff₀ hx).mp hmem.2
        linarith
      have ht0 : 0 < t := by
        have hlt2 : (1 / 4 : ℝ) * x < m * t := (lt_div_iff₀ hx).mp hmem.1
        nlinarith [hlt2, h4m, hm]
      nlinarith [hlt, hm1, hNge, ht0]
  have hfull : (∫ t : ℝ, eta2 (m * t / x)) = x / m := by
    have hfun : (fun t : ℝ => eta2 (m * t / x)) =
        fun t : ℝ => eta2 ((m / x) * t) := by
      funext t
      congr 1
      field_simp [hx.ne']
    rw [hfun, MeasureTheory.Measure.integral_comp_mul_left (fun y : ℝ => eta2 y) (m / x)]
    have hcpos : 0 < m / x := div_pos hm hx
    rw [abs_of_pos (inv_pos.mpr hcpos)]
    simp only [smul_eq_mul, integral_eta2]
    field_simp [hx.ne', hm.ne']
  have hint_eq_full : (∫ t in (1 : ℝ)..(2 * (N : ℝ) + 1), eta2 (m * t / x)) =
      ∫ t : ℝ, eta2 (m * t / x) :=
    intervalIntegral.integral_eq_integral_of_support_subset hf_support
  have hint_main : (∫ u in (0 : ℝ)..(N : ℝ), g u) = x / (2 * m) := by
    rw [hgdef]
    have hcomp := intervalIntegral.integral_comp_mul_add
      (f := fun t : ℝ => eta2 (m * t / x)) (a := (0 : ℝ)) (b := (N : ℝ))
      (c := (2 : ℝ)) (d := (1 : ℝ)) (by norm_num)
    rw [hcomp]
    simp only [mul_zero, zero_add, one_mul, smul_eq_mul]
    rw [hint_eq_full, hfull]
    field_simp [hx.ne', hm.ne']
  have hintK : (∫ u in (K : ℝ)..(K : ℝ) + 1, g u) ≤ 4 * Real.log 2 := by
    have hmi : IntervalIntegrable g MeasureTheory.volume (K : ℝ) ((K : ℝ) + 1) :=
      hgcont.intervalIntegrable _ _
    have hci : IntervalIntegrable (fun _ : ℝ => (4 * Real.log 2 : ℝ))
        MeasureTheory.volume (K : ℝ) ((K : ℝ) + 1) := intervalIntegrable_const
    have hb := intervalIntegral.integral_mono_on
      (μ := MeasureTheory.volume) (f := g)
      (g := fun _ : ℝ => (4 * Real.log 2 : ℝ)) (a := (K : ℝ)) (b := (K : ℝ) + 1)
      (by linarith) hmi hci (fun u _ => eta2_le _)
    simpa using hb
  have hintK0 : 0 ≤ ∫ u in (K : ℝ)..(K : ℝ) + 1, g u := by
    apply intervalIntegral.integral_nonneg (by linarith)
    intro u _
    exact eta2_nonneg _
  have hKmono : MonotoneOn g (Set.Icc (0 : ℝ) (K : ℝ)) := by
    intro a ha b hb hab
    exact hmono (show a ≤ uc from le_trans ha.2 hKle_uc)
      (show b ≤ uc from le_trans hb.2 hKle_uc) hab
  have hAntiKN : AntitoneOn g (Set.Icc ((K : ℝ) + 1) (N : ℝ)) := by
    intro a ha b hb hab
    exact hanti (show uc ≤ a from le_trans huc_lt_K1.le ha.1)
      (show uc ≤ b from le_trans huc_lt_K1.le hb.1) hab
  have hsplitN : (K + 1) + (N - (K + 1)) = N := Nat.add_sub_cancel' (le_of_lt hK1ltN)
  have hsum_split : (∑ k ∈ Finset.range N, g k) =
      (∑ k ∈ Finset.range (K + 1), g k) +
        ∑ i ∈ Finset.range (N - (K + 1)), g (((K + 1 : ℕ) : ℝ) + i) := by
    have h := Finset.sum_range_add (fun k : ℕ => g (k : ℝ)) (K + 1) (N - (K + 1))
    rw [hsplitN] at h
    simpa only [Nat.cast_add] using h
  have hcastKN : ((K + 1 : ℕ) : ℝ) = (K : ℝ) + 1 := by push_cast; ring
  have hsum_range_eq : (∑ i ∈ Finset.range (N - (K + 1)),
        g (((K + 1 : ℕ) : ℝ) + i)) =
      ∑ i ∈ Finset.range (N - (K + 1)), g ((K : ℝ) + 1 + i) := by
    apply Finset.sum_congr rfl
    intro i hi
    rw [hcastKN]
  have hLlow : (∫ u in (0 : ℝ)..(K : ℝ), g u) ≤
      ∑ k ∈ Finset.range (K + 1), g (k : ℝ) := by
    have h := MonotoneOn.integral_le_sum (f := g) (x₀ := (0 : ℝ)) (a := K)
      (by simpa using hKmono)
    have h' : (∫ u in (0 : ℝ)..(K : ℝ), g u) ≤
        ∑ i ∈ Finset.range K, g (((i + 1 : ℕ)) : ℝ) := by
      simpa using h
    rw [Finset.sum_range_succ' (fun k : ℕ => g (k : ℝ)) K]
    simp only [Nat.cast_zero]
    rw [hg0, add_zero]
    exact h' 
  have hsub_eq : ((N - (K + 1) : ℕ) : ℝ) = (N : ℝ) - ((K : ℝ) + 1) := by
    have h : ((K + 1 + (N - (K + 1)) : ℕ) : ℝ) = (N : ℝ) := by
      rw [show K + 1 + (N - (K + 1)) = N by omega]
    push_cast at h
    linarith
  have hx0a : (K : ℝ) + 1 + ((N - (K + 1) : ℕ) : ℝ) = (N : ℝ) := by
    rw [hsub_eq]; ring
  have hRlow : (∫ u in ((K : ℝ) + 1)..(N : ℝ), g u) ≤
      ∑ i ∈ Finset.range (N - (K + 1)), g ((K : ℝ) + 1 + i) := by
    have hAnti2 : AntitoneOn g (Set.Icc ((K : ℝ) + 1)
        (((K : ℝ) + 1) + ((N - (K + 1) : ℕ) : ℝ))) := by
      simpa only [hx0a] using hAntiKN
    have h := AntitoneOn.integral_le_sum (f := g) (x₀ := (K : ℝ) + 1)
      (a := N - (K + 1)) hAnti2
    simpa only [hx0a] using h
  have hint_adj1 : (∫ u in (0 : ℝ)..(K : ℝ), g u) + (∫ u in (K : ℝ)..(K : ℝ) + 1, g u) =
      ∫ u in (0 : ℝ)..((K : ℝ) + 1), g u := by
    have h := intervalIntegral.integral_add_adjacent_intervals
      (μ := MeasureTheory.volume) (f := g) (a := (0 : ℝ)) (b := (K : ℝ)) (c := (K : ℝ) + 1)
      (hgcont.intervalIntegrable (μ := MeasureTheory.volume) _ _)
      (hgcont.intervalIntegrable (μ := MeasureTheory.volume) _ _)
    simpa using h
  have hint_adj2 : (∫ u in (0 : ℝ)..((K : ℝ) + 1), g u) +
        (∫ u in ((K : ℝ) + 1)..(N : ℝ), g u) = ∫ u in (0 : ℝ)..(N : ℝ), g u := by
    have h := intervalIntegral.integral_add_adjacent_intervals
      (μ := MeasureTheory.volume) (f := g) (a := (0 : ℝ)) (b := ((K : ℝ) + 1)) (c := (N : ℝ))
      (hgcont.intervalIntegrable (μ := MeasureTheory.volume) _ _)
      (hgcont.intervalIntegrable (μ := MeasureTheory.volume) _ _)
    exact h
  have hLup : (∑ k ∈ Finset.range (K + 1), g (k : ℝ)) ≤
      (∫ u in (0 : ℝ)..(K : ℝ), g u) + 4 * Real.log 2 := by
    rw [Finset.sum_range_succ]
    have h := MonotoneOn.sum_le_integral (f := g) (x₀ := (0 : ℝ)) (a := K)
      (by simpa using hKmono)
    have h' : (∑ k ∈ Finset.range K, g (k : ℝ)) ≤ ∫ u in (0 : ℝ)..(K : ℝ), g u := by
      simpa using h
    have hKt : g (K : ℝ) ≤ 4 * Real.log 2 := by
      rw [hgdef]; exact eta2_le _
    linarith
  have hRup : (∑ i ∈ Finset.range (N - (K + 1)), g ((K : ℝ) + 1 + i)) ≤
      (∫ u in ((K : ℝ) + 1)..(N : ℝ), g u) + 4 * Real.log 2 := by
    set a : ℕ := N - (K + 1) with hadef
    have ha1 : 1 ≤ a := by omega
    have hsum_eq : ((K : ℝ) + 1) + (a : ℝ) = (N : ℝ) := by
      rw [hadef]
      exact hx0a
    have hAnti2 : AntitoneOn g (Set.Icc ((K : ℝ) + 1) (((K : ℝ) + 1) + (a : ℝ))) := by
      simpa only [hsum_eq] using hAntiKN
    have hRu := AntitoneOn.sum_le_integral (f := g)
      (x₀ := (K : ℝ) + 1) (a := a) hAnti2
    have hRu' : (∑ i ∈ Finset.range a,
        g ((K : ℝ) + 1 + ((i : ℝ) + 1))) ≤
        ∫ u in ((K : ℝ) + 1)..(N : ℝ), g u := by
      have hpred : ∀ i : ℕ, g (((K : ℝ) + 1) + ((i + 1 : ℕ) : ℝ)) =
          g ((K : ℝ) + 1 + ((i : ℝ) + 1)) := by
        intro i; push_cast; ring_nf
      simpa only [hsum_eq, hpred] using hRu
    have hT := Finset.sum_range_succ
      (fun i : ℕ => g ((K : ℝ) + 1 + ((i : ℝ) + 1))) (a - 1)
    rw [show (a - 1) + 1 = a by omega] at hT
    have hlast : g ((K : ℝ) + 1 + (((a - 1 : ℕ) : ℝ) + 1)) = 0 := by
      have harg : (K : ℝ) + 1 + (((a - 1 : ℕ) : ℝ) + 1) = (N : ℝ) := by
        have hca : (((a - 1 : ℕ) : ℝ) + 1) = (a : ℝ) := by
          have hh := Nat.sub_add_cancel ha1
          exact_mod_cast hh
        rw [hca, hsum_eq]
      rw [harg, hgN]
    have hT' : (∑ i ∈ Finset.range a,
          g ((K : ℝ) + 1 + ((i : ℝ) + 1))) =
        ∑ i ∈ Finset.range (a - 1),
          g ((K : ℝ) + 1 + ((i : ℝ) + 1)) := by
      rw [hT, hlast, add_zero]
    have hL := Finset.sum_range_succ'
      (fun i : ℕ => g ((K : ℝ) + 1 + (i : ℝ))) (a - 1)
    rw [show (a - 1) + 1 = a by omega] at hL
    have hK1term : g ((K : ℝ) + 1) ≤ 4 * Real.log 2 := by
      rw [hgdef]; exact eta2_le _
    have hL' : (∑ i ∈ Finset.range a, g ((K : ℝ) + 1 + (i : ℝ))) =
        g ((K : ℝ) + 1) +
            ∑ i ∈ Finset.range a, g ((K : ℝ) + 1 + ((i : ℝ) + 1)) := by
      rw [hL, hT']
      simp only [Nat.cast_zero, add_zero]
      rw [add_comm]
      congr 1
      apply Finset.sum_congr rfl
      intro i hi
      congr 1
      push_cast
      ring
    calc (∑ i ∈ Finset.range a, g ((K : ℝ) + 1 + (i : ℝ)))
        = g ((K : ℝ) + 1) +
            ∑ i ∈ Finset.range a, g ((K : ℝ) + 1 + ((i : ℝ) + 1)) := hL' 
      _ ≤ 4 * Real.log 2 + ∫ u in ((K : ℝ) + 1)..(N : ℝ), g u :=
          add_le_add hK1term hRu'
      _ = (∫ u in ((K : ℝ) + 1)..(N : ℝ), g u) + 4 * Real.log 2 := by ring
  constructor
  · have hlow : (∑ k ∈ Finset.range N, g (k : ℝ)) ≥
        (∫ u in (0 : ℝ)..(K : ℝ), g u) +
          ∫ u in ((K : ℝ) + 1)..(N : ℝ), g u := by
      rw [hsum_split, hsum_range_eq]
      linarith [hLlow, hRlow]
    linarith [hlow, hint_adj1, hint_adj2, hint_main, hintK]
  · have hup : (∑ k ∈ Finset.range N, g (k : ℝ)) ≤
        (∫ u in (0 : ℝ)..(K : ℝ), g u) +
          (∫ u in ((K : ℝ) + 1)..(N : ℝ), g u) + 8 * Real.log 2 := by
      rw [hsum_split, hsum_range_eq]
      have hR := hRup
      have hcomb := add_le_add hLup hR
      refine le_trans hcomb (le_of_eq ?_)
      ring_nf
    have hle := hint_adj1
    have hle2 := hint_adj2
    have hI0K_IK1N_le : (∫ u in (0 : ℝ)..(K : ℝ), g u) +
        (∫ u in ((K : ℝ) + 1)..(N : ℝ), g u) = x / (2 * m) -
          ∫ u in (K : ℝ)..(K : ℝ) + 1, g u := by
      linarith
    linarith [hup, hI0K_IK1N_le, hintK0]

private lemma Tf_bounds_f9c2v
    (x m : ℝ) (hx : 0 < x) (hm : 0 < m) (hm1 : 1 ≤ m) (h4m : 4 * m ≤ x) :
    (∑ k ∈ Finset.range (Nat.ceil x),
        Real.log (2 * (k : ℝ) + 1) *
          eta2 (m * (2 * (k : ℝ) + 1) / x)) ≥
      (x / (2 * m)) * Real.log (x / m) -
        Real.log 4 * (x / (2 * m)) - 4 * Real.log 2 * Real.log x ∧
    (∑ k ∈ Finset.range (Nat.ceil x),
        Real.log (2 * (k : ℝ) + 1) *
          eta2 (m * (2 * (k : ℝ) + 1) / x)) ≤
      (x / (2 * m)) * Real.log (x / m) +
        8 * Real.log 2 * Real.log x := by
  set N : ℕ := Nat.ceil x with hNdef
  set S : ℝ := ∑ k ∈ Finset.range N,
    eta2 (m * (2 * (k : ℝ) + 1) / x) with hSdef
  set T : ℝ := ∑ k ∈ Finset.range N,
    Real.log (2 * (k : ℝ) + 1) *
      eta2 (m * (2 * (k : ℝ) + 1) / x) with hTdef
  have hS := eta2_lattice_bounds_f9c2v x m hx hm hm1 h4m
  have hxm_pos : 0 < x / m := div_pos hx hm
  have hlog4_le : Real.log 4 ≤ Real.log (x / m) := by
    apply Real.log_le_log (by norm_num)
    rw [le_div_iff₀ hm]
    exact h4m
  have hlogdiv_le_logx : Real.log (x / m) ≤ Real.log x := by
    apply Real.log_le_log hxm_pos
    rw [div_le_iff₀ hm]
    nlinarith [hx, hm1]
  have hlog2_nn : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hlog4_nn : 0 ≤ Real.log 4 :=
    Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 4)
  have hlow_term : ∀ k ∈ Finset.range N,
      (Real.log (x / m) - Real.log 4) *
          eta2 (m * (2 * (k : ℝ) + 1) / x) ≤
        Real.log (2 * (k : ℝ) + 1) *
          eta2 (m * (2 * (k : ℝ) + 1) / x) := by
    intro k hk
    set n : ℝ := 2 * (k : ℝ) + 1 with hndef
    have hnpos : 0 < n := by rw [hndef]; positivity
    have hmain : Real.log n = Real.log (x / m) + Real.log (m * n / x) := by
      have hprod : (x / m) * (m * n / x) = n := by
        field_simp [hx.ne', hm.ne']
      calc Real.log n = Real.log ((x / m) * (m * n / x)) := by rw [hprod]
        _ = Real.log (x / m) + Real.log (m * n / x) :=
          Real.log_mul (by positivity) (by positivity)
    by_cases hz : eta2 (m * (2 * (k : ℝ) + 1) / x) = 0
    · rw [hz, mul_zero, mul_zero]
    · have hpos : 0 < eta2 (m * (2 * (k : ℝ) + 1) / x) := by
        apply lt_of_le_of_ne (eta2_nonneg _)
        exact Ne.symm hz
      have hmem := (eta2_pos_iff (m * (2 * (k : ℝ) + 1) / x)).mp hpos
      rw [Set.mem_Ioo] at hmem
      have harg_eq : m * (2 * (k : ℝ) + 1) / x = m * n / x := by rw [hndef]
      rw [harg_eq] at hmem hpos hz
      have hlog_gt : Real.log (1 / 4 : ℝ) < Real.log (m * n / x) :=
        Real.log_lt_log (by norm_num) hmem.1
      have hlog14 : Real.log (1 / 4 : ℝ) = -Real.log 4 := by
        rw [show (1 / 4 : ℝ) = (4 : ℝ)⁻¹ by norm_num, Real.log_inv]
      have hlog_ge : Real.log (x / m) - Real.log 4 ≤ Real.log n := by
        rw [hmain]; linarith
      have hmul := mul_le_mul_of_nonneg_right hlog_ge hpos.le
      simpa [hndef, mul_comm] using hmul
  have hup_term : ∀ k ∈ Finset.range N,
      Real.log (2 * (k : ℝ) + 1) *
          eta2 (m * (2 * (k : ℝ) + 1) / x) ≤
        Real.log (x / m) * eta2 (m * (2 * (k : ℝ) + 1) / x) := by
    intro k hk
    set n : ℝ := 2 * (k : ℝ) + 1 with hndef
    have hnpos : 0 < n := by rw [hndef]; positivity
    have hmain : Real.log n = Real.log (x / m) + Real.log (m * n / x) := by
      have hprod : (x / m) * (m * n / x) = n := by
        field_simp [hx.ne', hm.ne']
      calc Real.log n = Real.log ((x / m) * (m * n / x)) := by rw [hprod]
        _ = Real.log (x / m) + Real.log (m * n / x) :=
          Real.log_mul (by positivity) (by positivity)
    by_cases hz : eta2 (m * (2 * (k : ℝ) + 1) / x) = 0
    · rw [hz, mul_zero, mul_zero]
    · have hpos : 0 < eta2 (m * (2 * (k : ℝ) + 1) / x) := by
        apply lt_of_le_of_ne (eta2_nonneg _)
        exact Ne.symm hz
      have hmem := (eta2_pos_iff (m * (2 * (k : ℝ) + 1) / x)).mp hpos
      rw [Set.mem_Ioo] at hmem
      have harg_eq : m * (2 * (k : ℝ) + 1) / x = m * n / x := by rw [hndef]
      rw [harg_eq] at hmem hpos hz
      have hlog_le : Real.log (m * n / x) ≤ 0 :=
        Real.log_nonpos (by positivity) hmem.2.le
      have hnle : Real.log n ≤ Real.log (x / m) := by
        rw [hmain]; linarith
      have hmul := mul_le_mul_of_nonneg_right hnle hpos.le
      simpa [hndef, mul_comm] using hmul
  have hSumLow : (Real.log (x / m) - Real.log 4) * S ≤ T := by
    rw [hSdef, hTdef, Finset.mul_sum]
    exact Finset.sum_le_sum hlow_term
  have hSumUp : T ≤ Real.log (x / m) * S := by
    rw [hTdef, hSdef, Finset.mul_sum]
    exact Finset.sum_le_sum hup_term
  have hLow1 : (Real.log (x / m) - Real.log 4) *
      (x / (2 * m) - 4 * Real.log 2) ≤ T := by
    calc (Real.log (x / m) - Real.log 4) *
          (x / (2 * m) - 4 * Real.log 2)
        ≤ (Real.log (x / m) - Real.log 4) * S := by
          apply mul_le_mul_of_nonneg_left hS.1
          linarith
      _ ≤ T := hSumLow
  have hUp1 : T ≤ Real.log (x / m) * (x / (2 * m) + 8 * Real.log 2) := by
    calc T ≤ Real.log (x / m) * S := hSumUp
      _ ≤ Real.log (x / m) * (x / (2 * m) + 8 * Real.log 2) := by
          apply mul_le_mul_of_nonneg_left hS.2
          linarith
  constructor
  · have hEq : (Real.log (x / m) - Real.log 4) *
        (x / (2 * m) - 4 * Real.log 2) =
        (x / (2 * m)) * Real.log (x / m) -
          Real.log 4 * (x / (2 * m)) -
            4 * Real.log 2 * Real.log (x / m) +
              4 * Real.log 2 * Real.log 4 := by ring
    have hmul := mul_le_mul_of_nonneg_left hlogdiv_le_logx
      (by positivity : 0 ≤ 4 * Real.log 2)
    have hpos : 0 ≤ 4 * Real.log 2 * Real.log 4 :=
      mul_nonneg (by positivity) hlog4_nn
    linarith
  · have hEq : Real.log (x / m) * (x / (2 * m) + 8 * Real.log 2) =
        (x / (2 * m)) * Real.log (x / m) +
          8 * Real.log 2 * Real.log (x / m) := by ring
    have hmul := mul_le_mul_of_nonneg_left hlogdiv_le_logx
      (by positivity : 0 ≤ 8 * Real.log 2)
    linarith

private lemma log_x0_bounds_f9c2v :
    (46.82 : ℝ) < Real.log (2.16e20) ∧ Real.log (2.16e20) < 47 := by
  have hfact : (2.16e20 : ℝ) = (2 : ℝ) ^ (21 : ℕ) * (3 : ℝ) ^ (3 : ℕ) *
      (5 : ℝ) ^ (18 : ℕ) := by norm_num
  have hlog : Real.log (2.16e20) = 21 * Real.log 2 + 3 * Real.log 3 +
      18 * Real.log 5 := by
    rw [hfact, Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity),
      Real.log_pow, Real.log_pow, Real.log_pow]
    push_cast
    ring
  have h2g := Real.log_two_gt_d9
  have h3g := Real.log_three_gt_d9
  have h5g := Real.log_five_gt_d9
  have h2l := Real.log_two_lt_d9
  have h3l := Real.log_three_lt_d9
  have h5l := Real.log_five_lt_d9
  rw [hlog]
  constructor <;> nlinarith

private lemma log_q0_upper_f9c2v : Real.log (4849845 : ℕ) < 15.48 := by
  have hcast : (4849845 : ℝ) < (5 : ℝ) * (10 : ℝ) ^ (6 : ℕ) := by norm_num
  have hlog_le := Real.log_le_log (by norm_num : (0 : ℝ) < 4849845) hcast.le
  have hlog5 := Real.log_five_lt_d9
  have hlog10 := LeanLab.HelfgottArcs.MinorMain.log10_lt
  have hlogmul : Real.log ((5 : ℝ) * (10 : ℝ) ^ (6 : ℕ)) =
      Real.log 5 + 6 * Real.log 10 := by
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]
    push_cast; ring
  linarith [hlog_le, hlogmul, hlog5, hlog10]

private lemma log_19_lower_f9c2v : (2.94 : ℝ) < Real.log 19 := by
  have h : (19 : ℝ) = 16 * (1 + 3 / 16) := by norm_num
  have hlog : Real.log 19 = Real.log 16 + Real.log (1 + 3 / 16) := by
    rw [h, Real.log_mul (by norm_num) (by norm_num)]
  have h16 : Real.log (16 : ℝ) = 4 * Real.log 2 := by
    rw [show (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) by norm_num, Real.log_pow]
    push_cast; ring
  have h1 : (6 / 35 : ℝ) ≤ Real.log (1 + 3 / 16) := by
    have hh := Real.le_log_one_add_of_nonneg (x := (3 / 16 : ℝ)) (by norm_num)
    have hrat : 2 * (3 / 16 : ℝ) / ((3 / 16 : ℝ) + 2) = 6 / 35 := by norm_num
    linarith [hh, hrat]
  have h2 := Real.log_two_gt_d9
  linarith [hlog, h16, h1, h2]

private lemma log_2048_upper_f9c2v : Real.log 2048 < 7.63 := by
  have h : Real.log (2048 : ℝ) = 11 * Real.log 2 := by
    rw [show (2048 : ℝ) = (2 : ℝ) ^ (11 : ℕ) by norm_num, Real.log_pow]
    push_cast; ring
  have h2 := Real.log_two_lt_d9
  linarith

private lemma phase_point_f9c2v (α : ℝ) (a' : ℤ) (q' m : ℕ) (N : ℝ) (hq' : 1 ≤ q')
    (hg : Int.gcd a' q' = 1) (hnd : ¬ q' ∣ m)
    (hph : |2 * α * m - (a' : ℝ) * m / q'| ≤ 1 / (2 * q')) :
    1 / (2 * (q' : ℝ)) ≤ |2 * α * m - round (2 * α * m)| ∧
      (((a' * m) % (q' : ℤ)).toNat ∈ Finset.Icc 1 (q' - 1)) ∧
      min N (1 / (2 * |2 * α * m - round (2 * α * m)|)) ≤
        (q' : ℝ) / ((min (((a' * m) % (q' : ℤ)).toNat) (q' - ((a' * m) % (q' : ℤ)).toNat) : ℕ) : ℝ) := by
  have hqpos : 0 < q' := by omega
  have hq0 : (0:ℝ) < q' := by exact_mod_cast hqpos
  set r : ℕ := ((a' * (m : ℤ)) % (q' : ℤ)).toNat with hrdef
  have hr0 : 0 ≤ (a' * (m : ℤ)) % (q' : ℤ) :=
    Int.emod_nonneg _ (by exact_mod_cast (Nat.ne_of_gt hqpos))
  have hrlt : r < q' := by
    have hh := Int.emod_lt_of_pos (a' * (m : ℤ)) (show (0:ℤ) < q' by exact_mod_cast hqpos)
    dsimp [r]; omega
  have hne : (a' * (m : ℤ)) % (q' : ℤ) ≠ 0 := by
    intro he
    have hd : (q' : ℤ) ∣ a' * (m : ℤ) := Int.dvd_iff_emod_eq_zero.mpr he
    have hc' : Int.gcd (q' : ℤ) a' = 1 := by rw [Int.gcd_comm]; exact hg
    have hd' : (q' : ℤ) ∣ (m : ℤ) := Int.dvd_of_dvd_mul_right_of_gcd_one hd hc'
    exact hnd (Int.ofNat_dvd.mp hd')
  have hp : 0 < r := by dsimp [r]; have := hr0; omega
  have hmem : r ∈ Finset.Icc 1 (q' - 1) := by
    simp only [Finset.mem_Icc]; omega
  have hm1 : (1:ℝ) ≤ ((min r (q' - r) : ℕ) : ℝ) := by
    have : 1 ≤ min r (q' - r) := by omega
    exact_mod_cast this
  have hdist := integer_residue_distance252 (a' * (m : ℤ)) q' hqpos
  have hdist' : |(a' : ℝ) * m / (q' : ℝ) - round ((a' : ℝ) * m / (q' : ℝ))| =
      ((min r (q' - r) : ℕ) : ℝ) / (q' : ℝ) := by
    have hcast : (((a' * (m : ℤ)) : ℤ) : ℝ) = (a' : ℝ) * (m : ℝ) := by push_cast; ring
    rw [hcast] at hdist
    have hrw : (min r (q' - r) : ℕ) = min ((a' * (m : ℤ)) % (q' : ℤ)).toNat
        (q' - ((a' * (m : ℤ)) % (q' : ℤ)).toNat) := by rw [← hrdef]
    rw [hrw]
    simpa [Int.cast_mul, Int.cast_natCast] using hdist
  have hnear := nearest_distance_stable252 (2 * α * m) ((a' : ℝ) * m / (q' : ℝ))
  rw [hdist'] at hnear
  have hlow : ((min r (q' - r) : ℕ) : ℝ) / (q' : ℝ) - 1 / (2 * (q' : ℝ)) ≤
      |2 * α * m - round (2 * α * m)| := by linarith
  have hge : ((min r (q' - r) : ℕ) : ℝ) / (2 * (q' : ℝ)) ≤ |2 * α * m - round (2 * α * m)| := by
    have h1 : 1 / (2 * (q' : ℝ)) ≤ ((min r (q' - r) : ℕ) : ℝ) / (2 * (q' : ℝ)) :=
      div_le_div_of_nonneg_right hm1 (by positivity)
    have h2 : ((min r (q' - r) : ℕ) : ℝ) / (q' : ℝ) - 1 / (2 * (q' : ℝ)) =
        ((min r (q' - r) : ℕ) : ℝ) / (2 * (q' : ℝ)) +
          (((min r (q' - r) : ℕ) : ℝ) / (2 * (q' : ℝ)) - 1 / (2 * (q' : ℝ))) := by
      field_simp; ring
    linarith
  refine ⟨?_, hmem, ?_⟩
  · have hlow' : 1 / (q' : ℝ) ≤ ((min r (q' - r) : ℕ) : ℝ) / (q' : ℝ) :=
      div_le_div_of_nonneg_right hm1 hq0.le
    have h3 : 1 / (2 * (q' : ℝ)) = 1 / (q' : ℝ) - 1 / (2 * (q' : ℝ)) := by
      field_simp; ring
    rw [h3]
    linarith
  · have hminpos : (0:ℝ) < ((min r (q' - r) : ℕ) : ℝ) := by linarith
    have hdpos : 0 < |2 * α * m - round (2 * α * m)| := lt_of_lt_of_le (by positivity) hge
    apply (min_le_right _ _).trans
    rw [div_le_div_iff₀ (by positivity : (0:ℝ) < 2 * |2 * α * m - round (2 * α * m)|) hminpos]
    have hmm := (div_le_iff₀ (by positivity : (0:ℝ) < 2 * (q' : ℝ))).mp hge
    nlinarith [hmm]

private lemma reciprocal_block_f9c2v (α V : ℝ) (a' : ℤ) (q' : ℕ) (N : ℝ) (M : ℕ)
    (s : Finset ℕ) (hq' : 1 ≤ q')
    (hg : Int.gcd a' q' = 1)
    (hph : ∀ m : ℕ, (m : ℝ) ≤ V → |2 * α * m - (a' : ℝ) * m / q'| ≤ 1 / (2 * q'))
    (hs : s ⊆ Finset.Ico M (M + q'))
    (hV : ∀ m ∈ s, (m : ℝ) ≤ V)
    (hnd : ∀ m ∈ s, ¬ q' ∣ m) :
    (∀ m ∈ s, 1 / (2 * (q' : ℝ)) ≤ |2 * α * m - round (2 * α * m)|) ∧
    ∑ m ∈ s, min N (1 / (2 * |2 * α * m - round (2 * α * m)|)) ≤
      2 * (q' : ℝ) * (1 + Real.log q') := by
  have hqpos : 0 < q' := by omega
  have hq0 : (0:ℝ) < q' := by exact_mod_cast hqpos
  have hmem : ∀ m ∈ s, ((a' * (m : ℤ)) % (q' : ℤ)).toNat ∈ Finset.Icc 1 (q' - 1) := fun m hm =>
    (phase_point_f9c2v α a' q' m N hq' hg (hnd m hm) (hph m (hV m hm))).2.1
  refine ⟨fun m hm => (phase_point_f9c2v α a' q' m N hq' hg (hnd m hm) (hph m (hV m hm))).1, ?_⟩
  set r : ℕ → ℕ := fun m => ((a' * (m : ℤ)) % (q' : ℤ)).toNat with hrdef
  have hinj : Set.InjOn r ↑s := by
    intro n hn m hm heq
    have heq' : ((a' * (n : ℤ)) % (q' : ℤ)) = ((a' * (m : ℤ)) % (q' : ℤ)) := by
      have hcast := congrArg (fun k : ℕ => (k : ℤ)) heq
      simp only [hrdef] at hcast
      rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (by exact_mod_cast (Nat.ne_of_gt hqpos))),
        Int.toNat_of_nonneg (Int.emod_nonneg _ (by exact_mod_cast (Nat.ne_of_gt hqpos)))] at hcast
      exact hcast
    exact coprime_residue_injective252 a' q' M hqpos hg (hs hn) (hs hm) heq'
  have hstep : ∑ m ∈ s, min N (1 / (2 * |2 * α * m - round (2 * α * m)|)) ≤
      ∑ m ∈ s, (q' : ℝ) / ((min (r m) (q' - r m) : ℕ) : ℝ) := by
    apply Finset.sum_le_sum
    intro m hm
    exact (phase_point_f9c2v α a' q' m N hq' hg (hnd m hm) (hph m (hV m hm))).2.2
  have himg : ∑ m ∈ s, (q' : ℝ) / ((min (r m) (q' - r m) : ℕ) : ℝ) =
      ∑ k ∈ s.image r, (q' : ℝ) / ((min k (q' - k) : ℕ) : ℝ) := by
    have h := Finset.sum_image (s := s) (g := r)
      (f := fun k : ℕ => (q' : ℝ) / ((min k (q' - k) : ℕ) : ℝ)) hinj
    exact h.symm
  have hsub : s.image r ⊆ Finset.Icc 1 (q' - 1) := by
    intro k hk
    obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hk
    exact hmem m hm
  have hharm : ∑ k ∈ Finset.Icc 1 (q' - 1), (q' : ℝ) / ((min k (q' - k) : ℕ) : ℝ) ≤
      2 * (q' : ℝ) * (1 + Real.log q') := by
    exact residue_harmonic252 q' hq'
  calc ∑ m ∈ s, min N (1 / (2 * |2 * α * m - round (2 * α * m)|))
      ≤ ∑ m ∈ s, (q' : ℝ) / ((min (r m) (q' - r m) : ℕ) : ℝ) := hstep
    _ = ∑ k ∈ s.image r, (q' : ℝ) / ((min k (q' - k) : ℕ) : ℝ) := himg
    _ ≤ ∑ k ∈ Finset.Icc 1 (q' - 1), (q' : ℝ) / ((min k (q' - k) : ℕ) : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (by intro k _ _; positivity)
    _ ≤ 2 * (q' : ℝ) * (1 + Real.log q') := hharm

private lemma reciprocal_f9c2v (α V : ℝ) (hV : 1 ≤ V) (a' : ℤ) (q' : ℕ) (hq' : 1 ≤ q')
    (hg : Int.gcd a' q' = 1)
    (hph : ∀ m : ℕ, (m : ℝ) ≤ V → |2 * α * m - (a' : ℝ) * m / q'| ≤ 1 / (2 * q'))
    (N : ℝ) :
    (∀ m ∈ (Finset.Icc 1 ⌊V⌋₊).filter (fun m => ¬ q' ∣ m),
        1 / (2 * (q' : ℝ)) ≤ |2 * α * m - round (2 * α * m)|) ∧
      ∑ m ∈ (Finset.Icc 1 ⌊V⌋₊).filter (fun m => ¬ q' ∣ m),
        min N (1 / (2 * |2 * α * m - round (2 * α * m)|)) ≤
          2 * (V + q') * (1 + Real.log q') := by
  set W := ⌊V⌋₊ with hW
  set S := (Finset.Icc 1 W).filter (fun m => ¬ q' ∣ m) with hS
  have hV0 : (0:ℝ) < V := by linarith
  have hqpos : 0 < q' := by omega
  have hq0 : (0:ℝ) < q' := by exact_mod_cast hqpos
  have hWV : (W : ℝ) ≤ V := Nat.floor_le (by linarith)
  have hSmem : ∀ m ∈ S, m ≤ W ∧ (m : ℝ) ≤ V ∧ ¬ q' ∣ m := by
    intro m hm
    rw [hS, Finset.mem_filter, Finset.mem_Icc] at hm
    exact ⟨hm.1.2, le_trans (by exact_mod_cast hm.1.2) hWV, hm.2⟩
  constructor
  · intro m hm
    exact (phase_point_f9c2v α a' q' m N hq' hg (hSmem m hm).2.2
      (hph m (hSmem m hm).2.1)).1
  · set g : ℕ → ℕ := fun m => (m - 1) / q' with hgdef
    have hmaps : ∀ m ∈ S, g m ∈ Finset.range (W / q' + 1) := by
      intro m hm
      rw [Finset.mem_range]
      have hmW : m ≤ W := (hSmem m hm).1
      have : g m ≤ W / q' := Nat.div_le_div_right (by omega)
      omega
    rw [← Finset.sum_fiberwise_of_maps_to (s := S) (t := Finset.range (W / q' + 1)) (g := g) hmaps]
    calc ∑ b ∈ Finset.range (W / q' + 1),
          ∑ m ∈ S.filter (fun m => g m = b), min N (1 / (2 * |2 * α * m - round (2 * α * m)|))
        ≤ ∑ _b ∈ Finset.range (W / q' + 1), (2 * (q' : ℝ) * (1 + Real.log q')) := by
          apply Finset.sum_le_sum
          intro b hb
          have hsub : S.filter (fun m => g m = b) ⊆ Finset.Ico (b * q' + 1) (b * q' + 1 + q') := by
            intro m hm
            rw [Finset.mem_filter] at hm
            obtain ⟨hmS, hgb⟩ := hm
            have hm1W := (hSmem m hmS)
            rw [hS, Finset.mem_filter, Finset.mem_Icc] at hmS
            obtain ⟨⟨hm1, hmW⟩, hndm⟩ := hmS
            rw [Finset.mem_Ico]
            have hgb' : (m - 1) / q' = b := by simpa [g] using hgb
            have h1 : b * q' ≤ m - 1 := by
              rw [← hgb']
              exact Nat.div_mul_le_self (m - 1) q'
            have h2 : m - 1 < b * q' + q' := by
              rw [← hgb']
              have hdm := Nat.div_add_mod (m - 1) q'
              rw [mul_comm q' ((m - 1) / q')] at hdm
              have hmod := Nat.mod_lt (m - 1) hqpos
              have hlt := Nat.add_lt_add_left hmod ((m - 1) / q' * q')
              rw [hdm] at hlt
              exact hlt
            constructor <;> omega
          have hblock := reciprocal_block_f9c2v α V a' q' N (b * q' + 1)
            (S.filter (fun m => g m = b)) hq' hg hph hsub
            (fun m hm => (hSmem m (Finset.mem_filter.mp hm).1).2.1)
            (fun m hm => (hSmem m (Finset.mem_filter.mp hm).1).2.2)
          exact hblock.2
        _ = ((W / q' + 1 : ℕ) : ℝ) * (2 * (q' : ℝ) * (1 + Real.log q')) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        _ ≤ 2 * (V + q') * (1 + Real.log q') := by
          have hcardmul : ((W / q' + 1 : ℕ) : ℝ) * (q' : ℝ) ≤ V + q' := by
            have h1 : (W / q' + 1) * q' ≤ W + q' := by
              have hdm := Nat.div_add_mod W q'
              rw [mul_comm q' (W / q')] at hdm
              have hmod := Nat.mod_lt W hqpos
              calc (W / q' + 1) * q' = W / q' * q' + q' := by ring
                _ ≤ W + q' := by omega
            have h3 : ((W + q' : ℕ) : ℝ) ≤ V + q' := by
              have : ((W : ℕ) : ℝ) ≤ V := hWV
              push_cast; linarith
            exact le_trans (by exact_mod_cast h1) h3
          have hnn : (0:ℝ) ≤ 1 + Real.log (q' : ℝ) := by
            have := Real.log_nonneg (by exact_mod_cast hq' : (1:ℝ) ≤ q')
            linarith
          nlinarith [hcardmul, hq0, hnn, hq']


private lemma eta2_zero_of_le_quarter_f9c2v {t : ℝ} (h : t ≤ 1 / 4) : eta2 t = 0 := by
  rcases lt_or_eq_of_le h with h | rfl
  · exact eta2_of_lt h
  · rw [eta2_of_mem_left le_rfl (by norm_num)]; norm_num

private lemma eta2_zero_of_one_le_f9c2v {t : ℝ} (h : 1 ≤ t) : eta2 t = 0 := by
  rcases lt_or_eq_of_le h with h | rfl
  · exact eta2_of_gt h
  · rw [eta2_of_mem_right (by norm_num) le_rfl]; norm_num

private lemma odd_reindex_f9c2v (N : ℕ) (f : ℕ → ℂ) (hf : ∀ k, N ≤ k → f k = 0) :
    ∑ k ∈ (Finset.range N).filter Odd, f k = ∑ j ∈ Finset.range N, f (2 * j + 1) := by
  have hinj : Set.InjOn (fun j : ℕ => 2 * j + 1) ↑(Finset.range N) := by
    intro a ha b hb h
    simp only [Finset.mem_coe, Finset.mem_range] at ha hb
    simp only at h
    omega
  rw [← Finset.sum_image hinj]
  have himg : (Finset.range N).image (fun j : ℕ => 2 * j + 1) =
      (Finset.range (2 * N)).filter Odd := by
    ext k
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_range, Nat.odd_iff]
    constructor
    · rintro ⟨j, hj, rfl⟩
      omega
    · rintro ⟨hk, hodd⟩
      exact ⟨k / 2, by omega, by omega⟩
  rw [himg]
  rw [← Finset.sum_filter_add_sum_filter_not (s := (Finset.range (2 * N)).filter Odd)
      (p := fun k => k < N), add_comm]
  have hzero : ∑ k ∈ ((Finset.range (2 * N)).filter Odd).filter (fun k => ¬ k < N), f k = 0 := by
    apply Finset.sum_eq_zero
    intro k hk
    simp only [Finset.mem_filter, Finset.mem_range] at hk
    exact hf k (by omega)
  rw [hzero, zero_add]
  apply Finset.sum_congr
  · apply Finset.ext
    intro k
    simp only [Finset.mem_filter, Finset.mem_range, Nat.odd_iff]
    omega
  · intro k hk; rfl

private lemma decomp_f9c2v (α x : ℝ) (hx : 0 < x) :
    I₁ α x = ∑ m ∈ (Finset.Icc 1 ⌊U x⌋₊).filter Odd,
      (((ArithmeticFunction.moebius m : ℤ) : ℝ) : ℂ) *
        ∑ k ∈ Finset.range ⌈x⌉₊,
          ((Real.log (2 * k + 1) * eta2 (m * (2 * k + 1) / x) : ℝ) : ℂ) *
            e (α * m * (2 * k + 1)) := by
  set N := ⌈x⌉₊ with hNdef
  set W := ⌊U x⌋₊ with hWdef
  have hxN : ∀ n : ℕ, n < N → (n : ℝ) < x := fun n hn => Nat.lt_ceil.mp hn
  have hNpos : 0 < N := Nat.ceil_pos.mpr hx
  -- Step 1: I₁ as sum over odd n in range N
  have hLHS : I₁ α x = ∑ n ∈ (Finset.range N).filter Odd,
      (((cut (ArithmeticFunction.moebius : ArithmeticFunction ℝ) (U x) * ArithmeticFunction.log) n : ℝ) : ℂ) *
        (e (α * n) * (eta2 (n / x) : ℂ)) := by
    unfold I₁ weighted
    trans ∑ n ∈ Finset.range N,
        (if Odd n then
          ((((cut (ArithmeticFunction.moebius : ArithmeticFunction ℝ) (U x) * ArithmeticFunction.log) n : ℝ) : ℂ) *
            (e (α * n) * (eta2 (n / x) : ℂ))) else 0)
    · apply Finset.sum_congr rfl
      intro n hn
      by_cases ho : Odd n <;> simp [ho]
    · rw [← Finset.sum_filter]
  -- Step 2: expand the convolution
  have hconv : ∀ n ∈ (Finset.range N).filter Odd,
      (((cut (ArithmeticFunction.moebius : ArithmeticFunction ℝ) (U x) * ArithmeticFunction.log) n : ℝ) : ℂ) =
      ∑ p ∈ n.divisorsAntidiagonal,
        ((((if (p.1 : ℝ) ≤ U x then ((ArithmeticFunction.moebius p.1 : ℤ) : ℝ) else 0) * Real.log (p.2 : ℝ) : ℝ)) : ℂ) := by
    intro n hn
    rw [ArithmeticFunction.mul_apply]
    simp only [Complex.ofReal_sum]
    apply Finset.sum_congr rfl
    intro p hp
    simp only [ArithmeticFunction.log_apply, cut, ArithmeticFunction.coe_mk]
    rfl
  have hE : I₁ α x = ∑ n ∈ (Finset.range N).filter Odd,
      ∑ p ∈ n.divisorsAntidiagonal,
        ((((if (p.1 : ℝ) ≤ U x then ((ArithmeticFunction.moebius p.1 : ℤ) : ℝ) else 0) * Real.log (p.2 : ℝ) : ℝ)) : ℂ) *
          (e (α * n) * (eta2 (n / x) : ℂ)) := by
    rw [hLHS]
    apply Finset.sum_congr rfl
    intro n hn
    rw [hconv n hn, Finset.sum_mul]
  -- Step 3: sigma form
  set s := (Finset.range N).filter Odd with hsdef
  have hS : I₁ α x = ∑ a ∈ s.sigma (fun n => n.divisorsAntidiagonal),
      ((((if (a.2.1 : ℝ) ≤ U x then ((ArithmeticFunction.moebius a.2.1 : ℤ) : ℝ) else 0) * Real.log (a.2.2 : ℝ) : ℝ)) : ℂ) *
        (e (α * a.1) * (eta2 (a.1 / x) : ℂ)) := by
    rw [hE, Finset.sum_sigma']
  -- Step 4: bijection to product set
  set t := (s ×ˢ s).filter (fun p : ℕ × ℕ => p.1 * p.2 < N) with htdef
  have hP : I₁ α x = ∑ p ∈ t,
      ((((if (p.1 : ℝ) ≤ U x then ((ArithmeticFunction.moebius p.1 : ℤ) : ℝ) else 0) * Real.log (p.2 : ℝ) : ℝ)) : ℂ) *
        (e (α * (p.1 * p.2)) * (eta2 ((p.1 * p.2) / x) : ℂ)) := by
    rw [hS]
    refine Finset.sum_bij (fun a ha => a.2) ?_ ?_ ?_ ?_
    · intro a ha
      simp only [Finset.mem_sigma] at ha
      have hmn := (Nat.mem_divisorsAntidiagonal.mp ha.2).1
      have hn0 := (Nat.mem_divisorsAntidiagonal.mp ha.2).2
      simp only [hsdef, Finset.mem_filter, Finset.mem_range] at ha
      obtain ⟨hnlt, hno⟩ := ha.1
      have hmul : a.2.1 * a.2.2 = a.1 := hmn
      have hodd : Odd a.2.1 ∧ Odd a.2.2 := Nat.odd_mul.mp (hmul ▸ hno)
      have hp1 : 0 < a.2.1 := by
        by_contra h0
        have : a.2.1 = 0 := by omega
        rw [this] at hmul; simp at hmul; omega
      have hp2 : 0 < a.2.2 := by
        by_contra h0
        have : a.2.2 = 0 := by omega
        rw [this] at hmul; simp at hmul; omega
      have hlt' : a.2.1 * a.2.2 < N := by rw [hmul]; exact hnlt
      have h1 : a.2.1 < N := lt_of_le_of_lt (Nat.le_mul_of_pos_right a.2.1 hp2) hlt'
      have h2 : a.2.2 < N := lt_of_le_of_lt (Nat.le_mul_of_pos_left a.2.2 hp1) hlt'
      rw [htdef, Finset.mem_filter, Finset.mem_product, hsdef, Finset.mem_filter,
        Finset.mem_filter, Finset.mem_range, Finset.mem_range]
      exact ⟨⟨⟨h1, hodd.1⟩, ⟨h2, hodd.2⟩⟩, hlt'⟩
    · intro a ha b hb heq
      rw [Finset.mem_sigma] at ha hb
      have h1 := (Nat.mem_divisorsAntidiagonal.mp ha.2).1
      have h2 := (Nat.mem_divisorsAntidiagonal.mp hb.2).1
      have hna : a.1 = b.1 := by rw [← h1, ← h2, heq]
      exact Sigma.ext hna (by simp [heq])
    · intro p hp
      rw [htdef, Finset.mem_filter, Finset.mem_product] at hp
      obtain ⟨hp1, hp2⟩ := hp.1
      have hlt : p.1 * p.2 < N := hp.2
      rw [hsdef, Finset.mem_filter, Finset.mem_range] at hp1 hp2
      obtain ⟨h1, ho1⟩ := hp1
      obtain ⟨h2, ho2⟩ := hp2
      have hp0 : p.1 * p.2 ≠ 0 := by
        apply Nat.mul_ne_zero
        · have := Nat.odd_iff.mp ho1; omega
        · have := Nat.odd_iff.mp ho2; omega
      refine ⟨⟨p.1 * p.2, p⟩, ?_, rfl⟩
      rw [Finset.mem_sigma, hsdef, Finset.mem_filter, Finset.mem_range]
      exact ⟨⟨hlt, Nat.odd_mul.mpr ⟨ho1, ho2⟩⟩, Nat.mem_divisorsAntidiagonal.mpr ⟨rfl, hp0⟩⟩
    · intro a ha
      simp only [Finset.mem_sigma] at ha
      have hmn := (Nat.mem_divisorsAntidiagonal.mp ha.2).1
      have hsub : (a.1 : ℝ) = ((a.2.1 * a.2.2 : ℕ) : ℝ) := by exact_mod_cast hmn.symm
      rw [hsub]
      push_cast
      ring
  -- Step 5: split product sum into m and k
  have hprod : ∑ p ∈ t,
      ((((if (p.1 : ℝ) ≤ U x then ((ArithmeticFunction.moebius p.1 : ℤ) : ℝ) else 0) * Real.log (p.2 : ℝ) : ℝ)) : ℂ) *
        (e (α * (p.1 * p.2)) * (eta2 ((p.1 * p.2) / x) : ℂ)) =
      ∑ m ∈ s, ∑ k ∈ s,
        (if m * k < N then
          ((((if ((m : ℕ) : ℝ) ≤ U x then ((ArithmeticFunction.moebius m : ℤ) : ℝ) else 0) * Real.log (k : ℝ) : ℝ)) : ℂ) *
            (e (α * (m * k)) * (eta2 ((m * k) / x) : ℂ)) else 0) := by
    rw [htdef, Finset.sum_filter, Finset.sum_product]
  -- Step 6: fixed m inner sum comparison
  have hinner : ∀ m ∈ s,
      ∑ k ∈ s,
        (if m * k < N then
          ((((if ((m : ℕ) : ℝ) ≤ U x then ((ArithmeticFunction.moebius m : ℤ) : ℝ) else 0) * Real.log (k : ℝ) : ℝ)) : ℂ) *
            (e (α * (m * k)) * (eta2 ((m * k) / x) : ℂ)) else 0) =
      (if ((m : ℕ) : ℝ) ≤ U x then
        (((ArithmeticFunction.moebius m : ℤ) : ℝ) : ℂ) *
          ∑ j ∈ Finset.range N,
            ((Real.log (2 * j + 1) * eta2 (m * (2 * j + 1) / x) : ℝ) : ℂ) *
              e (α * m * (2 * j + 1)) else 0) := by
    intro m hm
    simp only [hsdef, Finset.mem_filter, Finset.mem_range] at hm
    obtain ⟨hmN, hmo⟩ := hm
    have hm1 : 1 ≤ m := by
      have : m % 2 = 1 := Nat.odd_iff.mp hmo
      omega
    have hm0 : (0:ℝ) < m := by exact_mod_cast (show 0 < m by omega)
    by_cases hcut : ((m : ℕ) : ℝ) ≤ U x
    · simp only [hcut, if_true]
      have hstep : ∑ k ∈ s,
          (if m * k < N then
            (((((ArithmeticFunction.moebius m : ℤ) : ℝ) * Real.log (k : ℝ) : ℝ)) : ℂ) *
              (e (α * (m * k)) * (eta2 ((m * k) / x) : ℂ)) else 0) =
          (((ArithmeticFunction.moebius m : ℤ) : ℝ) : ℂ) *
            ∑ k ∈ s, ((Real.log (k : ℝ) * eta2 (m * k / x) : ℝ) : ℂ) * e (α * m * k) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro k hk
        by_cases hlt : m * k < N
        · simp only [hlt, if_true]
          push_cast; ring
        · simp only [hlt, if_false]
          have hge : (1:ℝ) ≤ ((m * k : ℕ) : ℝ) / x := by
            have hxle : x ≤ (N : ℝ) := Nat.le_ceil x
            have h3 : x ≤ ((m * k : ℕ) : ℝ) := le_trans hxle (by exact_mod_cast (le_of_not_gt hlt))
            rw [le_div_iff₀ hx]
            linarith [show (0:ℝ) ≤ ((m * k : ℕ) : ℝ) from by positivity]
          have hzt : eta2 (m * k / x) = 0 := by
            have : m * k / x = ((m * k : ℕ) : ℝ) / x := by push_cast; ring
            rw [this]; exact eta2_zero_of_one_le_f9c2v hge
          rw [hzt]; simp
      rw [hstep]
      congr 1
      have hf : ∀ k : ℕ, N ≤ k → ((Real.log (k : ℝ) * eta2 (m * k / x) : ℝ) : ℂ) * e (α * m * k) = 0 := by
        intro k hk
        have hxle : x ≤ (N : ℝ) := Nat.le_ceil x
        have h3 : x ≤ ((m * k : ℕ) : ℝ) := le_trans hxle (by
          exact_mod_cast (le_trans hk (Nat.le_mul_of_pos_left k hm1)))
        have hge : (1:ℝ) ≤ ((m * k : ℕ) : ℝ) / x := by
          rw [le_div_iff₀ hx]
          linarith [show (0:ℝ) ≤ ((m * k : ℕ) : ℝ) from by positivity]
        have hzt : eta2 (m * k / x) = 0 := by
          have : m * k / x = ((m * k : ℕ) : ℝ) / x := by push_cast; ring
          rw [this]; exact eta2_zero_of_one_le_f9c2v hge
        rw [hzt]; simp
      rw [odd_reindex_f9c2v N (fun k => ((Real.log (k : ℝ) * eta2 (m * k / x) : ℝ) : ℂ) * e (α * m * k)) hf]
      apply Finset.sum_congr rfl
      intro j hj
      push_cast
      ring
    · simp [hcut]
  rw [hP, hprod]
  -- restrict the m-sum to those with cut true
  have hstep1 : ∑ m ∈ s, ∑ k ∈ s,
        (if m * k < N then
          ((((if ((m : ℕ) : ℝ) ≤ U x then ((ArithmeticFunction.moebius m : ℤ) : ℝ) else 0) * Real.log (k : ℝ) : ℝ)) : ℂ) *
            (e (α * (m * k)) * (eta2 ((m * k) / x) : ℂ)) else 0) =
      ∑ m ∈ s.filter (fun m : ℕ => ((m : ℕ) : ℝ) ≤ U x), ∑ k ∈ s,
        (if m * k < N then
          ((((if ((m : ℕ) : ℝ) ≤ U x then ((ArithmeticFunction.moebius m : ℤ) : ℝ) else 0) * Real.log (k : ℝ) : ℝ)) : ℂ) *
            (e (α * (m * k)) * (eta2 ((m * k) / x) : ℂ)) else 0) := by
    refine (Finset.sum_subset (Finset.filter_subset _ _) ?_).symm
    intro m hm_s hm_notin
    simp only [Finset.mem_filter] at hm_notin
    have hc : ¬ ((m : ℕ) : ℝ) ≤ U x := fun h => hm_notin ⟨hm_s, h⟩
    simp [hc]
  rw [hstep1]
  have hstep2 : ∑ m ∈ s.filter (fun m => ((m : ℕ) : ℝ) ≤ U x), ∑ k ∈ s,
        (if m * k < N then
          ((((if ((m : ℕ) : ℝ) ≤ U x then ((ArithmeticFunction.moebius m : ℤ) : ℝ) else 0) * Real.log (k : ℝ) : ℝ)) : ℂ) *
            (e (α * (m * k)) * (eta2 ((m * k) / x) : ℂ)) else 0) =
      ∑ m ∈ s.filter (fun m => ((m : ℕ) : ℝ) ≤ U x),
        (((ArithmeticFunction.moebius m : ℤ) : ℝ) : ℂ) *
          ∑ j ∈ Finset.range N,
            ((Real.log (2 * j + 1) * eta2 (m * (2 * j + 1) / x) : ℝ) : ℂ) *
              e (α * m * (2 * j + 1)) := by
    calc ∑ m ∈ s.filter (fun m => ((m : ℕ) : ℝ) ≤ U x), ∑ k ∈ s,
        (if m * k < N then
          ((((if ((m : ℕ) : ℝ) ≤ U x then ((ArithmeticFunction.moebius m : ℤ) : ℝ) else 0) * Real.log (k : ℝ) : ℝ)) : ℂ) *
            (e (α * (m * k)) * (eta2 ((m * k) / x) : ℂ)) else 0)
        = ∑ m ∈ s.filter (fun m => ((m : ℕ) : ℝ) ≤ U x),
            (if ((m : ℕ) : ℝ) ≤ U x then
              (((ArithmeticFunction.moebius m : ℤ) : ℝ) : ℂ) *
                ∑ j ∈ Finset.range N,
                  ((Real.log (2 * j + 1) * eta2 (m * (2 * j + 1) / x) : ℝ) : ℂ) *
                    e (α * m * (2 * j + 1)) else 0) :=
          Finset.sum_congr rfl (fun m hm => hinner m (Finset.mem_filter.mp hm).1)
      _ = _ := by
          apply Finset.sum_congr rfl
          intro m hm
          rw [if_pos (Finset.mem_filter.mp hm).2]
  rw [hstep2]
  have hTzero : ∀ m : ℕ, N ≤ m →
      ∑ j ∈ Finset.range N,
        ((Real.log (2 * j + 1) * eta2 (m * (2 * j + 1) / x) : ℝ) : ℂ) *
          e (α * m * (2 * j + 1)) = 0 := by
    intro m hmN
    apply Finset.sum_eq_zero
    intro j hj
    have hxle : x ≤ (N : ℝ) := Nat.le_ceil x
    have hmx : x ≤ (m : ℝ) := le_trans hxle (by exact_mod_cast hmN)
    have h2j : (1:ℝ) ≤ ((2 * j + 1 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ 2 * j + 1 by omega)
    have hm0 : (0:ℝ) ≤ (m : ℝ) := by positivity
    have h1 : (m:ℝ) * 1 ≤ (m:ℝ) * ((2 * j + 1 : ℕ) : ℝ) := by
      exact mul_le_mul_of_nonneg_left h2j hm0
    have hge : (1:ℝ) ≤ ((m : ℝ) * ((2 * j + 1 : ℕ) : ℝ)) / x := by
      rw [le_div_iff₀ hx]
      nlinarith [hmx, h1]
    have hzt' : eta2 (m * (2 * j + 1) / x) = 0 := by
      have he : m * (2 * j + 1) / x = ((m : ℝ) * ((2 * j + 1 : ℕ) : ℝ)) / x := by push_cast; ring
      rw [he]; exact eta2_zero_of_one_le_f9c2v hge
    rw [hzt']; simp
  have hAsub : s.filter (fun m => ((m : ℕ) : ℝ) ≤ U x) ⊆ (Finset.Icc 1 W).filter Odd := by
    intro m hm
    simp only [Finset.mem_filter, hsdef, Finset.mem_range] at hm
    obtain ⟨⟨hmN, hmo⟩, hcut⟩ := hm
    have hm1 : 1 ≤ m := by
      have : m % 2 = 1 := Nat.odd_iff.mp hmo
      omega
    simp only [Finset.mem_filter, Finset.mem_Icc]
    exact ⟨⟨hm1, Nat.le_floor hcut⟩, hmo⟩
  have hunion : ∑ m ∈ s.filter (fun m => ((m : ℕ) : ℝ) ≤ U x),
        (((ArithmeticFunction.moebius m : ℤ) : ℝ) : ℂ) *
          ∑ j ∈ Finset.range N,
            ((Real.log (2 * j + 1) * eta2 (m * (2 * j + 1) / x) : ℝ) : ℂ) *
              e (α * m * (2 * j + 1)) =
      ∑ m ∈ (Finset.Icc 1 W).filter Odd,
        (((ArithmeticFunction.moebius m : ℤ) : ℝ) : ℂ) *
          ∑ j ∈ Finset.range N,
            ((Real.log (2 * j + 1) * eta2 (m * (2 * j + 1) / x) : ℝ) : ℂ) *
              e (α * m * (2 * j + 1)) := by
    apply Finset.sum_subset hAsub
    intro m hmM hmnot
    simp only [Finset.mem_filter, Finset.mem_Icc] at hmM
    have hmo : Odd m := hmM.2
    have hN : N ≤ m := by
      by_contra hlt
      push_neg at hlt
      have hWU : ((m : ℕ) : ℝ) ≤ U x := by
        have h1 : (m : ℝ) ≤ W := by exact_mod_cast hmM.1.2
        have hU0 : (0:ℝ) ≤ U x := by unfold U; positivity
        have h2 : (W : ℝ) ≤ U x := Nat.floor_le hU0
        linarith
      apply hmnot
      simp only [Finset.mem_filter, hsdef, Finset.mem_range]
      exact ⟨⟨hlt, hmo⟩, hWU⟩
    rw [hTzero m hN, mul_zero]
  exact hunion


private lemma resonant_reindex_f9c2v (V : ℝ) (q' : ℕ) (hq' : 1 ≤ q') (hqo : Odd q') (g : ℕ → ℂ) :
    ∑ m ∈ (Finset.Icc 1 ⌊V⌋₊).filter (fun m => Odd m ∧ q' ∣ m),
        (((ArithmeticFunction.moebius m : ℤ) : ℝ) : ℂ) * g m =
      (((ArithmeticFunction.moebius q' : ℤ) : ℝ) : ℂ) *
        ∑ r ∈ (Finset.Icc 1 (⌊V⌋₊ / q')).filter (fun r => Odd r ∧ r.Coprime q'),
          (((ArithmeticFunction.moebius r : ℤ) : ℝ) : ℂ) * g (q' * r) := by
  have hqpos : 0 < q' := by omega
  set W := ⌊V⌋₊ with hW
  set M := W / q' with hM
  set S := (Finset.Icc 1 W).filter (fun m => Odd m ∧ q' ∣ m) with hS
  set S0 := (Finset.Icc 1 M).filter Odd with hS0
  have hbi : ∑ m ∈ S, (((ArithmeticFunction.moebius m : ℤ) : ℝ) : ℂ) * g m =
      ∑ r ∈ S0, (((ArithmeticFunction.moebius (q' * r) : ℤ) : ℝ) : ℂ) * g (q' * r) := by
    refine Finset.sum_bij (fun m _ => m / q') ?_ ?_ ?_ ?_
    · intro m hm
      rw [hS, Finset.mem_filter, Finset.mem_Icc] at hm
      obtain ⟨⟨hm1, hmW⟩, hmo, hd⟩ := hm
      rw [hS0, Finset.mem_filter, Finset.mem_Icc]
      have hmul : q' * (m / q') = m := Nat.mul_div_cancel' hd
      have hodd := Nat.odd_mul.mp (hmul ▸ hmo)
      refine ⟨⟨?_, ?_⟩, hodd.2⟩
      · by_contra h0
        have h0' : m / q' = 0 := Nat.lt_one_iff.mp (Nat.lt_of_not_ge h0)
        rw [h0'] at hmul
        simp at hmul
        omega
      · rw [hM]
        exact (Nat.le_div_iff_mul_le hqpos).mpr (by rw [mul_comm (m / q') q', hmul]; exact hmW)
    · intro m hm m2 hm2 heq
      rw [hS, Finset.mem_filter, Finset.mem_Icc] at hm hm2
      have h1 := Nat.mul_div_cancel' hm.2.2
      have h2 := Nat.mul_div_cancel' hm2.2.2
      rw [← h1, ← h2, heq]
    · intro r hr
      rw [hS0, Finset.mem_filter, Finset.mem_Icc] at hr
      obtain ⟨⟨hr1, hrM⟩, hro⟩ := hr
      refine ⟨q' * r, ?_, ?_⟩
      · rw [hS, Finset.mem_filter, Finset.mem_Icc]
        have hdiv : q' * r / q' = r := Nat.mul_div_cancel_left r hqpos
        refine ⟨⟨?_, ?_⟩, hqo.mul hro, dvd_mul_right q' r⟩
        · have hpos : 0 < q' * r := Nat.mul_pos hqpos (by omega)
          omega
        · have := (Nat.le_div_iff_mul_le hqpos).mp hrM
          simpa [mul_comm] using this
      · exact Nat.mul_div_cancel_left r hqpos
    · intro m hm
      rw [hS, Finset.mem_filter, Finset.mem_Icc] at hm
      have hcancel := Nat.mul_div_cancel' hm.2.2
      rw [hcancel]
  rw [hbi]
  have hfac : ∀ r, (((ArithmeticFunction.moebius (q' * r) : ℤ) : ℝ) : ℂ) =
      (((ArithmeticFunction.moebius q' : ℤ) : ℝ) : ℂ) * ((((if r.Coprime q' then ((ArithmeticFunction.moebius r : ℤ) : ℝ) else 0)) : ℝ) : ℂ) := by
    intro r
    have h := Mobius325.moebius_multiple_factor325 q' r
    have hc := congrArg (fun z : ℝ => (z : ℂ)) h
    simpa only [Mobius325.coprimeMu, ArithmeticFunction.coe_mk, ArithmeticFunction.intCoe_apply,
      Complex.ofReal_mul] using hc
  have hsum : ∑ r ∈ S0, (((ArithmeticFunction.moebius (q' * r) : ℤ) : ℝ) : ℂ) * g (q' * r) =
      (((ArithmeticFunction.moebius q' : ℤ) : ℝ) : ℂ) *
        ∑ r ∈ (Finset.Icc 1 M).filter (fun r => Odd r ∧ r.Coprime q'),
          (((ArithmeticFunction.moebius r : ℤ) : ℝ) : ℂ) * g (q' * r) := by
    set X : ℕ → ℂ := fun r => ((((if r.Coprime q' then ((ArithmeticFunction.moebius r : ℤ) : ℝ) else 0)) : ℝ) : ℂ) with hX
    have hstep1 : ∑ r ∈ S0, (((ArithmeticFunction.moebius (q' * r) : ℤ) : ℝ) : ℂ) * g (q' * r) =
        ∑ r ∈ S0, ((((ArithmeticFunction.moebius q' : ℤ) : ℝ) : ℂ) * X r) * g (q' * r) :=
      Finset.sum_congr rfl (fun r _ => by rw [hfac r])
    have hstep2 : ∑ r ∈ S0, ((((ArithmeticFunction.moebius q' : ℤ) : ℝ) : ℂ) * X r) * g (q' * r) =
        (((ArithmeticFunction.moebius q' : ℤ) : ℝ) : ℂ) * ∑ r ∈ S0, X r * g (q' * r) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro r hr
      ring
    have hstep3 : ∑ r ∈ S0, X r * g (q' * r) =
        ∑ r ∈ (Finset.Icc 1 M).filter (fun r => Odd r ∧ r.Coprime q'),
          (((ArithmeticFunction.moebius r : ℤ) : ℝ) : ℂ) * g (q' * r) := by
      have h2 : ∀ r, X r * g (q' * r) =
          if r.Coprime q' then (((ArithmeticFunction.moebius r : ℤ) : ℝ) : ℂ) * g (q' * r) else 0 := by
        intro r
        by_cases h : r.Coprime q'
        · rw [if_pos h]
          simp only [hX, if_pos h, Complex.ofReal_mul]
        · rw [if_neg h]
          simp only [hX, if_neg h, Complex.ofReal_zero, zero_mul]
      simp_rw [h2]
      rw [← Finset.sum_filter]
      congr 1
      ext r
      simp only [hS0, Finset.mem_filter]
      tauto
    rw [hstep1, hstep2, hstep3]
  exact hsum


private lemma one_div_le_ceil_div_f9c2v (D r : ℕ) (hD : 0 < D) (hr : 1 ≤ r) :
    (1 : ℝ) / (r : ℝ) ≤ (((D + r - 1) / r : ℕ) : ℝ) / (D : ℝ) := by
  have hrpos : 0 < r := by omega
  have hDpos : (0 : ℝ) < D := by exact_mod_cast hD
  have hrposR : (0 : ℝ) < r := by exact_mod_cast hrpos
  have hnat : D ≤ ((D + r - 1) / r) * r := by
    have hdm := Nat.div_add_mod (D + r - 1) r
    rw [mul_comm r] at hdm
    have hmod := Nat.mod_lt (D + r - 1) hrpos
    have hrem : (D + r - 1) % r ≤ r - 1 := by omega
    have hDadd : D + (r - 1) = ((D + r - 1) / r) * r + (D + r - 1) % r := by
      rw [hdm]; omega
    have hle : ((D + r - 1) / r) * r + (D + r - 1) % r ≤
        ((D + r - 1) / r) * r + (r - 1) := Nat.add_le_add_left hrem _
    exact Nat.le_of_add_le_add_right (hDadd.trans_le hle)
  have hreal : (D : ℝ) ≤ (((D + r - 1) / r : ℕ) : ℝ) * (r : ℝ) := by
    exact_mod_cast hnat
  rw [div_le_div_iff₀ hrposR hDpos]
  nlinarith

private lemma floor_div_le_one_div_f9c2v (D r : ℕ) (hD : 0 < D) (hr : 1 ≤ r) :
    (((D / r : ℕ)) : ℝ) / (D : ℝ) ≤ (1 : ℝ) / (r : ℝ) := by
  have hrpos : 0 < r := by omega
  have hDpos : (0 : ℝ) < D := by exact_mod_cast hD
  have hrposR : (0 : ℝ) < r := by exact_mod_cast hrpos
  have hnat : (D / r) * r ≤ D := Nat.div_mul_le_self D r
  have hreal : ((D / r : ℕ) : ℝ) * (r : ℝ) ≤ (D : ℝ) := by
    exact_mod_cast hnat
  rw [div_le_div_iff₀ hDpos hrposR]
  nlinarith

private lemma finite_pos_upper_real_f9c2v :
    (∑ r ∈ ((Finset.Icc 1 1515).filter
        (fun r => Odd r ∧ Nat.Coprime r 4849845 ∧
          (ArithmeticFunction.moebius r : ℤ) = -1)),
      (1 : ℝ) / (r : ℝ)) ≤ (801 : ℝ) / 1000 := by
  set P := (Finset.Icc 1 1515).filter
      (fun r => Odd r ∧ Nat.Coprime r 4849845 ∧
        (ArithmeticFunction.moebius r : ℤ) = -1) with hP
  have hstep : (∑ r ∈ P, (1 : ℝ) / (r : ℝ)) ≤
      ∑ r ∈ P, ((((1000000 + r - 1) / r : ℕ) : ℝ) / (1000000 : ℝ)) := by
    apply Finset.sum_le_sum
    intro r hr
    have hrI := Finset.mem_Icc.mp (Finset.mem_filter.mp hr).1
    exact one_div_le_ceil_div_f9c2v 1000000 r (by norm_num) hrI.1
  have hcert := finite_pos_upper_f9c2v
  have hcertP : (∑ r ∈ P, (1000000 + r - 1) / r) ≤ 801000 := by
    simpa only [P, hP] using hcert
  have hcast : (∑ r ∈ P, ((((1000000 + r - 1) / r : ℕ) : ℝ) / (1000000 : ℝ))) =
      ((∑ r ∈ P, (1000000 + r - 1) / r : ℕ) : ℝ) / (1000000 : ℝ) := by
    rw [Nat.cast_sum, Finset.sum_div]
  rw [hcast] at hstep
  have hcertR : ((∑ r ∈ P, (1000000 + r - 1) / r : ℕ) : ℝ) ≤ 801000 := by
    exact_mod_cast hcertP
  have hD : (0 : ℝ) < 1000000 := by norm_num
  have hfinal : ((∑ r ∈ P, (1000000 + r - 1) / r : ℕ) : ℝ) / 1000000 ≤
      (801 : ℝ) / 1000 := by
    rw [div_le_div_iff₀ hD (by norm_num)]
    nlinarith [hcertR]
  exact le_trans hstep hfinal

private lemma finite_pos_lower_real_f9c2v :
    (4 : ℝ) / 5 ≤
      ∑ r ∈ ((Finset.Icc 1 1515).filter
        (fun r => Odd r ∧ Nat.Coprime r 4849845 ∧
          (ArithmeticFunction.moebius r : ℤ) = -1)),
        (1 : ℝ) / (r : ℝ) := by
  set P := (Finset.Icc 1 1515).filter
      (fun r => Odd r ∧ Nat.Coprime r 4849845 ∧
        (ArithmeticFunction.moebius r : ℤ) = -1) with hP
  have hstep : (∑ r ∈ P, ((((1000000 / r : ℕ)) : ℝ) / (1000000 : ℝ))) ≤
      ∑ r ∈ P, (1 : ℝ) / (r : ℝ) := by
    apply Finset.sum_le_sum
    intro r hr
    have hrI := Finset.mem_Icc.mp (Finset.mem_filter.mp hr).1
    exact floor_div_le_one_div_f9c2v 1000000 r (by norm_num) hrI.1
  have hcert := finite_pos_lower_f9c2v
  have hcertP : (800000 : ℕ) ≤ ∑ r ∈ P, (1000000 : ℕ) / r := by
    simpa only [P, hP] using hcert
  have hcast : (∑ r ∈ P, ((((1000000 / r : ℕ)) : ℝ) / (1000000 : ℝ))) =
      ((∑ r ∈ P, (1000000 : ℕ) / r : ℕ) : ℝ) / (1000000 : ℝ) := by
    rw [Nat.cast_sum, Finset.sum_div]
  rw [hcast] at hstep
  have hlow : ((800000 : ℕ) : ℝ) / (1000000 : ℝ) ≤
      ((∑ r ∈ P, (1000000 : ℕ) / r : ℕ) : ℝ) / (1000000 : ℝ) := by
    apply div_le_div_of_nonneg_right _ (by norm_num)
    exact_mod_cast hcertP
  have hval : ((800000 : ℕ) : ℝ) / (1000000 : ℝ) = (4 : ℝ) / 5 := by norm_num
  rw [hval] at hlow
  exact le_trans hlow hstep

private lemma finite_neg_upper_real_f9c2v :
    (∑ r ∈ ((Finset.Icc 1 1515).filter
        (fun r => Odd r ∧ 1 < r ∧ Nat.Coprime r 4849845 ∧
          (ArithmeticFunction.moebius r : ℤ) = 1)),
      (1 : ℝ) / (r : ℝ)) ≤ (17 : ℝ) / 1000 := by
  set P := (Finset.Icc 1 1515).filter
      (fun r => Odd r ∧ 1 < r ∧ Nat.Coprime r 4849845 ∧
        (ArithmeticFunction.moebius r : ℤ) = 1) with hP
  have hstep : (∑ r ∈ P, (1 : ℝ) / (r : ℝ)) ≤
      ∑ r ∈ P, ((((1000000 + r - 1) / r : ℕ) : ℝ) / (1000000 : ℝ)) := by
    apply Finset.sum_le_sum
    intro r hr
    have hrI := Finset.mem_Icc.mp (Finset.mem_filter.mp hr).1
    exact one_div_le_ceil_div_f9c2v 1000000 r (by norm_num) hrI.1
  have hcert := finite_neg_upper_f9c2v
  have hcertP : (∑ r ∈ P, (1000000 + r - 1) / r) ≤ 17000 := by
    simpa only [P, hP] using hcert
  have hcast : (∑ r ∈ P, ((((1000000 + r - 1) / r : ℕ) : ℝ) / (1000000 : ℝ))) =
      ((∑ r ∈ P, (1000000 + r - 1) / r : ℕ) : ℝ) / (1000000 : ℝ) := by
    rw [Nat.cast_sum, Finset.sum_div]
  rw [hcast] at hstep
  have hcertR : ((∑ r ∈ P, (1000000 + r - 1) / r : ℕ) : ℝ) ≤ 17000 := by
    exact_mod_cast hcertP
  have hD : (0 : ℝ) < 1000000 := by norm_num
  have hfinal : ((∑ r ∈ P, (1000000 + r - 1) / r : ℕ) : ℝ) / 1000000 ≤
      (17 : ℝ) / 1000 := by
    rw [div_le_div_iff₀ hD (by norm_num)]
    nlinarith [hcertR]
  exact le_trans hstep hfinal

private lemma finite_neg_lower_real_f9c2v :
    (168 : ℝ) / 10000 ≤
      ∑ r ∈ ((Finset.Icc 1 1515).filter
        (fun r => Odd r ∧ 1 < r ∧ Nat.Coprime r 4849845 ∧
          (ArithmeticFunction.moebius r : ℤ) = 1)),
        (1 : ℝ) / (r : ℝ) := by
  set P := (Finset.Icc 1 1515).filter
      (fun r => Odd r ∧ 1 < r ∧ Nat.Coprime r 4849845 ∧
        (ArithmeticFunction.moebius r : ℤ) = 1) with hP
  have hstep : (∑ r ∈ P, ((((1000000 / r : ℕ)) : ℝ) / (1000000 : ℝ))) ≤
      ∑ r ∈ P, (1 : ℝ) / (r : ℝ) := by
    apply Finset.sum_le_sum
    intro r hr
    have hrI := Finset.mem_Icc.mp (Finset.mem_filter.mp hr).1
    exact floor_div_le_one_div_f9c2v 1000000 r (by norm_num) hrI.1
  have hcert := finite_neg_lower_f9c2v
  have hcertP : (16800 : ℕ) ≤ ∑ r ∈ P, (1000000 : ℕ) / r := by
    simpa only [P, hP] using hcert
  have hcast : (∑ r ∈ P, ((((1000000 / r : ℕ)) : ℝ) / (1000000 : ℝ))) =
      ((∑ r ∈ P, (1000000 : ℕ) / r : ℕ) : ℝ) / (1000000 : ℝ) := by
    rw [Nat.cast_sum, Finset.sum_div]
  rw [hcast] at hstep
  have hlow : ((16800 : ℕ) : ℝ) / (1000000 : ℝ) ≤
      ((∑ r ∈ P, (1000000 : ℕ) / r : ℕ) : ℝ) / (1000000 : ℝ) := by
    apply div_le_div_of_nonneg_right _ (by norm_num)
    exact_mod_cast hcertP
  have hval : ((16800 : ℕ) : ℝ) / (1000000 : ℝ) = (168 : ℝ) / 10000 := by norm_num
  rw [hval] at hlow
  exact le_trans hlow hstep

private lemma floor_U_div_q_eq_f9c2v :
    ⌊U (2.16e20)⌋₊ / 4849845 = 1515 := by
  have h := floor_U_div_q_f9c2v
  have hq : 0 < 4849845 := by norm_num
  have h1 : 1515 ≤ ⌊U (2.16e20)⌋₊ / 4849845 := by
    rw [Nat.le_div_iff_mul_le hq]
    simpa [mul_comm] using h.1
  have h2 : ⌊U (2.16e20)⌋₊ / 4849845 < 1516 := by
    rw [Nat.div_lt_iff_lt_mul hq]
    simpa [mul_comm] using h.2
  omega

private lemma finite_small_no_pos_f9c2v :
    ((Finset.Icc 1 18).filter
      (fun r => Odd r ∧ Nat.Coprime r 4849845 ∧
        (ArithmeticFunction.moebius r : ℤ) = -1)) = ∅ := by
  decide +kernel

private lemma P_ge_19_f9c2v {r : ℕ} (hr : r ∈ (Finset.Icc 1 1515).filter
      (fun r => Odd r ∧ Nat.Coprime r 4849845 ∧
        (ArithmeticFunction.moebius r : ℤ) = -1)) : 19 ≤ r := by
  by_contra hlt
  have hle18 : r ≤ 18 := by omega
  have hrI := Finset.mem_filter.mp hr
  have hrIcc := Finset.mem_Icc.mp hrI.1
  have hmem : r ∈ (Finset.Icc 1 18).filter
      (fun r => Odd r ∧ Nat.Coprime r 4849845 ∧
        (ArithmeticFunction.moebius r : ℤ) = -1) := by
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_Icc.mpr ⟨hrIcc.1, hle18⟩, hrI.2⟩
  rw [finite_small_no_pos_f9c2v] at hmem
  simp at hmem

private lemma e_int_eq_one_f9c2v (n : ℤ) : e (n : ℝ) = 1 := by
  unfold e
  have h : 2 * (Real.pi : ℂ) * Complex.I * (n : ℝ) =
      (n : ℂ) * (2 * Real.pi * Complex.I) := by
    push_cast; ring
  rw [h]
  simpa using Complex.exp_int_mul_two_pi_mul_I n

private lemma nonres_bound_f9c2v :
    ‖∑ m ∈ ((Finset.Icc 1 ⌊U (2.16e20)⌋₊).filter
        (fun m => Odd m ∧ ¬ 4849845 ∣ m)),
      (((ArithmeticFunction.moebius m : ℤ) : ℝ) : ℂ) *
        ∑ k ∈ Finset.range (Nat.ceil (2.16e20 : ℝ)),
          ((Real.log (2 * (k : ℝ) + 1) *
              eta2 (m * (2 * (k : ℝ) + 1) / (2.16e20)) : ℝ) : ℂ) *
            e ((1 / (4849845 : ℝ)) * m * (2 * (k : ℝ) + 1))‖ ≤
      63500000000000 := by
  set x : ℝ := (2.16e20 : ℝ) with hxdef
  set q : ℕ := 4849845 with hqdef
  set α : ℝ := (1 / (4849845 : ℝ)) with hαdef
  set N : ℕ := Nat.ceil x with hNdef
  have hx0 : 0 < x := by rw [hxdef]; norm_num
  have hU1 : 1 ≤ U x := by
    have h := U_x0_bounds_f9c2v
    rw [← hxdef] at h
    linarith
  have hU0 : 0 < U x := lt_of_lt_of_le zero_lt_one hU1
  have hx4 : 4 * U x ≤ x := by
    have h := U_x0_bounds_f9c2v
    rw [← hxdef] at h
    have hxbig : (216000000000000000000 : ℝ) ≤ x := by
      rw [hxdef]; norm_num
    linarith [h.2, hxbig]
  have hq1 : 1 ≤ q := by rw [hqdef]; norm_num
  have hq0 : 0 < q := by omega
  have hqpos : (0 : ℝ) < q := by exact_mod_cast hq0
  have hαeq : α = 1 / (q : ℝ) := by rw [hαdef, hqdef]; norm_num
  have hg : Int.gcd (2 : ℤ) q = 1 := by
    rw [hqdef]
    decide +kernel
  have hph : ∀ m : ℕ, (m : ℝ) ≤ U x →
      |2 * α * m - ((2 : ℤ) : ℝ) * m / (q : ℝ)| ≤ 1 / (2 * (q : ℝ)) := by
    intro m hm
    have hzero : 2 * α * m - ((2 : ℤ) : ℝ) * m / (q : ℝ) = 0 := by
      rw [hαeq]
      field_simp [hqpos.ne']
      ring
    rw [hzero, abs_zero]
    positivity
  have hrec := reciprocal_f9c2v α (U x) hU1 (2 : ℤ) q hq1 hg hph (N : ℝ)
  set Tf : ℕ → ℂ := fun m =>
    ∑ k ∈ Finset.range N,
      ((Real.log (2 * (k : ℝ) + 1) *
          eta2 (m * (2 * (k : ℝ) + 1) / x) : ℝ) : ℂ) *
        e (α * (m : ℝ) * (2 * (k : ℝ) + 1)) with hTf
  set S := (Finset.Icc 1 ⌊U x⌋₊).filter (fun m => Odd m ∧ ¬ q ∣ m) with hS
  have hT_bound : ∀ m ∈ S, ‖Tf m‖ ≤
      8 * Real.log 2 * Real.log x *
        min (N : ℝ) (1 / (2 * |2 * α * (m : ℝ) - round (2 * α * (m : ℝ))|)) := by
    intro m hm
    rw [hS, Finset.mem_filter, Finset.mem_Icc] at hm
    obtain ⟨⟨hm1, hmW⟩, hmo, hnd⟩ := hm
    have hm0nat : 0 < m := by omega
    have hm0r : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm0nat
    have hmU : (m : ℝ) ≤ U x :=
      le_trans (by exact_mod_cast hmW) (Nat.floor_le hU0.le)
    have hmemrec : m ∈ (Finset.Icc 1 ⌊U x⌋₊).filter (fun m => ¬ q ∣ m) := by
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_Icc.mpr ⟨hm1, hmW⟩, hnd⟩
    have hphase := hrec.1 m hmemrec
    have hphasepos : 0 < |2 * α * (m : ℝ) - round (2 * α * (m : ℝ))| :=
      lt_of_lt_of_le (by positivity) hphase
    have h4m : 4 * (m : ℝ) ≤ x := by
      have h4le : 4 * (m : ℝ) ≤ 4 * U x := by nlinarith [hmU]
      linarith [hx4]
    have hbound := odd_log_eta2_phase_bound325 x (m : ℝ) α hm0r h4m N
      (by simpa only [mul_assoc] using hphasepos)
    have hbound' : ‖∑ i ∈ Finset.range N,
        (Real.log (2 * (i : ℝ) + 1) * eta2 ((m : ℝ) * (2 * (i : ℝ) + 1) / x)) •
          e (α * (m : ℝ) * (2 * (i : ℝ) + 1))‖ ≤
        8 * Real.log 2 * Real.log (x / (m : ℝ)) *
          min (N : ℝ) (1 / (2 * |2 * α * (m : ℝ) - round (2 * α * (m : ℝ))|)) := by
      simpa only [mul_assoc] using hbound
    have hsmul : (∑ i ∈ Finset.range N,
        (Real.log (2 * (i : ℝ) + 1) * eta2 ((m : ℝ) * (2 * (i : ℝ) + 1) / x)) •
          e (α * (m : ℝ) * (2 * (i : ℝ) + 1))) = Tf m := by
      rw [hTf]
      apply Finset.sum_congr rfl
      intro i hi
      rw [Complex.real_smul]
    rw [← hsmul]
    apply hbound'.trans
    have hlogm : Real.log (x / m) ≤ Real.log x := by
      apply Real.log_le_log (by positivity)
      rw [div_le_iff₀ hm0r]
      nlinarith [hx0, show (1 : ℝ) ≤ (m : ℝ) by exact_mod_cast hm1]
    have hminpos : 0 ≤ min (N : ℝ)
        (1 / (2 * |2 * α * (m : ℝ) - round (2 * α * (m : ℝ))|)) :=
      le_min (by positivity) (by positivity)
    have hfac : 8 * Real.log 2 * Real.log (x / m) ≤ 8 * Real.log 2 * Real.log x :=
      mul_le_mul_of_nonneg_left hlogm (by positivity)
    exact mul_le_mul_of_nonneg_right hfac hminpos
  have hnorm_le : ∀ m ∈ S, ‖(((ArithmeticFunction.moebius m : ℤ) : ℝ) : ℂ) * Tf m‖ ≤
      (8 * Real.log 2 * Real.log x) *
        min (N : ℝ) (1 / (2 * |2 * α * (m : ℝ) - round (2 * α * (m : ℝ))|)) := by
    intro m hm
    have hmu : ‖(((ArithmeticFunction.moebius m : ℤ) : ℝ) : ℂ)‖ ≤ 1 := by
      rw [Complex.norm_real, Real.norm_eq_abs, ← Int.cast_abs]
      have := ArithmeticFunction.abs_moebius_le_one (n := m)
      exact_mod_cast this
    have hT := hT_bound m hm
    have hnn : 0 ≤ ‖Tf m‖ := norm_nonneg _
    calc ‖(((ArithmeticFunction.moebius m : ℤ) : ℝ) : ℂ) * Tf m‖
        = ‖(((ArithmeticFunction.moebius m : ℤ) : ℝ) : ℂ)‖ * ‖Tf m‖ := norm_mul _ _
      _ ≤ 1 * ‖Tf m‖ := mul_le_mul_of_nonneg_right hmu hnn
      _ = ‖Tf m‖ := one_mul _
      _ ≤ _ := hT
  have hSsub : S ⊆ (Finset.Icc 1 ⌊U x⌋₊).filter (fun m => ¬ q ∣ m) := by
    intro m hm
    rw [hS, Finset.mem_filter] at hm
    exact Finset.mem_filter.mpr ⟨hm.1, hm.2.2⟩
  have hsumle : (∑ m ∈ S, min (N : ℝ)
        (1 / (2 * |2 * α * (m : ℝ) - round (2 * α * (m : ℝ))|))) ≤
      2 * (U x + (q : ℝ)) * (1 + Real.log (q : ℝ)) := by
    calc (∑ m ∈ S, min (N : ℝ)
          (1 / (2 * |2 * α * (m : ℝ) - round (2 * α * (m : ℝ))|)))
        ≤ ∑ m ∈ (Finset.Icc 1 ⌊U x⌋₊).filter (fun m => ¬ q ∣ m),
            min (N : ℝ) (1 / (2 * |2 * α * (m : ℝ) - round (2 * α * (m : ℝ))|)) :=
          Finset.sum_le_sum_of_subset_of_nonneg hSsub (by intro m _ _; positivity)
      _ ≤ 2 * (U x + (q : ℝ)) * (1 + Real.log (q : ℝ)) := hrec.2
  have hcombined : ‖∑ m ∈ S,
      (((ArithmeticFunction.moebius m : ℤ) : ℝ) : ℂ) * Tf m‖ ≤
      (8 * Real.log 2 * Real.log x) *
        (2 * (U x + (q : ℝ)) * (1 + Real.log (q : ℝ))) := by
    calc ‖∑ m ∈ S, (((ArithmeticFunction.moebius m : ℤ) : ℝ) : ℂ) * Tf m‖
        ≤ ∑ m ∈ S, ‖(((ArithmeticFunction.moebius m : ℤ) : ℝ) : ℂ) * Tf m‖ :=
          norm_sum_le _ _
      _ ≤ ∑ m ∈ S, (8 * Real.log 2 * Real.log x) *
            min (N : ℝ) (1 / (2 * |2 * α * (m : ℝ) - round (2 * α * (m : ℝ))|)) :=
          Finset.sum_le_sum hnorm_le
      _ = (8 * Real.log 2 * Real.log x) *
            ∑ m ∈ S, min (N : ℝ)
              (1 / (2 * |2 * α * (m : ℝ) - round (2 * α * (m : ℝ))|)) := by
          rw [Finset.mul_sum]
      _ ≤ (8 * Real.log 2 * Real.log x) *
            (2 * (U x + (q : ℝ)) * (1 + Real.log (q : ℝ))) :=
          mul_le_mul_of_nonneg_left hsumle (by positivity)
  have hlogx' : Real.log x < 47 := by
    rw [hxdef]
    exact log_x0_bounds_f9c2v.2
  have hlogxpos : 0 ≤ Real.log x := by
    apply Real.log_nonneg
    rw [hxdef]; norm_num
  have hlogq' : Real.log (q : ℝ) < 15.48 := by
    rw [hqdef]
    exact log_q0_upper_f9c2v
  have hlogqpos : 0 ≤ Real.log (q : ℝ) := by
    apply Real.log_nonneg
    have : (1 : ℕ) ≤ q := hq1
    exact_mod_cast this
  have hlog2pos : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hlog2lt : Real.log 2 < 0.6932 := by
    have := Real.log_two_lt_d9
    linarith
  have hUbx : U x ≤ 7350600000 := by
    have h := U_x0_bounds_f9c2v
    rw [← hxdef] at h
    exact h.2
  have hqR : (q : ℝ) = 4849845 := by rw [hqdef]; norm_num
  have hA : 8 * Real.log 2 ≤ 8 * 0.6932 := by nlinarith [hlog2lt]
  have hB : Real.log x ≤ 47 := by linarith [hlogx']
  have hC : U x + (q : ℝ) ≤ 7350600000 + 4849845 := by nlinarith [hUbx, hqR]
  have hD : 1 + Real.log (q : ℝ) ≤ 1 + 15.48 := by linarith [hlogq']
  have hsum_nn : 0 ≤ U x + (q : ℝ) := by positivity
  have hD_nn : 0 ≤ 1 + Real.log (q : ℝ) := by linarith [hlogqpos]
  have hprod1 : (8 * Real.log 2) * Real.log x ≤ (8 * 0.6932) * 47 := by
    apply mul_le_mul hA hB hlogxpos (by norm_num)
  have hprod2 : ((8 * Real.log 2) * Real.log x) * (U x + (q : ℝ)) ≤
      ((8 * 0.6932) * 47) * (7350600000 + 4849845) := by
    apply mul_le_mul hprod1 hC hsum_nn (by norm_num)
  have hprod3 : (((8 * Real.log 2) * Real.log x) * (U x + (q : ℝ))) *
        (1 + Real.log (q : ℝ)) ≤
      (((8 * 0.6932) * 47) * (7350600000 + 4849845)) * (1 + 15.48) := by
    apply mul_le_mul hprod2 hD hD_nn (by norm_num)
  calc ‖∑ m ∈ S,
        (((ArithmeticFunction.moebius m : ℤ) : ℝ) : ℂ) * Tf m‖
      ≤ (8 * Real.log 2 * Real.log x) *
          (2 * (U x + (q : ℝ)) * (1 + Real.log (q : ℝ))) := hcombined
    _ = 2 * (((8 * Real.log 2) * Real.log x) * (U x + (q : ℝ)) *
          (1 + Real.log (q : ℝ))) := by ring
    _ ≤ 2 * ((((8 * 0.6932) * 47) * (7350600000 + 4849845)) * (1 + 15.48)) := by
        apply mul_le_mul_of_nonneg_left hprod3 (by norm_num)
    _ ≤ 63500000000000 := by norm_num

private lemma e_nat_eq_one_f9c2v (n : ℕ) : e (n : ℝ) = 1 := by
  simpa using e_int_eq_one_f9c2v (n : ℤ)

private lemma TfC_resonant_f9c2v (r : ℕ) :
    (∑ k ∈ Finset.range (Nat.ceil (2.16e20 : ℝ)),
      ((Real.log (2 * (k : ℝ) + 1) *
          eta2 (((4849845 * r : ℕ) : ℝ) * (2 * (k : ℝ) + 1) / (2.16e20)) : ℝ) : ℂ) *
        e ((1 / (4849845 : ℝ)) * ((4849845 * r : ℕ) : ℝ) * (2 * (k : ℝ) + 1)))
    = ((∑ k ∈ Finset.range (Nat.ceil (2.16e20 : ℝ)),
        Real.log (2 * (k : ℝ) + 1) *
          eta2 (((4849845 * r : ℕ) : ℝ) * (2 * (k : ℝ) + 1) / (2.16e20))) : ℂ) := by
  simp only [Complex.ofReal_sum, Complex.ofReal_mul]
  apply Finset.sum_congr rfl
  intro k hk
  have he : e ((1 / (4849845 : ℝ)) * ((4849845 * r : ℕ) : ℝ) *
      (2 * (k : ℝ) + 1)) = 1 := by
    have harg : (1 / (4849845 : ℝ)) * ((4849845 * r : ℕ) : ℝ) *
        (2 * (k : ℝ) + 1) = ((r * (2 * k + 1) : ℕ) : ℝ) := by
      push_cast
      field_simp [show (4849845 : ℝ) ≠ 0 by norm_num]
    rw [harg]
    exact e_nat_eq_one_f9c2v (r * (2 * k + 1))
  rw [he, mul_one]

private lemma moebius_sum_split_f9c2v (s : Finset ℕ) (f : ℕ → ℝ) :
    (∑ r ∈ s, ((ArithmeticFunction.moebius r : ℤ) : ℝ) * f r) =
      (∑ r ∈ s.filter (fun r => (ArithmeticFunction.moebius r : ℤ) = 1), f r) -
        ∑ r ∈ s.filter (fun r => (ArithmeticFunction.moebius r : ℤ) = -1), f r := by
  have h1 : (∑ r ∈ s.filter (fun r => (ArithmeticFunction.moebius r : ℤ) = 1), f r) =
      ∑ r ∈ s, if (ArithmeticFunction.moebius r : ℤ) = 1 then f r else 0 := by
    rw [Finset.sum_filter]
  have h2 : (∑ r ∈ s.filter (fun r => (ArithmeticFunction.moebius r : ℤ) = -1), f r) =
      ∑ r ∈ s, if (ArithmeticFunction.moebius r : ℤ) = -1 then f r else 0 := by
    rw [Finset.sum_filter]
  rw [h1, h2, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro r hr
  rcases ArithmeticFunction.moebius_eq_or r with h0 | h1' | hm1
  · simp [h0]
  · simp [h1']
  · norm_num [hm1]

private lemma resonant_lower_f9c2v :
    (168000000000000 : ℝ) ≤
      ∑ r ∈ ((Finset.Icc 1 1515).filter
          (fun r => Odd r ∧ Nat.Coprime r 4849845)),
        ((ArithmeticFunction.moebius r : ℤ) : ℝ) *
          ∑ k ∈ Finset.range (Nat.ceil (2.16e20 : ℝ)),
            Real.log (2 * (k : ℝ) + 1) *
              eta2 (((4849845 * r : ℕ) : ℝ) * (2 * (k : ℝ) + 1) / (2.16e20)) := by
  set x : ℝ := (2.16e20 : ℝ) with hxdef
  set q : ℕ := 4849845 with hqdef
  set N : ℕ := Nat.ceil x with hNdef
  set Rset : Finset ℕ :=
    (Finset.Icc 1 1515).filter (fun r => Odd r ∧ Nat.Coprime r q) with hRset
  set TfR : ℕ → ℝ := fun m =>
    ∑ k ∈ Finset.range N,
      Real.log (2 * (k : ℝ) + 1) *
        eta2 ((m : ℝ) * (2 * (k : ℝ) + 1) / x) with hTfdef
  set Pset : Finset ℕ :=
    Rset.filter (fun r => (ArithmeticFunction.moebius r : ℤ) = -1) with hPset
  set Nset : Finset ℕ :=
    Rset.filter (fun r => (ArithmeticFunction.moebius r : ℤ) = 1) with hNset
  set Nrest : Finset ℕ := Nset.filter (fun r => 1 < r) with hNrest
  have hx0 : 0 < x := by rw [hxdef]; norm_num
  have hq0 : 0 < q := by rw [hqdef]; norm_num
  have hqpos : (0 : ℝ) < q := by exact_mod_cast hq0
  have hqR : (q : ℝ) = 4849845 := by rw [hqdef]; norm_num
  have htarget_eq :
      (∑ r ∈ ((Finset.Icc 1 1515).filter
          (fun r => Odd r ∧ Nat.Coprime r 4849845)),
        ((ArithmeticFunction.moebius r : ℤ) : ℝ) *
          ∑ k ∈ Finset.range (Nat.ceil (2.16e20 : ℝ)),
            Real.log (2 * (k : ℝ) + 1) *
              eta2 (((4849845 * r : ℕ) : ℝ) * (2 * (k : ℝ) + 1) / (2.16e20))) =
      ∑ r ∈ Rset, ((ArithmeticFunction.moebius r : ℤ) : ℝ) * TfR (q * r) := by
    rw [hRset, hTfdef, hNdef, hxdef, hqdef]
  have hRmem : ∀ r ∈ Rset, r ∈ Finset.Icc 1 1515 := by
    intro r hr
    rw [hRset] at hr
    exact (Finset.mem_filter.mp hr).1
  have hP_eq : Pset = (Finset.Icc 1 1515).filter
      (fun r => Odd r ∧ Nat.Coprime r 4849845 ∧
        (ArithmeticFunction.moebius r : ℤ) = -1) := by
    ext r
    simp [hPset, hRset, hqdef, and_assoc]
  have hNrest_eq : Nrest = (Finset.Icc 1 1515).filter
      (fun r => Odd r ∧ 1 < r ∧ Nat.Coprime r 4849845 ∧
        (ArithmeticFunction.moebius r : ℤ) = 1) := by
    ext r
    simp [hNrest, hNset, hRset, hqdef, and_assoc, and_left_comm, and_comm]
  have hPup := finite_pos_upper_real_f9c2v
  rw [← hP_eq] at hPup
  have hPlow := finite_pos_lower_real_f9c2v
  rw [← hP_eq] at hPlow
  have hNrestUp := finite_neg_upper_real_f9c2v
  rw [← hNrest_eq] at hNrestUp
  have hNrestLow := finite_neg_lower_real_f9c2v
  rw [← hNrest_eq] at hNrestLow
  have hP19 : ∀ r ∈ Pset, 19 ≤ r := by
    intro r hr
    apply P_ge_19_f9c2v
    rw [hP_eq] at hr
    exact hr
  have hNrest_le : ∀ r ∈ Nrest, r ≤ 2048 := by
    intro r hr
    have hrN : r ∈ Nset := (Finset.mem_filter.mp hr).1
    have hrR : r ∈ Rset := (Finset.mem_filter.mp hrN).1
    have hrI := Finset.mem_Icc.mp (hRmem r hrR)
    omega
  have hNset_split : ∀ f : ℕ → ℝ,
      (∑ r ∈ Nset, f r) = f 1 + ∑ r ∈ Nrest, f r := by
    intro f
    have h1mem : (1 : ℕ) ∈ Nset := by
      rw [hNset, hRset]
      simp [hqdef, ArithmeticFunction.moebius_apply_one]
    have herase : Nset.erase 1 = Nrest := by
      ext r
      rw [Finset.mem_erase, hNrest, hNset, hRset]
      simp only [Finset.mem_filter, Finset.mem_Icc]
      constructor
      · rintro ⟨hrne, ⟨⟨hrI, hro, hcop⟩, hmu⟩⟩
        refine ⟨⟨⟨hrI, hro, hcop⟩, hmu⟩, ?_⟩
        have hr1 : 1 ≤ r := hrI.1
        omega
      · rintro ⟨⟨⟨hrI, hro, hcop⟩, hmu⟩, hgt⟩
        refine ⟨?_, ⟨⟨hrI, hro, hcop⟩, hmu⟩⟩
        omega
    rw [← Finset.add_sum_erase Nset f h1mem, herase]
  have hNtot_low : (1 + 168 / 10000 : ℝ) ≤
      ∑ r ∈ Nset, (1 : ℝ) / (r : ℝ) := by
    have hlow' := hNrestLow
    simp only [one_div] at hlow'
    rw [hNset_split (fun r => (1 : ℝ) / (r : ℝ))]
    simp only [one_div, Nat.cast_one]
    norm_num
    linarith [hlow']
  have hNtot_up : (∑ r ∈ Nset, (1 : ℝ) / (r : ℝ)) ≤ 1 + 17 / 1000 := by
    have hup' := hNrestUp
    simp only [one_div] at hup'
    rw [hNset_split (fun r => (1 : ℝ) / (r : ℝ))]
    simp only [one_div, Nat.cast_one]
    norm_num
    linarith [hup']
  set S0mu : ℝ := ∑ r ∈ Rset,
    ((ArithmeticFunction.moebius r : ℤ) : ℝ) * ((1 : ℝ) / (r : ℝ)) with hS0def
  set Slogmu : ℝ := ∑ r ∈ Rset,
    ((ArithmeticFunction.moebius r : ℤ) : ℝ) *
      (Real.log (r : ℝ) / (r : ℝ)) with hSlogdef
  have hS0_split : S0mu = (∑ r ∈ Nset, (1 : ℝ) / (r : ℝ)) -
      ∑ r ∈ Pset, (1 : ℝ) / (r : ℝ) := by
    rw [hS0def, moebius_sum_split_f9c2v Rset (fun r => (1 : ℝ) / (r : ℝ))]
  have hS0mu_low : (2158 / 10000 : ℝ) ≤ S0mu := by
    rw [hS0_split]
    linarith [hNtot_low, hPup]
  have hlogNrest_le :
      (∑ r ∈ Nrest, Real.log (r : ℝ) / (r : ℝ)) ≤
        Real.log 2048 * ∑ r ∈ Nrest, (1 : ℝ) / (r : ℝ) := by
    calc (∑ r ∈ Nrest, Real.log (r : ℝ) / (r : ℝ))
        ≤ ∑ r ∈ Nrest, Real.log 2048 * ((1 : ℝ) / (r : ℝ)) := by
          apply Finset.sum_le_sum
          intro r hr
          have hrN : r ∈ Nset := (Finset.mem_filter.mp hr).1
          have hrR : r ∈ Rset := (Finset.mem_filter.mp hrN).1
          have hrI := Finset.mem_Icc.mp (hRmem r hrR)
          have hrpos : 0 < (r : ℝ) := by
            exact_mod_cast (show 0 < r by omega)
          have hrle : r ≤ 2048 := hNrest_le r hr
          have hlr : Real.log (r : ℝ) ≤ Real.log 2048 :=
            Real.log_le_log hrpos (by exact_mod_cast hrle)
          calc Real.log (r : ℝ) / (r : ℝ) ≤ Real.log 2048 / (r : ℝ) :=
                div_le_div_of_nonneg_right hlr hrpos.le
            _ = Real.log 2048 * ((1 : ℝ) / (r : ℝ)) := by field_simp
      _ = Real.log 2048 * ∑ r ∈ Nrest, (1 : ℝ) / (r : ℝ) := by
          rw [Finset.mul_sum]
  have hlogNrest_up :
      (∑ r ∈ Nrest, Real.log (r : ℝ) / (r : ℝ)) ≤ 7.63 * (17 / 1000 : ℝ) := by
    have hlogpos : 0 ≤ Real.log 2048 := Real.log_nonneg (by norm_num)
    have hNrest_sum_nn : 0 ≤ ∑ r ∈ Nrest, (1 : ℝ) / (r : ℝ) :=
      Finset.sum_nonneg (fun r hr => by positivity)
    have hmul := mul_le_mul (log_2048_upper_f9c2v.le) hNrestUp hNrest_sum_nn
      (by norm_num : (0 : ℝ) ≤ 7.63)
    exact hlogNrest_le.trans hmul
  have hlogP_point :
      Real.log 19 * (∑ r ∈ Pset, (1 : ℝ) / (r : ℝ)) ≤
        ∑ r ∈ Pset, Real.log (r : ℝ) / (r : ℝ) := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro r hr
    have hrR : r ∈ Rset := (Finset.mem_filter.mp hr).1
    have hrI := Finset.mem_Icc.mp (hRmem r hrR)
    have hrpos : 0 < (r : ℝ) := by
      exact_mod_cast (show 0 < r by omega)
    have h19 : 19 ≤ r := hP19 r hr
    have hlr : Real.log 19 ≤ Real.log (r : ℝ) :=
      Real.log_le_log (by norm_num) (by exact_mod_cast h19)
    calc Real.log 19 * ((1 : ℝ) / (r : ℝ)) = Real.log 19 / (r : ℝ) := by
          field_simp
      _ ≤ Real.log (r : ℝ) / (r : ℝ) :=
          div_le_div_of_nonneg_right hlr hrpos.le
  have hlogP_ge : (294 / 100 : ℝ) * (4 / 5 : ℝ) ≤
      ∑ r ∈ Pset, Real.log (r : ℝ) / (r : ℝ) := by
    have hlog19 : (294 / 100 : ℝ) ≤ Real.log 19 := by
      linarith [log_19_lower_f9c2v]
    have hlog19_nn : 0 ≤ Real.log 19 := by linarith
    have hmul := mul_le_mul hlog19 hPlow (by norm_num) hlog19_nn
    have hstep := hlogP_point
    linarith [hmul, hstep]
  have hSlogmu_up : Slogmu ≤ 7.63 * (17 / 1000 : ℝ) -
      (294 / 100 : ℝ) * (4 / 5 : ℝ) := by
    rw [hSlogdef, moebius_sum_split_f9c2v Rset
      (fun r => Real.log (r : ℝ) / (r : ℝ))]
    rw [← hNset, ← hPset]
    have hNlog_eq : (∑ r ∈ Nset, Real.log (r : ℝ) / (r : ℝ)) =
        ∑ r ∈ Nrest, Real.log (r : ℝ) / (r : ℝ) := by
      rw [hNset_split (fun r => Real.log (r : ℝ) / (r : ℝ))]
      norm_num
    rw [hNlog_eq]
    linarith [hlogNrest_up, hlogP_ge]
  set Rref : ℕ → ℝ := fun r =>
    (x / (2 * ((q * r : ℕ) : ℝ))) *
      Real.log (x / ((q * r : ℕ) : ℝ)) with hRrefdef
  set RefSum : ℝ := ∑ r ∈ Rset,
    ((ArithmeticFunction.moebius r : ℤ) : ℝ) * Rref r with hRefSumdef
  have hRref_factor : ∀ r ∈ Rset,
      Rref r = (x / (2 * (q : ℝ))) * ((1 : ℝ) / (r : ℝ)) *
        (Real.log (x / (q : ℝ)) - Real.log (r : ℝ)) := by
    intro r hr
    have hrI := Finset.mem_Icc.mp (hRmem r hr)
    have hrpos : 0 < (r : ℝ) := by exact_mod_cast (show 0 < r by omega)
    have hqr : ((q * r : ℕ) : ℝ) = (q : ℝ) * (r : ℝ) := by push_cast; ring
    have hxqpos : 0 < x / (q : ℝ) := div_pos hx0 hqpos
    rw [hRrefdef]
    dsimp only
    rw [hqr]
    have hlog : Real.log (x / ((q : ℝ) * (r : ℝ))) =
        Real.log (x / (q : ℝ)) - Real.log (r : ℝ) := by
      have hdiv : x / ((q : ℝ) * (r : ℝ)) = (x / (q : ℝ)) / (r : ℝ) := by
        field_simp [hqpos.ne', hrpos.ne']
      rw [hdiv, Real.log_div hxqpos.ne' hrpos.ne']
    rw [hlog]
    field_simp [hqpos.ne', hrpos.ne']
  have hRefSum_eq : RefSum = (x / (2 * (q : ℝ))) *
      (Real.log (x / (q : ℝ)) * S0mu - Slogmu) := by
    rw [hRefSumdef, hS0def, hSlogdef]
    have hstep : (∑ r ∈ Rset, ((ArithmeticFunction.moebius r : ℤ) : ℝ) * Rref r) =
        ∑ r ∈ Rset, (x / (2 * (q : ℝ))) *
          ((((ArithmeticFunction.moebius r : ℤ) : ℝ) *
              (Real.log (x / (q : ℝ)) * ((1 : ℝ) / (r : ℝ)))) -
            (((ArithmeticFunction.moebius r : ℤ) : ℝ) *
              (Real.log (r : ℝ) * ((1 : ℝ) / (r : ℝ))))) := by
      apply Finset.sum_congr rfl
      intro r hr
      rw [hRref_factor r hr]
      ring
    rw [hstep, ← Finset.mul_sum]
    congr 1
    rw [Finset.sum_sub_distrib]
    have hL : (∑ r ∈ Rset, ((ArithmeticFunction.moebius r : ℤ) : ℝ) *
          (Real.log (x / (q : ℝ)) * ((1 : ℝ) / (r : ℝ)))) =
        Real.log (x / (q : ℝ)) * ∑ r ∈ Rset,
          ((ArithmeticFunction.moebius r : ℤ) : ℝ) * ((1 : ℝ) / (r : ℝ)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro r hr
      ring
    have hR : (∑ r ∈ Rset, ((ArithmeticFunction.moebius r : ℤ) : ℝ) *
          (Real.log (r : ℝ) * ((1 : ℝ) / (r : ℝ)))) =
        ∑ r ∈ Rset, ((ArithmeticFunction.moebius r : ℤ) : ℝ) *
          (Real.log (r : ℝ) / (r : ℝ)) := by
      apply Finset.sum_congr rfl
      intro r hr
      ring
    rw [hL, hR]
  have hTf_bounds_r : ∀ r ∈ Rset,
      Rref r - Real.log 4 * (x / (2 * ((q * r : ℕ) : ℝ))) -
          4 * Real.log 2 * Real.log x ≤ TfR (q * r) ∧
        TfR (q * r) ≤ Rref r + 8 * Real.log 2 * Real.log x := by
    intro r hr
    have hrI := Finset.mem_Icc.mp (hRmem r hr)
    have hrRle : (r : ℝ) ≤ 1515 := by exact_mod_cast hrI.2
    have hrRge : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hrI.1
    have hqrR : ((q * r : ℕ) : ℝ) = (q : ℝ) * (r : ℝ) := by push_cast; ring
    have hqr_pos : 0 < ((q * r : ℕ) : ℝ) := by
      rw [hqrR]; positivity
    have hqr_one : (1 : ℝ) ≤ ((q * r : ℕ) : ℝ) := by
      rw [hqrR]
      have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast (show 1 ≤ q by omega)
      nlinarith [hq1, hrRge, hqpos]
    have h4m : 4 * ((q * r : ℕ) : ℝ) ≤ x := by
      have hqr_upper : ((q * r : ℕ) : ℝ) ≤ 7347515175 := by
        rw [hqrR, hqR]
        nlinarith [hrRle]
      rw [hxdef]
      linarith
    have hb := Tf_bounds_f9c2v x ((q * r : ℕ) : ℝ) hx0 hqr_pos hqr_one h4m
    constructor
    · rw [hTfdef, hNdef]
      exact hb.1
    · rw [hTfdef, hNdef]
      exact hb.2
  have hN_Tf_low :
      (∑ r ∈ Nset, (Rref r - Real.log 4 * (x / (2 * ((q * r : ℕ) : ℝ))) -
        4 * Real.log 2 * Real.log x)) ≤ ∑ r ∈ Nset, TfR (q * r) := by
    apply Finset.sum_le_sum
    intro r hr
    exact (hTf_bounds_r r (Finset.mem_filter.mp hr).1).1
  have hP_Tf_up :
      (∑ r ∈ Pset, TfR (q * r)) ≤
        ∑ r ∈ Pset, (Rref r + 8 * Real.log 2 * Real.log x) := by
    apply Finset.sum_le_sum
    intro r hr
    exact (hTf_bounds_r r (Finset.mem_filter.mp hr).1).2
  have hNcorr_sum :
      (∑ r ∈ Nset, Real.log 4 * (x / (2 * ((q * r : ℕ) : ℝ)))) =
        Real.log 4 * (x / (2 * (q : ℝ))) *
          (∑ r ∈ Nset, (1 : ℝ) / (r : ℝ)) := by
    calc (∑ r ∈ Nset, Real.log 4 * (x / (2 * ((q * r : ℕ) : ℝ))))
        = ∑ r ∈ Nset, Real.log 4 * (x / (2 * (q : ℝ))) * ((1 : ℝ) / (r : ℝ)) := by
          apply Finset.sum_congr rfl
          intro r hr
          have hrNf : r ∈ Rset.filter
              (fun r => (ArithmeticFunction.moebius r : ℤ) = 1) := by
            rw [← hNset]; exact hr
          have hrR : r ∈ Rset := (Finset.mem_filter.mp hrNf).1
          have hrI := Finset.mem_Icc.mp (hRmem r hrR)
          have hrpos : 0 < (r : ℝ) := by exact_mod_cast (show 0 < r by omega)
          have hqr : ((q * r : ℕ) : ℝ) = (q : ℝ) * (r : ℝ) := by push_cast; ring
          rw [hqr]
          field_simp [hqpos.ne', hrpos.ne']
      _ = Real.log 4 * (x / (2 * (q : ℝ))) *
            ∑ r ∈ Nset, (1 : ℝ) / (r : ℝ) := by rw [Finset.mul_sum]
  have hNerr_sum :
      (∑ r ∈ Nset, 4 * Real.log 2 * Real.log x) =
        (Nset.card : ℝ) * (4 * Real.log 2 * Real.log x) := by
    rw [Finset.sum_const, nsmul_eq_mul]
  have hPerr_sum :
      (∑ r ∈ Pset, 8 * Real.log 2 * Real.log x) =
        (Pset.card : ℝ) * (8 * Real.log 2 * Real.log x) := by
    rw [Finset.sum_const, nsmul_eq_mul]
  have hNcard : (Nset.card : ℝ) ≤ 1515 := by
    have hsub : Nset ⊆ Finset.Icc 1 1515 := by
      intro r hr
      exact hRmem r (Finset.mem_filter.mp hr).1
    have hc := Finset.card_le_card hsub
    have hcval : (Finset.Icc 1 1515).card = 1515 := by simp
    rw [hcval] at hc
    exact_mod_cast hc
  have hPcard : (Pset.card : ℝ) ≤ 1515 := by
    have hsub : Pset ⊆ Finset.Icc 1 1515 := by
      intro r hr
      exact hRmem r (Finset.mem_filter.mp hr).1
    have hc := Finset.card_le_card hsub
    have hcval : (Finset.Icc 1 1515).card = 1515 := by simp
    rw [hcval] at hc
    exact_mod_cast hc
  have hN_expand :
      (∑ r ∈ Nset, (Rref r - Real.log 4 * (x / (2 * ((q * r : ℕ) : ℝ))) -
        4 * Real.log 2 * Real.log x)) =
        (∑ r ∈ Nset, Rref r) -
          Real.log 4 * (x / (2 * (q : ℝ))) * (∑ r ∈ Nset, (1 : ℝ) / (r : ℝ)) -
          ((Nset.card : ℝ) * (4 * Real.log 2 * Real.log x)) := by
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, hNcorr_sum, hNerr_sum]
  have hP_expand :
      (∑ r ∈ Pset, (Rref r + 8 * Real.log 2 * Real.log x)) =
        (∑ r ∈ Pset, Rref r) +
          ((Pset.card : ℝ) * (8 * Real.log 2 * Real.log x)) := by
    rw [Finset.sum_add_distrib, hPerr_sum]
  have hRraw_split' :
      (∑ r ∈ Rset, ((ArithmeticFunction.moebius r : ℤ) : ℝ) * TfR (q * r)) =
        (∑ r ∈ Nset, TfR (q * r)) - ∑ r ∈ Pset, TfR (q * r) := by
    rw [moebius_sum_split_f9c2v Rset (fun r => TfR (q * r))]
  have hRef_split' :
      RefSum = (∑ r ∈ Nset, Rref r) - ∑ r ∈ Pset, Rref r := by
    rw [hRefSumdef, moebius_sum_split_f9c2v Rset (fun r => Rref r)]
  have hRraw_lower :
      RefSum - Real.log 4 * (x / (2 * (q : ℝ))) *
          (∑ r ∈ Nset, (1 : ℝ) / (r : ℝ)) -
        ((Nset.card : ℝ) * (4 * Real.log 2 * Real.log x)) -
        ((Pset.card : ℝ) * (8 * Real.log 2 * Real.log x)) ≤
      ∑ r ∈ Rset, ((ArithmeticFunction.moebius r : ℤ) : ℝ) * TfR (q * r) := by
    rw [hRraw_split']
    have hlowN := hN_Tf_low
    have hupP := hP_Tf_up
    rw [hN_expand] at hlowN
    rw [hP_expand] at hupP
    have hlin : (∑ r ∈ Nset, Rref r) -
          Real.log 4 * (x / (2 * (q : ℝ))) * (∑ r ∈ Nset, (1 : ℝ) / (r : ℝ)) -
          ((Nset.card : ℝ) * (4 * Real.log 2 * Real.log x)) -
        ((∑ r ∈ Pset, Rref r) + (Pset.card : ℝ) * (8 * Real.log 2 * Real.log x)) ≤
        ∑ r ∈ Nset, TfR (q * r) - ∑ r ∈ Pset, TfR (q * r) := by
      have htmp := add_le_add hlowN (neg_le_neg hupP)
      simpa only [sub_eq_add_neg] using htmp
    have hEq : RefSum - Real.log 4 * (x / (2 * (q : ℝ))) *
          (∑ r ∈ Nset, (1 : ℝ) / (r : ℝ)) -
        (Nset.card : ℝ) * (4 * Real.log 2 * Real.log x) -
        (Pset.card : ℝ) * (8 * Real.log 2 * Real.log x) =
        ((∑ r ∈ Nset, Rref r) -
          Real.log 4 * (x / (2 * (q : ℝ))) * (∑ r ∈ Nset, (1 : ℝ) / (r : ℝ)) -
          (Nset.card : ℝ) * (4 * Real.log 2 * Real.log x)) -
        ((∑ r ∈ Pset, Rref r) +
          (Pset.card : ℝ) * (8 * Real.log 2 * Real.log x)) := by
      rw [hRef_split']
      ring
    rwa [hEq]
  have hLx_ge : (3134 / 100 : ℝ) ≤ Real.log (x / (q : ℝ)) := by
    have hxlog : (46.82 : ℝ) < Real.log x := by
      rw [hxdef]; exact log_x0_bounds_f9c2v.1
    have hqlog : Real.log (q : ℝ) < 15.48 := by
      rw [hqdef]; exact log_q0_upper_f9c2v
    have hlogdiv : Real.log (x / (q : ℝ)) = Real.log x - Real.log (q : ℝ) :=
      Real.log_div hx0.ne' hqpos.ne'
    linarith
  have hRef_lower : (x / (2 * (q : ℝ))) * (898 / 100 : ℝ) ≤ RefSum := by
    rw [hRefSum_eq]
    have hS0_nn : 0 ≤ S0mu := by linarith [hS0mu_low]
    have hLx_nn : 0 ≤ Real.log (x / (q : ℝ)) := by linarith [hLx_ge]
    have hprod := mul_le_mul hLx_ge hS0mu_low (by norm_num) hLx_nn
    have hbr : (898 / 100 : ℝ) ≤ Real.log (x / (q : ℝ)) * S0mu - Slogmu := by
      have hSlog_bound := hSlogmu_up
      linarith [hprod, hSlog_bound]
    exact mul_le_mul_of_nonneg_left hbr (by positivity)
  have hlog2_nn : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hlogx_nn : 0 ≤ Real.log x := by
    have := log_x0_bounds_f9c2v
    rw [hxdef]; linarith [this.1]
  have hcorrN_le : Real.log 4 * (x / (2 * (q : ℝ))) *
        (∑ r ∈ Nset, (1 : ℝ) / (r : ℝ)) ≤
      Real.log 4 * (x / (2 * (q : ℝ))) * (1 + 17 / 1000) := by
    apply mul_le_mul_of_nonneg_left hNtot_up
    apply mul_nonneg (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 4))
    positivity
  have hNerr_le : (Nset.card : ℝ) * (4 * Real.log 2 * Real.log x) ≤
      1515 * (4 * Real.log 2 * Real.log x) := by
    apply mul_le_mul_of_nonneg_right hNcard
    positivity
  have hPerr_le : (Pset.card : ℝ) * (8 * Real.log 2 * Real.log x) ≤
      1515 * (8 * Real.log 2 * Real.log x) := by
    apply mul_le_mul_of_nonneg_right hPcard
    positivity
  have hRraw_lower2 :
      (x / (2 * (q : ℝ))) * (898 / 100 : ℝ) -
          Real.log 4 * (x / (2 * (q : ℝ))) * (1 + 17 / 1000) -
          (12 * Real.log 2 * Real.log x) * 1515 ≤
        ∑ r ∈ Rset, ((ArithmeticFunction.moebius r : ℤ) : ℝ) * TfR (q * r) := by
    have hsumCorr : Real.log 4 * (x / (2 * (q : ℝ))) *
          (∑ r ∈ Nset, (1 : ℝ) / (r : ℝ)) +
        (Nset.card : ℝ) * (4 * Real.log 2 * Real.log x) +
        (Pset.card : ℝ) * (8 * Real.log 2 * Real.log x) ≤
        Real.log 4 * (x / (2 * (q : ℝ))) * (1 + 17 / 1000) +
          (12 * Real.log 2 * Real.log x) * 1515 := by
      have hsum := add_le_add hcorrN_le (add_le_add hNerr_le hPerr_le)
      have hEq : 1515 * (4 * Real.log 2 * Real.log x) +
          1515 * (8 * Real.log 2 * Real.log x) =
          (12 * Real.log 2 * Real.log x) * 1515 := by ring
      linarith [hsum, hEq]
    linarith [hRraw_lower, hRef_lower, hsumCorr]
  have hx2q_ge : (22260000000000 : ℝ) ≤ x / (2 * (q : ℝ)) := by
    rw [hxdef, hqdef]
    norm_num
  have hlog4_eq : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]
    push_cast
    ring
  have hlog4_lt : Real.log 4 ≤ 1.3864 := by
    have h2 := Real.log_two_lt_d9
    linarith [hlog4_eq]
  have hlog2_lt : Real.log 2 ≤ 0.6932 := by
    have h2 := Real.log_two_lt_d9
    linarith
  have hlogx_le : Real.log x ≤ 47 := by
    rw [hxdef]
    exact log_x0_bounds_f9c2v.2.le
  have hcoeff : (757 / 100 : ℝ) ≤ 898 / 100 - Real.log 4 * (1 + 17 / 1000) := by
    have hstep := mul_le_mul_of_nonneg_right hlog4_lt
      (by norm_num : (0 : ℝ) ≤ 1 + 17 / 1000)
    have hval : (1.3864 : ℝ) * (1 + 17 / 1000) = 1.4099688 := by norm_num
    linarith [hstep, hval]
  have hprod_ge : (22260000000000 : ℝ) * (757 / 100 : ℝ) ≤
      (x / (2 * (q : ℝ))) * (898 / 100 - Real.log 4 * (1 + 17 / 1000)) := by
    apply mul_le_mul hx2q_ge hcoeff (by norm_num) (by positivity)
  have herr_le : (12 * Real.log 2 * Real.log x) * 1515 ≤
      (12 * 0.6932 * 47) * 1515 := by
    have h1 : 12 * Real.log 2 * Real.log x ≤ 12 * 0.6932 * 47 := by
      apply mul_le_mul
      · apply mul_le_mul_of_nonneg_left hlog2_lt (by norm_num)
      · exact hlogx_le
      · exact hlogx_nn
      · norm_num
    exact mul_le_mul_of_nonneg_right h1 (by norm_num)
  have hnum : (168000000000000 : ℝ) ≤
      (x / (2 * (q : ℝ))) * (898 / 100 : ℝ) -
          Real.log 4 * (x / (2 * (q : ℝ))) * (1 + 17 / 1000) -
          (12 * Real.log 2 * Real.log x) * 1515 := by
    have hsplit : (x / (2 * (q : ℝ))) * (898 / 100 : ℝ) -
          Real.log 4 * (x / (2 * (q : ℝ))) * (1 + 17 / 1000) =
        (x / (2 * (q : ℝ))) * (898 / 100 - Real.log 4 * (1 + 17 / 1000)) := by ring
    rw [hsplit]
    linarith [hprod_ge, herr_le]
  rw [htarget_eq]
  exact le_trans hnum hRraw_lower2

private lemma I1_lower_f9c2v :
    (104000000000000 : ℝ) ≤ ‖I₁ (1 / (4849845 : ℝ)) (2.16e20)‖ := by
  set x : ℝ := (2.16e20 : ℝ) with hxdef
  set q : ℕ := 4849845 with hqdef
  set α : ℝ := (1 / (4849845 : ℝ)) with hαdef
  set N : ℕ := Nat.ceil x with hNdef
  set TfC : ℕ → ℂ := fun m =>
    ∑ k ∈ Finset.range N,
      ((Real.log (2 * (k : ℝ) + 1) *
          eta2 ((m : ℝ) * (2 * (k : ℝ) + 1) / x) : ℝ) : ℂ) *
        e (α * (m : ℝ) * (2 * (k : ℝ) + 1)) with hTfC
  set TfR : ℕ → ℝ := fun m =>
    ∑ k ∈ Finset.range N,
      Real.log (2 * (k : ℝ) + 1) *
        eta2 ((m : ℝ) * (2 * (k : ℝ) + 1) / x) with hTfR
  have hx0 : 0 < x := by rw [hxdef]; norm_num
  have hq0 : 0 < q := by rw [hqdef]; norm_num
  have hq1 : 1 ≤ q := by omega
  have hqodd : Odd q := by rw [hqdef]; exact q0_odd_f9c2v
  have hdecomp := decomp_f9c2v α x hx0
  have hIeq : I₁ α x = ∑ m ∈ (Finset.Icc 1 ⌊U x⌋₊).filter Odd,
      (((ArithmeticFunction.moebius m : ℤ) : ℝ) : ℂ) * TfC m := by
    rw [hdecomp]
  have hsplit_sum := Finset.sum_filter_add_sum_filter_not
    (s := (Finset.Icc 1 ⌊U x⌋₊).filter Odd) (p := fun m => q ∣ m)
    (f := fun m => (((ArithmeticFunction.moebius m : ℤ) : ℝ) : ℂ) * TfC m)
  set ResC : ℂ := ∑ m ∈ ((Finset.Icc 1 ⌊U x⌋₊).filter Odd).filter (fun m => q ∣ m),
    (((ArithmeticFunction.moebius m : ℤ) : ℝ) : ℂ) * TfC m with hResC
  set NonC : ℂ := ∑ m ∈ ((Finset.Icc 1 ⌊U x⌋₊).filter Odd).filter (fun m => ¬ q ∣ m),
    (((ArithmeticFunction.moebius m : ℤ) : ℝ) : ℂ) * TfC m with hNonC
  have hI_split : I₁ α x = ResC + NonC := by
    rw [hIeq, ← hsplit_sum]
  have hSres_eq : ((Finset.Icc 1 ⌊U x⌋₊).filter Odd).filter (fun m => q ∣ m) =
      (Finset.Icc 1 ⌊U x⌋₊).filter (fun m => Odd m ∧ q ∣ m) := by
    ext m
    simp only [Finset.mem_filter]
    tauto
  have hreidx := resonant_reindex_f9c2v (U x) q hq1 hqodd TfC
  have hfloorq : ⌊U x⌋₊ / q = 1515 := by
    rw [hxdef, hqdef]
    exact floor_U_div_q_eq_f9c2v
  have hResC_reindex : ResC =
      (((ArithmeticFunction.moebius q : ℤ) : ℝ) : ℂ) *
        ∑ r ∈ (Finset.Icc 1 1515).filter (fun r => Odd r ∧ r.Coprime q),
          (((ArithmeticFunction.moebius r : ℤ) : ℝ) : ℂ) * TfC (q * r) := by
    have h' := hreidx
    rw [hfloorq] at h'
    rw [hResC, hSres_eq]
    exact h' 
  have hmuq : (((ArithmeticFunction.moebius q : ℤ) : ℝ) : ℂ) = -1 := by
    rw [hqdef]
    have h := q0_moebius_f9c2v
    rw [h]
    norm_num
  have hTfC_eq : ∀ r : ℕ, TfC (q * r) = ((TfR (q * r) : ℝ) : ℂ) := by
    intro r
    have h := TfC_resonant_f9c2v r
    rw [hTfC, hTfR, hNdef, hxdef, hαdef, hqdef]
    conv_rhs => simp only [Complex.ofReal_sum, Complex.ofReal_mul]
    exact h
  set Rraw : ℝ :=
    ∑ r ∈ (Finset.Icc 1 1515).filter (fun r => Odd r ∧ r.Coprime q),
      ((ArithmeticFunction.moebius r : ℤ) : ℝ) * TfR (q * r) with hRraw
  have hResC_eq : ResC = -((Rraw : ℝ) : ℂ) := by
    rw [hResC_reindex, hmuq]
    rw [show (∑ r ∈ (Finset.Icc 1 1515).filter (fun r => Odd r ∧ r.Coprime q),
          (((ArithmeticFunction.moebius r : ℤ) : ℝ) : ℂ) * TfC (q * r)) =
        (((Rraw : ℝ)) : ℂ) by
      rw [hRraw, Complex.ofReal_sum]
      apply Finset.sum_congr rfl
      intro r hr
      rw [hTfC_eq r, Complex.ofReal_mul]
    ]
    simp
  have hRraw_bound : (168000000000000 : ℝ) ≤ Rraw := by
    rw [hRraw, hTfR, hNdef, hxdef, hqdef]
    exact resonant_lower_f9c2v
  have hRes_norm : ‖ResC‖ = Rraw := by
    rw [hResC_eq, norm_neg, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (by linarith [hRraw_bound])]
  have hNon_le : ‖NonC‖ ≤ 63500000000000 := by
    rw [hNonC]
    have hfilter_eq :
        ((Finset.Icc 1 ⌊U x⌋₊).filter Odd).filter (fun m => ¬ q ∣ m) =
          (Finset.Icc 1 ⌊U (2.16e20)⌋₊).filter
            (fun m => Odd m ∧ ¬ 4849845 ∣ m) := by
      rw [hxdef, hqdef]
      ext m
      simp only [Finset.mem_filter]
      tauto
    rw [hfilter_eq]
    have hbound := nonres_bound_f9c2v
    have hsum_eq :
        (∑ m ∈ (Finset.Icc 1 ⌊U (2.16e20)⌋₊).filter
            (fun m => Odd m ∧ ¬ 4849845 ∣ m),
          (((ArithmeticFunction.moebius m : ℤ) : ℝ) : ℂ) *
            TfC m) =
        (∑ m ∈ (Finset.Icc 1 ⌊U (2.16e20)⌋₊).filter
            (fun m => Odd m ∧ ¬ 4849845 ∣ m),
          (((ArithmeticFunction.moebius m : ℤ) : ℝ) : ℂ) *
            ∑ k ∈ Finset.range (Nat.ceil (2.16e20 : ℝ)),
              ((Real.log (2 * (k : ℝ) + 1) *
                  eta2 (m * (2 * (k : ℝ) + 1) / (2.16e20)) : ℝ) : ℂ) *
                e ((1 / (4849845 : ℝ)) * m * (2 * (k : ℝ) + 1))) := by
      rw [hTfC, hNdef, hαdef, hxdef]
    rw [hsum_eq]
    exact hbound
  have htri : ‖ResC‖ ≤ ‖I₁ α x‖ + ‖NonC‖ := by
    have hsub : ResC = I₁ α x - NonC := by
      rw [hI_split]
      ring
    rw [hsub]
    exact norm_sub_le _ _
  have hfinal : (104000000000000 : ℝ) ≤ ‖I₁ α x‖ := by
    have hres_ge : (168000000000000 : ℝ) ≤ ‖ResC‖ := by
      rw [hRes_norm]
      exact hRraw_bound
    linarith [htri, hres_ge, hNon_le]
  rw [hxdef, hαdef] at hfinal
  exact hfinal

private lemma pow_x0_two_thirds_f9c2v :
    (2.16e20 : ℝ) ^ ((2 : ℝ) / 3) = 3.6e13 := by
  have h : (2.16e20 : ℝ) = (6e6 : ℝ) ^ (3 : ℕ) := by norm_num
  rw [h, ← Real.rpow_natCast (6e6 : ℝ) 3,
    ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 6e6)]
  norm_num

private lemma E0_upper_f9c2v :
    0.090843 * (2.16e20 : ℝ) ^ ((2 : ℝ) / 3) +
      0.001063 * (2.16e20 : ℝ) ^ ((2 : ℝ) / 3) *
        (Real.log (2.16e20)) ^ 2 ≤ 9e13 := by
  rw [pow_x0_two_thirds_f9c2v]
  have hlog := log_x0_bounds_f9c2v
  have hL2 : (Real.log (2.16e20)) ^ 2 ≤ 47 ^ 2 := by
    have h0 : 0 < Real.log (2.16e20) := by linarith [hlog.1]
    have h2 : Real.log (2.16e20) ≤ 47 := by linarith [hlog.2]
    nlinarith [h0, h2]
  nlinarith [hL2]

theorem not_typeI_eq52_case_a : ¬ (type_of% @typeI_eq52_case_a) := by
  intro h
  have hxle : (2.16e20 : ℝ) ≤ 2.16e20 := le_rfl
  obtain ⟨hq1, hqQ, hcase⟩ := witness_k7q2 (2.16e20 : ℝ) hxle
  have happ := h (2.16e20 : ℝ) (1 / (4849845 : ℝ))
    (⌊(2.16e20 : ℝ) ^ ((1 : ℝ) / 3) / 6⌋₊ + 1) (0 : ℝ) hxle hq1 hqQ hcase
  have happ' : ‖I₁ (1 / (4849845 : ℝ)) (2.16e20)‖ ≤
      0.090843 * (2.16e20 : ℝ) ^ ((2 : ℝ) / 3) +
        0.001063 * (2.16e20 : ℝ) ^ ((2 : ℝ) / 3) *
          (Real.log (2.16e20)) ^ 2 := by
    simpa using happ
  have hE := E0_upper_f9c2v
  have hI := I1_lower_f9c2v
  linarith

theorem not_typeI_eq52_case_b : ¬ (type_of% @typeI_eq52_case_b) := by
  intro h
  have hxle : (2.16e20 : ℝ) ≤ 2.16e20 := le_rfl
  have hqQ : (1 : ℝ) ≤ (2.16e20 : ℝ) ^ ((2 : ℝ) / 3) / (500 * Real.sqrt 6) := by
    rw [pow_x0_two_thirds_f9c2v, le_div_iff₀ (by positivity : (0 : ℝ) < 500 * Real.sqrt 6)]
    have hs := sqrt6_bounds_f9c2v
    nlinarith [hs.2]
  have hcase : (8 : ℝ) < |(100000000 : ℝ)| ∧
      8 * ((2.16e20 : ℝ) ^ ((1 : ℝ) / 3) / 6) < |(100000000 : ℝ)| * (1 : ℝ) := by
    rw [x0_rpow_third_f9c2v]
    norm_num
  have happ := h (2.16e20 : ℝ) (1 / (4849845 : ℝ)) 1 (100000000 : ℝ)
    hxle (by norm_num) (by simpa using hqQ) (by simpa using hcase)
  have hmin_le : min (1 : ℝ) (0.798437 / (100000000 : ℝ) ^ 2) ≤
      0.798437 / (100000000 : ℝ) ^ 2 := min_le_right _ _
  have hmin_nn : 0 ≤ min (1 : ℝ) (0.798437 / (100000000 : ℝ) ^ 2) :=
    le_min (by norm_num) (by positivity)
  have htot : Nat.totient 1 = 1 := by norm_num
  have hbr_nn : 0 ≤ (2 / 3 : ℝ) * Real.log (2.16e20) - 4.99944 +
      1.00303 * (((1 : ℕ) : ℝ) / Nat.totient 1) := by
    rw [htot]
    have hlog := log_x0_bounds_f9c2v
    norm_num
    linarith [hlog.1]
  have hbr_le : (2 / 3 : ℝ) * Real.log (2.16e20) - 4.99944 +
      1.00303 * (((1 : ℕ) : ℝ) / Nat.totient 1) ≤ 28 := by
    rw [htot]
    have hlog := log_x0_bounds_f9c2v
    norm_num
    linarith [hlog.2]
  have hmain_le : (2.16e20 : ℝ) / (1 : ℕ) *
      min (1 : ℝ) (0.798437 / (100000000 : ℝ) ^ 2) *
      ((2 / 3 : ℝ) * Real.log (2.16e20) - 4.99944 +
        1.00303 * (((1 : ℕ) : ℝ) / Nat.totient 1)) ≤ 1000000 := by
    have hxnn : (0 : ℝ) ≤ (2.16e20 : ℝ) / (1 : ℕ) := by positivity
    have hc_nn : 0 ≤ 0.798437 / (100000000 : ℝ) ^ 2 := by positivity
    have hstep1 : (2.16e20 : ℝ) / (1 : ℕ) *
        min (1 : ℝ) (0.798437 / (100000000 : ℝ) ^ 2) ≤
        (2.16e20 : ℝ) / (1 : ℕ) * (0.798437 / (100000000 : ℝ) ^ 2) :=
      mul_le_mul_of_nonneg_left hmin_le hxnn
    have hstep2 : (2.16e20 : ℝ) / (1 : ℕ) *
        min (1 : ℝ) (0.798437 / (100000000 : ℝ) ^ 2) *
          ((2 / 3 : ℝ) * Real.log (2.16e20) - 4.99944 +
            1.00303 * (((1 : ℕ) : ℝ) / Nat.totient 1)) ≤
        ((2.16e20 : ℝ) / (1 : ℕ) * (0.798437 / (100000000 : ℝ) ^ 2)) * 28 := by
      apply mul_le_mul hstep1 hbr_le hbr_nn
      apply mul_nonneg hxnn hc_nn
    have hval : ((2.16e20 : ℝ) / (1 : ℕ) * (0.798437 / (100000000 : ℝ) ^ 2)) * 28 ≤
        1000000 := by norm_num
    linarith [hstep2, hval]
  have happ' : ‖I₁ (1 / (4849845 : ℝ)) (2.16e20)‖ ≤
      (2.16e20 : ℝ) / (1 : ℕ) *
        min (1 : ℝ) (0.798437 / (100000000 : ℝ) ^ 2) *
        ((2 / 3 : ℝ) * Real.log (2.16e20) - 4.99944 +
          1.00303 * (((1 : ℕ) : ℝ) / Nat.totient 1)) +
        0.090843 * (2.16e20 : ℝ) ^ ((2 : ℝ) / 3) +
          0.001063 * (2.16e20 : ℝ) ^ ((2 : ℝ) / 3) *
            (Real.log (2.16e20)) ^ 2 := by
    simpa using happ
  have hE := E0_upper_f9c2v
  have hI := I1_lower_f9c2v
  linarith

end LeanLab.HelfgottArcs.Decomp119LeavesI1
