/-
Split118SieveTwoHuxleyC: the HARD LEAF leaf118TwoHB_pair_sum of Split118SieveTwoHuxleyB.lean split
along Cai 2002, P0044, pages 603 to 604, display 4.13. ROUTE BURST S9 burst-20261210, KEEP GOING.
The paper writes e = p1 p2 with N^(1/11) ≤ p1 < N^(1/3.29) ≤ p2 < (N / p1)^(1/2) and evaluates the
double prime sum one prime at a time.
* huxB_pair_nonneg and huxB_sum_le_pairs, PROVED: the sum over E is at most the double sum over
  the pairs, coprimality dropped.
* leaf118TwoHB_inner, HARD: the sum in p2, uniformly in p1, against the b integral.
* leaf118TwoHB_outer, HARD: the weighted sum in p1 against the a integral.
* leaf118TwoHB_mertens_window, PROVED from Mertens' second theorem mertens2_block of
  AlmostPrimes/Decomp1528b.lean: the sum of 1/p1 on the window is at most 2.
* leaf118TwoHB_pair_sum_of_split, PROVED from them: the exact statement of leaf118TwoHB_pair_sum.
No new definition. AI wrote the Lean code. Binary Goldbach is open.
-/
import LeanLab.Cai2002.Split118SieveTwoHuxleyB
import LeanLab.AlmostPrimes.Decomp1528b

open Finset Real
noncomputable section
namespace LeanLab.Cai2002


/-! ### Helpers for the two prime sums of display 4.13

The two LEAFs below are the prime number theorem with partial summation, uniformly in `p1`, in the
two variables of display 4.13. The generic step is `leaf118TwoH_pnt_weighted` of
Split118SieveTwoHuxleyPNTWeighted.lean, already applied in `leaf118TwoH_pnt_inner` and
`leaf118TwoH_pnt_outer` of Split118SieveTwoHuxleyPS.lean; what is left here is the evaluation of the
inner integral (`inner118PO`), the substitution `t = N^a` for the outer one, and the two numeric
bounds `G ≤ 16` and `J ≤ 16` that turn the `1 + δ/16` factors into the `+ δ` of the statements. -/

/-- The weight `G` of display 4.13 is `log N` times `g118PO (log N) x` at `x = log p1`. -/
private theorem huxC_mul_g (N : ℕ) (x : ℝ) (hN : 1 < (N : ℝ)) (hx : x < Real.log N) :
    Real.log N * g118PO (Real.log N) x =
      Real.log (2.29 - 3.29 * (x / Real.log N)) / (1 - x / Real.log N) := by
  have hL : 0 < Real.log N := Real.log_pos hN
  have hD : Real.log N - x ≠ 0 := by
    have : 0 < Real.log N - x := by linarith
    exact this.ne'
  have h1a : 1 - x / Real.log N ≠ 0 := by
    have : 0 < 1 - x / Real.log N := by
      rw [sub_pos, div_lt_one hL]; exact hx
    exact this.ne'
  have harg : (3.29 : ℝ) * x / Real.log N = 3.29 * (x / Real.log N) := by ring
  unfold g118PO
  rw [harg]
  field_simp

/-- The substitution `t = N^a`, written in the one-variable form used by
`intervalIntegral.integral_comp_mul_deriv'`: the outer weight `G(t)/t` is the derivative of `a`. -/
private theorem huxC_mul_f (N : ℕ) (t : ℝ) (hN : 1 < (N : ℝ)) (ht : 1 < t)
    (hle : Real.log t ≤ Real.log N * (100 / 329)) :
    (1 / (t * Real.log t)) * g118PO (Real.log N) (Real.log t) =
      (1 / Real.log N) * ((fun a : ℝ => Real.log (2.29 - 3.29 * a) / (a * (1 - a)))
        (Real.log t / Real.log N) * (1 / (t * Real.log N))) := by
  have hL : 0 < Real.log N := Real.log_pos hN
  have ht0 : 0 < t := by linarith
  have htne : t ≠ 0 := ht0.ne'
  have hltne : Real.log t ≠ 0 := (Real.log_pos ht).ne'
  have hd : Real.log N * (100 / 329) < Real.log N := by
    have h3 : (100 / 329 : ℝ) < 1 := by norm_num
    nlinarith
  have hDne : Real.log N - Real.log t ≠ 0 := by
    have : 0 < Real.log N - Real.log t := by linarith
    exact this.ne'
  have ha_ne : Real.log t / Real.log N ≠ 0 := div_ne_zero hltne hL.ne'
  have h1a : 1 - Real.log t / Real.log N ≠ 0 := by
    have h2 : Real.log t / Real.log N < 1 := by
      rw [div_lt_one hL]; linarith
    have : 0 < 1 - Real.log t / Real.log N := by linarith
    exact this.ne'
  have hq : 2.29 - 3.29 * (Real.log t / Real.log N) ≠ 0 := by
    have h2 : Real.log t / Real.log N ≤ 100 / 329 := by
      rw [div_le_iff₀ hL]; linarith
    have h3 : 3.29 * (Real.log t / Real.log N) ≤ 1 := by
      have h4 : (3.29 : ℝ) * (100 / 329) = 1 := by norm_num
      nlinarith
    linarith
  have harg : (3.29 : ℝ) * Real.log t / Real.log N = 3.29 * (Real.log t / Real.log N) := by
    ring
  unfold g118PO
  rw [harg]
  field_simp

/-- `Real.log p1 < Real.log N` and `Real.log p1 ≤ (100/329) Real.log N` for a prime `p1 < z2 N`. -/
private theorem huxC_log_bounds (N p1 : ℕ) (hN : 1 < (N : ℝ)) (hp1 : p1.Prime)
    (hlt : (p1 : ℝ) < z2 N) :
    Real.log (p1 : ℝ) < Real.log N ∧ Real.log (p1 : ℝ) ≤ Real.log N * (100 / 329) := by
  have hN0 : (0 : ℝ) < N := by linarith
  have hp1pos : (0 : ℝ) < (p1 : ℝ) := by exact_mod_cast hp1.pos
  have h := Real.log_lt_log hp1pos hlt
  rw [z2, Real.log_rpow hN0, show (1 / 3.29 : ℝ) = 100 / 329 by norm_num, mul_comm] at h
  have hL : 0 < Real.log N := Real.log_pos hN
  refine ⟨?_, h.le⟩
  have h2 : Real.log N * (100 / 329) < Real.log N := by
    have h3 : (100 / 329 : ℝ) < 1 := by norm_num
    nlinarith
  linarith

/-- The weight `G` of display 4.13 at a prime `p1` is at most 16 (it is at most 2.58). -/
private theorem huxC_G_le (N p1 : ℕ) (hN : 1 < (N : ℝ)) (hp1 : p1.Prime)
    (hlt : (p1 : ℝ) < z2 N) :
    Real.log (2.29 - 3.29 * (Real.log p1 / Real.log N)) / (1 - Real.log p1 / Real.log N) ≤ 16 := by
  have hN0 : (0 : ℝ) < N := by linarith
  have hL : 0 < Real.log N := Real.log_pos hN
  have hp1pos : (0 : ℝ) < (p1 : ℝ) := by exact_mod_cast hp1.pos
  have hp1two : (2 : ℝ) ≤ (p1 : ℝ) := by exact_mod_cast hp1.two_le
  have hlogpos : 0 < Real.log (p1 : ℝ) := Real.log_pos (by linarith)
  have hlt' : Real.log (p1 : ℝ) < (1 / 3.29) * Real.log N := by
    have h := Real.log_lt_log hp1pos hlt
    rwa [z2, Real.log_rpow hN0] at h
  have ha_lt : Real.log (p1 : ℝ) / Real.log N < 1 / 3.29 := by
    rw [div_lt_iff₀ hL]; linarith
  have ha_pos : 0 ≤ Real.log (p1 : ℝ) / Real.log N := by positivity
  have hq : 0 < 2.29 - 3.29 * (Real.log (p1 : ℝ) / Real.log N) := by
    have h1 : 3.29 * (Real.log (p1 : ℝ) / Real.log N) < 1 := by
      have h2 := mul_lt_mul_of_pos_left ha_lt (by norm_num : (0 : ℝ) < 3.29)
      have h3 : (3.29 : ℝ) * (1 / 3.29) = 1 := by norm_num
      linarith
    linarith
  have hlogq : Real.log (2.29 - 3.29 * (Real.log (p1 : ℝ) / Real.log N)) ≤ 1.29 := by
    have h := Real.log_le_sub_one_of_pos hq
    have hnn : 0 ≤ 3.29 * (Real.log (p1 : ℝ) / Real.log N) := by positivity
    linarith
  have h1a : 0 < 1 - Real.log (p1 : ℝ) / Real.log N := by
    have h2 : Real.log (p1 : ℝ) / Real.log N < 1 := lt_trans ha_lt (by norm_num)
    linarith
  have hinv : 1 / (1 - Real.log (p1 : ℝ) / Real.log N) ≤ 2 := by
    rw [div_le_iff₀ h1a]
    have h2 : Real.log (p1 : ℝ) / Real.log N < 1 := lt_trans ha_lt (by norm_num)
    linarith
  calc Real.log (2.29 - 3.29 * (Real.log p1 / Real.log N)) / (1 - Real.log p1 / Real.log N)
      = Real.log (2.29 - 3.29 * (Real.log (p1 : ℝ) / Real.log N)) *
          (1 / (1 - Real.log (p1 : ℝ) / Real.log N)) := by ring
    _ ≤ 1.29 * 2 :=
        mul_le_mul hlogq hinv (by positivity) (by norm_num)
    _ ≤ 16 := by norm_num

/-- The integral `J` of display 4.13 is at most 16 (its value is about 0.766). -/
private theorem huxC_J_le :
    (∫ a in (1 / 11 : ℝ)..(1 / 3.29), Real.log (2.29 - 3.29 * a) / (a * (1 - a))) ≤ 16 := by
  have hab : (1 / 11 : ℝ) ≤ 1 / 3.29 := by norm_num
  have hb := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := (1 / 11 : ℝ)) (b := (1 / 3.29))
    (f := fun a : ℝ => Real.log (2.29 - 3.29 * a) / (a * (1 - a))) (C := 22) ?_
  · calc (∫ a in (1 / 11 : ℝ)..(1 / 3.29), Real.log (2.29 - 3.29 * a) / (a * (1 - a)))
        ≤ |∫ a in (1 / 11 : ℝ)..(1 / 3.29), Real.log (2.29 - 3.29 * a) / (a * (1 - a))| :=
          le_abs_self _
      _ = ‖∫ a in (1 / 11 : ℝ)..(1 / 3.29), Real.log (2.29 - 3.29 * a) / (a * (1 - a))‖ :=
          (Real.norm_eq_abs _).symm
      _ ≤ 22 * |1 / 3.29 - 1 / 11| := hb
      _ ≤ 16 := by norm_num
  · intro x hx
    rw [Set.uIoc_of_le hab] at hx
    obtain ⟨hx1, hx2⟩ := hx
    have hx0 : (0 : ℝ) < x := by linarith
    have h1x : (0 : ℝ) < 1 - x := by linarith
    have hq : 0 < 2.29 - 3.29 * x := by
      have h1 : 3.29 * x ≤ 1 := by nlinarith
      linarith
    have hlog1 : Real.log (2.29 - 3.29 * x) ≤ 1.29 := by
      have h := Real.log_le_sub_one_of_pos hq
      nlinarith
    have hlog0 : 0 ≤ Real.log (2.29 - 3.29 * x) := Real.log_nonneg (by linarith)
    have hinv : 1 / (x * (1 - x)) ≤ 17 := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith
    have hval : Real.log (2.29 - 3.29 * x) / (x * (1 - x)) =
        Real.log (2.29 - 3.29 * x) * (1 / (x * (1 - x))) := by ring
    rw [hval, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    calc Real.log (2.29 - 3.29 * x) * (1 / (x * (1 - x)))
        ≤ 1.29 * 17 := mul_le_mul hlog1 hinv (by positivity) (by norm_num)
      _ ≤ 22 := by norm_num

/-- The outer double integral of display 4.13 equals `1 / log N` times the integral of `J`: the
substitution `t = N^a`, with the inner integral already evaluated by `inner118PO`. -/
private theorem huxC_D_eq (N : ℕ) (hN : 2 ≤ N) :
    (∫ t in z1 N..z2 N, (1 / (t * Real.log t)) *
        ∫ u in z2 N..((N : ℝ) / t) ^ (1 / 2 : ℝ),
          1 / (u * Real.log u * Real.log ((N : ℝ) / (t * u))))
      = (1 / Real.log N) *
        ∫ a in (1 / 11 : ℝ)..(1 / 3.29), Real.log (2.29 - 3.29 * a) / (a * (1 - a)) := by
  have hN1 : (1 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 1 < N)
  have hN0 : (0 : ℝ) < (N : ℝ) := by linarith
  have hL : 0 < Real.log N := Real.log_pos hN1
  have hz1log : Real.log (z1 N) = Real.log N / 11 := by
    rw [z1, Real.log_rpow hN0]; ring
  have hz2log : Real.log (z2 N) = Real.log N * (100 / 329) := by
    rw [z2, Real.log_rpow hN0]; norm_num; ring
  have hz11 : 1 < z1 N := Real.one_lt_rpow hN1 (by norm_num)
  have hz12 : z1 N ≤ z2 N := Real.rpow_le_rpow_of_exponent_le hN1.le (by norm_num)
  have hmem : ∀ t ∈ Set.uIcc (z1 N) (z2 N),
      1 < t ∧ Real.log t ≤ Real.log N * (100 / 329) := by
    intro t ht
    rw [Set.uIcc_of_le hz12] at ht
    refine ⟨lt_of_lt_of_le hz11 ht.1, ?_⟩
    have h2 := Real.log_le_log (by linarith [ht.1] : (0 : ℝ) < t) ht.2
    rw [hz2log] at h2
    exact h2
  have hstep : ∀ t ∈ Set.uIcc (z1 N) (z2 N),
      (1 / (t * Real.log t)) *
          (∫ u in z2 N..((N : ℝ) / t) ^ (1 / 2 : ℝ),
            1 / (u * Real.log u * Real.log ((N : ℝ) / (t * u)))) =
        (1 / Real.log N) * ((fun a : ℝ => Real.log (2.29 - 3.29 * a) / (a * (1 - a)))
          (Real.log t / Real.log N) * (1 / (t * Real.log N))) := by
    intro t ht
    obtain ⟨ht1, htl2⟩ := hmem t ht
    have ht0 : 0 < t := by linarith
    have hlogt : 0 < Real.log t := Real.log_pos ht1
    have hltL : Real.log t < Real.log N := by nlinarith
    rw [inner118PO N hN1 t ht0 hlogt htl2, huxC_mul_f N t hN1 ht1 htl2]
  have hderiv : ∀ t ∈ Set.uIcc (z1 N) (z2 N),
      HasDerivAt (fun t : ℝ => Real.log t / Real.log N) (1 / (t * Real.log N)) t := by
    intro t ht
    obtain ⟨ht1, _⟩ := hmem t ht
    have ht0 : 0 < t := by linarith
    have h := (Real.hasDerivAt_log ht0.ne').div_const (Real.log N)
    refine h.congr_deriv ?_
    field_simp
  have hcont : ContinuousOn (fun t : ℝ => 1 / (t * Real.log N)) (Set.uIcc (z1 N) (z2 N)) := by
    apply ContinuousOn.div continuousOn_const
    · exact continuousOn_id.mul continuousOn_const
    · intro t ht
      obtain ⟨ht1, _⟩ := hmem t ht
      have ht0 : 0 < t := by linarith
      positivity
  have himg : (fun t : ℝ => Real.log t / Real.log N) '' Set.uIcc (z1 N) (z2 N) ⊆
      Set.Icc (1 / 11 : ℝ) (1 / 3.29) := by
    rintro _ ⟨t, ht, rfl⟩
    obtain ⟨ht1, htl2⟩ := hmem t ht
    rw [Set.uIcc_of_le hz12] at ht
    have hlog1 : Real.log N / 11 ≤ Real.log t := by
      have h2 := Real.log_le_log (by linarith : (0 : ℝ) < z1 N) ht.1
      rw [hz1log] at h2
      exact h2
    constructor
    · rw [le_div_iff₀ hL]
      rw [show (1 / 11 : ℝ) * Real.log N = Real.log N / 11 by ring]
      exact hlog1
    · rw [div_le_iff₀ hL]
      calc Real.log t ≤ Real.log N * (100 / 329) := htl2
        _ = (1 / 3.29) * Real.log N := by
            rw [show (1 / 3.29 : ℝ) = 100 / 329 by norm_num, mul_comm]
  have hgc : ContinuousOn (fun a : ℝ => Real.log (2.29 - 3.29 * a) / (a * (1 - a)))
      (Set.Icc (1 / 11 : ℝ) (1 / 3.29)) := by
    apply ContinuousOn.div
    · refine Real.continuousOn_log.comp ?_ ?_
      · exact continuousOn_const.sub (continuousOn_const.mul continuousOn_id)
      · intro a ha
        have h1 : 3.29 * a ≤ 1 := by
          have h2 : a ≤ 1 / 3.29 := ha.2
          nlinarith
        show 2.29 - 3.29 * a ≠ 0
        linarith
    · exact continuousOn_id.mul (continuousOn_const.sub continuousOn_id)
    · intro a ha
      have ha0 : 0 < a := by linarith [ha.1]
      have ha1 : 0 < 1 - a := by linarith [ha.2]
      exact (mul_pos ha0 ha1).ne'
  have hsub := intervalIntegral.integral_comp_mul_deriv' (a := z1 N) (b := z2 N)
    (f := fun t : ℝ => Real.log t / Real.log N) (f' := fun t : ℝ => 1 / (t * Real.log N))
    (g := fun a : ℝ => Real.log (2.29 - 3.29 * a) / (a * (1 - a)))
    hderiv hcont (hgc.mono himg)
  simp only [Function.comp_apply] at hsub
  rw [intervalIntegral.integral_congr hstep, intervalIntegral.integral_const_mul]
  congr 1
  rw [hsub]
  have e1 : Real.log (z1 N) / Real.log N = 1 / 11 := by
    rw [hz1log]; field_simp
  have e2 : Real.log (z2 N) / Real.log N = 1 / 3.29 := by
    rw [hz2log]; field_simp
    try norm_num
  rw [e1, e2]

/-- LEAF: Cai 2002 pages 603 to 604, display 4.13, the inner prime number theorem step in p2:
uniformly for primes p1 in [N^(1/11), N^(1/3.29)), with a = log p1 / log N, the sum over primes
p2 in [N^(1/3.29), (N / p1)^(1/2)) of 1 / (p2 log (N / (p1 p2))) is at most
(log (2.29 - 3.29 a) / (1 - a) + δ) / log N for large N: the b integral of 1/(b (1 - a - b))
over [1/3.29, (1 - a)/2] in b = log p2 / log N.
Class HARD: Mertens' theorem or the prime number theorem with partial summation, uniform in p1. -/
theorem leaf118TwoHB_inner (δ : ℝ) (hδ : 0 < δ) :
    ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N → ∀ p1 : ℕ, p1.Prime → z1 N ≤ (p1 : ℝ) → (p1 : ℝ) < z2 N →
      ∑ p2 ∈ (range (N + 1)).filter (fun p2 : ℕ => p2.Prime ∧ z2 N ≤ (p2 : ℝ) ∧
          (p2 : ℝ) < ((N : ℝ) / p1) ^ (1 / 2 : ℝ)),
        1 / ((p2 : ℝ) * Real.log ((N : ℝ) / ((p1 : ℝ) * p2))) ≤
      (Real.log (2.29 - 3.29 * (Real.log p1 / Real.log N)) / (1 - Real.log p1 / Real.log N) + δ) /
        Real.log N := by
  obtain ⟨N1, hN1⟩ := leaf118TwoH_pnt_inner (δ / 16) (by positivity)
  refine ⟨max N1 3, fun N hN p1 hp1 hz1 hz2 => ?_⟩
  have hN1' : N1 ≤ N := le_trans (le_max_left _ _) hN
  have hN1R : (1 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 1 < N)
  have hL : 0 < Real.log N := Real.log_pos hN1R
  have hp1pos : (0 : ℝ) < (p1 : ℝ) := by exact_mod_cast hp1.pos
  have hp1two : (2 : ℝ) ≤ (p1 : ℝ) := by exact_mod_cast hp1.two_le
  have hlogp1 : 0 < Real.log (p1 : ℝ) := Real.log_pos (by linarith)
  obtain ⟨hlt, hle⟩ := huxC_log_bounds N p1 hN1R hp1 hz2
  have hstep : (∑ p2 ∈ (range (N + 1)).filter (fun p2 : ℕ => p2.Prime ∧ z2 N ≤ (p2 : ℝ) ∧
          (p2 : ℝ) < ((N : ℝ) / p1) ^ (1 / 2 : ℝ)),
        1 / ((p2 : ℝ) * Real.log ((N : ℝ) / (p1 * p2))))
      ≤ (1 + δ / 16) * g118PO (Real.log N) (Real.log (p1 : ℝ)) := by
    have h := hN1 N hN1' p1 hp1 hz1 hz2
    rwa [inner118PO N hN1R (p1 : ℝ) hp1pos hlogp1 hle] at h
  have hg_eq : g118PO (Real.log N) (Real.log (p1 : ℝ)) =
      Real.log (2.29 - 3.29 * (Real.log p1 / Real.log N)) / (1 - Real.log p1 / Real.log N) /
        Real.log N := by
    have h := huxC_mul_g N (Real.log (p1 : ℝ)) hN1R hlt
    rw [← h]
    field_simp
  calc (∑ p2 ∈ (range (N + 1)).filter (fun p2 : ℕ => p2.Prime ∧ z2 N ≤ (p2 : ℝ) ∧
          (p2 : ℝ) < ((N : ℝ) / p1) ^ (1 / 2 : ℝ)),
        1 / ((p2 : ℝ) * Real.log ((N : ℝ) / (p1 * p2))))
      ≤ (1 + δ / 16) * g118PO (Real.log N) (Real.log (p1 : ℝ)) := hstep
    _ = (1 + δ / 16) * (Real.log (2.29 - 3.29 * (Real.log p1 / Real.log N)) /
          (1 - Real.log p1 / Real.log N) / Real.log N) := by rw [hg_eq]
    _ = ((1 + δ / 16) * (Real.log (2.29 - 3.29 * (Real.log p1 / Real.log N)) /
          (1 - Real.log p1 / Real.log N))) / Real.log N := by ring
    _ ≤ (Real.log (2.29 - 3.29 * (Real.log p1 / Real.log N)) / (1 - Real.log p1 / Real.log N) + δ) /
          Real.log N := by
        apply div_le_div_of_nonneg_right _ hL.le
        nlinarith [huxC_G_le N p1 hN1R hp1 hz2, hδ]

/-- LEAF: Cai 2002 page 604, display 4.13, the outer prime number theorem step in p1: the sum
over primes p1 in [N^(1/11), N^(1/3.29)) of (1/p1) log (2.29 - 3.29 a) / (1 - a),
a = log p1 / log N, tends to the integral over a in [1/11, 1/3.29] of
log (2.29 - 3.29 a) / (a (1 - a)).
Class HARD: Mertens' theorem with a Riemann-Stieltjes comparison for a continuous weight. -/
theorem leaf118TwoHB_outer (δ : ℝ) (hδ : 0 < δ) :
    ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N →
      ∑ p1 ∈ (range (N + 1)).filter (fun p1 : ℕ => p1.Prime ∧ z1 N ≤ (p1 : ℝ) ∧ (p1 : ℝ) < z2 N),
        (1 / (p1 : ℝ)) * (Real.log (2.29 - 3.29 * (Real.log p1 / Real.log N)) /
          (1 - Real.log p1 / Real.log N)) ≤
      (∫ a in (1 / 11 : ℝ)..(1 / 3.29), Real.log (2.29 - 3.29 * a) / (a * (1 - a))) + δ := by
  obtain ⟨N1, hN1⟩ := leaf118TwoH_pnt_outer (δ / 16) (by positivity)
  refine ⟨max N1 3, fun N hN => ?_⟩
  have hN1' : N1 ≤ N := le_trans (le_max_left _ _) hN
  have hN3 : 3 ≤ N := le_trans (le_max_right _ _) hN
  have hN2 : 2 ≤ N := by omega
  have hN1R : (1 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 1 < N)
  have hL : 0 < Real.log N := Real.log_pos hN1R
  have hstep : ∀ p1 ∈ (range (N + 1)).filter (fun p1 : ℕ => p1.Prime ∧ z1 N ≤ (p1 : ℝ) ∧
        (p1 : ℝ) < z2 N),
      (1 / (p1 : ℝ)) * (Real.log (2.29 - 3.29 * (Real.log p1 / Real.log N)) /
          (1 - Real.log p1 / Real.log N)) =
      Real.log N * ((1 / (p1 : ℝ)) * ∫ u in z2 N..((N : ℝ) / p1) ^ (1 / 2 : ℝ),
          1 / (u * Real.log u * Real.log ((N : ℝ) / (p1 * u)))) := by
    intro p1 hp1
    obtain ⟨-, hpr, hz1, hz2⟩ := Finset.mem_filter.mp hp1
    have hp1pos : (0 : ℝ) < (p1 : ℝ) := by exact_mod_cast hpr.pos
    have hp1two : (2 : ℝ) ≤ (p1 : ℝ) := by exact_mod_cast hpr.two_le
    have hlogp1 : 0 < Real.log (p1 : ℝ) := Real.log_pos (by linarith)
    obtain ⟨hlt, hle⟩ := huxC_log_bounds N p1 hN1R hpr hz2
    rw [← huxC_mul_g N (Real.log (p1 : ℝ)) hN1R hlt,
      inner118PO N hN1R (p1 : ℝ) hp1pos hlogp1 hle]
    ring
  have houter := hN1 N hN1'
  calc (∑ p1 ∈ (range (N + 1)).filter (fun p1 : ℕ => p1.Prime ∧ z1 N ≤ (p1 : ℝ) ∧
        (p1 : ℝ) < z2 N),
        (1 / (p1 : ℝ)) * (Real.log (2.29 - 3.29 * (Real.log p1 / Real.log N)) /
          (1 - Real.log p1 / Real.log N)))
      = Real.log N * ∑ p1 ∈ (range (N + 1)).filter (fun p1 : ℕ => p1.Prime ∧ z1 N ≤ (p1 : ℝ) ∧
          (p1 : ℝ) < z2 N),
          (1 / (p1 : ℝ)) * ∫ u in z2 N..((N : ℝ) / p1) ^ (1 / 2 : ℝ),
            1 / (u * Real.log u * Real.log ((N : ℝ) / (p1 * u))) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl hstep
    _ ≤ Real.log N * ((1 + δ / 16) * (∫ t in z1 N..z2 N, (1 / (t * Real.log t)) *
        ∫ u in z2 N..((N : ℝ) / t) ^ (1 / 2 : ℝ),
          1 / (u * Real.log u * Real.log ((N : ℝ) / (t * u))))) :=
        mul_le_mul_of_nonneg_left houter hL.le
    _ = (1 + δ / 16) * (Real.log N * (∫ t in z1 N..z2 N, (1 / (t * Real.log t)) *
        ∫ u in z2 N..((N : ℝ) / t) ^ (1 / 2 : ℝ),
          1 / (u * Real.log u * Real.log ((N : ℝ) / (t * u))))) := by ring
    _ = (1 + δ / 16) * (∫ a in (1 / 11 : ℝ)..(1 / 3.29),
          Real.log (2.29 - 3.29 * a) / (a * (1 - a))) := by
        rw [huxC_D_eq N hN2]
        field_simp
    _ ≤ (∫ a in (1 / 11 : ℝ)..(1 / 3.29), Real.log (2.29 - 3.29 * a) / (a * (1 - a))) + δ := by
        nlinarith [huxC_J_le, hδ]

/-- Cai 2002 page 604, Mertens' theorem on the window of p1: the sum of 1/p1 over primes
p1 in [N^(1/11), N^(1/3.29)) tends to log (11 / 3.29); here only the bound 2 is used, for large N.
PROVED from the explicit Mertens second theorem mertens2_block of AlmostPrimes/Decomp1528b.lean
with y = N^(1/11)/2 and x = N^(1/3.29), N0 = ⌈exp 100⌉: the sum is at most
log (log x / log y) + 4 / log y = 2 log 2 + 4 / log y ≤ 2. -/
theorem leaf118TwoHB_mertens_window :
    ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N →
      ∑ p1 ∈ (range (N + 1)).filter (fun p1 : ℕ => p1.Prime ∧ z1 N ≤ (p1 : ℝ) ∧ (p1 : ℝ) < z2 N),
        1 / (p1 : ℝ) ≤ 2 := by
  refine ⟨⌈Real.exp 100⌉₊, fun N hN => ?_⟩
  have hNe : Real.exp 100 ≤ N := le_trans (Nat.le_ceil _) (by exact_mod_cast hN)
  have hN0 : (0 : ℝ) < N := lt_of_lt_of_le (Real.exp_pos _) hNe
  have hL : 100 ≤ Real.log N := by
    rw [← Real.log_exp 100]; exact Real.log_le_log (Real.exp_pos _) hNe
  have hl2 := Real.log_two_lt_d9
  have hl2' := Real.log_two_gt_d9
  set y : ℝ := (N : ℝ) ^ (1 / 11 : ℝ) / 2 with hy
  set x : ℝ := (N : ℝ) ^ (1 / 3.29 : ℝ) with hx
  have hlogy : Real.log y = Real.log N / 11 - Real.log 2 := by
    rw [hy, Real.log_div (by positivity) (by norm_num), Real.log_rpow hN0]; ring
  have hlogx : Real.log x = (100 / 329) * Real.log N := by
    rw [hx, Real.log_rpow hN0]; norm_num
  have hly7 : 7 ≤ Real.log y := by rw [hlogy]; linarith
  have hy2 : 2 ≤ y := by
    have : Real.log 2 ≤ Real.log y := by linarith
    have hypos : 0 < y := by positivity
    exact (Real.log_le_log_iff (by norm_num) hypos).mp this
  have hyx : y ≤ x := by
    have : Real.log y ≤ Real.log x := by rw [hlogy, hlogx]; linarith
    exact (Real.log_le_log_iff (by positivity) (by positivity)).mp this
  have hblock := LeanLab.AlmostPrimes.Decomp1528b.mertens2_block hy2 hyx
  have hsub : (range (N + 1)).filter (fun p1 : ℕ => p1.Prime ∧ z1 N ≤ (p1 : ℝ) ∧ (p1 : ℝ) < z2 N) ⊆
      (Ioc ⌊y⌋₊ ⌊x⌋₊).filter Nat.Prime := by
    intro p hp
    obtain ⟨_, hpr, hz1, hz2⟩ := Finset.mem_filter.mp hp
    refine Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨?_, ?_⟩, hpr⟩
    · have hyp : y < p := by
        have : (N : ℝ) ^ (1 / 11 : ℝ) ≤ p := hz1
        have hpos : 0 < (N : ℝ) ^ (1 / 11 : ℝ) := by positivity
        rw [hy]; linarith
      exact (Nat.floor_lt (by linarith)).mpr hyp
    · exact Nat.le_floor (le_of_lt hz2)
  have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub
    (fun p _ _ => by positivity : ∀ p ∈ (Ioc ⌊y⌋₊ ⌊x⌋₊).filter Nat.Prime, p ∉ _ → 0 ≤ (1 : ℝ) / p)
  have hup := le_of_abs_le hblock
  have hly : 0 < Real.log y := by linarith
  have hlx : 0 < Real.log x := by linarith [hyx, Real.log_le_log (by linarith) hyx]
  have hratio : Real.log (Real.log x) - Real.log (Real.log y) ≤ 2 * Real.log 2 := by
    rw [← Real.log_div hlx.ne' hly.ne']
    have h4 : Real.log x / Real.log y ≤ 4 := by
      rw [div_le_iff₀ hly, hlogx, hlogy]; linarith
    calc Real.log (Real.log x / Real.log y) ≤ Real.log 4 :=
          Real.log_le_log (by positivity) h4
      _ = 2 * Real.log 2 := by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
  have h4y : 4 / Real.log y ≤ 4 / 7 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hly7
  linarith

/-- A pair p1 < N^(1/3.29) ≤ p2 < (N/p1)^(1/2) with p1 ≤ N has 0 < p1 p2 < N, so
1 / (p1 p2 log (N / (p1 p2))) ≥ 0. PROVED. -/
theorem huxB_pair_nonneg (N p1 p2 : ℕ) (hp1 : p1.Prime) (hp2 : p2.Prime) (hp1N : p1 ≤ N)
    (hp2N : (p2 : ℝ) < ((N : ℝ) / p1) ^ (1 / 2 : ℝ)) :
    0 ≤ 1 / (((p1 * p2 : ℕ) : ℝ) * Real.log ((N : ℝ) / ((p1 * p2 : ℕ) : ℝ))) := by
  have hp1pos : (0 : ℝ) < p1 := by exact_mod_cast hp1.pos
  have hp2pos : (0 : ℝ) < p2 := by exact_mod_cast hp2.pos
  have hN : (0 : ℝ) < N := lt_of_lt_of_le hp1pos (by exact_mod_cast hp1N)
  have h0 : 0 ≤ (N : ℝ) / p1 := by positivity
  have hsq : (p2 : ℝ) ^ 2 < (N : ℝ) / p1 := by
    have hsqrt : (((N : ℝ) / p1) ^ (1 / 2 : ℝ)) ^ 2 = (N : ℝ) / p1 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul h0]; norm_num
    calc (p2 : ℝ) ^ 2 < (((N : ℝ) / p1) ^ (1 / 2 : ℝ)) ^ 2 :=
          pow_lt_pow_left₀ hp2N hp2pos.le (by norm_num)
      _ = (N : ℝ) / p1 := hsqrt
  have he2 : ((p1 : ℝ) * p2) ^ 2 < (N : ℝ) ^ 2 := by
    have : ((p1 : ℝ) * p2) ^ 2 = (p1 : ℝ) ^ 2 * (p2 : ℝ) ^ 2 := by ring
    rw [this]
    calc (p1 : ℝ) ^ 2 * (p2 : ℝ) ^ 2 < (p1 : ℝ) ^ 2 * ((N : ℝ) / p1) :=
          mul_lt_mul_of_pos_left hsq (by positivity)
      _ = (p1 : ℝ) * N := by field_simp
      _ ≤ (N : ℝ) * N := mul_le_mul_of_nonneg_right (by exact_mod_cast hp1N) hN.le
      _ = (N : ℝ) ^ 2 := by ring
  have hle : (p1 : ℝ) * p2 ≤ N := le_of_lt (lt_of_pow_lt_pow_left₀ 2 hN.le he2)
  push_cast
  apply div_nonneg zero_le_one
  apply mul_nonneg (by positivity)
  apply Real.log_nonneg
  rw [le_div_iff₀ (by positivity), one_mul]
  exact hle

/-- The sum over E is at most the double sum over the pairs (p1, p2) of page 603: E is contained
in the image of the pairs under multiplication, the coprimality condition is dropped, and every
term is nonnegative. PROVED. -/
theorem huxB_sum_le_pairs (N : ℕ) :
    ∑ e ∈ caiE118Two N, 1 / ((e : ℝ) * Real.log ((N : ℝ) / e)) ≤
      ∑ p1 ∈ (range (N + 1)).filter (fun p1 : ℕ => p1.Prime ∧ z1 N ≤ (p1 : ℝ) ∧ (p1 : ℝ) < z2 N),
        ∑ p2 ∈ (range (N + 1)).filter (fun p2 : ℕ => p2.Prime ∧ z2 N ≤ (p2 : ℝ) ∧
            (p2 : ℝ) < ((N : ℝ) / p1) ^ (1 / 2 : ℝ)),
          1 / (((p1 * p2 : ℕ) : ℝ) * Real.log ((N : ℝ) / ((p1 * p2 : ℕ) : ℝ))) := by
  set P1 := (range (N + 1)).filter (fun p1 : ℕ => p1.Prime ∧ z1 N ≤ (p1 : ℝ) ∧ (p1 : ℝ) < z2 N)
  set P2 : ℕ → Finset ℕ := fun p1 => (range (N + 1)).filter (fun p2 : ℕ => p2.Prime ∧
    z2 N ≤ (p2 : ℝ) ∧ (p2 : ℝ) < ((N : ℝ) / p1) ^ (1 / 2 : ℝ))
  set f : ℕ → ℝ := fun e => 1 / ((e : ℝ) * Real.log ((N : ℝ) / e))
  have hsub : caiE118Two N ⊆ (P1.sigma P2).image (fun x => x.1 * x.2) := by
    intro e he
    unfold caiE118Two at he
    rw [Finset.mem_filter] at he
    obtain ⟨_, p1, hp1r, p2, hp2r, hp1, hp2, rfl, hz1, hz12, hz2, hp2N, _⟩ := he
    rw [Finset.mem_range] at hp1r hp2r
    rw [Finset.mem_image]
    refine ⟨⟨p1, p2⟩, ?_, rfl⟩
    rw [Finset.mem_sigma]
    exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hp1r, hp1, hz1, hz12⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hp2r, hp2, hz2, hp2N⟩⟩
  have hnn : ∀ x ∈ P1.sigma P2, 0 ≤ f (x.1 * x.2) := by
    intro x hx
    rw [Finset.mem_sigma] at hx
    obtain ⟨h1, h2⟩ := hx
    obtain ⟨hr1, hp1, _, _⟩ := Finset.mem_filter.mp h1
    obtain ⟨_, hp2, _, hp2N⟩ := Finset.mem_filter.mp h2
    exact huxB_pair_nonneg N x.1 x.2 hp1 hp2 (Nat.lt_succ_iff.mp (Finset.mem_range.mp hr1)) hp2N
  have hnn' : ∀ e ∈ (P1.sigma P2).image (fun x => x.1 * x.2), 0 ≤ f e := by
    intro e he
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp he
    exact hnn x hx
  calc ∑ e ∈ caiE118Two N, f e ≤ ∑ e ∈ (P1.sigma P2).image (fun x => x.1 * x.2), f e :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun e he _ => hnn' e he)
    _ ≤ ∑ x ∈ P1.sigma P2, f (x.1 * x.2) :=
        Finset.sum_image_le_of_nonneg hnn'
    _ = ∑ p1 ∈ P1, ∑ p2 ∈ P2 p1, f (p1 * p2) := Finset.sum_sigma _ _ _

/-- The exact statement of leaf118TwoHB_pair_sum of Split118SieveTwoHuxleyB.lean, PROVED from the
three LEAFs above: the sum over E is at most the double sum over (p1, p2), the inner sum in p2 is
leaf118TwoHB_inner at δ/4, and the outer sums in p1 are leaf118TwoHB_outer at δ/2 and
leaf118TwoHB_mertens_window. -/
theorem leaf118TwoHB_pair_sum_of_split (δ : ℝ) (hδ : 0 < δ) :
    ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N →
      ∑ e ∈ caiE118Two N, 1 / ((e : ℝ) * Real.log ((N : ℝ) / e)) ≤
        ((∫ a in (1 / 11 : ℝ)..(1 / 3.29), Real.log (2.29 - 3.29 * a) / (a * (1 - a))) + δ) /
          Real.log N := by
  obtain ⟨N1, h1⟩ := leaf118TwoHB_inner (δ / 4) (by positivity)
  obtain ⟨N2, h2⟩ := leaf118TwoHB_outer (δ / 2) (by positivity)
  obtain ⟨N3, h3⟩ := leaf118TwoHB_mertens_window
  refine ⟨max (max N1 N2) (max N3 1), fun N hN => ?_⟩
  have hN1 : N1 ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hN
  have hN2 : N2 ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hN
  have hN3 : N3 ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hN
  have hNone : 1 ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hN
  have hlogN : 0 ≤ Real.log N := Real.log_nonneg (by exact_mod_cast hNone)
  set J := ∫ a in (1 / 11 : ℝ)..(1 / 3.29), Real.log (2.29 - 3.29 * a) / (a * (1 - a))
  set P1 := (range (N + 1)).filter (fun p1 : ℕ => p1.Prime ∧ z1 N ≤ (p1 : ℝ) ∧ (p1 : ℝ) < z2 N)
  set G : ℕ → ℝ := fun p1 => Real.log (2.29 - 3.29 * (Real.log p1 / Real.log N)) /
    (1 - Real.log p1 / Real.log N)
  have hstep : ∀ p1 ∈ P1,
      ∑ p2 ∈ (range (N + 1)).filter (fun p2 : ℕ => p2.Prime ∧ z2 N ≤ (p2 : ℝ) ∧
          (p2 : ℝ) < ((N : ℝ) / p1) ^ (1 / 2 : ℝ)),
        1 / (((p1 * p2 : ℕ) : ℝ) * Real.log ((N : ℝ) / ((p1 * p2 : ℕ) : ℝ))) ≤
      (1 / (p1 : ℝ)) * G p1 / Real.log N + (δ / 4) * (1 / (p1 : ℝ)) / Real.log N := by
    intro p1 hp1
    obtain ⟨_, hpr, hz1, hz2⟩ := Finset.mem_filter.mp hp1
    have hp1pos : (0 : ℝ) < p1 := by exact_mod_cast hpr.pos
    have heq : ∀ p2 : ℕ, 1 / (((p1 * p2 : ℕ) : ℝ) * Real.log ((N : ℝ) / ((p1 * p2 : ℕ) : ℝ))) =
        (1 / (p1 : ℝ)) * (1 / ((p2 : ℝ) * Real.log ((N : ℝ) / ((p1 : ℝ) * p2)))) := by
      intro p2
      push_cast
      rw [one_div, one_div, one_div, mul_assoc, mul_inv]
    rw [Finset.sum_congr rfl (fun p2 _ => heq p2), ← Finset.mul_sum]
    have hin := h1 N hN1 p1 hpr hz1 hz2
    have := mul_le_mul_of_nonneg_left hin (one_div_nonneg.mpr hp1pos.le)
    calc _ ≤ _ := this
      _ = _ := by simp only [G]; ring
  have hm := h3 N hN3
  have ho := h2 N hN2
  calc ∑ e ∈ caiE118Two N, 1 / ((e : ℝ) * Real.log ((N : ℝ) / e))
      ≤ _ := huxB_sum_le_pairs N
    _ ≤ ∑ p1 ∈ P1, ((1 / (p1 : ℝ)) * G p1 / Real.log N +
          (δ / 4) * (1 / (p1 : ℝ)) / Real.log N) := Finset.sum_le_sum hstep
    _ = ((∑ p1 ∈ P1, (1 / (p1 : ℝ)) * G p1) +
          (δ / 4) * ∑ p1 ∈ P1, 1 / (p1 : ℝ)) / Real.log N := by
        rw [Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.sum_div, ← Finset.mul_sum,
          add_div]
    _ ≤ (J + δ) / Real.log N := by
        apply div_le_div_of_nonneg_right _ hlogN
        have : (δ / 4) * ∑ p1 ∈ P1, 1 / (p1 : ℝ) ≤ (δ / 4) * 2 :=
          mul_le_mul_of_nonneg_left hm (by positivity)
        have ho' : ∑ p1 ∈ P1, (1 / (p1 : ℝ)) * G p1 ≤ J + δ / 2 := ho
        linarith

/-- Check, not a new statement: same type as the LEAF of Split118SieveTwoHuxleyB.lean. -/
example : (type_of% @leaf118TwoHB_pair_sum) = (type_of% @leaf118TwoHB_pair_sum_of_split) := rfl

end LeanLab.Cai2002

#print axioms LeanLab.Cai2002.huxB_pair_nonneg
#print axioms LeanLab.Cai2002.huxB_sum_le_pairs
#print axioms LeanLab.Cai2002.leaf118TwoHB_pair_sum_of_split
