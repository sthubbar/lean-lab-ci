/-
Kumchev and Liu 2007, arXiv 0801.0130.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.KumchevLiu2007.PrimeCofactorDyadic628
import LeanLab.KumchevLiu2007.QuadraticEnergy674
import LeanLab.KumchevLiu2007.Prep1122KLLemma31Cases

namespace LeanLab.KumchevLiu2007.BlockSplit628

open Filter MeasureTheory Eq33RouteD
open scoped BigOperators
attribute [local instance] Classical.propDecidable

/-- P0088 page 10 Lemma 3.1, at the printed lower endpoint.
With x equal to a square and H its square root, many single-square
intervals have full length H. The quadratic phase has norm one on each. -/
theorem cofactor_typeI_boundary_energy (N : ℕ) (hN : 8 ≤ N) (α : ℝ) :
    let x := (N : ℝ) ^ 2
    (N : ℝ) ^ 2 / 8 ≤
      quadraticEnergy (Finset.range (⌊Real.sqrt (3 * x)⌋₊ + 1)) (N : ℝ) α x (2 * x) (fun _ => 1) := by
  let x := (N : ℝ) ^ 2
  let S := Finset.range (⌊Real.sqrt (3 * x)⌋₊ + 1)
  let T := Finset.Ioc N (N + N / 4)
  let hit (t : ℝ) (m : ℕ) := t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + (N : ℝ)
  let f (m : ℕ) (t : ℝ) : ℝ := if hit t m then 1 else 0
  have hN0 : 0 ≤ (N : ℝ) := Nat.cast_nonneg _
  have hN8 : (8 : ℝ) ≤ N := by exact_mod_cast hN
  have hx : 0 ≤ x := sq_nonneg _
  have hab : x ≤ 2 * x := by linarith
  have hbounds (m : ℕ) (hm : m ∈ T) :
      x ≤ (m : ℝ) ^ 2 - N ∧ (m : ℝ) ^ 2 ≤ 2 * x := by
    obtain ⟨hm1, hm2⟩ := Finset.mem_Ioc.mp hm
    have hmlo : (N : ℝ) + 1 ≤ m := by exact_mod_cast Nat.succ_le_of_lt hm1
    have hdiv : (4 : ℝ) * ((N / 4 : ℕ) : ℝ) ≤ N := by
      exact_mod_cast (show 4 * (N / 4) ≤ N by omega)
    have hmhi : (m : ℝ) ≤ (5 / 4 : ℝ) * N := by
      have hh : (m : ℝ) ≤ (N : ℝ) + ((N / 4 : ℕ) : ℝ) := by exact_mod_cast hm2
      linarith
    refine ⟨?_, ?_⟩
    · have hh := pow_le_pow_left₀ (show (0 : ℝ) ≤ N + 1 by positivity) hmlo 2
      dsimp [x]
      nlinarith
    · have hh := pow_le_pow_left₀ (Nat.cast_nonneg m) hmhi 2
      dsimp [x]
      nlinarith [sq_nonneg (N : ℝ)]
  have hTS : T ⊆ S := by
    intro m hm
    have hm3 : (m : ℝ) ^ 2 ≤ 3 * x := by linarith [(hbounds m hm).2]
    have hms : (m : ℝ) ≤ Real.sqrt (3 * x) :=
      (Real.le_sqrt (Nat.cast_nonneg _) (by positivity)).2 hm3
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le
      ((Nat.le_floor_iff (Real.sqrt_nonneg _)).2 hms))
  have huniq (t : ℝ) (ht : x ≤ t) (m n : ℕ) (hm : hit t m) (hn : hit t n) :
      m = n := by
    have hlt (m n : ℕ) (hm : hit t m) (hn : hit t n) (h : m < n) : False := by
      have hNm : (N : ℝ) < m := by
        by_contra! hbad
        exact (not_lt_of_ge (pow_le_pow_left₀ (Nat.cast_nonneg _) hbad 2))
          (ht.trans_lt hm.1)
      have hmn : (m : ℝ) + 1 ≤ n := by exact_mod_cast Nat.succ_le_of_lt h
      have hsq := pow_le_pow_left₀ (show (0 : ℝ) ≤ m + 1 by positivity) hmn 2
      nlinarith [hm.1, hn.2]
    rcases lt_trichotomy m n with h | h | h
    · exact (hlt m n hm hn h).elim
    · exact h
    · exact (hlt n m hn hm h).elim
  have hpt (t : ℝ) (ht : t ∈ Set.Icc x (2 * x)) :
      (∑ m ∈ T, f m t) ≤
        ‖∑ m ∈ S.filter (hit t), (1 : ℂ) * fourier ((m ^ 2 : ℕ) : ℤ) (α : AddCircle (1 : ℝ))‖ ^ 2 := by
    have hsum : (∑ m ∈ T, f m t) = ∑ _ ∈ T.filter (hit t), (1 : ℝ) :=
      (Finset.sum_filter _ _).symm
    rw [hsum]
    by_cases hs : (T.filter (hit t)).Nonempty
    · obtain ⟨m, hm⟩ := hs
      have hm' := Finset.mem_filter.mp hm
      have hfirst : T.filter (hit t) = {m} :=
        Finset.eq_singleton_iff_unique_mem.mpr ⟨hm, fun n hn => huniq t ht.1 n m
          (Finset.mem_filter.mp hn).2 hm'.2⟩
      have hsecond : S.filter (hit t) = {m} :=
        Finset.eq_singleton_iff_unique_mem.mpr ⟨Finset.mem_filter.mpr ⟨hTS hm'.1, hm'.2⟩,
          fun n hn => huniq t ht.1 n m (Finset.mem_filter.mp hn).2 hm'.2⟩
      rw [hfirst, hsecond, Finset.sum_singleton, Finset.sum_singleton, one_mul]
      simp only [fourier_apply, Circle.norm_coe, one_pow, le_refl]
    · rw [Finset.not_nonempty_iff_eq_empty.mp hs, Finset.sum_empty]
      exact sq_nonneg _
  have hi (m : ℕ) : IntervalIntegrable (f m) volume x (2 * x) := by
    have heq : f m = fun t : ℝ => ‖∑ _ ∈ ({m} : Finset ℕ).filter (hit t), (1 : ℂ)‖ ^ 2 := by
      ext t
      by_cases hh : hit t m <;> simp [f, Finset.filter_singleton, hh]
    rw [heq]
    exact short_sum_sq_intervalIntegrable _ _ _ _ _
  have hsint : IntervalIntegrable (fun t => ∑ m ∈ T, f m t) volume x (2 * x) := by
    have hi' := IntervalIntegrable.sum T (fun m _ => hi m)
    convert hi' using 1
    ext t
    rw [Finset.sum_apply]
  have hind (m : ℕ) (hm : m ∈ T) : (∫ t in x..2*x, f m t) = (N : ℝ) := by
    obtain ⟨hl, hu⟩ := hbounds m hm
    have he := Task674.short_pair_integral ((m : ℝ) ^ 2) ((m : ℝ) ^ 2) (N : ℝ) x (2 * x) 1 hab
    simpa [f, hit, min_eq_right hu, max_eq_right hl, sub_sub_cancel_left, max_eq_right hN0] using he
  have hcard : T.card = N / 4 := by rw [Nat.card_Ioc]; omega
  have hcast : (N : ℝ) ≤ 8 * ((N / 4 : ℕ) : ℝ) := by
    exact_mod_cast (show N ≤ 8 * (N / 4) by omega)
  change (N : ℝ) ^ 2 / 8 ≤ quadraticEnergy S (N : ℝ) α x (2 * x) (fun _ => 1)
  unfold quadraticEnergy
  calc
    _ ≤ (N : ℝ) * ((N / 4 : ℕ) : ℝ) := by nlinarith [mul_le_mul_of_nonneg_left hcast hN0]
    _ = ∑ m ∈ T, (N : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, hcard]; ring
    _ = ∫ t in x..2*x, ∑ m ∈ T, f m t := by
      rw [intervalIntegral.integral_finsetSum (fun m _ => hi m)]
      exact Finset.sum_congr rfl (fun m hm => (hind m hm).symm)
    _ ≤ _ := intervalIntegral.integral_mono_on hab hsint
      (short_sum_sq_intervalIntegrable _ _ _ _ _) hpt

/-- P0088 page 10 Lemma 3.1. The literal range with H equal to sqrt x
fails for a sequence supported at one. Take x equal to a large square
and choose q immediately above the logarithmic cutoff. -/
theorem cofactor_typeI_printed_false (A c : ℝ) (hA : 0 < A) (hc : 0 < c) :
    ¬ (type_of% (Prep1122KLLemma31Cases.lemma31 A c hA hc)) := by
  rintro ⟨B, hB, hbound⟩
  obtain ⟨C, x0, hC, _, hbound⟩ := hbound B le_rfl
  have he1 := (isLittleO_log_rpow_rpow_atTop (2 * B)
    (show (0 : ℝ) < 1 / 2 by norm_num)).bound (show (0 : ℝ) < 1 / 2 by norm_num)
  have he2 := (isLittleO_log_rpow_rpow_atTop B
    (show (0 : ℝ) < 1 / 4 by norm_num)).bound (show (0 : ℝ) < 1 by norm_num)
  have he3 := ((tendsto_rpow_atTop hA).comp Real.tendsto_log_atTop).eventually_ge_atTop (8 * C + 1)
  have he4 := Real.tendsto_log_atTop.eventually_ge_atTop 1
  obtain ⟨T, hT⟩ := eventually_atTop.1 (he1.and (he2.and (he3.and he4)))
  obtain ⟨N, hNbig⟩ := exists_nat_ge (max 8 (max T x0))
  let x := (N : ℝ) ^ 2
  have hN8 : (8 : ℝ) ≤ N := (le_max_left _ _).trans hNbig
  have hN : 8 ≤ N := by exact_mod_cast hN8
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg _
  have hNx : (N : ℝ) ≤ x := by dsimp [x]; nlinarith [mul_nonneg hN0 (sub_nonneg.mpr (by linarith : (1 : ℝ) ≤ N))]
  have hmax : max T x0 ≤ x := ((le_max_right _ _).trans hNbig).trans hNx
  have hx0 : 0 ≤ x := sq_nonneg _
  obtain ⟨h1, h2, h3, h4⟩ := hT x ((le_max_left _ _).trans hmax)
  have hL0 : 0 ≤ Real.log x := by linarith
  have hLp : 0 < Real.log x ^ B := Real.rpow_pos_of_pos (by linarith) _
  have hL1 : 1 ≤ Real.log x ^ B := Real.one_le_rpow h4 hB.le
  have hsqrt : Real.sqrt x = N := Real.sqrt_sq hN0
  have hroom : 2 * (Real.log x ^ B) ^ 2 ≤ N := by
    rw [Real.norm_of_nonneg (Real.rpow_nonneg hL0 _), Real.norm_of_nonneg (Real.rpow_nonneg hx0 _),
      ← Real.sqrt_eq_rpow, hsqrt, show 2 * B = B + B by ring,
      Real.rpow_add (by linarith : 0 < Real.log x)] at h1
    nlinarith
  have hR : (1 : ℝ) ≤ x ^ (1 / 4 : ℝ) / Real.log x ^ B := by
    rw [le_div_iff₀ hLp, one_mul]
    simpa only [Real.norm_of_nonneg hLp.le, Real.norm_of_nonneg (Real.rpow_nonneg hx0 _), one_mul] using h2
  let q := ⌊Real.log x ^ B⌋₊ + 1
  have hqlo : Real.log x ^ B ≤ (q : ℝ) := by
    simpa only [q, Nat.cast_add, Nat.cast_one] using (Nat.lt_floor_add_one (Real.log x ^ B)).le
  have hqhi : (q : ℝ) ≤ (N : ℝ) / Real.log x ^ B := by
    apply (le_div_iff₀ hLp).2
    have hq2 : (q : ℝ) ≤ 2 * Real.log x ^ B := by
      dsimp [q]
      push_cast
      linarith [Nat.floor_le hLp.le]
    nlinarith [mul_le_mul_of_nonneg_right hq2 hLp.le]
  have hqpos : 0 < (q : ℝ) := hLp.trans_le hqlo
  let α := (1 : ℝ) / q
  let am (m : ℕ) : ℂ := if m = 1 then 1 else 0
  have ham (m : ℕ) (_ : m ≠ 0) : ‖am m‖ ≤ (m.divisors.card : ℝ) ^ c := by
    by_cases hm : m = 1
    · subst m
      simp [am]
    · simpa [am, hm] using Real.rpow_nonneg (Nat.cast_nonneg m.divisors.card) c
  specialize hbound x (N : ℝ) ((le_max_right _ _).trans hmax) hsqrt.le hNx α q 1
    (isCoprime_one_left) hqlo hqhi (by simpa [α] using (by positivity : 0 < 1 / (q : ℝ) ^ 2))
    am ham 1 le_rfl hR
  have hsingle : (Finset.range (⌊2 * (1 : ℝ)⌋₊ + 1)).filter
      (fun m : ℕ => (1 : ℝ) ≤ (m : ℝ) ∧ (m : ℝ) < 2 * (1 : ℝ)) = {1} := by
    ext m
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton, mul_one]
    norm_num
    omega
  simp only [hsingle, Finset.sum_singleton, one_mul, am] at hbound
  have hlower := cofactor_typeI_boundary_energy N hN α
  change x / 8 ≤ _ at hlower
  unfold quadraticEnergy at hlower
  have hupper : C * x / Real.log x ^ A < x / 8 := by
    have h3' : 8 * C + 1 ≤ Real.log x ^ A := h3
    have hx : 0 < x := by dsimp [x]; positivity
    apply (div_lt_iff₀ (Real.rpow_pos_of_pos (by linarith) _)).2
    nlinarith [mul_pos hx (show 0 < Real.log x ^ A - 8 * C by linarith)]
  exact (not_lt_of_ge (hlower.trans hbound)) hupper

end LeanLab.KumchevLiu2007.BlockSplit628
