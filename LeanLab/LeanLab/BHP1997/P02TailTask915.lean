/-
P0069 page 27 display 4.14 and page 32 display 4.24.
A prime ninth power gives a nonzero coefficient in the initial Buchstab tail.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.BHP1997.SPLIT_P02_buchstab

namespace LeanLab.BHP1997.P02Buchstab.Task915

open Classical Filter
open Decomp312c DecompC165b MinorantDefs1208
open LeanLab.BHP1997.Task308
open scoped BigOperators

/-- P0069 pages 27 and 32. The first Buchstab tail takes a nonzero value in
arbitrarily large reference windows. At a sufficiently large prime ninth power its coefficient
is minus one. The scale equals the index. This rules out the empty retained
list for the lab tail. -/
theorem exists_nonzero_c1Tail_on_reference (X : ℝ) :
    ∃ (x : ℝ) (k : ℕ), X ≤ x ∧
      k ∈ Finset.Ioc ⌊x - referenceWidth x⌋₊ ⌊x⌋₊ ∧ c1Tail x k = -1 := by
  obtain ⟨X₀, houter⟩ := eventually_atTop.mp
    (eventually_outer_cut_exponent_lt (show (0 : ℝ) < 1 / 9 by norm_num))
  obtain ⟨p, hpX, hp⟩ := Nat.exists_infinite_primes ⌈max X X₀⌉₊
  let k : ℕ := p ^ 9
  let x : ℝ := k
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  have hp0 : (0 : ℝ) < p := zero_lt_one.trans hp1
  have hp2 := hp.two_le
  have hpk : p ≤ k := le_self_pow (by omega) (by decide)
  have hpx : (p : ℝ) ≤ x := by
    change (p : ℝ) ≤ (k : ℝ)
    exact_mod_cast hpk
  have hx0 : 0 < x := hp0.trans_le hpx
  have hxX : max X X₀ ≤ x := (Nat.le_ceil _).trans
    ((show (⌈max X X₀⌉₊ : ℝ) ≤ (p : ℝ) by exact_mod_cast hpX).trans hpx)
  have hlogx : Real.log x = 9 * Real.log (p : ℝ) := by
    simp [x, k, Real.log_pow]
  have houter_le : ⌈Real.exp (Real.log x ^ (9 / 10 : ℝ))⌉₊ ≤ p := by
    by_contra! hlt
    have he := houter x ((le_max_right _ _).trans hxX) p hp.pos hlt
    rw [hlogx, show Real.log (p : ℝ) / (9 * Real.log (p : ℝ)) = 1 / 9 by
      field_simp [(Real.log_pos hp1).ne']] at he
    exact (lt_irrefl _) he
  have hpow : x ^ (11 / 90 : ℝ) = (p : ℝ) ^ (11 / 10 : ℝ) := by
    dsimp [x, k]
    rw [Nat.cast_pow, ← Real.rpow_natCast (p : ℝ) 9, ← Real.rpow_mul hp0.le]
    norm_num
  have hlow : p < lowCut x := by
    unfold lowCut
    apply Nat.lt_ceil.mpr
    rw [hpow]
    calc
      (p : ℝ) = (p : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ < _ := Real.rpow_lt_rpow_of_exponent_lt hp1 (by norm_num)
  have hk1 : k ≠ 1 := by omega
  have hmin : k.minFac = p := hp.pow_minFac (by decide)
  have hlow_zero : roughIndicator k (lowCut x) = 0 := by
    simp [roughIndicator, hk1, hmin, not_le_of_gt hlow]
  have houter_one : roughIndicator k ⌈Real.exp (Real.log x ^ (9 / 10 : ℝ))⌉₊ = 1 := by
    simp [roughIndicator, hmin, houter_le]
  have hY : 0 < referenceWidth x := by
    unfold referenceWidth
    positivity
  refine ⟨x, k, (le_max_left _ _).trans hxX, ?_, ?_⟩
  · refine Finset.mem_Ioc.mpr ⟨(Nat.floor_lt' (show k ≠ 0 by omega)).mpr ?_, ?_⟩
    · show x - referenceWidth x < x
      linarith
    · simp [x]
  · have hsplit := rough_buchstab_finite k _ _ (houter_le.trans hlow.le)
    rw [hlow_zero, houter_one] at hsplit
    unfold c1Tail
    linarith only [hsplit]

/-- P0069 page 12, Theorem 4. Take coefficient exponent eight and reduce the
threshold to at most one tenth. CONDITIONAL on Theorem 4. -/
theorem c1_threshold_of_theorem4 (h4 : Thm4.Theorem4Paper) :
    ∃ η : ℝ, 0 < η ∧ η ≤ 1 / 10 ∧
      ∀ ε : ℝ, 0 < ε → ε < η → Thm4.Theorem4 ε 8 := by
  obtain ⟨η, hη, hbound⟩ := h4 8
  refine ⟨min η (1 / 10), lt_min hη (by norm_num), min_le_right _ _, ?_⟩
  intro ε hε hεη
  exact hbound ε hε (hεη.trans_le (min_le_left _ _))

/-- P0069 page 27 display 4.14 and page 32 display 4.25. The C1 tail is one
signed raw piece. The region records the prime and its cofactor. -/
theorem c1Tail_has_signed_raw_piece :
    ∃ (J : ℕ) (P : Fin J → Piece),
      (∀ i, (P i).j ≤ 6) ∧
      (∀ i, ∀ᶠ x : ℝ in atTop, 1 ≤ (P i).γ x) ∧
      ∀ᶠ x : ℝ in atTop, ∀ k ∈ Finset.Ioc ⌊x - referenceWidth x⌋₊ ⌊x⌋₊,
        c1Tail x k = ∑ i : Fin J, (-1 : ℝ) ^ (P i).j * (P i).raw x k := by
  let P : Piece :=
    { j := 1
      R := fun x n => (n 0).Prime ∧
        ⌈Real.exp (Real.log x ^ (9 / 10 : ℝ))⌉₊ ≤ n 0 ∧ n 0 < lowCut x
      z := fun _ n i => if i = 0 then 2 else (n 0 : ℝ)
      γ := fun _ => 1 }
  refine ⟨1, fun _ => P, fun _ => by change 1 ≤ 6; decide, fun _ => by simp [P], ?_⟩
  filter_upwards with x k hk
  have hk0 : k ≠ 0 := by
    have h := (Finset.mem_Ioc.mp hk).1
    omega
  have hraw :
      P.raw x k =
        ∑ p ∈ (lowCut x).primesBelow.filter
          (fun p => ⌈Real.exp (Real.log x ^ (9 / 10 : ℝ))⌉₊ ≤ p ∧ p ∣ k),
          roughIndicator (k / p) p := by
    unfold Piece.raw
    dsimp only [P]
    unfold piece
    simp only [Fin.prod_univ_one, show (0 : Fin 1).castSucc = (0 : Fin 2) by decide,
      show Fin.last 1 = (1 : Fin 2) by decide, ite_true,
      show (1 : Fin 2) ≠ 0 by decide, ite_false, Nat.ceil_ofNat, Nat.ceil_natCast]
    refine Finset.sum_bij (fun n _ => n 0) ?_ ?_ ?_ ?_
    · intro n hn
      obtain ⟨hdiv, _, hp, hlo, hhi⟩ := Finset.mem_filter.mp hn
      exact Finset.mem_filter.mpr ⟨Nat.mem_primesBelow.mpr ⟨hhi, hp⟩,
        hlo, (Nat.mem_divisors.mp (Fintype.mem_piFinset.mp hdiv 0)).1⟩
    · intro n hn m hm he
      have second (a : Fin 2 → ℕ)
          (ha : (∏ i, a i) = k)
          (hp : (a 0).Prime) : k / a 0 = a 1 := by
        rw [Fin.prod_univ_two] at ha
        rw [← ha, Nat.mul_div_cancel_left _ hp.pos]
      have hn' := (Finset.mem_filter.mp hn).2
      have hm' := (Finset.mem_filter.mp hm).2
      have he' : n 1 = m 1 := by
        rw [← second n hn'.1 hn'.2.1, ← second m hm'.1 hm'.2.1, he]
      funext i
      fin_cases i
      · exact he
      · exact he'
    · intro p hp
      obtain ⟨hprime, hlo, hdvd⟩ := Finset.mem_filter.mp hp
      obtain ⟨hhi, hprime⟩ := Nat.mem_primesBelow.mp hprime
      refine ⟨![p, k / p], Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr ?_, ?_⟩, rfl⟩
      · intro i
        fin_cases i
        · exact Nat.mem_divisors.mpr ⟨hdvd, hk0⟩
        · exact Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd hdvd, hk0⟩
      · exact ⟨(Fin.prod_univ_two (![p, k / p] : Fin 2 → ℕ)).trans
          (Nat.mul_div_cancel' hdvd), hprime, hlo, hhi⟩
    · intro n hn
      obtain ⟨_, hprod, hp, _, _⟩ := Finset.mem_filter.mp hn
      rw [Fin.prod_univ_two] at hprod
      have hquot : k / n 0 = n 1 := by
        rw [← hprod, Nat.mul_div_cancel_left _ hp.pos]
      have hone : siftedWeight (n 0) 2 = 1 :=
        P02PrimeDensity.t131_siftedWeight_prime hp hp.two_le
      rw [hone, one_mul, hquot]
      rfl
  simp only [Fin.sum_univ_one, show P.j = 1 by rfl, pow_one, neg_mul, one_mul]
  rw [c1Tail, hraw]

/-- P0069 pages 24, 27 and 32. In the lab periodic estimate, counting all
prime and truncation divisor pairs before using cancellation gives a power
above the square root of x for small epsilon. This compares upper bound
expressions. The actual height integral has its own estimate to prove. -/
theorem c1_full_range_periodic_error_power {x ε : ℝ} (hx : 1 < x)
    (hε : ε < 4 / 225) :
    x ^ (1 / 2 : ℝ) < x ^ (11 / 90 + ε / 12) * x ^ (0.4 - 4 * ε / 3) := by
  rw [← Real.rpow_add (zero_lt_one.trans hx)]
  apply Real.rpow_lt_rpow_of_exponent_lt hx
  linarith

end LeanLab.BHP1997.P02Buchstab.Task915
