/-
P0069, Baker Harman Pintz 1997, page 42. ROUTE BURST S3 burst-20261208, KEEP GOING after S3-01.

Proof of the statement of the EASY LEAF `T131C5SixPrime1208.leaf_c5_sum_eq_sixPrime_on_I1`,
on branch claude/BHP1997-S3-01-sixprime: on I1 for large x, a discarded C5 sum of display 4.25
with the cutoffs of Lemma 28, over a region inside the page 42 region, is minus the count of
ordered six prime tuples. This is the page 42 sentence that in such a C5 the last variable n6
lies below x to the power 0.18, hence below n5 squared, so psi of n6 and n5 makes n6 prime.
The file imports neither the split files nor the divisor file, so that it can merge on its
own; `c5_term_facts` and `eventually_left_end_I1` are verbatim transplants.

AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.BHP1997.Decomp312a
import LeanLab.BHP1997.MinorantDefs1208

namespace LeanLab.BHP1997.T131C5SixPrimeEq1208
open Classical Complex DecompC165b Decomp312a Decomp312c Decomp132
open LeanLab.BHP1997.Task308 LeanLab.BHP1997.MinorantDefs1208
open scoped BigOperators
open Filter

set_option quotPrecheck false

/-- P0069 page 42, the region of the displayed integral, as in T131DiscardedSplit1208. -/
local notation "Region42" => {α : Fin 5 → ℝ | α 0 ≤ α 1 ∧ α 1 ≤ α 2 ∧ α 2 ≤ α 3 ∧
  α 3 ≤ α 4 ∧ α 4 ≤ 1 - ∑ i, α i ∧ 1 - ∑ i, α i < 0.18 ∧
  0.46 ≤ α 0 + α 1 + α 2 ∧ α 0 + α 1 + α 2 ≤ 0.5}

/-- P0069 pages 41 and 42, the cutoffs of Lemma 28, as in T131DiscardedSplit1208. -/
local notation "c5Cut" => (fun (n : Fin 6 → ℕ) (i : Fin 6) =>
  if i = Fin.last 5 then ((n 4 : ℕ) : ℝ) else ((n i : ℕ) : ℝ))

/-- P0069 page 42, the six prime count, as in T131C5SixPrime1208. -/
local notation "sixPrime" D => (fun (x : ℝ) (k : ℕ) =>
  ∑ n ∈ (Fintype.piFinset fun _ : Fin 6 => k.divisors).filter
      (fun n => ∏ i, n i = k ∧
        D (fun i : Fin 5 => Real.log (n i.castSucc : ℝ) / Real.log x) ∧
        (∀ i, (n i).Prime) ∧ n 4 ≤ n 5),
    (1 : ℝ))

/-- For large `x` the left end of I1 is at least 3x/4. PROVED, verbatim transplant of
`Decomp312bFeed1122.t131_eventually_left_end_I1`. -/
theorem eventually_left_end_I1 :
    ∀ᶠ x : ℝ in atTop, 3 / 4 * x ≤ x - referenceWidth x := by
  filter_upwards [eventually_ge_atTop (Real.exp 1)] with x hx
  have hx0 : 0 < x := lt_of_lt_of_le (Real.exp_pos 1) hx
  have hL : 1 ≤ Real.log x := by
    rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) hx
  have hL3 : 1 ≤ Real.log x ^ (1 / 3 : ℝ) := Real.one_le_rpow hL (by norm_num)
  have he : Real.exp (-3 * Real.log x ^ (1 / 3 : ℝ)) ≤ Real.exp (-3) :=
    Real.exp_le_exp.mpr (by linarith)
  have h3 : (4 : ℝ) ≤ Real.exp 3 := by
    have := Real.add_one_le_exp (3 : ℝ); linarith
  have hm3 : Real.exp (-3) ≤ 1 / 4 := by
    rw [Real.exp_neg]
    rw [inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num) h3
  have hw : referenceWidth x ≤ x * (1 / 4) := by
    unfold referenceWidth
    exact mul_le_mul_of_nonneg_left (he.trans hm3) hx0.le
  linarith

/-- A term with nonzero psi product has n1 to n5 prime and ordered. PROVED, verbatim
transplant of `T131C5DivisorBound1208.c5_term_facts`. -/
theorem c5_term_facts (D : (Fin 5 → ℝ) → Prop) (hD : ∀ α, D α → α ∈ Region42) (x : ℝ)
    (k : ℕ) (hk : k ≠ 0) (n : Fin 6 → ℕ) (hn : ∀ i, n i ∈ k.divisors)
    (hR : D (fun i : Fin 5 => Real.log (n i.castSucc : ℝ) / Real.log x))
    (hne : ∏ i, roughIndicator (n i) ⌈c5Cut n i⌉₊ ≠ 0) :
    (∀ j : Fin 5, (n j.castSucc).Prime) ∧ Monotone (fun j : Fin 5 => n j.castSucc) := by
  have hreg := hD _ hR
  simp only [Set.mem_ofPred_eq, Fin.sum_univ_five] at hreg
  obtain ⟨h01, h12, h23, h34, h4s, hs, hlo, hhi⟩ := hreg
  set a : Fin 5 → ℝ := fun i => Real.log (n i.castSucc : ℝ) / Real.log x with ha
  have p0 : 0 < a 0 := by simp only [ha]; linarith
  have hpos : ∀ j : Fin 5, 0 < a j := by
    intro j
    match j with
    | 0 => exact p0
    | 1 => exact lt_of_lt_of_le p0 h01
    | 2 => exact lt_of_lt_of_le p0 (h01.trans h12)
    | 3 => exact lt_of_lt_of_le p0 (h01.trans (h12.trans h23))
    | 4 => exact lt_of_lt_of_le p0 (h01.trans (h12.trans (h23.trans h34)))
  have hn1 : ∀ i, 1 ≤ n i := fun i => Nat.pos_of_mem_divisors (hn i)
  have hlogn : ∀ i, 0 ≤ Real.log (n i : ℝ) := fun i =>
    Real.log_nonneg (by exact_mod_cast hn1 i)
  have hlogx : 0 < Real.log x := by
    by_contra hle
    push_neg at hle
    have h0 := hpos 0
    have : a 0 ≤ 0 := by
      simp only [ha]
      exact div_nonpos_of_nonneg_of_nonpos (hlogn _) hle
    linarith
  have hge2 : ∀ j : Fin 5, 2 ≤ n j.castSucc := by
    intro j
    by_contra hlt
    have h1 : n j.castSucc = 1 := by have := hn1 j.castSucc; omega
    have := hpos j
    simp only [ha, h1, Nat.cast_one, Real.log_one, zero_div] at this
    exact lt_irrefl 0 this
  have hprod := Finset.prod_ne_zero_iff.mp hne
  refine ⟨fun j => ?_, ?_⟩
  · have hj := hprod j.castSucc (Finset.mem_univ _)
    have hcut : (if j.castSucc = Fin.last 5 then ((n 4 : ℕ) : ℝ)
        else ((n j.castSucc : ℕ) : ℝ)) = ((n j.castSucc : ℕ) : ℝ) :=
      if_neg (Fin.castSucc_ne_last j)
    simp only [hcut, Nat.ceil_natCast] at hj
    unfold roughIndicator at hj
    have hor : n j.castSucc = 1 ∨ n j.castSucc ≤ (n j.castSucc).minFac := by
      by_contra hc
      exact hj (if_neg hc)
    have h2 := hge2 j
    rcases hor with h | h
    · omega
    · rw [Nat.prime_def_minFac]
      exact ⟨h2, le_antisymm (Nat.minFac_le (by omega)) h⟩
  · rw [Fin.monotone_iff_le_succ]
    intro i
    have hle : a i.castSucc ≤ a i.succ := by
      match i with
      | 0 => exact h01
      | 1 => exact h12
      | 2 => exact h23
      | 3 => exact h34
    simp only [ha] at hle
    have hl := (div_le_div_iff_of_pos_right hlogx).mp hle
    have hp0 : (0 : ℝ) < (n (Fin.castSucc i.castSucc) : ℝ) := by
      exact_mod_cast hn1 _
    have := (Real.log_le_log_iff hp0 (by exact_mod_cast hn1 _)).mp hl
    exact_mod_cast this

/-- P0069 page 42, the last variable of a nonzero term is prime and at least n5, for k in I1
and log x at least 3: n6 is at least 2 and below n5 squared. PROVED. -/
theorem c5_last_prime (D : (Fin 5 → ℝ) → Prop) (hD : ∀ α, D α → α ∈ Region42) (x : ℝ)
    (hx0 : 0 < x) (hL3 : 3 ≤ Real.log x) (k : ℕ) (hkx : (k : ℝ) ≤ x) (hk34 : 3 / 4 * x ≤ (k : ℝ))
    (n : Fin 6 → ℕ) (hn : ∀ i, n i ∈ k.divisors) (hprod : ∏ i, n i = k)
    (hR : D (fun i : Fin 5 => Real.log (n i.castSucc : ℝ) / Real.log x))
    (hlast : n 5 = 1 ∨ n 4 ≤ (n 5).minFac) :
    (n 5).Prime ∧ n 4 ≤ n 5 := by
  have hreg := hD _ hR
  simp only [Set.mem_ofPred_eq, Fin.sum_univ_five] at hreg
  obtain ⟨h01, h12, h23, h34, h4s, hs, hlo, _⟩ := hreg
  set L := Real.log x with hLdef
  have hLpos : 0 < L := by linarith
  have hkpos : (0 : ℝ) < k := by linarith
  have hk0 : k ≠ 0 := by
    intro h; rw [h] at hkpos; simp at hkpos
  have hn1 : ∀ i, 1 ≤ n i := fun i => Nat.pos_of_mem_divisors (hn i)
  have hnpos : ∀ i, (0 : ℝ) < (n i : ℝ) := fun i => by exact_mod_cast hn1 i
  set l : Fin 6 → ℝ := fun i => Real.log (n i : ℝ) with hl
  have hsplit : ∀ j : Fin 5, Real.log (n j.castSucc : ℝ) / L * L = l j.castSucc := by
    intro j; simp only [hl]; field_simp
  have hlogk : Real.log (k : ℝ) = ∑ i, l i := by
    have hc : ((k : ℕ) : ℝ) = ∏ i, ((n i : ℕ) : ℝ) := by rw [← hprod]; push_cast; rfl
    rw [hc, Real.log_prod (fun i _ => (hnpos i).ne')]
  rw [Fin.sum_univ_six] at hlogk
  have e0 := hsplit 0
  have e1 := hsplit 1
  have e2 := hsplit 2
  have e3 := hsplit 3
  have e4 := hsplit 4
  -- the exponents of n1 to n5 times log x
  set a0 := Real.log (n (Fin.castSucc 0) : ℝ) / L
  set a1 := Real.log (n (Fin.castSucc 1) : ℝ) / L
  set a2 := Real.log (n (Fin.castSucc 2) : ℝ) / L
  set a3 := Real.log (n (Fin.castSucc 3) : ℝ) / L
  set a4 := Real.log (n (Fin.castSucc 4) : ℝ) / L
  have hsL : (1 - (a0 + a1 + a2 + a3 + a4)) * L < 0.18 * L :=
    mul_lt_mul_of_pos_right hs hLpos
  have h4L : (a4 - (1 - (a0 + a1 + a2 + a3 + a4))) * L ≤ 0 * L :=
    mul_le_mul_of_nonneg_right (by linarith) hLpos.le
  have hloL : (0.46 - (a0 + a1 + a2)) * L ≤ 0 * L :=
    mul_le_mul_of_nonneg_right (by linarith) hLpos.le
  have h24L : (a2 - a4) * L ≤ 0 * L :=
    mul_le_mul_of_nonneg_right (by linarith) hLpos.le
  have h12L : (a1 - a2) * L ≤ 0 * L :=
    mul_le_mul_of_nonneg_right (by linarith) hLpos.le
  have h01L : (a0 - a2) * L ≤ 0 * L :=
    mul_le_mul_of_nonneg_right (by linarith) hLpos.le
  have hc0 : (Fin.castSucc (0 : Fin 5) : Fin 6) = 0 := rfl
  have hc1 : (Fin.castSucc (1 : Fin 5) : Fin 6) = 1 := rfl
  have hc2 : (Fin.castSucc (2 : Fin 5) : Fin 6) = 2 := rfl
  have hc3 : (Fin.castSucc (3 : Fin 5) : Fin 6) = 3 := rfl
  have hc4 : (Fin.castSucc (4 : Fin 5) : Fin 6) = 4 := rfl
  simp only [hl, hc0, hc1, hc2, hc3, hc4] at e0 e1 e2 e3 e4 hlogk
  -- log k between L - 1/3 and L
  have hkup : Real.log (k : ℝ) ≤ L := Real.log_le_log hkpos hkx
  have hklo : L - 1 / 3 ≤ Real.log (k : ℝ) := by
    have h1 : Real.log (3 / 4 * x) ≤ Real.log (k : ℝ) :=
      Real.log_le_log (by positivity) hk34
    rw [Real.log_mul (by norm_num) hx0.ne'] at h1
    have h2 : Real.log (4 / 3 : ℝ) ≤ 4 / 3 - 1 := Real.log_le_sub_one_of_pos (by norm_num)
    have h3 : Real.log (3 / 4 : ℝ) = -Real.log (4 / 3 : ℝ) := by
      rw [show (3 / 4 : ℝ) = (4 / 3)⁻¹ by norm_num, Real.log_inv]
    linarith
  have hl5lo : 0 < Real.log (n 5 : ℝ) := by
    simp only [sub_mul, add_mul, zero_mul] at hsL h4L hloL h24L h12L h01L
    linarith
  have hl5up : Real.log (n 5 : ℝ) < 2 * Real.log (n 4 : ℝ) := by
    simp only [sub_mul, add_mul, zero_mul] at hsL h4L hloL h24L h12L h01L
    linarith
  have hn5ge2 : 2 ≤ n 5 := by
    by_contra h
    have h1 : n 5 = 1 := by have := hn1 5; omega
    rw [h1] at hl5lo
    simp at hl5lo
  have hsq : n 5 < n 4 ^ 2 := by
    have h := (Real.log_lt_log_iff (hnpos 5) (pow_pos (hnpos 4) 2)).mp
      (by rw [Real.log_pow]; push_cast; linarith)
    exact_mod_cast h
  have hmin : n 4 ≤ (n 5).minFac := by
    rcases hlast with h | h
    · omega
    · exact h
  have hprime : (n 5).Prime := by
    by_contra hnp
    have h1 := Nat.minFac_sq_le_self (by omega) hnp
    have h2 : n 4 ^ 2 ≤ (n 5).minFac ^ 2 := Nat.pow_le_pow_left hmin 2
    omega
  exact ⟨hprime, hmin.trans (Nat.minFac_le (by omega))⟩

/-- P0069 page 42, a prime passes psi at itself. PROVED. -/
theorem roughIndicator_prime_self {p : ℕ} (hp : p.Prime) : roughIndicator p p = 1 := by
  unfold roughIndicator
  rw [if_pos (Or.inr (by rw [hp.minFac_eq]))]

/-- The statement of the EASY LEAF `T131C5SixPrime1208.leaf_c5_sum_eq_sixPrime_on_I1`.
PROVED. -/
theorem c5_sum_eq_sixPrime_on_I1 (D : (Fin 5 → ℝ) → Prop)
    (hD : ∀ α, D α → α ∈ Region42) :
    ∀ᶠ x : ℝ in atTop, ∀ k ∈ Finset.Ioc ⌊x - referenceWidth x⌋₊ ⌊x⌋₊,
      -buchstabSum 5 D c5Cut x k = (sixPrime D) x k := by
  filter_upwards [eventually_left_end_I1, eventually_ge_atTop (Real.exp 3)] with x hI1 hx3
  intro k hk
  have hx0 : 0 < x := lt_of_lt_of_le (Real.exp_pos 3) hx3
  have hL3 : 3 ≤ Real.log x := by
    rw [← Real.log_exp 3]; exact Real.log_le_log (Real.exp_pos 3) hx3
  have hk' := Finset.mem_Ioc.mp hk
  have hkx : (k : ℝ) ≤ x := by
    have := Nat.floor_le hx0.le
    have hk3 : (k : ℝ) ≤ (⌊x⌋₊ : ℝ) := by exact_mod_cast hk'.2
    linarith
  have hk34 : 3 / 4 * x ≤ (k : ℝ) := by
    have h1 : x - referenceWidth x < ((⌊x - referenceWidth x⌋₊ + 1 : ℕ) : ℝ) := by
      push_cast; exact Nat.lt_floor_add_one _
    have h2 : ((⌊x - referenceWidth x⌋₊ + 1 : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk'.1
    linarith
  unfold buchstabSum
  simp only []
  rw [Finset.sum_filter, Finset.sum_filter, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro n hn
  have hdiv := Fintype.mem_piFinset.mp hn
  by_cases hA : ∏ i, n i = k ∧ D (fun i : Fin 5 => Real.log (n i.castSucc : ℝ) / Real.log x)
  swap
  · rw [if_neg hA, if_neg (fun h => hA ⟨h.1, h.2.1⟩)]
    norm_num
  rw [if_pos hA]
  have hprod := hA.1
  have hR := hA.2
  have hk0 : k ≠ 0 := by
    intro h; rw [h] at hk34; push_cast at hk34; linarith
  have hP1 : ((∀ i, (n i).Prime) ∧ n 4 ≤ n 5) →
      ∏ i, roughIndicator (n i) ⌈c5Cut n i⌉₊ = 1 := by
    rintro ⟨hp, h45⟩
    apply Finset.prod_eq_one
    intro i _
    refine Fin.lastCases ?_ (fun j => ?_) i
    · have hcut : (if Fin.last 5 = Fin.last 5 then ((n 4 : ℕ) : ℝ)
          else ((n (Fin.last 5) : ℕ) : ℝ)) = ((n 4 : ℕ) : ℝ) := if_pos rfl
      have hl5 : (Fin.last 5 : Fin 6) = 5 := rfl
      simp only [↓reduceIte, Nat.ceil_natCast, hl5]
      unfold roughIndicator
      rw [if_pos (Or.inr (by rw [(hp 5).minFac_eq]; exact h45))]
    · have hcut : (if j.castSucc = Fin.last 5 then ((n 4 : ℕ) : ℝ)
          else ((n j.castSucc : ℕ) : ℝ)) = ((n j.castSucc : ℕ) : ℝ) :=
        if_neg (Fin.castSucc_ne_last j)
      simp only [hcut, Nat.ceil_natCast]
      exact roughIndicator_prime_self (hp _)
  by_cases hQ : (∀ i, (n i).Prime) ∧ n 4 ≤ n 5
  · rw [if_pos ⟨hprod, hR, hQ⟩, hP1 hQ]
    norm_num
  · rw [if_neg (fun h => hQ h.2.2)]
    by_cases hne : ∏ i, roughIndicator (n i) ⌈c5Cut n i⌉₊ = 0
    · simp only [] at hne
      rw [hne]
      norm_num
    · exfalso
      apply hQ
      obtain ⟨hp5, hmono⟩ := c5_term_facts D hD x k hk0 n hdiv hR hne
      have hl := (Finset.prod_ne_zero_iff.mp hne) (Fin.last 5) (Finset.mem_univ _)
      have hcut : (if Fin.last 5 = Fin.last 5 then ((n 4 : ℕ) : ℝ)
          else ((n (Fin.last 5) : ℕ) : ℝ)) = ((n 4 : ℕ) : ℝ) := if_pos rfl
      have hl5 : (Fin.last 5 : Fin 6) = 5 := rfl
      simp only [↓reduceIte, Nat.ceil_natCast, hl5] at hl
      unfold roughIndicator at hl
      have hlast : n 5 = 1 ∨ n 4 ≤ (n 5).minFac := by
        by_contra hc
        exact hl (if_neg hc)
      obtain ⟨h5p, h45⟩ := c5_last_prime D hD x hx0 hL3 k hkx hk34 n hdiv hprod hR hlast
      refine ⟨fun i => ?_, h45⟩
      refine Fin.lastCases ?_ (fun j => hp5 j) i
      exact h5p

end LeanLab.BHP1997.T131C5SixPrimeEq1208

#print axioms LeanLab.BHP1997.T131C5SixPrimeEq1208.eventually_left_end_I1
#print axioms LeanLab.BHP1997.T131C5SixPrimeEq1208.c5_term_facts
#print axioms LeanLab.BHP1997.T131C5SixPrimeEq1208.c5_last_prime
#print axioms LeanLab.BHP1997.T131C5SixPrimeEq1208.roughIndicator_prime_self
#print axioms LeanLab.BHP1997.T131C5SixPrimeEq1208.c5_sum_eq_sixPrime_on_I1
