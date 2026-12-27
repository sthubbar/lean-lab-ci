/-
FALSE leaf witness for `leaf_c1_tail_region_cutoff_or_band` of
`SPLIT_leaf_c1_tail_supplied`.

The leaf asks that every region of every exact decomposition of the Buchstab
remainder `c1Tail` on I1, of depth at most six and with truncation level at least
one, either has its last cutoff below the outer cutoff together with the
truncation level x to the power ε over twelve, or has the two band savings.
A two region family refutes that. The first region is the depth one region whose
tuples are a prime in the outer range and its cofactor. Its exactly sifted
coefficient is minus `c1Tail` at every positive k. The second region has depth
zero, no region condition, last cutoff x plus one and truncation level one.
Its exactly sifted coefficient vanishes at every positive k below x, since x
plus one is above every such k and the top sieve indicator is zero there, so
the decomposition stays exact on I1. Its divisor band is at least one at every
positive k, since the divisor one of any positive gcd lies between one and
x plus one. Its last cutoff x plus one exceeds the outer cutoff for large x
and its truncation level one is not x to the power ε over twelve, so it has
neither the cutoff property nor the band savings. The band sum over I1 is at
least the number of integers in I1, which grows like the reference width, while
the band saving asks for a saving of every power of log x.

The hypothesis `Thm4.Theorem4 ε 8` of the leaf is a cited input. At ε equal to
9/100 the range 1/2 + ε < θ < 7/12 of Theorem 4 is empty, so that instance of
Theorem 4 holds by vacuity and the refutation needs no cited input. No existing
statement is changed and no sorry is used.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.BHP1997.SPLIT_leaf_c1_tail_supplied

namespace LeanLab.BHP1997.P02Buchstab

open Classical Filter
open Decomp132 Decomp312c DecompC165b MinorantDefs1208 Regions1209
open LeanLab.BHP1997.Task308
open scoped BigOperators

/-- Theorem 4 has an empty range of theta once ε is at least one twelfth, so it
holds for every coefficient exponent at such an ε. PROVED helper. -/
private theorem theorem4_vacuous_q127d {ε B : ℝ} (hε : 1 / 12 ≤ ε) :
    Thm4.Theorem4 ε B := by
  intro c₁ c₂ h₁ h₂ K A hA
  refine ⟨0, ?_⟩
  intro θ α₁ α₂ x X T q S a b e hθ hθ7
  exact absurd (lt_trans hθ hθ7) (by linarith)

/-- A depth one region has one sifted first factor at the cutoff of its first
coordinate and the weight of its second coordinate at the cutoff of the last
coordinate. PROVED helper. -/
private theorem piece_one_q127d (R : ℝ → (Fin (1 + 1) → ℕ) → Prop)
    (z : ℝ → (Fin (1 + 1) → ℕ) → Fin (1 + 1) → ℝ) (w : ℝ → ℕ → ℝ → ℝ) (x : ℝ)
    (k : ℕ) :
    piece 1 R z w x k =
      ∑ n ∈ (Fintype.piFinset fun _ : Fin (1 + 1) => k.divisors).filter
        (fun n => (∏ i, n i) = k ∧ R x n),
        siftedWeight (n 0) ⌈z x n (Fin.castSucc (0 : Fin 1))⌉₊ *
          w x (n (Fin.last (1 : ℕ))) (z x n (Fin.last (1 : ℕ))) := by
  unfold piece
  apply Finset.sum_congr rfl
  intro n _
  rw [Fin.prod_univ_one]
  have h0 : (Fin.castSucc (0 : Fin 1)) = (0 : Fin (1 + 1)) := by decide
  have h1 : (Fin.last (1 : ℕ) : Fin (1 + 1)) = (1 : Fin (1 + 1)) := by decide
  rw [h0, h1]

/-- For a tuple with positive first coordinate the second coordinate is the quotient.
PROVED helper. -/
private theorem coord_one_eq_div_q127d {k n₀ n₁ : ℕ} (hn₀ : n₀ ≠ 0) (h : n₀ * n₁ = k) :
    n₁ = k / n₀ :=
  (Nat.mul_left_cancel_iff (Nat.pos_of_ne_zero hn₀)).mp (by rw [h]; exact (Nat.mul_div_cancel' (h ▸ dvd_mul_right n₀ n₁)).symm)

/-- For an abstract region predicate the tuple sum is the prime sum: the map taking a
tuple to its first coordinate is a bijection from the retained tuples onto the primes of
the outer range dividing k, and at a retained tuple the first factor is one and the second
factor is the rough indicator of the cofactor at the prime. PROVED helper. -/
private theorem tuple_sum_eq_prime_sum_q127d (x : ℝ) {k : ℕ} (hk : k ≠ 0)
    (R : ℝ → (Fin (1 + 1) → ℕ) → Prop)
    (hRsub : ∀ n, R x n → (n 0).Prime ∧
      ⌈Real.exp (Real.log x ^ (9 / 10 : ℝ))⌉₊ ≤ n 0 ∧ n 0 < lowCut x)
    (hRmk : ∀ p : ℕ, p.Prime → ⌈Real.exp (Real.log x ^ (9 / 10 : ℝ))⌉₊ ≤ p → p < lowCut x →
      R x (fun i : Fin (1 + 1) => if i = (0 : Fin (1 + 1)) then p else k / p)) :
    ∑ n ∈ (Fintype.piFinset fun _ : Fin (1 + 1) => k.divisors).filter
        (fun n => (∏ i, n i) = k ∧ R x n),
        siftedWeight (n 0) (n 0) * siftedWeight (n 1) (n 0) =
      ∑ p ∈ (lowCut x).primesBelow.filter
        (fun p => ⌈Real.exp (Real.log x ^ (9 / 10 : ℝ))⌉₊ ≤ p ∧ p ∣ k),
        roughIndicator (k / p) p := by
  have hfirst : ∀ m : ℕ, m.Prime → siftedWeight m m = 1 := by
    intro m hm
    unfold siftedWeight
    rw [ite_eq_left (Or.inr (le_of_eq (Nat.Prime.minFac_eq hm).symm))]
  refine Finset.sum_bij (fun n _ => n 0) ?_ ?_ ?_ ?_
  · intro n hn
    have hnf := Finset.mem_filter.mp hn
    have hR := hRsub n hnf.2.2
    have hprod := hnf.2.1
    rw [Fin.prod_univ_two] at hprod
    have hn0dvd : n 0 ∣ k := by
      rw [← hprod]
      exact dvd_mul_right (n 0) (n 1)
    refine Finset.mem_filter.mpr ⟨?_, hR.2.1, hn0dvd⟩
    exact Nat.mem_primesBelow.mpr ⟨hR.2.2, hR.1⟩
  · intro n hn m hm hnm
    have hn' := Finset.mem_filter.mp hn
    have hm' := Finset.mem_filter.mp hm
    have hprod_n := hn'.2.1
    have hprod_m := hm'.2.1
    rw [Fin.prod_univ_two] at hprod_n hprod_m
    have hn0 : n 0 ≠ 0 := fun h => (hRsub n hn'.2.2).1.ne_zero h
    have hm0 : m 0 ≠ 0 := fun h => (hRsub m hm'.2.2).1.ne_zero h
    have e1 : n 1 = k / n 0 := coord_one_eq_div_q127d hn0 hprod_n
    have e2 : m 1 = k / m 0 := coord_one_eq_div_q127d hm0 hprod_m
    funext i
    have hiv : i.val = 0 ∨ i.val = 1 := by omega
    rcases hiv with h | h
    · rw [show i = (0 : Fin (1 + 1)) from Fin.ext h]
      exact hnm
    · rw [show i = (1 : Fin (1 + 1)) from Fin.ext h, e1, e2, hnm]
  · intro p hp
    have hpf := Finset.mem_filter.mp hp
    have hpp : p ∈ (lowCut x).primesBelow := hpf.1
    have hprime : p.Prime := (Nat.mem_primesBelow.mp hpp).2
    have hlt : p < lowCut x := (Nat.mem_primesBelow.mp hpp).1
    have hdvd : p ∣ k := hpf.2.2
    refine ⟨fun i : Fin (1 + 1) => if i = (0 : Fin (1 + 1)) then p else k / p, ?_, ?_⟩
    · refine Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr ?_, ?_, ?_⟩
      · intro i
        have hiv : i.val = 0 ∨ i.val = 1 := by omega
        rcases hiv with h | h
        · rw [show i = (0 : Fin (1 + 1)) from Fin.ext h]
          exact Nat.mem_divisors.mpr ⟨hdvd, hk⟩
        · rw [show i = (1 : Fin (1 + 1)) from Fin.ext h]
          exact Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd hdvd, hk⟩
      · have hprod : (∏ i : Fin (1 + 1),
            (if i = (0 : Fin (1 + 1)) then p else k / p)) =
            (if (0 : Fin (1 + 1)) = (0 : Fin (1 + 1)) then p else k / p) *
              (if (1 : Fin (1 + 1)) = (0 : Fin (1 + 1)) then p else k / p) :=
          Fin.prod_univ_two _
        rw [hprod]
        rw [ite_eq_left rfl, ite_eq_right (by decide)]
        exact Nat.mul_div_cancel' hdvd
      · exact hRmk p hprime hpf.2.1 hlt
    · exact ite_eq_left rfl
  · intro n hn
    have hnf := Finset.mem_filter.mp hn
    have hR := hRsub n hnf.2.2
    have hprod := hnf.2.1
    rw [Fin.prod_univ_two] at hprod
    have hn0 : n 0 ≠ 0 := fun h => hR.1.ne_zero h
    have e1 : n 1 = k / n 0 := coord_one_eq_div_q127d hn0 hprod
    rw [hfirst _ hR.1, one_mul, e1]
    rfl

/-- The Buchstab remainder is minus the exactly sifted coefficient of the depth one
region whose first coordinate is a prime in the outer range and whose last cutoff
is that prime. The identity holds at every x and every positive k. PROVED helper. -/
private theorem false_c1Tail_eq_neg_raw_q127d (x : ℝ) {k : ℕ} (hk : k ≠ 0) :
    c1Tail x k = (-1 : ℝ) ^ 1 *
      ((⟨1, fun x n => (n 0).Prime ∧
          ⌈Real.exp (Real.log x ^ (9 / 10 : ℝ))⌉₊ ≤ n 0 ∧ n 0 < lowCut x,
        fun _ n _ => (n 0 : ℝ), fun _ => 1⟩ : Piece).raw) x k := by
  have hceil : ∀ m : ℕ, (⌈(m : ℝ)⌉₊ : ℕ) = m := fun m => Nat.ceil_natCast m
  -- the depth one formula for the raw coefficient, with both cutoffs reduced
  simp only [Piece.raw]
  rw [piece_one_q127d]
  have h1 : (Fin.last (1 : ℕ) : Fin (1 + 1)) = (1 : Fin (1 + 1)) := by decide
  simp only [h1, hceil]
  -- the tuple sum is the prime sum of the Buchstab remainder
  rw [tuple_sum_eq_prime_sum_q127d x hk (fun x n => (n 0).Prime ∧
      ⌈Real.exp (Real.log x ^ (9 / 10 : ℝ))⌉₊ ≤ n 0 ∧ n 0 < lowCut x)
    (fun _ h => h) (fun _ hp hle hlt => ⟨hp, hle, hlt⟩)]
  rw [pow_one, neg_one_mul]
  unfold c1Tail
  rfl

/-- For large x the outer cutoff is below x plus one. PROVED helper, repeating
`eventually_outer_cut_le_topCut` of `SPLIT_P02_buchstab`. -/
private theorem eventually_exp_outer_lt_x_q127d :
    ∀ᶠ x : ℝ in atTop, Real.exp (Real.log x ^ (9 / 10 : ℝ)) < x + 1 := by
  filter_upwards [Real.tendsto_log_atTop.eventually_ge_atTop (1024 : ℝ),
    eventually_gt_atTop (1 : ℝ)] with x hL hx1
  have hx0 : 0 < x := lt_trans (show (0 : ℝ) < 1 by norm_num) hx1
  have hL0 : 0 ≤ Real.log x := le_trans (show (0 : ℝ) ≤ 1024 by norm_num) hL
  have h10 : (2 : ℝ) ≤ Real.log x ^ (1 / 10 : ℝ) := by
    have hlog : Real.log 1024 ≤ Real.log (Real.log x) := Real.log_le_log (show (0 : ℝ) < 1024 by norm_num) hL
    have hpow : Real.log 1024 = 10 * Real.log 2 := by
      rw [show (1024 : ℝ) = (2 : ℝ) ^ (10 : ℕ) by norm_num]
      exact Real.log_pow 2 10
    rw [Real.rpow_def_of_pos (Real.log_pos hx1),
      ← Real.exp_log (show (0 : ℝ) < 2 by norm_num)]
    apply Real.exp_le_exp.mpr
    rw [hpow] at hlog
    have hmul : 10 * Real.log 2 * (1 / 10 : ℝ) ≤ Real.log (Real.log x) * (1 / 10 : ℝ) :=
      mul_le_mul_of_nonneg_right hlog (show (0 : ℝ) ≤ 1 / 10 by norm_num)
    calc Real.log 2 = 10 * Real.log 2 * (1 / 10 : ℝ) := by ring
      _ ≤ Real.log (Real.log x) * (1 / 10 : ℝ) := hmul
  have h9 : 0 ≤ Real.log x ^ (9 / 10 : ℝ) := Real.rpow_nonneg hL0 _
  have hsplit : Real.log x = Real.log x ^ (9 / 10 : ℝ) * Real.log x ^ (1 / 10 : ℝ) := by
    rw [← Real.rpow_add (by linarith)]
    norm_num
  have hhalf : Real.log x ^ (9 / 10 : ℝ) ≤ Real.log x / 2 := by
    have hm := mul_le_mul_of_nonneg_left h10 h9
    rw [← hsplit] at hm
    linarith
  have hexp : Real.exp (Real.log x ^ (9 / 10 : ℝ)) ≤ Real.sqrt x := calc
    _ ≤ Real.exp (Real.log x / 2) := Real.exp_le_exp.mpr hhalf
    _ = Real.sqrt x := by rw [Real.exp_half, Real.exp_log hx0]
  have hs : Real.sqrt x ≤ x + 1 / 2 :=
    (Real.sqrt_le_left (by linarith)).mpr (by nlinarith [sq_nonneg x])
  linarith

/-- The reference width is at least four for all large x. PROVED helper from
`referenceWidth_eventually_ge_power`. -/
private theorem eventually_referenceWidth_ge_four_q127d :
    ∀ᶠ x : ℝ in atTop, 4 ≤ referenceWidth x := by
  filter_upwards [Decomp528f.referenceWidth_eventually_ge_power
      (show ((1 : ℝ) / 2) < 1 by norm_num), eventually_ge_atTop (16 : ℝ)] with x hw h16
  have h4 : (4 : ℝ) ≤ x ^ ((1 : ℝ) / 2) := by
    rw [← Real.sqrt_eq_rpow]
    exact (Real.le_sqrt (by norm_num) (by linarith)).mpr (by
      rw [show (4 : ℝ) ^ 2 = 16 by norm_num]
      exact h16)
  exact le_trans h4 hw

/-- The divisor band of the depth zero region with last cutoff x plus one and
truncation level one is at least one at every positive k. PROVED helper. -/
private theorem zero_region_band_ge_one_q127d {x : ℝ} (hx : 0 < x) {k : ℕ} (hk : k ≠ 0) :
    (1 : ℝ) ≤ ((⟨0, fun _ _ => True, fun x _ _ => x + 1, fun _ => 1⟩ : Piece).band) x k := by
  have hband : ((⟨0, fun _ _ => True, fun x _ _ => x + 1, fun _ => 1⟩ : Piece).band) x k = Decomp528a.roughBand k (x + 1) 1 := by
    unfold Piece.band
    exact piece_depth_zero _ (fun _ _ => trivial) (fun x => x + 1) _ x hk
  rw [hband]
  have hg : Nat.gcd k (Thm2.primorialBelow (x + 1)) ≠ 0 :=
    fun h => hk (Nat.gcd_eq_zero_iff.mp h).1
  have hmem : 1 ∈ (Nat.gcd k (Thm2.primorialBelow (x + 1))).divisors.filter
      (fun d : ℕ => (1 : ℝ) ≤ (d : ℝ) ∧ (d : ℝ) < 1 * (x + 1)) := by
    rw [Finset.mem_filter]
    refine ⟨Nat.one_mem_divisors.mpr hg, ?_, ?_⟩
    · exact_mod_cast (le_rfl : (1 : ℕ) ≤ 1)
    · norm_num
      linarith
  have hcard : 1 ≤ ((Nat.gcd k (Thm2.primorialBelow (x + 1))).divisors.filter
      (fun d : ℕ => (1 : ℝ) ≤ (d : ℝ) ∧ (d : ℝ) < 1 * (x + 1))).card :=
    Finset.one_le_card.mpr ⟨1, hmem⟩
  unfold Decomp528a.roughBand
  exact_mod_cast hcard

/-- The exactly sifted coefficient of the depth zero region with last cutoff x plus
one vanishes at every positive k below x. PROVED helper. -/
private theorem zero_region_raw_eq_zero_q127d {x : ℝ} {k : ℕ} (hk : k ≠ 0) (hk1 : k ≠ 1)
    (hle : (k : ℝ) ≤ x) : ((⟨0, fun _ _ => True, fun x _ _ => x + 1, fun _ => 1⟩ : Piece).raw) x k = 0 := by
  have hcut : k < ⌈x + 1⌉₊ := by
    rw [Nat.lt_ceil]
    linarith
  have hband : ((⟨0, fun _ _ => True, fun x _ _ => x + 1, fun _ => 1⟩ : Piece).raw) x k =
      siftedWeight k ⌈x + 1⌉₊ := by
    unfold Piece.raw
    exact piece_depth_zero _ (fun _ _ => trivial) (fun x => x + 1) _ x hk
  rw [hband]
  unfold siftedWeight
  apply ite_eq_right
  intro h
  have h' : ⌈x + 1⌉₊ ≤ k.minFac := h.resolve_left hk1
  have hmin : k.minFac ≤ k := Nat.minFac_le (Nat.pos_of_ne_zero hk)
  exact absurd (lt_of_le_of_lt hmin hcut) (not_lt.mpr h')

/-- For x at least one the reference interval I1 has at least as many integers as
the floor of the reference width. PROVED helper. -/
private theorem Ioc_card_ge_floor_width_q127d {x : ℝ} (hx : 1 ≤ x) :
    (⌊referenceWidth x⌋₊ : ℕ) ≤ (Finset.Ioc ⌊x - referenceWidth x⌋₊ ⌊x⌋₊).card := by
  have hw0 : 0 ≤ referenceWidth x := (referenceWidth_pos (by linarith)).le
  have hw : referenceWidth x ≤ x := referenceWidth_le_x hx
  have hsub : ⌊x - referenceWidth x⌋₊ + ⌊referenceWidth x⌋₊ ≤ ⌊x⌋₊ := by
    apply Nat.le_floor
    have h1 : ((⌊x - referenceWidth x⌋₊ : ℕ) : ℝ) ≤ x - referenceWidth x :=
      Nat.floor_le (by linarith)
    have h2 : ((⌊referenceWidth x⌋₊ : ℕ) : ℝ) ≤ referenceWidth x := Nat.floor_le hw0
    push_cast
    linarith
  have hcc : Finset.Icc (⌊x - referenceWidth x⌋₊ + 1) (⌊x - referenceWidth x⌋₊ + ⌊referenceWidth x⌋₊) ⊆
      Finset.Ioc ⌊x - referenceWidth x⌋₊ ⌊x⌋₊ := by
    intro m hm
    have hm' := Finset.mem_Icc.mp hm
    exact Finset.mem_Ioc.mpr ⟨by omega, by omega⟩
  have hcard : (Finset.Icc (⌊x - referenceWidth x⌋₊ + 1)
      (⌊x - referenceWidth x⌋₊ + ⌊referenceWidth x⌋₊)).card = ⌊referenceWidth x⌋₊ := by
    rw [Nat.card_Icc]
    omega
  exact le_trans (le_of_eq hcard.symm) (Finset.card_le_card hcc)

/-- FALSE, as written in Lean: `leaf_c1_tail_region_cutoff_or_band` fails under its
own hypotheses, by the two region family described in the file header. The
instance of Theorem 4 used is the vacuous one at ε equal to 9/100. -/
theorem not_leaf_c1_tail_region_cutoff_or_band :
    ¬ (type_of% @leaf_c1_tail_region_cutoff_or_band) := by
  intro h
  have h4vac : Thm4.Theorem4 (9 / 100 : ℝ) 8 := theorem4_vacuous_q127d (by norm_num)
  obtain ⟨P, hP0, hP1⟩ : ∃ P : Fin 2 → Piece, P 0 = ⟨1, fun x n => (n 0).Prime ∧
      ⌈Real.exp (Real.log x ^ (9 / 10 : ℝ))⌉₊ ≤ n 0 ∧ n 0 < lowCut x,
    fun _ n _ => (n 0 : ℝ), fun _ => 1⟩ ∧ P 1 = ⟨0, fun _ _ => True, fun x _ _ => x + 1, fun _ => 1⟩ :=
    ⟨fun i => if i = (0 : Fin 2) then ⟨1, fun x n => (n 0).Prime ∧
      ⌈Real.exp (Real.log x ^ (9 / 10 : ℝ))⌉₊ ≤ n 0 ∧ n 0 < lowCut x,
    fun _ n _ => (n 0 : ℝ), fun _ => 1⟩ else ⟨0, fun _ _ => True, fun x _ _ => x + 1, fun _ => 1⟩, ite_eq_left rfl, ite_eq_right (by decide)⟩
  have hdepth : ∀ i, (P i).j ≤ 6 := by
    intro i
    have hilt := i.isLt
    have hiv : i.val = 0 ∨ i.val = 1 := by omega
    rcases hiv with hi | hi
    · rw [show i = (0 : Fin 2) from Fin.ext hi, hP0]
      show (1 : ℕ) ≤ 6
      decide
    · rw [show i = (1 : Fin 2) from Fin.ext hi, hP1]
      show (0 : ℕ) ≤ 6
      decide
  have hgamma : ∀ i, ∀ᶠ x : ℝ in atTop, 1 ≤ (P i).γ x := by
    intro i
    have hilt := i.isLt
    have hiv : i.val = 0 ∨ i.val = 1 := by omega
    rcases hiv with hi | hi
    · rw [show i = (0 : Fin 2) from Fin.ext hi, hP0]
      exact Eventually.of_forall fun _ => le_rfl
    · rw [show i = (1 : Fin 2) from Fin.ext hi, hP1]
      exact Eventually.of_forall fun _ => le_rfl
  have hexact : ∀ᶠ x : ℝ in atTop, ∀ k ∈ Finset.Ioc ⌊x - referenceWidth x⌋₊ ⌊x⌋₊,
      c1Tail x k = ∑ i : Fin 2, (-1 : ℝ) ^ (P i).j * (P i).raw x k := by
    filter_upwards [eventually_ge_atTop (16 : ℝ)] with x hx16 k hk
    have hk' := Finset.mem_Ioc.mp hk
    have hkgt : ((⌊x - referenceWidth x⌋₊ : ℕ) : ℝ) < (k : ℝ) := by exact_mod_cast hk'.1
    have hfloor : x - referenceWidth x < ((⌊x - referenceWidth x⌋₊ : ℕ) : ℝ) + 1 :=
      Nat.lt_floor_add_one _
    have hw : referenceWidth x < x / 2 := referenceWidth_lt_half_x (show 3 ≤ x by linarith)
    have hk0 : k ≠ 0 := by
      have hpos : 0 < k := by omega
      exact ne_of_gt hpos
    have hk1 : k ≠ 1 := by
      intro h
      rw [h] at hkgt
      norm_num at hkgt
      have hxlt : x < 4 := by linarith
      linarith
    have hkx : (k : ℝ) ≤ x := by
      have h1 : (k : ℝ) ≤ ((⌊x⌋₊ : ℕ) : ℝ) := by exact_mod_cast hk'.2
      linarith [Nat.floor_le (show 0 ≤ x by linarith)]
    rw [Fin.sum_univ_two, hP0, hP1]
    show c1Tail x k = (-1 : ℝ) ^ 1 * ((⟨1, fun x n => (n 0).Prime ∧
      ⌈Real.exp (Real.log x ^ (9 / 10 : ℝ))⌉₊ ≤ n 0 ∧ n 0 < lowCut x,
    fun _ n _ => (n 0 : ℝ), fun _ => 1⟩ : Piece).raw) x k +
      (-1 : ℝ) ^ 0 * ((⟨0, fun _ _ => True, fun x _ _ => x + 1, fun _ => 1⟩ : Piece).raw) x k
    rw [pow_zero, one_mul, zero_region_raw_eq_zero_q127d hk0 hk1 hkx, add_zero]
    exact false_c1Tail_eq_neg_raw_q127d x hk0
  rcases h (9 / 100) (by norm_num) (by norm_num) h4vac 2 P hdepth hgamma hexact 1 with hgood | hgood
  · rw [hP1] at hgood
    obtain ⟨x, hq, hx⟩ := (hgood.1.and eventually_exp_outer_lt_x_q127d).exists
    have hle : x + 1 ≤ Real.exp (Real.log x ^ (9 / 10 : ℝ)) :=
      hq (fun _ => (0 : ℕ)) trivial
    exact absurd hle (not_le.mpr hx)
  · rw [hP1] at hgood
    obtain ⟨C, X, hC⟩ := hgood.2 1 one_pos
    have hall : ∀ᶠ x : ℝ in atTop, X ≤ x ∧ 16 ≤ x ∧ max 1 (2 * C) ≤ Real.log x ∧
        4 ≤ referenceWidth x := by
      filter_upwards [eventually_ge_atTop X, eventually_ge_atTop (16 : ℝ),
        Real.tendsto_log_atTop.eventually_ge_atTop (max 1 (2 * C)),
        eventually_referenceWidth_ge_four_q127d] with x h1 h2 h3 h4
      exact ⟨h1, h2, h3, h4⟩
    obtain ⟨x, hX, h16, hlog, hy⟩ := hall.exists
    have hx1 : 1 ≤ x := by linarith
    have hx0 : 0 < x := lt_of_lt_of_le (show (0 : ℝ) < 16 by norm_num) h16
    have hy0 : 0 ≤ referenceWidth x := (referenceWidth_pos hx0).le
    have hL : 0 < Real.log x := Real.log_pos (lt_of_lt_of_le (show (1 : ℝ) < 16 by norm_num) h16)
    have hC' : C * referenceWidth x * Real.log x ^ (-(1 : ℝ)) ≤ referenceWidth x / 2 := by
      rw [Real.rpow_neg hL.le, Real.rpow_one, ← div_eq_mul_inv]
      apply (div_le_iff₀ hL).mpr
      have h2C : 2 * C ≤ Real.log x := (le_max_right 1 (2 * C)).trans hlog
      nlinarith [mul_le_mul_of_nonneg_right h2C hy0]
    have hlow : ((⌊referenceWidth x⌋₊ : ℕ) : ℝ) ≤
        ∑ k ∈ Finset.Ioc ⌊x - referenceWidth x⌋₊ ⌊x⌋₊, ((⟨0, fun _ _ => True, fun x _ _ => x + 1, fun _ => 1⟩ : Piece).band) x k := by
      have hws : referenceWidth x ≤ x := referenceWidth_le_x hx1
      have hle : ⌊x - referenceWidth x⌋₊ + ⌊referenceWidth x⌋₊ ≤ ⌊x⌋₊ := by
        apply Nat.le_floor
        have h1 : ((⌊x - referenceWidth x⌋₊ : ℕ) : ℝ) ≤ x - referenceWidth x :=
          Nat.floor_le (by linarith)
        have h2 : ((⌊referenceWidth x⌋₊ : ℕ) : ℝ) ≤ referenceWidth x := Nat.floor_le hy0
        push_cast
        linarith
      have hsub : Finset.Icc (⌊x - referenceWidth x⌋₊ + 1)
          (⌊x - referenceWidth x⌋₊ + ⌊referenceWidth x⌋₊) ⊆
          Finset.Ioc ⌊x - referenceWidth x⌋₊ ⌊x⌋₊ := by
        intro m hm
        have hm' := Finset.mem_Icc.mp hm
        exact Finset.mem_Ioc.mpr ⟨by omega, by omega⟩
      have hcard : (Finset.Icc (⌊x - referenceWidth x⌋₊ + 1)
          (⌊x - referenceWidth x⌋₊ + ⌊referenceWidth x⌋₊)).card = ⌊referenceWidth x⌋₊ := by
        rw [Nat.card_Icc]
        omega
      have hcc : ((Finset.Icc (⌊x - referenceWidth x⌋₊ + 1)
          (⌊x - referenceWidth x⌋₊ + ⌊referenceWidth x⌋₊)).card : ℕ) ≤
          (Finset.Ioc ⌊x - referenceWidth x⌋₊ ⌊x⌋₊).card := Finset.card_le_card hsub
      calc ((⌊referenceWidth x⌋₊ : ℕ) : ℝ)
          = (((Finset.Icc (⌊x - referenceWidth x⌋₊ + 1)
            (⌊x - referenceWidth x⌋₊ + ⌊referenceWidth x⌋₊)).card : ℕ) : ℝ) := by rw [hcard]
        _ ≤ (((Finset.Ioc ⌊x - referenceWidth x⌋₊ ⌊x⌋₊).card : ℕ) : ℝ) := by
          exact_mod_cast hcc
        _ = ∑ k ∈ Finset.Ioc ⌊x - referenceWidth x⌋₊ ⌊x⌋₊, (1 : ℝ) := by
          rw [Finset.card_eq_sum_ones]
          simp
        _ ≤ ∑ k ∈ Finset.Ioc ⌊x - referenceWidth x⌋₊ ⌊x⌋₊,
            ((⟨0, fun _ _ => True, fun x _ _ => x + 1, fun _ => 1⟩ : Piece).band) x k := by
          apply Finset.sum_le_sum
          intro k hk
          have hk' := Finset.mem_Ioc.mp hk
          have hk0 : k ≠ 0 := by
            have hfloor0 : (0 : ℕ) ≤ ⌊x - referenceWidth x⌋₊ := Nat.zero_le _
            have hpos : 0 < k := by omega
            exact ne_of_gt hpos
          exact zero_region_band_ge_one_q127d hx0 hk0
    have hfloor : (referenceWidth x : ℝ) - 1 < ((⌊referenceWidth x⌋₊ : ℕ) : ℝ) := by
      have h := Nat.lt_floor_add_one (referenceWidth x)
      linarith
    have hup := hC x hX
    linarith

end LeanLab.BHP1997.P02Buchstab
