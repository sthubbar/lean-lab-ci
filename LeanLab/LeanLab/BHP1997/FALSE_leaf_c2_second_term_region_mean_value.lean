/-
FALSE-land refutation of `leaf_c2_second_term_region_mean_value`.

The leaf asks that every region in every exact signed decomposition of
`lowerC2 - buchstabSum 4 D4 lowerCut4` of depth at most six and eventual
truncation level at least one satisfies MeanValue41 after truncation and
tapering. The exactness hypothesis only controls the signed sum of raw
coefficients, so a cancelling pair of regions of opposite parity can be
appended. Take the empty discard property D4 = False and w = 0. The base
region is the depth one region whose first coordinate is a prime in the range
lowCut x <= p < topCut x and whose last cutoff is lowCut x; its signed raw
coefficient is lowerC2 at every positive k, and the discarded depth four sum
vanishes. The depth zero region with no condition, zero cutoffs and level one,
together with its depth one partner selecting the first coordinate one, has
raw coefficient one at every positive integer for both regions, while the
shifted block of size x^(61/100)/10 is retained in both coefficients. The
depth zero truncated coefficient is taper times the indicator of that block,
whose Dirichlet polynomial integral on the MeanValue41 range is bounded below
by a positive constant times x^(1/2). This contradicts MeanValue41 for A equal
to one.

The hypothesis `Thm4.Theorem4Paper` is supplied by the cited input
`DecompC165b.section3_mean_values`; the refutation itself changes no existing
statement and uses no `sorry`. AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.BHP1997.SPLIT_leaf_c2_c3_second_term_supplied
import LeanLab.BHP1997.DecompC165b

namespace LeanLab.BHP1997.P02Buchstab.Task915

open Classical Filter
open Decomp132 Decomp312c DecompC165b MinorantDefs1208 Regions1209
open LeanLab.BHP1997.Task308
open scoped BigOperators

private theorem piece_one_c8w4z (R : ℝ → (Fin (1 + 1) → ℕ) → Prop)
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

private lemma coord_one_eq_div_c8w4z {k n₀ n₁ : ℕ} (hn₀ : n₀ ≠ 0) (h : n₀ * n₁ = k) :
    n₁ = k / n₀ :=
  (Nat.mul_left_cancel_iff (Nat.pos_of_ne_zero hn₀)).mp (by rw [h]; exact (Nat.mul_div_cancel' (h ▸ dvd_mul_right n₀ n₁)).symm)

private theorem tuple_sum_eq_prime_sum_c8w4z (x : ℝ) {k : ℕ} (hk : k ≠ 0)
    (R : ℝ → (Fin (1 + 1) → ℕ) → Prop)
    (hRsub : ∀ n, R x n → (n 0).Prime ∧ lowCut x ≤ n 0 ∧ n 0 < topCut x)
    (hRmk : ∀ p : ℕ, p.Prime → lowCut x ≤ p → p < topCut x →
      R x (fun i : Fin (1 + 1) => if i = (0 : Fin (1 + 1)) then p else k / p)) :
    ∑ n ∈ (Fintype.piFinset fun _ : Fin (1 + 1) => k.divisors).filter
        (fun n => (∏ i, n i) = k ∧ R x n),
        siftedWeight (n 0) (n 0) * siftedWeight (n 1) (lowCut x) =
      ∑ p ∈ (topCut x).primesBelow.filter (fun p => lowCut x ≤ p ∧ p ∣ k),
        roughIndicator (k / p) (lowCut x) := by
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
    have e1 : n 1 = k / n 0 := coord_one_eq_div_c8w4z hn0 hprod_n
    have e2 : m 1 = k / m 0 := coord_one_eq_div_c8w4z hm0 hprod_m
    funext i
    have hiv : i.val = 0 ∨ i.val = 1 := by omega
    rcases hiv with h | h
    · rw [show i = (0 : Fin (1 + 1)) from Fin.ext h]
      exact hnm
    · rw [show i = (1 : Fin (1 + 1)) from Fin.ext h, e1, e2, hnm]
  · intro p hp
    have hpf := Finset.mem_filter.mp hp
    have hpp : p ∈ (topCut x).primesBelow := hpf.1
    have hprime : p.Prime := (Nat.mem_primesBelow.mp hpp).2
    have hlt : p < topCut x := (Nat.mem_primesBelow.mp hpp).1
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
    have e1 : n 1 = k / n 0 := coord_one_eq_div_c8w4z hn0 hprod
    rw [hfirst _ hR.1, one_mul, e1]
    rfl

private theorem raw_prime_piece_eq_neg_lowerC2_c8w4z (x : ℝ) {k : ℕ} (hk : k ≠ 0) :
    ((⟨1, fun x n => (n 0).Prime ∧ lowCut x ≤ n 0 ∧ n 0 < topCut x,
      fun x n i => if i = (0 : Fin (1 + 1)) then (n 0 : ℝ) else (lowCut x : ℝ),
      fun _ => 1⟩ : Piece).raw) x k = - lowerC2 x k := by
  have hceil : ∀ m : ℕ, (⌈(m : ℝ)⌉₊ : ℕ) = m := fun m => Nat.ceil_natCast m
  simp only [Piece.raw]
  rw [piece_one_c8w4z]
  have h1 : (Fin.last (1 : ℕ) : Fin (1 + 1)) = (1 : Fin (1 + 1)) := by decide
  have h0 : (Fin.castSucc (0 : Fin 1) : Fin (1 + 1)) = (0 : Fin (1 + 1)) := by decide
  rw [h0, h1]
  simp only [if_true, show ((1 : Fin (1 + 1)) = (0 : Fin (1 + 1))) = False by decide,
    if_false, hceil]
  rw [tuple_sum_eq_prime_sum_c8w4z x hk
    (fun x n => (n 0).Prime ∧ lowCut x ≤ n 0 ∧ n 0 < topCut x)
    (fun _ h => h) (fun _ hp hle hlt => ⟨hp, hle, hlt⟩)]
  unfold lowerC2
  rw [neg_neg]

private theorem theorem4_vacuous_c8w4z {ε B : ℝ} (hε : 1 / 12 ≤ ε) :
    Thm4.Theorem4 ε B := by
  intro c₁ c₂ h₁ h₂ K A hA
  refine ⟨0, ?_⟩
  intro θ α₁ α₂ x X T q S a b e hθ hθ7
  exact absurd (lt_trans hθ hθ7) (by linarith)

private theorem primorialBelow_zero_c8w4z : Thm2.primorialBelow 0 = 1 := by
  unfold Thm2.primorialBelow
  norm_num

private theorem siftedWeight_zero_c8w4z (n : ℕ) : DecompC165b.siftedWeight n 0 = 1 := by
  unfold DecompC165b.siftedWeight
  rw [if_pos]
  exact Or.inr (Nat.zero_le _)

private theorem truncatedRough_zero_one_c8w4z {k : ℕ} (hk : k ≠ 0) :
    Decomp528a.truncatedRough k 0 1 = 1 := by
  unfold Decomp528a.truncatedRough
  rw [primorialBelow_zero_c8w4z]
  have hmem : 1 ∈ k.divisors.filter (fun d : ℕ => d ∣ 1 ∧ (d : ℝ) ≤ 1) := by
    refine Finset.mem_filter.mpr ⟨?_, ?_⟩
    · exact Nat.mem_divisors.mpr ⟨one_dvd k, hk⟩
    · norm_num
  rw [Finset.sum_eq_single 1]
  · simp
  · intro d hd hd1
    exfalso
    exact hd1 (Nat.dvd_one.mp (Finset.mem_filter.mp hd).2.1)
  · intro hnot
    exact absurd hmem hnot

private theorem piece_zero_val_c8w4z (R : ℝ → (Fin (0 + 1) → ℕ) → Prop)
    (z : ℝ → (Fin (0 + 1) → ℕ) → Fin (0 + 1) → ℝ)
    (weight : ℝ → ℕ → ℝ → ℝ) (x : ℝ) {k : ℕ} (hk : k ≠ 0) :
    piece 0 R z weight x k =
      if R x (fun _ : Fin (0 + 1) => k) then weight x k (z x (fun _ : Fin (0 + 1) => k) 0) else 0 := by
  unfold piece
  have htuples : (Fintype.piFinset fun _ : Fin (0 + 1) => k.divisors).filter
      (fun n => (∏ i, n i) = k ∧ R x n) =
      if R x (fun _ : Fin (0 + 1) => k) then {(fun _ : Fin (0 + 1) => k)} else ∅ := by
    by_cases hR : R x (fun _ : Fin (0 + 1) => k)
    · rw [if_pos hR]
      ext n
      simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_singleton]
      constructor
      · intro hn
        have hprod : (∏ i : Fin (0 + 1), n i) = k := hn.2.1
        rw [Fin.prod_univ_one] at hprod
        funext i
        rw [Fin.eq_zero i, hprod]
      · intro hn
        subst hn
        refine ⟨fun i => ?_, ?_, hR⟩
        · rw [Fin.eq_zero i]
          exact Nat.mem_divisors.mpr ⟨dvd_rfl, hk⟩
        · simp
    · rw [if_neg hR]
      rw [Finset.filter_eq_empty_iff]
      intro n hn hc
      have hprod : n 0 = k := by simpa using hc.1
      have hn' : n = (fun _ : Fin (0 + 1) => k) := by
        funext i
        rw [Fin.eq_zero i, hprod]
      rw [hn'] at hc
      exact hR hc.2
  rw [htuples]
  by_cases hR : R x (fun _ : Fin (0 + 1) => k)
  · simp [hR]
  · simp [hR]

private theorem bad_raw_c8w4z (x : ℝ) {k : ℕ} (hk : k ≠ 0) :
    ((⟨0, fun x n => Nat.ceil x ≤ n 0 ∧ n 0 ≤ Nat.floor (x + x ^ (61 / 100 : ℝ) / 10),
        fun _ _ _ => (0 : ℝ), fun _ => (1 : ℝ)⟩ : Piece).raw x k) =
      if Nat.ceil x ≤ k ∧ k ≤ Nat.floor (x + x ^ (61 / 100 : ℝ) / 10) then (1 : ℝ) else 0 := by
  unfold Piece.raw
  rw [piece_zero_val_c8w4z _ _ _ x hk]
  simp [siftedWeight_zero_c8w4z]

private theorem bad_trunc_c8w4z (x : ℝ) {k : ℕ} (hk : k ≠ 0) :
    ((⟨0, fun x n => Nat.ceil x ≤ n 0 ∧ n 0 ≤ Nat.floor (x + x ^ (61 / 100 : ℝ) / 10),
        fun _ _ _ => (0 : ℝ), fun _ => (1 : ℝ)⟩ : Piece).trunc x k) =
      if Nat.ceil x ≤ k ∧ k ≤ Nat.floor (x + x ^ (61 / 100 : ℝ) / 10) then (1 : ℝ) else 0 := by
  unfold Piece.trunc
  rw [piece_zero_val_c8w4z _ _ _ x hk]
  simp [truncatedRough_zero_one_c8w4z hk]

private theorem piece_one_raw_c8w4z (x : ℝ) {k : ℕ} (hk : k ≠ 0)
    (R : ℝ → (Fin (1 + 1) → ℕ) → Prop) (C : Prop)
    (hR : ∀ n : Fin (1 + 1) → ℕ, (∏ i, n i) = k →
      (R x n ↔ (n 0 = 1 ∧ n 1 = k ∧ C))) :
    piece 1 R (fun _ _ _ => (0 : ℝ))
        (fun _ n t => DecompC165b.siftedWeight n ⌈t⌉₊) x k =
      if R x (fun i : Fin (1 + 1) => if i = (0 : Fin (1 + 1)) then 1 else k)
        then (1 : ℝ) else 0 := by
  unfold piece
  classical
  let nstar : Fin (1 + 1) → ℕ := fun i => if i = (0 : Fin (1 + 1)) then 1 else k
  have hstar0 : nstar 0 = 1 := by simp [nstar]
  have hstar1 : nstar 1 = k := by simp [nstar]
  have hprodn : (∏ i : Fin (1 + 1), nstar i) = k := by
    rw [Fin.prod_univ_two, hstar0, hstar1, one_mul]
  by_cases hRstar : R x nstar
  · rw [if_pos hRstar]
    rw [Finset.sum_eq_single nstar]
    · -- term at nstar equals 1
      simp [nstar, siftedWeight_zero_c8w4z]
    · intro n hn hne
      exfalso
      apply hne
      have hf := Finset.mem_filter.mp hn
      have hprod : (∏ i : Fin (1 + 1), n i) = k := hf.2.1
      have hRn : R x n := hf.2.2
      have ⟨hn0, hn1, _⟩ := (hR n hprod).mp hRn
      funext i
      fin_cases i
      · simpa [nstar] using hn0
      · simpa [nstar] using hn1
    · intro hnot
      exfalso
      apply hnot
      refine Finset.mem_filter.mpr ⟨?_, ?_, ?_⟩
      · refine Fintype.mem_piFinset.mpr ?_
        intro i
        fin_cases i
        · exact Nat.mem_divisors.mpr ⟨one_dvd k, hk⟩
        · exact Nat.mem_divisors.mpr ⟨dvd_rfl, hk⟩
      · exact hprodn
      · exact hRstar
  · rw [if_neg hRstar]
    apply Finset.sum_eq_zero
    intro n hn
    exfalso
    apply hRstar
    have hf := Finset.mem_filter.mp hn
    have hprod : (∏ i : Fin (1 + 1), n i) = k := hf.2.1
    have hRn : R x n := hf.2.2
    have ⟨hn0, hn1, _⟩ := (hR n hprod).mp hRn
    have hn_eq : n = nstar := by
      funext i
      fin_cases i
      · simpa [nstar] using hn0
      · simpa [nstar] using hn1
    rwa [hn_eq] at hRn

private theorem partner_raw_c8w4z (x : ℝ) {k : ℕ} (hk : k ≠ 0) :
    ((⟨1, fun x_1 n => n 0 = 1 ∧ Nat.ceil x_1 ≤ n 1 ∧
          n 1 ≤ Nat.floor (x_1 + x_1 ^ (61 / 100 : ℝ) / 10),
        fun _ _ _ => (0 : ℝ), fun _ => (1 : ℝ)⟩ : Piece).raw x k) =
      if Nat.ceil x ≤ k ∧ k ≤ Nat.floor (x + x ^ (61 / 100 : ℝ) / 10) then (1 : ℝ) else 0 := by
  unfold Piece.raw
  let R : ℝ → (Fin (1 + 1) → ℕ) → Prop := fun x_1 n =>
    n 0 = 1 ∧ Nat.ceil x_1 ≤ n 1 ∧ n 1 ≤ Nat.floor (x_1 + x_1 ^ (61 / 100 : ℝ) / 10)
  have hR : ∀ n : Fin (1 + 1) → ℕ, (∏ i, n i) = k →
      (R x n ↔ (n 0 = 1 ∧ n 1 = k ∧
        (Nat.ceil x ≤ k ∧ k ≤ Nat.floor (x + x ^ (61 / 100 : ℝ) / 10)))) := by
    intro n hprod
    constructor
    · intro hn
      rw [Fin.prod_univ_two] at hprod
      have h1 : n 1 = k := by rw [← hprod, hn.1, one_mul]
      exact ⟨hn.1, h1, by rw [← h1]; exact hn.2.1, by rw [← h1]; exact hn.2.2⟩
    · intro hn
      have h1 : n 1 = k := hn.2.1
      have h0 : n 0 = 1 := hn.1
      exact ⟨h0, by rw [h1]; exact hn.2.2.1, by rw [h1]; exact hn.2.2.2⟩
  -- avoid decidability mismatch: rewrite the raw piece using the generic lemma
  change piece 1 R (fun _ _ _ => (0 : ℝ))
        (fun _ n t => DecompC165b.siftedWeight n ⌈t⌉₊) x k = _
  rw [piece_one_raw_c8w4z x hk R _ hR]
  have hstar : (fun i : Fin (1 + 1) => if i = (0 : Fin (1 + 1)) then 1 else k) 0 = 1 ∧
      (fun i : Fin (1 + 1) => if i = (0 : Fin (1 + 1)) then 1 else k) 1 = k := by
    constructor <;> simp
  simp [R, hstar]


private lemma cpow_half_c8w4z {y : ℝ} (hy : 0 < y) (t : ℝ) :
    (y : ℂ) ^ Thm4.half t =
      (Real.sqrt y : ℂ) * Complex.exp (((t : ℂ) * (Real.log y : ℂ)) * Complex.I) := by
  unfold Thm4.half
  have hyc : (y : ℂ) ≠ 0 := by exact_mod_cast hy.ne'
  rw [Complex.cpow_add (1 / 2 : ℂ) ((t : ℂ) * Complex.I) hyc]
  have h1 : (y : ℂ) ^ (1 / 2 : ℂ) = (Real.sqrt y : ℂ) := by
    have h := (Complex.ofReal_cpow (x := y) hy.le (1 / 2 : ℝ)).symm
    rw [show ((1 / 2 : ℝ) : ℂ) = (1 / 2 : ℂ) by norm_num] at h
    rw [Real.sqrt_eq_rpow]
    exact h
  have h2 : (y : ℂ) ^ ((t : ℂ) * Complex.I) =
      Complex.exp (((t : ℂ) * (Real.log y : ℂ)) * Complex.I) := by
    rw [Complex.cpow_def_of_ne_zero hyc, ← Complex.ofReal_log hy.le]
    congr 1
    ring
  rw [h1, h2]

private lemma re_rot_inv_half_c8w4z {k x t : ℝ} (hk : 0 < k) :
    (Complex.exp (((t * Real.log x : ℝ) : ℂ) * Complex.I) *
        (1 / ((k : ℂ) ^ Thm4.half t))).re =
      (Real.sqrt k)⁻¹ * Real.cos (t * (Real.log k - Real.log x)) := by
  let s : ℂ := (Real.sqrt k : ℂ)
  let Θ : ℂ := ((t : ℂ) * (Real.log k : ℂ)) * Complex.I
  let Φ : ℂ := ((t * Real.log x : ℝ) : ℂ) * Complex.I
  have hs : s ≠ 0 := by
    change (Real.sqrt k : ℂ) ≠ 0
    exact_mod_cast (Real.sqrt_pos.mpr hk).ne'
  have hE : Complex.exp Θ ≠ 0 := Complex.exp_ne_zero _
  have hinv : (Complex.exp Θ)⁻¹ = Complex.exp (-Θ) := by
    rw [← Complex.exp_neg]
  have h1 : (1 : ℂ) / (s * Complex.exp Θ) =
      (((Real.sqrt k)⁻¹ : ℝ) : ℂ) * Complex.exp (-Θ) := by
    rw [div_eq_mul_inv, mul_inv_rev, hinv]
    rw [show s⁻¹ = (((Real.sqrt k)⁻¹ : ℝ) : ℂ) by
      simp [s]]
    ring
  have hcalc : Complex.exp Φ * (1 / (s * Complex.exp Θ)) =
      (((Real.sqrt k)⁻¹ : ℝ) : ℂ) *
        Complex.exp ((((t * (Real.log x - Real.log k)) : ℝ) : ℂ) * Complex.I) := by
    rw [h1]
    calc
      Complex.exp Φ * ((((Real.sqrt k)⁻¹ : ℝ) : ℂ) * Complex.exp (-Θ))
          = (((Real.sqrt k)⁻¹ : ℝ) : ℂ) * (Complex.exp Φ * Complex.exp (-Θ)) := by ring
      _ = (((Real.sqrt k)⁻¹ : ℝ) : ℂ) * Complex.exp (Φ + (-Θ)) := by
            rw [Complex.exp_add]
      _ = (((Real.sqrt k)⁻¹ : ℝ) : ℂ) *
            Complex.exp ((((t * (Real.log x - Real.log k)) : ℝ) : ℂ) * Complex.I) := by
            congr 2
            simp only [Φ, Θ]
            push_cast
            ring
  have hs_eq : ((k : ℂ) ^ Thm4.half t) = s * Complex.exp Θ := by
    change (k : ℂ) ^ Thm4.half t =
      (Real.sqrt k : ℂ) * Complex.exp (((t : ℂ) * (Real.log k : ℂ)) * Complex.I)
    exact cpow_half_c8w4z hk t
  rw [hs_eq]
  change (Complex.exp Φ * (1 / (s * Complex.exp Θ))).re =
      (Real.sqrt k)⁻¹ * Real.cos (t * (Real.log k - Real.log x))
  rw [hcalc]
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_mul,
    sub_zero, Complex.exp_ofReal_mul_I_re]
  have hcos : Real.cos (t * (Real.log x - Real.log k)) =
      Real.cos (t * (Real.log k - Real.log x)) := by
    rw [show t * (Real.log x - Real.log k) = -(t * (Real.log k - Real.log x)) by ring,
      Real.cos_neg]
  rw [hcos]

private theorem card_block_ge_c8w4z {x H : ℝ} (hx : 0 ≤ x) (hH : 2 ≤ H) :
    H / 2 ≤ ((Finset.Icc (Nat.ceil x) (Nat.floor (x + H))).card : ℝ) := by
  have hceil_lt : (Nat.ceil x : ℝ) < x + 1 := Nat.ceil_lt_add_one hx
  have hfloor_gt : x + H - 1 < (Nat.floor (x + H) : ℝ) := by
    have h := Nat.lt_floor_add_one (x + H)
    linarith
  have hle_real : (Nat.ceil x : ℝ) < (Nat.floor (x + H) : ℝ) := by linarith
  have hle : Nat.ceil x ≤ Nat.floor (x + H) := by exact_mod_cast le_of_lt hle_real
  have hsuble : Nat.ceil x ≤ Nat.floor (x + H) + 1 := by omega
  have hcard : ((Finset.Icc (Nat.ceil x) (Nat.floor (x + H))).card : ℝ) =
      (Nat.floor (x + H) : ℝ) + 1 - (Nat.ceil x : ℝ) := by
    rw [Nat.card_Icc]
    rw [Nat.cast_sub hsuble]
    push_cast
    ring
  rw [hcard]
  linarith

private theorem pointwise_block_lower_c8w4z {x t : ℝ} (hx : 1 ≤ x) (ht0 : 0 ≤ t)
    (ht : t ≤ x ^ (39 / 100 : ℝ))
    (hH2 : 2 ≤ x ^ (61 / 100 : ℝ) / 10) :
    Real.cos 1 * (Real.sqrt 2)⁻¹ / 20 * x ^ (11 / 100 : ℝ) ≤
      ‖∑ k ∈ Finset.Icc (Nat.ceil x) (Nat.floor (x + x ^ (61 / 100 : ℝ) / 10)),
          (1 : ℂ) / ((k : ℂ) ^ Thm4.half t)‖ := by
  have hxpos : 0 < x := by linarith
  set H : ℝ := x ^ (61 / 100 : ℝ) / 10 with hHdef
  set K : Finset ℕ := Finset.Icc (Nat.ceil x) (Nat.floor (x + H)) with hKdef
  set Φ : ℂ := ((t * Real.log x : ℝ) : ℂ) * Complex.I with hΦdef
  have hHpos : 0 < H := by rw [hHdef]; positivity
  have hH2' : 2 ≤ H := by rw [hHdef]; exact hH2
  have hH_le_x : H ≤ x / 2 := by
    rw [hHdef]
    have hpow : x ^ (61 / 100 : ℝ) ≤ x := by
      calc x ^ (61 / 100 : ℝ) ≤ x ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hx (by norm_num)
        _ = x := Real.rpow_one x
    linarith
  have hxpow : x ^ (39 / 100 : ℝ) * x ^ (61 / 100 : ℝ) = x := by
    rw [← Real.rpow_add hxpos]
    norm_num
  have hphase_bound : x ^ (39 / 100 : ℝ) * (H / x) ≤ 1 / 10 := by
    rw [hHdef]
    have hrew : x ^ (39 / 100 : ℝ) * (x ^ (61 / 100 : ℝ) / 10 / x) =
        (x ^ (39 / 100 : ℝ) * x ^ (61 / 100 : ℝ)) / (10 * x) := by ring
    rw [hrew, hxpow]
    field_simp [hxpos.ne']
    norm_num
  let S : ℂ := ∑ k ∈ K, (1 : ℂ) / ((k : ℂ) ^ Thm4.half t)
  have hnorm_exp : ‖Complex.exp Φ‖ = 1 := by
    rw [hΦdef]
    exact Complex.norm_exp_ofReal_mul_I (t * Real.log x)
  have hS_norm : ‖Complex.exp Φ * S‖ = ‖S‖ := by
    rw [norm_mul, hnorm_exp, one_mul]
  have hk_pos : ∀ k ∈ K, 0 < (k : ℝ) := by
    intro k hk
    have h1 : x ≤ (Nat.ceil x : ℝ) := Nat.le_ceil x
    have h2 : (Nat.ceil x : ℝ) ≤ (k : ℝ) := by
      exact_mod_cast (Finset.mem_Icc.mp hk).1
    linarith
  have hk_le_2x : ∀ k ∈ K, (k : ℝ) ≤ 2 * x := by
    intro k hk
    have hkf : (k : ℝ) ≤ (Nat.floor (x + H) : ℝ) := by
      exact_mod_cast (Finset.mem_Icc.mp hk).2
    have hf : (Nat.floor (x + H) : ℝ) ≤ x + H := Nat.floor_le (by linarith)
    linarith
  have hk_ge_x : ∀ k ∈ K, x ≤ (k : ℝ) := by
    intro k hk
    have h1 : x ≤ (Nat.ceil x : ℝ) := Nat.le_ceil x
    have h2 : (Nat.ceil x : ℝ) ≤ (k : ℝ) := by
      exact_mod_cast (Finset.mem_Icc.mp hk).1
    linarith
  have hRe : (Complex.exp Φ * S).re =
      ∑ k ∈ K, (Real.sqrt k)⁻¹ * Real.cos (t * (Real.log k - Real.log x)) := by
    have hmul : Complex.exp Φ * S =
        ∑ k ∈ K, Complex.exp Φ * (1 / ((k : ℂ) ^ Thm4.half t)) := by
      simp only [S, Finset.mul_sum]
    rw [hmul, Complex.re_sum]
    apply Finset.sum_congr rfl
    intro k hk
    have hkpos : 0 < (k : ℝ) := hk_pos k hk
    exact re_rot_inv_half_c8w4z (k := (k : ℝ)) (x := x) (t := t) hkpos
  have hsum_lower :
      ∑ k ∈ K, (Real.sqrt (2 * x))⁻¹ * Real.cos 1 ≤
        ∑ k ∈ K, (Real.sqrt k)⁻¹ * Real.cos (t * (Real.log k - Real.log x)) := by
    apply Finset.sum_le_sum
    intro k hk
    have hkx : x ≤ (k : ℝ) := hk_ge_x k hk
    have hkpos : 0 < (k : ℝ) := hk_pos k hk
    have hk_le_xH : (k : ℝ) ≤ x + H := by
      have hkf : (k : ℝ) ≤ (Nat.floor (x + H) : ℝ) := by
        exact_mod_cast (Finset.mem_Icc.mp hk).2
      have hf : (Nat.floor (x + H) : ℝ) ≤ x + H := Nat.floor_le (by linarith)
      linarith
    have hk_le_2x' : (k : ℝ) ≤ 2 * x := hk_le_2x k hk
    have hsqrt_le : Real.sqrt k ≤ Real.sqrt (2 * x) := Real.sqrt_le_sqrt hk_le_2x'
    have hsqrtk_pos : 0 < Real.sqrt k := Real.sqrt_pos.mpr hkpos
    have hsqrt2x_pos : 0 < Real.sqrt (2 * x) := Real.sqrt_pos.mpr (by linarith)
    have hinv : (Real.sqrt (2 * x))⁻¹ ≤ (Real.sqrt k)⁻¹ :=
      (inv_le_inv₀ hsqrt2x_pos hsqrtk_pos).2 hsqrt_le
    have hlog_ge : 0 ≤ Real.log k - Real.log x := by
      have := Real.log_le_log hxpos hkx
      linarith
    have hlog_upper : Real.log k - Real.log x ≤ H / x := by
      have hlogdiv : Real.log ((k : ℝ) / x) = Real.log k - Real.log x :=
        Real.log_div hkpos.ne' hxpos.ne'
      have hle1 : Real.log ((k : ℝ) / x) ≤ (k : ℝ) / x - 1 :=
        Real.log_le_sub_one_of_pos (div_pos hkpos hxpos)
      have hsub : (k : ℝ) / x - 1 = ((k : ℝ) - x) / x := by
        field_simp [hxpos.ne']
      have hdiv : ((k : ℝ) - x) / x ≤ H / x := by
        apply div_le_div_of_nonneg_right _ hxpos.le
        linarith
      linarith
    have hphase_upper : t * (Real.log k - Real.log x) ≤ 1 := by
      have hA : 0 ≤ x ^ (39 / 100 : ℝ) := Real.rpow_nonneg hxpos.le _
      have h1 : t * (Real.log k - Real.log x) ≤ x ^ (39 / 100 : ℝ) * (Real.log k - Real.log x) :=
        mul_le_mul_of_nonneg_right ht hlog_ge
      have h2 : x ^ (39 / 100 : ℝ) * (Real.log k - Real.log x) ≤ x ^ (39 / 100 : ℝ) * (H / x) :=
        mul_le_mul_of_nonneg_left hlog_upper hA
      have h3 := h1.trans (h2.trans hphase_bound)
      linarith
    have hcos : Real.cos 1 ≤ Real.cos (t * (Real.log k - Real.log x)) :=
      Real.cos_le_cos_of_nonneg_of_le_pi (mul_nonneg ht0 hlog_ge)
        (by linarith [Real.pi_gt_three]) hphase_upper
    have hprod := mul_le_mul hinv hcos Real.cos_one_pos.le
      (inv_nonneg.mpr (Real.sqrt_nonneg k))
    simpa [mul_comm] using hprod
  have hcard : H / 2 ≤ (K.card : ℝ) := by
    rw [hKdef]
    exact card_block_ge_c8w4z (x := x) (H := H) hxpos.le hH2'
  have hsum_const : ∑ k ∈ K, (Real.sqrt (2 * x))⁻¹ * Real.cos 1 =
      (K.card : ℝ) * ((Real.sqrt (2 * x))⁻¹ * Real.cos 1) := by
    rw [Finset.sum_const, nsmul_eq_mul]
  have hsqrtx_inv : (Real.sqrt x)⁻¹ = x ^ (-(1 / 2) : ℝ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hxpos.le]
  have hsqrtsplit : (Real.sqrt (2 * x))⁻¹ = (Real.sqrt 2)⁻¹ * (Real.sqrt x)⁻¹ := by
    rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2) x, mul_inv_rev, mul_comm]
  have hpow11 : x ^ (61 / 100 : ℝ) * (Real.sqrt x)⁻¹ = x ^ (11 / 100 : ℝ) := by
    rw [hsqrtx_inv, ← Real.rpow_add hxpos]
    norm_num
  have halg : Real.cos 1 * (Real.sqrt 2)⁻¹ / 20 * x ^ (11 / 100 : ℝ) =
      (H / 2) * ((Real.sqrt (2 * x))⁻¹ * Real.cos 1) := by
    calc
      Real.cos 1 * (Real.sqrt 2)⁻¹ / 20 * x ^ (11 / 100 : ℝ)
          = Real.cos 1 * (Real.sqrt 2)⁻¹ / 20 *
              (x ^ (61 / 100 : ℝ) * (Real.sqrt x)⁻¹) := by rw [hpow11]
      _ = (x ^ (61 / 100 : ℝ) / 10 / 2) *
            (((Real.sqrt 2)⁻¹ * (Real.sqrt x)⁻¹) * Real.cos 1) := by ring
      _ = (H / 2) * ((Real.sqrt (2 * x))⁻¹ * Real.cos 1) := by
            rw [hHdef, hsqrtsplit]
  calc
    Real.cos 1 * (Real.sqrt 2)⁻¹ / 20 * x ^ (11 / 100 : ℝ)
        = (H / 2) * ((Real.sqrt (2 * x))⁻¹ * Real.cos 1) := halg
    _ ≤ (K.card : ℝ) * ((Real.sqrt (2 * x))⁻¹ * Real.cos 1) := by
        apply mul_le_mul_of_nonneg_right hcard
        exact mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)) Real.cos_one_pos.le
    _ = ∑ k ∈ K, (Real.sqrt (2 * x))⁻¹ * Real.cos 1 := hsum_const.symm
    _ ≤ ∑ k ∈ K, (Real.sqrt k)⁻¹ * Real.cos (t * (Real.log k - Real.log x)) := hsum_lower
    _ = (Complex.exp Φ * S).re := hRe.symm
    _ ≤ ‖Complex.exp Φ * S‖ := Complex.re_le_norm _
    _ = ‖S‖ := hS_norm

private theorem integrand_eq_block_sum_c8w4z {x t : ℝ} (hx : 1024 ≤ x) :
    ∑ k ∈ Finset.Ioc ⌊x / 2⌋₊ ⌊2 * x⌋₊,
      ((Decomp528a.taper x k *
        (if Nat.ceil x ≤ k ∧ k ≤ Nat.floor (x + x ^ (61 / 100 : ℝ) / 10)
          then (1 : ℝ) else 0) : ℝ) : ℂ) *
        (1 : DirichletCharacter ℂ 1) (k : ZMod 1) /
          (k : ℂ) ^ Thm4.half (1 * t)
    = ∑ k ∈ Finset.Icc (Nat.ceil x) (Nat.floor (x + x ^ (61 / 100 : ℝ) / 10)),
        (1 : ℂ) / ((k : ℂ) ^ Thm4.half t) := by
  have hxpos : 0 < x := by linarith
  have hx1 : 1 ≤ x := by linarith
  set H : ℝ := x ^ (61 / 100 : ℝ) / 10 with hHdef
  have hHpos : 0 < H := by rw [hHdef]; positivity
  have hH_le_x : H ≤ x / 2 := by
    rw [hHdef]
    have hpow : x ^ (61 / 100 : ℝ) ≤ x := by
      calc x ^ (61 / 100 : ℝ) ≤ x ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)
        _ = x := Real.rpow_one x
    linarith
  set K : Finset ℕ := Finset.Icc (Nat.ceil x) (Nat.floor (x + H)) with hKdef
  set J : Finset ℕ := Finset.Ioc ⌊x / 2⌋₊ ⌊2 * x⌋₊ with hJdef
  have hchi : ∀ k : ℕ, (1 : DirichletCharacter ℂ 1) (k : ZMod 1) = 1 := by
    intro k
    rw [Subsingleton.elim (k : ZMod 1) 1, map_one]
  have hKsubJ : K ⊆ J := by
    intro k hk
    have hkI := Finset.mem_Icc.mp hk
    have hk_ge_ceil : Nat.ceil x ≤ k := hkI.1
    have hk_le_floor : k ≤ Nat.floor (x + H) := hkI.2
    have hk_ge_x : x ≤ (k : ℝ) := by
      have h1 : x ≤ (Nat.ceil x : ℝ) := Nat.le_ceil x
      have h2 : (Nat.ceil x : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_ge_ceil
      linarith
    have hkf : (k : ℝ) ≤ x + H := by
      have h1 : (k : ℝ) ≤ (Nat.floor (x + H) : ℝ) := by exact_mod_cast hk_le_floor
      have h2 : (Nat.floor (x + H) : ℝ) ≤ x + H := Nat.floor_le (by linarith)
      linarith
    have hk_le2x : (k : ℝ) ≤ 2 * x := by linarith
    have hhigh : k ≤ Nat.floor (2 * x) := Nat.le_floor hk_le2x
    have hlow_real : ((Nat.floor (x / 2) : ℕ) : ℝ) < (k : ℝ) := by
      have hfl : ((Nat.floor (x / 2) : ℕ) : ℝ) ≤ x / 2 := Nat.floor_le (by linarith)
      linarith
    have hlow : ⌊x / 2⌋₊ < k := by exact_mod_cast hlow_real
    exact Finset.mem_Ioc.mpr ⟨hlow, hhigh⟩
  have hzero : ∀ k ∈ J, k ∉ K → 
      (((Decomp528a.taper x k *
        (if Nat.ceil x ≤ k ∧ k ≤ Nat.floor (x + H) then (1 : ℝ) else 0) : ℝ) : ℂ) *
        (1 : DirichletCharacter ℂ 1) (k : ZMod 1) /
          (k : ℂ) ^ Thm4.half (1 * t)) = 0 := by
    intro k _ hknot
    have hnotB : ¬(Nat.ceil x ≤ k ∧ k ≤ Nat.floor (x + H)) := by
      rintro hB
      exact hknot (Finset.mem_Icc.mpr ⟨hB.1, hB.2⟩)
    have hcoef : Decomp528a.taper x k *
        (if Nat.ceil x ≤ k ∧ k ≤ Nat.floor (x + H) then (1 : ℝ) else 0) = 0 := by
      rw [if_neg hnotB, mul_zero]
    rw [hcoef]
    simp only [Complex.ofReal_zero, zero_mul, zero_div]
  have htermK : ∀ k ∈ K,
      (((Decomp528a.taper x k *
        (if Nat.ceil x ≤ k ∧ k ≤ Nat.floor (x + H) then (1 : ℝ) else 0) : ℝ) : ℂ) *
        (1 : DirichletCharacter ℂ 1) (k : ZMod 1) /
          (k : ℂ) ^ Thm4.half (1 * t)) =
      (1 : ℂ) / ((k : ℂ) ^ Thm4.half t) := by
    intro k hk
    have hkI := Finset.mem_Icc.mp hk
    have hB : Nat.ceil x ≤ k ∧ k ≤ Nat.floor (x + H) := ⟨hkI.1, hkI.2⟩
    have hk_ge_x : x ≤ (k : ℝ) := by
      have h1 : x ≤ (Nat.ceil x : ℝ) := Nat.le_ceil x
      have h2 : (Nat.ceil x : ℝ) ≤ (k : ℝ) := by exact_mod_cast hkI.1
      linarith
    have hkf : (k : ℝ) ≤ x + H := by
      have h1 : (k : ℝ) ≤ (Nat.floor (x + H) : ℝ) := by exact_mod_cast hkI.2
      have h2 : (Nat.floor (x + H) : ℝ) ≤ x + H := Nat.floor_le (by linarith)
      linarith
    have htap : Decomp528a.taper x k = 1 := by
      apply Decomp528a.taper_one hxpos
      · linarith
      · linarith
    have hcoef : Decomp528a.taper x k *
        (if Nat.ceil x ≤ k ∧ k ≤ Nat.floor (x + H) then (1 : ℝ) else 0) = 1 := by
      rw [if_pos hB, mul_one, htap]
    rw [hcoef, hchi k]
    simp only [Complex.ofReal_one, one_mul, one_div, one_mul]
  calc
    ∑ k ∈ Finset.Ioc ⌊x / 2⌋₊ ⌊2 * x⌋₊,
        (((Decomp528a.taper x k *
          (if Nat.ceil x ≤ k ∧ k ≤ Nat.floor (x + H) then (1 : ℝ) else 0) : ℝ) : ℂ) *
          (1 : DirichletCharacter ℂ 1) (k : ZMod 1) /
            (k : ℂ) ^ Thm4.half (1 * t))
        = ∑ k ∈ Finset.Ioc ⌊x / 2⌋₊ ⌊2 * x⌋₊,
            (((Decomp528a.taper x k *
              (if Nat.ceil x ≤ k ∧ k ≤ Nat.floor (x + H) then (1 : ℝ) else 0) : ℝ) : ℂ) *
              (1 : DirichletCharacter ℂ 1) (k : ZMod 1) /
                (k : ℂ) ^ Thm4.half (1 * t)) := rfl
    _ = ∑ k ∈ K,
          (((Decomp528a.taper x k *
            (if Nat.ceil x ≤ k ∧ k ≤ Nat.floor (x + H) then (1 : ℝ) else 0) : ℝ) : ℂ) *
            (1 : DirichletCharacter ℂ 1) (k : ZMod 1) /
              (k : ℂ) ^ Thm4.half (1 * t)) := by
          rw [show Finset.Ioc ⌊x / 2⌋₊ ⌊2 * x⌋₊ = J from rfl]
          exact (Finset.sum_subset hKsubJ (by
            intro k hk hknot
            exact hzero k hk hknot)).symm
    _ = ∑ k ∈ K, (1 : ℂ) / ((k : ℂ) ^ Thm4.half t) := by
          apply Finset.sum_congr rfl
          intro k hk
          exact htermK k hk

private theorem taper_block_integral_lower_c8w4z :
    ∀ᶠ x : ℝ in atTop,
      (Real.cos 1 * (Real.sqrt 2)⁻¹ / 40) * x ^ (1 / 2 : ℝ) ≤
        ∫ t in (Real.exp (Real.log x ^ (1 / 3 : ℝ)))..(x ^ (39 / 100 : ℝ)),
          ‖∑ k ∈ Finset.Ioc ⌊x / 2⌋₊ ⌊2 * x⌋₊,
              ((Decomp528a.taper x k *
                (if Nat.ceil x ≤ k ∧ k ≤ Nat.floor (x + x ^ (61 / 100 : ℝ) / 10)
                  then (1 : ℝ) else 0) : ℝ) : ℂ) *
                (1 : DirichletCharacter ℂ 1) (k : ZMod 1) /
                  (k : ℂ) ^ Thm4.half (1 * t)‖ := by
  filter_upwards [eventually_ge_atTop (1024 : ℝ),
    Real.tendsto_log_atTop.eventually_ge_atTop (64 : ℝ)] with x hx1024 hlog64
  have hxpos : 0 < x := by linarith
  have hx1 : 1 ≤ x := by linarith
  set lo : ℝ := Real.exp (Real.log x ^ (1 / 3 : ℝ)) with hlodef
  set hi : ℝ := x ^ (39 / 100 : ℝ) with hidef
  set H : ℝ := x ^ (61 / 100 : ℝ) / 10 with hHdef
  have hlo_pos : 0 < lo := Real.exp_pos _
  have htipos : 0 < hi := Real.rpow_pos_of_pos hxpos _
  -- numerical power facts at x >= 1024
  have h1024eq : (1024 : ℝ) = (2 : ℝ) ^ (10 : ℕ) := by norm_num
  have h1024_7 : (2 : ℝ) ≤ (1024 : ℝ) ^ (7 / 50 : ℝ) := by
    have heq : (1024 : ℝ) ^ (7 / 50 : ℝ) = (2 : ℝ) ^ (7 / 5 : ℝ) := by
      rw [h1024eq, ← Real.rpow_natCast (2 : ℝ) 10,
        ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
      congr 1
      norm_num
    rw [heq]
    have h := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
      (by norm_num : (1 : ℝ) ≤ 7 / 5)
    rwa [Real.rpow_one] at h
  have h1024_61 : (20 : ℝ) ≤ (1024 : ℝ) ^ (61 / 100 : ℝ) := by
    have heq : (1024 : ℝ) ^ (61 / 100 : ℝ) = (2 : ℝ) ^ (61 / 10 : ℝ) := by
      rw [h1024eq, ← Real.rpow_natCast (2 : ℝ) 10,
        ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
      congr 1
      norm_num
    rw [heq]
    have h := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
      (by norm_num : (5 : ℝ) ≤ 61 / 10)
    have h5 : (2 : ℝ) ^ (5 : ℝ) = 32 := by
      rw [show (5 : ℝ) = (5 : ℕ) by norm_num, Real.rpow_natCast]
      norm_num
    linarith
  have hx_7 : (2 : ℝ) ≤ x ^ (7 / 50 : ℝ) :=
    h1024_7.trans (Real.rpow_le_rpow (by norm_num : (0 : ℝ) ≤ 1024) hx1024 (by norm_num))
  have hx_61 : (20 : ℝ) ≤ x ^ (61 / 100 : ℝ) :=
    h1024_61.trans (Real.rpow_le_rpow (by norm_num : (0 : ℝ) ≤ 1024) hx1024 (by norm_num))
  have hH2 : 2 ≤ H := by
    rw [hHdef]
    linarith
  -- lo <= hi/2
  have hL0 : 0 ≤ Real.log x := by linarith
  have hpow23 : (16 : ℝ) ≤ Real.log x ^ (2 / 3 : ℝ) := by
    have h := Real.rpow_le_rpow (by norm_num : (0 : ℝ) ≤ 64) hlog64
      (by norm_num : (0 : ℝ) ≤ 2 / 3)
    have h64 : (64 : ℝ) ^ (2 / 3 : ℝ) = 16 := by
      rw [show (64 : ℝ) = (4 : ℝ) ^ (3 : ℕ) by norm_num, ← Real.rpow_natCast (4 : ℝ) 3,
        ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 4)]
      norm_num
    linarith
  have hsplit : Real.log x = Real.log x ^ (1 / 3 : ℝ) * Real.log x ^ (2 / 3 : ℝ) := by
    rw [← Real.rpow_add (by linarith : 0 < Real.log x)]
    norm_num
  have hcmp : 3 * Real.log x ^ (1 / 3 : ℝ) ≤ Real.log x / 2 := by
    have hpos : 0 ≤ Real.log x ^ (1 / 3 : ℝ) := Real.rpow_nonneg hL0 _
    nlinarith [hpow23, hsplit, hpos]
  have hroot : Real.log x ^ (1 / 3 : ℝ) ≤ Real.log x / 4 := by linarith
  have hlo_le_xq : lo ≤ x ^ (1 / 4 : ℝ) := by
    have hxq : x ^ (1 / 4 : ℝ) = Real.exp (Real.log x / 4) := by
      rw [Real.rpow_def_of_pos hxpos]
      congr 1
      ring
    rw [hxq, hlodef]
    exact Real.exp_le_exp.mpr hroot
  have hhi_split : x ^ (39 / 100 : ℝ) = x ^ (1 / 4 : ℝ) * x ^ (7 / 50 : ℝ) := by
    rw [← Real.rpow_add hxpos]
    norm_num
  have hlo_le_half : lo ≤ hi / 2 := by
    rw [hidef, hhi_split]
    have hxq_nonneg : 0 ≤ x ^ (1 / 4 : ℝ) := Real.rpow_nonneg hxpos.le _
    nlinarith [hxq_nonneg, hx_7, hlo_le_xq]
  have hlo_le_hi : lo ≤ hi := by linarith [hlo_le_half, htipos]
  -- the block sum and its continuity
  set K : Finset ℕ := Finset.Icc (Nat.ceil x) (Nat.floor (x + H)) with hKdef
  let G : ℝ → ℝ := fun t => ‖∑ k ∈ K, (1 : ℂ) / ((k : ℂ) ^ Thm4.half t)‖
  have hKpos : ∀ k ∈ K, 0 < (k : ℝ) := by
    intro k hk
    have hkI := Finset.mem_Icc.mp hk
    have h1 : x ≤ (Nat.ceil x : ℝ) := Nat.le_ceil x
    have h2 : (Nat.ceil x : ℝ) ≤ (k : ℝ) := by exact_mod_cast hkI.1
    linarith
  have hhalf_cont : Continuous (fun t : ℝ => Thm4.half t) := by
    unfold Thm4.half
    fun_prop
  have hcont_sum : Continuous (fun t : ℝ => ∑ k ∈ K, (1 : ℂ) / ((k : ℂ) ^ Thm4.half t)) := by
    apply continuous_finset_sum
    intro k hk
    have hkpos : 0 < (k : ℝ) := hKpos k hk
    have hkC : (k : ℂ) ≠ 0 := by exact_mod_cast hkpos.ne'
    have hden : Continuous (fun t : ℝ => (k : ℂ) ^ Thm4.half t) :=
      hhalf_cont.const_cpow (Or.inl hkC)
    have hne : ∀ t : ℝ, ((k : ℂ) ^ Thm4.half t) ≠ 0 := by
      intro t
      rw [Complex.cpow_def_of_ne_zero hkC]
      exact Complex.exp_ne_zero _
    exact continuous_const.div hden hne
  have hG_int : IntervalIntegrable G MeasureTheory.volume lo hi :=
    (hcont_sum.norm).intervalIntegrable lo hi
  have hconst_int : IntervalIntegrable (fun _ : ℝ =>
      Real.cos 1 * (Real.sqrt 2)⁻¹ / 20 * x ^ (11 / 100 : ℝ)) MeasureTheory.volume lo hi :=
    continuous_const.intervalIntegrable lo hi
  -- equality on the interval
  have hEqfun : Set.EqOn
      (fun t : ℝ => ‖∑ k ∈ Finset.Ioc ⌊x / 2⌋₊ ⌊2 * x⌋₊,
              ((Decomp528a.taper x k *
                (if Nat.ceil x ≤ k ∧ k ≤ Nat.floor (x + x ^ (61 / 100 : ℝ) / 10)
                  then (1 : ℝ) else 0) : ℝ) : ℂ) *
                (1 : DirichletCharacter ℂ 1) (k : ZMod 1) /
                  (k : ℂ) ^ Thm4.half (1 * t)‖)
      G (Set.uIcc lo hi) := by
    intro t _
    dsimp only
    rw [integrand_eq_block_sum_c8w4z (x := x) (t := t) hx1024]
  rw [intervalIntegral.integral_congr hEqfun]
  -- pointwise lower bound
  have hpoint : ∀ t ∈ Set.Icc lo hi,
      Real.cos 1 * (Real.sqrt 2)⁻¹ / 20 * x ^ (11 / 100 : ℝ) ≤ G t := by
    intro t ht
    have ht0 : 0 ≤ t := by linarith [ht.1, hlo_pos]
    have htle : t ≤ x ^ (39 / 100 : ℝ) := ht.2
    exact pointwise_block_lower_c8w4z hx1 ht0 htle hH2
  have hmono := intervalIntegral.integral_mono_on hlo_le_hi hconst_int hG_int hpoint
  rw [intervalIntegral.integral_const] at hmono
  have hconstval : ((hi - lo) • (Real.cos 1 * (Real.sqrt 2)⁻¹ / 20 * x ^ (11 / 100 : ℝ)) : ℝ) =
      (Real.cos 1 * (Real.sqrt 2)⁻¹ / 20 * x ^ (11 / 100 : ℝ)) * (hi - lo) := by
    rw [smul_eq_mul]
    ring
  rw [hconstval] at hmono
  have hc1_nonneg : 0 ≤ Real.cos 1 * (Real.sqrt 2)⁻¹ / 20 * x ^ (11 / 100 : ℝ) := by
    apply mul_nonneg
    · apply div_nonneg
      · exact mul_nonneg Real.cos_one_pos.le (inv_nonneg.mpr (Real.sqrt_nonneg _))
      · norm_num
    · exact Real.rpow_nonneg hxpos.le _
  have hlen : hi / 2 ≤ hi - lo := by linarith [hlo_le_half]
  have hlenmul : (Real.cos 1 * (Real.sqrt 2)⁻¹ / 20 * x ^ (11 / 100 : ℝ)) * (hi / 2) ≤
      (Real.cos 1 * (Real.sqrt 2)⁻¹ / 20 * x ^ (11 / 100 : ℝ)) * (hi - lo) :=
    mul_le_mul_of_nonneg_left hlen hc1_nonneg
  have hpow12 : x ^ (11 / 100 : ℝ) * x ^ (39 / 100 : ℝ) = x ^ (1 / 2 : ℝ) := by
    rw [← Real.rpow_add hxpos]
    norm_num
  have hlowval : (Real.cos 1 * (Real.sqrt 2)⁻¹ / 20 * x ^ (11 / 100 : ℝ)) * (hi / 2) =
      Real.cos 1 * (Real.sqrt 2)⁻¹ / 40 * x ^ (1 / 2 : ℝ) := by
    rw [hidef]
    calc
      (Real.cos 1 * (Real.sqrt 2)⁻¹ / 20 * x ^ (11 / 100 : ℝ)) *
          (x ^ (39 / 100 : ℝ) / 2)
          = (Real.cos 1 * (Real.sqrt 2)⁻¹ / 40) *
              (x ^ (11 / 100 : ℝ) * x ^ (39 / 100 : ℝ)) := by ring
      _ = Real.cos 1 * (Real.sqrt 2)⁻¹ / 40 * x ^ (1 / 2 : ℝ) := by rw [hpow12]
  calc
    Real.cos 1 * (Real.sqrt 2)⁻¹ / 40 * x ^ (1 / 2 : ℝ)
        = (Real.cos 1 * (Real.sqrt 2)⁻¹ / 20 * x ^ (11 / 100 : ℝ)) * (hi / 2) := hlowval.symm
    _ ≤ (Real.cos 1 * (Real.sqrt 2)⁻¹ / 20 * x ^ (11 / 100 : ℝ)) * (hi - lo) := hlenmul
    _ ≤ ∫ t in lo..hi, G t := hmono

private theorem bad_tapered_c8w4z (x : ℝ) {k : ℕ} (hk : k ≠ 0) :
    (-1 : ℝ) ^ (0 : ℕ) * Decomp528a.tapered
      (⟨0, fun x n => Nat.ceil x ≤ n 0 ∧
          n 0 ≤ Nat.floor (x + x ^ (61 / 100 : ℝ) / 10),
        fun _ _ _ => (0 : ℝ), fun _ => (1 : ℝ)⟩ : Piece).trunc x k =
    Decomp528a.taper x k *
      (if Nat.ceil x ≤ k ∧ k ≤ Nat.floor (x + x ^ (61 / 100 : ℝ) / 10)
        then (1 : ℝ) else 0) := by
  simp only [pow_zero, one_mul, Decomp528a.tapered]
  rw [bad_trunc_c8w4z x hk]

theorem not_leaf_c2_second_term_region_mean_value :
    ¬ (type_of% @leaf_c2_second_term_region_mean_value) := by
  intro hleaf
  let ε : ℝ := 9 / 100
  have hε : 0 < ε := by norm_num [ε]
  have h4p : Thm4.Theorem4Paper := LeanLab.BHP1997.DecompC165b.section3_mean_values
  let base : Piece :=
    ⟨1, fun x n => (n 0).Prime ∧ lowCut x ≤ n 0 ∧ n 0 < topCut x,
      fun x n i => if i = (0 : Fin (1 + 1)) then (n 0 : ℝ) else (lowCut x : ℝ),
      fun _ => 1⟩
  let bad : Piece :=
    ⟨0, fun x n => Nat.ceil x ≤ n 0 ∧
        n 0 ≤ Nat.floor (x + x ^ (61 / 100 : ℝ) / 10),
      fun _ _ _ => (0 : ℝ), fun _ => (1 : ℝ)⟩
  let partner : Piece :=
    ⟨1, fun x n => n 0 = 1 ∧ Nat.ceil x ≤ n 1 ∧
        n 1 ≤ Nat.floor (x + x ^ (61 / 100 : ℝ) / 10),
      fun _ _ _ => (0 : ℝ), fun _ => (1 : ℝ)⟩
  let P : Fin (1 + 2) → Piece :=
    Fin.addCases (fun _ : Fin 1 => base) (fun t : Fin 2 => if t = 0 then bad else partner)
  have hdepth : ∀ i, (P i).j ≤ 6 := by
    intro i
    simp only [P]
    refine Fin.addCases (fun i => ?_) (fun t => ?_) i
    · rw [Fin.addCases_left]
      simp [base]
    · rw [Fin.addCases_right]
      fin_cases t
      · simp [bad]
      · simp [partner]
  have hgamma : ∀ i, ∀ᶠ x : ℝ in atTop, 1 ≤ (P i).γ x := by
    intro i
    simp only [P]
    refine Fin.addCases (fun i => ?_) (fun t => ?_) i
    · rw [Fin.addCases_left]
      simp [base]
    · rw [Fin.addCases_right]
      fin_cases t
      · simp [bad]
      · simp [partner]
  have hexact : ∀ᶠ x : ℝ in atTop, ∀ k ∈ Finset.Ioc ⌊x - referenceWidth x⌋₊ ⌊x⌋₊,
      lowerC2 x k - buchstabSum 4 (fun _ : Fin 4 → ℝ => False) lowerCut4 x k =
        ∑ i : Fin (1 + 2), (-1 : ℝ) ^ (P i).j * (P i).raw x k := by
    filter_upwards with x k hk
    have hk0 : k ≠ 0 := by
      have h := (Finset.mem_Ioc.mp hk).1
      omega
    have hsumzero : buchstabSum 4 (fun _ : Fin 4 → ℝ => False) lowerCut4 x k = 0 := by
      simp [buchstabSum]
    rw [hsumzero, sub_zero]
    have hbaseraw : base.raw x k = - lowerC2 x k := by
      simpa [base] using raw_prime_piece_eq_neg_lowerC2_c8w4z x hk0
    have hbadraw : bad.raw x k =
        if Nat.ceil x ≤ k ∧ k ≤ Nat.floor (x + x ^ (61 / 100 : ℝ) / 10)
          then (1 : ℝ) else 0 := by
      simpa [bad] using bad_raw_c8w4z x hk0
    have hpartnerraw : partner.raw x k =
        if Nat.ceil x ≤ k ∧ k ≤ Nat.floor (x + x ^ (61 / 100 : ℝ) / 10)
          then (1 : ℝ) else 0 := by
      simpa [partner] using partner_raw_c8w4z x hk0
    rw [Fin.sum_univ_add]
    simp only [P, Fin.addCases_left, Fin.addCases_right]
    rw [Fin.sum_univ_one]
    rw [Fin.sum_univ_two]
    have h10 : (1 : Fin 2) ≠ 0 := by decide
    have hbase_j : base.j = 1 := rfl
    have hbad_j : bad.j = 0 := rfl
    have hpartner_j : partner.j = 1 := rfl
    simp only [↓reduceIte, if_neg h10, hbase_j, hbad_j, hpartner_j, pow_zero, pow_one,
      one_mul, neg_one_mul, hbaseraw, hbadraw, hpartnerraw]
    ring
  set ibad : Fin (1 + 2) := Fin.natAdd 1 (0 : Fin 2) with hibaddef
  have hPbad : P ibad = bad := by
    change Fin.addCases (fun _ : Fin 1 => base)
      (fun t : Fin 2 => if t = 0 then bad else partner) (Fin.natAdd 1 (0 : Fin 2)) = bad
    rw [Fin.addCases_right]
    simp
  have hM := (hleaf (h4 := h4p) (ε := ε) (hε := hε) (w := (0 : ℝ))
    (D4 := fun _ : Fin 4 → ℝ => False) (hD4 := by intro a ha; exact ha.elim)
    (J := 1 + 2) (P := P) (hdepth := hdepth) (hgamma := hgamma) (hexact := hexact)) ibad
  rw [hPbad] at hM
  -- hM is MeanValue41 for the bad piece
  obtain ⟨C, X, hCX⟩ := hM 1 (by norm_num)
  have hF_eq : ∀ᶠ x : ℝ in atTop,
      ∀ k ∈ Finset.Ioc ⌊x / 2⌋₊ ⌊2 * x⌋₊,
        ((-1 : ℝ) ^ bad.j * Decomp528a.tapered bad.trunc x k) =
          Decomp528a.taper x k *
            (if Nat.ceil x ≤ k ∧ k ≤ Nat.floor (x + x ^ (61 / 100 : ℝ) / 10)
              then (1 : ℝ) else 0) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hxpos k hk
    have hk0 : k ≠ 0 := by
      have h := (Finset.mem_Ioc.mp hk).1
      omega
    have h := bad_tapered_c8w4z x hk0
    simpa [bad] using h
  let C' : ℝ := |C| + 1
  have hC'pos : 0 < C' := by positivity
  let C0 : ℝ := Real.cos 1 * (Real.sqrt 2)⁻¹ / 40
  have hC0pos : 0 < C0 := by
    have hcos : 0 < Real.cos 1 := Real.cos_one_pos
    have hsqrt : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    have hinv : 0 < (Real.sqrt 2)⁻¹ := inv_pos.mpr hsqrt
    dsimp [C0]
    positivity
  have hupper : ∀ᶠ x : ℝ in atTop,
      ∫ t in (Real.exp (Real.log x ^ (1 / 3 : ℝ)))..(x ^ (39 / 100 : ℝ)),
        ‖∑ k ∈ Finset.Ioc ⌊x / 2⌋₊ ⌊2 * x⌋₊,
            ((Decomp528a.taper x k *
              (if Nat.ceil x ≤ k ∧ k ≤ Nat.floor (x + x ^ (61 / 100 : ℝ) / 10)
                then (1 : ℝ) else 0) : ℝ) : ℂ) *
              (1 : DirichletCharacter ℂ 1) (k : ZMod 1) /
                (k : ℂ) ^ Thm4.half (1 * t)‖ ≤
        C' * x ^ (1 / 2 : ℝ) * (Real.log x)⁻¹ := by
    filter_upwards [eventually_ge_atTop X, hF_eq, eventually_ge_atTop (Real.exp 1),
      eventually_gt_atTop (0 : ℝ)] with x hxX hFeq hxexp hxpos
    have hlog1 : 1 ≤ Real.log x := by
      have h := Real.log_le_log (Real.exp_pos 1) hxexp
      simpa using h
    have hq : ((1 : ℕ) : ℝ) ≤ Real.log x ^ (1 : ℝ) := by
      rw [Real.rpow_one]
      simpa using hlog1
    have h := hCX x hxX 1 (by norm_num) hq (1 : DirichletCharacter ℂ 1) (1 : ℝ) (by simp)
    have hεval : (0.45 : ℝ) - 2 * ε / 3 = 39 / 100 := by norm_num [ε]
    rw [hεval] at h
    have hInt_eq :
        ∫ t in (Real.exp (Real.log x ^ (1 / 3 : ℝ)))..(x ^ (39 / 100 : ℝ)),
          ‖∑ k ∈ Finset.Ioc ⌊x / 2⌋₊ ⌊2 * x⌋₊,
              ((-1 : ℝ) ^ bad.j * Decomp528a.tapered bad.trunc x k : ℝ) *
                (1 : DirichletCharacter ℂ 1) (k : ZMod 1) /
                  (k : ℂ) ^ Thm4.half (1 * t)‖ =
        ∫ t in (Real.exp (Real.log x ^ (1 / 3 : ℝ)))..(x ^ (39 / 100 : ℝ)),
          ‖∑ k ∈ Finset.Ioc ⌊x / 2⌋₊ ⌊2 * x⌋₊,
              ((Decomp528a.taper x k *
                (if Nat.ceil x ≤ k ∧ k ≤ Nat.floor (x + x ^ (61 / 100 : ℝ) / 10)
                  then (1 : ℝ) else 0) : ℝ) : ℂ) *
                (1 : DirichletCharacter ℂ 1) (k : ZMod 1) /
                  (k : ℂ) ^ Thm4.half (1 * t)‖ := by
      apply intervalIntegral.integral_congr
      intro t _
      dsimp only
      congr 1
      apply Finset.sum_congr rfl
      intro k hk
      rw [hFeq k hk]
    calc
      ∫ t in (Real.exp (Real.log x ^ (1 / 3 : ℝ)))..(x ^ (39 / 100 : ℝ)),
          ‖∑ k ∈ Finset.Ioc ⌊x / 2⌋₊ ⌊2 * x⌋₊,
              ((Decomp528a.taper x k *
                (if Nat.ceil x ≤ k ∧ k ≤ Nat.floor (x + x ^ (61 / 100 : ℝ) / 10)
                  then (1 : ℝ) else 0) : ℝ) : ℂ) *
                (1 : DirichletCharacter ℂ 1) (k : ZMod 1) /
                  (k : ℂ) ^ Thm4.half (1 * t)‖
          = ∫ t in (Real.exp (Real.log x ^ (1 / 3 : ℝ)))..(x ^ (39 / 100 : ℝ)),
              ‖∑ k ∈ Finset.Ioc ⌊x / 2⌋₊ ⌊2 * x⌋₊,
                  ((-1 : ℝ) ^ bad.j * Decomp528a.tapered bad.trunc x k : ℝ) *
                    (1 : DirichletCharacter ℂ 1) (k : ZMod 1) /
                      (k : ℂ) ^ Thm4.half (1 * t)‖ := hInt_eq.symm
      _ ≤ C * x ^ (1 / 2 : ℝ) * (Real.log x) ^ (-(1 : ℝ)) := h
      _ ≤ C' * x ^ (1 / 2 : ℝ) * (Real.log x)⁻¹ := by
          have hClt : C ≤ C' := by
            have hleabs : C ≤ |C| := le_abs_self C
            dsimp [C']
            linarith
          have hpowpos : 0 ≤ x ^ (1 / 2 : ℝ) := Real.rpow_nonneg hxpos.le _
          have hlogpos : 0 < Real.log x := by linarith
          have hinvpos : 0 ≤ (Real.log x)⁻¹ := (inv_pos.mpr hlogpos).le
          have hrw : Real.log x ^ (-(1 : ℝ)) = (Real.log x)⁻¹ := by
            rw [Real.rpow_neg hlogpos.le, Real.rpow_one]
          rw [hrw]
          calc
            C * x ^ (1 / 2 : ℝ) * (Real.log x)⁻¹
                = C * (x ^ (1 / 2 : ℝ) * (Real.log x)⁻¹) := by ring
            _ ≤ C' * (x ^ (1 / 2 : ℝ) * (Real.log x)⁻¹) :=
                  mul_le_mul_of_nonneg_right hClt (mul_nonneg hpowpos hinvpos)
            _ = C' * x ^ (1 / 2 : ℝ) * (Real.log x)⁻¹ := by ring
  have hlog_big : ∀ᶠ x : ℝ in atTop, C' / C0 < Real.log x :=
    Real.tendsto_log_atTop.eventually_gt_atTop (C' / C0)
  have hall : ∀ᶠ x : ℝ in atTop,
      (Real.cos 1 * (Real.sqrt 2)⁻¹ / 40) * x ^ (1 / 2 : ℝ) ≤
        ∫ t in (Real.exp (Real.log x ^ (1 / 3 : ℝ)))..(x ^ (39 / 100 : ℝ)),
          ‖∑ k ∈ Finset.Ioc ⌊x / 2⌋₊ ⌊2 * x⌋₊,
              ((Decomp528a.taper x k *
                (if Nat.ceil x ≤ k ∧ k ≤ Nat.floor (x + x ^ (61 / 100 : ℝ) / 10)
                  then (1 : ℝ) else 0) : ℝ) : ℂ) *
                (1 : DirichletCharacter ℂ 1) (k : ZMod 1) /
                  (k : ℂ) ^ Thm4.half (1 * t)‖ ∧
      ∫ t in (Real.exp (Real.log x ^ (1 / 3 : ℝ)))..(x ^ (39 / 100 : ℝ)),
          ‖∑ k ∈ Finset.Ioc ⌊x / 2⌋₊ ⌊2 * x⌋₊,
              ((Decomp528a.taper x k *
                (if Nat.ceil x ≤ k ∧ k ≤ Nat.floor (x + x ^ (61 / 100 : ℝ) / 10)
                  then (1 : ℝ) else 0) : ℝ) : ℂ) *
                (1 : DirichletCharacter ℂ 1) (k : ZMod 1) /
                  (k : ℂ) ^ Thm4.half (1 * t)‖ ≤
        C' * x ^ (1 / 2 : ℝ) * (Real.log x)⁻¹ ∧
      C' / C0 < Real.log x ∧ 0 < x := by
    filter_upwards [taper_block_integral_lower_c8w4z, hupper, hlog_big,
      eventually_gt_atTop (0 : ℝ)] with x hlo hup hlog hxpos
    exact ⟨hlo, hup, hlog, hxpos⟩
  obtain ⟨x, hlo, hup, hlog, hxpos⟩ := hall.exists
  have hle : C0 * x ^ (1 / 2 : ℝ) ≤ C' * x ^ (1 / 2 : ℝ) * (Real.log x)⁻¹ :=
    hlo.trans hup
  have hxrpos : 0 < x ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hxpos _
  have hcancel : C0 ≤ C' * (Real.log x)⁻¹ := by
    have h' : C0 * x ^ (1 / 2 : ℝ) ≤ (C' * (Real.log x)⁻¹) * x ^ (1 / 2 : ℝ) := by
      calc
        C0 * x ^ (1 / 2 : ℝ) ≤ C' * x ^ (1 / 2 : ℝ) * (Real.log x)⁻¹ := hle
        _ = (C' * (Real.log x)⁻¹) * x ^ (1 / 2 : ℝ) := by ring
    exact le_of_mul_le_mul_right h' hxrpos
  have hlogpos : 0 < Real.log x := by
    have : 0 < C' / C0 := div_pos hC'pos hC0pos
    linarith
  rw [← div_eq_mul_inv] at hcancel
  have hmul := (le_div_iff₀ hlogpos).mp hcancel
  have hlt : C' < C0 * Real.log x := by
    have := mul_lt_mul_of_pos_left hlog hC0pos
    have heq : C0 * (C' / C0) = C' := by field_simp [hC0pos.ne']
    linarith
  linarith

end LeanLab.BHP1997.P02Buchstab.Task915

