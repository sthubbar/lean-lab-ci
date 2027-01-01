/-
Teräväinen, arXiv:1611.08585v2, Section 10.4, pages 40 to 43.
The prime estimate is split at the Vaughan cutoff and the primary modulus cutoff.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.Teravainen2016.P06MinorScales
import LeanLab.Teravainen2016.P06MinorVaughan
import LeanLab.Teravainen2016.Recut977_P06SemilinearMinorAux

open Finset ArithmeticFunction
open scoped Classical ArithmeticFunction.Moebius ArithmeticFunction.zeta

namespace LeanLab.Teravainen2016.P06

private noncomputable def recut977Cutoff (K : ℤ) (X : ℕ) : ℕ :=
  ⌊((K : ℝ) * X) ^ (1 / 3 : ℝ) / 2⌋₊

private def recut977Short (U : ℕ) (a : ℕ → ℝ) (m : ℕ) : ℝ :=
  if m ≤ U then a m else 0

private def recut977Long (U : ℕ) (a : ℕ → ℝ) (m : ℕ) : ℝ :=
  if m ≤ U then 0 else a m

/-- The product interval, the two residue tests and the additive phase of display 10.12. -/
private noncomputable def recut977Phase
    (K b : ℤ) (X j d : ℕ) (ξ : ℝ) (t : ℕ) : ℂ :=
  if K * (X : ℤ) ≤ (t : ℤ) ∧ (t : ℤ) < K * ((X + j : ℕ) : ℤ) ∧
      (t : ℤ) ≡ b [ZMOD K] ∧ (d : ℤ) ∣ (t : ℤ) - 1 then
    eC (ξ / (K : ℝ) * (t : ℝ))
  else 0

/-- The product sum in display 10.12 with the original two residues and the exact affine prefix. -/
private noncomputable def recut977Product
    (K b : ℤ) (X j d : ℕ) (ξ : ℝ) (a β : ℕ → ℝ) : ℂ :=
  let T := (K * ((X + j : ℕ) : ℤ) - 1).toNat
  ∑ m ∈ Icc 1 T, ∑ n ∈ Icc 1 (T / m),
    (↑(a m * β n) : ℂ) * recut977Phase K b X j d ξ (m * n)

private noncomputable def recut977CoeffBound (m : ℕ) : ℝ :=
  ((Nat.divisors m).card : ℝ) ^ 2 * (1 + Real.log m)

/-- The exact product sum over the filtered square of factor indices. -/
theorem recut977_product_pairs (K b : ℤ) (X j d : ℕ) (ξ : ℝ) (a β : ℕ → ℝ) :
    let T := (K * ((X + j : ℕ) : ℤ) - 1).toNat
    let I := Icc 1 T
    let F := recut977Phase K b X j d ξ
    recut977Product K b X j d ξ a β =
      ∑ p ∈ (I ×ˢ I).filter (fun p : ℕ × ℕ => p.1 * p.2 ≤ T),
        (↑(a p.1 * β p.2) : ℂ) * F (p.1 * p.2) := by
  intro T I F
  change (∑ m ∈ I, ∑ n ∈ Icc 1 (T / m), (↑(a m * β n) : ℂ) * F (m * n)) = _
  rw [sum_filter, sum_product]
  refine sum_congr rfl fun m hm => ?_
  rw [← sum_filter]
  refine sum_congr ?_ (fun _ _ => rfl)
  ext n
  have hm0 : 0 < m := (mem_Icc.mp hm).1
  simp only [mem_filter, I, mem_Icc]
  constructor
  · rintro ⟨hn, hnT⟩
    exact ⟨⟨hn, hnT.trans (Nat.div_le_self ..)⟩,
      by rwa [mul_comm, ← Nat.le_div_iff_mul_le hm0]⟩
  · rintro ⟨⟨hn, _⟩, hp⟩
    exact ⟨hn, (Nat.le_div_iff_mul_le hm0).2 (by simpa [mul_comm] using hp)⟩

/-- Transposing the factors retains the interval and congruences of display 10.12. -/
theorem recut977_product_swap (K b : ℤ) (X j d : ℕ) (ξ : ℝ) (a β : ℕ → ℝ) :
    recut977Product K b X j d ξ a β = recut977Product K b X j d ξ β a := by
  rw [recut977_product_pairs, recut977_product_pairs]
  apply sum_equiv (Equiv.prodComm ℕ ℕ)
  · intro p
    simp [and_assoc, and_left_comm, and_comm, mul_comm p.1 p.2]
  · intro p _
    simp [mul_comm p.1 p.2, mul_comm (a p.1) (β p.2)]

/-- The squared dyadic count on page 41 costs at most two powers of the base logarithm. -/
theorem recut977_log_count {X T : ℕ} (hX : 8 ≤ X) (hT : T ≤ 2 * X ^ 2) :
    ((Nat.log 2 T + 1 : ℕ) : ℝ) ^ 2 ≤ 100 * Real.log X ^ 2 := by
  have hx0 : (0 : ℝ) < X := by positivity
  have hx8 : (8 : ℝ) ≤ X := by exact_mod_cast hX
  have hlogTwo : Real.log 2 ≤ Real.log X := Real.log_le_log (by norm_num) (by linarith)
  have hlog : 1 ≤ Real.log X := by
    have h := Real.log_le_log (by norm_num : (0 : ℝ) < 8) hx8
    rw [show (8 : ℝ) = 2 ^ (3 : ℕ) by norm_num, Real.log_pow] at h
    norm_num at h
    linarith only [h, Real.log_two_gt_d9]
  have hcount : (Nat.log 2 T : ℝ) ≤ 6 * Real.log X := by
    by_cases hT0 : T = 0
    · simp [hT0]
      linarith
    have hp : (2 : ℝ) ^ Nat.log 2 T ≤ 2 * (X : ℝ) ^ 2 := by
      exact_mod_cast (Nat.pow_log_le_self 2 hT0).trans hT
    have h := Real.log_le_log (by positivity : 0 < (2 : ℝ) ^ Nat.log 2 T) hp
    rw [Real.log_pow, Real.log_mul (by norm_num) (by positivity), Real.log_pow] at h
    have hl := mul_le_mul_of_nonneg_left
      (show (1 / 2 : ℝ) ≤ Real.log 2 by linarith [Real.log_two_gt_d9])
      (Nat.cast_nonneg (Nat.log 2 T))
    norm_num at h hl
    linarith
  push_cast
  have h := pow_le_pow_left₀ (by positivity : 0 ≤ (Nat.log 2 T : ℝ) + 1)
    (show (Nat.log 2 T : ℝ) + 1 ≤ 10 * Real.log X by linarith) 2
  nlinarith only [h]

/-- LEAF: EASY. Section 10.4 page 41. The Vaughan cutoff is positive
and its cube lies strictly below the lower endpoint of the product interval. -/
theorem leaf_977_cutoff {K : ℤ} {X : ℕ} (hY : (8 : ℤ) ≤ K * (X : ℤ)) :
    let U := recut977Cutoff K X
    1 ≤ U ∧ (U : ℤ) ^ 3 < K * (X : ℤ) := by
  let Y : ℝ := (K : ℝ) * X
  have hYr : 8 ≤ Y := by
    simpa only [Y, Int.cast_mul, Int.cast_natCast, Int.cast_ofNat] using
      (Int.cast_le (R := ℝ)).mpr hY
  have hY0 : 0 ≤ Y := by linarith
  have hroot : 2 ≤ Y ^ (1 / 3 : ℝ) := by
    have h := Real.rpow_le_rpow (by norm_num : (0 : ℝ) ≤ 8) hYr
      (by norm_num : (0 : ℝ) ≤ 1 / 3)
    have heq : (8 : ℝ) ^ (1 / 3 : ℝ) = 2 := by
      rw [show (8 : ℝ) = (2 : ℝ) ^ (3 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
      norm_num
    rwa [heq] at h
  have hcube : (Y ^ (1 / 3 : ℝ)) ^ (3 : ℕ) = Y := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hY0]
    norm_num
  have hU : (recut977Cutoff K X : ℝ) ≤ Y ^ (1 / 3 : ℝ) / 2 :=
    Nat.floor_le (by positivity)
  refine ⟨Nat.le_floor (by norm_num; linarith), ?_⟩
  have hlt : (recut977Cutoff K X : ℝ) < Y ^ (1 / 3 : ℝ) := by linarith
  have := pow_lt_pow_left₀ hlt (Nat.cast_nonneg _) (by decide : (3 : ℕ) ≠ 0)
  rw [hcube] at this
  apply (Int.cast_lt (R := ℝ)).mp
  push_cast
  exact this

/-- LEAF: EASY. Section 10.4 page 41, between displays 10.11 and 10.12.
The prime-power prefix splits into two short sums and two sums with both factors above the cutoff.
The middle convolution has support up to the square of the cutoff.
Vaughan's identity is Iwaniec and Kowalski, Analytic Number Theory, AMS Colloquium
Publications 53, 2004, Proposition 13.4. -/
theorem leaf_977_vaughan
    {K b : ℤ} (hK : 0 < K) (hb : 0 ≤ b) (hbK : b < K)
    (X j d U : ℕ) (hU : 1 ≤ U) (hUcube : (U : ℤ) ^ 3 < K * (X : ℤ)) (ξ : ℝ) :
    let a := fun m => (HeathBrown1985.muLe U * HeathBrown1985.lamLe U) m
    let P := recut977Product K b X j d ξ
    semArcMangoldtPrefix K b X (fun m => eC (ξ * m)) d j =
      eC (-ξ * (b : ℝ) / (K : ℝ)) *
        (P (HeathBrown1985.muLe U) (fun n => Real.log n) -
         P (recut977Short U a) (ζ : ArithmeticFunction ℝ) -
         P (recut977Long U a) (recut977Long U (ζ : ArithmeticFunction ℝ)) -
         P (HeathBrown1985.dGt U) (HeathBrown1985.lamGt U)) := by
  intro a P
  have hUle : (1 : ℤ) ≤ U := by exact_mod_cast hU
  have hUc : (U : ℤ) ≤ (U : ℤ) ^ 3 := by
    have h := pow_le_pow_right₀ hUle (by decide : 1 ≤ (3 : ℕ))
    simpa only [pow_one] using h
  rw [semArcMangoldtPrefix_eq_vaughan_products hK hb hbK X d j U U hU
    (hUc.trans_lt hUcube) ξ]
  change _ * (P (HeathBrown1985.muLe U) (fun n => Real.log n) -
    P a (ζ : ArithmeticFunction ℝ) -
    P (HeathBrown1985.dGt U) (HeathBrown1985.lamGt U)) = _
  have hadd : P a (ζ : ArithmeticFunction ℝ) =
      P (recut977Short U a) (ζ : ArithmeticFunction ℝ) +
      P (recut977Long U a) (ζ : ArithmeticFunction ℝ) := by
    simp only [P, recut977Product, ← sum_add_distrib]
    exact sum_congr rfl fun m _ => sum_congr rfl fun n _ => by
      by_cases h : m ≤ U <;> simp [recut977Short, recut977Long, h]
  have hclip : P (recut977Long U a) (ζ : ArithmeticFunction ℝ) =
      P (recut977Long U a) (recut977Long U (ζ : ArithmeticFunction ℝ)) := by
    simp only [P, recut977Product]
    refine sum_congr rfl fun m _ => sum_congr rfl fun n _ => ?_
    by_cases hm : m ≤ U
    · simp [recut977Long, hm]
    by_cases hn : n ≤ U
    · by_cases hcut : U * U < m
      · have hzero : a m = 0 := (vaughan_middle_coefficient U U m).2 hcut
        simp only [recut977Long, ite_eq_right hm, hzero, zero_mul, Complex.ofReal_zero]
      have hprod : m * n ≤ U ^ 3 := by
        simpa only [pow_succ, pow_zero, one_mul] using
          Nat.mul_le_mul (le_of_not_gt hcut) hn
      have hprodZ : (↑(m * n) : ℤ) ≤ (U : ℤ) ^ 3 := by exact_mod_cast hprod
      have hlo : ¬ K * (X : ℤ) ≤ (↑(m * n) : ℤ) :=
        not_le.mpr (hprodZ.trans_lt hUcube)
      simp only [recut977Phase, hlo, false_and, ite_false, mul_zero]
    · simp [recut977Long, hn]
  rw [hadd, hclip]
  ring


private theorem recut977_product_eq_pref_diff_m8v3q {K b : ℤ} {X j d : ℕ} (hK : 0 < K) (hX8 : 8 ≤ X) (hj : j ≤ X) (ξ : ℝ) (a : ℕ → ℝ) (haU : ∀ m, recut977Cutoff K X < m → a m = 0) : recut977Product K b X j d ξ a (fun _ => (1 : ℝ)) = (∑ m ∈ Icc 1 (recut977Cutoff K X), (a m : ℂ) * ∑ n ∈ Icc 1 (((K * ((X + j : ℕ) : ℤ) - 1).toNat) / m), if ((m * n : ℕ) : ℤ) ≡ b [ZMOD K] ∧ (d : ℤ) ∣ ((m * n : ℕ) : ℤ) - 1 then eC ((ξ / (K : ℝ)) * ((m * n : ℕ) : ℝ)) else 0) - (∑ m ∈ Icc 1 (recut977Cutoff K X), (a m : ℂ) * ∑ n ∈ Icc 1 (((K * (X : ℤ) - 1).toNat) / m), if ((m * n : ℕ) : ℤ) ≡ b [ZMOD K] ∧ (d : ℤ) ∣ ((m * n : ℕ) : ℤ) - 1 then eC ((ξ / (K : ℝ)) * ((m * n : ℕ) : ℝ)) else 0) := by
  let T1 : ℕ := (K * ((X + j : ℕ) : ℤ) - 1).toNat
  let T0 : ℕ := (K * (X : ℤ) - 1).toNat
  let U : ℕ := recut977Cutoff K X
  let Mmax : ℕ := max U T1
  let G : ℕ → ℕ → ℂ := fun m n =>
    if ((m * n : ℕ) : ℤ) ≡ b [ZMOD K] ∧ (d : ℤ) ∣ ((m * n : ℕ) : ℤ) - 1 then eC ((ξ / (K : ℝ)) * ((m * n : ℕ) : ℝ)) else 0
  have hprod1 : recut977Product K b X j d ξ a (fun _ => (1 : ℝ)) =
      ∑ m ∈ Icc 1 T1, (a m : ℂ) * ∑ n ∈ Icc 1 (T1 / m),
        recut977Phase K b X j d ξ (m * n) := by
    unfold recut977Product
    dsimp only [T1]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    simp
  have hprod2 : (∑ m ∈ Icc 1 T1, (a m : ℂ) * ∑ n ∈ Icc 1 (T1 / m),
        recut977Phase K b X j d ξ (m * n)) =
      ∑ m ∈ Icc 1 Mmax, (a m : ℂ) * ∑ n ∈ Icc 1 (T1 / m),
        recut977Phase K b X j d ξ (m * n) := by
    refine Finset.sum_subset (Finset.Icc_subset_Icc_right (le_max_right U T1)) ?_
    intro m hmM hmNot
    have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hmM).1
    have hmMle : m ≤ Mmax := (Finset.mem_Icc.mp hmM).2
    have hmgt : T1 < m := by
      have : ¬ m ≤ T1 := fun hle => hmNot (Finset.mem_Icc.mpr ⟨hm1, hle⟩)
      omega
    have hdiv0 : T1 / m = 0 := Nat.div_eq_of_lt hmgt
    simp [hdiv0]
  have hprefT1 : (∑ m ∈ Icc 1 U, (a m : ℂ) * ∑ n ∈ Icc 1 (T1 / m), G m n) =
      ∑ m ∈ Icc 1 Mmax, (a m : ℂ) * ∑ n ∈ Icc 1 (T1 / m), G m n := by
    refine Finset.sum_subset (Finset.Icc_subset_Icc_right (le_max_left U T1)) ?_
    intro m hmM hmNot
    have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hmM).1
    have hmgt : U < m := by
      have : ¬ m ≤ U := fun hle => hmNot (Finset.mem_Icc.mpr ⟨hm1, hle⟩)
      omega
    simp [haU m hmgt]
  have hprefT0 : (∑ m ∈ Icc 1 U, (a m : ℂ) * ∑ n ∈ Icc 1 (T0 / m), G m n) =
      ∑ m ∈ Icc 1 Mmax, (a m : ℂ) * ∑ n ∈ Icc 1 (T0 / m), G m n := by
    refine Finset.sum_subset (Finset.Icc_subset_Icc_right (le_max_left U T1)) ?_
    intro m hmM hmNot
    have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hmM).1
    have hmgt : U < m := by
      have : ¬ m ≤ U := fun hle => hmNot (Finset.mem_Icc.mpr ⟨hm1, hle⟩)
      omega
    simp [haU m hmgt]
  have hMmax_eq :
      (∑ m ∈ Icc 1 Mmax, (a m : ℂ) * ∑ n ∈ Icc 1 (T1 / m),
          recut977Phase K b X j d ξ (m * n))
      = (∑ m ∈ Icc 1 Mmax, (a m : ℂ) * ∑ n ∈ Icc 1 (T1 / m), G m n) -
        (∑ m ∈ Icc 1 Mmax, (a m : ℂ) * ∑ n ∈ Icc 1 (T0 / m), G m n) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun m hm => ?_
    have hm0 : 0 < m := (Finset.mem_Icc.mp hm).1
    have hinner : (∑ n ∈ Icc 1 (T1 / m), recut977Phase K b X j d ξ (m * n)) =
        (∑ n ∈ Icc 1 (T1 / m),
          if ((m * n : ℕ) : ℤ) ≡ b [ZMOD K] ∧ (d : ℤ) ∣ ((m * n : ℕ) : ℤ) - 1
            then eC ((ξ / (K : ℝ)) * ((m * n : ℕ) : ℝ)) else 0) -
        (∑ n ∈ Icc 1 (T0 / m),
          if ((m * n : ℕ) : ℤ) ≡ b [ZMOD K] ∧ (d : ℤ) ∣ ((m * n : ℕ) : ℤ) - 1
            then eC ((ξ / (K : ℝ)) * ((m * n : ℕ) : ℝ)) else 0) := by
      simpa only [recut977Phase] using
        (recut977_inner_phase_split_m8v3q (K := K) (b := b) (X := X) (j := j)
          (d := d) (m := m) hK hX8 hj hm0 ξ)
    dsimp only [G, T1, T0]
    rw [hinner]
    ring
  calc
    recut977Product K b X j d ξ a (fun _ => (1 : ℝ)) =
        ∑ m ∈ Icc 1 T1, (a m : ℂ) * ∑ n ∈ Icc 1 (T1 / m),
          recut977Phase K b X j d ξ (m * n) := hprod1
    _ = ∑ m ∈ Icc 1 Mmax, (a m : ℂ) * ∑ n ∈ Icc 1 (T1 / m),
          recut977Phase K b X j d ξ (m * n) := hprod2
    _ = (∑ m ∈ Icc 1 Mmax, (a m : ℂ) * ∑ n ∈ Icc 1 (T1 / m), G m n) -
        (∑ m ∈ Icc 1 Mmax, (a m : ℂ) * ∑ n ∈ Icc 1 (T0 / m), G m n) := hMmax_eq
    _ = (∑ m ∈ Icc 1 U, (a m : ℂ) * ∑ n ∈ Icc 1 (T1 / m), G m n) -
        (∑ m ∈ Icc 1 U, (a m : ℂ) * ∑ n ∈ Icc 1 (T0 / m), G m n) := by
      rw [← hprefT1, ← hprefT0]
private theorem recut977_unweighted_bound_m8v3q (s : ℕ) {QL : ℕ} (hQL : 1 ≤ QL) {W : ℤ} (hW : 0 < W) {X : ℕ} (hX8 : 8 ≤ X) (hlogX2 : 2 ≤ Real.log (X : ℝ)) {ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1 / 100) {b : ℤ} (hb : 0 ≤ b) (hbK : b < (QL : ℤ) * W) (hbKcop : IsCoprime b ((QL : ℤ) * W)) {j : ℕ} (hj : j ≤ X) (a : ℕ → ℝ) (ha : ∀ m, |a m| ≤ recut977CoeffBound m) (haU : ∀ m, recut977Cutoff ((QL : ℤ) * W) X < m → a m = 0) (hUleX : recut977Cutoff ((QL : ℤ) * W) X ≤ X) {ξb : ℝ} {p : ℤ} {q : ℕ} (hq : 1 ≤ q) (hp : IsCoprime p (q : ℤ)) (hξ : |ξb - (p : ℝ) / (q : ℝ)| ≤ 1 / (q : ℝ) ^ 2) (hqlo : Real.log ((2 * X : ℕ) : ℝ) ^ (1029 + 2 * s) ≤ (q : ℝ)) (hqhi : (q : ℝ) ≤ ((2 * X : ℕ) : ℝ) / Real.log ((2 * X : ℕ) : ℝ) ^ (1029 + 2 * s)) (hUD : ((recut977Cutoff ((QL : ℤ) * W) X * ⌊(X : ℝ) ^ ((3 : ℝ) / 7 - 10 * ε)⌋₊ : ℕ) : ℝ) ≤ ((2 * X : ℕ) : ℝ) / Real.log ((2 * X : ℕ) : ℝ) ^ (1029 + 2 * s)) : ∑ d ∈ semArcModuli ((QL : ℤ) * W) X (3 / 7 - 10 * ε) (3 + ε), ‖recut977Product ((QL : ℤ) * W) b X j d ξb a (fun _ => (1 : ℝ))‖ ≤ 2 ^ 523 * (X : ℝ) / Real.log (X : ℝ) ^ s := by
  let K : ℤ := (QL : ℤ) * W
  let U : ℕ := recut977Cutoff K X
  let D : ℕ := ⌊(X : ℝ) ^ ((3 : ℝ) / 7 - 10 * ε)⌋₊
  let T1 : ℕ := (K * ((X + j : ℕ) : ℤ) - 1).toNat
  let T0 : ℕ := (K * (X : ℤ) - 1).toNat
  have hKpos : 0 < K := by
    dsimp [K]
    exact mul_pos (by exact_mod_cast hQL) hW
  have hKnat : K = ((QL * W.natAbs : ℕ) : ℤ) := by
    dsimp [K]
    have hWabs : (W.natAbs : ℤ) = W := by rw [Int.natAbs_of_nonneg hW.le]
    rw [hWabs]
  have haUK : ∀ m, recut977Cutoff K X < m → a m = 0 := by simpa [K] using haU
  have hT1bound : T1 ≤ 2 * (QL * W.natAbs) * X := by
    have hnonneg : (0 : ℤ) ≤ K * ((X + j : ℕ) : ℤ) - 1 := by
      have hX1 : (1 : ℤ) ≤ (X : ℤ) := by exact_mod_cast (show 1 ≤ X by omega)
      have hK1 : (1 : ℤ) ≤ K := by omega
      have hj0 : (0 : ℤ) ≤ (j : ℤ) := Int.natCast_nonneg j
      push_cast
      have hKX : (1 : ℤ) ≤ K * (X : ℤ) := by
        calc (1 : ℤ) = 1 * 1 := by ring
          _ ≤ K * (X : ℤ) := mul_le_mul hK1 hX1 (by norm_num) (by omega)
      have hKj : (0 : ℤ) ≤ K * (j : ℤ) := mul_nonneg hKpos.le hj0
      have hXj : K * ((X : ℤ) + (j : ℤ)) = K * (X : ℤ) + K * (j : ℤ) := by ring
      linarith
    have hcast : (T1 : ℤ) = K * ((X + j : ℕ) : ℤ) - 1 := by
      dsimp [T1]; exact Int.toNat_of_nonneg hnonneg
    have hleZ : (T1 : ℤ) ≤ (((2 * (QL * W.natAbs) * X : ℕ)) : ℤ) := by
      have hR : (((2 * (QL * W.natAbs) * X : ℕ)) : ℤ) =
          2 * ((QL * W.natAbs : ℕ) : ℤ) * (X : ℤ) := by push_cast; ring
      rw [hcast, hKnat, hR, Nat.cast_add]
      have hjZ : (j : ℤ) ≤ (X : ℤ) := by exact_mod_cast hj
      have hX0 : (0 : ℤ) ≤ (X : ℤ) := by positivity
      have hA0 : (0 : ℤ) ≤ ((QL * W.natAbs : ℕ) : ℤ) := by positivity
      have hAj : ((QL * W.natAbs : ℕ) : ℤ) * (j : ℤ) ≤
          ((QL * W.natAbs : ℕ) : ℤ) * (X : ℤ) :=
        mul_le_mul_of_nonneg_left hjZ hA0
      have hAX : (0 : ℤ) ≤ ((QL * W.natAbs : ℕ) : ℤ) * (X : ℤ) :=
        mul_nonneg hA0 hX0
      nlinarith only [hAj, hAX]
    exact_mod_cast hleZ
  have hT0bound : T0 ≤ 2 * (QL * W.natAbs) * X := by
    have hnonneg : (0 : ℤ) ≤ K * (X : ℤ) - 1 := by
      have hX1 : (1 : ℤ) ≤ (X : ℤ) := by exact_mod_cast (show 1 ≤ X by omega)
      have hK1 : (1 : ℤ) ≤ K := by omega
      have hKX : (1 : ℤ) ≤ K * (X : ℤ) := by
        calc (1 : ℤ) = 1 * 1 := by ring
          _ ≤ K * (X : ℤ) := mul_le_mul hK1 hX1 (by norm_num) (by omega)
      linarith
    have hcast : (T0 : ℤ) = K * (X : ℤ) - 1 := by
      dsimp [T0]; exact Int.toNat_of_nonneg hnonneg
    have hleZ : (T0 : ℤ) ≤ (((2 * (QL * W.natAbs) * X : ℕ)) : ℤ) := by
      have hR : (((2 * (QL * W.natAbs) * X : ℕ)) : ℤ) =
          2 * ((QL * W.natAbs : ℕ) : ℤ) * (X : ℤ) := by push_cast; ring
      rw [hcast, hKnat, hR]
      have hX0 : (0 : ℤ) ≤ (X : ℤ) := by positivity
      have hA0 : (0 : ℤ) ≤ ((QL * W.natAbs : ℕ) : ℤ) := by positivity
      have hmul : (0 : ℤ) ≤ ((QL * W.natAbs : ℕ) : ℤ) * (X : ℤ) := mul_nonneg hA0 hX0
      nlinarith only [hmul]
    exact_mod_cast hleZ
  have hprefT1 := recut977_pref_bound_m8v3q s hQL hW hX8 hlogX2 hε hε' hb hbK hbKcop a
    (by simpa [recut977CoeffBound] using ha)
    (by simpa [recut977Cutoff] using haU)
    (by simpa [recut977Cutoff] using hUleX)
    hq hp hξ hqlo hqhi (by simpa [recut977Cutoff] using hUD) T1 hT1bound
  have hprefT0 := recut977_pref_bound_m8v3q s hQL hW hX8 hlogX2 hε hε' hb hbK hbKcop a
    (by simpa [recut977CoeffBound] using ha)
    (by simpa [recut977Cutoff] using haU)
    (by simpa [recut977Cutoff] using hUleX)
    hq hp hξ hqlo hqhi (by simpa [recut977Cutoff] using hUD) T0 hT0bound
  have hKreal : (K : ℝ) = (QL : ℝ) * (W : ℝ) := by
    dsimp [K]; push_cast; ring
  have hprefT1' : (∑ d ∈ semArcModuli K X (3 / 7 - 10 * ε) (3 + ε),
      ‖∑ m ∈ Icc 1 U, (a m : ℂ) * ∑ n ∈ Icc 1 (T1 / m),
        if ((m * n : ℕ) : ℤ) ≡ b [ZMOD K] ∧ (d : ℤ) ∣ ((m * n : ℕ) : ℤ) - 1 then eC ((ξb / (K : ℝ)) * ((m * n : ℕ) : ℝ)) else 0‖) ≤
      2 ^ 522 * (X : ℝ) / Real.log (X : ℝ) ^ s := by
    simpa [K, U, D, T1, hKreal, recut977Cutoff] using hprefT1
  have hprefT0' : (∑ d ∈ semArcModuli K X (3 / 7 - 10 * ε) (3 + ε),
      ‖∑ m ∈ Icc 1 U, (a m : ℂ) * ∑ n ∈ Icc 1 (T0 / m),
        if ((m * n : ℕ) : ℤ) ≡ b [ZMOD K] ∧ (d : ℤ) ∣ ((m * n : ℕ) : ℤ) - 1 then eC ((ξb / (K : ℝ)) * ((m * n : ℕ) : ℝ)) else 0‖) ≤
      2 ^ 522 * (X : ℝ) / Real.log (X : ℝ) ^ s := by
    simpa [K, U, D, T0, hKreal, recut977Cutoff] using hprefT0
  have hgoal : (∑ d ∈ semArcModuli ((QL : ℤ) * W) X (3 / 7 - 10 * ε) (3 + ε),
      ‖recut977Product ((QL : ℤ) * W) b X j d ξb a (fun _ => (1 : ℝ))‖) =
      ∑ d ∈ semArcModuli K X (3 / 7 - 10 * ε) (3 + ε),
        ‖recut977Product K b X j d ξb a (fun _ => (1 : ℝ))‖ := by
    simp only [K]
  rw [hgoal]
  calc
    ∑ d ∈ semArcModuli K X (3 / 7 - 10 * ε) (3 + ε),
      ‖recut977Product K b X j d ξb a (fun _ => (1 : ℝ))‖
      ≤ ∑ d ∈ semArcModuli K X (3 / 7 - 10 * ε) (3 + ε),
          (‖∑ m ∈ Icc 1 U, (a m : ℂ) * ∑ n ∈ Icc 1 (T1 / m),
              if ((m * n : ℕ) : ℤ) ≡ b [ZMOD K] ∧ (d : ℤ) ∣ ((m * n : ℕ) : ℤ) - 1 then eC ((ξb / (K : ℝ)) * ((m * n : ℕ) : ℝ)) else 0‖ +
           ‖∑ m ∈ Icc 1 U, (a m : ℂ) * ∑ n ∈ Icc 1 (T0 / m),
              if ((m * n : ℕ) : ℤ) ≡ b [ZMOD K] ∧ (d : ℤ) ∣ ((m * n : ℕ) : ℤ) - 1 then eC ((ξb / (K : ℝ)) * ((m * n : ℕ) : ℝ)) else 0‖) := by
      refine Finset.sum_le_sum fun d _ => ?_
      rw [recut977_product_eq_pref_diff_m8v3q hKpos hX8 hj ξb a haUK]
      exact norm_sub_le _ _
    _ = (∑ d ∈ semArcModuli K X (3 / 7 - 10 * ε) (3 + ε),
          ‖∑ m ∈ Icc 1 U, (a m : ℂ) * ∑ n ∈ Icc 1 (T1 / m),
              if ((m * n : ℕ) : ℤ) ≡ b [ZMOD K] ∧ (d : ℤ) ∣ ((m * n : ℕ) : ℤ) - 1 then eC ((ξb / (K : ℝ)) * ((m * n : ℕ) : ℝ)) else 0‖) +
        (∑ d ∈ semArcModuli K X (3 / 7 - 10 * ε) (3 + ε),
          ‖∑ m ∈ Icc 1 U, (a m : ℂ) * ∑ n ∈ Icc 1 (T0 / m),
              if ((m * n : ℕ) : ℤ) ≡ b [ZMOD K] ∧ (d : ℤ) ∣ ((m * n : ℕ) : ℤ) - 1 then eC ((ξb / (K : ℝ)) * ((m * n : ℕ) : ℝ)) else 0‖) := by
      rw [Finset.sum_add_distrib]
    _ ≤ 2 ^ 522 * (X : ℝ) / Real.log (X : ℝ) ^ s +
        2 ^ 522 * (X : ℝ) / Real.log (X : ℝ) ^ s := add_le_add hprefT1' hprefT0'
    _ = 2 ^ 523 * (X : ℝ) / Real.log (X : ℝ) ^ s := by
      have h2 : (2 : ℝ) ^ 523 = (2 : ℝ) ^ 522 * 2 := by
        rw [show (523 : ℕ) = 522 + 1 by norm_num]
        exact pow_succ (2 : ℝ) 522
      rw [h2]
      ring
private theorem recut977_weighted_identity_m8v3q {K b : ℤ} {X j d : ℕ} {P : ℝ} (hP : 1 < P) (hK : 0 < K) (hX8 : 8 ≤ X) (hj : j ≤ X) (ξ : ℝ) (a : ℕ → ℝ) : recut977Product K b X j d ξ a (fun n => Real.log (n : ℝ)) = (∑ s ∈ Icc 1 ((K * ((X + j : ℕ) : ℤ) - 1).toNat), ((∑ m ∈ s.divisors, (a m : ℂ)) * recut977Phase K b X j d ξ s) * ((Real.log (s : ℝ) : ℝ) : ℂ)) - ((Real.log P : ℝ) : ℂ) * recut977Product K b X j d ξ (fun m => a m * (Real.log (m : ℝ) / Real.log P)) (fun _ => (1 : ℝ)) := by
  let T : ℕ := (K * ((X + j : ℕ) : ℤ) - 1).toNat
  have hX1 : (1 : ℤ) ≤ (X : ℤ) := by exact_mod_cast (show 1 ≤ X by omega)
  have hK1 : (1 : ℤ) ≤ K := by omega
  have hX8I : (8 : ℤ) ≤ (X : ℤ) := by exact_mod_cast hX8
  have hKX : (8 : ℤ) ≤ K * (X : ℤ) := by
    calc (8 : ℤ) = 1 * 8 := by ring
      _ ≤ K * (X : ℤ) := mul_le_mul hK1 hX8I (by norm_num) (by omega)
  have hj0 : (0 : ℤ) ≤ K * (j : ℤ) := mul_nonneg hK.le (Int.natCast_nonneg j)
  have hXj : K * ((X + j : ℕ) : ℤ) = K * (X : ℤ) + K * (j : ℤ) := by push_cast; ring
  have hTpos : 1 ≤ T := by
    have hnonneg : (1 : ℤ) ≤ K * ((X + j : ℕ) : ℤ) - 1 := by linarith
    have hcast : (T : ℤ) = K * ((X + j : ℕ) : ℤ) - 1 := by
      dsimp [T]
      have h0' : (0 : ℤ) ≤ K * (X : ℤ) + K * (j : ℤ) - 1 := by linarith
      have hdist : K * ((X : ℤ) + (j : ℤ)) = K * (X : ℤ) + K * (j : ℤ) := by ring
      rw [hdist]
      exact Int.toNat_of_nonneg h0'
    have hleZ : (1 : ℤ) ≤ (T : ℤ) := by rw [hcast]; exact hnonneg
    exact_mod_cast hleZ
  let I : Finset ℕ := Icc 1 T
  let Pairs : Finset (ℕ × ℕ) := (I ×ˢ I).filter (fun p : ℕ × ℕ => p.1 * p.2 ≤ T)
  let F : ℕ → ℂ := fun t => recut977Phase K b X j d ξ t
  let ap : ℕ → ℝ := fun m => a m * (Real.log (m : ℝ) / Real.log P)
  have hPne : (Real.log P : ℂ) ≠ 0 := by
    have hlr : 0 < Real.log P := Real.log_pos (by linarith)
    exact_mod_cast hlr.ne'
  have hw := recut977_product_pairs K b X j d ξ a (fun n => Real.log (n : ℝ))
  have hp := recut977_product_pairs K b X j d ξ ap (fun _ => (1 : ℝ))
  -- fiberwise LP identity
  have hLP_fiber :
      (∑ s ∈ I, ((∑ m ∈ s.divisors, (a m : ℂ)) * F s) * ((Real.log (s : ℝ) : ℝ) : ℂ))
      = ∑ p ∈ Pairs, (a p.1 : ℂ) * F (p.1 * p.2) * ((Real.log ((p.1 * p.2 : ℕ) : ℝ) : ℝ) : ℂ) := by
    have hmap : ∀ p ∈ Pairs, p.1 * p.2 ∈ I := by
      intro p hp
      obtain ⟨hpI, hpT⟩ := Finset.mem_filter.mp hp
      obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hpI
      have h1 : 1 ≤ p.1 := (Finset.mem_Icc.mp hp1).1
      have h2 : 1 ≤ p.2 := (Finset.mem_Icc.mp hp2).1
      exact Finset.mem_Icc.mpr ⟨by simpa using Nat.mul_le_mul h1 h2, hpT⟩
    have hfiber_sum : ∀ s ∈ I,
        (∑ p ∈ Pairs.filter (fun p : ℕ × ℕ => p.1 * p.2 = s), (a p.1 : ℂ))
        = ∑ m ∈ s.divisors, (a m : ℂ) := by
      intro s hs
      have hsI := Finset.mem_Icc.mp hs
      have hs0 : s ≠ 0 := by omega
      refine Finset.sum_bij (fun (p : ℕ × ℕ) _ => p.1) ?_ ?_ ?_ ?_
      · intro p hp
        have hp' := Finset.mem_filter.mp hp
        have hpS := Finset.mem_filter.mp hp'.1
        have hpI := Finset.mem_product.mp hpS.1
        have hp1 : 1 ≤ p.1 := (Finset.mem_Icc.mp hpI.1).1
        exact Nat.mem_divisors.mpr ⟨⟨p.2, hp'.2.symm⟩, hs0⟩
      · intro p hp q hq hpq
        have hp' := Finset.mem_filter.mp hp
        have hq' := Finset.mem_filter.mp hq
        have hpS := Finset.mem_filter.mp hp'.1
        have hpI := Finset.mem_product.mp hpS.1
        have hp1pos : 0 < p.1 := (Finset.mem_Icc.mp hpI.1).1
        have heq : p.1 * p.2 = p.1 * q.2 := by rw [hp'.2, hpq, hq'.2]
        exact Prod.ext hpq (Nat.mul_left_cancel hp1pos heq)
      · intro m hm
        have hmd := Nat.mem_divisors.mp hm
        have hmpos : 0 < m := Nat.pos_of_mem_divisors hm
        let n := s / m
        have hmn : m * n = s := Nat.mul_div_cancel' hmd.1
        have hnpos : 0 < n := by
          by_contra hn
          have hn0 : n = 0 := Nat.eq_zero_of_not_pos hn
          rw [hn0, mul_zero] at hmn
          exact hs0 hmn.symm
        have hnle : n ≤ T := by
          have hns : n ≤ s := by
            calc n = s / m := rfl
              _ ≤ s := Nat.div_le_self s m
          omega
        have hmT : m ≤ T := by
          have hms : m ≤ s := Nat.divisor_le hm
          omega
        refine ⟨(m, n), ?_, rfl⟩
        refine Finset.mem_filter.mpr ⟨?_, hmn⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨hmpos, hmT⟩,
          Finset.mem_Icc.mpr ⟨hnpos, hnle⟩⟩, ?_⟩
        simpa [hmn] using hsI.2
      · intro p _
        rfl
    have hfib := Finset.sum_fiberwise_of_maps_to (s := Pairs)
      (f := fun p : ℕ × ℕ => (a p.1 : ℂ) * F (p.1 * p.2) *
        ((Real.log ((p.1 * p.2 : ℕ) : ℝ) : ℝ) : ℂ)) hmap
    rw [← hfib]
    refine Finset.sum_congr rfl fun s hs => ?_
    calc
      ((∑ m ∈ s.divisors, (a m : ℂ)) * F s) * ((Real.log (s : ℝ) : ℝ) : ℂ)
        = ((∑ p ∈ Pairs.filter (fun p : ℕ × ℕ => p.1 * p.2 = s), (a p.1 : ℂ)) * F s) *
            ((Real.log (s : ℝ) : ℝ) : ℂ) := by rw [hfiber_sum s hs]
      _ = ∑ p ∈ Pairs.filter (fun p : ℕ × ℕ => p.1 * p.2 = s),
            (a p.1 : ℂ) * F (p.1 * p.2) * ((Real.log ((p.1 * p.2 : ℕ) : ℝ) : ℝ) : ℂ) := by
        rw [Finset.sum_mul, Finset.sum_mul]
        refine Finset.sum_congr rfl fun p hp => ?_
        have hps := (Finset.mem_filter.mp hp).2
        rw [hps]
  -- pointwise decompositions
  have hlogprod : ∀ p ∈ Pairs,
      ((Real.log ((p.1 * p.2 : ℕ) : ℝ) : ℝ) : ℂ) =
        ((Real.log (p.1 : ℝ) : ℝ) : ℂ) + ((Real.log (p.2 : ℝ) : ℝ) : ℂ) := by
    intro p hp
    have hpI := Finset.mem_product.mp (Finset.mem_filter.mp hp).1
    have hp1 : 1 ≤ p.1 := (Finset.mem_Icc.mp hpI.1).1
    have hp2 : 1 ≤ p.2 := (Finset.mem_Icc.mp hpI.2).1
    have h1 : (p.1 : ℝ) ≠ 0 := by exact_mod_cast (show p.1 ≠ 0 by omega)
    have h2 : (p.2 : ℝ) ≠ 0 := by exact_mod_cast (show p.2 ≠ 0 by omega)
    have hreal : (Real.log ((p.1 * p.2 : ℕ) : ℝ)) =
        Real.log (p.1 : ℝ) + Real.log (p.2 : ℝ) := by
      push_cast
      exact Real.log_mul h1 h2
    rw [hreal]
    push_cast
    ring
  have hLHS_rewrite :
      (∑ p ∈ Pairs, (a p.1 : ℂ) * F (p.1 * p.2) * ((Real.log ((p.1 * p.2 : ℕ) : ℝ) : ℝ) : ℂ))
      = (∑ p ∈ Pairs, (a p.1 : ℂ) * F (p.1 * p.2) * ((Real.log (p.2 : ℝ) : ℝ) : ℂ)) +
        ∑ p ∈ Pairs, (a p.1 : ℂ) * F (p.1 * p.2) * ((Real.log (p.1 : ℝ) : ℝ) : ℂ) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [hlogprod p hp]
    ring
  have hLF_eq :
      (∑ p ∈ Pairs, (a p.1 : ℂ) * F (p.1 * p.2) * ((Real.log (p.1 : ℝ) : ℝ) : ℂ))
      = ((Real.log P : ℝ) : ℂ) *
          ∑ p ∈ Pairs, (↑(ap p.1 * (fun _ : ℕ => (1 : ℝ)) p.2) : ℂ) * F (p.1 * p.2) := by
    simp only [mul_one]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun p hp => ?_
    have hcoef : ((Real.log P : ℝ) : ℂ) * (↑(ap p.1) : ℂ) =
        (a p.1 : ℂ) * ((Real.log (p.1 : ℝ) : ℝ) : ℂ) := by
      dsimp only [ap]
      push_cast
      have hPneR : Real.log P ≠ 0 := (Real.log_pos hP).ne'
      field_simp
    calc
      (a p.1 : ℂ) * F (p.1 * p.2) * ((Real.log (p.1 : ℝ) : ℝ) : ℂ)
        = (((Real.log P : ℝ) : ℂ) * (↑(ap p.1) : ℂ)) * F (p.1 * p.2) := by
          rw [hcoef]; ring
      _ = ((Real.log P : ℝ) : ℂ) * ((↑(ap p.1) : ℂ) * F (p.1 * p.2)) := by ring
  rw [hw, hp]
  -- Now goal has pair sums; let's prove by calc
  have hLHS_pair :
      (∑ p ∈ (I ×ˢ I).filter (fun p : ℕ × ℕ => p.1 * p.2 ≤ T),
        (↑(a p.1 * Real.log (p.2 : ℝ)) : ℂ) * F (p.1 * p.2))
      = ∑ p ∈ Pairs, (a p.1 : ℂ) * F (p.1 * p.2) * ((Real.log (p.2 : ℝ) : ℝ) : ℂ) := by
    refine Finset.sum_congr rfl fun p _ => ?_
    push_cast
    ring
  rw [hLHS_pair]
  rw [show (∑ p ∈ (I ×ˢ I).filter (fun p : ℕ × ℕ => p.1 * p.2 ≤ T),
        (↑(ap p.1 * (fun _ : ℕ => (1 : ℝ)) p.2) : ℂ) * F (p.1 * p.2))
      = ∑ p ∈ Pairs, (↑(ap p.1 * (fun _ : ℕ => (1 : ℝ)) p.2) : ℂ) * F (p.1 * p.2) from rfl]
  calc
    ∑ p ∈ Pairs, (a p.1 : ℂ) * F (p.1 * p.2) * ((Real.log (p.2 : ℝ) : ℝ) : ℂ)
      = (∑ p ∈ Pairs, (a p.1 : ℂ) * F (p.1 * p.2) * ((Real.log ((p.1 * p.2 : ℕ) : ℝ) : ℝ) : ℂ)) -
        ∑ p ∈ Pairs, (a p.1 : ℂ) * F (p.1 * p.2) * ((Real.log (p.1 : ℝ) : ℝ) : ℂ) := by
        rw [hLHS_rewrite]
        ring
    _ = (∑ s ∈ I, ((∑ m ∈ s.divisors, (a m : ℂ)) * F s) *
          ((Real.log (s : ℝ) : ℝ) : ℂ)) -
        ((Real.log P : ℝ) : ℂ) * ∑ p ∈ Pairs,
          (↑(ap p.1 * (fun _ : ℕ => (1 : ℝ)) p.2) : ℂ) * F (p.1 * p.2) := by
        rw [hLP_fiber, hLF_eq]
    _ = (∑ s ∈ Icc 1 ((K * ((X + j : ℕ) : ℤ) - 1).toNat),
          ((∑ m ∈ s.divisors, (a m : ℂ)) *
            recut977Phase K b X j d ξ s) * ((Real.log (s : ℝ) : ℝ) : ℂ)) -
        ((Real.log P : ℝ) : ℂ) * ∑ p ∈ Pairs,
          (↑(ap p.1 * (fun _ : ℕ => (1 : ℝ)) p.2) : ℂ) * F (p.1 * p.2) := by
        rfl
private theorem recut977_weighted_bound_m8v3q (S : ℕ) {QL : ℕ} (hQL : 1 ≤ QL) {W : ℤ} (hW : 0 < W) {X : ℕ} (hX8 : 8 ≤ X) (hlogX2 : 2 ≤ Real.log (X : ℝ)) {ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1 / 100) {b : ℤ} (hb : 0 ≤ b) (hbK : b < (QL : ℤ) * W) (hbKcop : IsCoprime b ((QL : ℤ) * W)) {j : ℕ} (hj : j ≤ X) (a : ℕ → ℝ) (ha : ∀ m, |a m| ≤ recut977CoeffBound m) (haU : ∀ m, recut977Cutoff ((QL : ℤ) * W) X < m → a m = 0) (hUleX : recut977Cutoff ((QL : ℤ) * W) X ≤ X) (hKXle : ((QL : ℝ) * (W : ℝ)) ≤ (X : ℝ)) {ξb : ℝ} {p : ℤ} {q : ℕ} (hq : 1 ≤ q) (hp : IsCoprime p (q : ℤ)) (hξ : |ξb - (p : ℝ) / (q : ℝ)| ≤ 1 / (q : ℝ) ^ 2) (hqlo : Real.log ((2 * X : ℕ) : ℝ) ^ (1031 + 2 * S) ≤ (q : ℝ)) (hqhi : (q : ℝ) ≤ ((2 * X : ℕ) : ℝ) / Real.log ((2 * X : ℕ) : ℝ) ^ (1031 + 2 * S)) (hUD : ((recut977Cutoff ((QL : ℤ) * W) X * ⌊(X : ℝ) ^ ((3 : ℝ) / 7 - 10 * ε)⌋₊ : ℕ) : ℝ) ≤ ((2 * X : ℕ) : ℝ) / Real.log ((2 * X : ℕ) : ℝ) ^ (1031 + 2 * S)) : ∑ d ∈ semArcModuli ((QL : ℤ) * W) X (3 / 7 - 10 * ε) (3 + ε), ‖recut977Product ((QL : ℤ) * W) b X j d ξb a (fun n => Real.log (n : ℝ))‖ ≤ 2 ^ 530 * (X : ℝ) / Real.log (X : ℝ) ^ S := by
  let K : ℤ := (QL : ℤ) * W
  let U : ℕ := recut977Cutoff K X
  let T : ℕ := (K * ((X + j : ℕ) : ℤ) - 1).toNat
  let T0 : ℕ := (K * (X : ℤ) - 1).toNat
  let D : ℕ := ⌊(X : ℝ) ^ ((3 : ℝ) / 7 - 10 * ε)⌋₊
  let P : ℝ := (K : ℝ) * ((X : ℝ) + 1)
  have hKpos : 0 < K := by
    dsimp [K]; exact mul_pos (by exact_mod_cast hQL) hW
  have hKreal : (K : ℝ) = (QL : ℝ) * (W : ℝ) := by dsimp [K]; push_cast; ring
  have hKge1 : (1 : ℝ) ≤ (K : ℝ) := by
    have : (1 : ℤ) ≤ K := by omega
    exact_mod_cast this
  have hXge1 : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast (show 1 ≤ X by omega)
  have hPgt : 1 < P := by
    have hX0 : (0 : ℝ) < (X : ℝ) := by linarith
    have hXp1 : (1 : ℝ) < (X : ℝ) + 1 := by linarith
    dsimp [P]
    nlinarith only [hKge1, hXp1, mul_pos (by linarith : (0:ℝ) < K) (by linarith : (0:ℝ) < (X:ℝ)+1)]
  have hlogPpos : 0 < Real.log P := Real.log_pos hPgt
  have hPle : P ≤ 2 * (X : ℝ) ^ 2 := by
    have hXp1 : (X : ℝ) + 1 ≤ 2 * (X : ℝ) := by linarith
    have hKX : (K : ℝ) ≤ (X : ℝ) := by simpa [hKreal] using hKXle
    calc
      P = (K : ℝ) * ((X : ℝ) + 1) := rfl
      _ ≤ (X : ℝ) * (2 * (X : ℝ)) := by
        exact mul_le_mul hKX hXp1 (by linarith) (by positivity)
      _ = 2 * (X : ℝ) ^ 2 := by ring
  have hlogP_le : Real.log P ≤ 3 * Real.log (X : ℝ) := by
    have h := Real.log_le_log (by linarith) hPle
    have hlog2X2 : Real.log (2 * (X : ℝ) ^ 2) =
        Real.log 2 + 2 * Real.log (X : ℝ) := by
      rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]; norm_num
    rw [hlog2X2] at h
    have hlog2le : Real.log 2 ≤ Real.log (X : ℝ) :=
      Real.log_le_log (by norm_num) (by exact_mod_cast (show 2 ≤ X by omega))
    linarith
  have hX1 : (1 : ℤ) ≤ (X : ℤ) := by exact_mod_cast (show 1 ≤ X by omega)
  have hK1 : (1 : ℤ) ≤ K := by omega
  have hX8I : (8 : ℤ) ≤ (X : ℤ) := by exact_mod_cast hX8
  have hKX8 : (8 : ℤ) ≤ K * (X : ℤ) := by
    calc (8 : ℤ) = 1 * 8 := by ring
      _ ≤ K * (X : ℤ) := mul_le_mul hK1 hX8I (by norm_num) (by omega)
  have hj0 : (0 : ℤ) ≤ K * (j : ℤ) := mul_nonneg hKpos.le (Int.natCast_nonneg j)
  have hXj : K * ((X + j : ℕ) : ℤ) = K * (X : ℤ) + K * (j : ℤ) := by push_cast; ring
  have hTpos : 1 ≤ T := by
    have hnonneg : (1 : ℤ) ≤ K * ((X + j : ℕ) : ℤ) - 1 := by linarith
    have hcast : (T : ℤ) = K * ((X + j : ℕ) : ℤ) - 1 := by
      dsimp [T]
      have h0' : (0 : ℤ) ≤ K * (X : ℤ) + K * (j : ℤ) - 1 := by linarith
      have hdist : K * ((X : ℤ) + (j : ℤ)) = K * (X : ℤ) + K * (j : ℤ) := by ring
      rw [hdist]
      exact Int.toNat_of_nonneg h0'
    have hleZ : (1 : ℤ) ≤ (T : ℤ) := by rw [hcast]; exact hnonneg
    exact_mod_cast hleZ
  have hTcast : (T : ℤ) = K * ((X + j : ℕ) : ℤ) - 1 := by
    dsimp [T]
    have h0' : (0 : ℤ) ≤ K * (X : ℤ) + K * (j : ℤ) - 1 := by linarith
    have hdist : K * ((X : ℤ) + (j : ℤ)) = K * (X : ℤ) + K * (j : ℤ) := by ring
    rw [hdist]
    exact Int.toNat_of_nonneg h0'
  have hT0cast : (T0 : ℤ) = K * (X : ℤ) - 1 := by
    dsimp [T0]
    have h0 : (0 : ℤ) ≤ K * (X : ℤ) - 1 := by linarith
    exact Int.toNat_of_nonneg h0
  have hKnat : K = ((QL * W.natAbs : ℕ) : ℤ) := by
    dsimp [K]
    have hWabs : (W.natAbs : ℤ) = W := by rw [Int.natAbs_of_nonneg hW.le]
    rw [hWabs]
  have hT_bound : T ≤ 2 * (QL * W.natAbs) * X := by
    have hleZ : (T : ℤ) ≤ (((2 * (QL * W.natAbs) * X : ℕ)) : ℤ) := by
      have hR : (((2 * (QL * W.natAbs) * X : ℕ)) : ℤ) =
          2 * ((QL * W.natAbs : ℕ) : ℤ) * (X : ℤ) := by push_cast; ring
      rw [hTcast, hKnat, hR, Nat.cast_add]
      have hjZ : (j : ℤ) ≤ (X : ℤ) := by exact_mod_cast hj
      have hX0 : (0 : ℤ) ≤ (X : ℤ) := by positivity
      have hA0 : (0 : ℤ) ≤ ((QL * W.natAbs : ℕ) : ℤ) := by positivity
      have hAj : ((QL * W.natAbs : ℕ) : ℤ) * (j : ℤ) ≤
          ((QL * W.natAbs : ℕ) : ℤ) * (X : ℤ) :=
        mul_le_mul_of_nonneg_left hjZ hA0
      have hAX : (0 : ℤ) ≤ ((QL * W.natAbs : ℕ) : ℤ) * (X : ℤ) :=
        mul_nonneg hA0 hX0
      nlinarith only [hAj, hAX]
    exact_mod_cast hleZ
  have hT0_bound : T0 ≤ 2 * (QL * W.natAbs) * X := by
    have hleZ : (T0 : ℤ) ≤ (((2 * (QL * W.natAbs) * X : ℕ)) : ℤ) := by
      have hR : (((2 * (QL * W.natAbs) * X : ℕ)) : ℤ) =
          2 * ((QL * W.natAbs : ℕ) : ℤ) * (X : ℤ) := by push_cast; ring
      rw [hT0cast, hKnat, hR]
      have hX0 : (0 : ℤ) ≤ (X : ℤ) := by positivity
      have hA0 : (0 : ℤ) ≤ ((QL * W.natAbs : ℕ) : ℤ) := by positivity
      have hmul : (0 : ℤ) ≤ ((QL * W.natAbs : ℕ) : ℤ) * (X : ℤ) := mul_nonneg hA0 hX0
      nlinarith only [hmul]
    exact_mod_cast hleZ
  have hqlo2 : Real.log ((2 * X : ℕ) : ℝ) ^ (1029 + 2 * (S + 1)) ≤ (q : ℝ) := by
    have heq : 1029 + 2 * (S + 1) = 1031 + 2 * S := by omega
    rw [heq]; exact hqlo
  have hqhi2 : (q : ℝ) ≤ ((2 * X : ℕ) : ℝ) /
      Real.log ((2 * X : ℕ) : ℝ) ^ (1029 + 2 * (S + 1)) := by
    have heq : 1029 + 2 * (S + 1) = 1031 + 2 * S := by omega
    rw [heq]; exact hqhi
  have hUD2 : ((recut977Cutoff ((QL : ℤ) * W) X *
      ⌊(X : ℝ) ^ ((3 : ℝ) / 7 - 10 * ε)⌋₊ : ℕ) : ℝ) ≤
        ((2 * X : ℕ) : ℝ) / Real.log ((2 * X : ℕ) : ℝ) ^ (1029 + 2 * (S + 1)) := by
    have heq : 1029 + 2 * (S + 1) = 1031 + 2 * S := by omega
    rw [heq]; exact hUD
  let ap : ℕ → ℝ := fun m => a m * (Real.log (m : ℝ) / Real.log P)
  have hap_bound : ∀ m, |ap m| ≤ recut977CoeffBound m := by
    intro m
    by_cases hm0 : m = 0
    · subst m
      have h0 := ha 0
      have hcb0 : recut977CoeffBound 0 = 0 := by
        dsimp [recut977CoeffBound]
        have hcard0 : (Nat.divisors 0).card = 0 := by simp
        simp [hcard0]
      have habs0 : |a 0| ≤ 0 := by simpa [hcb0] using h0
      have ha0 : a 0 = 0 := abs_eq_zero.mp (le_antisymm habs0 (abs_nonneg _))
      simp [ap, ha0, hcb0]
    · have hmpos : 0 < m := Nat.pos_of_ne_zero hm0
      by_cases hmU : m ≤ U
      · have hmX : m ≤ X := hmU.trans hUleX
        have hXleP : (X : ℝ) ≤ P := by
          have hXr : (0 : ℝ) ≤ (X : ℝ) := by positivity
          calc (X : ℝ) = 1 * (X : ℝ) := by ring
            _ ≤ (K : ℝ) * (X : ℝ) := mul_le_mul_of_nonneg_right hKge1 hXr
            _ ≤ (K : ℝ) * ((X : ℝ) + 1) := by
              apply mul_le_mul_of_nonneg_left _ (by linarith)
              linarith
            _ = P := rfl
        have hmleP : (m : ℝ) ≤ P := le_trans (by exact_mod_cast hmX) hXleP
        have hlogm_nonneg : 0 ≤ Real.log (m : ℝ) := Real.log_natCast_nonneg m
        have hlogm_le : Real.log (m : ℝ) ≤ Real.log P :=
          Real.log_le_log (by exact_mod_cast hmpos) hmleP
        have hratio_nonneg : 0 ≤ Real.log (m : ℝ) / Real.log P :=
          div_nonneg hlogm_nonneg hlogPpos.le
        have hratio_le : Real.log (m : ℝ) / Real.log P ≤ 1 :=
          (div_le_one hlogPpos).mpr hlogm_le
        have hratio_abs : |Real.log (m : ℝ) / Real.log P| ≤ 1 := by
          rw [abs_of_nonneg hratio_nonneg]; exact hratio_le
        calc
          |ap m| = |a m| * |Real.log (m : ℝ) / Real.log P| := by
            simp [ap, abs_mul]
          _ ≤ |a m| * 1 := mul_le_mul_of_nonneg_left hratio_abs (abs_nonneg _)
          _ = |a m| := mul_one _
          _ ≤ recut977CoeffBound m := ha m
      · have hmgt : recut977Cutoff K X < m := by
          have : U = recut977Cutoff K X := rfl
          omega
        have h : a m = 0 := by
          have haU' : ∀ m, recut977Cutoff ((QL : ℤ) * W) X < m → a m = 0 := haU
          exact haU m (by simpa [K] using hmgt)
        have hcb_nonneg : 0 ≤ recut977CoeffBound m := by
          dsimp [recut977CoeffBound]; positivity
        simp [ap, h, hcb_nonneg]
  have hapU : ∀ m, recut977Cutoff ((QL : ℤ) * W) X < m → ap m = 0 := by
    intro m hm
    have h : a m = 0 := haU m hm
    have hcb_nonneg : 0 ≤ recut977CoeffBound m := by
      dsimp [recut977CoeffBound]; positivity
    simp [ap, h, hcb_nonneg]
  have hpref_bound : ∀ t ≤ 2 * (QL * W.natAbs) * X,
      (∑ d ∈ semArcModuli K X (3 / 7 - 10 * ε) (3 + ε),
        ‖∑ m ∈ Icc 1 U, (a m : ℂ) * ∑ n ∈ Icc 1 (t / m),
          if ((m * n : ℕ) : ℤ) ≡ b [ZMOD K] ∧ (d : ℤ) ∣ ((m * n : ℕ) : ℤ) - 1 then eC ((ξb / (K : ℝ)) * ((m * n : ℕ) : ℝ)) else 0‖) ≤
        2 ^ 522 * (X : ℝ) / Real.log (X : ℝ) ^ (S + 1) := by
    intro t ht
    have hb := recut977_pref_bound_m8v3q (S + 1) hQL hW hX8 hlogX2 hε hε' hb hbK hbKcop a
      (by simpa [recut977CoeffBound] using ha)
      (by simpa [recut977Cutoff] using haU)
      (by simpa [recut977Cutoff] using hUleX)
      hq hp hξ hqlo2 hqhi2 (by simpa [recut977Cutoff] using hUD2) t ht
    simpa [K, U, D, hKreal, recut977Cutoff] using hb
  let Wseq : ℕ → ℕ → ℂ := fun d s =>
    (∑ m ∈ s.divisors, (a m : ℂ)) * recut977Phase K b X j d ξb s
  have hW_eq_pref : ∀ d t, T0 ≤ t → t ≤ T →
      (∑ s ∈ Icc 1 t, Wseq d s) =
        (∑ m ∈ Icc 1 U, (a m : ℂ) * ∑ n ∈ Icc 1 (t / m),
          if ((m * n : ℕ) : ℤ) ≡ b [ZMOD K] ∧ (d : ℤ) ∣ ((m * n : ℕ) : ℤ) - 1 then eC ((ξb / (K : ℝ)) * ((m * n : ℕ) : ℝ)) else 0) -
        (∑ m ∈ Icc 1 U, (a m : ℂ) * ∑ n ∈ Icc 1 (T0 / m),
          if ((m * n : ℕ) : ℤ) ≡ b [ZMOD K] ∧ (d : ℤ) ∣ ((m * n : ℕ) : ℤ) - 1 then eC ((ξb / (K : ℝ)) * ((m * n : ℕ) : ℝ)) else 0) := by
    intro d t hT0t htT
    let g : ℕ → ℂ := fun s =>
      if (s : ℤ) ≡ b [ZMOD K] ∧ (d : ℤ) ∣ (s : ℤ) - 1 then eC ((ξb / (K : ℝ)) * (s : ℝ)) else 0
    have hpref_conv_t := recut977_pref_conv_m8v3q (K := K) (b := b) (X := X) (d := d)
      (ξ := ξb) a (by simpa [K, recut977Cutoff] using haU) t
    have hpref_conv_T0 := recut977_pref_conv_m8v3q (K := K) (b := b) (X := X) (d := d)
      (ξ := ξb) a (by simpa [K, recut977Cutoff] using haU) T0
    have hT0leT : T0 ≤ T := by
      have hZ : (T0 : ℤ) ≤ (T : ℤ) := by
        have hTcast : (T : ℤ) = K * ((X + j : ℕ) : ℤ) - 1 := by
          dsimp [T]; exact Int.toNat_of_nonneg (by
            have hX1 : (1 : ℤ) ≤ (X : ℤ) := by exact_mod_cast (show 1 ≤ X by omega)
            have hK1 : (1 : ℤ) ≤ K := by omega
            have hKX : (1 : ℤ) ≤ K * (X : ℤ) := by
              calc (1 : ℤ) = 1 * 1 := by ring
                _ ≤ K * (X : ℤ) := mul_le_mul hK1 hX1 (by norm_num) (by omega)
            have hj0 : (0 : ℤ) ≤ K * (j : ℤ) := mul_nonneg hKpos.le (Int.natCast_nonneg j)
            have hXj : K * ((X + j : ℕ) : ℤ) = K * (X : ℤ) + K * (j : ℤ) := by
              push_cast; ring
            linarith)
        rw [hT0cast, hTcast]
        push_cast
        have hj0 : (0 : ℤ) ≤ K * (j : ℤ) := mul_nonneg hKpos.le (Int.natCast_nonneg j)
        linarith
      exact_mod_cast hZ
    have hphase_zero_below : ∀ s ∈ Icc 1 T0, recut977Phase K b X j d ξb s = 0 := by
      intro s hs
      have hsle : (s : ℤ) ≤ (T0 : ℤ) := by exact_mod_cast (Finset.mem_Icc.mp hs).2
      rw [hT0cast] at hsle
      have hno : ¬ (K * (X : ℤ) ≤ (s : ℤ)) := by linarith
      dsimp only [recut977Phase]
      simp [hno]
    have hphase_eq_above : ∀ s ∈ Ioc T0 t, recut977Phase K b X j d ξb s = g s := by
      intro s hs
      have hsI := Finset.mem_Ioc.mp hs
      have hgt : (T0 : ℤ) < (s : ℤ) := by exact_mod_cast hsI.1
      have hle : (s : ℤ) ≤ (T : ℤ) := by exact_mod_cast (le_trans hsI.2 htT)
      rw [hT0cast] at hgt
      have hTcast : (T : ℤ) = K * ((X + j : ℕ) : ℤ) - 1 := by
        dsimp [T]; exact Int.toNat_of_nonneg (by
          have hX1 : (1 : ℤ) ≤ (X : ℤ) := by exact_mod_cast (show 1 ≤ X by omega)
          have hK1 : (1 : ℤ) ≤ K := by omega
          have hKX : (1 : ℤ) ≤ K * (X : ℤ) := by
            calc (1 : ℤ) = 1 * 1 := by ring
              _ ≤ K * (X : ℤ) := mul_le_mul hK1 hX1 (by norm_num) (by omega)
          have hj0 : (0 : ℤ) ≤ K * (j : ℤ) := mul_nonneg hKpos.le (Int.natCast_nonneg j)
          have hXj : K * ((X + j : ℕ) : ℤ) = K * (X : ℤ) + K * (j : ℤ) := by
            push_cast; ring
          linarith)
      rw [hTcast] at hle
      have hlow : K * (X : ℤ) ≤ (s : ℤ) := by linarith
      have hhigh : (s : ℤ) < K * ((X + j : ℕ) : ℤ) := by linarith
      dsimp only [recut977Phase, g]
      simp only [Nat.cast_add] at hhigh ⊢
      by_cases hcond : (s : ℤ) ≡ b [ZMOD K] ∧ (d : ℤ) ∣ (s : ℤ) - 1
      · have hcond' : K * (X : ℤ) ≤ (s : ℤ) ∧ (s : ℤ) < K * ((X : ℤ) + (j : ℤ)) ∧
            (s : ℤ) ≡ b [ZMOD K] ∧ (d : ℤ) ∣ (s : ℤ) - 1 := ⟨hlow, hhigh, hcond.1, hcond.2⟩
        simp [hcond, hcond']
      · have hcond' : ¬ (K * (X : ℤ) ≤ (s : ℤ) ∧ (s : ℤ) < K * ((X : ℤ) + (j : ℤ)) ∧
            (s : ℤ) ≡ b [ZMOD K] ∧ (d : ℤ) ∣ (s : ℤ) - 1) :=
          fun hh => hcond ⟨hh.2.2.1, hh.2.2.2⟩
        simp [hcond, hcond']
    have hconv_t : (∑ m ∈ Icc 1 U, (a m : ℂ) * ∑ n ∈ Icc 1 (t / m),
          if ((m * n : ℕ) : ℤ) ≡ b [ZMOD K] ∧ (d : ℤ) ∣ ((m * n : ℕ) : ℤ) - 1 then eC ((ξb / (K : ℝ)) * ((m * n : ℕ) : ℝ)) else 0)
        = ∑ s ∈ Icc 1 t, (∑ m ∈ s.divisors, (a m : ℂ)) * g s := by
      simpa [U, g, recut977Cutoff] using hpref_conv_t
    have hconv_T0 : (∑ m ∈ Icc 1 U, (a m : ℂ) * ∑ n ∈ Icc 1 (T0 / m),
          if ((m * n : ℕ) : ℤ) ≡ b [ZMOD K] ∧ (d : ℤ) ∣ ((m * n : ℕ) : ℤ) - 1 then eC ((ξb / (K : ℝ)) * ((m * n : ℕ) : ℝ)) else 0)
        = ∑ s ∈ Icc 1 T0, (∑ m ∈ s.divisors, (a m : ℂ)) * g s := by
      simpa [U, g, recut977Cutoff] using hpref_conv_T0
    have hT0pos : 1 ≤ T0 := by
      have hleZ : (1 : ℤ) ≤ (T0 : ℤ) := by
        rw [hT0cast]
        linarith
      exact_mod_cast hleZ
    have hW_on : ∀ s ∈ Ioc T0 t, Wseq d s =
        (∑ m ∈ s.divisors, (a m : ℂ)) * g s := by
      intro s hs
      dsimp only [Wseq]
      rw [hphase_eq_above s hs]
    have hW_below : ∀ s ∈ Icc 1 T0, Wseq d s = 0 := by
      intro s hs
      dsimp only [Wseq]
      rw [hphase_zero_below s hs, mul_zero]
    have hsplit : Icc 1 t = Icc 1 T0 ∪ Ioc T0 t := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ioc]; omega
    have hdisj : Disjoint (Icc 1 T0) (Ioc T0 t) := by
      rw [Finset.disjoint_left]
      intro x hx hx'
      simp only [Finset.mem_Icc] at hx
      simp only [Finset.mem_Ioc] at hx'
      omega
    rw [hconv_t, hconv_T0, recut977_Icc_sub_Icc_eq_Ioc_m8v3q
      (fun s => (∑ m ∈ s.divisors, (a m : ℂ)) * g s) hT0pos hT0t]
    calc
      ∑ s ∈ Icc 1 t, Wseq d s = ∑ s ∈ Icc 1 T0, Wseq d s + ∑ s ∈ Ioc T0 t, Wseq d s := by
        rw [hsplit, Finset.sum_union hdisj]
      _ = 0 + ∑ s ∈ Ioc T0 t, (∑ m ∈ s.divisors, (a m : ℂ)) * g s := by
        rw [Finset.sum_eq_zero hW_below]
        congr 1
        exact Finset.sum_congr rfl hW_on
      _ = ∑ s ∈ Ioc T0 t, (∑ m ∈ s.divisors, (a m : ℂ)) * g s := by ring
  let M : ℝ := 2 ^ 523 * (X : ℝ) / Real.log (X : ℝ) ^ (S + 1)
  have hMnonneg : 0 ≤ M := by dsimp [M]; positivity
  have hpref_t := hpref_bound
  have hHbound : ∀ t, t ≤ T →
      ∑ d ∈ semArcModuli K X (3 / 7 - 10 * ε) (3 + ε), ‖∑ s ∈ Icc 1 t, Wseq d s‖ ≤ M := by
    intro t htT
    by_cases hlt : t < T0
    · have hzero : ∀ d ∈ semArcModuli K X (3 / 7 - 10 * ε) (3 + ε),
          (∑ s ∈ Icc 1 t, Wseq d s) = 0 := by
        intro d _
        apply Finset.sum_eq_zero
        intro s hs
        have hsI := Finset.mem_Icc.mp hs
        have hsub : s ∈ Icc 1 T0 := Finset.mem_Icc.mpr ⟨hsI.1, by omega⟩
        have hph : recut977Phase K b X j d ξb s = 0 := by
          have hsle : (s : ℤ) ≤ (T0 : ℤ) := by exact_mod_cast (Finset.mem_Icc.mp hsub).2
          rw [hT0cast] at hsle
          have hno : ¬ (K * (X : ℤ) ≤ (s : ℤ)) := by linarith
          dsimp only [recut977Phase]
          simp [hno]
        dsimp only [Wseq]
        rw [hph, mul_zero]
      have hsum0 : (∑ d ∈ semArcModuli K X (3 / 7 - 10 * ε) (3 + ε),
          ‖∑ s ∈ Icc 1 t, Wseq d s‖) = 0 :=
        Finset.sum_eq_zero fun d hd => by rw [hzero d hd, norm_zero]
      calc
        ∑ d ∈ semArcModuli K X (3 / 7 - 10 * ε) (3 + ε), ‖∑ s ∈ Icc 1 t, Wseq d s‖ = 0 := hsum0
        _ ≤ M := hMnonneg
    · have hT0le : T0 ≤ t := le_of_not_gt hlt
      have ht_le : t ≤ 2 * (QL * W.natAbs) * X := le_trans htT hT_bound
      have hT0_le : T0 ≤ 2 * (QL * W.natAbs) * X := le_trans hT0le ht_le
      calc
        ∑ d ∈ semArcModuli K X (3 / 7 - 10 * ε) (3 + ε), ‖∑ s ∈ Icc 1 t, Wseq d s‖
          = ∑ d ∈ semArcModuli K X (3 / 7 - 10 * ε) (3 + ε),
              ‖(∑ m ∈ Icc 1 U, (a m : ℂ) * ∑ n ∈ Icc 1 (t / m),
                  if ((m * n : ℕ) : ℤ) ≡ b [ZMOD K] ∧ (d : ℤ) ∣ ((m * n : ℕ) : ℤ) - 1 then eC ((ξb / (K : ℝ)) * ((m * n : ℕ) : ℝ)) else 0) -
                (∑ m ∈ Icc 1 U, (a m : ℂ) * ∑ n ∈ Icc 1 (T0 / m),
                  if ((m * n : ℕ) : ℤ) ≡ b [ZMOD K] ∧ (d : ℤ) ∣ ((m * n : ℕ) : ℤ) - 1 then eC ((ξb / (K : ℝ)) * ((m * n : ℕ) : ℝ)) else 0)‖ := by
            refine Finset.sum_congr rfl fun d hd => ?_
            rw [hW_eq_pref d t hT0le htT]
          _ ≤ ∑ d ∈ semArcModuli K X (3 / 7 - 10 * ε) (3 + ε),
              (‖∑ m ∈ Icc 1 U, (a m : ℂ) * ∑ n ∈ Icc 1 (t / m),
                  if ((m * n : ℕ) : ℤ) ≡ b [ZMOD K] ∧ (d : ℤ) ∣ ((m * n : ℕ) : ℤ) - 1 then eC ((ξb / (K : ℝ)) * ((m * n : ℕ) : ℝ)) else 0‖ +
               ‖∑ m ∈ Icc 1 U, (a m : ℂ) * ∑ n ∈ Icc 1 (T0 / m),
                  if ((m * n : ℕ) : ℤ) ≡ b [ZMOD K] ∧ (d : ℤ) ∣ ((m * n : ℕ) : ℤ) - 1 then eC ((ξb / (K : ℝ)) * ((m * n : ℕ) : ℝ)) else 0‖) :=
            Finset.sum_le_sum fun d _ => norm_sub_le _ _
          _ = (∑ d ∈ semArcModuli K X (3 / 7 - 10 * ε) (3 + ε),
                ‖∑ m ∈ Icc 1 U, (a m : ℂ) * ∑ n ∈ Icc 1 (t / m),
                  if ((m * n : ℕ) : ℤ) ≡ b [ZMOD K] ∧ (d : ℤ) ∣ ((m * n : ℕ) : ℤ) - 1 then eC ((ξb / (K : ℝ)) * ((m * n : ℕ) : ℝ)) else 0‖) +
              ∑ d ∈ semArcModuli K X (3 / 7 - 10 * ε) (3 + ε),
                ‖∑ m ∈ Icc 1 U, (a m : ℂ) * ∑ n ∈ Icc 1 (T0 / m),
                  if ((m * n : ℕ) : ℤ) ≡ b [ZMOD K] ∧ (d : ℤ) ∣ ((m * n : ℕ) : ℤ) - 1 then eC ((ξb / (K : ℝ)) * ((m * n : ℕ) : ℝ)) else 0‖ :=
            Finset.sum_add_distrib
          _ ≤ 2 ^ 522 * (X : ℝ) / Real.log (X : ℝ) ^ (S + 1) +
              2 ^ 522 * (X : ℝ) / Real.log (X : ℝ) ^ (S + 1) :=
            add_le_add (hpref_bound t ht_le) (hpref_bound T0 hT0_le)
          _ = M := by
            dsimp [M]
            have h2 : (2 : ℝ) ^ 523 = (2 : ℝ) ^ 522 * 2 := by
              rw [show (523 : ℕ) = 522 + 1 by norm_num]
              exact pow_succ (2 : ℝ) 522
            rw [h2]
            ring
  have hLP_bound : ∑ d ∈ semArcModuli K X (3 / 7 - 10 * ε) (3 + ε),
      ‖∑ s ∈ Icc 1 T, Wseq d s * ((Real.log (s : ℝ) : ℝ) : ℂ)‖ ≤
        2 * M * Real.log (T : ℝ) :=
    recut977_abel_family_bound_m8v3q (semArcModuli K X (3 / 7 - 10 * ε) (3 + ε))
      Wseq hTpos hMnonneg hHbound
  have hLF0 := recut977_unweighted_bound_m8v3q (S + 1) hQL hW hX8 hlogX2 hε hε' hb hbK
    hbKcop hj ap hap_bound hapU hUleX hq hp hξ hqlo2 hqhi2 hUD2
  have hLF_bound : (∑ d ∈ semArcModuli K X (3 / 7 - 10 * ε) (3 + ε),
      ‖recut977Product K b X j d ξb ap (fun _ => (1 : ℝ))‖) ≤
        2 ^ 523 * (X : ℝ) / Real.log (X : ℝ) ^ (S + 1) := by
    simpa [K] using hLF0
  have hlogXpos : 0 < Real.log (X : ℝ) := by linarith
  have hTleX2 : (T : ℝ) ≤ 2 * (X : ℝ) ^ 2 := by
    have h1 : (T : ℝ) ≤ ((2 * (QL * W.natAbs) * X : ℕ) : ℝ) := by exact_mod_cast hT_bound
    have hKcast : ((QL * W.natAbs : ℕ) : ℝ) = (K : ℝ) := by
      dsimp [K]
      have hWabs : (W.natAbs : ℝ) = (W : ℝ) := by
        rw [← Int.cast_natCast (R := ℝ) (W.natAbs), Int.natAbs_of_nonneg hW.le]
      rw [Nat.cast_mul]
      push_cast
      rw [hWabs]
    have hKXr : (K : ℝ) ≤ (X : ℝ) := by simpa [hKreal] using hKXle
    have hX0 : (0 : ℝ) ≤ (X : ℝ) := by positivity
    calc
      (T : ℝ) ≤ ((2 * (QL * W.natAbs) * X : ℕ) : ℝ) := h1
      _ = 2 * ((QL * W.natAbs : ℕ) : ℝ) * (X : ℝ) := by push_cast; ring
      _ = 2 * (K : ℝ) * (X : ℝ) := by rw [hKcast]
      _ ≤ 2 * (X : ℝ) * (X : ℝ) := by nlinarith only [hKXr, hX0]
      _ = 2 * (X : ℝ) ^ 2 := by ring
  have hlogT_le : Real.log (T : ℝ) ≤ 3 * Real.log (X : ℝ) := by
    have hTposR : (0 : ℝ) < (T : ℝ) := by exact_mod_cast hTpos
    have h := Real.log_le_log hTposR hTleX2
    have hlog2X2 : Real.log (2 * (X : ℝ) ^ 2) = Real.log 2 + 2 * Real.log (X : ℝ) := by
      rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]; norm_num
    rw [hlog2X2] at h
    have hlog2le : Real.log 2 ≤ Real.log (X : ℝ) :=
      Real.log_le_log (by norm_num) (by exact_mod_cast (show 2 ≤ X by omega))
    linarith
  have hterm (d : ℕ) :
      ‖recut977Product K b X j d ξb a (fun n => Real.log (n : ℝ))‖
        ≤ ‖∑ s ∈ Icc 1 T, Wseq d s * ((Real.log (s : ℝ) : ℝ) : ℂ)‖ +
          Real.log P * ‖recut977Product K b X j d ξb ap (fun _ => (1 : ℝ))‖ := by
    have hid := recut977_weighted_identity_m8v3q (K := K) (b := b) (X := X) (j := j) (d := d)
      (P := P) hPgt hKpos hX8 hj ξb a
    have hid' : recut977Product K b X j d ξb a (fun n => Real.log (n : ℝ)) =
        (∑ s ∈ Icc 1 T, Wseq d s * ((Real.log (s : ℝ) : ℝ) : ℂ)) -
          ((Real.log P : ℝ) : ℂ) * recut977Product K b X j d ξb ap (fun _ => (1 : ℝ)) := by
      simpa [T, Wseq, ap, mul_assoc] using hid
    rw [hid']
    have hlogPnorm : ‖((Real.log P : ℝ) : ℂ)‖ = Real.log P := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hlogPpos]
    calc
      ‖(∑ s ∈ Icc 1 T, Wseq d s * ((Real.log (s : ℝ) : ℝ) : ℂ)) -
          ((Real.log P : ℝ) : ℂ) * recut977Product K b X j d ξb ap (fun _ => (1 : ℝ))‖
        ≤ ‖∑ s ∈ Icc 1 T, Wseq d s * ((Real.log (s : ℝ) : ℝ) : ℂ)‖ +
          ‖((Real.log P : ℝ) : ℂ) * recut977Product K b X j d ξb ap (fun _ => (1 : ℝ))‖ :=
        norm_sub_le _ _
      _ = ‖∑ s ∈ Icc 1 T, Wseq d s * ((Real.log (s : ℝ) : ℝ) : ℂ)‖ +
          Real.log P * ‖recut977Product K b X j d ξb ap (fun _ => (1 : ℝ))‖ := by
        rw [norm_mul, hlogPnorm]
  have hgoal : (∑ d ∈ semArcModuli ((QL : ℤ) * W) X (3 / 7 - 10 * ε) (3 + ε),
      ‖recut977Product ((QL : ℤ) * W) b X j d ξb a (fun n => Real.log (n : ℝ))‖) =
      ∑ d ∈ semArcModuli K X (3 / 7 - 10 * ε) (3 + ε),
        ‖recut977Product K b X j d ξb a (fun n => Real.log (n : ℝ))‖ := by
    simp only [K]
  rw [hgoal]
  calc
    ∑ d ∈ semArcModuli K X (3 / 7 - 10 * ε) (3 + ε),
      ‖recut977Product K b X j d ξb a (fun n => Real.log (n : ℝ))‖
      ≤ ∑ d ∈ semArcModuli K X (3 / 7 - 10 * ε) (3 + ε),
          (‖∑ s ∈ Icc 1 T, Wseq d s * ((Real.log (s : ℝ) : ℝ) : ℂ)‖ +
            Real.log P * ‖recut977Product K b X j d ξb ap (fun _ => (1 : ℝ))‖) :=
      Finset.sum_le_sum fun d _ => hterm d
    _ = (∑ d ∈ semArcModuli K X (3 / 7 - 10 * ε) (3 + ε),
          ‖∑ s ∈ Icc 1 T, Wseq d s * ((Real.log (s : ℝ) : ℝ) : ℂ)‖) +
        Real.log P * ∑ d ∈ semArcModuli K X (3 / 7 - 10 * ε) (3 + ε),
          ‖recut977Product K b X j d ξb ap (fun _ => (1 : ℝ))‖ := by
      rw [Finset.sum_add_distrib, Finset.mul_sum]
    _ ≤ 2 * M * Real.log (T : ℝ) +
        Real.log P * (2 ^ 523 * (X : ℝ) / Real.log (X : ℝ) ^ (S + 1)) := by
      exact add_le_add hLP_bound (mul_le_mul_of_nonneg_left hLF_bound hlogPpos.le)
    _ ≤ 2 ^ 530 * (X : ℝ) / Real.log (X : ℝ) ^ S := by
      have hpowspos : 0 < Real.log (X : ℝ) ^ (S + 1) := pow_pos hlogXpos _
      have hpowS : Real.log (X : ℝ) ^ (S + 1) = Real.log (X : ℝ) ^ S * Real.log (X : ℝ) := by
        rw [pow_succ]
      have hMle : M ≤ 2 ^ 523 * (X : ℝ) / Real.log (X : ℝ) ^ (S + 1) := le_rfl
      have h1 : 2 * M * Real.log (T : ℝ) ≤
          6 * 2 ^ 523 * (X : ℝ) / Real.log (X : ℝ) ^ S := by
        have hMexpr : M = 2 ^ 523 * (X : ℝ) / Real.log (X : ℝ) ^ (S + 1) := rfl
        rw [hMexpr]
        have hlogTle := hlogT_le
        have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (show 0 < X by omega)
        have hpos : 0 ≤ 2 ^ 523 * (X : ℝ) / Real.log (X : ℝ) ^ (S + 1) := by positivity
        calc
          2 * (2 ^ 523 * (X : ℝ) / Real.log (X : ℝ) ^ (S + 1)) * Real.log (T : ℝ)
            ≤ 2 * (2 ^ 523 * (X : ℝ) / Real.log (X : ℝ) ^ (S + 1)) * (3 * Real.log (X : ℝ)) := by
              exact mul_le_mul_of_nonneg_left hlogTle (by positivity)
          _ = 6 * 2 ^ 523 * (X : ℝ) / Real.log (X : ℝ) ^ S := by
            rw [hpowS]
            field_simp
            ring
      have h2 : Real.log P * (2 ^ 523 * (X : ℝ) / Real.log (X : ℝ) ^ (S + 1)) ≤
          3 * 2 ^ 523 * (X : ℝ) / Real.log (X : ℝ) ^ S := by
        calc
          Real.log P * (2 ^ 523 * (X : ℝ) / Real.log (X : ℝ) ^ (S + 1))
            ≤ (3 * Real.log (X : ℝ)) * (2 ^ 523 * (X : ℝ) / Real.log (X : ℝ) ^ (S + 1)) := by
              exact mul_le_mul_of_nonneg_right hlogP_le (by positivity)
          _ = 3 * 2 ^ 523 * (X : ℝ) / Real.log (X : ℝ) ^ S := by
            rw [hpowS]
            field_simp
      have hsumle : 2 * M * Real.log (T : ℝ) +
          Real.log P * (2 ^ 523 * (X : ℝ) / Real.log (X : ℝ) ^ (S + 1))
          ≤ (6 + 3) * 2 ^ 523 * (X : ℝ) / Real.log (X : ℝ) ^ S := by
        calc
          _ ≤ 6 * 2 ^ 523 * (X : ℝ) / Real.log (X : ℝ) ^ S +
              3 * 2 ^ 523 * (X : ℝ) / Real.log (X : ℝ) ^ S := add_le_add h1 h2
          _ = (6 + 3) * 2 ^ 523 * (X : ℝ) / Real.log (X : ℝ) ^ S := by ring
      have hXden : 0 ≤ (X : ℝ) / Real.log (X : ℝ) ^ S := by positivity
      calc
        2 * M * Real.log (T : ℝ) +
            Real.log P * (2 ^ 523 * (X : ℝ) / Real.log (X : ℝ) ^ (S + 1))
          ≤ (6 + 3) * 2 ^ 523 * (X : ℝ) / Real.log (X : ℝ) ^ S := hsumle
        _ = ((6 + 3 : ℝ) * 2 ^ 523) * ((X : ℝ) / Real.log (X : ℝ) ^ S) := by ring
        _ ≤ (2 ^ 530 : ℝ) * ((X : ℝ) / Real.log (X : ℝ) ^ S) := by
          apply mul_le_mul_of_nonneg_right _ hXden
          have h9 : (6 + 3 : ℝ) * 2 ^ 523 ≤ (2 : ℝ) ^ 530 := by
            have hle : (6 + 3 : ℝ) ≤ (2 : ℝ) ^ 7 := by norm_num
            calc (6 + 3 : ℝ) * 2 ^ 523 ≤ (2 : ℝ) ^ 7 * 2 ^ 523 :=
                  mul_le_mul_of_nonneg_right hle (by positivity)
              _ = (2 : ℝ) ^ 530 := by
                  rw [← pow_add]
          exact h9
        _ = 2 ^ 530 * (X : ℝ) / Real.log (X : ℝ) ^ S := by ring
private theorem recut977_perturbation_error_m8v3q (S : ℕ) {b : ℤ} {QL : ℕ} (hQL : 1 ≤ QL) {W : ℤ} (hW : 0 < W) {X : ℕ} (hX8 : 8 ≤ X) (hlogX2 : 2 ≤ Real.log (X : ℝ)) {ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1 / 100) {j : ℕ} (hj : j ≤ X) (a : ℕ → ℝ) (ha : ∀ m, |a m| ≤ recut977CoeffBound m) (haU : ∀ m, recut977Cutoff ((QL : ℤ) * W) X < m → a m = 0) (hUleX : recut977Cutoff ((QL : ℤ) * W) X ≤ X) (hKXle : ((QL : ℝ) * (W : ℝ)) ≤ (X : ℝ)) (β : ℕ → ℝ) (hβ : ∀ n, 1 ≤ n → n ≤ ((QL : ℤ) * W * ((X + j : ℕ) : ℤ) - 1).toNat → |β n| ≤ 3 * Real.log (X : ℝ)) {B : ℕ} (hKQ : ((QL : ℝ) * (W : ℝ)) ≤ (Real.log (X : ℝ)) ^ (B + 1)) {L : ℝ} (hL0 : 0 ≤ L) (hL2 : L ^ 2 ≤ (Real.log (X : ℝ)) ^ (400 * B)) {ξ0 ξ1 : ℝ} (hphase : ∀ z : ℝ, 0 ≤ z → z ≤ 3 * ((QL : ℝ) * (W : ℝ)) * X → ‖eC ((ξ0 / ((QL : ℝ) * (W : ℝ))) * z) - eC ((ξ1 / ((QL : ℝ) * (W : ℝ))) * z)‖ ≤ 6 * Real.pi * ((QL : ℝ) * (W : ℝ)) ^ 3 * L ^ 2 / X) (hAbsorb : 10000 * Real.pi * (Real.log (X : ℝ)) ^ (500 * B + 200 + S) ≤ (X : ℝ) ^ ((4 : ℝ) / 7)) : ∑ d ∈ semArcModuli ((QL : ℤ) * W) X (3 / 7 - 10 * ε) (3 + ε), ‖recut977Product ((QL : ℤ) * W) b X j d ξ0 a β - recut977Product ((QL : ℤ) * W) b X j d ξ1 a β‖ ≤ (X : ℝ) / Real.log (X : ℝ) ^ S := by
  let K : ℤ := (QL : ℤ) * W
  let Kr : ℝ := (QL : ℝ) * (W : ℝ)
  let U : ℕ := recut977Cutoff K X
  let T : ℕ := (K * ((X + j : ℕ) : ℤ) - 1).toNat
  let I : Finset ℕ := Icc 1 T
  let Pairs : Finset (ℕ × ℕ) := (I ×ˢ I).filter (fun p : ℕ × ℕ => p.1 * p.2 ≤ T)
  have hKpos : 0 < K := by
    dsimp [K]; exact mul_pos (by exact_mod_cast hQL) hW
  have hKreal : (K : ℝ) = Kr := by dsimp [K, Kr]; push_cast; ring
  have hKrpos : 0 < Kr := by
    dsimp [Kr]; exact mul_pos (by exact_mod_cast hQL) (by exact_mod_cast hW)
  have hX0 : (0 : ℝ) ≤ (X : ℝ) := by positivity
  have hX1 : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast (show 1 ≤ X by omega)
  have hlogXpos : 0 < Real.log (X : ℝ) := by linarith
  have hUleXK : U ≤ X := by simpa [U, K] using hUleX
  have hcard : ((semArcModuli K X (3 / 7 - 10 * ε) (3 + ε)).card : ℝ) ≤
      2 * (X : ℝ) ^ ((3 : ℝ) / 7) := by
    have hρ : (3 : ℝ) / 7 - 10 * ε ≤ (3 : ℝ) / 7 := by linarith
    calc
      ((semArcModuli K X (3 / 7 - 10 * ε) (3 + ε)).card : ℝ)
        ≤ ((⌊(X : ℝ) ^ ((3 : ℝ) / 7 - 10 * ε)⌋₊ + 1 : ℕ) : ℝ) := by
          exact_mod_cast ((Finset.card_filter_le _ _).trans_eq (Finset.card_range _))
      _ ≤ (X : ℝ) ^ ((3 : ℝ) / 7 - 10 * ε) + 1 := by
        push_cast; gcongr
        exact Nat.floor_le (Real.rpow_nonneg hX0 _)
      _ ≤ (X : ℝ) ^ ((3 : ℝ) / 7) + (X : ℝ) ^ ((3 : ℝ) / 7) := by
        apply add_le_add
        · exact Real.rpow_le_rpow_of_exponent_le hX1 hρ
        · exact Real.one_le_rpow hX1 (by norm_num)
      _ = 2 * (X : ℝ) ^ ((3 : ℝ) / 7) := by ring
  have hTle2 : (T : ℝ) ≤ 2 * Kr * X := by
    have hX1I : (1 : ℤ) ≤ (X : ℤ) := by exact_mod_cast (show 1 ≤ X by omega)
    have hK1I : (1 : ℤ) ≤ K := by omega
    have hKX : (1 : ℤ) ≤ K * (X : ℤ) := by
      calc (1 : ℤ) = 1 * 1 := by ring
        _ ≤ K * (X : ℤ) := mul_le_mul hK1I hX1I (by norm_num) (by omega)
    have hj0 : (0 : ℤ) ≤ K * (j : ℤ) := mul_nonneg hKpos.le (Int.natCast_nonneg j)
    have hXj : K * ((X + j : ℕ) : ℤ) = K * (X : ℤ) + K * (j : ℤ) := by push_cast; ring
    have hnonneg : (0 : ℤ) ≤ K * ((X + j : ℕ) : ℤ) - 1 := by linarith
    have hcast : (T : ℤ) = K * ((X + j : ℕ) : ℤ) - 1 := by
      dsimp [T]; exact Int.toNat_of_nonneg hnonneg
    have hjZ : (j : ℤ) ≤ (X : ℤ) := by exact_mod_cast hj
    have hKXnonneg : (0 : ℤ) ≤ K * (X : ℤ) := mul_nonneg hKpos.le (by omega)
    have hleZ : (T : ℤ) ≤ (2 * K * (X : ℤ)) := by
      rw [hcast]
      have hkj : K * (j : ℤ) ≤ K * (X : ℤ) := mul_le_mul_of_nonneg_left hjZ hKpos.le
      linarith
    have hleR : (T : ℝ) ≤ 2 * (K : ℝ) * (X : ℝ) := by exact_mod_cast hleZ
    calc (T : ℝ) ≤ 2 * (K : ℝ) * (X : ℝ) := hleR
      _ = 2 * Kr * X := by rw [hKreal]
  have hphaseK : ∀ z : ℝ, 0 ≤ z → z ≤ 3 * Kr * X →
      ‖eC ((ξ0 / Kr) * z) - eC ((ξ1 / Kr) * z)‖ ≤
        6 * Real.pi * Kr ^ 3 * L ^ 2 / X := by
    intro z hz0 hz3
    simpa [Kr] using hphase z hz0 hz3
  have hmass := recut977_coeff_mass_le_m8v3q hX8 hlogX2 hUleXK a (by simpa [recut977CoeffBound] using ha)
  have hterm (d : ℕ) :
      ‖recut977Product K b X j d ξ0 a β - recut977Product K b X j d ξ1 a β‖ ≤
        2000 * Real.pi * Kr ^ 4 * L ^ 2 * (Real.log (X : ℝ)) ^ 6 := by
    have hw0 : recut977Product K b X j d ξ0 a β =
        ∑ p ∈ Pairs, (↑(a p.1 * β p.2) : ℂ) *
          recut977Phase K b X j d ξ0 (p.1 * p.2) := by
      simpa [Pairs, I, T] using recut977_product_pairs K b X j d ξ0 a β
    have hw1 : recut977Product K b X j d ξ1 a β =
        ∑ p ∈ Pairs, (↑(a p.1 * β p.2) : ℂ) *
          recut977Phase K b X j d ξ1 (p.1 * p.2) := by
      simpa [Pairs, I, T] using recut977_product_pairs K b X j d ξ1 a β
    have hdiff : recut977Product K b X j d ξ0 a β -
          recut977Product K b X j d ξ1 a β =
        ∑ p ∈ Pairs, (↑(a p.1 * β p.2) : ℂ) *
          (recut977Phase K b X j d ξ0 (p.1 * p.2) -
            recut977Phase K b X j d ξ1 (p.1 * p.2)) := by
      rw [hw0, hw1, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun p hp => ?_
      ring
    rw [hdiff]
    have hstep : ‖∑ p ∈ Pairs, (↑(a p.1 * β p.2) : ℂ) *
          (recut977Phase K b X j d ξ0 (p.1 * p.2) -
            recut977Phase K b X j d ξ1 (p.1 * p.2))‖ ≤
        (6 * Real.pi * Kr ^ 3 * L ^ 2 / X) *
          ∑ p ∈ Pairs, |a p.1| * (3 * Real.log (X : ℝ)) := by
      calc
        _ ≤ ∑ p ∈ Pairs, ‖(↑(a p.1 * β p.2) : ℂ) *
              (recut977Phase K b X j d ξ0 (p.1 * p.2) -
                recut977Phase K b X j d ξ1 (p.1 * p.2))‖ := norm_sum_le _ _
        _ ≤ ∑ p ∈ Pairs, (|a p.1| * (3 * Real.log (X : ℝ))) *
              (6 * Real.pi * Kr ^ 3 * L ^ 2 / X) := by
          refine Finset.sum_le_sum fun p hp => ?_
          dsimp only [Pairs] at hp
          have hpI := Finset.mem_product.mp (Finset.mem_filter.mp hp).1
          have hp1 : 1 ≤ p.1 := (Finset.mem_Icc.mp hpI.1).1
          have hp2 : 1 ≤ p.2 := (Finset.mem_Icc.mp hpI.2).1
          have hpT : p.1 * p.2 ≤ T := (Finset.mem_filter.mp hp).2
          have hz0 : (0 : ℝ) ≤ ((p.1 * p.2 : ℕ) : ℝ) := by positivity
          have hzT : ((p.1 * p.2 : ℕ) : ℝ) ≤ (T : ℝ) := by exact_mod_cast hpT
          have hzu : ((p.1 * p.2 : ℕ) : ℝ) ≤ 3 * Kr * X := by
            have h1 := hzT.trans hTle2
            have h2 : 2 * Kr * X ≤ 3 * Kr * X := by
              have : 0 ≤ Kr * X := mul_nonneg hKrpos.le hX0
              linarith
            linarith
          have hpd : ‖recut977Phase K b X j d ξ0 (p.1 * p.2) -
              recut977Phase K b X j d ξ1 (p.1 * p.2)‖ ≤
                6 * Real.pi * Kr ^ 3 * L ^ 2 / X := by
            by_cases hc : (K * (X : ℤ) ≤ ((p.1 * p.2 : ℕ) : ℤ) ∧
                ((p.1 * p.2 : ℕ) : ℤ) < K * ((X + j : ℕ) : ℤ) ∧
                ((p.1 * p.2 : ℕ) : ℤ) ≡ b [ZMOD K] ∧
                (d : ℤ) ∣ ((p.1 * p.2 : ℕ) : ℤ) - 1)
            · simp only [recut977Phase, hc, if_true]
              have h1 : (ξ0 / (K : ℝ)) = ξ0 / Kr := by rw [hKreal]
              have h2 : (ξ1 / (K : ℝ)) = ξ1 / Kr := by rw [hKreal]
              rw [h1, h2]
              exact hphaseK _ hz0 hzu
            · simp only [recut977Phase, hc, if_false]
              have hb : 0 ≤ 6 * Real.pi * Kr ^ 3 * L ^ 2 / X := by
                refine div_nonneg ?_ hX0
                exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) Real.pi_pos.le)
                  (pow_nonneg hKrpos.le 3)) (sq_nonneg L)
              simpa using hb
          calc
            ‖(↑(a p.1 * β p.2) : ℂ) *
                (recut977Phase K b X j d ξ0 (p.1 * p.2) -
                  recut977Phase K b X j d ξ1 (p.1 * p.2))‖
              = ‖(↑(a p.1 * β p.2) : ℂ)‖ *
                  ‖recut977Phase K b X j d ξ0 (p.1 * p.2) -
                    recut977Phase K b X j d ξ1 (p.1 * p.2)‖ := norm_mul _ _
            _ = |a p.1 * β p.2| *
                  ‖recut977Phase K b X j d ξ0 (p.1 * p.2) -
                    recut977Phase K b X j d ξ1 (p.1 * p.2)‖ := by
              rw [Complex.norm_real, Real.norm_eq_abs]
            _ = (|a p.1| * |β p.2|) *
                  ‖recut977Phase K b X j d ξ0 (p.1 * p.2) -
                    recut977Phase K b X j d ξ1 (p.1 * p.2)‖ := by rw [abs_mul]
            _ ≤ (|a p.1| * (3 * Real.log (X : ℝ))) *
                  (6 * Real.pi * Kr ^ 3 * L ^ 2 / X) := by
              apply mul_le_mul
              · exact mul_le_mul_of_nonneg_left
                  (hβ p.2 hp2 (by
                    have hTcast : (T : ℤ) = K * ((X + j : ℕ) : ℤ) - 1 := by
                      dsimp [T]
                      have hKpos' := hKpos
                      have hnonneg : (0 : ℤ) ≤ K * ((X + j : ℕ) : ℤ) - 1 := by
                        have hX1I : (1 : ℤ) ≤ (X : ℤ) := by exact_mod_cast (show 1 ≤ X by omega)
                        have hK1I : (1 : ℤ) ≤ K := by omega
                        have hKX0 : (1 : ℤ) ≤ K * (X : ℤ) := by
                          calc (1 : ℤ) = 1 * 1 := by ring
                            _ ≤ K * (X : ℤ) := mul_le_mul hK1I hX1I (by norm_num) (by omega)
                        have hj0 : (0 : ℤ) ≤ K * (j : ℤ) :=
                          mul_nonneg hKpos.le (Int.natCast_nonneg j)
                        have hXj : K * ((X + j : ℕ) : ℤ) =
                            K * (X : ℤ) + K * (j : ℤ) := by push_cast; ring
                        linarith
                      exact Int.toNat_of_nonneg hnonneg
                    have hle : (p.2 : ℕ) ≤ T := (Finset.mem_Icc.mp hpI.2).2
                    have hle' : p.2 ≤ ((QL : ℤ) * W * ((X + j : ℕ) : ℤ) - 1).toNat := by
                      have hTK : T = ((QL : ℤ) * W * ((X + j : ℕ) : ℤ) - 1).toNat := by
                        dsimp [T, K]
                      omega
                    exact hle')) (abs_nonneg _)
              · exact hpd
              · exact norm_nonneg _
              · positivity
        _ = (6 * Real.pi * Kr ^ 3 * L ^ 2 / X) *
              ∑ p ∈ Pairs, |a p.1| * (3 * Real.log (X : ℝ)) := by
          rw [← Finset.sum_mul]; ring
    have hpair_mass : (∑ p ∈ Pairs, |a p.1|) ≤
        (T : ℝ) * ∑ m ∈ Icc 1 U, |a m| / (m : ℝ) := by
      let Sbig : Finset (ℕ × ℕ) := (Icc 1 U ×ˢ Icc 1 T).filter
        (fun p : ℕ × ℕ => p.1 * p.2 ≤ T)
      have hsplit := Finset.sum_filter_add_sum_filter_not Pairs
        (fun p : ℕ × ℕ => p.1 ≤ U) (fun p : ℕ × ℕ => |a p.1|)
      have hzero : (∑ p ∈ Pairs.filter (fun p : ℕ × ℕ => ¬ p.1 ≤ U), |a p.1|) = 0 := by
        apply Finset.sum_eq_zero
        intro p hp
        have hpP := (Finset.mem_filter.mp hp).1
        have hpgt : U < p.1 := by
          have := (Finset.mem_filter.mp hp).2
          omega
        have h0 : a p.1 = 0 := haU p.1 (by simpa [U, K] using hpgt)
        simp [h0]
      have hpair_eq : (∑ p ∈ Pairs, |a p.1|) =
          ∑ p ∈ Pairs.filter (fun p : ℕ × ℕ => p.1 ≤ U), |a p.1| := by
        rw [← hsplit, hzero, add_zero]
      rw [hpair_eq]
      have hsub : Pairs.filter (fun p : ℕ × ℕ => p.1 ≤ U) ⊆ Sbig := by
        intro p hp
        obtain ⟨hpP, hpU⟩ := Finset.mem_filter.mp hp
        dsimp only [Pairs] at hpP
        have hpS := Finset.mem_filter.mp hpP
        have hpI := Finset.mem_product.mp hpS.1
        have hp1I := Finset.mem_Icc.mp hpI.1
        have hp2I := Finset.mem_Icc.mp hpI.2
        refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨hp1I.1, hpU⟩,
          Finset.mem_Icc.mpr ⟨hp2I.1, hp2I.2⟩⟩, hpS.2⟩
      have hle1 : (∑ p ∈ Pairs.filter (fun p : ℕ × ℕ => p.1 ≤ U), |a p.1|) ≤
          ∑ p ∈ Sbig, |a p.1| :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => abs_nonneg _)
      have hle2 : (∑ p ∈ Sbig, |a p.1|) ≤
          ∑ m ∈ Icc 1 U, |a m| * ((T : ℝ) / (m : ℝ)) := by
        calc
          ∑ p ∈ Sbig, |a p.1|
            = ∑ p ∈ (Icc 1 U ×ˢ Icc 1 T),
                (if p.1 * p.2 ≤ T then |a p.1| else 0) := by
              dsimp only [Sbig]; rw [Finset.sum_filter]
          _ = ∑ m ∈ Icc 1 U, ∑ n ∈ Icc 1 T,
                (if m * n ≤ T then |a m| else 0) := by
              rw [Finset.sum_product]
          _ ≤ ∑ m ∈ Icc 1 U, |a m| * ((T : ℝ) / (m : ℝ)) := by
              refine Finset.sum_le_sum fun m hm => ?_
              have hmpos : 0 < m := (Finset.mem_Icc.mp hm).1
              have hinnerEq : (∑ n ∈ Icc 1 T, (if m * n ≤ T then |a m| else 0)) =
                  |a m| * ((∑ n ∈ Icc 1 T, if m * n ≤ T then (1 : ℝ) else 0)) := by
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun n _ => ?_
                split_ifs <;> ring
              rw [hinnerEq]
              apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
              have hcard_eq : (∑ n ∈ Icc 1 T, if m * n ≤ T then (1 : ℝ) else 0) =
                  (((Icc 1 T).filter (fun n => m * n ≤ T)).card : ℝ) := by
                rw [← Finset.sum_filter]; simp
              rw [hcard_eq]
              have hset : (Icc 1 T).filter (fun n => m * n ≤ T) = Icc 1 (T / m) := by
                ext n
                simp only [Finset.mem_filter, Finset.mem_Icc]
                constructor
                · rintro ⟨⟨hn1, _⟩, hle⟩
                  exact ⟨hn1, (Nat.le_div_iff_mul_le hmpos).mpr (by simpa [mul_comm] using hle)⟩
                · rintro ⟨h1, hdiv⟩
                  have hmul : m * n ≤ T := by
                    have h := (Nat.le_div_iff_mul_le hmpos).mp hdiv
                    simpa [mul_comm] using h
                  have hnt : n ≤ T := by
                    calc n = 1 * n := (one_mul n).symm
                      _ ≤ m * n := Nat.mul_le_mul_right n hmpos
                      _ ≤ T := hmul
                  exact ⟨⟨h1, hnt⟩, hmul⟩
              rw [hset]
              have hcardIcc : ((Icc 1 (T / m)).card : ℝ) = ((T / m : ℕ) : ℝ) := by
                rw [Nat.card_Icc]
                norm_num
              rw [hcardIcc]
              exact Nat.cast_div_le
      have hle3 : (∑ m ∈ Icc 1 U, |a m| * ((T : ℝ) / (m : ℝ))) ≤
          (T : ℝ) * ∑ m ∈ Icc 1 U, |a m| / (m : ℝ) := by
        have hterm : ∀ m ∈ Icc 1 U,
            |a m| * ((T : ℝ) / (m : ℝ)) = (T : ℝ) * (|a m| / (m : ℝ)) := by
          intro m hm
          have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hm).1
          field_simp
        rw [Finset.sum_congr rfl hterm]
        rw [Finset.mul_sum]
      exact hle1.trans (hle2.trans hle3)
    calc
      ‖∑ p ∈ Pairs, (↑(a p.1 * β p.2) : ℂ) *
          (recut977Phase K b X j d ξ0 (p.1 * p.2) -
            recut977Phase K b X j d ξ1 (p.1 * p.2))‖
        ≤ (6 * Real.pi * Kr ^ 3 * L ^ 2 / X) *
            ∑ p ∈ Pairs, |a p.1| * (3 * Real.log (X : ℝ)) := hstep
      _ = (6 * Real.pi * Kr ^ 3 * L ^ 2 / X) *
            (3 * Real.log (X : ℝ) * ∑ p ∈ Pairs, |a p.1|) := by
        congr 1
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun p _ => ?_
        ring
      _ ≤ (6 * Real.pi * Kr ^ 3 * L ^ 2 / X) *
            (3 * Real.log (X : ℝ) * ((T : ℝ) * ∑ m ∈ Icc 1 U, |a m| / (m : ℝ))) := by
        gcongr
      _ ≤ (6 * Real.pi * Kr ^ 3 * L ^ 2 / X) *
            (3 * Real.log (X : ℝ) * ((2 * Kr * X) *
              (2 * Real.log (X : ℝ) * (1 + Real.log (X : ℝ)) ^ 4))) := by
        gcongr
      _ ≤ 2000 * Real.pi * Kr ^ 4 * L ^ 2 * (Real.log (X : ℝ)) ^ 6 := by
        have hlog1 : (1 : ℝ) ≤ Real.log (X : ℝ) := by linarith
        have hlogpow : (1 + Real.log (X : ℝ)) ^ 4 ≤ (2 * Real.log (X : ℝ)) ^ 4 := by
          apply pow_le_pow_left₀ (by positivity)
          linarith
        have hlogpow4 : (2 * Real.log (X : ℝ)) ^ 4 =
            16 * (Real.log (X : ℝ)) ^ 4 := by ring
        have hXne : (X : ℝ) ≠ 0 := by positivity
        have hconst : 6 * Real.pi * Kr ^ 3 * L ^ 2 / X *
            (3 * Real.log (X : ℝ) * (2 * Kr * X *
              (2 * Real.log (X : ℝ) * (1 + Real.log (X : ℝ)) ^ 4)))
            = 72 * Real.pi * Kr ^ 4 * L ^ 2 * (Real.log (X : ℝ)) ^ 2 *
                (1 + Real.log (X : ℝ)) ^ 4 := by
          field_simp
          ring
        rw [hconst]
        have hlog_sq : (Real.log (X : ℝ)) ^ 2 * (1 + Real.log (X : ℝ)) ^ 4 ≤
            16 * (Real.log (X : ℝ)) ^ 6 := by
          calc
            (Real.log (X : ℝ)) ^ 2 * (1 + Real.log (X : ℝ)) ^ 4
              ≤ (Real.log (X : ℝ)) ^ 2 * (2 * Real.log (X : ℝ)) ^ 4 := by
                exact mul_le_mul_of_nonneg_left hlogpow (sq_nonneg _)
            _ = 16 * (Real.log (X : ℝ)) ^ 6 := by ring
        calc
          72 * Real.pi * Kr ^ 4 * L ^ 2 * (Real.log (X : ℝ)) ^ 2 *
              (1 + Real.log (X : ℝ)) ^ 4
            = 72 * Real.pi * Kr ^ 4 * L ^ 2 *
                ((Real.log (X : ℝ)) ^ 2 * (1 + Real.log (X : ℝ)) ^ 4) := by ring
          _ ≤ 72 * Real.pi * Kr ^ 4 * L ^ 2 * (16 * (Real.log (X : ℝ)) ^ 6) := by
            exact mul_le_mul_of_nonneg_left hlog_sq (by positivity)
          _ ≤ 2000 * Real.pi * Kr ^ 4 * L ^ 2 * (Real.log (X : ℝ)) ^ 6 := by
            have hc : 72 * 16 * Real.pi ≤ 2000 * Real.pi := by nlinarith [Real.pi_pos]
            have hnonneg : 0 ≤ Kr ^ 4 * L ^ 2 * (Real.log (X : ℝ)) ^ 6 := by positivity
            calc
              72 * Real.pi * Kr ^ 4 * L ^ 2 * (16 * (Real.log (X : ℝ)) ^ 6)
                = (72 * 16 * Real.pi) * (Kr ^ 4 * L ^ 2 * (Real.log (X : ℝ)) ^ 6) := by ring
              _ ≤ (2000 * Real.pi) * (Kr ^ 4 * L ^ 2 * (Real.log (X : ℝ)) ^ 6) :=
                mul_le_mul_of_nonneg_right hc hnonneg
              _ = 2000 * Real.pi * Kr ^ 4 * L ^ 2 * (Real.log (X : ℝ)) ^ 6 := by ring
  have hKr_le : Kr ^ 4 ≤ (Real.log (X : ℝ)) ^ (4 * B + 4) := by
    have h := pow_le_pow_left₀ hKrpos.le (by simpa [Kr] using hKQ) 4
    calc Kr ^ 4 ≤ ((Real.log (X : ℝ)) ^ (B + 1)) ^ 4 := h
      _ = (Real.log (X : ℝ)) ^ (4 * (B + 1)) := by
        rw [← pow_mul, show (B + 1) * 4 = 4 * (B + 1) by omega]
      _ = (Real.log (X : ℝ)) ^ (4 * B + 4) := by
        rw [show 4 * (B + 1) = 4 * B + 4 by omega]
  have hKL : Kr ^ 4 * L ^ 2 ≤ (Real.log (X : ℝ)) ^ (404 * B + 4) := by
    calc
      Kr ^ 4 * L ^ 2 ≤ (Real.log (X : ℝ)) ^ (4 * B + 4) *
          (Real.log (X : ℝ)) ^ (400 * B) := by
        exact mul_le_mul hKr_le hL2 (sq_nonneg _) (by positivity)
      _ = (Real.log (X : ℝ)) ^ ((4 * B + 4) + 400 * B) := by rw [← pow_add]
      _ = (Real.log (X : ℝ)) ^ (404 * B + 4) := by congr 1; omega
  have hsum_bound := Finset.sum_le_sum (s := semArcModuli K X (3 / 7 - 10 * ε) (3 + ε))
    (fun d _ => hterm d)
  calc
    ∑ d ∈ semArcModuli K X (3 / 7 - 10 * ε) (3 + ε),
      ‖recut977Product K b X j d ξ0 a β - recut977Product K b X j d ξ1 a β‖
      ≤ ∑ d ∈ semArcModuli K X (3 / 7 - 10 * ε) (3 + ε),
          (2000 * Real.pi * Kr ^ 4 * L ^ 2 * (Real.log (X : ℝ)) ^ 6) := hsum_bound
    _ = ((semArcModuli K X (3 / 7 - 10 * ε) (3 + ε)).card : ℝ) *
          (2000 * Real.pi * Kr ^ 4 * L ^ 2 * (Real.log (X : ℝ)) ^ 6) := by
      rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (2 * (X : ℝ) ^ ((3 : ℝ) / 7)) *
          (2000 * Real.pi * Kr ^ 4 * L ^ 2 * (Real.log (X : ℝ)) ^ 6) := by
      apply mul_le_mul_of_nonneg_right hcard
      positivity
    _ ≤ (2 * (X : ℝ) ^ ((3 : ℝ) / 7)) *
          (2000 * Real.pi * (Real.log (X : ℝ)) ^ (404 * B + 4) *
            (Real.log (X : ℝ)) ^ 6) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      calc 2000 * Real.pi * Kr ^ 4 * L ^ 2 * (Real.log (X : ℝ)) ^ 6
          = 2000 * Real.pi * (Kr ^ 4 * L ^ 2) * (Real.log (X : ℝ)) ^ 6 := by ring
        _ ≤ 2000 * Real.pi * (Real.log (X : ℝ)) ^ (404 * B + 4) *
              (Real.log (X : ℝ)) ^ 6 := by
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hKL (by positivity)) (by positivity)
    _ = 4000 * Real.pi * (X : ℝ) ^ ((3 : ℝ) / 7) *
          (Real.log (X : ℝ)) ^ (404 * B + 10) := by
      have hpow : (Real.log (X : ℝ)) ^ (404 * B + 4) * (Real.log (X : ℝ)) ^ 6 =
          (Real.log (X : ℝ)) ^ (404 * B + 10) := by
        rw [← pow_add]
      calc
        2 * (X : ℝ) ^ ((3 : ℝ) / 7) *
            (2000 * Real.pi * (Real.log (X : ℝ)) ^ (404 * B + 4) *
              (Real.log (X : ℝ)) ^ 6)
          = 4000 * Real.pi * (X : ℝ) ^ ((3 : ℝ) / 7) *
              ((Real.log (X : ℝ)) ^ (404 * B + 4) * (Real.log (X : ℝ)) ^ 6) := by
            ring
        _ = 4000 * Real.pi * (X : ℝ) ^ ((3 : ℝ) / 7) *
              (Real.log (X : ℝ)) ^ (404 * B + 10) := by rw [hpow]
    _ ≤ (X : ℝ) / Real.log (X : ℝ) ^ S := by
      have hXpos : (0 : ℝ) < (X : ℝ) := by linarith
      have hpow_le : (Real.log (X : ℝ)) ^ (404 * B + 10) ≤
          (Real.log (X : ℝ)) ^ (500 * B + 200 + S) := by
        apply pow_le_pow_right₀ (by linarith : (1 : ℝ) ≤ Real.log (X : ℝ))
        omega
      have hstep1 : 4000 * Real.pi * (X : ℝ) ^ ((3 : ℝ) / 7) *
            (Real.log (X : ℝ)) ^ (404 * B + 10) *
            Real.log (X : ℝ) ^ S
          ≤ (X : ℝ) := by
        calc
          4000 * Real.pi * (X : ℝ) ^ ((3 : ℝ) / 7) *
              (Real.log (X : ℝ)) ^ (404 * B + 10) * Real.log (X : ℝ) ^ S
            = (X : ℝ) ^ ((3 : ℝ) / 7) *
                (4000 * Real.pi * ((Real.log (X : ℝ)) ^ (404 * B + 10) *
                  Real.log (X : ℝ) ^ S)) := by ring
          _ ≤ (X : ℝ) ^ ((3 : ℝ) / 7) *
                (10000 * Real.pi * (Real.log (X : ℝ)) ^ (500 * B + 200 + S)) := by
            apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg hX0 _)
            have h1 : (Real.log (X : ℝ)) ^ (404 * B + 10) * Real.log (X : ℝ) ^ S =
                (Real.log (X : ℝ)) ^ (404 * B + 10 + S) := by rw [← pow_add]
            rw [h1]
            have h2 : (Real.log (X : ℝ)) ^ (404 * B + 10 + S) ≤
                (Real.log (X : ℝ)) ^ (500 * B + 200 + S) := by
              apply pow_le_pow_right₀ (by linarith : (1 : ℝ) ≤ Real.log (X : ℝ))
              omega
            have hpi : (4000 : ℝ) * Real.pi ≤ 10000 * Real.pi := by nlinarith [Real.pi_pos]
            calc
              4000 * Real.pi * (Real.log (X : ℝ)) ^ (404 * B + 10 + S)
                ≤ 10000 * Real.pi * (Real.log (X : ℝ)) ^ (404 * B + 10 + S) :=
                mul_le_mul_of_nonneg_right hpi (by positivity)
              _ ≤ 10000 * Real.pi * (Real.log (X : ℝ)) ^ (500 * B + 200 + S) :=
                mul_le_mul_of_nonneg_left h2 (by positivity)
          _ ≤ (X : ℝ) ^ ((3 : ℝ) / 7) * (X : ℝ) ^ ((4 : ℝ) / 7) :=
            mul_le_mul_of_nonneg_left hAbsorb (Real.rpow_nonneg hX0 _)
          _ = (X : ℝ) := by
            rw [← Real.rpow_add hXpos]
            norm_num
      have hlogSpos : 0 < Real.log (X : ℝ) ^ S := pow_pos hlogXpos _
      rw [le_div_iff₀ hlogSpos]
      exact hstep1
private theorem recut977_product_bound_of_rational_m8v3q (S : ℕ) {QL : ℕ} (hQL : 1 ≤ QL) {W : ℤ} (hW : 0 < W) {X : ℕ} (hX8 : 8 ≤ X) (hlogX2 : 2 ≤ Real.log (X : ℝ)) {ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1 / 100) {b : ℤ} (hb : 0 ≤ b) (hbK : b < (QL : ℤ) * W) (hbKcop : IsCoprime b ((QL : ℤ) * W)) {j : ℕ} (hj : j ≤ X) (a : ℕ → ℝ) (ha : ∀ m, |a m| ≤ recut977CoeffBound m) (haU : ∀ m, recut977Cutoff ((QL : ℤ) * W) X < m → a m = 0) (hUleX : recut977Cutoff ((QL : ℤ) * W) X ≤ X) (hKXle : ((QL : ℝ) * (W : ℝ)) ≤ (X : ℝ)) (weighted : Bool) {ξb : ℝ} {p : ℤ} {q : ℕ} (hq : 1 ≤ q) (hp : IsCoprime p (q : ℤ)) (hξ : |ξb - (p : ℝ) / (q : ℝ)| ≤ 1 / (q : ℝ) ^ 2) (hqlo : Real.log ((2 * X : ℕ) : ℝ) ^ (1031 + 2 * S) ≤ (q : ℝ)) (hqhi : (q : ℝ) ≤ ((2 * X : ℕ) : ℝ) / Real.log ((2 * X : ℕ) : ℝ) ^ (1031 + 2 * S)) (hUD : ((recut977Cutoff ((QL : ℤ) * W) X * ⌊(X : ℝ) ^ ((3 : ℝ) / 7 - 10 * ε)⌋₊ : ℕ) : ℝ) ≤ ((2 * X : ℕ) : ℝ) / Real.log ((2 * X : ℕ) : ℝ) ^ (1031 + 2 * S)) : ∑ d ∈ semArcModuli ((QL : ℤ) * W) X (3 / 7 - 10 * ε) (3 + ε), ‖recut977Product ((QL : ℤ) * W) b X j d ξb a (fun n => if weighted then Real.log (n : ℝ) else (ζ : ArithmeticFunction ℝ) n)‖ ≤ 2 ^ 531 * (X : ℝ) / Real.log (X : ℝ) ^ S := by
  cases weighted with
  | false =>
    have hbridge : ∀ d : ℕ,
        recut977Product ((QL : ℤ) * W) b X j d ξb a (fun n => (ζ : ArithmeticFunction ℝ) n) =
          recut977Product ((QL : ℤ) * W) b X j d ξb a (fun _ => (1 : ℝ)) := by
      intro d
      unfold recut977Product
      refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun n hn => ?_
      have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
      have hz : (fun n : ℕ => (ζ : ArithmeticFunction ℝ) n) n = 1 := by
        change ((ArithmeticFunction.zeta n : ℕ) : ℝ) = 1
        rw [zeta_apply_ne (Nat.ne_of_gt (lt_of_lt_of_le (by norm_num : 0 < 1) hn1))]
        norm_num
      dsimp only at hz ⊢
      rw [hz]
    simp only [Bool.false_eq_true, if_false]
    simp_rw [hbridge]
    have hqlo2 : Real.log ((2 * X : ℕ) : ℝ) ^ (1029 + 2 * (S + 1)) ≤ (q : ℝ) := by
      have heq : 1029 + 2 * (S + 1) = 1031 + 2 * S := by omega
      rw [heq]; exact hqlo
    have hqhi2 : (q : ℝ) ≤ ((2 * X : ℕ) : ℝ) /
        Real.log ((2 * X : ℕ) : ℝ) ^ (1029 + 2 * (S + 1)) := by
      have heq : 1029 + 2 * (S + 1) = 1031 + 2 * S := by omega
      rw [heq]; exact hqhi
    have hUD2 : ((recut977Cutoff ((QL : ℤ) * W) X *
        ⌊(X : ℝ) ^ ((3 : ℝ) / 7 - 10 * ε)⌋₊ : ℕ) : ℝ) ≤
          ((2 * X : ℕ) : ℝ) / Real.log ((2 * X : ℕ) : ℝ) ^ (1029 + 2 * (S + 1)) := by
      have heq : 1029 + 2 * (S + 1) = 1031 + 2 * S := by omega
      rw [heq]; exact hUD
    have hu := recut977_unweighted_bound_m8v3q (S + 1) hQL hW hX8 hlogX2 hε hε' hb hbK
      hbKcop hj a ha haU hUleX hq hp hξ hqlo2 hqhi2 hUD2
    calc
      ∑ d ∈ semArcModuli ((QL : ℤ) * W) X (3 / 7 - 10 * ε) (3 + ε),
        ‖recut977Product ((QL : ℤ) * W) b X j d ξb a (fun _ => (1 : ℝ))‖
        ≤ 2 ^ 523 * (X : ℝ) / Real.log (X : ℝ) ^ (S + 1) := hu
      _ ≤ 2 ^ 531 * (X : ℝ) / Real.log (X : ℝ) ^ S := by
        have hlog1 : (1 : ℝ) ≤ Real.log (X : ℝ) := by linarith
        have hlogpos : 0 < Real.log (X : ℝ) := by linarith
        have hLpow : Real.log (X : ℝ) ^ (S + 1) =
            Real.log (X : ℝ) ^ S * Real.log (X : ℝ) := by rw [pow_succ]
        have hLpos : 0 < Real.log (X : ℝ) ^ S := pow_pos hlogpos S
        calc
          2 ^ 523 * (X : ℝ) / Real.log (X : ℝ) ^ (S + 1)
            = (2 ^ 523 * (X : ℝ) / Real.log (X : ℝ) ^ S) /
                Real.log (X : ℝ) := by
              rw [hLpow]; field_simp
          _ ≤ (2 ^ 523 * (X : ℝ) / Real.log (X : ℝ) ^ S) / 1 := by
              apply div_le_div_of_nonneg_left (by positivity) (by linarith) hlog1
          _ = 2 ^ 523 * (X : ℝ) / Real.log (X : ℝ) ^ S := by rw [div_one]
          _ ≤ 2 ^ 531 * (X : ℝ) / Real.log (X : ℝ) ^ S := by
              apply mul_le_mul_of_nonneg_right _ (by positivity)
              have hp : (2 : ℝ) ^ 531 = (2 : ℝ) ^ 523 * 256 := by
                rw [show (531 : ℕ) = 523 + 8 by norm_num, pow_add]
                norm_num
              rw [hp]
              exact mul_le_mul_of_nonneg_right
                (le_mul_of_one_le_right (by positivity) (by norm_num : (1 : ℝ) ≤ 256))
                (Nat.cast_nonneg X)
  | true =>
    have hw := recut977_weighted_bound_m8v3q S hQL hW hX8 hlogX2 hε hε' hb hbK
      hbKcop hj a ha haU hUleX hKXle hq hp hξ hqlo hqhi hUD
    refine hw.trans ?_
    have hpow : (2 : ℝ) ^ 530 ≤ (2 : ℝ) ^ 531 := by
      have hp : (2 : ℝ) ^ 531 = (2 : ℝ) ^ 530 * 2 := by
        rw [show (531 : ℕ) = 530 + 1 by norm_num]
        exact pow_succ (2 : ℝ) 530
      rw [hp]
      exact le_mul_of_one_le_right (by positivity) (by norm_num : (1 : ℝ) ≤ 2)
    calc
      2 ^ 530 * (X : ℝ) / Real.log (X : ℝ) ^ S
        = 2 ^ 530 * ((X : ℝ) / Real.log (X : ℝ) ^ S) := by ring
      _ ≤ 2 ^ 531 * ((X : ℝ) / Real.log (X : ℝ) ^ S) :=
        mul_le_mul_of_nonneg_right hpow (by positivity)
      _ = 2 ^ 531 * (X : ℝ) / Real.log (X : ℝ) ^ S := by ring

private theorem recut977_typeI_core_m8v3q (S : ℕ) {Q : ℕ} (hQpos : 1 ≤ Q) {W : ℤ} (hW : 0 < W) {X : ℕ} (hX8 : 8 ≤ X) (hlogX2 : 2 ≤ Real.log (X : ℝ)) {ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1 / 100) {b : ℤ} (hb : 0 ≤ b) (hbK : b < (Q : ℤ) * W) (hbKcop : IsCoprime b ((Q : ℤ) * W)) {j : ℕ} (hj : j ≤ X) (a : ℕ → ℝ) (ha : ∀ m, |a m| ≤ recut977CoeffBound m) (haU : ∀ m, recut977Cutoff ((Q : ℤ) * W) X < m → a m = 0) (hUleX : recut977Cutoff ((Q : ℤ) * W) X ≤ X) (hKXle : ((Q : ℝ) * (W : ℝ)) ≤ (X : ℝ)) (weighted : Bool) {α : ℝ} {A B N : ℕ} (hA : 1031 + 2 * S + 3 ≤ A) (hAB : A ≤ B) (hfreq : FreqAdapted false α W N A B Q) (hNpos : 0 < N) (hQXleN : Q * X ≤ N) (hqredLower : Real.log ((2 * X : ℕ) : ℝ) ^ (1031 + 2 * S) ≤ Real.log (N : ℝ) ^ A / (W : ℝ) ^ 2) (hqredUpper : (N : ℝ) / Real.log (N : ℝ) ^ (100 * B) ≤ ((2 * X : ℕ) : ℝ) / Real.log ((2 * X : ℕ) : ℝ) ^ (1031 + 2 * S)) (hL2 : (Real.log (N : ℝ) ^ (100 * B)) ^ 2 ≤ (Real.log (X : ℝ)) ^ (400 * B)) (hKQ : ((Q : ℝ) * (W : ℝ)) ≤ (Real.log (X : ℝ)) ^ (B + 1)) (hUD : ((recut977Cutoff ((Q : ℤ) * W) X * ⌊(X : ℝ) ^ ((3 : ℝ) / 7 - 10 * ε)⌋₊ : ℕ) : ℝ) ≤ ((2 * X : ℕ) : ℝ) / Real.log ((2 * X : ℕ) : ℝ) ^ (1031 + 2 * S)) (hAbsorb : 10000 * Real.pi * (Real.log (X : ℝ)) ^ (500 * B + 200 + S) ≤ (X : ℝ) ^ ((4 : ℝ) / 7)) : ∑ d ∈ semArcModuli ((Q : ℤ) * W) X (3 / 7 - 10 * ε) (3 + ε), ‖recut977Product ((Q : ℤ) * W) b X j d (-((Q : ℝ) * α)) a (fun (n : ℕ) => if weighted then Real.log (n : ℝ) else (ζ : ArithmeticFunction ℝ) n)‖ ≤ 2 ^ 534 * (X : ℝ) / Real.log (X : ℝ) ^ S := by
  let K : ℤ := (Q : ℤ) * W
  let Kr : ℝ := (Q : ℝ) * (W : ℝ)
  have hXpos : 0 < X := by omega
  have hKpos : 0 < K := by dsimp [K]; exact mul_pos (by exact_mod_cast hQpos) hW
  have hKrpos : 0 < Kr := by
    dsimp [Kr]; exact mul_pos (by exact_mod_cast hQpos) (by exact_mod_cast hW)
  have hKreal : (K : ℝ) = Kr := by dsimp [K, Kr]; push_cast; ring
  obtain ⟨a0, q0, hq0, hcop0, hqN0, hminor0, hdisj⟩ :=
    recut977_phase_dichotomy_m8v3q hW hQpos hXpos hQXleN hNpos hfreq
  have hq0pos : 0 < q0 := by omega
  let v : ℕ := K.toNat
  have hvK : (v : ℤ) = K := Int.toNat_of_nonneg hKpos.le
  have hvNat : v = Q * W.natAbs := by
    have hKnat : K = ((Q * W.natAbs : ℕ) : ℤ) := by
      dsimp [K]
      have hWabs : (W.natAbs : ℤ) = W := by rw [Int.natAbs_of_nonneg hW.le]
      rw [hWabs]
    dsimp [v]
    rw [hKnat, Int.toNat_natCast]
  let g : ℕ := Nat.gcd q0 v
  let qred : ℕ := q0 / g
  let pred : ℤ := ((v / g : ℕ) : ℤ) * a0
  have hgpos : 0 < g := Nat.gcd_pos_of_pos_left v hq0pos
  have hqredpos : 0 < qred := by
    dsimp [qred]
    exact Nat.div_pos (Nat.le_of_dvd hq0pos (Nat.gcd_dvd_left q0 v)) hgpos
  have hqred_cop : IsCoprime pred qred := recut977_reduced_coprime_m8v3q hq0pos hcop0
  have hg_le_g2 : g ≤ Nat.gcd q0 (v * v) := by
    apply Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ hq0pos)
    refine Nat.dvd_gcd (Nat.gcd_dvd_left q0 v) ?_
    exact dvd_trans (Nat.gcd_dvd_right q0 v) ⟨v, by ring⟩
  have hminor0' : Real.log (N : ℝ) ^ A / (W : ℝ) ^ 2 ≤
      (q0 : ℝ) / (Nat.gcd q0 (v * v) : ℝ) := by
    have hvn : Q * W.natAbs = v := hvNat.symm
    simpa [hvn, pow_two] using hminor0
  have hqred_ge_g2 : (q0 : ℝ) / (Nat.gcd q0 (v * v) : ℝ) ≤ (qred : ℝ) := by
    have h : q0 / Nat.gcd q0 (v * v) ≤ q0 / g := Nat.div_le_div_left hg_le_g2 hgpos
    have h' : q0 / Nat.gcd q0 (v * v) ≤ qred := by simpa [qred] using h
    have hg2dvd : Nat.gcd q0 (v * v) ∣ q0 := Nat.gcd_dvd_left _ _
    have hg2pos : 0 < Nat.gcd q0 (v * v) := Nat.gcd_pos_of_pos_left _ hq0pos
    have hreal : (q0 : ℝ) / (Nat.gcd q0 (v * v) : ℝ) =
        ((q0 / Nat.gcd q0 (v * v) : ℕ) : ℝ) := by
      rw [Nat.cast_div hg2dvd (by exact_mod_cast hg2pos.ne')]
    rw [hreal]
    exact_mod_cast h'
  have hqlo_qred : Real.log ((2 * X : ℕ) : ℝ) ^ (1031 + 2 * S) ≤ (qred : ℝ) :=
    hqredLower.trans (hminor0'.trans hqred_ge_g2)
  have hqred_le_q0 : (qred : ℝ) ≤ (q0 : ℝ) := by
    exact_mod_cast Nat.div_le_self q0 g
  have hqhi_qred : (qred : ℝ) ≤
      ((2 * X : ℕ) : ℝ) / Real.log ((2 * X : ℕ) : ℝ) ^ (1031 + 2 * S) :=
    hqred_le_q0.trans (hqN0.trans hqredUpper)
  have hratEq : (pred : ℝ) / (qred : ℝ) = Kr * ((a0 : ℝ) / (q0 : ℝ)) := by
    have hv_eq : v = g * (v / g) := (Nat.mul_div_cancel' (Nat.gcd_dvd_right q0 v)).symm
    have hq0_eq : q0 = g * (q0 / g) := (Nat.mul_div_cancel' (Nat.gcd_dvd_left q0 v)).symm
    have hqgpos : 0 < q0 / g := hqredpos
    have hgne : (g : ℝ) ≠ 0 := by exact_mod_cast hgpos.ne'
    have hqgne : ((q0 / g : ℕ) : ℝ) ≠ 0 := by exact_mod_cast hqgpos.ne'
    have hvR : (v : ℝ) = (g : ℝ) * ((v / g : ℕ) : ℝ) := by
      exact_mod_cast hv_eq
    have hqR : (q0 : ℝ) = (g : ℝ) * ((q0 / g : ℕ) : ℝ) := by
      exact_mod_cast hq0_eq
    have hKrV : Kr = (v : ℝ) := by
      rw [← hKreal]
      exact_mod_cast hvK.symm
    have hpredR : (pred : ℝ) = ((v / g : ℕ) : ℝ) * (a0 : ℝ) := by
      change (((((v / g : ℕ) : ℤ) * a0 : ℤ)) : ℝ) = _
      rw [Int.cast_mul, Int.cast_natCast]
    have hqredR : (qred : ℝ) = ((q0 / g : ℕ) : ℝ) := by
      dsimp only [qred]
    rw [hpredR, hqredR, hKrV, hvR, hqR]
    field_simp [hgne, hqgne]
  let ξ0 : ℝ := -((Q : ℝ) * α)
  let ξ1 : ℝ := Kr * ((a0 : ℝ) / (q0 : ℝ))
  let T : ℕ := (((Q : ℤ) * W * ((X + j : ℕ) : ℤ) - 1).toNat)
  have hTle2 : (T : ℝ) ≤ 2 * Kr * X := by
    have hX1I : (1 : ℤ) ≤ (X : ℤ) := by exact_mod_cast (show 1 ≤ X by omega)
    have hK1I : (1 : ℤ) ≤ K := by omega
    have hKX : (1 : ℤ) ≤ K * (X : ℤ) := by
      calc (1 : ℤ) = 1 * 1 := by ring
        _ ≤ K * (X : ℤ) := mul_le_mul hK1I hX1I (by norm_num) (by omega)
    have hj0 : (0 : ℤ) ≤ K * (j : ℤ) := mul_nonneg hKpos.le (Int.natCast_nonneg j)
    have hXj : K * ((X + j : ℕ) : ℤ) = K * (X : ℤ) + K * (j : ℤ) := by push_cast; ring
    have hnonneg : (0 : ℤ) ≤ K * ((X + j : ℕ) : ℤ) - 1 := by linarith
    have hcast : (T : ℤ) = K * ((X + j : ℕ) : ℤ) - 1 := by
      dsimp [T, K]; exact Int.toNat_of_nonneg hnonneg
    have hjZ : (j : ℤ) ≤ (X : ℤ) := by exact_mod_cast hj
    have hkj : K * (j : ℤ) ≤ K * (X : ℤ) := mul_le_mul_of_nonneg_left hjZ hKpos.le
    have hleZ : (T : ℤ) ≤ 2 * K * (X : ℤ) := by
      rw [hcast]; linarith
    have hleR : (T : ℝ) ≤ 2 * (K : ℝ) * (X : ℝ) := by exact_mod_cast hleZ
    calc (T : ℝ) ≤ 2 * (K : ℝ) * (X : ℝ) := hleR
      _ = 2 * Kr * X := by rw [hKreal]
  have hlogT_le : Real.log (T : ℝ) ≤ 3 * Real.log (X : ℝ) := by
    have hTpos : (0 : ℝ) < (T : ℝ) := by
      have hX8I : (8 : ℤ) ≤ (X : ℤ) := by exact_mod_cast hX8
      have hK1I : (1 : ℤ) ≤ K := by omega
      have hKX : (8 : ℤ) ≤ K * (X : ℤ) := by
        calc (8 : ℤ) = 1 * 8 := by ring
          _ ≤ K * (X : ℤ) := mul_le_mul hK1I hX8I (by norm_num) (by omega)
      have hj0 : (0 : ℤ) ≤ K * (j : ℤ) := mul_nonneg hKpos.le (Int.natCast_nonneg j)
      have hXj : K * ((X + j : ℕ) : ℤ) = K * (X : ℤ) + K * (j : ℤ) := by push_cast; ring
      have hcast : (T : ℤ) = K * ((X + j : ℕ) : ℤ) - 1 := by
        dsimp [T, K]
        have h0 : (0 : ℤ) ≤ K * (X : ℤ) + K * (j : ℤ) - 1 := by linarith
        have hdist : K * ((X : ℤ) + (j : ℤ)) = K * (X : ℤ) + K * (j : ℤ) := by ring
        rw [hdist]
        exact Int.toNat_of_nonneg h0
      have hleZ : (1 : ℤ) ≤ (T : ℤ) := by rw [hcast]; linarith
      exact_mod_cast hleZ
    have hTleX2 : (T : ℝ) ≤ 2 * (X : ℝ) ^ 2 := by
      calc (T : ℝ) ≤ 2 * Kr * X := hTle2
        _ ≤ 2 * (X : ℝ) * X := by
          have h1 : Kr ≤ (X : ℝ) := by simpa [hKreal] using hKXle
          have hX0 : (0 : ℝ) ≤ (X : ℝ) := by positivity
          nlinarith only [h1, hX0]
        _ = 2 * (X : ℝ) ^ 2 := by ring
    have hlog := Real.log_le_log hTpos hTleX2
    have hlog2X2 : Real.log (2 * (X : ℝ) ^ 2) =
        Real.log 2 + 2 * Real.log (X : ℝ) := by
      rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]; norm_num
    rw [hlog2X2] at hlog
    have hlog2le : Real.log 2 ≤ Real.log (X : ℝ) :=
      Real.log_le_log (by norm_num) (by exact_mod_cast (show 2 ≤ X by omega))
    linarith
  rcases hdisj with htight | hpert
  · have hξ0 : |ξ0 - (pred : ℝ) / (qred : ℝ)| ≤ 1 / (qred : ℝ) ^ 2 := by
      have h1 : |ξ0 - Kr * ((a0 : ℝ) / (q0 : ℝ))| ≤ 1 / (Kr * (q0 : ℝ) ^ 2) := by
        have hEq : ξ0 - Kr * ((a0 : ℝ) / (q0 : ℝ)) =
            Kr * (-(α / (W : ℝ)) - (a0 : ℝ) / (q0 : ℝ)) := by
          have hWne : (W : ℝ) ≠ 0 := by exact_mod_cast hW.ne'
          dsimp [ξ0, Kr]; field_simp
        have hKrq0pos : 0 < Kr * (q0 : ℝ) := mul_pos hKrpos (by exact_mod_cast hq0pos)
        have ht := htight
        have h1' := mul_le_mul_of_nonneg_left ht hKrpos.le
        rw [hEq, abs_mul, abs_of_pos hKrpos]
        refine h1'.trans_eq ?_
        have hq0ne : (q0 : ℝ) ≠ 0 := by exact_mod_cast hq0pos.ne'
        field_simp [hq0ne]
        dsimp only [Kr]
        ring
      have h2 : 1 / (Kr * (q0 : ℝ) ^ 2) ≤ 1 / (qred : ℝ) ^ 2 := by
        have hKr1 : (1 : ℝ) ≤ Kr := by
          dsimp [Kr]
          have h1Q : (1 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hQpos
          have h1W : (1 : ℝ) ≤ (W : ℝ) := by exact_mod_cast (show 1 ≤ W by omega)
          calc (1 : ℝ) = 1 * 1 := by ring
            _ ≤ (Q : ℝ) * (W : ℝ) := mul_le_mul h1Q h1W (by norm_num) (by positivity)
        have hqred_le : (qred : ℝ) ≤ (q0 : ℝ) := hqred_le_q0
        have hqr0 : (0 : ℝ) ≤ (qred : ℝ) := by positivity
        have hq0R0 : (0 : ℝ) ≤ (q0 : ℝ) := by positivity
        have hsq : (qred : ℝ) ^ 2 ≤ Kr * (q0 : ℝ) ^ 2 := by
          calc
            (qred : ℝ) ^ 2 ≤ (q0 : ℝ) ^ 2 := pow_le_pow_left₀ hqr0 hqred_le 2
            _ ≤ Kr * (q0 : ℝ) ^ 2 := by
              have hsq0 : 0 ≤ (q0 : ℝ) ^ 2 := sq_nonneg _
              nlinarith only [hKr1, hsq0]
        exact one_div_le_one_div_of_le (by positivity) hsq
      rw [hratEq]
      exact h1.trans h2
    have hmain := recut977_product_bound_of_rational_m8v3q S hQpos hW hX8 hlogX2 hε hε'
      hb hbK hbKcop hj a ha haU hUleX hKXle weighted hqredpos hqred_cop hξ0 hqlo_qred hqhi_qred hUD
    have hgoal : (∑ d ∈ semArcModuli ((Q : ℤ) * W) X (3 / 7 - 10 * ε) (3 + ε),
        ‖recut977Product ((Q : ℤ) * W) b X j d (-((Q : ℝ) * α)) a
          (fun (n : ℕ) => if weighted then Real.log (n : ℝ) else (ζ : ArithmeticFunction ℝ) n)‖) =
        ∑ d ∈ semArcModuli ((Q : ℤ) * W) X (3 / 7 - 10 * ε) (3 + ε),
          ‖recut977Product ((Q : ℤ) * W) b X j d ξ0 a
            (fun (n : ℕ) => if weighted then Real.log (n : ℝ) else (ζ : ArithmeticFunction ℝ) n)‖ := by
      simp only [ξ0]
    rw [hgoal]
    refine hmain.trans ?_
    have hXden : 0 ≤ (X : ℝ) / Real.log (X : ℝ) ^ S := by positivity
    calc
      2 ^ 531 * (X : ℝ) / Real.log (X : ℝ) ^ S
        = (2 : ℝ) ^ 531 * ((X : ℝ) / Real.log (X : ℝ) ^ S) := by ring
      _ ≤ (2 : ℝ) ^ 534 * ((X : ℝ) / Real.log (X : ℝ) ^ S) := by
        apply mul_le_mul_of_nonneg_right _ hXden
        have hp : (2 : ℝ) ^ 534 = (2 : ℝ) ^ 531 * 8 := by
          rw [show (534 : ℕ) = 531 + 3 by norm_num, pow_add]
          norm_num
        rw [hp]
        exact le_mul_of_one_le_right (by positivity) (by norm_num : (1 : ℝ) ≤ 8)
      _ = 2 ^ 534 * (X : ℝ) / Real.log (X : ℝ) ^ S := by ring
  · have hξ1 : |ξ1 - (pred : ℝ) / (qred : ℝ)| ≤ 1 / (qred : ℝ) ^ 2 := by
      have h0 : ξ1 = (pred : ℝ) / (qred : ℝ) := by
        dsimp [ξ1]
        rw [hratEq]
      rw [h0, sub_self, abs_zero]
      positivity
    have hmain1 := recut977_product_bound_of_rational_m8v3q S hQpos hW hX8 hlogX2 hε hε'
      hb hbK hbKcop hj a ha haU hUleX hKXle weighted hqredpos hqred_cop hξ1 hqlo_qred hqhi_qred hUD
    have hβ : ∀ n, 1 ≤ n →
        n ≤ ((Q : ℤ) * W * ((X + j : ℕ) : ℤ) - 1).toNat →
        |(fun (n : ℕ) => if weighted then Real.log (n : ℝ) else (ζ : ArithmeticFunction ℝ) n) n|
          ≤ 3 * Real.log (X : ℝ) := by
      intro n hn1 hnT
      cases weighted with
      | false =>
        have hz : (ζ : ArithmeticFunction ℝ) n = 1 := by
          change ((ArithmeticFunction.zeta n : ℕ) : ℝ) = 1
          rw [zeta_apply_ne (Nat.ne_of_gt (lt_of_lt_of_le (by norm_num : 0 < 1) hn1))]
          norm_num
        simp only [Bool.false_eq_true, if_false, hz, abs_one]
        linarith [show (1 : ℝ) ≤ Real.log (X : ℝ) by linarith]
      | true =>
        have hlog_nonneg : 0 ≤ Real.log (n : ℝ) := Real.log_natCast_nonneg n
        have hnT' : (n : ℝ) ≤ (T : ℝ) := by
          dsimp [T]; exact_mod_cast hnT
        have hlog_le : Real.log (n : ℝ) ≤ Real.log (T : ℝ) :=
          Real.log_le_log (by exact_mod_cast (show 0 < n by omega)) hnT'
        simp only [if_true, abs_of_nonneg hlog_nonneg]
        linarith [hlogT_le]
    have hphase : ∀ z : ℝ, 0 ≤ z → z ≤ 3 * ((Q : ℝ) * (W : ℝ)) * X →
        ‖eC ((ξ0 / ((Q : ℝ) * (W : ℝ))) * z) -
          eC ((ξ1 / ((Q : ℝ) * (W : ℝ))) * z)‖ ≤
            6 * Real.pi * ((Q : ℝ) * (W : ℝ)) ^ 3 *
              (Real.log (N : ℝ) ^ (100 * B)) ^ 2 / X := by
      intro z hz0 hz3
      have hEq0 : (ξ0 / Kr) = -(α / (W : ℝ)) := by
        have hWne : (W : ℝ) ≠ 0 := by exact_mod_cast hW.ne'
        dsimp [ξ0, Kr]; field_simp
      have hEq1 : (ξ1 / Kr) = (a0 : ℝ) / (q0 : ℝ) := by
        dsimp [ξ1]; field_simp
      have h3 : z ≤ 3 * Kr * X := by simpa [Kr] using hz3
      have hpH := hpert z hz0 h3
      have hz1 := hEq0
      have hz2 := hEq1
      rw [hz1, hz2]
      simpa [Kr] using hpH
    have hpertBound := recut977_perturbation_error_m8v3q S (b := b) hQpos hW hX8 hlogX2 hε hε'
      hj a ha haU hUleX hKXle
      (fun (n : ℕ) => if weighted then Real.log (n : ℝ) else (ζ : ArithmeticFunction ℝ) n) hβ
      (B := B) (by simpa [Kr] using hKQ) (L := Real.log (N : ℝ) ^ (100 * B))
      (by positivity) hL2 (ξ0 := ξ0) (ξ1 := ξ1) hphase hAbsorb
    have hgoal : (∑ d ∈ semArcModuli ((Q : ℤ) * W) X (3 / 7 - 10 * ε) (3 + ε),
        ‖recut977Product ((Q : ℤ) * W) b X j d (-((Q : ℝ) * α)) a
          (fun (n : ℕ) => if weighted then Real.log (n : ℝ) else (ζ : ArithmeticFunction ℝ) n)‖) =
        ∑ d ∈ semArcModuli ((Q : ℤ) * W) X (3 / 7 - 10 * ε) (3 + ε),
          ‖recut977Product ((Q : ℤ) * W) b X j d ξ0 a
            (fun (n : ℕ) => if weighted then Real.log (n : ℝ) else (ζ : ArithmeticFunction ℝ) n)‖ := by
      simp only [ξ0]
    rw [hgoal]
    have htri : ∀ d ∈ semArcModuli ((Q : ℤ) * W) X (3 / 7 - 10 * ε) (3 + ε),
        ‖recut977Product ((Q : ℤ) * W) b X j d ξ0 a
          (fun (n : ℕ) => if weighted then Real.log (n : ℝ) else (ζ : ArithmeticFunction ℝ) n)‖ ≤
        ‖recut977Product ((Q : ℤ) * W) b X j d ξ1 a
          (fun (n : ℕ) => if weighted then Real.log (n : ℝ) else (ζ : ArithmeticFunction ℝ) n)‖ +
        ‖recut977Product ((Q : ℤ) * W) b X j d ξ0 a
            (fun (n : ℕ) => if weighted then Real.log (n : ℝ) else (ζ : ArithmeticFunction ℝ) n) -
          recut977Product ((Q : ℤ) * W) b X j d ξ1 a
            (fun (n : ℕ) => if weighted then Real.log (n : ℝ) else (ζ : ArithmeticFunction ℝ) n)‖ := by
      intro d hd
      have h := norm_add_le
        (recut977Product ((Q : ℤ) * W) b X j d ξ1 a
          (fun (n : ℕ) => if weighted then Real.log (n : ℝ) else (ζ : ArithmeticFunction ℝ) n))
        (recut977Product ((Q : ℤ) * W) b X j d ξ0 a
            (fun (n : ℕ) => if weighted then Real.log (n : ℝ) else (ζ : ArithmeticFunction ℝ) n) -
          recut977Product ((Q : ℤ) * W) b X j d ξ1 a
            (fun (n : ℕ) => if weighted then Real.log (n : ℝ) else (ζ : ArithmeticFunction ℝ) n))
      have heq : recut977Product ((Q : ℤ) * W) b X j d ξ1 a
          (fun (n : ℕ) => if weighted then Real.log (n : ℝ) else (ζ : ArithmeticFunction ℝ) n) +
          (recut977Product ((Q : ℤ) * W) b X j d ξ0 a
            (fun (n : ℕ) => if weighted then Real.log (n : ℝ) else (ζ : ArithmeticFunction ℝ) n) -
          recut977Product ((Q : ℤ) * W) b X j d ξ1 a
            (fun (n : ℕ) => if weighted then Real.log (n : ℝ) else (ζ : ArithmeticFunction ℝ) n)) =
          recut977Product ((Q : ℤ) * W) b X j d ξ0 a
            (fun (n : ℕ) => if weighted then Real.log (n : ℝ) else (ζ : ArithmeticFunction ℝ) n) := by ring
      rwa [heq] at h
    calc
      ∑ d ∈ semArcModuli ((Q : ℤ) * W) X (3 / 7 - 10 * ε) (3 + ε),
          ‖recut977Product ((Q : ℤ) * W) b X j d ξ0 a
            (fun (n : ℕ) => if weighted then Real.log (n : ℝ) else (ζ : ArithmeticFunction ℝ) n)‖
        ≤ (∑ d ∈ semArcModuli ((Q : ℤ) * W) X (3 / 7 - 10 * ε) (3 + ε),
            ‖recut977Product ((Q : ℤ) * W) b X j d ξ1 a
              (fun (n : ℕ) => if weighted then Real.log (n : ℝ) else (ζ : ArithmeticFunction ℝ) n)‖) +
          (∑ d ∈ semArcModuli ((Q : ℤ) * W) X (3 / 7 - 10 * ε) (3 + ε),
            ‖recut977Product ((Q : ℤ) * W) b X j d ξ0 a
                (fun (n : ℕ) => if weighted then Real.log (n : ℝ) else (ζ : ArithmeticFunction ℝ) n) -
              recut977Product ((Q : ℤ) * W) b X j d ξ1 a
                (fun (n : ℕ) => if weighted then Real.log (n : ℝ) else (ζ : ArithmeticFunction ℝ) n)‖) := by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_le_sum htri
      _ ≤ 2 ^ 531 * (X : ℝ) / Real.log (X : ℝ) ^ S +
            (X : ℝ) / Real.log (X : ℝ) ^ S := add_le_add hmain1 hpertBound
      _ ≤ 2 ^ 534 * (X : ℝ) / Real.log (X : ℝ) ^ S := by
        have hlogSpos : 0 < Real.log (X : ℝ) ^ S := pow_pos (by linarith) S
        have hXden : 0 ≤ (X : ℝ) / Real.log (X : ℝ) ^ S := by positivity
        have hsum : 2 ^ 531 * (X : ℝ) / Real.log (X : ℝ) ^ S +
            (X : ℝ) / Real.log (X : ℝ) ^ S =
            ((2 : ℝ) ^ 531 + 1) * ((X : ℝ) / Real.log (X : ℝ) ^ S) := by ring
        rw [hsum]
        calc
          ((2 : ℝ) ^ 531 + 1) * ((X : ℝ) / Real.log (X : ℝ) ^ S)
            ≤ (2 : ℝ) ^ 534 * ((X : ℝ) / Real.log (X : ℝ) ^ S) := by
              apply mul_le_mul_of_nonneg_right _ hXden
              have hp : (2 : ℝ) ^ 534 = (2 : ℝ) ^ 531 * 8 := by
                rw [show (534 : ℕ) = 531 + 3 by norm_num, pow_add]
                norm_num
              rw [hp]
              have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ 531 := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
              calc
                (2 : ℝ) ^ 531 + 1 ≤ (2 : ℝ) ^ 531 + (2 : ℝ) ^ 531 := by
                  rw [add_comm]
                  exact add_le_add_left h1 ((2 : ℝ) ^ 531)
                _ = (2 : ℝ) ^ 531 * 2 := by rw [mul_comm, two_mul]
                _ ≤ (2 : ℝ) ^ 531 * 8 :=
                  mul_le_mul_of_nonneg_left (by norm_num : (2 : ℝ) ≤ 8) (by positivity)
          _ = 2 ^ 534 * (X : ℝ) / Real.log (X : ℝ) ^ S := by ring


set_option maxHeartbeats 1000000

/-- LEAF: MEDIUM. CONDITIONAL. Teräväinen, The Goldbach problem for primes that are sums of two
squares plus one, Mathematika 64, 20 to 70, 2018, DOI 10.1112/S0025579317000341.
Lemma 8.1 pages 30 to 31 and Section 10.4 page 42 of arXiv:1611.08585v2.
The short convolution factor has length at most the Vaughan cutoff.
Write log of the inner factor as log of the product minus log of the short factor.
Partial summation then uses a common product endpoint. -/
theorem leaf_977_typeI (S : ℕ) :
    ∃ A₀ : ℕ, ∀ A B : ℕ, A₀ ≤ A → A ≤ B → ∀ W : ℤ, 0 < W →
      ∃ C : ℝ, 0 ≤ C ∧ ∃ N₀ : ℕ, ∀ N Q X : ℕ, N₀ ≤ N →
        1 ≤ Q → (Q : ℝ) ≤ Real.log N ^ B →
        N ≤ 3 * Q * (X + 1) → 3 * Q * X ≤ N + 3 * Q →
        let K := (Q : ℤ) * W
        ∀ b : ℤ, 0 ≤ b → b < K → IsCoprime b K →
        ∀ α : ℝ, FreqAdapted false α W N A B Q →
        ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 100 →
        ∀ j ≤ X, ∀ (a : ℕ → ℝ) (weighted : Bool),
          (∀ m, |a m| ≤ recut977CoeffBound m) →
          (∀ m, recut977Cutoff K X < m → a m = 0) →
          ∑ d ∈ semArcModuli K X (3 / 7 - 10 * ε) (3 + ε),
            ‖recut977Product K b X j d (-((Q : ℝ) * α)) a
              (fun n => if weighted then Real.log n else (ζ : ArithmeticFunction ℝ) n)‖
            ≤ C * X / Real.log X ^ S := by
  refine ⟨1031 + 2 * S + 3, ?_⟩
  intro A B hA hAB W hW
  let Texp : ℕ := 1031 + 2 * S
  let KexpUD : ℕ := B + 1 + 3 * Texp
  let KexpAbs : ℕ := 500 * B + 200 + S + 2
  let C0 : ℝ := 2 + 3 * (2 : ℝ) ^ Texp + (W : ℝ) ^ 2 * (2 : ℝ) ^ Texp +
    6 * (3 : ℝ) ^ B * (2 : ℝ) ^ Texp + 5 * (Texp : ℝ) + 100000
  have hev : ∀ᶠ X : ℝ in Filter.atTop,
      Real.exp C0 ≤ X ∧
      Real.log X ^ KexpUD ≤ X ^ ((1 : ℝ) / 100) ∧
      Real.log X ^ KexpAbs ≤ X ^ ((1 : ℝ) / 100) := by
    have h1 := Filter.eventually_ge_atTop (Real.exp C0)
    have h2 := eventually_log_pow_le_rpow KexpUD (by norm_num : (0 : ℝ) < 1 / 100)
    have h3 := eventually_log_pow_le_rpow KexpAbs (by norm_num : (0 : ℝ) < 1 / 100)
    filter_upwards [h1, h2, h3] with X hx h2x h3x using ⟨hx, h2x, h3x⟩
  obtain ⟨Y, hY⟩ := Filter.eventually_atTop.mp hev
  let L₀ : ℕ := max (Nat.ceil (max Y 1)) 100
  obtain ⟨N₀, hN₀⟩ := phase_scale_bounds B L₀ W hW
  refine ⟨2 ^ 534 + 1, by positivity, N₀, ?_⟩
  intro N Q X hN hQ hQlog hNX hXN
  intro K
  intro b hb hbK hbKcop α hα ε hε hε' j hj a weighted
  intro ha haU
  let Kr : ℝ := (Q : ℝ) * (W : ℝ)
  have hQpos : 1 ≤ Q := hQ
  obtain ⟨hXL, hX12, h3QN, hlogNle3, hQW, hWlogN⟩ := hN₀ N Q X hN hQ hQlog hNX hXN
  have hYleX : Y ≤ (X : ℝ) := by
    have h1 : Y ≤ (max Y 1 : ℝ) := le_max_left _ _
    have h2 : (max Y 1 : ℝ) ≤ ((Nat.ceil (max Y 1) : ℕ) : ℝ) := Nat.le_ceil _
    have h3 : ((Nat.ceil (max Y 1) : ℕ) : ℝ) ≤ (L₀ : ℝ) := by
      exact_mod_cast (le_max_left (Nat.ceil (max Y 1)) 100)
    have h4 : (L₀ : ℝ) ≤ (X : ℝ) := by exact_mod_cast hXL
    linarith
  obtain ⟨hXexp, hYUD, hYAbs⟩ := hY (X : ℝ) hYleX
  have hXpos : 0 < X := by omega
  have hXposR : (0 : ℝ) < (X : ℝ) := by exact_mod_cast hXpos
  have hX1R : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast (show 1 ≤ X by omega)
  have hX12R : (12 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX12
  have hlogXgeC0 : C0 ≤ Real.log (X : ℝ) :=
    (Real.le_log_iff_exp_le hXposR).mpr hXexp
  have h2Tpos : 0 ≤ (2 : ℝ) ^ Texp := by positivity
  have h3Bpos : 0 ≤ (3 : ℝ) ^ B := by positivity
  have hW2pos : 0 ≤ (W : ℝ) ^ 2 := sq_nonneg _
  have hTnonneg : 0 ≤ (Texp : ℝ) := Nat.cast_nonneg _
  have hC0_2 : (2 : ℝ) ≤ C0 := by
    dsimp [C0]
    nlinarith only [h2Tpos, h3Bpos, hW2pos, hTnonneg,
      mul_nonneg h3Bpos h2Tpos, mul_nonneg hW2pos h2Tpos]
  have hC0_2T : 3 * (2 : ℝ) ^ Texp ≤ C0 := by
    dsimp [C0]
    nlinarith only [h2Tpos, h3Bpos, hW2pos, hTnonneg,
      mul_nonneg h3Bpos h2Tpos, mul_nonneg hW2pos h2Tpos]
  have hC0_W : (W : ℝ) ^ 2 * (2 : ℝ) ^ Texp ≤ C0 := by
    dsimp [C0]
    nlinarith only [h2Tpos, h3Bpos, hW2pos, hTnonneg,
      mul_nonneg h3Bpos h2Tpos]
  have hC0_3 : 6 * (3 : ℝ) ^ B * (2 : ℝ) ^ Texp ≤ C0 := by
    dsimp [C0]
    nlinarith only [h2Tpos, h3Bpos, hW2pos, hTnonneg,
      mul_nonneg hW2pos h2Tpos, mul_nonneg h3Bpos h2Tpos]
  have hC0_T : 5 * (Texp : ℝ) ≤ C0 := by
    dsimp [C0]
    nlinarith only [h2Tpos, h3Bpos, hW2pos, hTnonneg,
      mul_nonneg h3Bpos h2Tpos, mul_nonneg hW2pos h2Tpos]
  have hC0_big : (100000 : ℝ) ≤ C0 := by
    dsimp [C0]
    nlinarith only [h2Tpos, h3Bpos, hW2pos, hTnonneg,
      mul_nonneg h3Bpos h2Tpos, mul_nonneg hW2pos h2Tpos]
  have hlogX2 : 2 ≤ Real.log (X : ℝ) := le_trans hC0_2 hlogXgeC0
  have hlogX1 : 1 ≤ Real.log (X : ℝ) := by linarith
  have hlogXpos : 0 < Real.log (X : ℝ) := by linarith
  have hlogXgeT : 5 * (Texp : ℝ) ≤ Real.log (X : ℝ) := le_trans hC0_T hlogXgeC0
  have hX8 : 8 ≤ X := by omega
  have hlog2le1 : Real.log 2 ≤ 1 := by
    have h2le : (2 : ℝ) ≤ Real.exp 1 := by
      have := Real.add_one_le_exp (1 : ℝ)
      linarith
    have := Real.log_le_log (by norm_num : (0 : ℝ) < 2) h2le
    simpa using this
  have hXleN : X ≤ N := by
    have h3QN' : 3 * Q ≤ N := h3QN
    have hXN' : 3 * Q * X ≤ N + 3 * Q := hXN
    nlinarith only [h3QN', hXN', hQpos]
  have hQXleN : Q * X ≤ N := by
    have h3QN' : 3 * Q ≤ N := h3QN
    have hXN' : 3 * Q * X ≤ N + 3 * Q := hXN
    nlinarith only [h3QN', hXN', hQpos]
  have hNpos : 0 < N := by omega
  have hlogNge : Real.log (X : ℝ) ≤ Real.log (N : ℝ) :=
    Real.log_le_log hXposR (by exact_mod_cast hXleN)
  have hlogN1 : 1 ≤ Real.log (N : ℝ) := le_trans hlogX1 hlogNge
  have hlogNpos : 0 < Real.log (N : ℝ) := by linarith
  have hKQ : Kr ≤ (Real.log (X : ℝ)) ^ (B + 1) := by
    dsimp [Kr]
    exact hQW
  have hlogPow_le_X : ∀ k : ℕ, k ≤ KexpUD → (Real.log (X : ℝ)) ^ k ≤ (X : ℝ) := by
    intro k hk
    calc
      (Real.log (X : ℝ)) ^ k ≤ (Real.log (X : ℝ)) ^ KexpUD :=
        pow_le_pow_right₀ hlogX1 hk
      _ ≤ (X : ℝ) ^ ((1 : ℝ) / 100) := hYUD
      _ ≤ (X : ℝ) := by
        calc (X : ℝ) ^ ((1 : ℝ) / 100) ≤ (X : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hX1R (by norm_num)
          _ = (X : ℝ) := Real.rpow_one _
  have hKXle : Kr ≤ (X : ℝ) := by
    calc Kr ≤ (Real.log (X : ℝ)) ^ (B + 1) := hKQ
      _ ≤ (X : ℝ) := hlogPow_le_X (B + 1) (by dsimp [KexpUD]; omega)
  have hKpos : 0 < K := by dsimp [K]; exact mul_pos (by exact_mod_cast hQpos) hW
  have hKrpos : 0 < Kr := by
    dsimp [Kr]; exact mul_pos (by exact_mod_cast hQpos) (by exact_mod_cast hW)
  have hKreal : (K : ℝ) = Kr := by dsimp [K, Kr]; push_cast; ring
  have hUleX : recut977Cutoff ((Q : ℤ) * W) X ≤ X := by
    let U : ℕ := recut977Cutoff K X
    have hUle : ((U : ℕ) : ℝ) ≤ ((K : ℝ) * (X : ℝ)) ^ ((1 : ℝ) / 3) / 2 := by
      dsimp [U, recut977Cutoff]
      exact Nat.floor_le (div_nonneg
        (Real.rpow_nonneg (by positivity : (0 : ℝ) ≤ (K : ℝ) * (X : ℝ)) _)
        (by norm_num))
    have hbase : ((K : ℝ) * (X : ℝ)) ≤ (X : ℝ) ^ 2 := by
      have h1 : (K : ℝ) * (X : ℝ) ≤ (X : ℝ) * (X : ℝ) := by
        exact mul_le_mul_of_nonneg_right (by simpa [hKreal] using hKXle) (by positivity)
      calc (K : ℝ) * (X : ℝ) ≤ (X : ℝ) * (X : ℝ) := h1
        _ = (X : ℝ) ^ 2 := by ring
    have hpow : ((K : ℝ) * (X : ℝ)) ^ ((1 : ℝ) / 3) ≤ (X : ℝ) ^ ((2 : ℝ) / 3) := by
      have h1 : ((K : ℝ) * (X : ℝ)) ^ ((1 : ℝ) / 3) ≤
          ((X : ℝ) ^ (2 : ℕ)) ^ ((1 : ℝ) / 3) :=
        Real.rpow_le_rpow (by positivity) hbase (by norm_num)
      have h2 : ((X : ℝ) ^ (2 : ℕ)) ^ ((1 : ℝ) / 3) = (X : ℝ) ^ ((2 : ℝ) / 3) := by
        rw [← Real.rpow_natCast (X : ℝ) 2, ← Real.rpow_mul hXposR.le]
        norm_num
      rwa [h2] at h1
    have hXpow23 : (X : ℝ) ^ ((2 : ℝ) / 3) ≤ (X : ℝ) := by
      calc (X : ℝ) ^ ((2 : ℝ) / 3) ≤ (X : ℝ) ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hX1R (by norm_num)
        _ = (X : ℝ) := Real.rpow_one _
    have hleR : ((U : ℕ) : ℝ) ≤ (X : ℝ) := by
      have h1 : ((K : ℝ) * (X : ℝ)) ^ ((1 : ℝ) / 3) ≤ (X : ℝ) := hpow.trans hXpow23
      have h2 : 0 ≤ ((K : ℝ) * (X : ℝ)) ^ ((1 : ℝ) / 3) := by positivity
      linarith
    have hnat : U ≤ X := by exact_mod_cast hleR
    simpa [U, K] using hnat
  have hUD : ((recut977Cutoff ((Q : ℤ) * W) X *
      ⌊(X : ℝ) ^ ((3 : ℝ) / 7 - 10 * ε)⌋₊ : ℕ) : ℝ) ≤
        ((2 * X : ℕ) : ℝ) / Real.log ((2 * X : ℕ) : ℝ) ^ (1031 + 2 * S) := by
    have hDle : ((⌊(X : ℝ) ^ ((3 : ℝ) / 7 - 10 * ε)⌋₊ : ℕ) : ℝ) ≤ (X : ℝ) ^ ((3 : ℝ) / 7) := by
      have hfloor : ((⌊(X : ℝ) ^ ((3 : ℝ) / 7 - 10 * ε)⌋₊ : ℕ) : ℝ) ≤
          (X : ℝ) ^ ((3 : ℝ) / 7 - 10 * ε) := by
        push_cast
        exact Nat.floor_le
          (Real.rpow_nonneg (by positivity : (0 : ℝ) ≤ (X : ℝ)) _)
      have hpowle : (X : ℝ) ^ ((3 : ℝ) / 7 - 10 * ε) ≤ (X : ℝ) ^ ((3 : ℝ) / 7) :=
        Real.rpow_le_rpow_of_exponent_le hX1R (by linarith)
      exact hfloor.trans hpowle
    have hUleR : ((recut977Cutoff ((Q : ℤ) * W) X : ℕ) : ℝ) ≤
        (X : ℝ) ^ ((1 : ℝ) / 3) * (Real.log (X : ℝ)) ^ ((B + 1 : ℝ) / 3) / 2 := by
      have hU1 : ((recut977Cutoff ((Q : ℤ) * W) X : ℕ) : ℝ) ≤
          ((Kr * (X : ℝ)) ^ ((1 : ℝ) / 3)) / 2 := by
        dsimp [recut977Cutoff, Kr]
        push_cast
        exact Nat.floor_le (by positivity)
      have hKXr : Kr * (X : ℝ) ≤ (X : ℝ) * (Real.log (X : ℝ)) ^ (B + 1) := by
        have h := mul_le_mul_of_nonneg_right hKQ (by positivity : (0 : ℝ) ≤ (X : ℝ))
        simpa [mul_comm] using h
      have hpow := Real.rpow_le_rpow (by positivity) hKXr (by norm_num : (0 : ℝ) ≤ 1 / 3)
      have hmulrpow : ((X : ℝ) * (Real.log (X : ℝ)) ^ (B + 1)) ^ ((1 : ℝ) / 3) =
          (X : ℝ) ^ ((1 : ℝ) / 3) *
            (Real.log (X : ℝ)) ^ ((B + 1 : ℝ) / 3) := by
        rw [Real.mul_rpow (by positivity) (by positivity)]
        congr 1
        rw [← Real.rpow_natCast (Real.log (X : ℝ)) (B + 1),
          ← Real.rpow_mul (by positivity)]
        congr 1
        push_cast; ring
      calc
        ((recut977Cutoff ((Q : ℤ) * W) X : ℕ) : ℝ)
          ≤ ((Kr * (X : ℝ)) ^ ((1 : ℝ) / 3)) / 2 := hU1
        _ ≤ ((X : ℝ) * (Real.log (X : ℝ)) ^ (B + 1)) ^ ((1 : ℝ) / 3) / 2 := by
          exact div_le_div_of_nonneg_right hpow (by norm_num)
        _ = (X : ℝ) ^ ((1 : ℝ) / 3) * (Real.log (X : ℝ)) ^ ((B + 1 : ℝ) / 3) / 2 := by
          rw [hmulrpow]
    have hUD1 : ((recut977Cutoff ((Q : ℤ) * W) X *
        ⌊(X : ℝ) ^ ((3 : ℝ) / 7 - 10 * ε)⌋₊ : ℕ) : ℝ) ≤
        ((X : ℝ) ^ ((1 : ℝ) / 3) * (Real.log (X : ℝ)) ^ ((B + 1 : ℝ) / 3) / 2) *
          (X : ℝ) ^ ((3 : ℝ) / 7) := by
      rw [Nat.cast_mul]
      exact mul_le_mul hUleR hDle (by positivity) (by positivity)
    have hlogpow_le : (Real.log (X : ℝ)) ^ ((B + 1 : ℝ) / 3) ≤ (X : ℝ) ^ ((1 : ℝ) / 100) := by
      have h1 : (Real.log (X : ℝ)) ^ ((B + 1 : ℝ) / 3) ≤
          (Real.log (X : ℝ)) ^ (B + 1) := by
        have hle : ((B + 1 : ℝ) / 3) ≤ ((B + 1 : ℕ) : ℝ) := by
          push_cast; nlinarith only [show (0 : ℝ) ≤ (B : ℝ) from by positivity]
        have hlogeq : (Real.log (X : ℝ)) ^ (B + 1) =
            (Real.log (X : ℝ)) ^ ((B + 1 : ℕ) : ℝ) := by rw [Real.rpow_natCast]
        rw [hlogeq]
        exact Real.rpow_le_rpow_of_exponent_le hlogX1 hle
      have h2 : (Real.log (X : ℝ)) ^ (B + 1) ≤
          (Real.log (X : ℝ)) ^ KexpUD := pow_le_pow_right₀ hlogX1 (by dsimp [KexpUD]; omega)
      have h3 : (Real.log (X : ℝ)) ^ KexpUD ≤ (X : ℝ) ^ ((1 : ℝ) / 100) := hYUD
      exact h1.trans (h2.trans h3)
    have hlog2X : Real.log ((2 * X : ℕ) : ℝ) ≤ 2 * Real.log (X : ℝ) := by
      have hcast : ((2 * X : ℕ) : ℝ) = 2 * (X : ℝ) := by push_cast; ring
      rw [hcast, Real.log_mul (by norm_num) (by positivity)]
      have hlog2leX : Real.log 2 ≤ Real.log (X : ℝ) :=
        Real.log_le_log (by norm_num) (by exact_mod_cast (show 2 ≤ X by omega))
      linarith
    have hlog2Xpos : 0 < Real.log ((2 * X : ℕ) : ℝ) := by
      have hcast : ((2 * X : ℕ) : ℝ) = 2 * (X : ℝ) := by push_cast; ring
      rw [hcast, Real.log_mul (by norm_num) (by positivity)]
      have hlog2pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
      linarith
    apply (le_div_iff₀ (pow_pos hlog2Xpos (1031 + 2 * S))).mpr ?_
    have hpowlog_le : (Real.log ((2 * X : ℕ) : ℝ)) ^ (1031 + 2 * S) ≤
        (2 : ℝ) ^ Texp * (Real.log (X : ℝ)) ^ Texp := by
      have h1 := pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ Real.log ((2 * X : ℕ) : ℝ))
        hlog2X (1031 + 2 * S)
      calc
        (Real.log ((2 * X : ℕ) : ℝ)) ^ (1031 + 2 * S)
          ≤ (2 * Real.log (X : ℝ)) ^ (1031 + 2 * S) := h1
        _ = (2 : ℝ) ^ Texp * (Real.log (X : ℝ)) ^ Texp := by
          rw [mul_pow]
    have hlogT_le : (Real.log (X : ℝ)) ^ Texp ≤
        (Real.log (X : ℝ)) ^ ((B + 1 : ℝ) / 3 + Texp) := by
      have heq : ((B + 1 : ℝ) / 3 + Texp) = (B + 1 : ℝ) / 3 + (Texp : ℝ) := by push_cast; ring
      rw [heq, Real.rpow_add hlogXpos]
      have hbase : (1 : ℝ) ≤ (Real.log (X : ℝ)) ^ ((B + 1 : ℝ) / 3) := by
        have := Real.one_le_rpow hlogX1 (by positivity : (0:ℝ)≤(B+1:ℝ)/3)
        simpa using this
      rw [Real.rpow_natCast]
      calc (Real.log (X : ℝ)) ^ Texp = 1 * (Real.log (X : ℝ)) ^ Texp := by ring
        _ ≤ (Real.log (X : ℝ)) ^ ((B + 1 : ℝ) / 3) * (Real.log (X : ℝ)) ^ Texp := by
          exact mul_le_mul_of_nonneg_right hbase (by positivity)
    have hlogT_leUD : (Real.log (X : ℝ)) ^ ((B + 1 : ℝ) / 3 + Texp) ≤ (X : ℝ) ^ ((1 : ℝ) / 100) := by
      have h1 : (Real.log (X : ℝ)) ^ ((B + 1 : ℝ) / 3 + Texp) ≤
          (Real.log (X : ℝ)) ^ KexpUD := by
        have hle : ((B + 1 : ℝ) / 3 + Texp) ≤ (KexpUD : ℝ) := by
          dsimp [KexpUD]; push_cast
          have hT0 : (0:ℝ) ≤ (Texp:ℝ) := Nat.cast_nonneg _
          have hB0 : (0:ℝ) ≤ (B:ℝ) := Nat.cast_nonneg B
          nlinarith
        rw [← Real.rpow_natCast (Real.log (X : ℝ)) KexpUD]
        exact Real.rpow_le_rpow_of_exponent_le hlogX1 hle
      have h2 : (Real.log (X : ℝ)) ^ KexpUD ≤ (X : ℝ) ^ ((1 : ℝ) / 100) := hYUD
      exact h1.trans h2
    have h2T_le_X : (2 : ℝ) ^ Texp ≤ (X : ℝ) ^ ((1 : ℝ) / 5) := by
      have hp1 : 0 < (2 : ℝ) ^ Texp := by positivity
      have hp2 : 0 < (X : ℝ) ^ ((1 : ℝ) / 5) := Real.rpow_pos_of_pos hXposR _
      rw [← Real.log_le_log_iff hp1 hp2]
      rw [Real.log_pow]
      have hXlog : Real.log ((X : ℝ) ^ ((1 : ℝ) / 5)) = (1 / 5 : ℝ) * Real.log (X : ℝ) := by
        rw [Real.log_rpow hXposR]
      rw [hXlog]
      have hT0 : (0 : ℝ) ≤ (Texp : ℝ) := Nat.cast_nonneg _
      have hlog2T : (Texp : ℝ) * Real.log 2 ≤ (Texp : ℝ) := by
        nlinarith only [hlog2le1, hT0]
      have hTle : (Texp : ℝ) ≤ (1 / 5 : ℝ) * Real.log (X : ℝ) := by
        nlinarith only [hlogXgeT]
      linarith
    have hexp_pos : 0 ≤ (X : ℝ) ^ ((16 : ℝ) / 21 + (1 : ℝ) / 100) := by positivity
    have hcast2X : ((2 * X : ℕ) : ℝ) = 2 * (X : ℝ) := by push_cast; ring
    conv_rhs => rw [hcast2X]
    calc
      ((recut977Cutoff ((Q : ℤ) * W) X * ⌊(X : ℝ) ^ ((3 : ℝ) / 7 - 10 * ε)⌋₊ : ℕ) : ℝ) *
          Real.log ((2 * X : ℕ) : ℝ) ^ (1031 + 2 * S)
        ≤ (((X : ℝ) ^ ((1 : ℝ) / 3) * (Real.log (X : ℝ)) ^ ((B + 1 : ℝ) / 3) / 2) *
            (X : ℝ) ^ ((3 : ℝ) / 7)) *
            ((2 : ℝ) ^ Texp * (Real.log (X : ℝ)) ^ Texp) := by
          apply mul_le_mul hUD1 hpowlog_le (by positivity) (by positivity)
      _ = (1 / 2) * ((2 : ℝ) ^ Texp) *
            ((X : ℝ) ^ ((1 : ℝ) / 3) * (X : ℝ) ^ ((3 : ℝ) / 7)) *
            ((Real.log (X : ℝ)) ^ ((B + 1 : ℝ) / 3) * (Real.log (X : ℝ)) ^ Texp) := by ring
      _ ≤ (1 / 2) * ((2 : ℝ) ^ Texp) *
            ((X : ℝ) ^ ((1 : ℝ) / 3) * (X : ℝ) ^ ((3 : ℝ) / 7)) *
            ((X : ℝ) ^ ((1 : ℝ) / 100) * (X : ℝ) ^ ((1 : ℝ) / 100)) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          apply mul_le_mul
          · exact hlogpow_le
          · exact hlogT_le.trans hlogT_leUD
          · positivity
          · positivity
      _ = (1 / 2) * ((2 : ℝ) ^ Texp) *
            ((X : ℝ) ^ (((1 : ℝ) / 3) + ((3 : ℝ) / 7) + ((1 : ℝ) / 100) + ((1 : ℝ) / 100))) := by
          have hx1 : (X : ℝ) ^ ((1 : ℝ) / 3) * (X : ℝ) ^ ((3 : ℝ) / 7) =
              (X : ℝ) ^ (((1 : ℝ) / 3) + ((3 : ℝ) / 7)) :=
            (Real.rpow_add hXposR _ _).symm
          have hx2 : (X : ℝ) ^ ((1 : ℝ) / 100) * (X : ℝ) ^ ((1 : ℝ) / 100) =
              (X : ℝ) ^ (((1 : ℝ) / 100) + ((1 : ℝ) / 100)) :=
            (Real.rpow_add hXposR _ _).symm
          have hx3 : (X : ℝ) ^ (((1 : ℝ) / 3) + ((3 : ℝ) / 7)) *
              (X : ℝ) ^ (((1 : ℝ) / 100) + ((1 : ℝ) / 100)) =
              (X : ℝ) ^ (((1 : ℝ) / 3) + ((3 : ℝ) / 7) + ((1 : ℝ) / 100) + ((1 : ℝ) / 100)) := by
            rw [← Real.rpow_add hXposR]
            congr 1
            ring
          rw [hx1, hx2]
          have hR : ((1 / 2) * ((2 : ℝ) ^ Texp) *
              (X : ℝ) ^ (((1 : ℝ) / 3) + ((3 : ℝ) / 7))) *
              (X : ℝ) ^ (((1 : ℝ) / 100) + ((1 : ℝ) / 100)) =
              (1 / 2) * ((2 : ℝ) ^ Texp) *
                ((X : ℝ) ^ (((1 : ℝ) / 3) + ((3 : ℝ) / 7)) *
                  (X : ℝ) ^ (((1 : ℝ) / 100) + ((1 : ℝ) / 100))) := by ring
          rw [hR, hx3]
      _ ≤ (1 / 2) * (X : ℝ) := by
        -- use 2^T <= X^(1/5) and exponents
        have hbase_exp : ((1 : ℝ) / 3) + ((3 : ℝ) / 7) + ((1 : ℝ) / 100) + ((1 : ℝ) / 100) ≤
            1 - (1 : ℝ) / 5 := by norm_num
        have hXpow_le : (X : ℝ) ^ (((1 : ℝ) / 3) + ((3 : ℝ) / 7) + ((1 : ℝ) / 100) + ((1 : ℝ) / 100)) ≤
            (X : ℝ) ^ (1 - (1 : ℝ) / 5) := Real.rpow_le_rpow_of_exponent_le hX1R hbase_exp
        have hmul : ((2 : ℝ) ^ Texp) *
            (X : ℝ) ^ (((1 : ℝ) / 3) + ((3 : ℝ) / 7) + ((1 : ℝ) / 100) + ((1 : ℝ) / 100)) ≤
            (X : ℝ) ^ ((1 : ℝ) / 5) * (X : ℝ) ^ (1 - (1 : ℝ) / 5) := by
          exact mul_le_mul h2T_le_X hXpow_le (by positivity) (by positivity)
        have hprod_eq : (X : ℝ) ^ ((1 : ℝ) / 5) * (X : ℝ) ^ (1 - (1 : ℝ) / 5) = (X : ℝ) := by
          rw [← Real.rpow_add hXposR]
          have hsum : (1 : ℝ) / 5 + (1 - (1 : ℝ) / 5) = 1 := by ring
          rw [hsum, Real.rpow_one]
        calc
          (1 / 2) * ((2 : ℝ) ^ Texp) *
              ((X : ℝ) ^ (((1 : ℝ) / 3) + ((3 : ℝ) / 7) + ((1 : ℝ) / 100) + ((1 : ℝ) / 100)))
            = (1 / 2) * (((2 : ℝ) ^ Texp) *
                (X : ℝ) ^ (((1 : ℝ) / 3) + ((3 : ℝ) / 7) + ((1 : ℝ) / 100) + ((1 : ℝ) / 100))) := by ring
          _ ≤ (1 / 2) * ((X : ℝ) ^ ((1 : ℝ) / 5) * (X : ℝ) ^ (1 - (1 : ℝ) / 5)) := by
            exact mul_le_mul_of_nonneg_left hmul (by norm_num)
          _ = (1 / 2) * (X : ℝ) := by rw [hprod_eq]
      _ ≤ (2 * (X : ℝ)) := by linarith
  have hqredLower : Real.log ((2 * X : ℕ) : ℝ) ^ (1031 + 2 * S) ≤
      Real.log (N : ℝ) ^ A / (W : ℝ) ^ 2 := by
    have hWposR : 0 < (W : ℝ) := by exact_mod_cast hW
    have hW2pos' : 0 < (W : ℝ) ^ 2 := sq_pos_of_pos hWposR
    have hlog2Xle : Real.log ((2 * X : ℕ) : ℝ) ≤ 2 * Real.log (X : ℝ) := by
      have hcast : ((2 * X : ℕ) : ℝ) = 2 * (X : ℝ) := by push_cast; ring
      rw [hcast, Real.log_mul (by norm_num) (by positivity)]
      have hlog2leX : Real.log 2 ≤ Real.log (X : ℝ) :=
        Real.log_le_log (by norm_num) (by exact_mod_cast (show 2 ≤ X by omega))
      linarith
    have hpow2X : Real.log ((2 * X : ℕ) : ℝ) ^ (1031 + 2 * S) ≤
        (2 : ℝ) ^ Texp * (Real.log (X : ℝ)) ^ Texp := by
      have h1 := pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ Real.log ((2 * X : ℕ) : ℝ))
        hlog2Xle (1031 + 2 * S)
      calc
        Real.log ((2 * X : ℕ) : ℝ) ^ (1031 + 2 * S)
          ≤ (2 * Real.log (X : ℝ)) ^ (1031 + 2 * S) := h1
        _ = (2 : ℝ) ^ Texp * (Real.log (X : ℝ)) ^ Texp := by
          rw [mul_pow]
    have hAle : Texp + 3 ≤ A := hA
    have hlogNpow : Real.log (N : ℝ) ^ A ≥
        Real.log (X : ℝ) ^ Texp * Real.log (X : ℝ) ^ 3 := by
      have hAeq : A = Texp + 3 + (A - (Texp + 3)) := by omega
      have hge1 : (1 : ℝ) ≤ Real.log (N : ℝ) ^ (A - (Texp + 3)) :=
        one_le_pow₀ hlogN1
      calc
        Real.log (N : ℝ) ^ A = Real.log (N : ℝ) ^ (Texp + 3) *
            Real.log (N : ℝ) ^ (A - (Texp + 3)) := by
          conv_lhs => rw [hAeq]
          rw [← pow_add]
        _ ≥ Real.log (N : ℝ) ^ (Texp + 3) * 1 := by
          exact mul_le_mul_of_nonneg_left hge1 (by positivity)
        _ = Real.log (N : ℝ) ^ Texp * Real.log (N : ℝ) ^ 3 := by
          rw [pow_add, mul_one]
        _ ≥ Real.log (X : ℝ) ^ Texp * Real.log (X : ℝ) ^ 3 := by
          apply mul_le_mul
          · exact pow_le_pow_left₀ hlogXpos.le hlogNge Texp
          · exact pow_le_pow_left₀ hlogXpos.le hlogNge 3
          · positivity
          · positivity
    have hlogmax : Real.log (X : ℝ) ^ 3 ≥ (2 : ℝ) ^ Texp * (W : ℝ) ^ 2 := by
      have hcube_ge : Real.log (X : ℝ) ^ 3 ≥ Real.log (X : ℝ) := by
        have h := pow_le_pow_right₀ hlogX1 (by norm_num : 1 ≤ 3)
        simpa using h
      have hW2Tle : (2 : ℝ) ^ Texp * (W : ℝ) ^ 2 ≤ Real.log (X : ℝ) := by
        rw [mul_comm]
        exact le_trans hC0_W hlogXgeC0
      exact le_trans hW2Tle hcube_ge
    calc
      Real.log ((2 * X : ℕ) : ℝ) ^ (1031 + 2 * S)
        ≤ (2 : ℝ) ^ Texp * (Real.log (X : ℝ)) ^ Texp := hpow2X
      _ = (Real.log (X : ℝ) ^ Texp * ((2 : ℝ) ^ Texp * (W : ℝ) ^ 2)) / (W : ℝ) ^ 2 := by
        field_simp [hW2pos'.ne']
      _ ≤ (Real.log (X : ℝ) ^ Texp * Real.log (X : ℝ) ^ 3) / (W : ℝ) ^ 2 := by
        apply div_le_div_of_nonneg_right _ hW2pos'.le
        exact mul_le_mul_of_nonneg_left hlogmax (by positivity)
      _ ≤ Real.log (N : ℝ) ^ A / (W : ℝ) ^ 2 :=
        div_le_div_of_nonneg_right hlogNpow hW2pos'.le
  have hqredUpper : (N : ℝ) / Real.log (N : ℝ) ^ (100 * B) ≤
      ((2 * X : ℕ) : ℝ) / Real.log ((2 * X : ℕ) : ℝ) ^ (1031 + 2 * S) := by
    have hB0 : 0 ≤ B := Nat.zero_le B
    have hlogN100pos : 0 < Real.log (N : ℝ) ^ (100 * B) := pow_pos hlogNpos _
    have hlog2Xpos : 0 < Real.log ((2 * X : ℕ) : ℝ) := by
      have hcast : ((2 * X : ℕ) : ℝ) = 2 * (X : ℝ) := by push_cast; ring
      rw [hcast, Real.log_mul (by norm_num) (by positivity)]
      have hlog2pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
      linarith
    have hNle6 : (N : ℝ) ≤ 6 * (Q : ℝ) * (X : ℝ) := by
      have hXNr : (N : ℝ) ≤ 3 * (Q : ℝ) * ((X : ℝ) + 1) := by exact_mod_cast hNX
      have hXp1 : (X : ℝ) + 1 ≤ 2 * (X : ℝ) := by linarith
      calc (N : ℝ) ≤ 3 * (Q : ℝ) * ((X : ℝ) + 1) := hXNr
        _ ≤ 3 * (Q : ℝ) * (2 * (X : ℝ)) := by
          exact mul_le_mul_of_nonneg_left hXp1 (by positivity)
        _ = 6 * (Q : ℝ) * (X : ℝ) := by ring
    have hQle : (Q : ℝ) ≤ (3 * Real.log (X : ℝ)) ^ B := by
      have h1 : (Q : ℝ) ≤ Real.log (N : ℝ) ^ B := hQlog
      have h2 : Real.log (N : ℝ) ^ B ≤ (3 * Real.log (X : ℝ)) ^ B :=
        pow_le_pow_left₀ hlogNpos.le hlogNle3 B
      exact h1.trans h2
    have hlogN100_ge : Real.log (X : ℝ) ^ (100 * B) ≤ Real.log (N : ℝ) ^ (100 * B) :=
      pow_le_pow_left₀ hlogXpos.le hlogNge _
    have hLHSle : (N : ℝ) / Real.log (N : ℝ) ^ (100 * B) ≤
        (6 * (X : ℝ) * (3 : ℝ) ^ B) / (Real.log (X : ℝ)) ^ (99 * B) := by
      calc
        (N : ℝ) / Real.log (N : ℝ) ^ (100 * B)
          ≤ (6 * (Q : ℝ) * (X : ℝ)) / Real.log (X : ℝ) ^ (100 * B) := by
            have hlogXpos100 : (0 : ℝ) < Real.log (X : ℝ) ^ (100 * B) := pow_pos hlogXpos _
            have hinv : 1 / Real.log (N : ℝ) ^ (100 * B) ≤
                1 / Real.log (X : ℝ) ^ (100 * B) :=
              one_div_le_one_div_of_le hlogXpos100 hlogN100_ge
            calc (N : ℝ) / Real.log (N : ℝ) ^ (100 * B)
                = (N : ℝ) * (1 / Real.log (N : ℝ) ^ (100 * B)) := by ring
              _ ≤ (6 * (Q : ℝ) * (X : ℝ)) * (1 / Real.log (X : ℝ) ^ (100 * B)) :=
                  mul_le_mul hNle6 hinv (by positivity) (by positivity)
              _ = (6 * (Q : ℝ) * (X : ℝ)) / Real.log (X : ℝ) ^ (100 * B) := by ring
        _ ≤ (6 * ((3 * Real.log (X : ℝ)) ^ B) * (X : ℝ)) /
              Real.log (X : ℝ) ^ (100 * B) := by
            apply div_le_div_of_nonneg_right _ (by positivity)
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hQle (by norm_num)) (by positivity)
        _ = (6 * (X : ℝ) * (3 : ℝ) ^ B) / (Real.log (X : ℝ)) ^ (99 * B) := by
            rw [mul_pow]
            have hlogpow : (Real.log (X : ℝ)) ^ (100 * B) =
                (Real.log (X : ℝ)) ^ (99 * B) * Real.log (X : ℝ) ^ B := by
              rw [show 100 * B = 99 * B + B by omega, pow_add]
            rw [hlogpow]
            field_simp [hlogXpos.ne']
    have h2X_le : ((2 * X : ℕ) : ℝ) = 2 * (X : ℝ) := by push_cast; ring
    have hlog2Xle : Real.log ((2 * X : ℕ) : ℝ) ≤ 2 * Real.log (X : ℝ) := by
      rw [h2X_le, Real.log_mul (by norm_num) (by positivity)]
      have hlog2leX : Real.log 2 ≤ Real.log (X : ℝ) :=
        Real.log_le_log (by norm_num) (by exact_mod_cast (show 2 ≤ X by omega))
      linarith
    have hRHSge : (X : ℝ) / ((2 : ℝ) ^ (Texp - 1) * (Real.log (X : ℝ)) ^ Texp) ≤
        ((2 * X : ℕ) : ℝ) / Real.log ((2 * X : ℕ) : ℝ) ^ (1031 + 2 * S) := by
      have hTpos : 1 ≤ Texp := by dsimp [Texp]; omega
      have hpow2 : (2 : ℝ) ^ (Texp - 1) * 2 = (2 : ℝ) ^ Texp := by
        have hT : Texp = (Texp - 1) + 1 := by omega
        conv_rhs => rw [hT]
        exact (pow_succ (2 : ℝ) (Texp - 1)).symm
      have hden_le : Real.log ((2 * X : ℕ) : ℝ) ^ (1031 + 2 * S) ≤
          (2 : ℝ) ^ Texp * (Real.log (X : ℝ)) ^ Texp := by
        have h1 := pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ Real.log ((2 * X : ℕ) : ℝ))
          hlog2Xle (1031 + 2 * S)
        calc
          Real.log ((2 * X : ℕ) : ℝ) ^ (1031 + 2 * S)
            ≤ (2 * Real.log (X : ℝ)) ^ (1031 + 2 * S) := h1
          _ = (2 : ℝ) ^ Texp * (Real.log (X : ℝ)) ^ Texp := by
            rw [mul_pow]
      have hdenpos : 0 < Real.log ((2 * X : ℕ) : ℝ) ^ (1031 + 2 * S) := pow_pos hlog2Xpos _
      have hdenpos2 : 0 < (2 : ℝ) ^ (Texp - 1) * (Real.log (X : ℝ)) ^ Texp := by positivity
      apply (le_div_iff₀ hdenpos).mpr
      conv_rhs => rw [h2X_le]
      calc
        (X : ℝ) / ((2 : ℝ) ^ (Texp - 1) * (Real.log (X : ℝ)) ^ Texp) *
            Real.log ((2 * X : ℕ) : ℝ) ^ (1031 + 2 * S)
          ≤ (X : ℝ) / ((2 : ℝ) ^ (Texp - 1) * (Real.log (X : ℝ)) ^ Texp) *
              ((2 : ℝ) ^ Texp * (Real.log (X : ℝ)) ^ Texp) := by
            apply mul_le_mul_of_nonneg_left hden_le (by positivity)
        _ = 2 * (X : ℝ) := by
            have h2T : (2 : ℝ) ^ Texp = 2 * (2 : ℝ) ^ (Texp - 1) := by
              rw [← hpow2]
              ring
            rw [h2T]
            field_simp [pow_pos hlogXpos Texp |>.ne']
    have hcoef_le : (6 * (X : ℝ) * (3 : ℝ) ^ B) / (Real.log (X : ℝ)) ^ (99 * B) ≤
        (X : ℝ) / ((2 : ℝ) ^ (Texp - 1) * (Real.log (X : ℝ)) ^ Texp) := by
      have hdenpos1 : 0 < (Real.log (X : ℝ)) ^ (99 * B) := pow_pos hlogXpos _
      have hdenpos2 : 0 < (2 : ℝ) ^ (Texp - 1) * (Real.log (X : ℝ)) ^ Texp := by positivity
      apply (div_le_div_iff₀ hdenpos1 hdenpos2).mpr
      have hexp_le : Texp ≤ 99 * B - (Texp - (Texp - 1)) := by omega
      have hAle : Texp + 3 ≤ A := hA
      have hBge : Texp + 3 ≤ B := le_trans hAle hAB
      have hpowle : Real.log (X : ℝ) ^ Texp ≤ Real.log (X : ℝ) ^ (99 * B) :=
        pow_le_pow_right₀ hlogX1 (by omega)
      have hconst : 6 * (3 : ℝ) ^ B * (2 : ℝ) ^ (Texp - 1) ≤ Real.log (X : ℝ) ^ (99 * B - Texp) := by
        have hle : 6 * (3 : ℝ) ^ B * (2 : ℝ) ^ (Texp - 1) ≤ 6 * (3 : ℝ) ^ B * (2 : ℝ) ^ Texp := by
          have h2le : (2 : ℝ) ^ (Texp - 1) ≤ (2 : ℝ) ^ Texp :=
            pow_le_pow_right₀ (by norm_num) (by omega)
          exact mul_le_mul_of_nonneg_left h2le (by positivity)
        have hle2 : 6 * (3 : ℝ) ^ B * (2 : ℝ) ^ Texp ≤ Real.log (X : ℝ) := le_trans hC0_3 hlogXgeC0
        have hpowge : Real.log (X : ℝ) ≤ Real.log (X : ℝ) ^ (99 * B - Texp) := by
          have h1 : 1 ≤ 99 * B - Texp := by omega
          have := pow_le_pow_right₀ hlogX1 h1
          simpa using this
        exact hle.trans (hle2.trans hpowge)
      calc
        6 * (X : ℝ) * (3 : ℝ) ^ B * ((2 : ℝ) ^ (Texp - 1) * Real.log (X : ℝ) ^ Texp)
          = (X : ℝ) * (Real.log (X : ℝ) ^ Texp *
              (6 * (3 : ℝ) ^ B * (2 : ℝ) ^ (Texp - 1))) := by ring
        _ ≤ (X : ℝ) * (Real.log (X : ℝ) ^ Texp *
              Real.log (X : ℝ) ^ (99 * B - Texp)) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact mul_le_mul_of_nonneg_left hconst (pow_nonneg hlogXpos.le _)
        _ = (X : ℝ) * (Real.log (X : ℝ) ^ (99 * B)) := by
          rw [mul_comm (Real.log (X : ℝ) ^ Texp)
            (Real.log (X : ℝ) ^ (99 * B - Texp)), ← pow_add]
          have hsum : (99 * B - Texp) + Texp = 99 * B := by omega
          rw [hsum]
    exact hLHSle.trans (hcoef_le.trans hRHSge)
  have hL2 : (Real.log (N : ℝ) ^ (100 * B)) ^ 2 ≤
      (Real.log (X : ℝ)) ^ (400 * B) := by
    have hlogNpowle : Real.log (N : ℝ) ^ (100 * B) ≤
        (Real.log (X : ℝ)) ^ (200 * B) := by
      have h1 : Real.log (N : ℝ) ^ (100 * B) ≤
          (3 * Real.log (X : ℝ)) ^ (100 * B) :=
        pow_le_pow_left₀ hlogNpos.le hlogNle3 _
      have h2 : (3 * Real.log (X : ℝ)) ^ (100 * B) =
          (3 : ℝ) ^ (100 * B) * Real.log (X : ℝ) ^ (100 * B) := by rw [mul_pow]
      have h3 : (3 : ℝ) ^ (100 * B) ≤ Real.log (X : ℝ) ^ (100 * B) := by
        have hlog3le : (3 : ℝ) ≤ Real.log (X : ℝ) := by
          have : (3 : ℝ) ≤ C0 := by
            have h3T0 : 0 ≤ 3 * (2 : ℝ) ^ Texp := by positivity
            have hC0_3' : 3 * (2:ℝ)^Texp ≤ C0 := hC0_2T
            have h2T1 : (1 : ℝ) ≤ (2 : ℝ) ^ Texp := one_le_pow₀ (by norm_num)
            nlinarith
          exact this.trans hlogXgeC0
        exact pow_le_pow_left₀ (by norm_num) hlog3le _
      calc
        Real.log (N : ℝ) ^ (100 * B)
          ≤ (3 * Real.log (X : ℝ)) ^ (100 * B) := h1
        _ = (3 : ℝ) ^ (100 * B) * Real.log (X : ℝ) ^ (100 * B) := h2
        _ ≤ Real.log (X : ℝ) ^ (100 * B) * Real.log (X : ℝ) ^ (100 * B) := by
          exact mul_le_mul_of_nonneg_right h3 (by positivity)
        _ = Real.log (X : ℝ) ^ (200 * B) := by
          rw [← pow_add]; congr 1; omega
    calc
      (Real.log (N : ℝ) ^ (100 * B)) ^ 2 ≤
          ((Real.log (X : ℝ)) ^ (200 * B)) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hlogNpowle 2
      _ = (Real.log (X : ℝ)) ^ (400 * B) := by rw [← pow_mul]; congr 1; ring
  have hAbsorb : 10000 * Real.pi * (Real.log (X : ℝ)) ^ (500 * B + 200 + S) ≤
      (X : ℝ) ^ ((4 : ℝ) / 7) := by
    have hpi_le : (10000 : ℝ) * Real.pi ≤ Real.log (X : ℝ) := by
      have hpi4 : Real.pi ≤ 4 := Real.pi_le_four
      have hbig := hC0_big
      linarith
    have hpow_le : (Real.log (X : ℝ)) ^ (500 * B + 200 + S) ≤
        (Real.log (X : ℝ)) ^ KexpAbs :=
      pow_le_pow_right₀ hlogX1 (by dsimp [KexpAbs]; omega)
    have hKexpEq : KexpAbs = 500 * B + 200 + S + 2 := rfl
    have hprod_le : (10000 * Real.pi) * (Real.log (X : ℝ)) ^ (500 * B + 200 + S) ≤
        (Real.log (X : ℝ)) ^ (500 * B + 201 + S) := by
      calc
        (10000 * Real.pi) * (Real.log (X : ℝ)) ^ (500 * B + 200 + S)
          ≤ Real.log (X : ℝ) * (Real.log (X : ℝ)) ^ (500 * B + 200 + S) :=
            mul_le_mul_of_nonneg_right hpi_le (by positivity)
        _ = (Real.log (X : ℝ)) ^ (500 * B + 201 + S) := by
          rw [show 500 * B + 201 + S = (500 * B + 200 + S) + 1 by omega, pow_succ]
          ring
    have hpowAbs : (Real.log (X : ℝ)) ^ (500 * B + 201 + S) ≤
        (Real.log (X : ℝ)) ^ KexpAbs :=
      pow_le_pow_right₀ hlogX1 (by dsimp [KexpAbs]; omega)
    have hX100 : (Real.log (X : ℝ)) ^ KexpAbs ≤ (X : ℝ) ^ ((1 : ℝ) / 100) := hYAbs
    have hX100_le : (X : ℝ) ^ ((1 : ℝ) / 100) ≤ (X : ℝ) ^ ((4 : ℝ) / 7) :=
      Real.rpow_le_rpow_of_exponent_le hX1R (by norm_num)
    exact hprod_le.trans (hpowAbs.trans (hX100.trans hX100_le))
  have hcore := recut977_typeI_core_m8v3q S hQpos hW hX8 hlogX2 hε hε'
    hb hbK hbKcop hj a ha haU hUleX hKXle weighted hA hAB hα hNpos hQXleN
    hqredLower hqredUpper hL2 hKQ hUD hAbsorb
  have hgoal : (∑ d ∈ semArcModuli ((Q : ℤ) * W) X (3 / 7 - 10 * ε) (3 + ε),
      ‖recut977Product ((Q : ℤ) * W) b X j d (-((Q : ℝ) * α)) a
        (fun n => if weighted then Real.log (n : ℝ) else (ζ : ArithmeticFunction ℝ) n)‖) ≤
      2 ^ 534 * (X : ℝ) / Real.log (X : ℝ) ^ S := by
    simpa [K] using hcore
  refine hgoal.trans ?_
  have hXden : 0 ≤ (X : ℝ) / Real.log (X : ℝ) ^ S :=
    div_nonneg hXposR.le (pow_nonneg hlogXpos.le _)
  calc
    2 ^ 534 * (X : ℝ) / Real.log (X : ℝ) ^ S
      = (2 : ℝ) ^ 534 * ((X : ℝ) / Real.log (X : ℝ) ^ S) := by ring
    _ ≤ (2 ^ 534 + 1 : ℝ) * ((X : ℝ) / Real.log (X : ℝ) ^ S) := by
      apply mul_le_mul_of_nonneg_right _ hXden
      linarith
    _ = (2 ^ 534 + 1) * (X : ℝ) / Real.log (X : ℝ) ^ S := by ring

/-- LEAF: HARD. CONDITIONAL. Teräväinen, The Goldbach problem for primes that are sums of two
squares plus one, Mathematika 64, 20 to 70, 2018, DOI 10.1112/S0025579317000341.
Lemma 8.2 pages 31 to 34 and Section 10.4 pages 42 to 43 of arXiv:1611.08585v2.
The large primary boxes use F1. The small primary boxes have secondary modulus one
and use F2. The approximation is for the common phase, before rescaling by any primary modulus. -/
theorem leaf_977_typeII_modulus_boxes (S : ℕ) :
    let E := 16 * (S + 5000)
    ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 100 →
    ∃ A₀ : ℕ, ∀ A B : ℕ, A₀ ≤ A → A ≤ B → ∀ W : ℤ, 0 < W →
      ∃ C : ℝ, 0 ≤ C ∧ ∃ N₀ : ℕ, ∀ N Q X : ℕ, N₀ ≤ N →
        1 ≤ Q → (Q : ℝ) ≤ Real.log N ^ B →
        N ≤ 3 * Q * (X + 1) → 3 * Q * X ≤ N + 3 * Q →
        let K := (Q : ℤ) * W
        ∀ b : ℤ, 0 ≤ b → b < K → IsCoprime b K →
        ∀ α : ℝ, FreqAdapted false α W N A B Q → ∀ j ≤ X,
        ∀ M : ℝ, ((K : ℝ) * X) ^ (1 / 2 : ℝ) ≤ M → M ≤ (X : ℝ) ^ (2 / 3 + ε ^ 2) →
        ∀ (a β : ℕ → ℝ),
          (∀ m, |a m| ≤ recut977CoeffBound m) →
          (∀ n, |β n| ≤ recut977CoeffBound n) →
          (∀ m, a m ≠ 0 → M / 2 ≤ (m : ℝ) ∧ (m : ℝ) < 2 * M) →
        let U := (X : ℝ) ^ (1 - ε ^ 2) / M
        let V := M * (X : ℝ) ^ (-ε ^ 2)
        let g := fun d r : ℕ =>
          if IsCoprime (d : ℤ) K ∧ IsCoprime (r : ℤ) K ∧ Nat.Coprime d r then
            ‖recut977Product K b X j (d * r) (-((Q : ℝ) * α)) a β‖
          else 0
        (∀ D R : ℕ, 0 < D → 0 < R → Real.log X ^ E ≤ (D : ℝ) → (D : ℝ) ≤ U →
          (D : ℝ) * R ^ 2 ≤ V →
          (∑ d ∈ Ico D (2 * D), ∑ r ∈ Ico R (2 * R), g d r)
            ≤ C * X / Real.log X ^ S) ∧
        (∀ D : ℕ, 0 < D → (D : ℝ) < Real.log X ^ E → (D : ℝ) ≤ U → (D : ℝ) ≤ V →
          (∑ d ∈ Ico D (2 * D), g d 1) ≤ C * X / Real.log X ^ S) := by
  sorry

/-- LEAF: MEDIUM. Lemma 9.2 page 36, display 10.4 page 37 and Cases 1 to 3 on pages 42 to 43.
For a fixed larger factor scale, the two bounds for modulus boxes cover the
semilinear support. There are at most a squared dyadic count of boxes. -/
theorem leaf_977_sum_modulus_boxes
    {K : ℤ} {X : ℕ} {ε M : ℝ} (hX : 8 ≤ X) (hε : 0 < ε) (hε' : ε ≤ 1 / 100)
    (hM₁ : (X : ℝ) ^ (1 / 2 : ℝ) ≤ M) (hM₂ : M ≤ (X : ℝ) ^ (2 / 3 + ε ^ 2))
    (S E : ℕ) (hE : 2 * Real.log X ^ E ≤ (X : ℝ) ^ (1 / 10 : ℝ))
    (C : ℝ) (hC : 0 ≤ C) (f : ℕ → ℝ) (hf : ∀ d, 0 ≤ f d)
    (hBoxes :
      let U := (X : ℝ) ^ (1 - ε ^ 2) / M
      let V := M * (X : ℝ) ^ (-ε ^ 2)
      let g := fun d r : ℕ =>
        if IsCoprime (d : ℤ) K ∧ IsCoprime (r : ℤ) K ∧ Nat.Coprime d r then f (d * r)
        else 0
      (∀ D R : ℕ, 0 < D → 0 < R → Real.log X ^ E ≤ (D : ℝ) → (D : ℝ) ≤ U →
        (D : ℝ) * R ^ 2 ≤ V →
        (∑ d ∈ Ico D (2 * D), ∑ r ∈ Ico R (2 * R), g d r)
          ≤ C * X / Real.log X ^ (S + 2)) ∧
      (∀ D : ℕ, 0 < D → (D : ℝ) < Real.log X ^ E → (D : ℝ) ≤ U → (D : ℝ) ≤ V →
        (∑ d ∈ Ico D (2 * D), g d 1) ≤ C * X / Real.log X ^ (S + 2))) :
    (∑ d ∈ semArcModuli K X (3 / 7 - 10 * ε) (3 + ε), f d) ≤
      100 * C * X / Real.log X ^ S := by
  let x : ℝ := X
  let L := ⌊x ^ (3 / 7 - 10 * ε)⌋₊
  let P := ((Icc 1 L) ×ˢ (Icc 1 L)).filter (fun p : ℕ × ℕ =>
    p.1 * p.2 ≤ L ∧ Nat.Coprime p.1 p.2 ∧ IsCoprime (p.1 : ℤ) K ∧ IsCoprime (p.2 : ℤ) K ∧
    (p.1 : ℝ) ≤ x ^ (1 - ε ^ 2) / M ∧ (p.1 : ℝ) * p.2 ^ 2 ≤ M * x ^ (-ε ^ 2) ∧
    (x ^ (1 / 10 : ℝ) ≤ (p.1 : ℝ) ∨ p.2 = 1))
  let g := fun d r : ℕ =>
    if IsCoprime (d : ℤ) K ∧ IsCoprime (r : ℤ) K ∧ Nat.Coprime d r then f (d * r)
    else 0
  have hx : 1 ≤ x := by
    change (1 : ℝ) ≤ (X : ℝ)
    exact_mod_cast (show 1 ≤ X by omega)
  have hxpos := zero_lt_one.trans_le hx
  have hlog : 0 < Real.log x := by
    apply Real.log_pos
    change (1 : ℝ) < (X : ℝ)
    exact_mod_cast (show 1 < X by omega)
  have hL : L ≤ X := by
    apply Nat.floor_le_of_le
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le hx (show (3 / 7 - 10 * ε : ℝ) ≤ 1 by linarith)
  have hXpow : X ≤ X ^ 2 := by
    rw [pow_two]
    simpa using Nat.mul_le_mul_right X (show 1 ≤ X by omega)
  have hcount' : ((Nat.log 2 L + 1 : ℕ) : ℝ) ^ 2 ≤ 100 * Real.log x ^ 2 :=
    recut977_log_count hX (hL.trans (hXpow.trans (by omega)))
  have hP : P ⊆ Icc 1 L ×ˢ Icc 1 L := filter_subset _ _
  have hsize : ∀ p ∈ P, (p.1 : ℝ) ≤ x ^ (1 - ε ^ 2) / M ∧
      (p.1 : ℝ) * p.2 ^ 2 ≤ M * x ^ (-ε ^ 2) ∧
      (x ^ (1 / 10 : ℝ) ≤ (p.1 : ℝ) ∨ p.2 = 1) := by
    intro p hp
    exact ((mem_filter.mp hp).2).2.2.2.2
  have hg : ∀ d r, 0 ≤ g d r := by
    intro d r
    unfold g
    split <;> simp [hf]
  have hC' : 0 ≤ C * x / Real.log x ^ (S + 2) := by
    exact div_nonneg (mul_nonneg hC hxpos.le) (pow_nonneg hlog.le _)
  calc
    _ ≤ ∑ p ∈ P, f (p.1 * p.2) :=
      semArc_sum_le_factor_pairs (by omega) hε hε' hM₁ hM₂ f hf
    _ = ∑ p ∈ P, g p.1 p.2 := by
      refine sum_congr rfl fun p hp => ?_
      obtain ⟨_, hab, haK, hbK, _⟩ := (mem_filter.mp hp).2
      simp [g, haK, hbK, hab]
    _ ≤ ((Nat.log 2 L + 1 : ℕ) : ℝ) ^ 2 * (C * x / Real.log x ^ (S + 2)) :=
      typeII_dyadic_factor_pair_bound L P hP hE hC' hsize g hg hBoxes.1 hBoxes.2
    _ ≤ (100 * Real.log x ^ 2) * (C * x / Real.log x ^ (S + 2)) :=
      mul_le_mul_of_nonneg_right hcount' hC'
    _ = _ := by
      rw [pow_add]
      change (100 * Real.log x ^ 2) * (C * x / (Real.log x ^ S * Real.log x ^ 2)) =
        100 * C * x / Real.log x ^ S
      field_simp [hlog.ne']

/-- LEAF: MEDIUM. Section 10.4 page 41, display 10.12.
Partition both factors dyadically and transpose each rectangle whose second
factor is longer. Each rectangle keeps the original product interval and both residues. -/
theorem leaf_977_sum_product_boxes
    {K b : ℤ} {X j : ℕ} (hX : 8 ≤ X) (hK : 0 < K) (hKX : K ≤ (X : ℤ)) (hj : j ≤ X)
    {ε : ℝ}
    (hScale : 4 * ((K : ℝ) * X) ^ (2 / 3 : ℝ) ≤ (X : ℝ) ^ (2 / 3 + ε ^ 2))
    (S : ℕ) (D : Finset ℕ) (ξ C : ℝ) (hC : 0 ≤ C) (a β : ℕ → ℝ)
    (ha : ∀ m, |a m| ≤ recut977CoeffBound m)
    (hβ : ∀ n, |β n| ≤ recut977CoeffBound n)
    (haU : ∀ m ≤ recut977Cutoff K X, a m = 0)
    (hβU : ∀ n ≤ recut977Cutoff K X, β n = 0)
    (hBox :
      ∀ M : ℝ, ((K : ℝ) * X) ^ (1 / 2 : ℝ) ≤ M → M ≤ (X : ℝ) ^ (2 / 3 + ε ^ 2) →
      ∀ a' β' : ℕ → ℝ, (∀ m, |a' m| ≤ recut977CoeffBound m) →
        (∀ n, |β' n| ≤ recut977CoeffBound n) →
        (∀ m, a' m ≠ 0 → M / 2 ≤ (m : ℝ) ∧ (m : ℝ) < 2 * M) →
        (∑ d ∈ D, ‖recut977Product K b X j d ξ a' β'‖) ≤ C * X / Real.log X ^ (S + 2)) :
    (∑ d ∈ D, ‖recut977Product K b X j d ξ a β‖) ≤ C * 100 * X / Real.log X ^ S := by
  let Y := (K : ℝ) * X
  let T := (K * ((X + j : ℕ) : ℤ) - 1).toNat
  let I := Icc 1 T
  let P := range (Nat.log 2 T + 1) ×ˢ range (Nat.log 2 T + 1)
  let clip := fun (c : ℕ → ℝ) (i m : ℕ) => if Nat.log 2 m = i then c m else 0
  have hY : 0 < Y := mul_pos (by exact_mod_cast hK) (by positivity)
  have hT : T ≤ 2 * X ^ 2 := by
    apply Int.toNat_le.mpr
    have hjX : (j : ℤ) ≤ X := by exact_mod_cast hj
    push_cast
    nlinarith only [mul_le_mul_of_nonneg_left hjX hK.le,
      mul_le_mul_of_nonneg_right hKX (show (0 : ℤ) ≤ X by positivity)]
  have hclipBound (c : ℕ → ℝ) (hc : ∀ m, |c m| ≤ recut977CoeffBound m) (i : ℕ) :
      ∀ m, |clip c i m| ≤ recut977CoeffBound m := by
    intro m
    unfold clip
    split
    · exact hc m
    · rw [abs_zero]
      exact mul_nonneg (sq_nonneg _) (by linarith [Real.log_natCast_nonneg m])
  have hclipZero (c : ℕ → ℝ) (hc : ∀ m ≤ recut977Cutoff K X, c m = 0) (i : ℕ) :
      ∀ m ≤ recut977Cutoff K X, clip c i m = 0 := by
    intro m hm
    simp [clip, hc m hm]
  have hdyadic (c : ℕ → ℝ) (hc : ∀ m ≤ recut977Cutoff K X, c m = 0) (i : ℕ) :
      ∀ m, clip c i m ≠ 0 → (2 : ℝ) ^ i ≤ (m : ℝ) ∧ (m : ℝ) < 2 * (2 : ℝ) ^ i := by
    intro m hm
    have hmU : recut977Cutoff K X < m := lt_of_not_ge fun h => hm (hclipZero c hc i m h)
    have hm0 : 0 < m := by omega
    have he : Nat.log 2 m = i := by
      by_contra h
      exact hm (ite_eq_right h)
    constructor
    · exact_mod_cast (he ▸ Nat.pow_log_le_self 2 hm0.ne')
    · have h := Nat.lt_pow_succ_log_self (by decide : 1 < (2 : ℕ)) m
      rw [he, Nat.succ_eq_add_one, pow_succ, mul_comm] at h
      exact_mod_cast h
  have hsplit (d : ℕ) : recut977Product K b X j d ξ a β =
      ∑ p ∈ P, recut977Product K b X j d ξ (clip a p.1) (clip β p.2) := by
    let ps := (I ×ˢ I).filter (fun p : ℕ × ℕ => p.1 * p.2 ≤ T)
    let key (p : ℕ × ℕ) := (Nat.log 2 p.1, Nat.log 2 p.2)
    let f (p : ℕ × ℕ) :=
      (↑(a p.1 * β p.2) : ℂ) * recut977Phase K b X j d ξ (p.1 * p.2)
    have hkey : ∀ p ∈ ps, key p ∈ P := by
      intro p hp
      obtain ⟨h₁, h₂⟩ := mem_product.mp (mem_filter.mp hp).1
      exact mem_product.mpr
        ⟨mem_range.mpr (Nat.lt_succ_of_le (Nat.log_mono_right (b := 2) (mem_Icc.mp h₁).2)),
          mem_range.mpr (Nat.lt_succ_of_le (Nat.log_mono_right (b := 2) (mem_Icc.mp h₂).2))⟩
    calc
      _ = ∑ t ∈ ps, f t := recut977_product_pairs K b X j d ξ a β
      _ = ∑ p ∈ P, ∑ t ∈ ps with key t = p, f t := (sum_fiberwise_of_maps_to hkey f).symm
      _ = _ := by
        refine sum_congr rfl fun p _ => ?_
        rw [recut977_product_pairs, sum_filter]
        refine sum_congr rfl fun t _ => ?_
        have he : key t = p ↔ Nat.log 2 t.1 = p.1 ∧ Nat.log 2 t.2 = p.2 := by
          cases p
          simp [key]
        simp only [he, f, clip]
        by_cases h₁ : Nat.log 2 t.1 = p.1 <;> by_cases h₂ : Nat.log 2 t.2 = p.2 <;>
          simp [h₁, h₂]
  have hlocal (a' β' : ℕ → ℝ) (ha' : ∀ m, |a' m| ≤ recut977CoeffBound m)
      (hβ' : ∀ n, |β' n| ≤ recut977CoeffBound n)
      (ha'U : ∀ m ≤ recut977Cutoff K X, a' m = 0)
      (hβ'U : ∀ n ≤ recut977Cutoff K X, β' n = 0)
      (L₁ L₂ : ℝ) (hL : L₂ ≤ L₁)
      (ha'L : ∀ m, a' m ≠ 0 → L₁ ≤ (m : ℝ) ∧ (m : ℝ) < 2 * L₁)
      (hβ'L : ∀ n, β' n ≠ 0 → L₂ ≤ (n : ℝ) ∧ (n : ℝ) < 2 * L₂) :
      (∑ d ∈ D, ‖recut977Product K b X j d ξ a' β'‖) ≤ C * X / Real.log X ^ (S + 2) := by
    by_cases hw : ∃ m n : ℕ, a' m ≠ 0 ∧ β' n ≠ 0 ∧
        K * (X : ℤ) ≤ (↑(m * n) : ℤ) ∧ (↑(m * n) : ℤ) < K * ((X + j : ℕ) : ℤ)
    · obtain ⟨m, n, hm, hn, hlo, hhi⟩ := hw
      have hmU : recut977Cutoff K X < m := lt_of_not_ge fun h => hm (ha'U m h)
      have hnU : recut977Cutoff K X < n := lt_of_not_ge fun h => hn (hβ'U n h)
      have hmRoot : Y ^ (1 / 3 : ℝ) / 2 ≤ (m : ℝ) := (Nat.lt_of_floor_lt hmU).le
      have hnRoot : Y ^ (1 / 3 : ℝ) / 2 ≤ (n : ℝ) := (Nat.lt_of_floor_lt hnU).le
      have hlo' : Y ≤ (m : ℝ) * n := by dsimp [Y]; exact_mod_cast hlo
      have hj' : (j : ℤ) ≤ X := by exact_mod_cast hj
      have hhi' : (↑(m * n) : ℤ) ≤ 2 * (K * (X : ℤ)) := by
        have h := mul_le_mul_of_nonneg_left hj' hK.le
        push_cast at hhi ⊢
        linarith only [hhi, h]
      have hhi'' : (m : ℝ) * n ≤ 2 * Y := by dsimp [Y]; exact_mod_cast hhi'
      obtain ⟨hroot, hmax⟩ :=
        vaughan_typeII_large_factor_bounds hY hmRoot hnRoot hlo' hhi''
      have hM₁ : Y ^ (1 / 2 : ℝ) ≤ max (Y ^ (1 / 2 : ℝ)) L₁ := le_max_left _ _
      have hM₂ : max (Y ^ (1 / 2 : ℝ)) L₁ ≤ (X : ℝ) ^ (2 / 3 + ε ^ 2) :=
        (max_le (hroot.trans hmax) ((ha'L m hm).1.trans ((le_max_left _ _).trans hmax))).trans hScale
      have hlower : max (Y ^ (1 / 2 : ℝ)) L₁ / 2 ≤ L₁ := by
        have h := hroot.trans (max_le (ha'L m hm).2.le
          ((hβ'L n hn).2.le.trans (by linarith)))
        have hL₁ := (by positivity : (0 : ℝ) ≤ m).trans (ha'L m hm).2.le
        apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr
        apply max_le <;> linarith
      exact hBox _ hM₁ hM₂ a' β' ha' hβ' fun m' hm' =>
        ⟨hlower.trans (ha'L m' hm').1,
          (ha'L m' hm').2.trans_le (by gcongr; exact le_max_right _ _)⟩
    · have hzero (d : ℕ) : recut977Product K b X j d ξ a' β' = 0 := by
        refine sum_eq_zero fun m _ => sum_eq_zero fun n _ => ?_
        by_cases hm : a' m = 0
        · simp [hm]
        by_cases hn : β' n = 0
        · simp [hn]
        have hno : ¬ (K * (X : ℤ) ≤ (↑(m * n) : ℤ) ∧
            (↑(m * n) : ℤ) < K * ((X + j : ℕ) : ℤ) ∧
            (↑(m * n) : ℤ) ≡ b [ZMOD K] ∧ (d : ℤ) ∣ (↑(m * n) : ℤ) - 1) :=
          fun h => hw ⟨m, n, hm, hn, h.1, h.2.1⟩
        rw [recut977Phase, ite_eq_right hno, mul_zero]
      simp_rw [hzero, norm_zero, sum_const_zero]
      exact div_nonneg (mul_nonneg hC (Nat.cast_nonneg _))
        (pow_nonneg (Real.log_natCast_nonneg _) _)
  have hboxes (p : ℕ × ℕ) :
      (∑ d ∈ D, ‖recut977Product K b X j d ξ (clip a p.1) (clip β p.2)‖) ≤
        C * X / Real.log X ^ (S + 2) := by
    by_cases h : p.2 ≤ p.1
    · exact hlocal _ _ (hclipBound a ha _) (hclipBound β hβ _) (hclipZero a haU _)
        (hclipZero β hβU _) _ _ (pow_le_pow_right₀ (by norm_num) h)
        (hdyadic a haU _) (hdyadic β hβU _)
    · simp_rw [recut977_product_swap K b X j _ ξ (clip a p.1) (clip β p.2)]
      exact hlocal _ _ (hclipBound β hβ _) (hclipBound a ha _) (hclipZero β hβU _)
        (hclipZero a haU _) _ _ (pow_le_pow_right₀ (by norm_num) (le_of_not_ge h))
        (hdyadic β hβU _) (hdyadic a haU _)
  have hlog : 0 < Real.log X := Real.log_pos (by exact_mod_cast (show 1 < X by omega))
  calc
    _ ≤ ∑ d ∈ D, ∑ p ∈ P, ‖recut977Product K b X j d ξ (clip a p.1) (clip β p.2)‖ := by
      refine sum_le_sum fun d _ => ?_
      rw [hsplit]
      exact norm_sum_le _ _
    _ = ∑ p ∈ P, ∑ d ∈ D, ‖recut977Product K b X j d ξ (clip a p.1) (clip β p.2)‖ :=
      sum_comm
    _ ≤ ∑ _p ∈ P, C * X / Real.log X ^ (S + 2) := sum_le_sum fun p _ => hboxes p
    _ = ((Nat.log 2 T + 1 : ℕ) : ℝ) ^ 2 * (C * X / Real.log X ^ (S + 2)) := by
      simp [P, card_product, pow_two]
    _ ≤ (100 * Real.log X ^ 2) * (C * X / Real.log X ^ (S + 2)) :=
      mul_le_mul_of_nonneg_right (recut977_log_count hX hT) (by positivity)
    _ = _ := by
      rw [pow_add]
      field_simp

/-- The common envelope covers the divisor count, the logarithm and the unit weight
at positive indices. These are the bounds used for the Vaughan coefficients. -/
theorem recut977_coeff_bounds {m : ℕ} (hm : 0 < m) :
    (m.divisors.card : ℝ) ≤ recut977CoeffBound m ∧
      Real.log m ≤ recut977CoeffBound m ∧ 1 ≤ recut977CoeffBound m := by
  have hcard : 1 ≤ m.divisors.card :=
    Finset.card_pos.mpr ⟨1, Nat.mem_divisors.mpr ⟨one_dvd m, hm.ne'⟩⟩
  have hτ : (1 : ℝ) ≤ m.divisors.card := by exact_mod_cast hcard
  have hlog := Real.log_natCast_nonneg m
  have hsq : (m.divisors.card : ℝ) ≤ (m.divisors.card : ℝ) ^ 2 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hτ)
      (show (0 : ℝ) ≤ m.divisors.card by positivity)]
  have h₁ : (m.divisors.card : ℝ) ^ 2 ≤ recut977CoeffBound m := by
    exact le_mul_of_one_le_right (by positivity) (by linarith)
  have h₂ : 1 + Real.log m ≤ recut977CoeffBound m :=
    le_mul_of_one_le_left (by positivity) (hτ.trans hsq)
  exact ⟨hsq.trans h₁, by linarith, hτ.trans (hsq.trans h₁)⟩

/-- CONDITIONAL on the Type I and Type II bounds for Section 10.4. This is the sealed prime estimate with a separate proof. -/
theorem recut977_P06_semilinear_minor_prime :
  ∃ ε₁ : ℝ, 0 < ε₁ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ ε₁ → ∀ Cc : ℕ, ∃ A₀ : ℕ, ∀ A : ℕ, A₀ ≤ A →
    ∀ J w : ℕ, 5 ≤ J → wBig ≤ w → ∃ Cst : ℝ, ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
    ∀ Q : ℕ, 1 ≤ Q → (Q : ℝ) ≤ Real.log N ^ (A * (3 * Cc) ^ Cc) →
    ∀ X : ℕ, N ≤ 3 * Q * (X + 1) → 3 * Q * X ≤ N + 3 * Q →
    ∀ b : ℤ, 0 ≤ b → b < WW J w → Amenable (WW J w) b → ∀ c₀ ∈ QRes Q (WW J w) b,
    ∀ α : ℝ, FreqAdapted false α (WW J w) N A (A * (3 * Cc) ^ Cc) Q →
      ∑ d ∈ semArcModuli ((Q : ℤ) * WW J w) X (3 / 7 - 10 * ε) (3 + ε),
        ‖semArcPrime ((Q : ℤ) * WW J w) (WW J w * c₀ + b) X
          (fun m : ℕ => eC (-((Q : ℝ) * α) * m)) d‖ ≤ Cst * X / Real.log X ^ 200 := by
  apply semilinear_minor_prime_of_mangoldt_prefix
  refine ⟨1 / 100, by norm_num, ?_⟩
  intro ε hε hε' Cc
  obtain ⟨AI, hAI⟩ := leaf_977_typeI 200
  obtain ⟨AII, hAII⟩ := leaf_977_typeII_modulus_boxes 204 ε hε hε'
  refine ⟨max AI AII, ?_⟩
  intro A hA J w _ _
  let B := A * (3 * Cc) ^ Cc
  let W := WW J w
  have hAB : A ≤ B := by
    apply Nat.le_mul_of_pos_right
    cases Cc with
    | zero => simp
    | succ n => positivity
  have hW := WW_pos' J w
  obtain ⟨CI, hCI, NI, hNI⟩ := hAI A B ((le_max_left _ _).trans hA) hAB W hW
  obtain ⟨CII, hCII, NII, hNII⟩ := hAII A B ((le_max_right _ _).trans hA) hAB W hW
  let E : ℕ := 16 * (204 + 5000)
  obtain ⟨Ns, hNs⟩ := phase_minor_typeII_scale_bounds B E hW hε
  refine ⟨2 * CI + 20000 * CII, max (max NI NII) Ns, ?_⟩
  intro N hN Q hQ hQlog X hXlo hXhi b hb hbW hAmen c hc α hα j hj
  let K := (Q : ℤ) * W
  let s := W * c + b
  let ξ := -((Q : ℝ) * α)
  let D := semArcModuli K X (3 / 7 - 10 * ε) (3 + ε)
  let U := recut977Cutoff K X
  let a := fun m => (HeathBrown1985.muLe U * HeathBrown1985.lamLe U) m
  have hN₁ : NI ≤ N := (le_max_left _ _).trans ((le_max_left _ _).trans hN)
  have hN₂ : NII ≤ N := (le_max_right _ _).trans ((le_max_left _ _).trans hN)
  have hN₃ : Ns ≤ N := (le_max_right _ _).trans hN
  have hK : 0 < K := mul_pos (by exact_mod_cast (show 0 < Q by omega)) hW
  have hs : 0 ≤ s := by dsimp [s]; positivity
  have hc' := Finset.mem_filter.mp (show c ∈ (range Q).filter _ from hc)
  have hci : (c : ℤ) + 1 ≤ Q := by exact_mod_cast (Finset.mem_range.mp hc'.1)
  have hsK : s < K := by
    dsimp [s, K]
    nlinarith only [mul_le_mul_of_nonneg_left hci hW.le, hbW]
  have hsW : IsCoprime s W := hAmen.2.2.1.mul_add_left_left (c : ℤ)
  have hsQ : IsCoprime s (Q : ℤ) := hc'.2.1
  have hcop : IsCoprime s K := hsQ.mul_right hsW
  obtain ⟨_, hsmall, hScale, hE⟩ := hNs N Q X hN₃ hQ hQlog hXlo hXhi
  change 16 * ((Q : ℝ) * (W : ℝ)) ≤ (X : ℝ) ^ (ε ^ 2) at hsmall
  have hsmall' : 16 * (K : ℝ) ≤ (X : ℝ) ^ (ε ^ 2) := by
    simpa [K, Int.cast_mul] using hsmall
  have hScale' : 4 * ((K : ℝ) * X) ^ (2 / 3 : ℝ) ≤
      (X : ℝ) ^ (2 / 3 + ε ^ 2) := by simpa [K, Int.cast_mul] using hScale
  have hKr : (1 : ℝ) ≤ K := by exact_mod_cast (show 1 ≤ K by omega)
  have hXr : (1 : ℝ) ≤ X := by exact_mod_cast (show 1 ≤ X by omega)
  have hεsq : ε ^ 2 ≤ 1 := by
    have hp := mul_nonneg hε.le (show 0 ≤ 1 - ε by linarith)
    nlinarith only [hε.le, hε', hp]
  have h16 : 16 * (K : ℝ) ≤ X := hsmall'.trans (by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hXr hεsq)
  have hX : 8 ≤ X := by exact_mod_cast (show (8 : ℝ) ≤ X by linarith)
  have hKX : K ≤ (X : ℤ) := by exact_mod_cast (show (K : ℝ) ≤ X by linarith)
  have hY : (8 : ℤ) ≤ K * (X : ℤ) := by
    have hK1 : (1 : ℤ) ≤ K := by omega
    have hXK : (X : ℤ) ≤ K * (X : ℤ) := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hK1 (Int.natCast_nonneg X)
    exact (show (8 : ℤ) ≤ X by exact_mod_cast hX).trans hXK
  obtain ⟨hU, hUcube⟩ := leaf_977_cutoff hY
  have hTypeI := hNI N Q X hN₁ hQ hQlog hXlo hXhi s hs hsK hcop α hα ε hε hε' j hj
  have hTypeII := hNII N Q X hN₂ hQ hQlog hXlo hXhi s hs hsK hcop α hα j hj
  have hμ : ∀ m, |HeathBrown1985.muLe U m| ≤ recut977CoeffBound m := by
    intro m
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp [recut977CoeffBound]
    · simp only [HeathBrown1985.muLe, ArithmeticFunction.coe_mk]
      split_ifs
      · have hμ₁ : |(μ m : ℝ)| ≤ 1 := by exact_mod_cast (abs_moebius_le_one (n := m))
        exact hμ₁.trans (recut977_coeff_bounds hm).2.2
      · have := (recut977_coeff_bounds hm).2.2
        simpa only [abs_zero] using (zero_le_one.trans this)
  have hμU : ∀ m, U < m → HeathBrown1985.muLe U m = 0 := by
    intro m hm
    simp [HeathBrown1985.muLe, not_le.mpr hm]
  have hmid : ∀ m, |a m| ≤ recut977CoeffBound m := by
    intro m
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp [a, recut977CoeffBound]
    · exact (vaughan_middle_coefficient U U m).1.trans (recut977_coeff_bounds hm).2.1
  have hnonneg : ∀ m, 0 ≤ recut977CoeffBound m := fun m =>
    mul_nonneg (sq_nonneg _) (by linarith [Real.log_natCast_nonneg m])
  have hshort : ∀ m, |recut977Short U a m| ≤ recut977CoeffBound m := by
    intro m
    unfold recut977Short
    split <;> simp [hmid, hnonneg]
  have hlong : ∀ m, |recut977Long U a m| ≤ recut977CoeffBound m := by
    intro m
    unfold recut977Long
    split <;> simp [hmid, hnonneg]
  have hζ : ∀ m, |recut977Long U (ζ : ArithmeticFunction ℝ) m| ≤ recut977CoeffBound m := by
    intro m
    unfold recut977Long
    split
    · simpa using hnonneg m
    · rename_i hm
      have hmp : 0 < m := by omega
      simpa [ArithmeticFunction.natCoe_apply, zeta_apply_ne (Nat.ne_of_gt hmp)] using (recut977_coeff_bounds hmp).2.2
  have hdGt : ∀ m, |HeathBrown1985.dGt U m| ≤ recut977CoeffBound m := by
    intro m
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp [recut977CoeffBound]
    · exact (vaughan_long_coefficients U U m).1.trans (recut977_coeff_bounds hm).1
  have hΛGt : ∀ m, |HeathBrown1985.lamGt U m| ≤ recut977CoeffBound m := by
    intro m
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp [recut977CoeffBound]
    · exact (vaughan_long_coefficients U U m).2.1.trans (recut977_coeff_bounds hm).2.1
  have hfirst := hTypeI (HeathBrown1985.muLe U) true hμ hμU
  have hshortU : ∀ m, U < m → recut977Short U a m = 0 :=
    fun m hm => ite_eq_right (not_le.mpr hm)
  have hlongU (g : ℕ → ℝ) : ∀ m ≤ U, recut977Long U g m = 0 :=
    fun m hm => ite_eq_left hm
  have hsecond := hTypeI (recut977Short U a) false hshort hshortU
  have hbox (M : ℝ) (hMl : ((K : ℝ) * X) ^ (1 / 2 : ℝ) ≤ M)
      (hMh : M ≤ (X : ℝ) ^ (2 / 3 + ε ^ 2))
      (a' β' : ℕ → ℝ)
      (ha' : ∀ m, |a' m| ≤ recut977CoeffBound m)
      (hβ' : ∀ m, |β' m| ≤ recut977CoeffBound m)
      (hwin : ∀ m, a' m ≠ 0 → M / 2 ≤ (m : ℝ) ∧ (m : ℝ) < 2 * M) :
      (∑ d ∈ D, ‖recut977Product K s X j d ξ a' β'‖) ≤
        100 * CII * X / Real.log X ^ (200 + 2) := by
    have hXM : (X : ℝ) ^ (1 / 2 : ℝ) ≤ M :=
      (Real.rpow_le_rpow (Nat.cast_nonneg X)
        (le_mul_of_one_le_left (Nat.cast_nonneg X) hKr) (by norm_num)).trans hMl
    exact leaf_977_sum_modulus_boxes hX hε hε' hXM hMh (200 + 2) E hE CII hCII _
      (fun _ => norm_nonneg _) (hTypeII M hMl hMh a' β' ha' hβ' hwin)
  have hthird :=
    leaf_977_sum_product_boxes hX hK hKX hj hScale' 200 D ξ (100 * CII)
      (by positivity) (recut977Long U a) (recut977Long U (ζ : ArithmeticFunction ℝ))
      hlong hζ (hlongU a) (hlongU (ζ : ArithmeticFunction ℝ)) hbox
  have hfourth :=
    leaf_977_sum_product_boxes hX hK hKX hj hScale' 200 D ξ (100 * CII)
      (by positivity) (HeathBrown1985.dGt U) (HeathBrown1985.lamGt U)
      hdGt hΛGt (fun m => (vaughan_long_coefficients U U m).2.2.1)
      (fun m => (vaughan_long_coefficients U U m).2.2.2) hbox
  change (∑ d ∈ D, ‖semArcMangoldtPrefix K s X (fun m => eC (ξ * m)) d j‖) ≤ _
  calc
    _ ≤ ∑ d ∈ D, (‖recut977Product K s X j d ξ (HeathBrown1985.muLe U)
        (fun m => Real.log m)‖ +
        ‖recut977Product K s X j d ξ (recut977Short U a) (ζ : ArithmeticFunction ℝ)‖ +
        ‖recut977Product K s X j d ξ (recut977Long U a)
          (recut977Long U (ζ : ArithmeticFunction ℝ))‖ +
        ‖recut977Product K s X j d ξ (HeathBrown1985.dGt U)
          (HeathBrown1985.lamGt U)‖) := by
      refine sum_le_sum fun d _ => ?_
      rw [leaf_977_vaughan hK hs hsK X j d U hU hUcube ξ, norm_mul, eC_norm, one_mul]
      have htriangle (u v w z : ℂ) :
          ‖u - v - w - z‖ ≤ ‖u‖ + ‖v‖ + ‖w‖ + ‖z‖ :=
        (norm_sub_le (u - v - w) z).trans (add_le_add
          ((norm_sub_le (u - v) w).trans (add_le_add (norm_sub_le u v) le_rfl)) le_rfl)
      exact htriangle _ _ _ _
    _ ≤ (CI * X / Real.log X ^ 200 + CI * X / Real.log X ^ 200) +
        (100 * CII * 100 * X / Real.log X ^ 200) +
        (100 * CII * 100 * X / Real.log X ^ 200) := by
      simp only [sum_add_distrib]
      exact add_le_add (add_le_add (add_le_add hfirst hsecond) hthird) hfourth
    _ = _ := by ring

end LeanLab.Teravainen2016.P06
