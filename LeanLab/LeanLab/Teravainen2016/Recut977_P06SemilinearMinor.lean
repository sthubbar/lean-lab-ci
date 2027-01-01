/-
Teräväinen, arXiv:1611.08585v2, Section 10.4, pages 40 to 43.
The prime estimate is split at the Vaughan cutoff and the primary modulus cutoff.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.Teravainen2016.P06MinorScales
import LeanLab.Teravainen2016.P06MinorVaughan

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
  sorry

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
