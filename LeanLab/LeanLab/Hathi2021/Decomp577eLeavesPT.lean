/-
Hu 2019, DOI https://doi.org/10.4064/aa190121-10-4, page 194, Lemma 2.3.
Pintz and Ruzsa 2003, Acta Arith. 109, sections 3 and 4, Theorem 2.
Platt and Trudgian, arXiv https://arxiv.org/abs/1404.5669, sections 3 and 4.
Exponential moment split of the unshifted exceptional measure bound.
AI wrote this Lean code. Binary Goldbach is OPEN.
-/
import LeanLab.Hathi2021.Decomp577b

open Finset Real MeasureTheory Filter Topology Set
open LeanLab.Hathi2021.Decomp319a LeanLab.Hathi2021.Decomp570b

namespace LeanLab.Hathi2021.Decomp577eLeavesPT

private lemma re_e_x7r4 (t : ℝ) : (e t).re = Real.cos (2 * Real.pi * t) := by
  unfold e
  have h : 2 * Real.pi * Complex.I * (t : ℂ) = ((2 * Real.pi * t : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [h]
  exact Complex.exp_ofReal_mul_I_re (2 * Real.pi * t)

private lemma cos_cast_eq_e_add_x7r4 (x : ℝ) (j : ℤ) :
    (Real.cos (2 * Real.pi * (j : ℝ) * x) : ℂ) =
      (e ((j : ℝ) * x) + e (-((j : ℝ) * x))) / 2 := by
  have hcos : (Real.cos (2 * Real.pi * (j : ℝ) * x) : ℂ) =
      Complex.cos (((2 * Real.pi * (j : ℝ) * x : ℝ) : ℂ)) := by
    rw [← Complex.ofReal_cos]
  rw [hcos]
  have h1 : e ((j : ℝ) * x) =
      Complex.exp (((2 * Real.pi * (j : ℝ) * x : ℝ) : ℂ) * Complex.I) := by
    unfold e
    push_cast
    ring_nf
  have h2 : e (-((j : ℝ) * x)) =
      Complex.exp ((-(((2 * Real.pi * (j : ℝ) * x : ℝ) : ℂ))) * Complex.I) := by
    unfold e
    push_cast
    ring_nf
  rw [h1, h2]
  have htc := Complex.two_cos (((2 * Real.pi * (j : ℝ) * x : ℝ) : ℂ))
  rw [eq_div_iff (by norm_num : (2 : ℂ) ≠ 0)]
  calc Complex.cos (((2 * Real.pi * (j : ℝ) * x : ℝ) : ℂ)) * 2
      = 2 * Complex.cos (((2 * Real.pi * (j : ℝ) * x : ℝ) : ℂ)) := by ring
    _ = _ := htc

private lemma exp_taylor_rem_x7r4 (y : ℝ) (hy : |y| ≤ 6 / 5) :
    |Real.exp y - ∑ m ∈ Finset.range 13, y ^ m / (m.factorial : ℝ)| ≤ 1 / 10 ^ 8 := by
  have hnorm : ‖(y : ℂ)‖ ≤ 6 / 5 := by
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact hy
  have hcond : ‖(y : ℂ)‖ / (13 : ℕ).succ ≤ 1 / 2 := by
    rw [show (13 : ℕ).succ = 14 by norm_num]
    linarith
  have hb := Complex.exp_bound' (x := (y : ℂ)) (n := 13) hcond
  have hcast : ((Real.exp y - ∑ m ∈ Finset.range 13, y ^ m / (m.factorial : ℝ) : ℝ) : ℂ) =
      Complex.exp (y : ℂ) - ∑ m ∈ Finset.range 13, (y : ℂ) ^ m / (m.factorial : ℂ) := by
    rw [← Complex.ofReal_exp]
    push_cast
    rfl
  have hnorm_eq : ‖Complex.exp (y : ℂ) - ∑ m ∈ Finset.range 13, (y : ℂ) ^ m / (m.factorial : ℂ)‖ =
      |Real.exp y - ∑ m ∈ Finset.range 13, y ^ m / (m.factorial : ℝ)| := by
    rw [← hcast, Complex.norm_real, Real.norm_eq_abs]
  rw [← hnorm_eq]
  refine hb.trans ?_
  have hy13 : ‖(y : ℂ)‖ ^ 13 ≤ (6 / 5 : ℝ) ^ 13 :=
    pow_le_pow_left₀ (norm_nonneg _) hnorm 13
  have hfac : ((13 : ℕ).factorial : ℝ) = 6227020800 := by norm_num
  calc
    ‖(y : ℂ)‖ ^ 13 / ((13 : ℕ).factorial : ℝ) * 2
        ≤ (6 / 5 : ℝ) ^ 13 / ((13 : ℕ).factorial : ℝ) * 2 := by gcongr
    _ = (6 / 5 : ℝ) ^ 13 / (6227020800 : ℝ) * 2 := by rw [hfac]
    _ ≤ 1 / 10 ^ 8 := by norm_num



private lemma cos_cast_eq_z_x7r4 (θ : ℝ) :
    let u : ℂ := Complex.exp ((θ : ℂ) * Complex.I)
    ((Real.cos θ : ℝ) : ℂ) = (u + u⁻¹) / 2 := by
  dsimp only
  have htc := Complex.two_cos (θ : ℂ)
  have htc' : 2 * Complex.cos (θ : ℂ) =
      Complex.exp ((θ : ℂ) * Complex.I) + Complex.exp (-((θ : ℂ) * Complex.I)) := by
    convert htc using 2 <;> ring
  rw [Complex.ofReal_cos]
  have hneg : Complex.exp (-((θ : ℂ) * Complex.I)) =
      (Complex.exp ((θ : ℂ) * Complex.I))⁻¹ := by
    rw [Complex.exp_neg]
  rw [eq_div_iff (by norm_num : (2 : ℂ) ≠ 0), ← hneg]
  calc Complex.cos (θ : ℂ) * 2 = 2 * Complex.cos (θ : ℂ) := by ring
    _ = _ := htc'

private lemma cos_nat_cast_eq_z_x7r4 (θ : ℝ) (k : ℕ) :
    let u : ℂ := Complex.exp ((θ : ℂ) * Complex.I)
    ((Real.cos (((k : ℕ) : ℝ) * θ) : ℝ) : ℂ) =
      (u ^ k + (u⁻¹) ^ k) / 2 := by
  dsimp only
  have htc := Complex.two_cos ((((k : ℕ) : ℝ) * θ : ℝ) : ℂ)
  have htc' : 2 * Complex.cos ((((k : ℕ) : ℝ) * θ : ℝ) : ℂ) =
      Complex.exp ((((((k : ℕ) : ℝ) * θ : ℝ) : ℂ)) * Complex.I) +
        Complex.exp (-(((((k : ℕ) : ℝ) * θ : ℝ) : ℂ)) * Complex.I) := by
    convert htc using 2 <;> ring
  rw [Complex.ofReal_cos]
  rw [eq_div_iff (by norm_num : (2 : ℂ) ≠ 0)]
  have hpos : Complex.exp ((θ : ℂ) * Complex.I) ^ k =
      Complex.exp ((((((k : ℕ) : ℝ) * θ : ℝ) : ℂ)) * Complex.I) := by
    rw [← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  have hneg : (Complex.exp ((θ : ℂ) * Complex.I))⁻¹ ^ k =
      Complex.exp (-(((((k : ℕ) : ℝ) * θ : ℝ) : ℂ)) * Complex.I) := by
    rw [← Complex.exp_neg, ← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  rw [hpos, hneg]
  calc Complex.cos ((((k : ℕ) : ℝ) * θ : ℝ) : ℂ) * 2
      = 2 * Complex.cos ((((k : ℕ) : ℝ) * θ : ℝ) : ℂ) := by ring
    _ = _ := htc'

private lemma trig_identity_x7r4 (u : ℂ) (hu : u ≠ 0) :
    (∑ m ∈ Finset.range 13,
        (((6 / 5 : ℝ) ^ m / (m.factorial : ℝ) : ℝ) : ℂ) * ((u + u⁻¹) / 2) ^ m)
      = ∑ k : Fin 13,
        (((![ (2177696225161 / 1562500000000 : ℝ),
              (111668428311 / 78125000000 : ℝ),
              (276986283327 / 683593750000 : ℝ),
              (8609781861 / 109375000000 : ℝ),
              (50755829283 / 4375000000000 : ℝ),
              (42993423 / 31250000000 : ℝ),
              (37301553 / 273437500000 : ℝ),
              (2541537 / 218750000000 : ℝ),
              (9483561 / 10937500000000 : ℝ),
              (8991 / 156250000000 : ℝ),
              (51759 / 15039062500000 : ℝ),
              (2187 / 12031250000000 : ℝ),
              (2187 / 240625000000000 : ℝ) ] : Fin 13 → ℝ) k : ℝ) : ℂ) *
          ((u ^ (k : ℕ) + (u⁻¹) ^ (k : ℕ)) / 2) := by
  norm_num [Finset.sum_range_succ, Fin.sum_univ_succ]
  field_simp [hu]
  ring

private lemma phi_cos_ge_exp_x7r4 (θ : ℝ) :
    Real.exp ((6 / 5) * Real.cos θ) ≤
      ∑ k : Fin 13,
        ((![ (1393725594116 / 1000000000000 : ℝ),
             (1429355882381 / 1000000000000 : ℝ),
             (405191363039 / 1000000000000 : ℝ),
             (78718005587 / 1000000000000 : ℝ),
             (11601332408 / 1000000000000 : ℝ),
             (1375789536 / 1000000000000 : ℝ),
             (136417109 / 1000000000000 : ℝ),
             (11618455 / 1000000000000 : ℝ),
             (867069 / 1000000000000 : ℝ),
             (57543 / 1000000000000 : ℝ),
             (3442 / 1000000000000 : ℝ),
             (182 / 1000000000000 : ℝ),
             (10 / 1000000000000 : ℝ) ] : Fin 13 → ℝ) k) *
          Real.cos ((((k : ℕ) : ℝ)) * θ) := by
  let b : Fin 13 → ℝ :=
    ![ (1393725594116 / 1000000000000 : ℝ),
       (1429355882381 / 1000000000000 : ℝ),
       (405191363039 / 1000000000000 : ℝ),
       (78718005587 / 1000000000000 : ℝ),
       (11601332408 / 1000000000000 : ℝ),
       (1375789536 / 1000000000000 : ℝ),
       (136417109 / 1000000000000 : ℝ),
       (11618455 / 1000000000000 : ℝ),
       (867069 / 1000000000000 : ℝ),
       (57543 / 1000000000000 : ℝ),
       (3442 / 1000000000000 : ℝ),
       (182 / 1000000000000 : ℝ),
       (10 / 1000000000000 : ℝ) ]
  let c : Fin 13 → ℝ :=
    ![ (2177696225161 / 1562500000000 : ℝ),
       (111668428311 / 78125000000 : ℝ),
       (276986283327 / 683593750000 : ℝ),
       (8609781861 / 109375000000 : ℝ),
       (50755829283 / 4375000000000 : ℝ),
       (42993423 / 31250000000 : ℝ),
       (37301553 / 273437500000 : ℝ),
       (2541537 / 218750000000 : ℝ),
       (9483561 / 10937500000000 : ℝ),
       (8991 / 156250000000 : ℝ),
       (51759 / 15039062500000 : ℝ),
       (2187 / 12031250000000 : ℝ),
       (2187 / 240625000000000 : ℝ) ]
  change Real.exp ((6 / 5) * Real.cos θ) ≤
    ∑ k : Fin 13, b k * Real.cos ((((k : ℕ) : ℝ)) * θ)
  set y : ℝ := (6 / 5) * Real.cos θ
  have hy : |y| ≤ 6 / 5 := by
    dsimp only [y]
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 6 / 5)]
    have hc := Real.abs_cos_le_one θ
    nlinarith
  have hrem := exp_taylor_rem_x7r4 y hy
  have hexp_le : Real.exp y ≤
      (∑ m ∈ Finset.range 13, y ^ m / (m.factorial : ℝ)) + 1 / 10 ^ 8 := by
    have h2 := (abs_le.mp hrem).2
    linarith
  have hTaylor_eq : (∑ m ∈ Finset.range 13, y ^ m / (m.factorial : ℝ)) =
      ∑ m ∈ Finset.range 13,
        (((6 / 5 : ℝ) ^ m / (m.factorial : ℝ)) * (Real.cos θ) ^ m) := by
    dsimp only [y]
    apply Finset.sum_congr rfl
    intro m hm
    rw [mul_pow]
    ring
  have hTrig : (∑ m ∈ Finset.range 13,
        (((6 / 5 : ℝ) ^ m / (m.factorial : ℝ)) * (Real.cos θ) ^ m)) =
      ∑ k : Fin 13, c k * Real.cos ((((k : ℕ) : ℝ)) * θ) := by
    apply Complex.ofReal_injective
    let u : ℂ := Complex.exp ((θ : ℂ) * Complex.I)
    have hu : u ≠ 0 := by
      dsimp only [u]
      exact Complex.exp_ne_zero _
    have hcos := cos_cast_eq_z_x7r4 θ
    have hcastL : (((∑ m ∈ Finset.range 13,
          (((6 / 5 : ℝ) ^ m / (m.factorial : ℝ)) * (Real.cos θ) ^ m) : ℝ) : ℂ)) =
        ∑ m ∈ Finset.range 13,
          (((6 / 5 : ℝ) ^ m / (m.factorial : ℝ) : ℝ) : ℂ) * ((u + u⁻¹) / 2) ^ m := by
      rw [Complex.ofReal_sum]
      apply Finset.sum_congr rfl
      intro m hm
      rw [Complex.ofReal_mul, Complex.ofReal_pow]
      have hcos_u : ((Real.cos θ : ℝ) : ℂ) = (u + u⁻¹) / 2 := by
        simpa using hcos
      rw [hcos_u]
    rw [hcastL, trig_identity_x7r4 u hu]
    rw [Complex.ofReal_sum]
    apply Finset.sum_congr rfl
    intro k hk
    have hck : ((![ (2177696225161 / 1562500000000 : ℝ),
              (111668428311 / 78125000000 : ℝ),
              (276986283327 / 683593750000 : ℝ),
              (8609781861 / 109375000000 : ℝ),
              (50755829283 / 4375000000000 : ℝ),
              (42993423 / 31250000000 : ℝ),
              (37301553 / 273437500000 : ℝ),
              (2541537 / 218750000000 : ℝ),
              (9483561 / 10937500000000 : ℝ),
              (8991 / 156250000000 : ℝ),
              (51759 / 15039062500000 : ℝ),
              (2187 / 12031250000000 : ℝ),
              (2187 / 240625000000000 : ℝ) ] : Fin 13 → ℝ) k : ℝ) = c k := rfl
    rw [hck, Complex.ofReal_mul]
    have hcosk := cos_nat_cast_eq_z_x7r4 θ (k : ℕ)
    have hcosk_u : ((Real.cos (((((k : ℕ) : ℝ)) * θ) : ℝ) : ℝ) : ℂ) =
        (u ^ (k : ℕ) + (u⁻¹) ^ (k : ℕ)) / 2 := by
      simpa using hcosk
    rw [hcosk_u]

  have hbc_le : ∀ k : Fin 13, 1 ≤ (k : ℕ) → c k ≤ b k := by
    intro k hk
    fin_cases k
    · simp at hk
    all_goals (simp [b, c]; norm_num)
  have hdiff_le : ∀ k : Fin 12, b k.succ - c k.succ ≤ 1 / 10 ^ 12 := by
    intro k
    fin_cases k <;> simp [b, c] <;> norm_num
  have hcover : (12 : ℝ) / 10 ^ 12 ≤ b (0 : Fin 13) - c (0 : Fin 13) - 1 / 10 ^ 8 := by
    simp [b, c]
    norm_num
  have hdiff_pos : ∀ i : Fin 12, 0 ≤ b i.succ - c i.succ := by
    intro i
    have hle := hbc_le i.succ (by simp)
    linarith
  have hsumdiff : ∑ i : Fin 12, (b i.succ - c i.succ) ≤ 12 / 10 ^ 12 := by
    calc ∑ i : Fin 12, (b i.succ - c i.succ)
        ≤ ∑ i : Fin 12, (1 / 10 ^ 12 : ℝ) := by
          apply Finset.sum_le_sum; intro i hi; exact hdiff_le i
      _ = 12 / 10 ^ 12 := by norm_num [Fin.sum_univ_succ]
  have hsum_le : ∑ k : Fin 13, c k * Real.cos ((((k : ℕ) : ℝ)) * θ) + 1 / 10 ^ 8 ≤
      ∑ k : Fin 13, b k * Real.cos ((((k : ℕ) : ℝ)) * θ) := by
    have hsplit : ∑ k : Fin 13, (b k - c k) * Real.cos ((((k : ℕ) : ℝ)) * θ) =
        (b (0 : Fin 13) - c (0 : Fin 13)) +
          ∑ i : Fin 12, (b i.succ - c i.succ) *
            Real.cos (((((i.succ : Fin 13) : ℕ) : ℝ)) * θ) := by
      rw [Fin.sum_univ_succ]
      simp
    have htail : -(∑ i : Fin 12, (b i.succ - c i.succ)) ≤
        ∑ i : Fin 12, (b i.succ - c i.succ) *
          Real.cos (((((i.succ : Fin 13) : ℕ) : ℝ)) * θ) := by
      rw [← Finset.sum_neg_distrib]
      apply Finset.sum_le_sum
      intro i hi
      have hc : -(1 : ℝ) ≤ Real.cos (((((i.succ : Fin 13) : ℕ) : ℝ)) * θ) := by
        simpa using Real.neg_one_le_cos (((((i.succ : Fin 13) : ℕ) : ℝ)) * θ)
      nlinarith [hdiff_pos i, hc]
    have hsum_sub : (∑ k : Fin 13, b k * Real.cos ((((k : ℕ) : ℝ)) * θ)) -
        (∑ k : Fin 13, c k * Real.cos ((((k : ℕ) : ℝ)) * θ)) =
        ∑ k : Fin 13, (b k - c k) * Real.cos ((((k : ℕ) : ℝ)) * θ) := by
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro k hk
      ring
    have hD : 0 ≤ (∑ k : Fin 13, (b k - c k) * Real.cos ((((k : ℕ) : ℝ)) * θ)) - 1 / 10 ^ 8 := by
      rw [hsplit]
      linarith [hcover, htail, hsumdiff]
    rw [← hsum_sub] at hD
    linarith
  calc Real.exp y ≤ (∑ m ∈ Finset.range 13, y ^ m / (m.factorial : ℝ)) + 1 / 10 ^ 8 := hexp_le
    _ = (∑ m ∈ Finset.range 13,
          (((6 / 5 : ℝ) ^ m / (m.factorial : ℝ)) * (Real.cos θ) ^ m)) + 1 / 10 ^ 8 := by
        rw [hTaylor_eq]
    _ = (∑ k : Fin 13, c k * Real.cos ((((k : ℕ) : ℝ)) * θ)) + 1 / 10 ^ 8 := by rw [hTrig]
    _ ≤ ∑ k : Fin 13, b k * Real.cos ((((k : ℕ) : ℝ)) * θ) := hsum_le


private lemma e_int_x7r4 (k : ℤ) : e (k : ℝ) = 1 := by
  unfold e
  have harg : 2 * Real.pi * Complex.I * ((k : ℝ) : ℂ) =
      (k : ℂ) * (2 * Real.pi * Complex.I) := by
    push_cast
    ring
  rw [harg]
  exact Complex.exp_int_mul_two_pi_mul_I k

private lemma e_half_one_x7r4 : e ((1 : ℝ) / 2) = -1 := by
  unfold e
  have harg : 2 * Real.pi * Complex.I * (((1 : ℝ) / 2 : ℝ) : ℂ) =
      Real.pi * Complex.I := by
    push_cast
    ring
  rw [harg]
  exact Complex.exp_pi_mul_I

private lemma e_int_half_x7r4 (m : ℤ) :
    e ((m : ℝ) / 2) = if Even m then 1 else -1 := by
  by_cases hm : Even m
  · rw [if_pos hm]
    obtain ⟨k, hk⟩ := hm
    have hcast : (m : ℝ) = (k : ℝ) + (k : ℝ) := by
      have h := congrArg (fun z : ℤ => (z : ℝ)) hk
      push_cast at h
      linarith
    have hhalf : (m : ℝ) / 2 = (k : ℝ) := by linarith
    rw [hhalf]
    exact e_int_x7r4 k
  · rw [if_neg hm]
    have hodd : Odd m := Int.not_even_iff_odd.mp hm
    obtain ⟨k, hk⟩ := hodd
    have hcast : (m : ℝ) = (k : ℝ) + (k : ℝ) + 1 := by
      have h := congrArg (fun z : ℤ => (z : ℝ)) hk
      push_cast at h
      linarith
    have hhalf : (m : ℝ) / 2 = (k : ℝ) + 1 / 2 := by linarith
    rw [hhalf, e_add, e_int_x7r4 k, e_half_one_x7r4]
    ring

private lemma cast_ediv_two_of_even_x7r4 (a : ℤ) (ha : Even a) :
    ((a / 2 : ℤ) : ℝ) = (a : ℝ) / 2 := by
  obtain ⟨k, hk⟩ := ha
  have hdiv : a / 2 = k := by
    rw [hk]
    omega
  rw [hdiv]
  have hcast : (a : ℝ) = (k : ℝ) + (k : ℝ) := by
    have h := congrArg (fun z : ℤ => (z : ℝ)) hk
    push_cast at h
    linarith
  push_cast
  linarith

private lemma bracket_term_x7r4 (n j : ℤ) (y : ℝ) :
    e ((n : ℝ) * y / 2) *
        ((Real.cos (2 * Real.pi * (j : ℝ) * (y / 2)) : ℝ) : ℂ)
      + e ((n : ℝ) * ((y + 1) / 2)) *
        ((Real.cos (2 * Real.pi * (j : ℝ) * ((y + 1) / 2)) : ℝ) : ℂ)
      = if Even (n + j) then
          e ((((n + j) / 2 : ℤ) : ℝ) * y) + e ((((n - j) / 2 : ℤ) : ℝ) * y)
        else 0 := by
  have hc1 := cos_cast_eq_e_add_x7r4 (y / 2) j
  have hc2 := cos_cast_eq_e_add_x7r4 ((y + 1) / 2) j
  rw [hc1, hc2]
  let A : ℂ := e (((n + j : ℤ) : ℝ) * y / 2) + e (((n - j : ℤ) : ℝ) * y / 2)
  let c : ℂ := e (((n + j : ℤ) : ℝ) / 2)
  have hf1 : e ((n : ℝ) * y / 2) * e ((j : ℝ) * (y / 2)) =
      e (((n + j : ℤ) : ℝ) * y / 2) := by
    rw [← e_add]
    congr 1
    push_cast
    ring
  have hf2 : e ((n : ℝ) * y / 2) * e (-((j : ℝ) * (y / 2))) =
      e (((n - j : ℤ) : ℝ) * y / 2) := by
    rw [← e_add]
    congr 1
    push_cast
    ring
  have hc_eq : e (((n - j : ℤ) : ℝ) / 2) = c := by
    dsimp only [c]
    have hrel : (((n + j : ℤ) : ℝ) / 2) = (((n - j : ℤ) : ℝ) / 2) + (j : ℝ) := by
      push_cast
      ring
    rw [hrel, e_add, e_int_x7r4 j, mul_one]
  have hs1 : e ((n : ℝ) * ((y + 1) / 2)) * e ((j : ℝ) * ((y + 1) / 2)) =
      e (((n + j : ℤ) : ℝ) * y / 2) * c := by
    rw [← e_add]
    calc e ((n : ℝ) * ((y + 1) / 2) + (j : ℝ) * ((y + 1) / 2))
        = e (((n + j : ℤ) : ℝ) * ((y + 1) / 2)) := by congr 1; push_cast; ring
      _ = e ((((n + j : ℤ) : ℝ) * y / 2) + (((n + j : ℤ) : ℝ) / 2)) := by
          congr 1; push_cast; ring
      _ = e (((n + j : ℤ) : ℝ) * y / 2) * c := by rw [e_add]
  have hs2 : e ((n : ℝ) * ((y + 1) / 2)) * e (-((j : ℝ) * ((y + 1) / 2))) =
      e (((n - j : ℤ) : ℝ) * y / 2) * c := by
    rw [← e_add]
    calc e ((n : ℝ) * ((y + 1) / 2) + -((j : ℝ) * ((y + 1) / 2)))
        = e (((n - j : ℤ) : ℝ) * ((y + 1) / 2)) := by congr 1; push_cast; ring
      _ = e ((((n - j : ℤ) : ℝ) * y / 2) + (((n - j : ℤ) : ℝ) / 2)) := by
          congr 1; push_cast; ring
      _ = e (((n - j : ℤ) : ℝ) * y / 2) * e (((n - j : ℤ) : ℝ) / 2) := by rw [e_add]
      _ = e (((n - j : ℤ) : ℝ) * y / 2) * c := by rw [hc_eq]
  have hfirst : e ((n : ℝ) * y / 2) *
        ((e ((j : ℝ) * (y / 2)) + e (-((j : ℝ) * (y / 2)))) / 2) = A / 2 := by
    dsimp only [A]
    rw [mul_div_assoc', mul_add]
    rw [hf1, hf2]
  have hsecond : e ((n : ℝ) * ((y + 1) / 2)) *
        ((e ((j : ℝ) * ((y + 1) / 2)) + e (-((j : ℝ) * ((y + 1) / 2)))) / 2) =
      c * A / 2 := by
    dsimp only [A]
    rw [mul_div_assoc', mul_add]
    rw [hs1, hs2]
    ring
  rw [hfirst, hsecond]
  have hcombine : A / 2 + c * A / 2 = ((1 + c) / 2) * A := by ring
  rw [hcombine]
  by_cases hpar : Even (n + j)
  · rw [if_pos hpar]
    have hcval : c = 1 := by
      dsimp only [c]
      rw [e_int_half_x7r4]
      simp [hpar]
    have hpar2 : Even (n - j) := by
      obtain ⟨k, hk⟩ := hpar
      refine ⟨k - j, ?_⟩
      omega
    have hhalf1 : ((((n + j) / 2 : ℤ) : ℝ) * y) = ((n + j : ℤ) : ℝ) * y / 2 := by
      rw [cast_ediv_two_of_even_x7r4 (n + j) hpar]
      ring
    have hhalf2 : ((((n - j) / 2 : ℤ) : ℝ) * y) = ((n - j : ℤ) : ℝ) * y / 2 := by
      rw [cast_ediv_two_of_even_x7r4 (n - j) hpar2]
      ring
    rw [hcval, hhalf1, hhalf2]
    dsimp only [A]
    ring
  · rw [if_neg hpar]
    have hcval : c = -1 := by
      dsimp only [c]
      rw [e_int_half_x7r4]
      simp [hpar]
    rw [hcval]
    ring

private lemma bracket_sum_x7r4 (b : Fin 13 → ℝ) (n : ℤ) (y : ℝ) :
    e ((n : ℝ) * (y / 2)) *
        ((∑ k : Fin 13, b k * Real.cos (2 * Real.pi * ((k : ℕ) : ℝ) * (y / 2)) : ℝ) : ℂ)
      + e ((n : ℝ) * ((y + 1) / 2)) *
        ((∑ k : Fin 13, b k * Real.cos (2 * Real.pi * ((k : ℕ) : ℝ) * ((y + 1) / 2)) : ℝ) : ℂ)
      = ∑ k : Fin 13,
          (b k : ℂ) * (if Even (n + (k : ℤ)) then
            e ((((n + (k : ℤ)) / 2 : ℤ) : ℝ) * y) +
              e ((((n - (k : ℤ)) / 2 : ℤ) : ℝ) * y)
            else 0) := by
  have hcast1 : ((∑ k : Fin 13, b k *
        Real.cos (2 * Real.pi * ((k : ℕ) : ℝ) * (y / 2)) : ℝ) : ℂ) =
      ∑ k : Fin 13, (b k : ℂ) *
        ((Real.cos (2 * Real.pi * ((k : ℕ) : ℝ) * (y / 2)) : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum]
    apply Finset.sum_congr rfl
    intro k hk
    rw [Complex.ofReal_mul]
  have hcast2 : ((∑ k : Fin 13, b k *
        Real.cos (2 * Real.pi * ((k : ℕ) : ℝ) * ((y + 1) / 2)) : ℝ) : ℂ) =
      ∑ k : Fin 13, (b k : ℂ) *
        ((Real.cos (2 * Real.pi * ((k : ℕ) : ℝ) * ((y + 1) / 2)) : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum]
    apply Finset.sum_congr rfl
    intro k hk
    rw [Complex.ofReal_mul]
  rw [hcast1, hcast2, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k hk
  have hbt0 := bracket_term_x7r4 n (k : ℤ) y
  have harg1 : (n : ℝ) * y / 2 = (n : ℝ) * (y / 2) := by ring
  have hkcast : (((k : ℤ) : ℝ)) = (((k : ℕ) : ℝ)) := by push_cast; rfl
  have hbt : e ((n : ℝ) * (y / 2)) *
        ((Real.cos (2 * Real.pi * ((k : ℕ) : ℝ) * (y / 2)) : ℝ) : ℂ)
      + e ((n : ℝ) * ((y + 1) / 2)) *
        ((Real.cos (2 * Real.pi * ((k : ℕ) : ℝ) * ((y + 1) / 2)) : ℝ) : ℂ)
      = if Even (n + (k : ℤ)) then
          e ((((n + (k : ℤ)) / 2 : ℤ) : ℝ) * y) +
            e ((((n - (k : ℤ)) / 2 : ℤ) : ℝ) * y)
        else 0 := by
    simpa [harg1, hkcast] using hbt0
  calc
    e ((n : ℝ) * (y / 2)) *
          ((b k : ℂ) * ((Real.cos (2 * Real.pi * ((k : ℕ) : ℝ) * (y / 2)) : ℝ) : ℂ))
        + e ((n : ℝ) * ((y + 1) / 2)) *
          ((b k : ℂ) * ((Real.cos (2 * Real.pi * ((k : ℕ) : ℝ) * ((y + 1) / 2)) : ℝ) : ℂ))
      = (b k : ℂ) * (e ((n : ℝ) * (y / 2)) *
            ((Real.cos (2 * Real.pi * ((k : ℕ) : ℝ) * (y / 2)) : ℝ) : ℂ)
          + e ((n : ℝ) * ((y + 1) / 2)) *
            ((Real.cos (2 * Real.pi * ((k : ℕ) : ℝ) * ((y + 1) / 2)) : ℝ) : ℂ)) := by ring
    _ = (b k : ℂ) * (if Even (n + (k : ℤ)) then
          e ((((n + (k : ℤ)) / 2 : ℤ) : ℝ) * y) +
            e ((((n - (k : ℤ)) / 2 : ℤ) : ℝ) * y)
          else 0) := by
        rw [hbt]


private lemma phi_periodic_int_x7r4 (b : Fin 13 → ℝ) (x : ℝ) (m : ℤ) :
    (∑ k : Fin 13, b k * Real.cos (2 * Real.pi * ((k : ℕ) : ℝ) * (x + (m : ℝ))))
      = ∑ k : Fin 13, b k * Real.cos (2 * Real.pi * ((k : ℕ) : ℝ) * x) := by
  apply Finset.sum_congr rfl
  intro k hk
  congr 1
  have harg : 2 * Real.pi * ((k : ℕ) : ℝ) * (x + (m : ℝ)) =
      2 * Real.pi * ((k : ℕ) : ℝ) * x +
        ((((k : ℕ) * m : ℤ) : ℝ)) * (2 * Real.pi) := by
    push_cast
    ring
  rw [harg]
  exact Real.cos_add_int_mul_two_pi _ _

private lemma Fprod_periodic_int_x7r4 (b : Fin 13 → ℝ) (L : ℕ) (x : ℝ) (m : ℤ) :
    (∏ j ∈ Finset.range L,
        (∑ k : Fin 13, b k * Real.cos (2 * Real.pi * ((k : ℕ) : ℝ) *
          ((2 : ℝ) ^ j * (x + (m : ℝ))))))
      = ∏ j ∈ Finset.range L,
        (∑ k : Fin 13, b k * Real.cos (2 * Real.pi * ((k : ℕ) : ℝ) *
          ((2 : ℝ) ^ j * x))) := by
  apply Finset.prod_congr rfl
  intro j hj
  have harg : (2 : ℝ) ^ j * (x + (m : ℝ)) =
      (2 : ℝ) ^ j * x + (((((2 : ℤ) ^ j) * m : ℤ) : ℝ)) := by
    push_cast
    ring
  rw [harg]
  exact phi_periodic_int_x7r4 b ((2 : ℝ) ^ j * x) (((2 : ℤ) ^ j) * m)

private lemma phi_continuous_x7r4 (b : Fin 13 → ℝ) :
    Continuous fun x : ℝ =>
      ∑ k : Fin 13, b k * Real.cos (2 * Real.pi * ((k : ℕ) : ℝ) * x) := by
  fun_prop

private lemma integral_comp_two_mul_periodic_x7r4
    (g F : ℝ → ℂ) (hg : Continuous g) (hF : Continuous F)
    (hper : ∀ y, F (y + 1) = F y) :
    (∫ x in Icc (0 : ℝ) 1, g x * F (2 * x))
      = (1 / 2 : ℂ) * ∫ y in Icc (0 : ℝ) 1, (g (y / 2) + g ((y + 1) / 2)) * F y := by
  have hHcont : Continuous fun x : ℝ => g x * F (2 * x) :=
    hg.mul (hF.comp (continuous_const.mul continuous_id))
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
  have hint1 : IntervalIntegrable (fun x : ℝ => g x * F (2 * x)) volume (0 : ℝ) (1 / 2) :=
    hHcont.intervalIntegrable _ _
  have hint2 : IntervalIntegrable (fun x : ℝ => g x * F (2 * x)) volume (1 / 2) 1 :=
    hHcont.intervalIntegrable _ _
  have hsplit : (∫ x in (0 : ℝ)..1, g x * F (2 * x)) =
      (∫ x in (0 : ℝ)..(1 / 2), g x * F (2 * x)) +
        (∫ x in (1 / 2 : ℝ)..1, g x * F (2 * x)) := by
    rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint2]
  have hfirst_eq := intervalIntegral.integral_comp_div
      (a := (0 : ℝ)) (b := (1 : ℝ)) (c := (2 : ℝ))
      (f := fun x : ℝ => g x * F (2 * x)) (by norm_num)
  have hfirst_rewrite : (∫ x in (0 : ℝ)..1,
      (fun y : ℝ => g y * F (2 * y)) (x / 2)) =
      ∫ x in (0 : ℝ)..1, g (x / 2) * F x := by
    apply intervalIntegral.integral_congr
    intro x hx
    dsimp only
    rw [show 2 * (x / 2) = x by ring]
  have hfirst : (∫ x in (0 : ℝ)..(1 / 2), g x * F (2 * x)) =
      (1 / 2 : ℂ) * ∫ y in (0 : ℝ)..1, g (y / 2) * F y := by
    rw [hfirst_rewrite] at hfirst_eq
    rw [show (0 : ℝ) / 2 = 0 by norm_num, show (1 : ℝ) / 2 = 1 / 2 by norm_num] at hfirst_eq
    rw [Complex.real_smul] at hfirst_eq
    have h2c : ((2 : ℝ) : ℂ) = (2 : ℂ) := by norm_num
    rw [h2c] at hfirst_eq
    rw [hfirst_eq]
    ring
  have hsecond_eq := intervalIntegral.integral_comp_div_add
      (a := (0 : ℝ)) (b := (1 : ℝ)) (c := (2 : ℝ)) (d := (1 / 2 : ℝ))
      (f := fun x : ℝ => g x * F (2 * x)) (by norm_num)
  have hsecond_rewrite : (∫ x in (0 : ℝ)..1,
      (fun y : ℝ => g y * F (2 * y)) (x / 2 + 1 / 2)) =
      ∫ x in (0 : ℝ)..1, g ((x + 1) / 2) * F x := by
    apply intervalIntegral.integral_congr
    intro x hx
    dsimp only
    have harg : x / 2 + 1 / 2 = (x + 1) / 2 := by ring
    rw [harg, show 2 * ((x + 1) / 2) = x + 1 by ring, hper x]
  have hsecond : (∫ x in (1 / 2 : ℝ)..1, g x * F (2 * x)) =
      (1 / 2 : ℂ) * ∫ y in (0 : ℝ)..1, g ((y + 1) / 2) * F y := by
    rw [hsecond_rewrite] at hsecond_eq
    rw [show (0 : ℝ) / 2 + 1 / 2 = 1 / 2 by norm_num,
      show (1 : ℝ) / 2 + 1 / 2 = 1 by norm_num] at hsecond_eq
    rw [Complex.real_smul] at hsecond_eq
    have h2c : ((2 : ℝ) : ℂ) = (2 : ℂ) := by norm_num
    rw [h2c] at hsecond_eq
    rw [hsecond_eq]
    ring
  have hcont1 : Continuous fun y : ℝ => g (y / 2) * F y :=
    (hg.comp (continuous_id.div_const (2 : ℝ))).mul hF
  have hcont2 : Continuous fun y : ℝ => g ((y + 1) / 2) * F y :=
    (hg.comp ((continuous_id.add continuous_const).div_const (2 : ℝ))).mul hF
  have hi1 : IntervalIntegrable (fun y : ℝ => g (y / 2) * F y) volume (0 : ℝ) 1 :=
    hcont1.intervalIntegrable _ _
  have hi2 : IntervalIntegrable (fun y : ℝ => g ((y + 1) / 2) * F y) volume (0 : ℝ) 1 :=
    hcont2.intervalIntegrable _ _
  have hlin : (∫ y in (0 : ℝ)..1, (g (y / 2) + g ((y + 1) / 2)) * F y) =
      (∫ y in (0 : ℝ)..1, g (y / 2) * F y) +
        (∫ y in (0 : ℝ)..1, g ((y + 1) / 2) * F y) := by
    rw [show (fun y : ℝ => (g (y / 2) + g ((y + 1) / 2)) * F y) =
        fun y : ℝ => g (y / 2) * F y + g ((y + 1) / 2) * F y by
      funext y; ring]
    rw [intervalIntegral.integral_add hi1 hi2]
  rw [hsplit, hfirst, hsecond, hlin]
  ring

private theorem transfer_step_x7r4 (b : Fin 13 → ℝ) (L : ℕ) (n : ℤ) :
    let Phi : ℝ → ℝ := fun x =>
      ∑ k : Fin 13, b k * Real.cos (2 * Real.pi * ((k : ℕ) : ℝ) * x)
    let FF : ℕ → ℝ → ℝ := fun L x =>
      ∏ j ∈ Finset.range L, Phi ((2 : ℝ) ^ j * x)
    let w : ℤ → ℕ → ℂ := fun n L =>
      ∫ x in Icc (0 : ℝ) 1, e ((n : ℝ) * x) * (FF L x : ℂ)
    w n (L + 1) =
      ∑ k : Fin 13,
        if Even (n + (k : ℤ)) then
          (b k : ℂ) / 2 * (w ((n + (k : ℤ)) / 2) L + w ((n - (k : ℤ)) / 2) L)
        else 0 := by
  let Phi : ℝ → ℝ := fun x =>
    ∑ k : Fin 13, b k * Real.cos (2 * Real.pi * ((k : ℕ) : ℝ) * x)
  let FF : ℕ → ℝ → ℝ := fun L x =>
    ∏ j ∈ Finset.range L, Phi ((2 : ℝ) ^ j * x)
  let w : ℤ → ℕ → ℂ := fun n L =>
    ∫ x in Icc (0 : ℝ) 1, e ((n : ℝ) * x) * (FF L x : ℂ)
  change w n (L + 1) = _
  have hPhi_cont : Continuous Phi := by
    dsimp only [Phi]
    fun_prop
  have hFF_cont : ∀ m : ℕ, Continuous (FF m) := by
    intro m
    dsimp only [FF]
    exact continuous_finsetProd _ (fun j hj => hPhi_cont.comp (by fun_prop))
  have hFF_step : ∀ x : ℝ, FF (L + 1) x = Phi x * FF L (2 * x) := by
    intro x
    dsimp only [FF]
    rw [Finset.prod_range_succ', mul_comm]
    simp only [pow_zero, one_mul]
    congr 1
    apply Finset.prod_congr rfl
    intro j hj
    congr 1
    rw [pow_succ]
    ring
  have hFF_per : ∀ y : ℝ, FF L (y + 1) = FF L y := by
    intro y
    dsimp only [FF]
    simpa using Fprod_periodic_int_x7r4 b L y 1
  have hw_step : w n (L + 1) =
      ∫ x in Icc (0 : ℝ) 1, (e ((n : ℝ) * x) * (Phi x : ℂ)) * (FF L (2 * x) : ℂ) := by
    dsimp only [w]
    apply setIntegral_congr_fun measurableSet_Icc
    intro x hx
    dsimp only
    rw [hFF_step x]
    push_cast
    ring
  let g : ℝ → ℂ := fun x => e ((n : ℝ) * x) * (Phi x : ℂ)
  let Fl : ℝ → ℂ := fun y => (FF L y : ℂ)
  have hg_cont : Continuous g := by
    dsimp only [g]
    have he : Continuous fun x : ℝ => e ((n : ℝ) * x) := by
      unfold e
      fun_prop
    exact he.mul (Complex.continuous_ofReal.comp hPhi_cont)
  have hFl_cont : Continuous Fl := Complex.continuous_ofReal.comp (hFF_cont L)
  have hFl_per : ∀ y : ℝ, Fl (y + 1) = Fl y := by
    intro y
    dsimp only [Fl]
    rw [hFF_per y]
  have hsplit := integral_comp_two_mul_periodic_x7r4 g Fl hg_cont hFl_cont hFl_per
  rw [hw_step, hsplit]
  have hg_sum : ∀ y : ℝ, g (y / 2) + g ((y + 1) / 2) =
      ∑ k : Fin 13,
        (b k : ℂ) * (if Even (n + (k : ℤ)) then
          e ((((n + (k : ℤ)) / 2 : ℤ) : ℝ) * y) +
            e ((((n - (k : ℤ)) / 2 : ℤ) : ℝ) * y)
          else 0) := by
    intro y
    have hb := bracket_sum_x7r4 b n y
    dsimp only [g, Phi]
    simpa using hb
  have hInt1 : (∫ y in Icc (0 : ℝ) 1,
        (g (y / 2) + g ((y + 1) / 2)) * Fl y) =
      ∫ y in Icc (0 : ℝ) 1,
        (∑ k : Fin 13,
          (b k : ℂ) * (if Even (n + (k : ℤ)) then
            e ((((n + (k : ℤ)) / 2 : ℤ) : ℝ) * y) +
              e ((((n - (k : ℤ)) / 2 : ℤ) : ℝ) * y)
            else 0)) * Fl y := by
    apply setIntegral_congr_fun measurableSet_Icc
    intro y hy
    dsimp only
    rw [hg_sum y]
  rw [hInt1]
  have hsum_fun : (fun y : ℝ =>
        (∑ k : Fin 13,
          (b k : ℂ) * (if Even (n + (k : ℤ)) then
            e ((((n + (k : ℤ)) / 2 : ℤ) : ℝ) * y) +
              e ((((n - (k : ℤ)) / 2 : ℤ) : ℝ) * y)
            else 0)) * Fl y) =
      fun y : ℝ => ∑ k : Fin 13,
        ((b k : ℂ) * (if Even (n + (k : ℤ)) then
            e ((((n + (k : ℤ)) / 2 : ℤ) : ℝ) * y) +
              e ((((n - (k : ℤ)) / 2 : ℤ) : ℝ) * y)
            else 0)) * Fl y := by
    funext y
    rw [Finset.sum_mul]
  rw [hsum_fun]
  have hcont_e : ∀ r : ℤ, Continuous fun y : ℝ => e ((r : ℝ) * y) := by
    intro r
    unfold e
    fun_prop
  have hTermCont : ∀ k : Fin 13, Continuous fun y : ℝ =>
      ((b k : ℂ) * (if Even (n + (k : ℤ)) then
          e ((((n + (k : ℤ)) / 2 : ℤ) : ℝ) * y) +
            e ((((n - (k : ℤ)) / 2 : ℤ) : ℝ) * y)
          else 0)) * Fl y := by
    intro k
    by_cases hpar : Even (n + (k : ℤ))
    · simp only [if_pos hpar]
      exact ((continuous_const.mul
        ((hcont_e ((n + (k : ℤ)) / 2)).add (hcont_e ((n - (k : ℤ)) / 2)))).mul hFl_cont)
    · simp only [if_neg hpar]
      exact (continuous_const.mul continuous_const).mul hFl_cont
  rw [integral_finsetSum]
  · rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k hk
    by_cases hpar : Even (n + (k : ℤ))
    · rw [if_pos hpar]
      have hfun_if : ∀ y : ℝ,
          ((b k : ℂ) * (if Even (n + (k : ℤ)) then
            e ((((n + (k : ℤ)) / 2 : ℤ) : ℝ) * y) +
              e ((((n - (k : ℤ)) / 2 : ℤ) : ℝ) * y)
            else 0)) * Fl y =
          ((b k : ℂ) * (e ((((n + (k : ℤ)) / 2 : ℤ) : ℝ) * y) +
              e ((((n - (k : ℤ)) / 2 : ℤ) : ℝ) * y))) * Fl y := by
        intro y
        rw [if_pos hpar]
      rw [setIntegral_congr_fun measurableSet_Icc (fun y hy => hfun_if y)]
      have hpt : ∀ y : ℝ,
          ((b k : ℂ) * (e ((((n + (k : ℤ)) / 2 : ℤ) : ℝ) * y) +
              e ((((n - (k : ℤ)) / 2 : ℤ) : ℝ) * y))) * Fl y =
            (b k : ℂ) * (e ((((n + (k : ℤ)) / 2 : ℤ) : ℝ) * y) * Fl y) +
              (b k : ℂ) * (e ((((n - (k : ℤ)) / 2 : ℤ) : ℝ) * y) * Fl y) := by
        intro y; ring
      rw [setIntegral_congr_fun measurableSet_Icc (fun y hy => hpt y)]
      have hiA : IntegrableOn (fun y : ℝ =>
          (b k : ℂ) * (e ((((n + (k : ℤ)) / 2 : ℤ) : ℝ) * y) * Fl y))
          (Icc (0 : ℝ) 1) :=
        ((continuous_const.mul ((hcont_e ((n + (k : ℤ)) / 2)).mul hFl_cont)).continuousOn.integrableOn_compact
          isCompact_Icc)
      have hiB : IntegrableOn (fun y : ℝ =>
          (b k : ℂ) * (e ((((n - (k : ℤ)) / 2 : ℤ) : ℝ) * y) * Fl y))
          (Icc (0 : ℝ) 1) :=
        ((continuous_const.mul ((hcont_e ((n - (k : ℤ)) / 2)).mul hFl_cont)).continuousOn.integrableOn_compact
          isCompact_Icc)
      rw [integral_add hiA hiB, integral_const_mul, integral_const_mul]
      have hw1 : (∫ y in Icc (0 : ℝ) 1,
          e ((((n + (k : ℤ)) / 2 : ℤ) : ℝ) * y) * Fl y) =
          w ((n + (k : ℤ)) / 2) L := by
        dsimp only [w, Fl]
      have hw2 : (∫ y in Icc (0 : ℝ) 1,
          e ((((n - (k : ℤ)) / 2 : ℤ) : ℝ) * y) * Fl y) =
          w ((n - (k : ℤ)) / 2) L := by
        dsimp only [w, Fl]
      rw [hw1, hw2]
      ring
    · rw [if_neg hpar]
      have hzero : ∀ y : ℝ,
          ((b k : ℂ) * (if Even (n + (k : ℤ)) then
            e ((((n + (k : ℤ)) / 2 : ℤ) : ℝ) * y) +
              e ((((n - (k : ℤ)) / 2 : ℤ) : ℝ) * y)
            else 0)) * Fl y = 0 := by
        intro y
        simp [hpar]
      rw [setIntegral_congr_fun measurableSet_Icc (fun y hy => hzero y)]
      simp
  · intro k hk
    exact (hTermCont k).continuousOn.integrableOn_compact isCompact_Icc

private lemma half_mem_Icc_x7r4 (n : ℤ) (hn : n ∈ Finset.Icc (-11 : ℤ) 11)
    (k : Fin 13) (hk : Even (n + (k : ℤ))) :
    ((n + (k : ℤ)) / 2) ∈ Finset.Icc (-11 : ℤ) 11 ∧
    ((n - (k : ℤ)) / 2) ∈ Finset.Icc (-11 : ℤ) 11 := by
  rw [Finset.mem_Icc] at hn
  have hkpos : (0 : ℤ) ≤ (k : ℤ) := by exact_mod_cast Nat.zero_le (k : ℕ)
  have hkup : (k : ℤ) ≤ 12 := by
    have h := k.isLt
    omega
  obtain ⟨r, hr⟩ := even_iff_exists_two_mul.mp hk
  have hk2 : Even (n - (k : ℤ)) := by
    refine even_iff_exists_two_mul.mpr ⟨r - (k : ℤ), ?_⟩
    omega
  obtain ⟨s, hs⟩ := hk2
  have hdiv1 : (n + (k : ℤ)) / 2 = r := by
    rw [hr]
    exact Int.mul_ediv_cancel_left r (by norm_num : (2 : ℤ) ≠ 0)
  have hdiv2 : (n - (k : ℤ)) / 2 = s := by
    rw [hs, ← two_mul]
    exact Int.mul_ediv_cancel_left s (by norm_num : (2 : ℤ) ≠ 0)
  constructor
  · rw [Finset.mem_Icc, hdiv1]
    omega
  · rw [Finset.mem_Icc, hdiv2]
    omega

private theorem transfer_bound_x7r4
    (b : Fin 13 → ℝ) (v : ℤ → ℝ) (ρ : ℝ)
    (hb_nonneg : ∀ k : Fin 13, 0 ≤ b k)
    (hv_nonneg : ∀ n ∈ Finset.Icc (-11 : ℤ) 11, 0 ≤ v n)
    (hv_zero : v 0 = 1)
    (hstep : ∀ n ∈ Finset.Icc (-11 : ℤ) 11,
      (∑ k : Fin 13,
        if Even (n + (k : ℤ)) then
          b k / 2 * (v ((n + (k : ℤ)) / 2) + v ((n - (k : ℤ)) / 2))
        else 0) ≤ ρ * v n)
    (hbphi : ∀ θ : ℝ, Real.exp ((6 / 5) * Real.cos θ) ≤
      ∑ k : Fin 13, b k * Real.cos ((((k : ℕ) : ℝ)) * θ))
    (hρ : 0 ≤ ρ) :
    ∀ K : ℕ,
      (∫ x in Icc (0 : ℝ) 1,
        Real.exp ((6 / 5) * (∑ j ∈ Finset.range K,
          Real.cos (2 * Real.pi * ((2 : ℝ) ^ j) * x)))) ≤ ρ ^ K := by
  intro K
  let Phi : ℝ → ℝ := fun x =>
    ∑ k : Fin 13, b k * Real.cos (2 * Real.pi * ((k : ℕ) : ℝ) * x)
  let FF : ℕ → ℝ → ℝ := fun L x =>
    ∏ j ∈ Finset.range L, Phi ((2 : ℝ) ^ j * x)
  let w : ℤ → ℕ → ℂ := fun n L =>
    ∫ x in Icc (0 : ℝ) 1, e ((n : ℝ) * x) * (FF L x : ℂ)
  let e0 : ℤ → ℝ := fun n => if n = 0 then 1 else 0
  let step : (ℤ → ℝ) → ℤ → ℝ := fun f n =>
    ∑ k : Fin 13,
      if Even (n + (k : ℤ)) then
        b k / 2 * (f ((n + (k : ℤ)) / 2) + f ((n - (k : ℤ)) / 2))
      else 0
  let u : ℕ → ℤ → ℝ := fun L => Nat.rec e0 (fun _ f => step f) L
  have hu_zero : u 0 = e0 := rfl
  have hu_succ : ∀ L : ℕ, u (L + 1) = step (u L) := fun L => rfl
  have hw_eq_u : ∀ L : ℕ, ∀ n : ℤ, n ∈ Finset.Icc (-11 : ℤ) 11 →
      w n L = Complex.ofReal (u L n) := by
    intro L
    induction L with
    | zero =>
      intro n hn
      have hw0 : w n 0 = (e0 n : ℂ) := by
        dsimp only [w, FF]
        simp only [Finset.range_zero, Finset.prod_empty, Complex.ofReal_one, mul_one]
        rw [setIntegral_e_int n]
        by_cases hn0 : n = 0
        · subst hn0
          simp [e0]
        · simp [e0, hn0]
      rw [hw0, hu_zero]
    | succ L ih =>
      intro n hn
      have hrec := transfer_step_x7r4 b L n
      have hrec' : w n (L + 1) =
          ∑ k : Fin 13,
            if Even (n + (k : ℤ)) then
              (b k : ℂ) / 2 * (w ((n + (k : ℤ)) / 2) L + w ((n - (k : ℤ)) / 2) L)
            else 0 := by
        simpa [w, FF, Phi] using hrec
      rw [hrec', hu_succ L]
      dsimp only [step]
      rw [Complex.ofReal_sum]
      apply Finset.sum_congr rfl
      intro k hk
      by_cases hpar : Even (n + (k : ℤ))
      · have hmem := half_mem_Icc_x7r4 n hn k hpar
        have ih1 := ih ((n + (k : ℤ)) / 2) hmem.1
        have ih2 := ih ((n - (k : ℤ)) / 2) hmem.2
        rw [if_pos hpar, if_pos hpar, ih1, ih2]
        push_cast
        ring
      · rw [if_neg hpar, if_neg hpar]
        simp
  have hu_nonneg : ∀ L : ℕ, ∀ n : ℤ, n ∈ Finset.Icc (-11 : ℤ) 11 → 0 ≤ u L n := by
    intro L
    induction L with
    | zero =>
      intro n hn
      rw [hu_zero]
      dsimp only [e0]
      split_ifs <;> norm_num
    | succ L ih =>
      intro n hn
      rw [hu_succ L]
      dsimp only [step]
      apply Finset.sum_nonneg
      intro k hk
      by_cases hpar : Even (n + (k : ℤ))
      · rw [if_pos hpar]
        have hmem := half_mem_Icc_x7r4 n hn k hpar
        have h1 := ih _ hmem.1
        have h2 := ih _ hmem.2
        have hb2 : 0 ≤ b k / 2 := by linarith [hb_nonneg k]
        exact mul_nonneg hb2 (add_nonneg h1 h2)
      · simp [hpar]
  have hu_le : ∀ L : ℕ, ∀ n : ℤ, n ∈ Finset.Icc (-11 : ℤ) 11 →
      u L n ≤ ρ ^ L * v n := by
    intro L
    induction L with
    | zero =>
      intro n hn
      rw [hu_zero]
      dsimp only [e0]
      by_cases hn0 : n = 0
      · subst hn0
        simp [hv_zero]
      · simp [hn0]
        have hv0 := hv_nonneg n hn
        simpa using hv0
    | succ L ih =>
      intro n hn
      have hpownn : 0 ≤ ρ ^ L := pow_nonneg hρ L
      have hu_step_le : u (L + 1) n ≤ step (fun x => ρ ^ L * v x) n := by
        rw [hu_succ L]
        dsimp only [step]
        apply Finset.sum_le_sum
        intro k hk
        by_cases hpar : Even (n + (k : ℤ))
        · rw [if_pos hpar, if_pos hpar]
          have hmem := half_mem_Icc_x7r4 n hn k hpar
          have hb2 : 0 ≤ b k / 2 := by linarith [hb_nonneg k]
          have h1 := ih _ hmem.1
          have h2 := ih _ hmem.2
          exact mul_le_mul_of_nonneg_left (add_le_add h1 h2) hb2
        · rw [if_neg hpar, if_neg hpar]
      have hscal : step (fun x => ρ ^ L * v x) n = ρ ^ L * step v n := by
        dsimp only [step]
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro k hk
        by_cases hpar : Even (n + (k : ℤ))
        · rw [if_pos hpar, if_pos hpar]
          ring
        · rw [if_neg hpar, if_neg hpar]
          ring
      calc u (L + 1) n = step (u L) n := hu_succ L ▸ rfl
        _ ≤ step (fun x => ρ ^ L * v x) n := hu_step_le
        _ = ρ ^ L * step v n := hscal
        _ ≤ ρ ^ L * (ρ * v n) :=
            mul_le_mul_of_nonneg_left (hstep n hn) hpownn
        _ = ρ ^ (L + 1) * v n := by ring
  -- now integral comparison
  have h0mem : (0 : ℤ) ∈ Finset.Icc (-11 : ℤ) 11 := by
    rw [Finset.mem_Icc]; norm_num
  have hFF_ge : ∀ x : ℝ,
      Real.exp ((6 / 5) * (∑ j ∈ Finset.range K,
          Real.cos (2 * Real.pi * ((2 : ℝ) ^ j) * x))) ≤ FF K x := by
    intro x
    have hexp_prod : Real.exp ((6 / 5) * (∑ j ∈ Finset.range K,
          Real.cos (2 * Real.pi * ((2 : ℝ) ^ j) * x))) =
        ∏ j ∈ Finset.range K,
          Real.exp ((6 / 5) * Real.cos (2 * Real.pi * ((2 : ℝ) ^ j) * x)) := by
      rw [← Real.exp_sum]
      congr 1
      rw [Finset.mul_sum]
    rw [hexp_prod]
    dsimp only [FF]
    apply Finset.prod_le_prod₀
    · intro j hj
      exact (Real.exp_pos _).le
    · intro j hj
      have hp := hbphi (2 * Real.pi * (((2 : ℝ) ^ j) * x))
      have hL : Real.exp ((6 / 5) * Real.cos (2 * Real.pi * ((2 : ℝ) ^ j) * x)) =
          Real.exp ((6 / 5) * Real.cos (2 * Real.pi * (((2 : ℝ) ^ j) * x))) := by
        congr 2
        ring
      have hR : (∑ k : Fin 13, b k *
            Real.cos ((((k : ℕ) : ℝ)) * (2 * Real.pi * (((2 : ℝ) ^ j) * x)))) =
          Phi (((2 : ℝ) ^ j) * x) := by
        dsimp only [Phi]
        apply Finset.sum_congr rfl
        intro k hk
        congr 2
        ring
      rw [hR, ← hL] at hp
      exact hp
  have hint_le : (∫ x in Icc (0 : ℝ) 1,
        Real.exp ((6 / 5) * (∑ j ∈ Finset.range K,
          Real.cos (2 * Real.pi * ((2 : ℝ) ^ j) * x))))
      ≤ ∫ x in Icc (0 : ℝ) 1, FF K x := by
    apply setIntegral_mono_on
    · have hcont : Continuous fun x : ℝ => Real.exp ((6 / 5) * (∑ j ∈ Finset.range K,
          Real.cos (2 * Real.pi * ((2 : ℝ) ^ j) * x))) := by fun_prop
      exact hcont.continuousOn.integrableOn_compact isCompact_Icc
    · have hPhi_cont : Continuous Phi := by
        dsimp only [Phi]; fun_prop
      have hFF_cont : Continuous (FF K) := by
        dsimp only [FF]
        exact continuous_finsetProd _ (fun j hj => hPhi_cont.comp (by fun_prop))
      exact hFF_cont.continuousOn.integrableOn_compact isCompact_Icc
    · exact measurableSet_Icc
    · intro x hx
      exact hFF_ge x
  have hint_FF : (∫ x in Icc (0 : ℝ) 1, FF K x) ≤ ρ ^ K := by
    have hw0 : w 0 K = (((∫ x in Icc (0 : ℝ) 1, FF K x : ℝ)) : ℂ) := by
      dsimp only [w]
      have hintegrand : (fun x : ℝ => e (((0 : ℤ) : ℝ) * x) * (FF K x : ℂ)) =
          fun x : ℝ => (FF K x : ℂ) := by
        funext x
        have hzero : (((0 : ℤ) : ℝ) * x) = 0 := by norm_num
        rw [hzero]
        unfold e
        simp
      rw [hintegrand]
      exact integral_ofReal (μ := volume.restrict (Icc (0 : ℝ) 1)) (f := FF K)
    have hw_u := hw_eq_u K 0 h0mem
    have hu0le := hu_le K 0 h0mem
    have hcast_eq : Complex.ofReal (u K 0) = Complex.ofReal (∫ x in Icc (0 : ℝ) 1, FF K x) := by
      rw [← hw_u, hw0]
    have hreal_eq : u K 0 = ∫ x in Icc (0 : ℝ) 1, FF K x :=
      Complex.ofReal_injective hcast_eq
    rw [← hreal_eq]
    calc u K 0 ≤ ρ ^ K * v 0 := hu0le
      _ = ρ ^ K := by rw [hv_zero, mul_one]
  exact hint_le.trans hint_FF

private lemma conj_e_x7r4 (t : ℝ) : (starRingEnd ℂ) (e t) = e (-t) := by
  unfold e
  rw [← Complex.exp_conj]
  congr 1
  simp only [map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I, Complex.ofReal_neg]
  ring

private lemma G_conj_x7r4 (K : ℕ) (x : ℝ) :
    (starRingEnd ℂ) (((6 / 5 : ℝ) : ℂ) * ∑ j ∈ Finset.range K, e ((2 : ℝ) ^ j * x))
      = (((6 / 5 : ℝ) : ℂ) * ∑ j ∈ Finset.range K, e (-((2 : ℝ) ^ j * x))) := by
  rw [map_mul, Complex.conj_ofReal, map_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  exact conj_e_x7r4 _

private lemma pow_sum_expand_x7r4 (K m : ℕ) (x : ℝ) :
    ((((6 / 5 : ℝ) : ℂ) * ∑ j ∈ Finset.range K, e ((2 : ℝ) ^ j * x)) ^ m)
      = ∑ p ∈ Fintype.piFinset (fun _ : Fin m => Finset.range K),
          (((6 / 5 : ℝ) ^ m : ℝ) : ℂ) *
            e ((((∑ i : Fin m, ((2 : ℤ) ^ (p i)) : ℤ) : ℝ) * x)) := by
  rw [show (((6 / 5 : ℝ) : ℂ) * ∑ j ∈ Finset.range K, e ((2 : ℝ) ^ j * x)) =
      ∑ j ∈ Finset.range K, (((6 / 5 : ℝ) : ℂ) * e ((2 : ℝ) ^ j * x)) by
        rw [Finset.mul_sum]]
  rw [Finset.sum_pow' (Finset.range K)
    (fun j => (((6 / 5 : ℝ) : ℂ) * e ((2 : ℝ) ^ j * x))) m]
  apply Finset.sum_congr rfl
  intro p hp
  rw [Finset.prod_mul_distrib]
  have hconst : (∏ i : Fin m, (((6 / 5 : ℝ) : ℂ))) = (((6 / 5 : ℝ) ^ m : ℝ) : ℂ) := by
    simp [Finset.prod_const, Complex.ofReal_pow]
    rw [div_pow]
  have hsumexp : (∑ i : Fin m, ((2 : ℝ) ^ (p i) * x)) =
      (((∑ i : Fin m, ((2 : ℤ) ^ (p i)) : ℤ) : ℝ) * x) := by
    have hcast : ((∑ i : Fin m, ((2 : ℤ) ^ (p i)) : ℤ) : ℝ) =
        ∑ i : Fin m, ((2 : ℝ) ^ (p i)) := by
      push_cast
      rfl
    rw [hcast, Finset.sum_mul]
  have hprod_e : (∏ i : Fin m, e ((2 : ℝ) ^ (p i) * x)) =
      e (((∑ i : Fin m, ((2 : ℤ) ^ (p i)) : ℤ) : ℝ) * x) := by
    rw [← e_sum, hsumexp]
  rw [hconst, hprod_e]

private lemma int_pow_conj_re_nonneg_x7r4 (K m ν : ℕ) (hν : ν ≤ m) :
    let G : ℝ → ℂ := fun x =>
      ((6 / 5 : ℝ) : ℂ) * ∑ j ∈ Finset.range K, e ((2 : ℝ) ^ j * x)
    0 ≤ (∫ x in Icc (0 : ℝ) 1, (G x) ^ ν * ((starRingEnd ℂ) (G x)) ^ (m - ν)).re := by
  let G : ℝ → ℂ := fun x =>
    ((6 / 5 : ℝ) : ℂ) * ∑ j ∈ Finset.range K, e ((2 : ℝ) ^ j * x)
  change 0 ≤ (∫ x in Icc (0 : ℝ) 1, (G x) ^ ν * ((starRingEnd ℂ) (G x)) ^ (m - ν)).re
  let Pν := Fintype.piFinset (fun _ : Fin ν => Finset.range K)
  let Pm := Fintype.piFinset (fun _ : Fin (m - ν) => Finset.range K)
  let Lν : (Fin ν → ℕ) → ℤ := fun p => ∑ i : Fin ν, (2 : ℤ) ^ (p i)
  let Lm : (Fin (m - ν) → ℕ) → ℤ := fun q => ∑ i : Fin (m - ν), (2 : ℤ) ^ (q i)
  have hpt : ∀ x : ℝ, (G x) ^ ν * ((starRingEnd ℂ) (G x)) ^ (m - ν) =
      ∑ p ∈ Pν, ∑ q ∈ Pm,
        (((6 / 5 : ℝ) ^ m : ℝ) : ℂ) *
          e ((((Lν p - Lm q : ℤ) : ℝ)) * x) := by
    intro x
    have hconj_eq : (starRingEnd ℂ) (G x) =
        ((6 / 5 : ℝ) : ℂ) * ∑ j ∈ Finset.range K, e ((2 : ℝ) ^ j * (-x)) := by
      dsimp only [G]
      rw [G_conj_x7r4 K x]
      congr 1
      apply Finset.sum_congr rfl
      intro j hj
      congr 1
      ring
    rw [hconj_eq]
    rw [pow_sum_expand_x7r4 K ν x, pow_sum_expand_x7r4 K (m - ν) (-x)]
    rw [Finset.sum_mul_sum]
    apply Finset.sum_congr rfl
    intro p hp
    apply Finset.sum_congr rfl
    intro q hq
    -- coefficient product
    have hcoef : (((6 / 5 : ℝ) ^ ν : ℝ) : ℂ) * (((6 / 5 : ℝ) ^ (m - ν) : ℝ) : ℂ) =
        (((6 / 5 : ℝ) ^ m : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul, ← pow_add, Nat.add_sub_cancel' hν]
    have hstep1 : (((6 / 5 : ℝ) ^ ν : ℝ) : ℂ) *
          e (((Lν p : ℤ) : ℝ) * x) *
          ((((6 / 5 : ℝ) ^ (m - ν) : ℝ) : ℂ) *
          e (((Lm q : ℤ) : ℝ) * (-x)))
        = ((((6 / 5 : ℝ) ^ ν : ℝ) : ℂ) * (((6 / 5 : ℝ) ^ (m - ν) : ℝ) : ℂ)) *
          (e (((Lν p : ℤ) : ℝ) * x) * e (((Lm q : ℤ) : ℝ) * (-x))) := by ring
    rw [hstep1, hcoef, ← e_add]
    congr 1
    congr 1
    have hsub : ((Lν p : ℝ) * x + (Lm q : ℝ) * (-x)) =
        (((Lν p - Lm q : ℤ) : ℝ) * x) := by
      push_cast
      ring
    exact hsub
  have hInt_eq : (∫ x in Icc (0 : ℝ) 1,
      (G x) ^ ν * ((starRingEnd ℂ) (G x)) ^ (m - ν)) =
      (((∑ p ∈ Pν, ∑ q ∈ Pm,
          ((6 / 5 : ℝ) ^ m) * (if Lν p = Lm q then (1 : ℝ) else 0) : ℝ) : ℂ)) := by
    simp_rw [hpt]
    have hcont_e : ∀ r : ℤ, Continuous fun x : ℝ => e ((r : ℝ) * x) := by
      intro r; unfold e; fun_prop
    -- expand integral of double sum
    rw [integral_finsetSum]
    · rw [Complex.ofReal_sum]
      apply Finset.sum_congr rfl
      intro p hp
      rw [integral_finsetSum]
      · rw [Complex.ofReal_sum]
        apply Finset.sum_congr rfl
        intro q hq
        rw [integral_const_mul, setIntegral_e_int]
        by_cases heq : Lν p - Lm q = 0
        · have hEq : Lν p = Lm q := by omega
          rw [if_pos heq]
          simp [hEq]
        · have hNe : Lν p ≠ Lm q := by omega
          rw [if_neg heq]
          simp [hNe]
        -- cast sum later?
      · intro q hq
        exact ((continuous_const.mul (hcont_e (Lν p - Lm q))).continuousOn.integrableOn_compact
          isCompact_Icc)
    · intro p hp
      have hcont_inner : Continuous fun x : ℝ =>
          ∑ q ∈ Pm, (((6 / 5 : ℝ) ^ m : ℝ) : ℂ) *
            e ((((Lν p - Lm q : ℤ) : ℝ)) * x) := by
        apply continuous_finsetSum
        intro q hq
        exact continuous_const.mul (hcont_e (Lν p - Lm q))
      exact hcont_inner.continuousOn.integrableOn_compact isCompact_Icc
  rw [hInt_eq, Complex.ofReal_re]
  apply Finset.sum_nonneg
  intro p hp
  apply Finset.sum_nonneg
  intro q hq
  have hpw : (0 : ℝ) ≤ (6 / 5 : ℝ) ^ m := by positivity
  split_ifs <;> norm_num <;> linarith [hpw]

private lemma re_pow_cast_sum_x7r4 (K n : ℕ) (x : ℝ) :
    let G : ℝ → ℂ := fun x =>
      ((6 / 5 : ℝ) : ℂ) * ∑ l ∈ Finset.range K, e ((2 : ℝ) ^ l * x)
    ((((G x).re) ^ n : ℝ) : ℂ) =
      ∑ ν ∈ Finset.range (n + 1),
        (((Nat.choose n ν : ℝ) / (2 : ℝ) ^ n : ℝ) : ℂ) *
          ((G x) ^ ν * ((starRingEnd ℂ) (G x)) ^ (n - ν)) := by
  let G : ℝ → ℂ := fun x =>
    ((6 / 5 : ℝ) : ℂ) * ∑ l ∈ Finset.range K, e ((2 : ℝ) ^ l * x)
  dsimp only
  have hre : ((G x).re : ℂ) = (G x + (starRingEnd ℂ) (G x)) / 2 := by
    rw [Complex.re_eq_add_conj]
  rw [show ((((G x).re) ^ n : ℝ) : ℂ) = (((G x).re : ℂ)) ^ n by rw [Complex.ofReal_pow]]
  rw [hre]
  rw [div_pow, add_pow, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro ν hν
  set A : ℂ := (G x) ^ ν * ((starRingEnd ℂ) (G x)) ^ (n - ν) with hA
  have hcoef : ((Nat.choose n ν : ℝ) / (2 : ℝ) ^ n : ℝ) =
      (Nat.choose n ν : ℝ) / (2 : ℝ) ^ n := rfl
  calc A * (Nat.choose n ν : ℂ) / (2 : ℂ) ^ n
      = (Nat.choose n ν : ℂ) * (((2 : ℂ) ^ n)⁻¹) * A := by
        rw [div_eq_mul_inv]
        ring
    _ = (((Nat.choose n ν : ℝ) / (2 : ℝ) ^ n : ℝ) : ℂ) * A := by
        push_cast
        rw [div_eq_mul_inv]

private lemma re_pow_integral_eq_sum_x7r4 (K n : ℕ) :
    let G : ℝ → ℂ := fun x =>
      ((6 / 5 : ℝ) : ℂ) * ∑ l ∈ Finset.range K, e ((2 : ℝ) ^ l * x)
    (∫ x in Icc (0 : ℝ) 1, ((G x).re) ^ n) =
      ∑ ν ∈ Finset.range (n + 1),
        ((Nat.choose n ν : ℝ) / (2 : ℝ) ^ n) *
          (∫ x in Icc (0 : ℝ) 1,
            (G x) ^ ν * ((starRingEnd ℂ) (G x)) ^ (n - ν)).re := by
  let G : ℝ → ℂ := fun x =>
    ((6 / 5 : ℝ) : ℂ) * ∑ l ∈ Finset.range K, e ((2 : ℝ) ^ l * x)
  change (∫ x in Icc (0 : ℝ) 1, ((G x).re) ^ n) = _
  have hGcont : Continuous G := by
    dsimp only [G]
    have he_cont : ∀ r : ℝ, Continuous fun x : ℝ => e (r * x) := by
      intro r; unfold e; fun_prop
    exact continuous_const.mul (continuous_finsetSum _ (fun l hl => he_cont _))
  have hIntC : ((∫ x in Icc (0 : ℝ) 1, ((G x).re) ^ n : ℝ) : ℂ) =
      ∫ x in Icc (0 : ℝ) 1, ((((G x).re) ^ n : ℝ) : ℂ) := by
    exact (integral_ofReal).symm
  have hExpand : (∫ x in Icc (0 : ℝ) 1, ((((G x).re) ^ n : ℝ) : ℂ)) =
      ∑ ν ∈ Finset.range (n + 1),
        (((Nat.choose n ν : ℝ) / (2 : ℝ) ^ n : ℝ) : ℂ) *
          ∫ x in Icc (0 : ℝ) 1,
            (G x) ^ ν * ((starRingEnd ℂ) (G x)) ^ (n - ν) := by
    have hpoint : ∀ x : ℝ, ((((G x).re) ^ n : ℝ) : ℂ) =
        ∑ ν ∈ Finset.range (n + 1),
          (((Nat.choose n ν : ℝ) / (2 : ℝ) ^ n : ℝ) : ℂ) *
            ((G x) ^ ν * ((starRingEnd ℂ) (G x)) ^ (n - ν)) := by
      intro x
      dsimp only [G]
      exact re_pow_cast_sum_x7r4 K n x
    simp_rw [hpoint]
    rw [integral_finsetSum]
    · apply Finset.sum_congr rfl
      intro ν hν
      rw [integral_const_mul]
    · intro ν hν
      have hcont : Continuous fun x : ℝ =>
          ((G x) ^ ν * ((starRingEnd ℂ) (G x)) ^ (n - ν)) :=
        (hGcont.pow ν).mul ((Complex.continuous_conj.comp hGcont).pow (n - ν))
      exact (continuous_const.mul hcont).continuousOn.integrableOn_compact isCompact_Icc
  calc (∫ x in Icc (0 : ℝ) 1, ((G x).re) ^ n)
      = (((∫ x in Icc (0 : ℝ) 1, ((G x).re) ^ n : ℝ) : ℂ)).re := by
          rw [Complex.ofReal_re]
    _ = ((∫ x in Icc (0 : ℝ) 1, ((((G x).re) ^ n : ℝ) : ℂ))).re := by rw [hIntC]
    _ = (∑ ν ∈ Finset.range (n + 1),
          (((Nat.choose n ν : ℝ) / (2 : ℝ) ^ n : ℝ) : ℂ) *
            ∫ x in Icc (0 : ℝ) 1,
              (G x) ^ ν * ((starRingEnd ℂ) (G x)) ^ (n - ν)).re := by rw [hExpand]
    _ = ∑ ν ∈ Finset.range (n + 1),
          ((Nat.choose n ν : ℝ) / (2 : ℝ) ^ n) *
            (∫ x in Icc (0 : ℝ) 1,
              (G x) ^ ν * ((starRingEnd ℂ) (G x)) ^ (n - ν)).re := by
        rw [Complex.re_sum]
        apply Finset.sum_congr rfl
        intro ν hν
        rw [Complex.re_ofReal_mul]

private lemma int_re_pow_nonneg_x7r4 (K n : ℕ) :
    let G : ℝ → ℂ := fun x =>
      ((6 / 5 : ℝ) : ℂ) * ∑ l ∈ Finset.range K, e ((2 : ℝ) ^ l * x)
    0 ≤ ∫ x in Icc (0 : ℝ) 1, ((G x).re) ^ n := by
  let G : ℝ → ℂ := fun x =>
    ((6 / 5 : ℝ) : ℂ) * ∑ l ∈ Finset.range K, e ((2 : ℝ) ^ l * x)
  change 0 ≤ ∫ x in Icc (0 : ℝ) 1, ((G x).re) ^ n
  rw [re_pow_integral_eq_sum_x7r4 K n]
  apply Finset.sum_nonneg
  intro ν hν
  have hc : 0 ≤ (Nat.choose n ν : ℝ) / (2 : ℝ) ^ n := by positivity
  have hn : 0 ≤ (∫ x in Icc (0 : ℝ) 1,
      (G x) ^ ν * ((starRingEnd ℂ) (G x)) ^ (n - ν)).re := by
    have hle : ν ≤ n := by
      have := Finset.mem_range.mp hν
      omega
    exact int_pow_conj_re_nonneg_x7r4 K n ν hle
  exact mul_nonneg hc hn

private lemma moment_le_x7r4 (K j : ℕ) :
    let G : ℝ → ℂ := fun x =>
      ((6 / 5 : ℝ) : ℂ) * ∑ l ∈ Finset.range K, e ((2 : ℝ) ^ l * x)
    (∫ x in Icc (0 : ℝ) 1, ‖G x‖ ^ (2 * j)) ≤
      (2 * (j : ℝ) + 1) * (∫ x in Icc (0 : ℝ) 1, ((G x).re) ^ (2 * j)) := by
  let G : ℝ → ℂ := fun x =>
    ((6 / 5 : ℝ) : ℂ) * ∑ l ∈ Finset.range K, e ((2 : ℝ) ^ l * x)
  change (∫ x in Icc (0 : ℝ) 1, ‖G x‖ ^ (2 * j)) ≤
    (2 * (j : ℝ) + 1) * (∫ x in Icc (0 : ℝ) 1, ((G x).re) ^ (2 * j))
  let I : ℕ → ℝ := fun ν =>
    (∫ x in Icc (0 : ℝ) 1,
      (G x) ^ ν * ((starRingEnd ℂ) (G x)) ^ (2 * j - ν)).re
  have hsum_eq := re_pow_integral_eq_sum_x7r4 K (2 * j)
  change (∫ x in Icc (0 : ℝ) 1, ((G x).re) ^ (2 * j)) =
    ∑ ν ∈ Finset.range (2 * j + 1),
      ((Nat.choose (2 * j) ν : ℝ) / (2 : ℝ) ^ (2 * j)) * I ν at hsum_eq
  have hI_nonneg : ∀ ν ∈ Finset.range (2 * j + 1), 0 ≤ I ν := by
    intro ν hν
    have hle : ν ≤ 2 * j := by
      have := Finset.mem_range.mp hν
      omega
    exact int_pow_conj_re_nonneg_x7r4 K (2 * j) ν hle
  have hterm_nonneg : ∀ ν ∈ Finset.range (2 * j + 1),
      0 ≤ ((Nat.choose (2 * j) ν : ℝ) / (2 : ℝ) ^ (2 * j)) * I ν := by
    intro ν hν
    exact mul_nonneg (by positivity) (hI_nonneg ν hν)
  have hjmem : j ∈ Finset.range (2 * j + 1) := by
    rw [Finset.mem_range]; omega
  have hmid_le : ((Nat.choose (2 * j) j : ℝ) / (2 : ℝ) ^ (2 * j)) * I j ≤
      ∫ x in Icc (0 : ℝ) 1, ((G x).re) ^ (2 * j) := by
    rw [hsum_eq]
    exact Finset.single_le_sum hterm_nonneg hjmem
  have hI_mid : I j = ∫ x in Icc (0 : ℝ) 1, ‖G x‖ ^ (2 * j) := by
    dsimp only [I]
    have hsub : 2 * j - j = j := by omega
    rw [hsub]
    have hEqInt : (∫ x in Icc (0 : ℝ) 1,
        (G x) ^ j * ((starRingEnd ℂ) (G x)) ^ j) =
        ∫ x in Icc (0 : ℝ) 1, (((‖G x‖ ^ (2 * j) : ℝ)) : ℂ) := by
      apply setIntegral_congr_fun measurableSet_Icc
      intro x hx
      have hmul : (G x) ^ j * ((starRingEnd ℂ) (G x)) ^ j =
          (((‖G x‖ ^ (2 * j) : ℝ)) : ℂ) := by
        have hconj : (G x) * (starRingEnd ℂ) (G x) = ((‖G x‖ ^ 2 : ℝ) : ℂ) := by
          rw [Complex.mul_conj']
          norm_num
        calc (G x) ^ j * ((starRingEnd ℂ) (G x)) ^ j
            = ((G x) * (starRingEnd ℂ) (G x)) ^ j := by ring
          _ = (((‖G x‖ ^ 2 : ℝ) : ℂ)) ^ j := by rw [hconj]
          _ = (((‖G x‖ ^ (2 * j) : ℝ)) : ℂ) := by
            rw [← Complex.ofReal_pow, ← pow_mul]
      exact hmul
    rw [hEqInt]
    have hcast : (∫ x in Icc (0 : ℝ) 1, (((‖G x‖ ^ (2 * j) : ℝ)) : ℂ)) =
        ((∫ x in Icc (0 : ℝ) 1, ‖G x‖ ^ (2 * j) : ℝ) : ℂ) := integral_ofReal
    rw [hcast, Complex.ofReal_re]
  have hcoef_pos : (0 : ℝ) < (Nat.choose (2 * j) j : ℝ) / (2 : ℝ) ^ (2 * j) := by
    have hpos : 0 < (Nat.choose (2 * j) j : ℝ) := by
      exact_mod_cast Nat.choose_pos (Nat.le_mul_of_pos_left j (by norm_num : 0 < 2))
    positivity
  rw [hI_mid] at hmid_le
  have h1 : (∫ x in Icc (0 : ℝ) 1, ‖G x‖ ^ (2 * j)) ≤
      (1 / ((Nat.choose (2 * j) j : ℝ) / (2 : ℝ) ^ (2 * j))) *
        (∫ x in Icc (0 : ℝ) 1, ((G x).re) ^ (2 * j)) := by
    have hposinv : 0 ≤ 1 / ((Nat.choose (2 * j) j : ℝ) / (2 : ℝ) ^ (2 * j)) := by
      positivity
    have hm := mul_le_mul_of_nonneg_left hmid_le hposinv
    calc (∫ x in Icc (0 : ℝ) 1, ‖G x‖ ^ (2 * j))
        = (1 / ((Nat.choose (2 * j) j : ℝ) / (2 : ℝ) ^ (2 * j))) *
            (((Nat.choose (2 * j) j : ℝ) / (2 : ℝ) ^ (2 * j)) *
              (∫ x in Icc (0 : ℝ) 1, ‖G x‖ ^ (2 * j))) := by
          have hchne : (Nat.choose (2 * j) j : ℝ) ≠ 0 := by
            have hpos : 0 < (Nat.choose (2 * j) j : ℝ) := by
              exact_mod_cast Nat.choose_pos (Nat.le_mul_of_pos_left j (by norm_num : 0 < 2))
            positivity
          have hpowne : (2 : ℝ) ^ (2 * j) ≠ 0 := by positivity
          field_simp [hchne, hpowne]
      _ ≤ (1 / ((Nat.choose (2 * j) j : ℝ) / (2 : ℝ) ^ (2 * j))) *
            (∫ x in Icc (0 : ℝ) 1, ((G x).re) ^ (2 * j)) := hm
  have hcoef_le : 1 / ((Nat.choose (2 * j) j : ℝ) / (2 : ℝ) ^ (2 * j)) ≤
      2 * (j : ℝ) + 1 := by
    have hnatR : (2 : ℝ) ^ (2 * j) ≤
        (2 * (j : ℝ) + 1) * (Nat.choose (2 * j) j : ℝ) := by
      have hnat := Nat.four_pow_le_two_mul_add_one_mul_centralBinom j
      rw [Nat.centralBinom_eq_two_mul_choose] at hnat
      have hcast : (4 : ℝ) ^ j ≤
          ((2 * j + 1 : ℕ) : ℝ) * (Nat.choose (2 * j) j : ℝ) := by
        exact_mod_cast hnat
      have hpow2 : (2 : ℝ) ^ (2 * j) = (4 : ℝ) ^ j := by
        rw [pow_mul]
        norm_num
      rw [hpow2]
      push_cast at hcast
      exact hcast
    rw [div_le_iff₀ hcoef_pos]
    have hpowpos : (0 : ℝ) < (2 : ℝ) ^ (2 * j) := by positivity
    field_simp [hpowpos.ne']
    linarith
  have hint_nonneg : 0 ≤ ∫ x in Icc (0 : ℝ) 1, ((G x).re) ^ (2 * j) := by
    apply setIntegral_nonneg measurableSet_Icc
    intro x hx
    have hexp : ((G x).re) ^ (2 * j) = (((G x).re) ^ j) ^ 2 := by
      rw [mul_comm, pow_mul]
    rw [hexp]
    exact sq_nonneg _
  calc (∫ x in Icc (0 : ℝ) 1, ‖G x‖ ^ (2 * j))
      ≤ (1 / ((Nat.choose (2 * j) j : ℝ) / (2 : ℝ) ^ (2 * j))) *
          (∫ x in Icc (0 : ℝ) 1, ((G x).re) ^ (2 * j)) := h1
    _ ≤ (2 * (j : ℝ) + 1) * (∫ x in Icc (0 : ℝ) 1, ((G x).re) ^ (2 * j)) :=
        mul_le_mul_of_nonneg_right hcoef_le hint_nonneg

private lemma G_norm_le_x7r4 (K : ℕ) (x : ℝ) :
    let G : ℝ → ℂ := fun x =>
      ((6 / 5 : ℝ) : ℂ) * ∑ l ∈ Finset.range K, e ((2 : ℝ) ^ l * x)
    ‖G x‖ ≤ (6 / 5 : ℝ) * (K : ℝ) := by
  let G : ℝ → ℂ := fun x =>
    ((6 / 5 : ℝ) : ℂ) * ∑ l ∈ Finset.range K, e ((2 : ℝ) ^ l * x)
  change ‖G x‖ ≤ (6 / 5 : ℝ) * (K : ℝ)
  dsimp only [G]
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 6 / 5)]
  have hsum : ‖∑ l ∈ Finset.range K, e ((2 : ℝ) ^ l * x)‖ ≤ (K : ℝ) := by
    calc ‖∑ l ∈ Finset.range K, e ((2 : ℝ) ^ l * x)‖
        ≤ ∑ l ∈ Finset.range K, ‖e ((2 : ℝ) ^ l * x)‖ := norm_sum_le _ _
      _ = ∑ l ∈ Finset.range K, (1 : ℝ) := by
          apply Finset.sum_congr rfl
          intro l hl
          rw [norm_e]
      _ = (K : ℝ) := by simp
  nlinarith [hsum]

private lemma G_re_abs_le_x7r4 (K : ℕ) (x : ℝ) :
    let G : ℝ → ℂ := fun x =>
      ((6 / 5 : ℝ) : ℂ) * ∑ l ∈ Finset.range K, e ((2 : ℝ) ^ l * x)
    |(G x).re| ≤ (6 / 5 : ℝ) * (K : ℝ) := by
  let G : ℝ → ℂ := fun x =>
    ((6 / 5 : ℝ) : ℂ) * ∑ l ∈ Finset.range K, e ((2 : ℝ) ^ l * x)
  change |(G x).re| ≤ (6 / 5 : ℝ) * (K : ℝ)
  have h1 : |(G x).re| ≤ ‖G x‖ := Complex.abs_re_le_norm (G x)
  exact h1.trans (G_norm_le_x7r4 K x)

private lemma moment_le_exp_integral_x7r4 (K j : ℕ) :
    let G : ℝ → ℂ := fun x =>
      ((6 / 5 : ℝ) : ℂ) * ∑ l ∈ Finset.range K, e ((2 : ℝ) ^ l * x)
    (∫ x in Icc (0 : ℝ) 1, ((G x).re) ^ (2 * j) / ((2 * j).factorial : ℝ))
      ≤ ∫ x in Icc (0 : ℝ) 1, Real.exp ((G x).re) := by
  let G : ℝ → ℂ := fun x =>
    ((6 / 5 : ℝ) : ℂ) * ∑ l ∈ Finset.range K, e ((2 : ℝ) ^ l * x)
  change (∫ x in Icc (0 : ℝ) 1, ((G x).re) ^ (2 * j) / ((2 * j).factorial : ℝ)) ≤
    ∫ x in Icc (0 : ℝ) 1, Real.exp ((G x).re)
  let S : ℝ → ℝ := fun x => (G x).re
  let F : ℕ → ℝ → ℝ := fun n x => (S x) ^ n / (n.factorial : ℝ)
  have hGcont : Continuous G := by
    dsimp only [G]
    have he_cont : ∀ r : ℝ, Continuous fun x : ℝ => e (r * x) := by
      intro r; unfold e; fun_prop
    exact continuous_const.mul (continuous_finsetSum _ (fun l hl => he_cont _))
  have hScont : Continuous S := Complex.continuous_re.comp hGcont
  have hFint : ∀ n : ℕ, Integrable (F n) (volume.restrict (Icc (0 : ℝ) 1)) := by
    intro n
    have hcont : Continuous (F n) := by
      dsimp only [F]
      exact (hScont.pow n).div_const _
    exact hcont.continuousOn.integrableOn_compact isCompact_Icc
  let A : ℝ := (6 / 5 : ℝ) * (K : ℝ)
  have hAle : 0 ≤ A := by dsimp only [A]; positivity
  have hFle : ∀ n : ℕ, (∫ x in Icc (0 : ℝ) 1, ‖F n x‖) ≤ A ^ n / (n.factorial : ℝ) := by
    intro n
    have hnn : ∀ x, 0 ≤ ‖F n x‖ := fun x => norm_nonneg _
    calc (∫ x in Icc (0 : ℝ) 1, ‖F n x‖)
        ≤ ∫ x in Icc (0 : ℝ) 1, (A ^ n / (n.factorial : ℝ)) := by
          apply setIntegral_mono_on
          · exact (hFint n).norm
          · exact integrableOn_const (by simp)
          · exact measurableSet_Icc
          · intro x hx
            dsimp only [F]
            rw [Real.norm_eq_abs, abs_div, abs_pow, abs_of_nonneg (by positivity : 0 ≤ (n.factorial : ℝ))]
            have hSle : |S x| ≤ A := by
              dsimp only [S, A]
              exact G_re_abs_le_x7r4 K x
            have hpow : |S x| ^ n ≤ A ^ n := pow_le_pow_left₀ (abs_nonneg _) hSle n
            exact div_le_div_of_nonneg_right hpow (by positivity)
        _ = A ^ n / (n.factorial : ℝ) := by
          rw [setIntegral_const, Real.volume_real_Icc]
          norm_num
  have hFsum : Summable fun n : ℕ => ∫ x in Icc (0 : ℝ) 1, ‖F n x‖ := by
    refine Summable.of_nonneg_of_le (fun n => ?_) hFle
      (Real.summable_pow_div_factorial A)
    exact integral_nonneg (fun x => norm_nonneg _)
  have hHasSum := hasSum_integral_of_summable_integral_norm (μ := volume.restrict (Icc (0 : ℝ) 1))
    hFint hFsum
  have htsum_exp : ∀ x : ℝ, (∑' n : ℕ, F n x) = Real.exp (S x) := by
    intro x
    dsimp only [F]
    rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
  have hfuneq : (fun x : ℝ => ∑' n : ℕ, F n x) = fun x : ℝ => Real.exp (S x) := by
    funext x; exact htsum_exp x
  have hIntExp : (∑' n : ℕ, ∫ x in Icc (0 : ℝ) 1, F n x) =
      ∫ x in Icc (0 : ℝ) 1, Real.exp (S x) := by
    have hh := hHasSum
    rw [hfuneq] at hh
    exact hh.tsum_eq
  have hterm_nonneg : ∀ n : ℕ, 0 ≤ ∫ x in Icc (0 : ℝ) 1, F n x := by
    intro n
    have hfun : (fun x : ℝ => F n x) = fun x => (1 / (n.factorial : ℝ)) * (S x) ^ n := by
      funext x; dsimp only [F]; ring
    rw [hfun, integral_const_mul]
    exact mul_nonneg (by positivity) (int_re_pow_nonneg_x7r4 K n)
  have hle_tsum : (∫ x in Icc (0 : ℝ) 1, F (2 * j) x) ≤
      ∑' n : ℕ, ∫ x in Icc (0 : ℝ) 1, F n x :=
    hHasSum.summable.le_tsum (2 * j) (fun n hn => hterm_nonneg n)
  calc (∫ x in Icc (0 : ℝ) 1, ((G x).re) ^ (2 * j) / ((2 * j).factorial : ℝ))
      = ∫ x in Icc (0 : ℝ) 1, F (2 * j) x := by rfl
    _ ≤ ∑' n : ℕ, ∫ x in Icc (0 : ℝ) 1, F n x := hle_tsum
    _ = ∫ x in Icc (0 : ℝ) 1, Real.exp (S x) := hIntExp

private lemma sum_pm_range_even_x7r4 (y : ℝ) (N : ℕ) :
    (∑ m ∈ Finset.range (2 * N), y ^ m / (m.factorial : ℝ)) +
      (∑ m ∈ Finset.range (2 * N), (-y) ^ m / (m.factorial : ℝ)) =
      2 * ∑ j ∈ Finset.range N, y ^ (2 * j) / ((2 * j).factorial : ℝ) := by
  induction N with
  | zero => simp
  | succ N ih =>
    have hsplit : ∀ z : ℝ,
        (∑ m ∈ Finset.range (2 * (N + 1)), z ^ m / (m.factorial : ℝ)) =
          (∑ m ∈ Finset.range (2 * N), z ^ m / (m.factorial : ℝ)) +
            z ^ (2 * N) / ((2 * N).factorial : ℝ) +
            z ^ (2 * N + 1) / ((2 * N + 1).factorial : ℝ) := by
      intro z
      rw [show 2 * (N + 1) = (2 * N + 1) + 1 by omega]
      rw [Finset.sum_range_succ]
      rw [show 2 * N + 1 = (2 * N) + 1 by omega]
      rw [Finset.sum_range_succ]
    rw [hsplit y, hsplit (-y), Finset.sum_range_succ]
    have hrearr : (∑ m ∈ Finset.range (2 * N), y ^ m / (m.factorial : ℝ)) +
          y ^ (2 * N) / ((2 * N).factorial : ℝ) +
          y ^ (2 * N + 1) / ((2 * N + 1).factorial : ℝ) +
          ((∑ m ∈ Finset.range (2 * N), (-y) ^ m / (m.factorial : ℝ)) +
            (-y) ^ (2 * N) / ((2 * N).factorial : ℝ) +
            (-y) ^ (2 * N + 1) / ((2 * N + 1).factorial : ℝ)) =
        ((∑ m ∈ Finset.range (2 * N), y ^ m / (m.factorial : ℝ)) +
          (∑ m ∈ Finset.range (2 * N), (-y) ^ m / (m.factorial : ℝ))) +
          (y ^ (2 * N) / ((2 * N).factorial : ℝ) +
            y ^ (2 * N + 1) / ((2 * N + 1).factorial : ℝ) +
            (-y) ^ (2 * N) / ((2 * N).factorial : ℝ) +
            (-y) ^ (2 * N + 1) / ((2 * N + 1).factorial : ℝ)) := by ring
    rw [hrearr, ih]
    have heven : (-y) ^ (2 * N) = y ^ (2 * N) := by
      have hE : Even (2 * N) := even_iff_exists_two_mul.mpr ⟨N, by ring⟩
      exact hE.neg_pow y
    have hodd : (-y) ^ (2 * N + 1) = - y ^ (2 * N + 1) := by
      have hO : Odd (2 * N + 1) := odd_iff_exists_bit1.mpr ⟨N, by ring⟩
      exact hO.neg_pow y
    rw [heven, hodd]
    ring

private lemma real_exp_le_taylor_x7r4 (x : ℝ) (N : ℕ)
    (hx : |x| / ((2 * N + 1 : ℕ) : ℝ) ≤ 1 / 2) :
    Real.exp x ≤ (∑ m ∈ Finset.range (2 * N), x ^ m / (m.factorial : ℝ)) +
      2 * x ^ (2 * N) / ((2 * N).factorial : ℝ) := by
  have hnorm : ‖(x : ℂ)‖ = |x| := by
    rw [Complex.norm_real, Real.norm_eq_abs]
  have hcond : ‖(x : ℂ)‖ / ((2 * N : ℕ).succ : ℝ) ≤ 1 / 2 := by
    rw [show (2 * N : ℕ).succ = 2 * N + 1 by omega, hnorm]
    exact hx
  have hb := Complex.exp_bound' (x := (x : ℂ)) (n := 2 * N) hcond
  have hcast : (((Real.exp x - ∑ m ∈ Finset.range (2 * N), x ^ m / (m.factorial : ℝ)) : ℝ) : ℂ) =
      Complex.exp (x : ℂ) - ∑ m ∈ Finset.range (2 * N), (x : ℂ) ^ m / (m.factorial : ℂ) := by
    rw [← Complex.ofReal_exp]
    push_cast
    rfl
  have hnorm_eq : ‖Complex.exp (x : ℂ) - ∑ m ∈ Finset.range (2 * N), (x : ℂ) ^ m / (m.factorial : ℂ)‖ =
      |Real.exp x - ∑ m ∈ Finset.range (2 * N), x ^ m / (m.factorial : ℝ)| := by
    rw [← hcast, Complex.norm_real, Real.norm_eq_abs]
  rw [hnorm_eq] at hb
  have hpow : ‖(x : ℂ)‖ ^ (2 * N) = x ^ (2 * N) := by
    rw [hnorm]
    exact (even_iff_exists_two_mul.mpr ⟨N, by ring⟩).pow_abs x
  rw [hpow] at hb
  have hbR : |Real.exp x - ∑ m ∈ Finset.range (2 * N), x ^ m / (m.factorial : ℝ)| ≤
      2 * x ^ (2 * N) / ((2 * N).factorial : ℝ) := by
    convert hb using 1
    ring
  have h2 := (abs_le.mp hbR).2
  linarith

private lemma exp_even_taylor_x7r4 (y : ℝ) (hy : 0 ≤ y) (N : ℕ)
    (hcond : y / ((2 * N + 1 : ℕ) : ℝ) ≤ 1 / 2) :
    Real.exp y ≤ 2 * ∑ j ∈ Finset.range N, y ^ (2 * j) / ((2 * j).factorial : ℝ) +
      4 * y ^ (2 * N) / ((2 * N).factorial : ℝ) := by
  have hyabs : |y| = y := abs_of_nonneg hy
  have hpos := real_exp_le_taylor_x7r4 y N (by rwa [hyabs])
  have hneg := real_exp_le_taylor_x7r4 (-y) N (by rw [abs_neg, hyabs]; exact hcond)
  have heven : (-y) ^ (2 * N) = y ^ (2 * N) := by
    have hE : Even (2 * N) := even_iff_exists_two_mul.mpr ⟨N, by ring⟩
    exact hE.neg_pow y
  have hneg2 : Real.exp (-y) ≤
      (∑ m ∈ Finset.range (2 * N), (-y) ^ m / (m.factorial : ℝ)) +
        2 * y ^ (2 * N) / ((2 * N).factorial : ℝ) := by
    simpa [heven] using hneg
  have hsumadd : Real.exp y + Real.exp (-y) ≤
      (∑ m ∈ Finset.range (2 * N), y ^ m / (m.factorial : ℝ)) +
      (∑ m ∈ Finset.range (2 * N), (-y) ^ m / (m.factorial : ℝ)) +
      4 * y ^ (2 * N) / ((2 * N).factorial : ℝ) := by
    calc Real.exp y + Real.exp (-y)
        ≤ ((∑ m ∈ Finset.range (2 * N), y ^ m / (m.factorial : ℝ)) +
            2 * y ^ (2 * N) / ((2 * N).factorial : ℝ)) +
          ((∑ m ∈ Finset.range (2 * N), (-y) ^ m / (m.factorial : ℝ)) +
            2 * y ^ (2 * N) / ((2 * N).factorial : ℝ)) :=
          add_le_add hpos hneg2
      _ = _ := by ring
  have hsum_pm := sum_pm_range_even_x7r4 y N
  rw [hsum_pm] at hsumadd
  have hle_self : Real.exp y ≤ Real.exp y + Real.exp (-y) := by
    linarith [Real.exp_pos (-y)]
  linarith

private lemma factorial_ge_div_three_pow_x7r4 (n : ℕ) (hn : 1 ≤ n) :
    ((n : ℝ) / 3) ^ n ≤ (n.factorial : ℝ) := by
  have hst := Stirling.le_factorial_stirling n
  have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hsqrt : (1 : ℝ) ≤ Real.sqrt (2 * Real.pi * n) := by
    rw [Real.one_le_sqrt]
    have hp := Real.pi_gt_three
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    nlinarith [Real.pi_pos]
  have hbase : (n : ℝ) / 3 ≤ (n : ℝ) / Real.exp 1 := by
    have hinv : (1 / 3 : ℝ) ≤ 1 / Real.exp 1 := by
      rw [one_div, one_div]
      exact (inv_le_inv₀ (by norm_num : (0 : ℝ) < 3) (Real.exp_pos 1)).2
        Real.exp_one_lt_three.le
    calc (n : ℝ) / 3 = (n : ℝ) * (1 / 3) := by ring
      _ ≤ (n : ℝ) * (1 / Real.exp 1) := mul_le_mul_of_nonneg_left hinv hnR.le
      _ = (n : ℝ) / Real.exp 1 := by ring
  have hpow1 : ((n : ℝ) / 3) ^ n ≤ ((n : ℝ) / Real.exp 1) ^ n :=
    pow_le_pow_left₀ (by positivity) hbase n
  have hpow2 : ((n : ℝ) / Real.exp 1) ^ n ≤
      Real.sqrt (2 * Real.pi * n) * ((n : ℝ) / Real.exp 1) ^ n :=
    le_mul_of_one_le_left (pow_nonneg (by positivity) n) hsqrt
  exact hpow1.trans (hpow2.trans hst)

private lemma factorial_two_mul_ge_x7r4 (N : ℕ) (hN : 1 ≤ N) :
    (N : ℝ) ^ (2 * N) / (3 : ℝ) ^ N ≤ ((2 * N).factorial : ℝ) := by
  have h1 := factorial_ge_div_three_pow_x7r4 N hN
  have h2 : (N : ℝ) ^ N ≤ ((N : ℝ) + 1) ^ N :=
    pow_le_pow_left₀ (by positivity) (by linarith) N
  have h3 : ((N.factorial : ℝ) * ((N : ℝ) + 1) ^ N) ≤ ((2 * N).factorial : ℝ) := by
    have hNat : N.factorial * (N + 1) ^ N ≤ (N + N).factorial :=
      Nat.factorial_mul_pow_le_factorial (m := N) (n := N)
    have hNat2 : (N + N) = 2 * N := by omega
    rw [hNat2] at hNat
    exact_mod_cast hNat
  have hmul : (((N : ℝ) / 3) ^ N) * ((N : ℝ) ^ N) ≤
      (N.factorial : ℝ) * ((N : ℝ) + 1) ^ N :=
    mul_le_mul h1 h2 (by positivity) (by positivity)
  have hleft : (((N : ℝ) / 3) ^ N) * ((N : ℝ) ^ N) =
      (N : ℝ) ^ (2 * N) / (3 : ℝ) ^ N := by
    have hNpow : (N : ℝ) ^ N * (N : ℝ) ^ N = (N : ℝ) ^ (2 * N) := by
      rw [← pow_add]
      congr 1
      omega
    rw [div_pow, div_mul_eq_mul_div, hNpow]
  rw [hleft] at hmul
  exact hmul.trans h3

private lemma sum_odd_range_x7r4 (N : ℕ) :
    ∑ j ∈ Finset.range N, (2 * (j : ℝ) + 1) = (N : ℝ) ^ 2 := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring

private lemma abs_moment_bound_x7r4 (K : ℕ) :
    let G : ℝ → ℂ := fun x =>
      ((6 / 5 : ℝ) : ℂ) * ∑ l ∈ Finset.range K, e ((2 : ℝ) ^ l * x)
    (∫ x in Icc (0 : ℝ) 1, Real.exp ‖G x‖) ≤
      200 * (((K : ℝ) + 1) ^ 2) *
        (∫ x in Icc (0 : ℝ) 1, Real.exp ((G x).re)) + 4 := by
  let G : ℝ → ℂ := fun x =>
    ((6 / 5 : ℝ) : ℂ) * ∑ l ∈ Finset.range K, e ((2 : ℝ) ^ l * x)
  change (∫ x in Icc (0 : ℝ) 1, Real.exp ‖G x‖) ≤
    200 * (((K : ℝ) + 1) ^ 2) *
      (∫ x in Icc (0 : ℝ) 1, Real.exp ((G x).re)) + 4
  let N : ℕ := 10 * K + 10
  have hN1 : 1 ≤ N := by dsimp only [N]; omega
  have hGcont : Continuous G := by
    dsimp only [G]
    have he_cont : ∀ r : ℝ, Continuous fun x : ℝ => e (r * x) := by
      intro r; unfold e; fun_prop
    exact continuous_const.mul (continuous_finsetSum _ (fun l hl => he_cont _))
  have hnormcont : Continuous fun x : ℝ => ‖G x‖ := hGcont.norm
  have hpoint : ∀ x : ℝ, Real.exp ‖G x‖ ≤
      2 * ∑ j ∈ Finset.range N, ‖G x‖ ^ (2 * j) / ((2 * j).factorial : ℝ) +
        4 * ‖G x‖ ^ (2 * N) / ((2 * N).factorial : ℝ) := by
    intro x
    have hy0 : 0 ≤ ‖G x‖ := norm_nonneg _
    have hcond : ‖G x‖ / ((2 * N + 1 : ℕ) : ℝ) ≤ 1 / 2 := by
      have hle := G_norm_le_x7r4 K x
      have hdenpos : (0 : ℝ) < ((2 * N + 1 : ℕ) : ℝ) := by positivity
      rw [div_le_iff₀ hdenpos]
      dsimp only [N]
      push_cast
      nlinarith [hle]
    exact exp_even_taylor_x7r4 ‖G x‖ hy0 N hcond
  have hsumcont : Continuous fun x : ℝ =>
      ∑ j ∈ Finset.range N, ‖G x‖ ^ (2 * j) / ((2 * j).factorial : ℝ) := by
    apply continuous_finsetSum
    intro j hj
    exact (hnormcont.pow (2 * j)).div_const _
  have htailcont : Continuous fun x : ℝ =>
      ‖G x‖ ^ (2 * N) / ((2 * N).factorial : ℝ) :=
    (hnormcont.pow (2 * N)).div_const _
  have hRcont : Continuous fun x : ℝ =>
      2 * ∑ j ∈ Finset.range N, ‖G x‖ ^ (2 * j) / ((2 * j).factorial : ℝ) +
        4 * ‖G x‖ ^ (2 * N) / ((2 * N).factorial : ℝ) := by
    apply Continuous.add
    · exact continuous_const.mul hsumcont
    · have hc : Continuous fun x : ℝ =>
          4 * (‖G x‖ ^ (2 * N) / ((2 * N).factorial : ℝ)) :=
        continuous_const.mul htailcont
      convert hc using 1
      funext x
      ring
  have hInt_mono : (∫ x in Icc (0 : ℝ) 1, Real.exp ‖G x‖) ≤
      ∫ x in Icc (0 : ℝ) 1,
        2 * ∑ j ∈ Finset.range N, ‖G x‖ ^ (2 * j) / ((2 * j).factorial : ℝ) +
          4 * ‖G x‖ ^ (2 * N) / ((2 * N).factorial : ℝ) := by
    apply setIntegral_mono_on
    · exact ((Real.continuous_exp.comp hnormcont).continuousOn.integrableOn_compact
        isCompact_Icc)
    · exact hRcont.continuousOn.integrableOn_compact isCompact_Icc
    · exact measurableSet_Icc
    · intro x hx
      exact hpoint x
  have hIntR_expr : (∫ x in Icc (0 : ℝ) 1,
        2 * ∑ j ∈ Finset.range N, ‖G x‖ ^ (2 * j) / ((2 * j).factorial : ℝ) +
          4 * ‖G x‖ ^ (2 * N) / ((2 * N).factorial : ℝ)) =
      2 * ∑ j ∈ Finset.range N,
          (1 / ((2 * j).factorial : ℝ)) * (∫ x in Icc (0 : ℝ) 1, ‖G x‖ ^ (2 * j)) +
        4 * ((1 / ((2 * N).factorial : ℝ)) *
          (∫ x in Icc (0 : ℝ) 1, ‖G x‖ ^ (2 * N))) := by
    have hInt1 : (∫ x in Icc (0 : ℝ) 1,
        2 * ∑ j ∈ Finset.range N, ‖G x‖ ^ (2 * j) / ((2 * j).factorial : ℝ)) =
        2 * ∑ j ∈ Finset.range N,
          (1 / ((2 * j).factorial : ℝ)) * (∫ x in Icc (0 : ℝ) 1, ‖G x‖ ^ (2 * j)) := by
      rw [integral_const_mul]
      congr 1
      have hEq1 : (fun x : ℝ => ∑ j ∈ Finset.range N,
            ‖G x‖ ^ (2 * j) / ((2 * j).factorial : ℝ)) =
          fun x : ℝ => ∑ j ∈ Finset.range N,
            (1 / ((2 * j).factorial : ℝ)) * ‖G x‖ ^ (2 * j) := by
        funext x
        apply Finset.sum_congr rfl
        intro j hj
        ring
      rw [hEq1, integral_finsetSum]
      · apply Finset.sum_congr rfl
        intro j hj
        rw [integral_const_mul]
      · intro j hj
        exact ((continuous_const.mul (hnormcont.pow (2 * j))).continuousOn.integrableOn_compact
          isCompact_Icc)
    have hInt2 : (∫ x in Icc (0 : ℝ) 1,
        4 * ‖G x‖ ^ (2 * N) / ((2 * N).factorial : ℝ)) =
        4 * ((1 / ((2 * N).factorial : ℝ)) *
          (∫ x in Icc (0 : ℝ) 1, ‖G x‖ ^ (2 * N))) := by
      have hEq2 : (fun x : ℝ => 4 * ‖G x‖ ^ (2 * N) / ((2 * N).factorial : ℝ)) =
          fun x : ℝ => (4 * (1 / ((2 * N).factorial : ℝ))) * ‖G x‖ ^ (2 * N) := by
        funext x
        ring
      rw [hEq2, integral_const_mul]
      ring
    have hi1 : IntegrableOn (fun x : ℝ =>
        2 * ∑ j ∈ Finset.range N, ‖G x‖ ^ (2 * j) / ((2 * j).factorial : ℝ))
        (Icc (0 : ℝ) 1) :=
      ((continuous_const.mul hsumcont).continuousOn.integrableOn_compact isCompact_Icc)
    have hc2 : Continuous fun x : ℝ =>
        4 * (‖G x‖ ^ (2 * N) / ((2 * N).factorial : ℝ)) :=
      continuous_const.mul htailcont
    have hi2 : IntegrableOn (fun x : ℝ =>
        4 * ‖G x‖ ^ (2 * N) / ((2 * N).factorial : ℝ)) (Icc (0 : ℝ) 1) := by
      have hc' : Continuous fun x : ℝ =>
          4 * ‖G x‖ ^ (2 * N) / ((2 * N).factorial : ℝ) := by
        convert hc2 using 1
        funext x
        ring
      exact hc'.continuousOn.integrableOn_compact isCompact_Icc
    rw [integral_add hi1 hi2, hInt1, hInt2]
  have hFirstBound : 2 * ∑ j ∈ Finset.range N,
        (1 / ((2 * j).factorial : ℝ)) * (∫ x in Icc (0 : ℝ) 1, ‖G x‖ ^ (2 * j)) ≤
      2 * (N : ℝ) ^ 2 * (∫ x in Icc (0 : ℝ) 1, Real.exp ((G x).re)) := by
    have hterm : ∀ j ∈ Finset.range N,
        (1 / ((2 * j).factorial : ℝ)) * (∫ x in Icc (0 : ℝ) 1, ‖G x‖ ^ (2 * j)) ≤
          (2 * (j : ℝ) + 1) * (∫ x in Icc (0 : ℝ) 1, Real.exp ((G x).re)) := by
      intro j hj
      have hm1 := moment_le_x7r4 K j
      have hm2 := moment_le_exp_integral_x7r4 K j
      have hm1' : (∫ x in Icc (0 : ℝ) 1, ‖G x‖ ^ (2 * j)) ≤
          (2 * (j : ℝ) + 1) * (∫ x in Icc (0 : ℝ) 1, ((G x).re) ^ (2 * j)) := by
        simpa [G] using hm1
      have hm2' : (∫ x in Icc (0 : ℝ) 1, ((G x).re) ^ (2 * j) / ((2 * j).factorial : ℝ)) ≤
          ∫ x in Icc (0 : ℝ) 1, Real.exp ((G x).re) := by
        simpa [G] using hm2
      calc (1 / ((2 * j).factorial : ℝ)) * (∫ x in Icc (0 : ℝ) 1, ‖G x‖ ^ (2 * j))
          ≤ (1 / ((2 * j).factorial : ℝ)) *
              ((2 * (j : ℝ) + 1) * (∫ x in Icc (0 : ℝ) 1, ((G x).re) ^ (2 * j))) :=
            mul_le_mul_of_nonneg_left hm1' (by positivity)
        _ = (2 * (j : ℝ) + 1) *
              ((1 / ((2 * j).factorial : ℝ)) * (∫ x in Icc (0 : ℝ) 1, ((G x).re) ^ (2 * j))) := by
            ring
        _ = (2 * (j : ℝ) + 1) *
              (∫ x in Icc (0 : ℝ) 1, ((G x).re) ^ (2 * j) / ((2 * j).factorial : ℝ)) := by
            congr 1
            congr 1
            rw [show (∫ x in Icc (0 : ℝ) 1, ((G x).re) ^ (2 * j) / ((2 * j).factorial : ℝ)) =
                (1 / ((2 * j).factorial : ℝ)) * (∫ x in Icc (0 : ℝ) 1, ((G x).re) ^ (2 * j)) by
              rw [show (fun x : ℝ => ((G x).re) ^ (2 * j) / ((2 * j).factorial : ℝ)) =
                  fun x : ℝ => (1 / ((2 * j).factorial : ℝ)) * ((G x).re) ^ (2 * j) by
                funext x; ring]
              rw [integral_const_mul]]
        _ ≤ (2 * (j : ℝ) + 1) * (∫ x in Icc (0 : ℝ) 1, Real.exp ((G x).re)) :=
            mul_le_mul_of_nonneg_left hm2' (by positivity)
    have hsumle := Finset.sum_le_sum hterm
    calc 2 * ∑ j ∈ Finset.range N,
          (1 / ((2 * j).factorial : ℝ)) * (∫ x in Icc (0 : ℝ) 1, ‖G x‖ ^ (2 * j))
        ≤ 2 * ∑ j ∈ Finset.range N,
            (2 * (j : ℝ) + 1) * (∫ x in Icc (0 : ℝ) 1, Real.exp ((G x).re)) :=
          mul_le_mul_of_nonneg_left hsumle (by norm_num)
      _ = 2 * (N : ℝ) ^ 2 * (∫ x in Icc (0 : ℝ) 1, Real.exp ((G x).re)) := by
        rw [← Finset.sum_mul, sum_odd_range_x7r4 N]
        ring
  have hTailBound : 4 * ((1 / ((2 * N).factorial : ℝ)) *
      (∫ x in Icc (0 : ℝ) 1, ‖G x‖ ^ (2 * N))) ≤ 1 := by
    let A : ℝ := (6 / 5 : ℝ) * (K : ℝ)
    have hAle : 0 ≤ A := by dsimp only [A]; positivity
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
    have hInt_bound : (∫ x in Icc (0 : ℝ) 1, ‖G x‖ ^ (2 * N)) ≤ A ^ (2 * N) := by
      calc (∫ x in Icc (0 : ℝ) 1, ‖G x‖ ^ (2 * N))
          ≤ ∫ x in Icc (0 : ℝ) 1, A ^ (2 * N) := by
            apply setIntegral_mono_on
            · exact ((hnormcont.pow (2 * N)).continuousOn.integrableOn_compact isCompact_Icc)
            · exact integrableOn_const (by simp)
            · exact measurableSet_Icc
            · intro x hx
              dsimp only [A]
              exact pow_le_pow_left₀ (norm_nonneg _) (G_norm_le_x7r4 K x) (2 * N)
        _ = A ^ (2 * N) := by
          rw [setIntegral_const, Real.volume_real_Icc]
          norm_num
    have hAleN : A ≤ (N : ℝ) / 3 := by
      dsimp only [A, N]
      push_cast
      have hK0 : (0 : ℝ) ≤ (K : ℝ) := by exact_mod_cast Nat.zero_le K
      nlinarith [hK0]
    have hApow : A ^ (2 * N) ≤ (N : ℝ) ^ (2 * N) / (3 : ℝ) ^ (2 * N) := by
      have h1 := pow_le_pow_left₀ hAle hAleN (2 * N)
      have h2 : ((N : ℝ) / 3) ^ (2 * N) = (N : ℝ) ^ (2 * N) / (3 : ℝ) ^ (2 * N) := by
        rw [div_pow]
      rwa [h2] at h1
    have hfactpos : (0 : ℝ) < ((2 * N).factorial : ℝ) := by
      exact_mod_cast Nat.factorial_pos (2 * N)
    have h3Npos : (0 : ℝ) < (3 : ℝ) ^ N := by positivity
    have hfact_ineq := factorial_two_mul_ge_x7r4 N hN1
    have hineq2 : (N : ℝ) ^ (2 * N) / (3 : ℝ) ^ (2 * N) ≤
        ((2 * N).factorial : ℝ) / (3 : ℝ) ^ N := by
      rw [div_le_iff₀ (by positivity : (0 : ℝ) < (3 : ℝ) ^ (2 * N))]
      have hm := mul_le_mul_of_nonneg_right hfact_ineq h3Npos.le
      rw [div_mul_cancel₀ _ h3Npos.ne'] at hm
      have hEq : ((2 * N).factorial : ℝ) / (3 : ℝ) ^ N * (3 : ℝ) ^ (2 * N) =
          ((2 * N).factorial : ℝ) * (3 : ℝ) ^ N := by
        field_simp [h3Npos.ne']
        rw [← pow_mul]
        congr 1
        omega
      rw [hEq]
      exact hm
    have hratio : A ^ (2 * N) / ((2 * N).factorial : ℝ) ≤ 1 / (3 : ℝ) ^ N := by
      rw [div_le_iff₀ hfactpos]
      have hchain := hApow.trans hineq2
      have hEq : ((2 * N).factorial : ℝ) / (3 : ℝ) ^ N =
          (1 / (3 : ℝ) ^ N) * ((2 * N).factorial : ℝ) := by ring
      rwa [hEq] at hchain
    have hmult : 4 * ((1 / ((2 * N).factorial : ℝ)) *
        (∫ x in Icc (0 : ℝ) 1, ‖G x‖ ^ (2 * N))) ≤
        4 * ((1 / ((2 * N).factorial : ℝ)) * A ^ (2 * N)) := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num : (0 : ℝ) ≤ 4)
      apply mul_le_mul_of_nonneg_left hInt_bound (by positivity)
    have hsecond : 4 * ((1 / ((2 * N).factorial : ℝ)) * A ^ (2 * N)) ≤
        4 * (1 / (3 : ℝ) ^ N) := by
      have hEq : (1 / ((2 * N).factorial : ℝ)) * A ^ (2 * N) =
          A ^ (2 * N) / ((2 * N).factorial : ℝ) := by ring
      rw [hEq]
      exact mul_le_mul_of_nonneg_left hratio (by norm_num)
    have hthree : 4 * (1 / (3 : ℝ) ^ N) ≤ 1 := by
      have h9 : (9 : ℝ) ≤ (3 : ℝ) ^ N := by
        have hpow := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 3)
          (show 2 ≤ N by dsimp only [N]; omega)
        norm_num at hpow ⊢
        exact hpow
      rw [mul_one_div, div_le_iff₀ h3Npos]
      linarith [h9]
    exact hmult.trans (hsecond.trans hthree)
  have hpoly : 200 * (((K : ℝ) + 1) ^ 2) =
      2 * (N : ℝ) ^ 2 := by
    dsimp only [N]
    push_cast
    ring
  calc (∫ x in Icc (0 : ℝ) 1, Real.exp ‖G x‖)
      ≤ ∫ x in Icc (0 : ℝ) 1,
          2 * ∑ j ∈ Finset.range N, ‖G x‖ ^ (2 * j) / ((2 * j).factorial : ℝ) +
            4 * ‖G x‖ ^ (2 * N) / ((2 * N).factorial : ℝ) := hInt_mono
    _ = 2 * ∑ j ∈ Finset.range N,
          (1 / ((2 * j).factorial : ℝ)) * (∫ x in Icc (0 : ℝ) 1, ‖G x‖ ^ (2 * j)) +
        4 * ((1 / ((2 * N).factorial : ℝ)) *
          (∫ x in Icc (0 : ℝ) 1, ‖G x‖ ^ (2 * N))) := hIntR_expr
    _ ≤ 2 * (N : ℝ) ^ 2 * (∫ x in Icc (0 : ℝ) 1, Real.exp ((G x).re)) + 1 := by
        linarith [hFirstBound, hTailBound]
    _ = 200 * (((K : ℝ) + 1) ^ 2) *
          (∫ x in Icc (0 : ℝ) 1, Real.exp ((G x).re)) + 1 := by rw [← hpoly]
    _ ≤ 200 * (((K : ℝ) + 1) ^ 2) *
          (∫ x in Icc (0 : ℝ) 1, Real.exp ((G x).re)) + 4 := by linarith


private lemma concrete_step_int_x7r4 :
    let Bf : ℕ → ℤ := fun j => match j with
      | 0 => 1393725594116
      | 1 => 1429355882381
      | 2 => 405191363039
      | 3 => 78718005587
      | 4 => 11601332408
      | 5 => 1375789536
      | 6 => 136417109
      | 7 => 11618455
      | 8 => 867069
      | 9 => 57543
      | 10 => 3442
      | 11 => 182
      | 12 => 10
      | _ => 0
    let Vf : ℤ → ℤ := fun r => match r.natAbs with
      | 0 => 100000000
      | 1 => 77694908
      | 2 => 85375098
      | 3 => 71816458
      | 4 => 87502981
      | 5 => 69221865
      | 6 => 79125958
      | 7 => 69859064
      | 8 => 88152200
      | 9 => 68695722
      | 10 => 76267148
      | 11 => 65360910
      | _ => 0
    ∀ i : Fin 23,
      let n : ℤ := (i : ℤ) - 11;
      100000000 * (∑ k : Fin 13,
        if Even (n + (k : ℤ)) then
          Bf (k : ℕ) * (Vf ((n + (k : ℤ)) / 2) + Vf ((n - (k : ℤ)) / 2))
        else 0) ≤ 343708409310233262984 * Vf n := by
  decide

private lemma concrete_step_le_x7r4 :
    let b : Fin 13 → ℝ :=
      ![ (1393725594116 / 1000000000000 : ℝ),
         (1429355882381 / 1000000000000 : ℝ),
         (405191363039 / 1000000000000 : ℝ),
         (78718005587 / 1000000000000 : ℝ),
         (11601332408 / 1000000000000 : ℝ),
         (1375789536 / 1000000000000 : ℝ),
         (136417109 / 1000000000000 : ℝ),
         (11618455 / 1000000000000 : ℝ),
         (867069 / 1000000000000 : ℝ),
         (57543 / 1000000000000 : ℝ),
         (3442 / 1000000000000 : ℝ),
         (182 / 1000000000000 : ℝ),
         (10 / 1000000000000 : ℝ) ]
    let Vf : ℤ → ℤ := fun r => match r.natAbs with
      | 0 => 100000000
      | 1 => 77694908
      | 2 => 85375098
      | 3 => 71816458
      | 4 => 87502981
      | 5 => 69221865
      | 6 => 79125958
      | 7 => 69859064
      | 8 => 88152200
      | 9 => 68695722
      | 10 => 76267148
      | 11 => 65360910
      | _ => 0
    let v : ℤ → ℝ := fun r => (Vf r : ℝ) / 100000000
    let ρ : ℝ := (343708409310233262984 : ℝ) / 200000000000000000000
    ∀ n ∈ Finset.Icc (-11 : ℤ) 11,
      (∑ k : Fin 13,
        if Even (n + (k : ℤ)) then
          b k / 2 * (v ((n + (k : ℤ)) / 2) + v ((n - (k : ℤ)) / 2))
        else 0) ≤ ρ * v n := by
  let b : Fin 13 → ℝ :=
    ![ (1393725594116 / 1000000000000 : ℝ),
       (1429355882381 / 1000000000000 : ℝ),
       (405191363039 / 1000000000000 : ℝ),
       (78718005587 / 1000000000000 : ℝ),
       (11601332408 / 1000000000000 : ℝ),
       (1375789536 / 1000000000000 : ℝ),
       (136417109 / 1000000000000 : ℝ),
       (11618455 / 1000000000000 : ℝ),
       (867069 / 1000000000000 : ℝ),
       (57543 / 1000000000000 : ℝ),
       (3442 / 1000000000000 : ℝ),
       (182 / 1000000000000 : ℝ),
       (10 / 1000000000000 : ℝ) ]
  let Bf : ℕ → ℤ := fun j => match j with
    | 0 => 1393725594116 | 1 => 1429355882381 | 2 => 405191363039
    | 3 => 78718005587 | 4 => 11601332408 | 5 => 1375789536
    | 6 => 136417109 | 7 => 11618455 | 8 => 867069
    | 9 => 57543 | 10 => 3442 | 11 => 182 | 12 => 10 | _ => 0
  let Vf : ℤ → ℤ := fun r => match r.natAbs with
    | 0 => 100000000 | 1 => 77694908 | 2 => 85375098 | 3 => 71816458
    | 4 => 87502981 | 5 => 69221865 | 6 => 79125958 | 7 => 69859064
    | 8 => 88152200 | 9 => 68695722 | 10 => 76267148 | 11 => 65360910
    | _ => 0
  let v : ℤ → ℝ := fun r => (Vf r : ℝ) / 100000000
  let ρ : ℝ := (343708409310233262984 : ℝ) / 200000000000000000000
  change ∀ n ∈ Finset.Icc (-11 : ℤ) 11,
      (∑ k : Fin 13,
        if Even (n + (k : ℤ)) then
          b k / 2 * (v ((n + (k : ℤ)) / 2) + v ((n - (k : ℤ)) / 2))
        else 0) ≤ ρ * v n
  intro n hn
  rw [Finset.mem_Icc] at hn
  have hge : 0 ≤ n + 11 := by omega
  have hcastn : (((n + 11).toNat : ℕ) : ℤ) = n + 11 := Int.toNat_of_nonneg hge
  let i : Fin 23 := ⟨(n + 11).toNat, by omega⟩
  have hi_n : ((i : ℕ) : ℤ) - 11 = n := by
    dsimp only [i]
    omega
  have hInt := concrete_step_int_x7r4 i
  have hInt_n : 100000000 * (∑ k : Fin 13,
        if Even (n + (k : ℤ)) then
          Bf (k : ℕ) * (Vf ((n + (k : ℤ)) / 2) + Vf ((n - (k : ℤ)) / 2))
        else 0) ≤ 343708409310233262984 * Vf n := by
    have hh := hInt
    dsimp only at hh
    rw [hi_n] at hh
    simpa [Bf, Vf] using hh
  let I_n : ℤ := ∑ k : Fin 13,
        if Even (n + (k : ℤ)) then
          Bf (k : ℕ) * (Vf ((n + (k : ℤ)) / 2) + Vf ((n - (k : ℤ)) / 2))
        else 0
  have hb_eq : ∀ k : Fin 13, b k = (Bf (k : ℕ) : ℝ) / 1000000000000 := by
    intro k
    fin_cases k <;> simp [b, Bf] <;> norm_num
  have hL_eq : (∑ k : Fin 13,
        if Even (n + (k : ℤ)) then
          b k / 2 * (v ((n + (k : ℤ)) / 2) + v ((n - (k : ℤ)) / 2))
        else 0) = (I_n : ℝ) / (2 * 1000000000000 * 100000000) := by
    have hR : ((I_n : ℤ) : ℝ) / (2 * 1000000000000 * 100000000) =
        ∑ k : Fin 13,
          (if Even (n + (k : ℤ)) then
            (Bf (k : ℕ) : ℝ) *
              ((Vf ((n + (k : ℤ)) / 2) : ℝ) + (Vf ((n - (k : ℤ)) / 2) : ℝ))
          else 0) / (2 * 1000000000000 * 100000000) := by
      dsimp only [I_n]
      rw [Int.cast_sum, Finset.sum_div]
      apply Finset.sum_congr rfl
      intro k hk
      by_cases hpar : Even (n + (k : ℤ))
      · simp only [if_pos hpar]; push_cast; ring
      · simp only [if_neg hpar]; simp
    rw [hR]
    apply Finset.sum_congr rfl
    intro k hk
    by_cases hpar : Even (n + (k : ℤ))
    · simp only [if_pos hpar]
      rw [hb_eq k]
      dsimp only [v]
      field_simp
    · simp only [if_neg hpar]
      simp
  have hRHS_eq : ρ * v n =
      ((343708409310233262984 : ℝ) * (Vf n : ℝ)) /
        (2 * 1000000000000 * 100000000 ^ 2) := by
    dsimp only [ρ, v]
    field_simp
    ring
  have hL2 : (I_n : ℝ) / (2 * 1000000000000 * 100000000) =
      ((100000000 : ℝ) * (I_n : ℝ)) /
        (2 * 1000000000000 * 100000000 ^ 2) := by
    field_simp
  have hIntR : (100000000 : ℝ) * (I_n : ℝ) ≤
      (343708409310233262984 : ℝ) * (Vf n : ℝ) := by
    exact_mod_cast hInt_n
  rw [hL_eq, hL2, hRHS_eq]
  exact div_le_div_of_nonneg_right hIntR (by norm_num)

/-- LEAF: Platt and Trudgian sections 3 and 4, the value E of 0.8844473
above 3/4 plus 10 to the minus 10, in the exponential moment form of Pintz
and Ruzsa section 7. Class HARD. CITED-LEFT, Hu P0101 page 194 Lemma 2.3,
Pintz and Ruzsa P0026 display 4.3 and display 7.1. For some t the moment of
exp of t times the norm of the sum of e of 2 to the j x, j below K, is at
most C exp of K psi, with psi minus t lam at most minus E0 log 2. -/
theorem platt_trudgian_moment_certificate :
    ∃ t : ℝ, 0 ≤ t ∧ ∃ ψ : ℝ, 0 ≤ ψ ∧ ∃ E₀ : ℝ, 3 / 4 + 1 / 10 ^ 10 < E₀ ∧
      ψ - t * (PairLinnik.lam : ℝ) ≤ -(E₀ * Real.log 2) ∧ ∃ C : ℝ, ∀ K : ℕ,
        (∫ x in Icc (0 : ℝ) 1,
          Real.exp (t * ‖∑ j ∈ range K, e ((2 : ℝ) ^ j * x)‖)) ≤
            C * Real.exp (K * ψ) := by
  let Bf : ℕ → ℤ := fun j => match j with
    | 0 => 1393725594116 | 1 => 1429355882381 | 2 => 405191363039
    | 3 => 78718005587 | 4 => 11601332408 | 5 => 1375789536
    | 6 => 136417109 | 7 => 11618455 | 8 => 867069
    | 9 => 57543 | 10 => 3442 | 11 => 182 | 12 => 10 | _ => 0
  let Vf : ℤ → ℤ := fun r => match r.natAbs with
    | 0 => 100000000 | 1 => 77694908 | 2 => 85375098 | 3 => 71816458
    | 4 => 87502981 | 5 => 69221865 | 6 => 79125958 | 7 => 69859064
    | 8 => 88152200 | 9 => 68695722 | 10 => 76267148 | 11 => 65360910
    | _ => 0
  let b : Fin 13 → ℝ :=
    ![ (1393725594116 / 1000000000000 : ℝ),
       (1429355882381 / 1000000000000 : ℝ),
       (405191363039 / 1000000000000 : ℝ),
       (78718005587 / 1000000000000 : ℝ),
       (11601332408 / 1000000000000 : ℝ),
       (1375789536 / 1000000000000 : ℝ),
       (136417109 / 1000000000000 : ℝ),
       (11618455 / 1000000000000 : ℝ),
       (867069 / 1000000000000 : ℝ),
       (57543 / 1000000000000 : ℝ),
       (3442 / 1000000000000 : ℝ),
       (182 / 1000000000000 : ℝ),
       (10 / 1000000000000 : ℝ) ]
  let v : ℤ → ℝ := fun r => (Vf r : ℝ) / 100000000
  let ρ : ℝ := (343708409310233262984 : ℝ) / 200000000000000000000
  let δ : ℝ := 1 / 100000000
  let E₀ : ℝ := 3 / 4 + 1 / 1000000000
  have hρpos : 0 < ρ := by norm_num [ρ]
  have hb_nonneg : ∀ k : Fin 13, 0 ≤ b k := by
    intro k
    fin_cases k <;> simp [b] <;> norm_num
  have hv_nonneg : ∀ n ∈ Finset.Icc (-11 : ℤ) 11, 0 ≤ v n := by
    intro n hn
    dsimp only [v]
    have hVf0 : 0 ≤ Vf n := by
      dsimp only [Vf]
      split <;> norm_num
    positivity
  have hv_zero : v 0 = 1 := by
    dsimp only [v, Vf]
    norm_num
  have hstep : ∀ n ∈ Finset.Icc (-11 : ℤ) 11,
      (∑ k : Fin 13,
        if Even (n + (k : ℤ)) then
          b k / 2 * (v ((n + (k : ℤ)) / 2) + v ((n - (k : ℤ)) / 2))
        else 0) ≤ ρ * v n := by
    simpa [b, Vf, v, ρ] using concrete_step_le_x7r4
  have hphi : ∀ θ : ℝ, Real.exp ((6 / 5) * Real.cos θ) ≤
      ∑ k : Fin 13, b k * Real.cos ((((k : ℕ) : ℝ)) * θ) := by
    intro θ
    simpa [b] using phi_cos_ge_exp_x7r4 θ
  have htrans := transfer_bound_x7r4 b v ρ hb_nonneg hv_nonneg hv_zero hstep hphi hρpos.le
  have hlogρ : Real.log ρ ≤ 541476285 / 1000000000 := by
    have hρ_le_exp : ρ ≤ Real.exp (541476285 / 1000000000) := by
      have hsum_le : (∑ m ∈ Finset.range 11,
          (541476285 / 1000000000 : ℝ) ^ m / (m.factorial : ℝ)) ≤
          Real.exp (541476285 / 1000000000) :=
        Real.sum_le_exp_of_nonneg (by norm_num) 11
      have hρ_le_sum : ρ ≤ ∑ m ∈ Finset.range 11,
          (541476285 / 1000000000 : ℝ) ^ m / (m.factorial : ℝ) := by
        norm_num [ρ, Finset.sum_range_succ, Nat.factorial]
      exact hρ_le_sum.trans hsum_le
    exact (Real.log_le_iff_le_exp hρpos).2 hρ_le_exp
  have hE₀_gt : 3 / 4 + 1 / 10 ^ 10 < E₀ := by
    dsimp only [E₀]
    norm_num
  have hgap : Real.log ρ + δ - (6 / 5) * (PairLinnik.lam : ℝ) ≤
      -(E₀ * Real.log 2) := by
    have hlog2 : Real.log 2 ≤ (108304247 / 156250000 : ℝ) := by
      have h := Real.log_two_lt_d9
      norm_num at h
      exact h.le
    have hE0_nonneg : 0 ≤ E₀ := by dsimp only [E₀]; norm_num
    have hmul : E₀ * Real.log 2 ≤ E₀ * (108304247 / 156250000) :=
      mul_le_mul_of_nonneg_left hlog2 hE0_nonneg
    have hlam : (PairLinnik.lam : ℝ) = 8844473 / 10000000 := by
      norm_num [PairLinnik.lam]
    have hlin : (541476285 / 1000000000 : ℝ) ≤
        (6 / 5) * (8844473 / 10000000) - δ - E₀ * (108304247 / 156250000) := by
      dsimp only [E₀, δ]
      norm_num
    rw [hlam]
    linarith
  have hψ_nonneg : 0 ≤ Real.log ρ + δ := by
    have hlog_nonneg : 0 ≤ Real.log ρ := Real.log_nonneg (by norm_num [ρ])
    have hδnonneg : 0 ≤ δ := by dsimp only [δ]; norm_num
    linarith
  let C : ℝ := 10000 * (100000000 : ℝ) ^ 3 + 100
  refine ⟨6 / 5, by norm_num, Real.log ρ + δ, hψ_nonneg, E₀, hE₀_gt, ?_, ?_⟩
  · exact hgap
  · refine ⟨C, ?_⟩
    intro K
    let G : ℝ → ℂ := fun x =>
      ((6 / 5 : ℝ) : ℂ) * ∑ j ∈ Finset.range K, e ((2 : ℝ) ^ j * x)
    have htarget_eq : (∫ x in Icc (0 : ℝ) 1,
          Real.exp ((6 / 5) * ‖∑ j ∈ Finset.range K, e ((2 : ℝ) ^ j * x)‖)) =
        ∫ x in Icc (0 : ℝ) 1, Real.exp ‖G x‖ := by
      apply setIntegral_congr_fun measurableSet_Icc
      intro x hx
      congr 1
      dsimp only [G]
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 6 / 5)]
    have hGre : ∀ x : ℝ, (G x).re =
        (6 / 5) * (∑ j ∈ Finset.range K, Real.cos (2 * Real.pi * ((2 : ℝ) ^ j) * x)) := by
      intro x
      dsimp only [G]
      rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
      simp only [mul_zero, zero_mul, sub_zero]
      congr 1
      rw [Complex.re_sum]
      apply Finset.sum_congr rfl
      intro j hj
      rw [re_e_x7r4]
      congr 1
      ring
    have hS_eq : (∫ x in Icc (0 : ℝ) 1,
          Real.exp ((6 / 5) * (∑ j ∈ Finset.range K,
            Real.cos (2 * Real.pi * ((2 : ℝ) ^ j) * x)))) =
        ∫ x in Icc (0 : ℝ) 1, Real.exp ((G x).re) := by
      apply setIntegral_congr_fun measurableSet_Icc
      intro x hx
      dsimp only
      rw [hGre x]
    have hHsrc : (∫ x in Icc (0 : ℝ) 1, Real.exp ‖G x‖) ≤
        200 * (((K : ℝ) + 1) ^ 2) *
          (∫ x in Icc (0 : ℝ) 1, Real.exp ((G x).re)) + 4 := by
      simpa [G] using abs_moment_bound_x7r4 K
    have hcombo : (∫ x in Icc (0 : ℝ) 1,
          Real.exp ((6 / 5) * ‖∑ j ∈ Finset.range K, e ((2 : ℝ) ^ j * x)‖)) ≤
        200 * (((K : ℝ) + 1) ^ 2) * ρ ^ K + 4 := by
      rw [htarget_eq]
      calc (∫ x in Icc (0 : ℝ) 1, Real.exp ‖G x‖)
          ≤ 200 * (((K : ℝ) + 1) ^ 2) *
              (∫ x in Icc (0 : ℝ) 1, Real.exp ((G x).re)) + 4 := hHsrc
        _ = 200 * (((K : ℝ) + 1) ^ 2) *
              (∫ x in Icc (0 : ℝ) 1,
                Real.exp ((6 / 5) * (∑ j ∈ Finset.range K,
                  Real.cos (2 * Real.pi * ((2 : ℝ) ^ j) * x)))) + 4 := by
            rw [hS_eq]
        _ ≤ 200 * (((K : ℝ) + 1) ^ 2) * ρ ^ K + 4 := by
            have hm := mul_le_mul_of_nonneg_left (htrans K)
              (by positivity : 0 ≤ 200 * (((K : ℝ) + 1) ^ 2))
            linarith
    by_cases hK0 : K = 0
    · subst K
      have hleft : (∫ x in Icc (0 : ℝ) 1,
            Real.exp ((6 / 5) * ‖∑ j ∈ Finset.range 0, e ((2 : ℝ) ^ j * x)‖)) = 1 := by
        simp only [Finset.range_zero, Finset.sum_empty, norm_zero, mul_zero, Real.exp_zero]
        rw [setIntegral_const, Real.volume_real_Icc]
        norm_num
      rw [hleft]
      simp only [Nat.cast_zero, zero_mul, Real.exp_zero, mul_one]
      have hC : (1 : ℝ) ≤ C := by
        dsimp only [C]
        norm_num
      exact hC
    · have hKpos : 1 ≤ K := Nat.one_le_iff_ne_zero.mpr hK0
      have hK1 : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hKpos
      have hψ_exp : Real.exp ((K : ℝ) * (Real.log ρ + δ)) =
          ρ ^ K * Real.exp ((K : ℝ) * δ) := by
        rw [show (K : ℝ) * (Real.log ρ + δ) =
            (K : ℝ) * Real.log ρ + (K : ℝ) * δ by ring]
        rw [Real.exp_add]
        congr 1
        rw [Real.exp_nat_mul, Real.exp_log hρpos]
      have hpolyK : ((K : ℝ) + 1) ^ 2 ≤ 4 * (K : ℝ) ^ 3 := by
        have hK23 : (K : ℝ) ^ 2 ≤ (K : ℝ) ^ 3 := by
          have hnn : 0 ≤ (K : ℝ) - 1 := by linarith
          have hsq : 0 ≤ (K : ℝ) ^ 2 := sq_nonneg _
          have hmul := mul_nonneg hnn hsq
          nlinarith
        nlinarith [hK1, hK23, sq_nonneg ((K : ℝ) - 1)]
      have hδpos : 0 < δ := by dsimp only [δ]; norm_num
      have hExpLower : (K : ℝ) ^ 3 ≤ 6 / δ ^ 3 * Real.exp ((K : ℝ) * δ) := by
        have hkd_nonneg : 0 ≤ (K : ℝ) * δ := by positivity
        have hE3 := Real.pow_div_factorial_le_exp ((K : ℝ) * δ) hkd_nonneg 3
        have hfact3 : ((Nat.factorial 3 : ℕ) : ℝ) = 6 := by norm_num [Nat.factorial]
        have hE3' : (((K : ℝ) * δ) ^ 3) / 6 ≤ Real.exp ((K : ℝ) * δ) := by
          simpa [hfact3] using hE3
        have hL : (6 / δ ^ 3) * ((((K : ℝ) * δ) ^ 3) / 6) = (K : ℝ) ^ 3 := by
          field_simp [hδpos.ne']
        have hmul := mul_le_mul_of_nonneg_left hE3' (by positivity : 0 ≤ 6 / δ ^ 3)
        rw [hL] at hmul
        exact hmul
      have hRge : (1 : ℝ) ≤ ρ ^ K := by
        apply one_le_pow₀
        norm_num [ρ]
      have hExpge : (1 : ℝ) ≤ Real.exp ((K : ℝ) * δ) :=
        Real.one_le_exp (by positivity)
      have hρKpos : 0 ≤ ρ ^ K := pow_nonneg hρpos.le K
      have hterm1 : 200 * (((K : ℝ) + 1) ^ 2) * ρ ^ K ≤
          800 * (K : ℝ) ^ 3 * ρ ^ K := by
        have := mul_le_mul_of_nonneg_left hpolyK (by norm_num : (0 : ℝ) ≤ 200)
        have := mul_le_mul_of_nonneg_right this hρKpos
        nlinarith
      have hterm1' : 800 * (K : ℝ) ^ 3 * ρ ^ K ≤
          (4800 / δ ^ 3) * Real.exp ((K : ℝ) * δ) * ρ ^ K := by
        have hm := mul_le_mul_of_nonneg_left hExpLower (by norm_num : (0 : ℝ) ≤ 800)
        have hm2 := mul_le_mul_of_nonneg_right hm hρKpos
        convert hm2 using 1
        ring
      have hterm2 : 4 ≤ 4 * (Real.exp ((K : ℝ) * δ) * ρ ^ K) := by
        have h1 : (1 : ℝ) ≤ Real.exp ((K : ℝ) * δ) * ρ ^ K := by
          have hmul := mul_le_mul hExpge hRge (by norm_num : (0 : ℝ) ≤ 1)
            (le_trans (by norm_num : (0 : ℝ) ≤ 1) hExpge)
          simpa using hmul
        linarith
      have hCle : 4800 / δ ^ 3 + 4 ≤ C := by
        dsimp only [C, δ]
        norm_num
      have hbig : 200 * (((K : ℝ) + 1) ^ 2) * ρ ^ K + 4 ≤
          C * (ρ ^ K * Real.exp ((K : ℝ) * δ)) := by
        calc 200 * (((K : ℝ) + 1) ^ 2) * ρ ^ K + 4
            ≤ 800 * (K : ℝ) ^ 3 * ρ ^ K + 4 := by linarith [hterm1]
          _ ≤ (4800 / δ ^ 3) * Real.exp ((K : ℝ) * δ) * ρ ^ K + 4 := by
              linarith [hterm1']
          _ ≤ (4800 / δ ^ 3) * Real.exp ((K : ℝ) * δ) * ρ ^ K +
                4 * (Real.exp ((K : ℝ) * δ) * ρ ^ K) :=
              add_le_add_right hterm2 _
          _ = (4800 / δ ^ 3 + 4) * (ρ ^ K * Real.exp ((K : ℝ) * δ)) := by ring
          _ ≤ C * (ρ ^ K * Real.exp ((K : ℝ) * δ)) := by
              apply mul_le_mul_of_nonneg_right hCle
              positivity
      calc (∫ x in Icc (0 : ℝ) 1,
            Real.exp ((6 / 5) * ‖∑ j ∈ Finset.range K, e ((2 : ℝ) ^ j * x)‖))
          ≤ 200 * (((K : ℝ) + 1) ^ 2) * ρ ^ K + 4 := hcombo
        _ ≤ C * (ρ ^ K * Real.exp ((K : ℝ) * δ)) := hbig
        _ = C * Real.exp ((K : ℝ) * (Real.log ρ + δ)) := by rw [hψ_exp]

/-- Pintz and Ruzsa section 4, display 4.5, the periodic change of
variable x to 16 x that moves the Hu sum over 4 to K to the normalized sum
over j below K minus 3. Hu P0101 page 192 definition of G. -/
theorem shifted_moment_eq (t : ℝ) (K : ℕ) (hK : 4 ≤ K) :
    (∫ x in Icc (0 : ℝ) 1,
      Real.exp (t * ‖∑ ν ∈ Icc 4 K, e ((2 : ℝ) ^ ν * x)‖)) =
    ∫ x in Icc (0 : ℝ) 1,
      Real.exp (t * ‖∑ j ∈ range (K - 3), e ((2 : ℝ) ^ j * x)‖) := by
  set F : ℝ → ℝ := fun y => Real.exp (t * ‖∑ j ∈ range (K - 3), e ((2 : ℝ) ^ j * y)‖)
    with hFdef
  have hpt (x : ℝ) : Real.exp (t * ‖∑ ν ∈ Icc 4 K, e ((2 : ℝ) ^ ν * x)‖) = F (16 * x) := by
    have hI : Finset.Icc 4 K = Finset.Ico 4 (K + 1) := rfl
    rw [hFdef, hI, Finset.sum_Ico_eq_sum_range, show K + 1 - 4 = K - 3 by omega]
    congr 3
    apply Finset.sum_congr rfl
    intro j _
    congr 1
    rw [pow_add]; norm_num; ring
  have hcF : Continuous F := by rw [hFdef]; unfold e; fun_prop
  have hper : Function.Periodic F 1 := by
    intro y
    rw [hFdef]
    dsimp only
    congr 3
    apply Finset.sum_congr rfl
    intro j _
    rw [mul_add, mul_one, e_add]
    have he : e ((2 : ℝ) ^ j) = 1 := by
      unfold e
      have harg : 2 * Real.pi * Complex.I * (((2 : ℝ) ^ j : ℝ) : ℂ) =
          (((2 : ℤ) ^ j : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by push_cast; ring
      rw [harg]
      exact Complex.exp_int_mul_two_pi_mul_I ((2 : ℤ) ^ j)
    rw [he, mul_one]
  simp_rw [hpt]
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1),
    integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1),
    intervalIntegral.integral_comp_mul_left F (by norm_num : (16 : ℝ) ≠ 0)]
  have h16 := hper.intervalIntegral_add_zsmul_eq 16 0
    (fun a b => hcF.intervalIntegrable a b)
  simp only [zero_add, zsmul_eq_mul, Int.cast_ofNat, mul_one] at h16
  change _ = ∫ x in (0 : ℝ)..1, F x
  rw [mul_zero, mul_one, h16, smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ (by norm_num : (16 : ℝ) ≠ 0),
    one_mul]

/-- Pintz and Ruzsa section 3, large deviations from exponential moments.
The exponential Markov inequality on the unit interval. -/
theorem exp_markov_unit (g : ℝ → ℝ) (hg : Continuous g) (t a : ℝ) (ht : 0 ≤ t) :
    volume.real (Icc (0 : ℝ) 1 ∩ {x | a ≤ g x}) ≤
      Real.exp (-(t * a)) * ∫ x in Icc (0 : ℝ) 1, Real.exp (t * g x) := by
  set μ : Measure ℝ := volume.restrict (Icc (0 : ℝ) 1)
  have hint : Integrable (fun x => Real.exp (t * g x)) μ :=
    (by fun_prop : Continuous fun x => Real.exp (t * g x)).continuousOn.integrableOn_compact
      isCompact_Icc
  have hm := mul_meas_ge_le_integral_of_nonneg
    (Filter.Eventually.of_forall (fun x => (Real.exp_pos (t * g x)).le)) hint
    (Real.exp (t * a))
  have hsub : {x | a ≤ g x} ⊆ {x | Real.exp (t * a) ≤ Real.exp (t * g x)} := by
    intro x hx
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hx ht)
  have hmeas : MeasurableSet {x | a ≤ g x} := measurableSet_le measurable_const hg.measurable
  have hvol : volume.real (Icc (0 : ℝ) 1 ∩ {x | a ≤ g x}) ≤
      μ.real {x | Real.exp (t * a) ≤ Real.exp (t * g x)} := by
    have h1 : volume.real (Icc (0 : ℝ) 1 ∩ {x | a ≤ g x}) = μ.real {x | a ≤ g x} := by
      simp only [μ, measureReal_def, Measure.restrict_apply hmeas, Set.inter_comm]
    rw [h1]
    exact measureReal_mono hsub (measure_ne_top _ _)
  have hpos := Real.exp_pos (t * a)
  rw [Real.exp_neg]
  calc
    _ ≤ μ.real {x | Real.exp (t * a) ≤ Real.exp (t * g x)} := hvol
    _ = (Real.exp (t * a))⁻¹ * (Real.exp (t * a) *
        μ.real {x | Real.exp (t * a) ≤ Real.exp (t * g x)}) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left hm (by positivity)

/-- Hu page 194. Two to the power L is n divided by log n. -/
theorem exp_L_mul_log_two (n : ℕ) (hn : 3 ≤ n) :
    Real.exp (L n * Real.log 2) = (n : ℝ) / Real.log n := by
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hlogpos : 0 < Real.log n := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  unfold L Decomp115.logScale
  rw [div_mul_cancel₀ _ h2.ne', Real.exp_log (div_pos hnpos hlogpos)]

/-- Hu page 194 Lemma 2.3. CONDITIONAL ON the Platt and Trudgian moment
certificate and the periodic shift; the exponential Markov step is proved. -/
theorem platt_trudgian_unshifted_bound_of_leaves :
    ∃ E : ℝ, 3 / 4 + 1 / 10 ^ 10 < E ∧ ∃ K : ℝ, 0 ≤ K ∧
      ∃ N₀ : ℕ, ∀ n₁ : ℕ, N₀ ≤ n₁ →
        volume.real (exceptionalSlice n₁ 0) ≤ K * (n₁ : ℝ) ^ (-E) := by
  obtain ⟨t, ht, ψ, hψ, E₀, hE₀, hgap, C, hC⟩ := platt_trudgian_moment_certificate
  have hC0 : 1 ≤ C := by
    have h := hC 0
    simp only [range_zero, sum_empty, norm_zero, mul_zero, Real.exp_zero,
      setIntegral_const, smul_eq_mul, mul_one, CharP.cast_eq_zero, zero_mul] at h
    simpa [Real.volume_real_Icc] using h
  set E : ℝ := (E₀ + (3 / 4 + 1 / 10 ^ 10)) / 2 with hEdef
  have hE : 3 / 4 + 1 / 10 ^ 10 < E := by rw [hEdef]; linarith
  set δ : ℝ := (E₀ - (3 / 4 + 1 / 10 ^ 10)) / 2 with hδdef
  have hδ : 0 < δ := by rw [hδdef]; linarith
  have hEδ : E = E₀ - δ := by rw [hEdef, hδdef]; ring
  have hz : Tendsto (fun x : ℝ => Real.log x ^ E₀ / x ^ δ) atTop (𝓝 0) :=
    (isLittleO_log_rpow_rpow_atTop E₀ hδ).tendsto_div_nhds_zero
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp
    ((hz.comp tendsto_natCast_atTop_atTop).eventually
      (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1)))
  obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp (tendsto_L_atTop.eventually_ge_atTop 4)
  refine ⟨E, hE, C, by linarith, max 3 (max N₁ N₂), ?_⟩
  intro n hn
  have hn3 : 3 ≤ n := (le_max_left _ _).trans hn
  have hL4 : 4 ≤ L n := hN₂ n (((le_max_right _ _).trans (le_max_right _ _)).trans hn)
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hlogpos : 0 < Real.log n := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
  set K : ℕ := ⌊L n⌋₊ with hKdef
  have hK4 : 4 ≤ K := by
    rw [hKdef]; exact (Nat.le_floor_iff (by linarith)).2 (by exact_mod_cast hL4)
  have hKL : ((K - 3 : ℕ) : ℝ) ≤ L n :=
    (Nat.cast_le.mpr (Nat.sub_le K 3)).trans (Nat.floor_le (by linarith))
  have hcont : Continuous fun x => ‖G n x‖ := by unfold G e; fun_prop
  have hmk := exp_markov_unit (fun x => ‖G n x‖) hcont t
    ((PairLinnik.lam : ℝ) * L n) ht
  have hslice : exceptionalSlice n 0 =
      Icc (0 : ℝ) 1 ∩ {x | (PairLinnik.lam : ℝ) * L n ≤ ‖G n x‖} := by
    ext x; simp [exceptionalSlice]
  have hmom : (∫ x in Icc (0 : ℝ) 1, Real.exp (t * ‖G n x‖)) ≤
      C * Real.exp (((K - 3 : ℕ) : ℝ) * ψ) := by
    have h := shifted_moment_eq t K hK4
    unfold G
    rw [← hKdef, h]
    exact hC (K - 3)
  have hstep : volume.real (exceptionalSlice n 0) ≤
      C * Real.exp (-(E₀ * Real.log 2) * L n) := by
    rw [hslice]
    calc
      _ ≤ Real.exp (-(t * ((PairLinnik.lam : ℝ) * L n))) *
          ∫ x in Icc (0 : ℝ) 1, Real.exp (t * ‖G n x‖) := hmk
      _ ≤ Real.exp (-(t * ((PairLinnik.lam : ℝ) * L n))) *
          (C * Real.exp (((K - 3 : ℕ) : ℝ) * ψ)) :=
        mul_le_mul_of_nonneg_left hmom (Real.exp_pos _).le
      _ = C * Real.exp (((K - 3 : ℕ) : ℝ) * ψ - t * ((PairLinnik.lam : ℝ) * L n)) := by
        rw [Real.exp_sub, Real.exp_neg]; ring
      _ ≤ C * Real.exp (L n * ψ - t * ((PairLinnik.lam : ℝ) * L n)) := by
        gcongr
      _ = C * Real.exp ((ψ - t * (PairLinnik.lam : ℝ)) * L n) := by ring_nf
      _ ≤ C * Real.exp (-(E₀ * Real.log 2) * L n) := by
        gcongr
  have hpow : Real.exp (-(E₀ * Real.log 2) * L n) =
      ((n : ℝ) / Real.log n) ^ (-E₀) := by
    rw [show -(E₀ * Real.log 2) * L n = (L n * Real.log 2) * (-E₀) by ring,
      Real.exp_mul, exp_L_mul_log_two n hn3]
  have hlogb : Real.log n ^ E₀ ≤ (n : ℝ) ^ δ := by
    have h := (hN₁ n (((le_max_left _ _).trans (le_max_right _ _)).trans hn)).le
    exact (div_le_one (Real.rpow_pos_of_pos hnpos δ)).1 h
  have hsplit : ((n : ℝ) / Real.log n) ^ (-E₀) =
      Real.log n ^ E₀ * (n : ℝ) ^ (-E₀) := by
    rw [Real.div_rpow hnpos.le hlogpos.le, Real.rpow_neg hlogpos.le, div_eq_mul_inv, inv_inv,
      mul_comm]
  calc
    _ ≤ C * Real.exp (-(E₀ * Real.log 2) * L n) := hstep
    _ = C * (Real.log n ^ E₀ * (n : ℝ) ^ (-E₀)) := by rw [hpow, hsplit]
    _ ≤ C * ((n : ℝ) ^ δ * (n : ℝ) ^ (-E₀)) := by gcongr
    _ = C * (n : ℝ) ^ (-E) := by
      rw [← Real.rpow_add hnpos, hEδ]; congr 2; ring

end LeanLab.Hathi2021.Decomp577eLeavesPT
