import LeanLab.ExceptionalSet.CompletedSubblock745
import LeanLab.ExceptionalSet.Feed1122_high_j0_off_lattice_block_small
import LeanLab.Song2020.Repair591FourierMajorant

/-!
Burst burst-20261122, session S133, wave 13, proving the HARD leaves. Split of `leaf_feed1122_high_j0_full_block_small` and `leaf_feed1122_high_j0_twisted_block_small` of `Feed1122_high_j0_off_lattice_block_small.lean`.

Source: P0082, J. Brüdern and A. Perelli, Goldbach numbers in sparse sequences, Ann. Inst.
Fourier 48 (1998), section 7 page 370, the proof of Lemma 9, displays 40 and 41, and
Theorem 2 on page 354 with its proof from Karacuba's Lemma 10 on page 370.

Every split theorem below has the statement of its parent verbatim, checked by `type_of%`, and
its proof uses only these new leaves:
* `leaf_parity_detector_S133w3`, MEDIUM: display 40 in majorant form, a statement about one real
  variable. The indicator of `[x]` even has a trigonometric approximant of period `2` and degree
  `H` with bounded coefficients, whose error is majorized by a real trigonometric polynomial of
  period `1` with mean at most `C/H`. Selberg's polynomials give it with `C = 2`, Vaaler, Bull.
  Amer. Math. Soc. 12 (1985), Theorem 6; Montgomery, Ten Lectures, chapter 1.
* `leaf_theorem2_subblock_S133w3`, HARD, cited: Theorem 2 of page 354 for the plain sum over any
  sub-interval of `(N/2, N]`, with no `δ`, `κ` or `ℰ` in it. The library form `U1539.Theorem2`
  covers only `[N, 2N]`, and `U1539.Lemma10` only `(N, 2N]`.
Everything else is proved here: the expansion of the parity condition, the truncation at
`H = ⌈ℰ⌉`, the coverage of the integer frequencies `1 ≤ k ≤ H` and of the shifts by Theorem 2,
and the absorption of every constant into `ℰ^(-5/6)` or `ℰ^(-2)`. A leaf not used by a split
of this file is still stated once, so that every branch of this wave carries the same two
leaves under its own suffix.

AI wrote the Lean code. Binary Goldbach is open.
-/

namespace LeanLab.ExceptionalSet.Decomp553b

open Real Finset
open LeanLab.ExceptionalSet.U1539 (nu calE majorArcs eC)
open LeanLab.ExceptionalSet.BrudernPerelli1998 (F)
open LeanLab.ExceptionalSet.UpJ200.Decomp539a
open LeanLab.ExceptionalSet.Decomp553a

/-! ### elementary facts about `e(x) = exp(2πix)` -/

private theorem eC_songD (x : ℝ) : eC x = LeanLab.Song2020.State1562.eC x := rfl

private theorem norm_eC_D (x : ℝ) : ‖eC x‖ = 1 := by
  simp only [LeanLab.ExceptionalSet.U1539.eC]
  rw [show (2 * (π : ℂ) * Complex.I * (x : ℂ)) = ((2 * π * x : ℝ) : ℂ) * Complex.I by
    push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

private theorem eC_add_D (a b : ℝ) : eC (a + b) = eC a * eC b := by
  simp only [LeanLab.ExceptionalSet.U1539.eC]
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

private theorem eC_zero_D : eC 0 = 1 := by
  simp only [LeanLab.ExceptionalSet.U1539.eC]
  simp

private theorem eC_int_D (n : ℤ) : eC (n : ℝ) = 1 := by
  simp only [LeanLab.ExceptionalSet.U1539.eC]
  rw [show (2 * (π : ℂ) * Complex.I * ((n : ℝ) : ℂ)) = (n : ℂ) * (2 * π * Complex.I) by
    push_cast; ring]
  exact Complex.exp_int_mul_two_pi_mul_I n

private theorem eC_neg_half_D : eC (-(1 / 2)) = -1 := by
  simp only [LeanLab.ExceptionalSet.U1539.eC]
  rw [show (2 * (π : ℂ) * Complex.I * ((-(1 / 2) : ℝ) : ℂ)) = -(π * Complex.I) by
    push_cast; ring]
  rw [Complex.exp_neg, Complex.exp_pi_mul_I]
  norm_num

private theorem conj_eC_D (a : ℝ) : (starRingEnd ℂ) (eC a) = eC (-a) := by
  simp only [LeanLab.ExceptionalSet.U1539.eC]
  rw [← Complex.exp_conj]
  congr 1
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, map_ofNat]
  push_cast
  ring

private theorem conj_conj_D (w : ℂ) : (starRingEnd ℂ) ((starRingEnd ℂ) w) = w := by
  simpa using star_star w

private theorem eC_neg_half_int_D (m : ℤ) : eC (-((m : ℝ) / 2)) = if Even m then 1 else -1 := by
  rcases Int.even_or_odd m with ⟨j, hj⟩ | ⟨j, hj⟩
  · rw [if_pos ⟨j, hj⟩]
    subst hj
    have h : -(((((j : ℤ) + (j : ℤ)) : ℤ) : ℝ) / 2) = ((-j : ℤ) : ℝ) := by push_cast; ring
    rw [h, eC_int_D]
  · rw [if_neg]
    swap
    · rintro ⟨k, hk⟩; omega
    subst hj
    have h : -((((2 * j + 1 : ℤ)) : ℝ) / 2) = (-(j : ℝ)) + (-(1 / 2)) := by
      push_cast; ring
    have h2 : (-(j : ℝ)) = ((-j : ℤ) : ℝ) := by push_cast; ring
    rw [h, eC_add_D, eC_neg_half_D, h2, eC_int_D]
    ring

/-! ### the indicator identity and Finset bookkeeping -/

private theorem ind_even_D (x : ℝ) :
    (if Even ⌊x⌋ then (1 : ℝ) else 0) = 1 / 2 + Int.fract (x / 2 - 1 / 2) - Int.fract (x / 2) := by
  have h0 : (⌊x⌋ : ℝ) ≤ x := Int.floor_le x
  have h1 : x < (⌊x⌋ : ℝ) + 1 := Int.lt_floor_add_one x
  rcases Int.even_or_odd ⌊x⌋ with ⟨q, hq⟩ | ⟨q, hq⟩
  · have hq' : (⌊x⌋ : ℝ) = 2 * q := by rw [hq]; push_cast; ring
    rw [if_pos ⟨q, hq⟩]
    have f1 : Int.fract (x / 2) = (x - ⌊x⌋) / 2 := by
      rw [Int.fract_eq_iff]; refine ⟨by linarith, by linarith, q, by rw [hq']; ring⟩
    have f2 : Int.fract (x / 2 - 1 / 2) = (x - ⌊x⌋ + 1) / 2 := by
      rw [Int.fract_eq_iff]; refine ⟨by linarith, by linarith, q - 1, by push_cast; rw [hq']; ring⟩
    rw [f1, f2]; ring
  · have hq' : (⌊x⌋ : ℝ) = 2 * q + 1 := by rw [hq]; push_cast; ring
    rw [if_neg (by rw [Int.not_even_iff_odd]; exact ⟨q, hq⟩)]
    have f1 : Int.fract (x / 2) = (x - ⌊x⌋ + 1) / 2 := by
      rw [Int.fract_eq_iff]; refine ⟨by linarith, by linarith, q, by rw [hq']; ring⟩
    have f2 : Int.fract (x / 2 - 1 / 2) = (x - ⌊x⌋) / 2 := by
      rw [Int.fract_eq_iff]; refine ⟨by linarith, by linarith, q, by rw [hq']; ring⟩
    rw [f1, f2]; ring

/-- Summing over a symmetric interval, split into `0` and the positive half. -/
private theorem sum_Icc_symm_D (n : ℕ) (g : ℤ → ℂ) :
    ∑ j ∈ Finset.Icc (-(n : ℤ)) (n : ℤ), g j
      = g 0 + ∑ k ∈ Finset.Icc (1 : ℕ) n, (g (k : ℤ) + g (-(k : ℤ))) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 : Finset.Icc (-((n : ℤ) + 1)) ((n : ℤ) + 1)
        = insert ((n : ℤ) + 1) (insert (-((n : ℤ) + 1)) (Finset.Icc (-(n : ℤ)) (n : ℤ))) := by
      ext x; simp only [Finset.mem_insert, Finset.mem_Icc]; omega
    have h2 : ((n : ℤ) + 1) ∉ insert (-((n : ℤ) + 1)) (Finset.Icc (-(n : ℤ)) (n : ℤ)) := by
      simp only [Finset.mem_insert, Finset.mem_Icc]; omega
    have h3 : (-((n : ℤ) + 1)) ∉ Finset.Icc (-(n : ℤ)) (n : ℤ) := by
      simp only [Finset.mem_Icc]; omega
    have h4 : Finset.Icc (1 : ℕ) (n + 1) = insert (n + 1) (Finset.Icc (1 : ℕ) n) := by
      ext k; simp only [Finset.mem_insert, Finset.mem_Icc]; omega
    have h5 : (n + 1) ∉ Finset.Icc (1 : ℕ) n := by simp only [Finset.mem_Icc]; omega
    push_cast
    rw [h1, Finset.sum_insert h2, Finset.sum_insert h3, ih, h4, Finset.sum_insert h5]
    push_cast
    ring

/-- The even elements of `[-H,H]` are the doubles of `[-⌊H/2⌋,⌊H/2⌋]`. -/
private theorem even_image_D (H : ℕ) :
    (Finset.Icc (-(H : ℤ)) (H : ℤ)).filter Even
      = (Finset.Icc (-((H / 2 : ℕ) : ℤ)) ((H / 2 : ℕ) : ℤ)).image (fun j : ℤ => 2 * j) := by
  ext m
  simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image]
  constructor
  · rintro ⟨⟨h1, h2⟩, ⟨j, hj⟩⟩
    refine ⟨j, ⟨by omega, by omega⟩, by omega⟩
  · rintro ⟨j, ⟨h1, h2⟩, rfl⟩
    exact ⟨⟨by omega, by omega⟩, ⟨j, by ring⟩⟩

/-- The positive integers with `2 k ≤ H` are the integers up to `⌊H/2⌋`. -/
private theorem filter_two_mul_D (H : ℕ) :
    (Finset.Icc (1 : ℕ) H).filter (fun k => 2 * k ≤ H) = Finset.Icc 1 (H / 2) := by
  ext k
  simp only [Finset.mem_filter, Finset.mem_Icc]
  omega

/-- Negation permutes the nonzero integers of `[-H,H]`. -/
private theorem sum_neg_D (H : ℕ) (g : ℤ → ℂ) :
    ∑ h ∈ (Finset.Icc (-(H : ℤ)) (H : ℤ)).filter (fun h => h ≠ 0), g (-h)
      = ∑ h ∈ (Finset.Icc (-(H : ℤ)) (H : ℤ)).filter (fun h => h ≠ 0), g h := by
  have himg : (Finset.Icc (-(H : ℤ)) (H : ℤ)).filter (fun h => h ≠ 0)
      = ((Finset.Icc (-(H : ℤ)) (H : ℤ)).filter (fun h => h ≠ 0)).image (fun h => -h) := by
    ext m
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_Icc]
    constructor
    · intro h; exact ⟨-m, ⟨by omega, by omega⟩, by ring⟩
    · rintro ⟨h, ⟨h1, h2⟩, rfl⟩; omega
  conv_lhs => rw [himg]
  rw [Finset.sum_image (fun a _ b _ hab => by omega)]
  exact Finset.sum_congr rfl (fun h _ => by simp)

/-! ### the frequency pairing -/

/-- Pairing the two shifted Fejér-type majorants: only even frequencies survive, and a real part
of a sum of conjugate pairs is twice the real part of the positive half. -/
private theorem pair_re_D (H : ℕ) (B : ℤ → ℂ) (y : ℝ) :
    (∑ m ∈ Finset.Icc (-(H : ℤ)) (H : ℤ), B m * eC ((m : ℝ) * (y / 2 - 1 / 2))).re
      + (∑ m ∈ Finset.Icc (-(H : ℤ)) (H : ℤ), B m * eC ((m : ℝ) * (y / 2))).re
    = 2 * (B 0).re + (∑ k ∈ Finset.Icc (1 : ℕ) H,
        (if 2 * k ≤ H then
          ((2 : ℂ) * B (2 * (k : ℤ)) + (2 : ℂ) * (starRingEnd ℂ) (B (-(2 * (k : ℤ)))))
        else 0) * eC ((k : ℝ) * y)).re := by
  set S : Finset ℤ := Finset.Icc (-(H : ℤ)) (H : ℤ) with hS
  set J : Finset ℤ := S.filter Even with hJ
  set G : ℤ → ℂ := fun j => (2 : ℂ) * (B (2 * j) * eC ((j : ℝ) * y)) with hG
  -- step 1: combine the two sums into one and factor
  have hcomb : (∑ m ∈ S, B m * eC ((m : ℝ) * (y / 2 - 1 / 2))).re
      + (∑ m ∈ S, B m * eC ((m : ℝ) * (y / 2))).re
      = ((∑ m ∈ S, (B m * eC ((m : ℝ) * (y / 2)) * (eC (-((m : ℝ) / 2)) + 1)))).re := by
    rw [← Complex.add_re, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl (fun m _ => ?_)
    have e1 : eC ((m : ℝ) * (y / 2 - 1 / 2)) = eC ((m : ℝ) * (y / 2)) * eC (-((m : ℝ) / 2)) := by
      rw [show (m : ℝ) * (y / 2 - 1 / 2) = ((m : ℝ) * (y / 2)) + (-((m : ℝ) / 2)) by ring,
        eC_add_D]
    rw [e1]; ring
  -- step 2: only the even `m` survive
  have hzero : ∀ m ∈ S, m ∉ J → B m * eC ((m : ℝ) * (y / 2)) * (eC (-((m : ℝ) / 2)) + 1) = 0 := by
    intro m hmS hmJ
    have hodd : ¬ Even m := fun he => hmJ (by rw [hJ]; exact Finset.mem_filter.mpr ⟨hmS, he⟩)
    rw [eC_neg_half_int_D m, if_neg hodd]
    ring
  have heven : ((∑ m ∈ S, (B m * eC ((m : ℝ) * (y / 2)) * (eC (-((m : ℝ) / 2)) + 1)))).re
      = ((∑ m ∈ J, ((2 : ℂ) * (B m * eC ((m : ℝ) * (y / 2)))))).re := by
    congr 1
    refine Eq.trans (Finset.sum_subset (Finset.filter_subset _ _) hzero).symm ?_
    refine Finset.sum_congr rfl (fun m hmJ => ?_)
    have he : Even m := (Finset.mem_filter.mp hmJ).2
    rw [eC_neg_half_int_D m, if_pos he]
    ring
  -- step 3: `J` is the double of `[-⌊H/2⌋,⌊H/2⌋]`
  have hJ2 : J = (Finset.Icc (-((H / 2 : ℕ) : ℤ)) ((H / 2 : ℕ) : ℤ)).image (fun j : ℤ => 2 * j) := by
    rw [hJ, hS]; exact even_image_D H
  have hstep3 : (∑ m ∈ J, ((2 : ℂ) * (B m * eC ((m : ℝ) * (y / 2)))))
      = ∑ j ∈ Finset.Icc (-((H / 2 : ℕ) : ℤ)) ((H / 2 : ℕ) : ℤ), G j := by
    rw [hJ2, Finset.sum_image (fun a _ b _ hab => by omega)]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    simp only [hG]
    congr 3
    push_cast
    ring
  -- step 4: split the symmetric interval
  have hstep4 : (∑ j ∈ Finset.Icc (-((H / 2 : ℕ) : ℤ)) ((H / 2 : ℕ) : ℤ), G j)
      = G 0 + ∑ k ∈ Finset.Icc (1 : ℕ) (H / 2), (G (k : ℤ) + G (-(k : ℤ))) :=
    sum_Icc_symm_D (H / 2) G
  -- step 5: the positive half, real parts, and the conjugate pairing
  have hG0 : G 0 = (2 : ℂ) * B 0 := by
    simp only [hG]; push_cast; rw [zero_mul, eC_zero_D, mul_one]
  have hcore : (∑ k ∈ Finset.Icc (1 : ℕ) (H / 2), (G (k : ℤ) + G (-(k : ℤ)))).re
      = (∑ k ∈ Finset.Icc (1 : ℕ) H,
        (if 2 * k ≤ H then
          ((2 : ℂ) * B (2 * (k : ℤ)) + (2 : ℂ) * (starRingEnd ℂ) (B (-(2 * (k : ℤ)))))
        else 0) * eC ((k : ℝ) * y)).re := by
    rw [Complex.re_sum]
    have hR : (∑ i ∈ Finset.Icc (1 : ℕ) H,
        (((if 2 * i ≤ H then
          ((2 : ℂ) * B (2 * (i : ℤ)) + (2 : ℂ) * (starRingEnd ℂ) (B (-(2 * (i : ℤ)))))
        else 0)) * eC ((i : ℝ) * y)).re)
        = ∑ i ∈ Finset.Icc (1 : ℕ) (H / 2),
          ((((2 : ℂ) * B (2 * (i : ℤ)) + (2 : ℂ) * (starRingEnd ℂ) (B (-(2 * (i : ℤ)))))
            * eC ((i : ℝ) * y)).re) := by
      have hz : ∀ i ∈ Finset.Icc (1 : ℕ) H, i ∉ (Finset.Icc (1 : ℕ) H).filter (fun k => 2 * k ≤ H) →
          (((if 2 * i ≤ H then
            ((2 : ℂ) * B (2 * (i : ℤ)) + (2 : ℂ) * (starRingEnd ℂ) (B (-(2 * (i : ℤ)))))
          else 0)) * eC ((i : ℝ) * y)).re = 0 := by
        intro i hi hni
        have hp : ¬ (2 * i ≤ H) := fun hp => hni (Finset.mem_filter.mpr ⟨hi, hp⟩)
        rw [if_neg hp]; simp
      rw [(Finset.sum_subset (Finset.filter_subset _ _) hz).symm, filter_two_mul_D H]
      refine Finset.sum_congr rfl (fun k hk => ?_)
      have hk2 : 2 * k ≤ H := by
        have := (Finset.mem_Icc.mp hk).2
        omega
      rw [if_pos hk2]
    conv_rhs => rw [Complex.re_sum]
    rw [hR]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    have hGk : G ((k : ℤ)) = (2 : ℂ) * (B (2 * (k : ℤ)) * eC ((k : ℝ) * y)) := by
      simp only [hG]
      congr 2
    have hGk' : G (-((k : ℤ))) = (2 : ℂ) * (B (-(2 * (k : ℤ)))
        * (starRingEnd ℂ) (eC ((k : ℝ) * y))) := by
      have hstep : eC ((((-(k : ℤ) : ℤ)) : ℝ) * y) = (starRingEnd ℂ) (eC ((k : ℝ) * y)) := by
        rw [Int.cast_neg, neg_mul, (conj_eC_D _).symm]
        first
          | rfl
          | congr 2
      simp only [hG, hstep, show (2 * (-((k : ℤ))) : ℤ) = -(2 * ((k : ℤ))) by ring]
    rw [hGk, hGk']
    have step : (((2 : ℂ) * (B (2 * (k : ℤ)) * eC ((k : ℝ) * y))
          + (2 : ℂ) * (B (-(2 * (k : ℤ))) * (starRingEnd ℂ) (eC ((k : ℝ) * y))))).re
        = (((2 : ℂ) * B (2 * (k : ℤ)) + (2 : ℂ) * (starRingEnd ℂ) (B (-(2 * (k : ℤ)))))
            * eC ((k : ℝ) * y)).re := by
      rw [Complex.add_re]
      have hc : ((2 : ℂ) * (B (-(2 * (k : ℤ))) * (starRingEnd ℂ) (eC ((k : ℝ) * y)))).re
          = (((2 : ℂ) * (starRingEnd ℂ) (B (-(2 * (k : ℤ)))) * eC ((k : ℝ) * y))).re := by
        rw [← Complex.conj_re ((2 : ℂ) * (B (-(2 * (k : ℤ))) * (starRingEnd ℂ) (eC ((k : ℝ) * y))))]
        rw [map_mul, map_mul, Complex.conj_ofNat, conj_conj_D]
        refine congrArg Complex.re ?_
        ring
      rw [hc, ← Complex.add_re]
      refine congrArg Complex.re ?_
      ring
    exact step
  have hstep5 : (G 0 + ∑ k ∈ Finset.Icc (1 : ℕ) (H / 2), (G (k : ℤ) + G (-(k : ℤ)))).re
      = 2 * (B 0).re + (∑ k ∈ Finset.Icc (1 : ℕ) H,
        (if 2 * k ≤ H then
          ((2 : ℂ) * B (2 * (k : ℤ)) + (2 : ℂ) * (starRingEnd ℂ) (B (-(2 * (k : ℤ)))))
        else 0) * eC ((k : ℝ) * y)).re := by
    rw [Complex.add_re, hcore, hG0]
    simp [Complex.mul_re]
  rw [hcomb, heven, hstep3, hstep4, hstep5]

/-! ### the parity detector, P0082 page 370 display 40 -/

private theorem leafD_proof :
    ∃ C : ℝ, 0 < C ∧ ∀ H : ℕ, 1 ≤ H →
      ∃ (a : ℤ → ℂ) (q₀ : ℝ) (b : ℕ → ℂ),
        (∀ h, ‖a h‖ ≤ C) ∧ 0 ≤ q₀ ∧ q₀ ≤ C / H ∧ (∀ k, ‖b k‖ ≤ C) ∧
        ∀ x : ℝ,
          ‖(if Even ⌊x⌋ then (1 : ℂ) else 0) -
              ∑ h ∈ Finset.Icc (-(H : ℤ)) H, a h * eC (-((h : ℝ) / 2) * x)‖ ≤
            q₀ + (∑ k ∈ Finset.Icc (1 : ℕ) H, b k * eC ((k : ℝ) * x)).re := by
  obtain ⟨C₀, hC₀, A, B, hAB⟩ :=
    LeanLab.Song2020.Repair591FourierMajorant.song_lemma1_majorant591
  refine ⟨1 + 4 * C₀, by linarith, fun H hH => ?_⟩
  obtain ⟨hAb, hBb, hmain⟩ := hAB H hH
  have hH1 : (1 : ℝ) ≤ (H : ℝ) := by exact_mod_cast hH
  have hHpos : (0 : ℝ) < (H : ℝ) := by linarith
  set S : Finset ℤ := Finset.Icc (-(H : ℤ)) (H : ℤ) with hS
  set a : ℤ → ℂ := fun h =>
    if |h| ≤ (H : ℤ) then
      ((if h = 0 then (1 / 2 : ℂ) else 0) + A H (-h) * (eC ((h : ℝ) / 2) - 1))
    else 0 with ha
  set q0 : ℝ := max 0 (2 * (B H 0).re) with hq0
  set b : ℕ → ℂ := fun k =>
    if 2 * k ≤ H then
      ((2 : ℂ) * B H (2 * (k : ℤ)) + (2 : ℂ) * (starRingEnd ℂ) (B H (-(2 * (k : ℤ)))))
    else 0 with hb
  have hmemS : ∀ h : ℤ, h ∈ S → |h| ≤ (H : ℤ) := by
    intro h hh
    rw [hS] at hh
    simp only [Finset.mem_Icc] at hh
    obtain ⟨h1, h2⟩ := hh
    rw [abs_le]
    constructor <;> linarith
  refine ⟨a, q0, b, ?_, ?_, ?_, ?_, ?_⟩
  · -- the coefficients of the approximant are bounded
    intro h
    simp only [ha]
    by_cases hg : |h| ≤ (H : ℤ)
    · rw [if_pos hg]
      by_cases h0 : h = 0
      · subst h0
        have hz : ((if (0 : ℤ) = 0 then (1 / 2 : ℂ) else 0)
            + A H (-0) * (eC (((0 : ℤ) : ℝ) / 2) - 1)) = 1 / 2 := by
          simp [eC_zero_D]
        rw [hz]
        norm_num
        linarith
      · have hAbs1 : (1 : ℝ) ≤ |((h : ℤ) : ℝ)| := by
          have h1 : (1 : ℤ) ≤ |h| := by
            have hp : (0 : ℤ) < |h| := abs_pos.mpr (by omega)
            omega
          exact_mod_cast h1
        have hA : ‖A H (-h)‖ ≤ C₀ / |((h : ℤ) : ℝ)| := by
          have hAh := hAb (-h) (by omega) (by rwa [abs_neg] : |(-h : ℤ)| ≤ (H : ℤ))
          have hcast : |((-h : ℤ) : ℝ)| = |((h : ℤ) : ℝ)| := by rw [Int.cast_neg, abs_neg]
          rwa [hcast] at hAh
        have he : ‖eC ((h : ℝ) / 2) - 1‖ ≤ 2 := by
          refine (norm_sub_le _ _).trans ?_
          rw [norm_eC_D]; norm_num
        calc ‖(if h = 0 then (1 / 2 : ℂ) else 0) + A H (-h) * (eC ((h : ℝ) / 2) - 1)‖
            ≤ ‖(if h = 0 then (1 / 2 : ℂ) else 0)‖ + ‖A H (-h) * (eC ((h : ℝ) / 2) - 1)‖ :=
              norm_add_le _ _
          _ ≤ 1 / 2 + (C₀ / |((h : ℤ) : ℝ)|) * 2 := by
              refine add_le_add ?_ ?_
              · rw [if_neg h0]; norm_num
              · rw [norm_mul]
                exact mul_le_mul hA he (norm_nonneg _) (by positivity)
          _ ≤ 1 / 2 + C₀ * 2 := by
              have hdiv : C₀ / |((h : ℤ) : ℝ)| ≤ C₀ := by
                rw [div_le_iff₀ (by linarith : (0 : ℝ) < |((h : ℤ) : ℝ)|)]
                nlinarith [hC₀]
              linarith
          _ ≤ 1 + 4 * C₀ := by linarith
    · rw [if_neg hg]
      simp only [norm_zero]
      linarith
  · -- `q₀ ≥ 0`
    rw [hq0]; exact le_max_left _ _
  · -- `q₀ ≤ C / H`
    rw [hq0]
    have h2 : max 0 (2 * (B H 0).re) ≤ 2 * ‖B H 0‖ := by
      refine max_le (by positivity) ?_
      have h := Complex.re_le_norm ((2 : ℂ) * B H 0)
      have hre : ((2 : ℂ) * B H 0).re = 2 * (B H 0).re := by simp [Complex.mul_re]
      rw [hre] at h
      rw [show ‖(2 : ℂ) * B H 0‖ = 2 * ‖B H 0‖ by rw [norm_mul]; norm_num] at h
      linarith
    have hB0 : ‖B H 0‖ ≤ C₀ / (H : ℝ) := hBb 0 (by simp)
    calc max 0 (2 * (B H 0).re) ≤ 2 * ‖B H 0‖ := h2
      _ ≤ 2 * (C₀ / (H : ℝ)) := by linarith
      _ ≤ (1 + 4 * C₀) / (H : ℝ) := by
          have e : 2 * (C₀ / (H : ℝ)) = (2 * C₀) / (H : ℝ) := by field_simp
          rw [e, div_le_div_iff₀ hHpos hHpos]
          nlinarith
  · -- the coefficients of the majorant are bounded
    intro k
    simp only [hb]
    by_cases hk : 2 * k ≤ H
    · rw [if_pos hk]
      have hcast : ((2 * k : ℕ) : ℤ) ≤ (H : ℤ) := by exact_mod_cast hk
      have h1 : |(2 * (k : ℤ) : ℤ)| ≤ (H : ℤ) := by
        rw [show (2 * (k : ℤ) : ℤ) = ((2 * k : ℕ) : ℤ) by push_cast; ring,
          abs_of_nonneg (by positivity)]
        exact hcast
      have h2 : |(-(2 * (k : ℤ)) : ℤ)| ≤ (H : ℤ) := by
        rw [abs_neg]; exact h1
      have hB1 := hBb (2 * (k : ℤ)) h1
      have hB2 := hBb (-(2 * (k : ℤ))) h2
      calc ‖(2 : ℂ) * B H (2 * (k : ℤ)) + (2 : ℂ) * (starRingEnd ℂ) (B H (-(2 * (k : ℤ))))‖
          ≤ ‖(2 : ℂ) * B H (2 * (k : ℤ))‖ + ‖(2 : ℂ) * (starRingEnd ℂ) (B H (-(2 * (k : ℤ))))‖ :=
            norm_add_le _ _
        _ = 2 * ‖B H (2 * (k : ℤ))‖ + 2 * ‖B H (-(2 * (k : ℤ)))‖ := by
            rw [norm_mul, norm_mul, Complex.norm_conj]
            norm_num
        _ ≤ 2 * (C₀ / (H : ℝ)) + 2 * (C₀ / (H : ℝ)) := by linarith
        _ ≤ 1 + 4 * C₀ := by
            have e : 2 * (C₀ / (H : ℝ)) + 2 * (C₀ / (H : ℝ)) = (4 * C₀) / (H : ℝ) := by
              field_simp; ring
            rw [e, div_le_iff₀ hHpos]
            nlinarith
    · rw [if_neg hk]
      simp only [norm_zero]
      linarith
  · -- the pointwise inequality
    intro x
    set V : ℝ → ℂ := fun t => ∑ m ∈ S.filter (fun m => m ≠ 0), A H m * eC ((m : ℝ) * t) with hV
    set R : ℝ → ℝ := fun t => (∑ m ∈ S, B H m * eC ((m : ℝ) * t)).re with hR
    have hsaw : ∀ t : ℝ, LeanLab.Song2020.Decomp139.saw t = Int.fract t - 1 / 2 := by
      intro t
      unfold LeanLab.Song2020.Decomp139.saw Int.fract
      rfl
    have hboundR : ∀ t : ℝ, ‖(((Int.fract t - 1 / 2 : ℝ)) : ℂ) - V t‖ ≤ R t := by
      intro t
      have h := (hmain t).2
      rw [hsaw t] at h
      have e1 : (∑ m ∈ S.filter (fun m => m ≠ 0),
          A H m * LeanLab.Song2020.State1562.eC (t * (m : ℝ))) = V t := by
        simp only [hV]
        refine Finset.sum_congr rfl (fun m _ => ?_)
        rw [mul_comm t (m : ℝ), ← eC_songD]
      have e2 : (∑ m ∈ S, B H m * LeanLab.Song2020.State1562.eC (t * (m : ℝ))).re = R t := by
        simp only [hR]
        congr 1
        refine Finset.sum_congr rfl (fun m _ => ?_)
        rw [mul_comm t (m : ℝ), ← eC_songD]
      rw [e1, e2] at h
      exact h
    have hP : ∀ y : ℝ, ∑ h ∈ S, a h * eC (-((h : ℝ) / 2) * y) = 1 / 2 + V (y / 2 - 1 / 2) - V (y / 2) := by
      intro y
      have hsplit : ∑ h ∈ S, a h * eC (-((h : ℝ) / 2) * y)
          = (∑ h ∈ S, (if h = 0 then (1 / 2 : ℂ) else 0) * eC (-((h : ℝ) / 2) * y))
            + ∑ h ∈ S, (A H (-h) * (eC ((h : ℝ) / 2) - 1)) * eC (-((h : ℝ) / 2) * y) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl (fun h hh => ?_)
        simp only [ha]
        rw [if_pos (hmemS h hh), add_mul]
      rw [hsplit]
      have hs1 : (∑ h ∈ S, (if h = 0 then (1 / 2 : ℂ) else 0) * eC (-((h : ℝ) / 2) * y)) = 1 / 2 := by
        rw [Finset.sum_eq_single (0 : ℤ)]
        · simp [eC_zero_D]
        · intro h _ hne; simp [hne]
        · intro h
          exact absurd (by rw [hS]; simp only [Finset.mem_Icc]; omega) h
      rw [hs1]
      have ht : ∀ h : ℤ, (A H (-h) * (eC ((h : ℝ) / 2) - 1)) * eC (-((h : ℝ) / 2) * y)
          = A H (-h) * eC ((h : ℝ) / 2 + -((h : ℝ) / 2) * y)
            - A H (-h) * eC (-((h : ℝ) / 2) * y) := by
        intro h
        have e : eC ((h : ℝ) / 2) * eC (-((h : ℝ) / 2) * y)
            = eC ((h : ℝ) / 2 + -((h : ℝ) / 2) * y) := (eC_add_D _ _).symm
        calc (A H (-h) * (eC ((h : ℝ) / 2) - 1)) * eC (-((h : ℝ) / 2) * y)
            = A H (-h) * ((eC ((h : ℝ) / 2) * eC (-((h : ℝ) / 2) * y))
                - eC (-((h : ℝ) / 2) * y)) := by ring
          _ = A H (-h) * eC ((h : ℝ) / 2 + -((h : ℝ) / 2) * y)
                - A H (-h) * eC (-((h : ℝ) / 2) * y) := by rw [e]; ring
      rw [Finset.sum_congr rfl (fun h _ => ht h)]
      have hdrop : (∑ h ∈ S, (A H (-h) * eC ((h : ℝ) / 2 + -((h : ℝ) / 2) * y)
            - A H (-h) * eC (-((h : ℝ) / 2) * y)))
          = ∑ h ∈ S.filter (fun m => m ≠ 0), (A H (-h) * eC ((h : ℝ) / 2 + -((h : ℝ) / 2) * y)
            - A H (-h) * eC (-((h : ℝ) / 2) * y)) := by
        refine (Finset.sum_subset (Finset.filter_subset _ _) ?_).symm
        intro h hhS hhne
        have hz : h = 0 := by
          by_contra hne
          exact hhne (Finset.mem_filter.mpr ⟨hhS, hne⟩)
        subst hz
        simp
      rw [hdrop, Finset.sum_sub_distrib]
      have hV1 : (∑ h ∈ S.filter (fun m => m ≠ 0), A H (-h) * eC ((h : ℝ) / 2 + -((h : ℝ) / 2) * y))
          = V (y / 2 - 1 / 2) := by
        simp only [hV]
        rw [← sum_neg_D H (fun m => A H m * eC ((m : ℝ) * (y / 2 - 1 / 2)))]
        refine Finset.sum_congr rfl (fun h _ => ?_)
        have harg : (((-h : ℤ)) : ℝ) * (y / 2 - 1 / 2) = (h : ℝ) / 2 + -((h : ℝ) / 2) * y := by
          push_cast; ring
        rw [harg]
      have hV2 : (∑ h ∈ S.filter (fun m => m ≠ 0), A H (-h) * eC (-((h : ℝ) / 2) * y))
          = V (y / 2) := by
        simp only [hV]
        rw [← sum_neg_D H (fun m => A H m * eC ((m : ℝ) * (y / 2)))]
        refine Finset.sum_congr rfl (fun h _ => ?_)
        have harg : (((-h : ℤ)) : ℝ) * (y / 2) = -((h : ℝ) / 2) * y := by push_cast; ring
        rw [harg]
      rw [hV1, hV2]
      ring
    have hind : (if Even ⌊x⌋ then (1 : ℂ) else 0)
        = ((1 / 2 + Int.fract (x / 2 - 1 / 2) - Int.fract (x / 2) : ℝ) : ℂ) := by
      by_cases hp : Even ⌊x⌋
      · have h := ind_even_D x
        rw [if_pos hp] at h
        rw [if_pos hp, ← h]
        norm_num
      · have h := ind_even_D x
        rw [if_neg hp] at h
        rw [if_neg hp, ← h]
        simp
    have hdiff : (if Even ⌊x⌋ then (1 : ℂ) else 0) - ∑ h ∈ S, a h * eC (-((h : ℝ) / 2) * x)
        = ((((Int.fract (x / 2 - 1 / 2) - 1 / 2 : ℝ)) : ℂ) - V (x / 2 - 1 / 2))
          - ((((Int.fract (x / 2) - 1 / 2 : ℝ)) : ℂ) - V (x / 2)) := by
      rw [hind, hP x]
      push_cast
      ring
    have hle : ‖(if Even ⌊x⌋ then (1 : ℂ) else 0) - ∑ h ∈ S, a h * eC (-((h : ℝ) / 2) * x)‖
        ≤ R (x / 2 - 1 / 2) + R (x / 2) := by
      rw [hdiff]
      exact (norm_sub_le _ _).trans (add_le_add (hboundR _) (hboundR _))
    refine hle.trans ?_
    rw [hR]
    simp only [hb]
    rw [pair_re_D H (B H) x]
    have hq : 2 * (B H 0).re ≤ q0 := by rw [hq0]; exact le_max_right _ _
    linarith

/-- LEAF: P0082 page 370, display 40, the smoothed periodic detector of the parity of `[x]`,
in majorant form. Class MEDIUM. There is `C` such that for every `H ≥ 1` there are coefficients
`a h`, `|h| ≤ H`, and `q₀`, `b k`, `1 ≤ k ≤ H`, all bounded by `C`, with `q₀ ≤ C / H`, such that
for every real `x` the indicator of `[x]` even differs from
`P(x) = Σ_{|h| ≤ H} a h e(-h x / 2)` by at most `q₀ + Re Σ_{1 ≤ k ≤ H} b k e(k x)`.
Selberg's polynomials for the interval `[0, 1/2)` modulo `1` in the variable `x/2` give this
with `C = 2`: their difference is `(F_H(x/2) + F_H(x/2 - 1/2))/(H + 1)` with `F_H` the Fejér
kernel, which contains only the even frequencies, Vaaler 1985 Theorem 6. -/
theorem leaf_parity_detector_S133w3 :
    ∃ C : ℝ, 0 < C ∧ ∀ H : ℕ, 1 ≤ H →
      ∃ (a : ℤ → ℂ) (q₀ : ℝ) (b : ℕ → ℂ),
        (∀ h, ‖a h‖ ≤ C) ∧ 0 ≤ q₀ ∧ q₀ ≤ C / H ∧ (∀ k, ‖b k‖ ≤ C) ∧
        ∀ x : ℝ,
          ‖(if Even ⌊x⌋ then (1 : ℂ) else 0) -
              ∑ h ∈ Finset.Icc (-(H : ℤ)) H, a h * eC (-((h : ℝ) / 2) * x)‖ ≤
            q₀ + (∑ k ∈ Finset.Icc (1 : ℕ) H, b k * eC ((k : ℝ) * x)).re :=
  leafD_proof

/-- LEAF: P0082 Theorem 2 on page 354, from Karacuba's Lemma 10 on page 370, in the
sub-block form used on page 370 after display 41. Class HARD, a cited analytic theorem.
For `1 < γ < 3/2`, `0 < c < 1` and `0 < C' < γ - 1` there are `κ' > 0` and `A ≥ 0` such that
for every `N ≥ 1`, every sub-interval `(u, v]` of `(N/2, N]` and every `α` with
`F(N)^(-c) ≤ |α| ≤ F(N)^C'`, the sum `Σ_{u < n ≤ v} e(α F(n))` is at most
`A N exp(-κ' (log N)^(3 - 2γ))`. -/
theorem leaf_theorem2_subblock_S133w3 (γ : ℝ) (h1 : 1 < γ) (h2 : γ < 3 / 2) :
    ∀ c C' : ℝ, 0 < c → c < 1 → 0 < C' → C' < γ - 1 →
      ∃ κ' A : ℝ, 0 < κ' ∧ 0 ≤ A ∧ ∀ N : ℕ, 1 ≤ N → ∀ u v : ℕ, N / 2 ≤ u → v ≤ N →
        ∀ α : ℝ, F γ N ^ (-c) ≤ |α| → |α| ≤ F γ N ^ C' →
          ‖∑ n ∈ Finset.Ioc u v, eC (α * F γ n)‖ ≤
            A * N * Real.exp (-κ' * Real.log N ^ (3 - 2 * γ)) := by
  exact CompletedSubblock745.upper_subblock_theorem2 γ h1 h2

namespace Feed1122p2S133w3

/-- `M ≤ s (log N)^p` for all large `N`, when `p > 0` and `s > 0`. Proved. -/
theorem eventually_le_log_rpow (p s M : ℝ) (hp : 0 < p) (hs : 0 < s) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → M ≤ s * Real.log N ^ p := by
  have tL : Filter.Tendsto (fun N : ℕ => Real.log (N : ℝ) ^ p) Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop hp).comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp (tL.eventually_ge_atTop (M / s))
  refine ⟨N₀, fun N hN => ?_⟩
  have := hN₀ N hN
  rw [div_le_iff₀ hs] at this
  linarith

/-- `F(N)^r = exp(r (log N)^γ)`. -/
theorem F_rpow (γ r : ℝ) (N : ℕ) : F γ N ^ r = Real.exp (r * Real.log N ^ γ) := by
  rw [LeanLab.ExceptionalSet.BrudernPerelli1998.F, ← Real.exp_mul]; ring_nf

/-- `ℰ^r = exp(r κ (log N)^(3 - 2γ))`. -/
theorem calE_rpow (γ κ r : ℝ) (N : ℕ) :
    calE γ κ N ^ r = Real.exp (r * (κ * Real.log N ^ (3 - 2 * γ))) := by
  rw [LeanLab.ExceptionalSet.U1539.calE, ← Real.exp_mul]; ring_nf

/-- The bookkeeping of the reduction, proved. Given Theorem 2 on sub-blocks, for a fixed
sub-block `(u N, v N]` of `(N/2, N]`, a lower range `F(N)^(δ - 1) < |β|` and an upper range
`|β| ≤ m ℰ^p` or `|β| ≤ m X^δ`, the bound `N ℰ^(-q)` holds for small `κ`. Here the upper range is
encoded by its logarithm `log m + w` with `w ≤ (C'/2) (log N)^γ`. -/
theorem reduce (γ : ℝ) (h1 : 1 < γ) (h2 : γ < 3 / 2) (u v : ℕ → ℕ)
    (hu : ∀ N, N / 2 ≤ u N) (hv : ∀ N, v N ≤ N)
    (hT : ∀ c C' : ℝ, 0 < c → c < 1 → 0 < C' → C' < γ - 1 →
      ∃ κ' A : ℝ, 0 < κ' ∧ 0 ≤ A ∧ ∀ N : ℕ, 1 ≤ N → ∀ u v : ℕ, N / 2 ≤ u → v ≤ N →
        ∀ α : ℝ, F γ N ^ (-c) ≤ |α| → |α| ≤ F γ N ^ C' →
          ‖∑ n ∈ Finset.Ioc u v, eC (α * F γ n)‖ ≤
            A * N * Real.exp (-κ' * Real.log N ^ (3 - 2 * γ)))
    (q : ℝ) (hq : 0 < q) (hq2 : q ≤ 2) (m : ℝ) (hm : 0 < m)
    (W : ℝ → ℝ → ℕ → ℝ)
    (hW : ∀ δ κ, 0 < δ → δ < (γ - 1) / 4 → 0 < κ → κ ≤ (γ - 1) / 16 → ∀ N : ℕ, 3 ≤ N →
      W δ κ N ≤ ((γ - 1) / 4) * Real.log N ^ γ) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ < δ₀ →
      ∃ κ₀ : ℝ, 0 < κ₀ ∧ ∀ κ : ℝ, 0 < κ → κ ≤ κ₀ →
        ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ β : ℝ,
          F γ N ^ (δ - 1) < |β| → |β| ≤ m * Real.exp (W δ κ N) →
            ‖∑ n ∈ Finset.Ioc (u N) (v N), eC (β * F γ n)‖ ≤
              (N : ℝ) * calE γ κ N ^ (-q) := by
  have hγ : 0 < γ - 1 := by linarith
  refine ⟨(γ - 1) / 4, by linarith, fun δ hδ hδ0 => ?_⟩
  have hδ1 : δ < 1 := by linarith
  set C' : ℝ := (γ - 1) / 2 with hC'
  obtain ⟨κ', A, hκ', hA, hB⟩ := hT (1 - δ) C' (by linarith) (by linarith) (by linarith)
    (by linarith)
  refine ⟨min (κ' / 4) ((γ - 1) / 16), lt_min (by linarith) (by linarith),
    fun κ hκ hκ0 => ?_⟩
  have hκa : κ ≤ κ' / 4 := hκ0.trans (min_le_left _ _)
  have hκb : κ ≤ (γ - 1) / 16 := hκ0.trans (min_le_right _ _)
  obtain ⟨Na, hNa⟩ := eventually_le_log_rpow (3 - 2 * γ) (κ' / 2) (Real.log (max A 1))
    (by linarith) (by linarith)
  obtain ⟨Nb, hNb⟩ := eventually_le_log_rpow γ ((γ - 1) / 4) (Real.log m)
    (by linarith) (by linarith)
  refine ⟨max (max Na Nb) 3, fun N hN β hlo hhi => ?_⟩
  have hNa' : Na ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hN
  have hNb' : Nb ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hN
  have hN2 : 3 ≤ N := le_trans (le_max_right _ _) hN
  have hL0 : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N))
  set L : ℝ := Real.log N ^ (3 - 2 * γ) with hLdef
  have hL : 0 ≤ L := Real.rpow_nonneg hL0 _
  set G : ℝ := Real.log N ^ γ with hGdef
  -- lower range
  have hlow : F γ N ^ (-(1 - δ)) ≤ |β| := by
    have : (-(1 - δ)) = δ - 1 := by ring
    rw [this]; exact hlo.le
  -- upper range
  have hup : |β| ≤ F γ N ^ C' := by
    refine hhi.trans ?_
    rw [F_rpow]
    have hw := hW δ κ hδ hδ0 hκ hκb N hN2
    have hmm := hNb N hNb'
    calc m * Real.exp (W δ κ N) = Real.exp (Real.log m + W δ κ N) := by
          rw [Real.exp_add, Real.exp_log hm]
      _ ≤ Real.exp (C' * G) := by
          refine Real.exp_le_exp.mpr ?_
          rw [hC']; linarith
  have hmain := hB N (by omega) (u N) (v N) (hu N) (hv N) β hlow hup
  refine hmain.trans ?_
  -- absorption
  have hA1 : A ≤ Real.exp ((κ' / 2) * L) := by
    have h := hNa N hNa'
    calc A ≤ max A 1 := le_max_left _ _
      _ = Real.exp (Real.log (max A 1)) :=
          (Real.exp_log (lt_of_lt_of_le one_pos (le_max_right _ _))).symm
      _ ≤ Real.exp ((κ' / 2) * L) := Real.exp_le_exp.mpr h
  rw [calE_rpow]
  have hNn : (0 : ℝ) ≤ N := Nat.cast_nonneg _
  calc A * N * Real.exp (-κ' * L) ≤ Real.exp ((κ' / 2) * L) * N * Real.exp (-κ' * L) := by
        gcongr
    _ = N * Real.exp (-(κ' / 2) * L) := by
        rw [mul_comm (Real.exp _) (N : ℝ), mul_assoc, ← Real.exp_add]; ring_nf
    _ ≤ N * Real.exp (-q * (κ * L)) := by
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hNn
        have : q * κ ≤ κ' / 2 := by nlinarith
        nlinarith

/-- `1 ≤ log N` for `N ≥ 3`. -/
theorem one_le_log {N : ℕ} (hN : 3 ≤ N) : 1 ≤ Real.log N := by
  have h3 : (3 : ℝ) ≤ N := by exact_mod_cast hN
  rw [Real.le_log_iff_exp_le (by linarith)]
  have := Real.exp_one_lt_d9
  linarith

/-- The upper range `X^δ`, proved. -/
theorem W_F (γ : ℝ) (h1 : 1 < γ) : ∀ δ κ : ℝ, 0 < δ → δ < (γ - 1) / 4 → 0 < κ →
    κ ≤ (γ - 1) / 16 → ∀ N : ℕ, 3 ≤ N → δ * Real.log N ^ γ ≤ ((γ - 1) / 4) * Real.log N ^ γ := by
  intro δ κ _ hδ _ _ N hN
  exact mul_le_mul_of_nonneg_right hδ.le
    (Real.rpow_nonneg (by linarith [one_le_log hN]) _)

/-- The upper range `ℰ^p`, `p ≤ 2`, proved. -/
theorem W_E (γ : ℝ) (h1 : 1 < γ) (h2 : γ < 3 / 2) (p : ℝ) (hp : 0 ≤ p) (hp2 : p ≤ 2) :
    ∀ δ κ : ℝ, 0 < δ → δ < (γ - 1) / 4 → 0 < κ →
    κ ≤ (γ - 1) / 16 → ∀ N : ℕ, 3 ≤ N →
      p * (κ * Real.log N ^ (3 - 2 * γ)) ≤ ((γ - 1) / 4) * Real.log N ^ γ := by
  intro δ κ _ _ hκ hκb N hN
  have hl := one_le_log hN
  have hLG : Real.log N ^ (3 - 2 * γ) ≤ Real.log N ^ γ :=
    Real.rpow_le_rpow_of_exponent_le hl (by linarith)
  have hL0 : 0 ≤ Real.log N ^ (3 - 2 * γ) := Real.rpow_nonneg (by linarith) _
  have hpk : p * κ ≤ (γ - 1) / 4 := by nlinarith
  have hpk0 : 0 ≤ p * κ := by positivity
  calc p * (κ * Real.log N ^ (3 - 2 * γ)) = (p * κ) * Real.log N ^ (3 - 2 * γ) := by ring
    _ ≤ (p * κ) * Real.log N ^ γ := mul_le_mul_of_nonneg_left hLG hpk0
    _ ≤ ((γ - 1) / 4) * Real.log N ^ γ :=
        mul_le_mul_of_nonneg_right hpk (by linarith [hL0, hLG])

/-- The upper block `(3N/4, N]` as a filter of `(N/2, N]`. -/
theorem upper_block (N : ℕ) :
    (Finset.Ioc (N / 2) N).filter (fun n => ¬ n ≤ 3 * N / 4) = Finset.Ioc (3 * N / 4) N := by
  ext n; simp only [Finset.mem_filter, Finset.mem_Ioc]; omega

/-- The lower block `(N/2, 3N/4]` as a filter of `(N/2, N]`. -/
theorem lower_block (N : ℕ) :
    (Finset.Ioc (N / 2) N).filter (fun n => n ≤ 3 * N / 4) = Finset.Ioc (N / 2) (3 * N / 4) := by
  ext n; simp only [Finset.mem_filter, Finset.mem_Ioc]; omega

end Feed1122p2S133w3

namespace Feed1122p2S133w3

/-- `e(a + b) = e(a) e(b)`. -/
theorem eC_add (a b : ℝ) : eC (a + b) = eC a * eC b := by
  simp only [eC]
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- `‖e(x)‖ = 1`. -/
theorem norm_eC (x : ℝ) : ‖eC x‖ = 1 := by
  simp only [eC]
  rw [show (2 * (π : ℂ) * Complex.I * (x : ℂ)) = ((2 * π * x : ℝ) : ℂ) * Complex.I by
    push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

/-- The detector inserted into a block sum, proved, P0082 page 370 displays 40 and 41: for the
even parity of `[x n]` on any finite block `B` with at most `N` elements. -/
theorem parity_even_of_detector
    (hdet : ∃ C : ℝ, 0 < C ∧ ∀ H : ℕ, 1 ≤ H →
      ∃ (a : ℤ → ℂ) (q₀ : ℝ) (b : ℕ → ℂ),
        (∀ h, ‖a h‖ ≤ C) ∧ 0 ≤ q₀ ∧ q₀ ≤ C / H ∧ (∀ k, ‖b k‖ ≤ C) ∧
        ∀ x : ℝ,
          ‖(if Even ⌊x⌋ then (1 : ℂ) else 0) -
              ∑ h ∈ Finset.Icc (-(H : ℤ)) H, a h * eC (-((h : ℝ) / 2) * x)‖ ≤
            q₀ + (∑ k ∈ Finset.Icc (1 : ℕ) H, b k * eC ((k : ℝ) * x)).re) :
    ∃ C : ℝ, 0 < C ∧ ∀ (B : Finset ℕ) (x : ℕ → ℝ) (N H : ℕ), B.card ≤ N → 1 ≤ H → ∀ t : ℝ,
      ‖∑ n ∈ B.filter (fun n => Even ⌊x n⌋), eC (t * x n)‖ ≤
        C * ((N : ℝ) / H +
          ∑ h ∈ Finset.Icc (-(H : ℤ)) H, ‖∑ n ∈ B, eC ((t - (h : ℝ) / 2) * x n)‖ +
          ∑ k ∈ Finset.Icc (1 : ℕ) H, ‖∑ n ∈ B, eC ((k : ℝ) * x n)‖) := by
  obtain ⟨C, hC, hD⟩ := hdet
  refine ⟨C, hC, fun B x N H hcard hH t => ?_⟩
  obtain ⟨a, q₀, b, ha, hq0, hq, hb, hx⟩ := hD H hH
  set ind : ℕ → ℂ := fun n => if Even ⌊x n⌋ then (1 : ℂ) else 0 with hinddef
  set P : ℕ → ℂ := fun n =>
    ∑ h ∈ Finset.Icc (-(H : ℤ)) H, a h * eC (-((h : ℝ) / 2) * x n) with hPdef
  have hphase : ∑ n ∈ B.filter (fun n => Even ⌊x n⌋), eC (t * x n) =
      ∑ n ∈ B, ind n * eC (t * x n) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl (fun n _ => ?_)
    simp only [hinddef]
    split_ifs <;> simp
  have hsplit : ∑ n ∈ B, ind n * eC (t * x n) =
      ∑ n ∈ B, (ind n - P n) * eC (t * x n) + ∑ n ∈ B, P n * eC (t * x n) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun n _ => ?_)
    ring
  have hmain : ∑ n ∈ B, P n * eC (t * x n) =
      ∑ h ∈ Finset.Icc (-(H : ℤ)) H, a h * ∑ n ∈ B, eC ((t - (h : ℝ) / 2) * x n) := by
    simp only [hPdef, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun h _ => ?_)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun n _ => ?_)
    rw [mul_assoc, ← eC_add]
    congr 2
    ring
  have hmain_le : ‖∑ n ∈ B, P n * eC (t * x n)‖ ≤
      C * ∑ h ∈ Finset.Icc (-(H : ℤ)) H, ‖∑ n ∈ B, eC ((t - (h : ℝ) / 2) * x n)‖ := by
    rw [hmain, Finset.mul_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum (fun h _ => ?_))
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (ha h) (norm_nonneg _)
  have herr_pt : ∀ n ∈ B, ‖(ind n - P n) * eC (t * x n)‖ ≤
      q₀ + (∑ k ∈ Finset.Icc (1 : ℕ) H, b k * eC ((k : ℝ) * x n)).re := by
    intro n _
    rw [norm_mul, norm_eC, mul_one]
    exact hx (x n)
  have herr : ‖∑ n ∈ B, (ind n - P n) * eC (t * x n)‖ ≤
      B.card * q₀ + ∑ k ∈ Finset.Icc (1 : ℕ) H, C * ‖∑ n ∈ B, eC ((k : ℝ) * x n)‖ := by
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum herr_pt).trans ?_)
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
    refine add_le_add le_rfl ?_
    rw [← Complex.re_sum, Finset.sum_comm]
    refine (Complex.re_le_norm _).trans ((norm_sum_le _ _).trans
      (Finset.sum_le_sum (fun k _ => ?_)))
    rw [← Finset.mul_sum, norm_mul]
    exact mul_le_mul_of_nonneg_right (hb k) (norm_nonneg _)
  have hcard' : (B.card : ℝ) ≤ N := by exact_mod_cast hcard
  have hq' : (B.card : ℝ) * q₀ ≤ C * ((N : ℝ) / H) := by
    calc (B.card : ℝ) * q₀ ≤ N * (C / H) :=
          mul_le_mul hcard' hq hq0 (Nat.cast_nonneg _)
      _ = C * ((N : ℝ) / H) := by ring
  rw [hphase, hsplit]
  refine (norm_add_le _ _).trans ?_
  have e1 := herr
  rw [← Finset.mul_sum] at e1
  have e2 := hmain_le
  nlinarith [e1, e2, hq']

/-- Both parities, proved: the odd parity is the full block minus the even parity, and the
full block is the term `h = 0` of the shifted sums. -/
theorem parity_of_detector
    (hdet : ∃ C : ℝ, 0 < C ∧ ∀ H : ℕ, 1 ≤ H →
      ∃ (a : ℤ → ℂ) (q₀ : ℝ) (b : ℕ → ℂ),
        (∀ h, ‖a h‖ ≤ C) ∧ 0 ≤ q₀ ∧ q₀ ≤ C / H ∧ (∀ k, ‖b k‖ ≤ C) ∧
        ∀ x : ℝ,
          ‖(if Even ⌊x⌋ then (1 : ℂ) else 0) -
              ∑ h ∈ Finset.Icc (-(H : ℤ)) H, a h * eC (-((h : ℝ) / 2) * x)‖ ≤
            q₀ + (∑ k ∈ Finset.Icc (1 : ℕ) H, b k * eC ((k : ℝ) * x)).re) :
    ∃ C : ℝ, 0 < C ∧ ∀ (j : ℤ), (j = 0 ∨ j = 1) →
      ∀ (B : Finset ℕ) (x : ℕ → ℝ) (N H : ℕ), B.card ≤ N → 1 ≤ H → ∀ t : ℝ,
      ‖∑ n ∈ B.filter (fun n => Even (⌊x n⌋ + j)), eC (t * x n)‖ ≤
        C * ((N : ℝ) / H +
          ∑ h ∈ Finset.Icc (-(H : ℤ)) H, ‖∑ n ∈ B, eC ((t - (h : ℝ) / 2) * x n)‖ +
          ∑ k ∈ Finset.Icc (1 : ℕ) H, ‖∑ n ∈ B, eC ((k : ℝ) * x n)‖) := by
  obtain ⟨C, hC, hE⟩ := parity_even_of_detector hdet
  refine ⟨C + 1, by linarith, fun j hj B x N H hcard hH t => ?_⟩
  set R : ℝ := (N : ℝ) / H +
    ∑ h ∈ Finset.Icc (-(H : ℤ)) H, ‖∑ n ∈ B, eC ((t - (h : ℝ) / 2) * x n)‖ +
    ∑ k ∈ Finset.Icc (1 : ℕ) H, ‖∑ n ∈ B, eC ((k : ℝ) * x n)‖ with hRdef
  have hE' := hE B x N H hcard hH t
  have hR0 : 0 ≤ R := by
    rw [hRdef]
    have : (0 : ℝ) ≤ (N : ℝ) / H := by positivity
    have h2 : 0 ≤ ∑ h ∈ Finset.Icc (-(H : ℤ)) H, ‖∑ n ∈ B, eC ((t - (h : ℝ) / 2) * x n)‖ :=
      Finset.sum_nonneg (fun _ _ => norm_nonneg _)
    have h3 : 0 ≤ ∑ k ∈ Finset.Icc (1 : ℕ) H, ‖∑ n ∈ B, eC ((k : ℝ) * x n)‖ :=
      Finset.sum_nonneg (fun _ _ => norm_nonneg _)
    linarith
  rcases hj with rfl | rfl
  · simp only [add_zero]
    calc _ ≤ C * R := hE'
      _ ≤ (C + 1) * R := by nlinarith
  · -- the full block is the `h = 0` term
    have h0 : ‖∑ n ∈ B, eC (t * x n)‖ ≤
        ∑ h ∈ Finset.Icc (-(H : ℤ)) H, ‖∑ n ∈ B, eC ((t - (h : ℝ) / 2) * x n)‖ := by
      have hmem : (0 : ℤ) ∈ Finset.Icc (-(H : ℤ)) H := by
        rw [Finset.mem_Icc]; constructor <;> omega
      have := Finset.single_le_sum (f := fun h : ℤ => ‖∑ n ∈ B, eC ((t - (h : ℝ) / 2) * x n)‖)
        (fun _ _ => norm_nonneg _) hmem
      simpa using this
    have hsplit : ∑ n ∈ B.filter (fun n => Even (⌊x n⌋ + 1)), eC (t * x n) =
        ∑ n ∈ B, eC (t * x n) - ∑ n ∈ B.filter (fun n => Even ⌊x n⌋), eC (t * x n) := by
      rw [eq_sub_iff_add_eq, ← Finset.sum_filter_add_sum_filter_not B (fun n => Even ⌊x n⌋),
        add_comm]
      congr 1
      refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext n
      simp only [Finset.mem_filter, Int.even_add_one]
    rw [hsplit]
    have hR1 : ‖∑ n ∈ B, eC (t * x n)‖ ≤ R := by
      rw [hRdef]
      have : (0 : ℝ) ≤ (N : ℝ) / H := by positivity
      have h3 : 0 ≤ ∑ k ∈ Finset.Icc (1 : ℕ) H, ‖∑ n ∈ B, eC ((k : ℝ) * x n)‖ :=
        Finset.sum_nonneg (fun _ _ => norm_nonneg _)
      linarith
    calc _ ≤ ‖∑ n ∈ B, eC (t * x n)‖ +
          ‖∑ n ∈ B.filter (fun n => Even ⌊x n⌋), eC (t * x n)‖ := norm_sub_le _ _
      _ ≤ R + C * R := add_le_add hR1 hE'
      _ = (C + 1) * R := by ring

end Feed1122p2S133w3

namespace Feed1122p2S133w3

/-- The parity filtered block phase is small once every shifted sum and every integer frequency
sum up to `2 ℰ` is at most `N ℰ^(-2)`, with `ℰ = exp u`. Proved bookkeeping of P0082 page 370,
the last paragraph of section 7, with the truncation `H = ⌈ℰ⌉`. -/
theorem parity_absorb (Cd : ℝ) (hCd : 0 < Cd)
    (hP : ∀ (j : ℤ), (j = 0 ∨ j = 1) →
      ∀ (B : Finset ℕ) (x : ℕ → ℝ) (N H : ℕ), B.card ≤ N → 1 ≤ H → ∀ t : ℝ,
      ‖∑ n ∈ B.filter (fun n => Even (⌊x n⌋ + j)), eC (t * x n)‖ ≤
        Cd * ((N : ℝ) / H +
          ∑ h ∈ Finset.Icc (-(H : ℤ)) H, ‖∑ n ∈ B, eC ((t - (h : ℝ) / 2) * x n)‖ +
          ∑ k ∈ Finset.Icc (1 : ℕ) H, ‖∑ n ∈ B, eC ((k : ℝ) * x n)‖))
    (j : ℤ) (hj : j = 0 ∨ j = 1) (B : Finset ℕ) (x : ℕ → ℝ) (N : ℕ) (hB : B.card ≤ N)
    (t u : ℝ) (hu : 0 ≤ u) (hK : 8 * Cd ≤ Real.exp (u / 6))
    (hshift : ∀ h : ℤ, (|h| : ℝ) ≤ 2 * Real.exp u →
      ‖∑ n ∈ B, eC ((t - (h : ℝ) / 2) * x n)‖ ≤ N * Real.exp (-2 * u))
    (hint : ∀ k : ℕ, 1 ≤ k → (k : ℝ) ≤ 2 * Real.exp u →
      ‖∑ n ∈ B, eC ((k : ℝ) * x n)‖ ≤ N * Real.exp (-2 * u)) :
    ‖∑ n ∈ B.filter (fun n => Even (⌊x n⌋ + j)), eC (t * x n)‖ ≤
      N * Real.exp (-(5 / 6) * u) := by
  set e : ℝ := Real.exp u with hedef
  have he1 : 1 ≤ e := Real.one_le_exp hu
  have hepos : 0 < e := Real.exp_pos u
  set H : ℕ := ⌈e⌉₊ with hHdef
  have hHge : e ≤ (H : ℝ) := Nat.le_ceil _
  have hHle : (H : ℝ) ≤ e + 1 := (Nat.ceil_lt_add_one hepos.le).le
  have hH1 : 1 ≤ H := by
    have : (1 : ℝ) ≤ H := le_trans he1 hHge
    exact_mod_cast this
  have hHpos : (0 : ℝ) < H := by exact_mod_cast hH1
  set m : ℝ := Real.exp (-u) with hmdef
  have hm0 : 0 < m := Real.exp_pos _
  have hme : m * e = 1 := by rw [hmdef, hedef, ← Real.exp_add]; simp
  have hm2 : Real.exp (-2 * u) = m * m := by
    rw [hmdef, ← Real.exp_add]; ring_nf
  have hNn : (0 : ℝ) ≤ N := Nat.cast_nonneg _
  set X : ℝ := (N : ℝ) * Real.exp (-2 * u) with hXdef
  have hX0 : 0 ≤ X := by positivity
  have hS1 : ∑ h ∈ Finset.Icc (-(H : ℤ)) H, ‖∑ n ∈ B, eC ((t - (h : ℝ) / 2) * x n)‖ ≤
      (2 * (H : ℝ) + 1) * X := by
    have hb : ∀ h ∈ Finset.Icc (-(H : ℤ)) H,
        ‖∑ n ∈ B, eC ((t - (h : ℝ) / 2) * x n)‖ ≤ X := by
      intro h hh
      rw [Finset.mem_Icc] at hh
      refine hshift h ?_
      have : |h| ≤ (H : ℤ) := abs_le.mpr hh
      have : (|h| : ℝ) ≤ H := by exact_mod_cast this
      linarith
    refine (Finset.sum_le_card_nsmul _ _ X hb).trans ?_
    rw [nsmul_eq_mul, Int.card_Icc]
    have h' : ((H : ℤ) + 1 - -(H : ℤ)).toNat = 2 * H + 1 := by omega
    rw [h']; push_cast; exact le_rfl
  have hS2 : ∑ k ∈ Finset.Icc (1 : ℕ) H, ‖∑ n ∈ B, eC ((k : ℝ) * x n)‖ ≤ (H : ℝ) * X := by
    have hb : ∀ k ∈ Finset.Icc (1 : ℕ) H, ‖∑ n ∈ B, eC ((k : ℝ) * x n)‖ ≤ X := by
      intro k hk
      rw [Finset.mem_Icc] at hk
      refine hint k hk.1 ?_
      have : (k : ℝ) ≤ H := by exact_mod_cast hk.2
      linarith
    refine (Finset.sum_le_card_nsmul _ _ X hb).trans ?_
    rw [nsmul_eq_mul, Nat.card_Icc]; simp
  have hmain := hP j hj B x N H hB hH1 t
  have hNH : (N : ℝ) / H ≤ N * m := by
    rw [div_le_iff₀ hHpos]
    have : (N : ℝ) * m * e ≤ N * m * H := mul_le_mul_of_nonneg_left hHge (by positivity)
    have h' : (N : ℝ) * m * e = N := by rw [mul_assoc, hme, mul_one]
    linarith
  have hX : (3 * (H : ℝ) + 1) * X ≤ 7 * N * m := by
    have h7 : 3 * (H : ℝ) + 1 ≤ 7 * e := by linarith
    calc (3 * (H : ℝ) + 1) * X ≤ (7 * e) * X := mul_le_mul_of_nonneg_right h7 hX0
      _ = 7 * N * m * (m * e) := by rw [hXdef, hm2]; ring
      _ = 7 * N * m := by rw [hme, mul_one]
  have hrhs : Real.exp (-(5 / 6) * u) = Real.exp (u / 6) * m := by
    rw [hmdef, ← Real.exp_add]; ring_nf
  rw [hrhs]
  calc _ ≤ Cd * ((N : ℝ) / H + (2 * (H : ℝ) + 1) * X + (H : ℝ) * X) := by
        refine hmain.trans (mul_le_mul_of_nonneg_left ?_ hCd.le)
        linarith
    _ ≤ Cd * (8 * (N * m)) := by
        refine mul_le_mul_of_nonneg_left ?_ hCd.le
        nlinarith
    _ = (8 * Cd) * (N * m) := by ring
    _ ≤ Real.exp (u / 6) * (N * m) :=
        mul_le_mul_of_nonneg_right hK (by positivity)
    _ = N * (Real.exp (u / 6) * m) := by ring

end Feed1122p2S133w3

namespace Feed1122p2S133w3

/-- The block phase with phase `x n - j` has the norm of the block phase with phase `x n`. -/
theorem blockPhase_shift_norm (s : Finset ℕ) (x : ℕ → ℝ) (j : ℤ) (t : ℝ) :
    ‖blockPhase s (fun n => x n - (j : ℝ)) t‖ = ‖∑ n ∈ s, eC (t * x n)‖ := by
  have : blockPhase s (fun n => x n - (j : ℝ)) t = (∑ n ∈ s, eC (t * x n)) * eC (-(t * j)) := by
    rw [blockPhase, Finset.sum_mul]
    refine Finset.sum_congr rfl (fun n _ => ?_)
    rw [← eC_add]; congr 1; ring
  rw [this, norm_mul, norm_eC, mul_one]

/-- The parity condition and a block condition commute. -/
theorem filter_parity_comm (S : Finset ℕ) (p : ℕ → Prop) [DecidablePred p] (γ : ℝ) (j : ℤ) :
    (S.filter (fun n => Even (nu γ n + j))).filter p =
      (S.filter p).filter (fun n : ℕ => Even (⌊F γ (n : ℝ)⌋ + j)) := by
  ext n
  simp only [Finset.mem_filter]
  have hnu : nu γ n = ⌊F γ (n : ℝ)⌋ := rfl
  rw [hnu]
  tauto

/-- `2 ℰ ≤ ℰ^2` once `ℰ ≥ 2`, and `2 ℰ ≤ X^δ` once `κ ≤ δ/2` and `N` is large. -/
theorem two_E_le_F (γ : ℝ) (h1 : 1 < γ) (h2 : γ < 3 / 2) (δ : ℝ) (hδ : 0 < δ) :
    ∃ N₁ : ℕ, ∀ κ : ℝ, 0 < κ → κ ≤ δ / 2 → ∀ N : ℕ, N₁ ≤ N →
      2 * calE γ κ N ≤ F γ N ^ δ := by
  obtain ⟨Na, hNa⟩ := eventually_le_log_rpow γ (δ / 2) (Real.log 2) (by linarith) (by linarith)
  refine ⟨max Na 3, fun κ hκ hκδ N hN => ?_⟩
  have hN3 : 3 ≤ N := le_trans (le_max_right _ _) hN
  have hl := one_le_log hN3
  have hLG : Real.log N ^ (3 - 2 * γ) ≤ Real.log N ^ γ :=
    Real.rpow_le_rpow_of_exponent_le hl (by linarith)
  have hL0 : 0 ≤ Real.log N ^ (3 - 2 * γ) := Real.rpow_nonneg (by linarith) _
  have h2' := hNa N (le_trans (le_max_left _ _) hN)
  rw [F_rpow, LeanLab.ExceptionalSet.U1539.calE]
  calc 2 * Real.exp (κ * Real.log N ^ (3 - 2 * γ))
      = Real.exp (Real.log 2 + κ * Real.log N ^ (3 - 2 * γ)) := by
        rw [Real.exp_add, Real.exp_log (by norm_num)]
    _ ≤ Real.exp (δ * Real.log N ^ γ) := by
        refine Real.exp_le_exp.mpr ?_
        have : κ * Real.log N ^ (3 - 2 * γ) ≤ (δ / 2) * Real.log N ^ γ :=
          mul_le_mul hκδ hLG hL0 (by linarith)
        linarith

/-- The common analytic core of the parity leaves, proved from the detector and the sub-block
Theorem 2: if every shifted sum `S(t - h/2)`, `|h| ≤ 2 ℰ`, over the block is at most `N ℰ^(-2)`,
then the parity filtered block phase is at most `N ℰ^(-5/6)`. P0082 page 370. -/
theorem parity_core (γ : ℝ) (h1 : 1 < γ) (h2 : γ < 3 / 2) (u v : ℕ → ℕ)
    (hu : ∀ N, N / 2 ≤ u N) (hv : ∀ N, v N ≤ N)
    (hT : ∀ c C' : ℝ, 0 < c → c < 1 → 0 < C' → C' < γ - 1 →
      ∃ κ' A : ℝ, 0 < κ' ∧ 0 ≤ A ∧ ∀ N : ℕ, 1 ≤ N → ∀ u v : ℕ, N / 2 ≤ u → v ≤ N →
        ∀ α : ℝ, F γ N ^ (-c) ≤ |α| → |α| ≤ F γ N ^ C' →
          ‖∑ n ∈ Finset.Ioc u v, eC (α * F γ n)‖ ≤
            A * N * Real.exp (-κ' * Real.log N ^ (3 - 2 * γ)))
    (hdet : ∃ C : ℝ, 0 < C ∧ ∀ H : ℕ, 1 ≤ H →
      ∃ (a : ℤ → ℂ) (q₀ : ℝ) (b : ℕ → ℂ),
        (∀ h, ‖a h‖ ≤ C) ∧ 0 ≤ q₀ ∧ q₀ ≤ C / H ∧ (∀ k, ‖b k‖ ≤ C) ∧
        ∀ x : ℝ,
          ‖(if Even ⌊x⌋ then (1 : ℂ) else 0) -
              ∑ h ∈ Finset.Icc (-(H : ℤ)) H, a h * eC (-((h : ℝ) / 2) * x)‖ ≤
            q₀ + (∑ k ∈ Finset.Icc (1 : ℕ) H, b k * eC ((k : ℝ) * x)).re)
    (j : ℤ) (hj : j = 0 ∨ j = 1) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ < δ₀ →
      ∃ κ₀ : ℝ, 0 < κ₀ ∧ ∀ κ : ℝ, 0 < κ → κ ≤ κ₀ →
        ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ t : ℝ,
          (∀ h : ℤ, (|h| : ℝ) ≤ 2 * calE γ κ N →
            ‖∑ n ∈ Finset.Ioc (u N) (v N), eC ((t - (h : ℝ) / 2) * F γ n)‖ ≤
              (N : ℝ) * calE γ κ N ^ (-2 : ℝ)) →
          ‖∑ n ∈ (Finset.Ioc (u N) (v N)).filter (fun n : ℕ => Even (⌊F γ (n : ℝ)⌋ + j)),
              eC (t * F γ n)‖ ≤ (N : ℝ) * calE γ κ N ^ (-(5 / 6) : ℝ) := by
  obtain ⟨Cd, hCd, hP⟩ := parity_of_detector hdet
  obtain ⟨δ₀, hδ₀, R⟩ := reduce γ h1 h2 u v hu hv hT 2 (by norm_num) le_rfl 2 (by norm_num)
    (fun _ κ N => 1 * (κ * Real.log N ^ (3 - 2 * γ)))
    (W_E γ h1 h2 1 (by norm_num) (by norm_num))
  refine ⟨min δ₀ 1, lt_min hδ₀ one_pos, fun δ hδ hδl => ?_⟩
  obtain ⟨κ₀, hκ₀, R2⟩ := R δ hδ (hδl.trans_le (min_le_left _ _))
  have hδ1 : δ < 1 := hδl.trans_le (min_le_right _ _)
  refine ⟨κ₀, hκ₀, fun κ hκ hκl => ?_⟩
  obtain ⟨N₁, R3⟩ := R2 κ hκ hκl
  obtain ⟨N₂, hN₂⟩ := eventually_le_log_rpow (3 - 2 * γ) (κ / 6) (Real.log (max (8 * Cd) 1))
    (by linarith) (by linarith)
  refine ⟨max (max N₁ N₂) 3, fun N hN t hshift => ?_⟩
  have hN1 : N₁ ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hN
  have hN2 : N₂ ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hN
  have hN3 : 3 ≤ N := le_trans (le_max_right _ _) hN
  have hl := one_le_log hN3
  set L : ℝ := Real.log N ^ (3 - 2 * γ) with hLdef
  have hL0 : 0 ≤ L := Real.rpow_nonneg (by linarith) _
  have hE : calE γ κ N = Real.exp (κ * L) := rfl
  have hcard : ((Finset.Ioc (u N) (v N))).card ≤ N := by
    rw [Nat.card_Ioc]; have := hv N; omega
  have hK : 8 * Cd ≤ Real.exp (κ * L / 6) := by
    have h := hN₂ N hN2
    calc 8 * Cd ≤ max (8 * Cd) 1 := le_max_left _ _
      _ = Real.exp (Real.log (max (8 * Cd) 1)) :=
          (Real.exp_log (lt_of_lt_of_le one_pos (le_max_right _ _))).symm
      _ ≤ Real.exp (κ * L / 6) := Real.exp_le_exp.mpr (by rw [hLdef]; linarith)
  have hF1 : F γ N ^ (δ - 1) < 1 := by
    have hF : 1 < F γ N := by
      rw [LeanLab.ExceptionalSet.BrudernPerelli1998.F]
      rw [← Real.exp_zero]
      exact Real.exp_lt_exp.mpr (Real.rpow_pos_of_pos (by linarith) _)
    exact Real.rpow_lt_one_of_one_lt_of_neg hF (by linarith)
  have key := parity_absorb Cd hCd hP j hj (Finset.Ioc (u N) (v N)) (fun n => F γ n) N hcard t
    (κ * L) (by positivity) hK ?_ ?_
  · rw [calE_rpow, ← hLdef]
    exact key
  · intro h hh
    have := hshift h (by rw [hE]; exact hh)
    rw [calE_rpow, ← hLdef] at this
    exact this
  · intro k hk1 hk2
    have hk : (1 : ℝ) ≤ k := by exact_mod_cast hk1
    have := R3 N hN1 (k : ℝ) (by rw [abs_of_nonneg (by linarith)]; linarith)
      (by rw [abs_of_nonneg (by linarith)]; simpa [hLdef] using hk2)
    rw [calE_rpow, ← hLdef] at this
    exact this

end Feed1122p2S133w3

/-- `leaf_feed1122_high_j0_full_block_small`, statement verbatim, from the sub-block Theorem 2
leaf `leaf_theorem2_subblock_S133w3` and the proved bookkeeping `Feed1122p2S133w3.reduce`: the strip
condition at `h = 0` gives `X^(δ-1) < |b - a|`, and the odd domain gives `|b - a| ≤ 2 ℰ`. -/
theorem leaf_feed1122_high_j0_full_block_small_split (γ : ℝ) (h1 : 1 < γ) (h2 : γ < 3 / 2) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ < δ₀ →
      ∃ κ₀ : ℝ, 0 < κ₀ ∧ ∀ κ : ℝ, 0 < κ → κ ≤ κ₀ →
        ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
          ∀ a ∈ oddDomain (F γ N ^ (6 * δ)) (F γ N) (calE γ κ N),
            ∀ b ∈ oddDomain (F γ N ^ (6 * δ)) (F γ N) (calE γ κ N),
              (∀ h : ℤ, (|h| : ℝ) ≤ calE γ κ N ^ (3 / 4 : ℝ) →
                F γ N ^ (δ - 1) < |(b - a) - (h : ℝ) / 2|) →
              ‖∑ n ∈ feed1122_highFull N, eC ((b - a) * F γ n)‖ ≤
                (N : ℝ) * calE γ κ N ^ (-(5 / 6 : ℝ)) := by
  obtain ⟨δ₀, hδ₀, H⟩ := Feed1122p2S133w3.reduce γ h1 h2 (fun N => 3 * N / 4) (fun N => N)
    (fun N => by omega) (fun N => le_rfl) (leaf_theorem2_subblock_S133w3 γ h1 h2) (5 / 6)
    (by norm_num) (by norm_num) 2 (by norm_num)
    (fun _ κ N => 1 * (κ * Real.log N ^ (3 - 2 * γ)))
    (Feed1122p2S133w3.W_E γ h1 h2 1 (by norm_num) (by norm_num))
  refine ⟨δ₀, hδ₀, fun δ hδ hδl => ?_⟩
  obtain ⟨κ₀, hκ₀, K⟩ := H δ hδ hδl
  refine ⟨κ₀, hκ₀, fun κ hκ hκl => ?_⟩
  obtain ⟨N₀, hN⟩ := K κ hκ hκl
  refine ⟨N₀, fun N hN0 a ha b hb hoff => ?_⟩
  have hE1 : 1 ≤ calE γ κ N := by
    rw [LeanLab.ExceptionalSet.U1539.calE]
    exact Real.one_le_exp (mul_nonneg hκ.le (Real.rpow_nonneg (Real.log_natCast_nonneg N) _))
  have hE23 : calE γ κ N ^ (2 / 3 : ℝ) ≤ calE γ κ N := by
    have := Real.rpow_le_rpow_of_exponent_le hE1 (show (2 / 3 : ℝ) ≤ 1 by norm_num)
    simpa using this
  have hba : |b - a| ≤ 2 * calE γ κ N := by
    simp only [oddDomain, Set.mem_inter_iff, Set.mem_Icc] at ha hb
    rw [abs_le]
    constructor <;> linarith [ha.2.1, ha.2.2, hb.2.1, hb.2.2]
  have h0 := hoff 0 (by simp; positivity)
  simp only [Int.cast_zero, zero_div, sub_zero] at h0
  rw [feed1122_highFull, Feed1122p2S133w3.upper_block]
  refine hN N hN0 (b - a) h0 ?_
  simp only [one_mul]
  exact hba

/-- The split matches the parent statement exactly. -/
example : type_of% @leaf_feed1122_high_j0_full_block_small_split =
    type_of% @leaf_feed1122_high_j0_full_block_small := rfl

/-- `leaf_feed1122_high_j0_twisted_block_small`, statement verbatim, from the detector leaf
`leaf_parity_detector_S133w3` and the sub-block Theorem 2 leaf `leaf_theorem2_subblock_S133w3`. The
twist `(-1)^ν` is the even parity sum minus the odd parity sum, P0082 page 370 display 41; each
is bounded by the proved `Feed1122p2S133w3.parity_core` at the scale `2κ`, so with `ℰ^2` in place of
`ℰ`. The shifts with `|h| ≤ ℰ^(3/4)` are off the strips by hypothesis, the larger ones because
`|b - a| ≤ 2 ℰ^(2/3)`; the two bounds `N ℰ^(-5/3)` add up to at most `N ℰ^(-5/6)`. -/
theorem leaf_feed1122_high_j0_twisted_block_small_split (γ : ℝ) (h1 : 1 < γ) (h2 : γ < 3 / 2) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ < δ₀ →
      ∃ κ₀ : ℝ, 0 < κ₀ ∧ ∀ κ : ℝ, 0 < κ → κ ≤ κ₀ →
        ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
          ∀ a ∈ oddDomain (F γ N ^ (6 * δ)) (F γ N) (calE γ κ N),
            ∀ b ∈ oddDomain (F γ N ^ (6 * δ)) (F γ N) (calE γ κ N),
              (∀ h : ℤ, (|h| : ℝ) ≤ calE γ κ N ^ (3 / 4 : ℝ) →
                F γ N ^ (δ - 1) < |(b - a) - (h : ℝ) / 2|) →
              ‖∑ n ∈ feed1122_highFull N, eC ((b - a) * F γ n) * (-1 : ℂ) ^ (nu γ n)‖ ≤
                (N : ℝ) * calE γ κ N ^ (-(5 / 6 : ℝ)) := by
  obtain ⟨d0, hd0, P0⟩ := Feed1122p2S133w3.parity_core γ h1 h2 (fun N => 3 * N / 4) (fun N => N)
    (fun N => by omega) (fun N => le_rfl) (leaf_theorem2_subblock_S133w3 γ h1 h2)
    leaf_parity_detector_S133w3 0 (Or.inl rfl)
  obtain ⟨d1, hd1, P1⟩ := Feed1122p2S133w3.parity_core γ h1 h2 (fun N => 3 * N / 4) (fun N => N)
    (fun N => by omega) (fun N => le_rfl) (leaf_theorem2_subblock_S133w3 γ h1 h2)
    leaf_parity_detector_S133w3 1 (Or.inr rfl)
  obtain ⟨dR, hdR, R⟩ := Feed1122p2S133w3.reduce γ h1 h2 (fun N => 3 * N / 4) (fun N => N)
    (fun N => by omega) (fun N => le_rfl) (leaf_theorem2_subblock_S133w3 γ h1 h2) 2 (by norm_num)
    le_rfl 3 (by norm_num) (fun _ κ N => 1 * (κ * Real.log N ^ (3 - 2 * γ)))
    (Feed1122p2S133w3.W_E γ h1 h2 1 (by norm_num) (by norm_num))
  refine ⟨min (min d0 d1) (min dR 1), lt_min (lt_min hd0 hd1) (lt_min hdR one_pos),
    fun δ hδ hδl => ?_⟩
  have hδ0 : δ < d0 := lt_of_lt_of_le hδl ((min_le_left _ _).trans (min_le_left _ _))
  have hδ1 : δ < d1 := lt_of_lt_of_le hδl ((min_le_left _ _).trans (min_le_right _ _))
  have hδR : δ < dR := lt_of_lt_of_le hδl ((min_le_right _ _).trans (min_le_left _ _))
  have hδ1' : δ < 1 := lt_of_lt_of_le hδl ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨k0, hk0, Q0⟩ := P0 δ hδ hδ0
  obtain ⟨k1, hk1, Q1⟩ := P1 δ hδ hδ1
  obtain ⟨kR, hkR, QR⟩ := R δ hδ hδR
  refine ⟨min (min k0 k1) kR / 2, by positivity, fun κ hκ hκl => ?_⟩
  have hκ2 : 0 < 2 * κ := by linarith
  have m1 := min_le_left (min k0 k1) kR
  have m2 := min_le_right (min k0 k1) kR
  have m3 := min_le_left k0 k1
  have m4 := min_le_right k0 k1
  obtain ⟨M0, S0⟩ := Q0 (2 * κ) hκ2 (by linarith)
  obtain ⟨M1, S1⟩ := Q1 (2 * κ) hκ2 (by linarith)
  obtain ⟨MR, SR⟩ := QR (2 * κ) hκ2 (by linarith)
  obtain ⟨M2, hM2⟩ := Feed1122p2S133w3.eventually_le_log_rpow (3 - 2 * γ) (κ / 12) (Real.log 6)
    (by linarith) (by linarith)
  refine ⟨max (max (max M0 M1) MR) (max M2 3), fun N hN a ha b hb hoff => ?_⟩
  have hN0 : M0 ≤ N := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_left _ _)
    (le_max_left _ _))) hN
  have hN1 : M1 ≤ N := le_trans (le_trans (le_max_right _ _) (le_trans (le_max_left _ _)
    (le_max_left _ _))) hN
  have hNR : MR ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hN
  have hN2 : M2 ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hN
  have hN3 : 3 ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hN
  have hl := Feed1122p2S133w3.one_le_log hN3
  have hL0 : 0 ≤ Real.log N ^ (3 - 2 * γ) := Real.rpow_nonneg (by linarith) _
  set u : ℝ := κ * Real.log N ^ (3 - 2 * γ) with hudef
  have hu0 : 0 ≤ u := by rw [hudef]; positivity
  have hu12 : Real.log 6 ≤ u / 12 := by
    have := hM2 N hN2; rw [hudef]; linarith
  have h6 : 6 ≤ Real.exp (u / 12) := by
    calc (6 : ℝ) = Real.exp (Real.log 6) := (Real.exp_log (by norm_num)).symm
      _ ≤ Real.exp (u / 12) := Real.exp_le_exp.mpr hu12
  have r34 : calE γ κ N ^ (3 / 4 : ℝ) = Real.exp ((3 / 4) * u) := by
    rw [Feed1122p2S133w3.calE_rpow]
  have r23 : calE γ κ N ^ (2 / 3 : ℝ) = Real.exp ((2 / 3) * u) := by
    rw [Feed1122p2S133w3.calE_rpow]
  have hx1 : 1 ≤ Real.exp ((2 / 3) * u) := Real.one_le_exp (by positivity)
  have e3 : 6 * Real.exp ((2 / 3) * u) ≤ Real.exp ((3 / 4) * u) := by
    have : Real.exp ((3 / 4) * u) = Real.exp (u / 12) * Real.exp ((2 / 3) * u) := by
      rw [← Real.exp_add]; ring_nf
    rw [this]; exact mul_le_mul_of_nonneg_right h6 (Real.exp_pos _).le
  have e4 : Real.exp ((2 / 3) * u) ≤ Real.exp (2 * u) := Real.exp_le_exp.mpr (by linarith)
  have hba : |b - a| ≤ 2 * Real.exp ((2 / 3) * u) := by
    simp only [oddDomain, Set.mem_inter_iff, Set.mem_Icc] at ha hb
    rw [r23] at ha hb
    rw [abs_le]
    constructor <;> linarith [ha.2.1, ha.2.2, hb.2.1, hb.2.2]
  have hF1 : F γ N ^ (δ - 1) < 1 := by
    have hF : 1 < F γ N := by
      rw [LeanLab.ExceptionalSet.BrudernPerelli1998.F, ← Real.exp_zero]
      exact Real.exp_lt_exp.mpr (Real.rpow_pos_of_pos (by linarith) _)
    exact Real.rpow_lt_one_of_one_lt_of_neg hF (by linarith)
  have hE2 : calE γ (2 * κ) N = Real.exp (2 * u) := by
    rw [LeanLab.ExceptionalSet.U1539.calE, hudef]; ring_nf
  have hshift : ∀ h : ℤ, (|h| : ℝ) ≤ 2 * calE γ (2 * κ) N →
      ‖∑ n ∈ Finset.Ioc (3 * N / 4) N, eC (((b - a) - (h : ℝ) / 2) * F γ n)‖ ≤
        (N : ℝ) * calE γ (2 * κ) N ^ (-2 : ℝ) := by
    intro h hh
    have hcast : (|h| : ℝ) = |(h : ℝ)| := by simp [Int.cast_abs]
    have hh2 : |(h : ℝ) / 2| = |(h : ℝ)| / 2 := by rw [abs_div, abs_two]
    have htri : |(h : ℝ) / 2| ≤ |b - a| + |(b - a) - (h : ℝ) / 2| := by
      calc |(h : ℝ) / 2| = |(b - a) - ((b - a) - (h : ℝ) / 2)| := by ring_nf
        _ ≤ |b - a| + |(b - a) - (h : ℝ) / 2| := abs_sub _ _
    have htri2 : |(b - a) - (h : ℝ) / 2| ≤ |b - a| + |(h : ℝ) / 2| := abs_sub _ _
    refine SR N hNR ((b - a) - (h : ℝ) / 2) ?_ ?_
    · by_cases hs : (|h| : ℝ) ≤ calE γ κ N ^ (3 / 4 : ℝ)
      · exact hoff h hs
      · rw [not_le, r34] at hs
        rw [hcast] at hs
        have : 1 ≤ |(b - a) - (h : ℝ) / 2| := by linarith
        linarith
    · show |(b - a) - (h : ℝ) / 2| ≤ 3 * Real.exp (1 * ((2 * κ) * Real.log N ^ (3 - 2 * γ)))
      have hW : 1 * ((2 * κ) * Real.log N ^ (3 - 2 * γ)) = 2 * u := by rw [hudef]; ring
      rw [hW]
      rw [hE2, hcast] at hh
      linarith
  have hev := S0 N hN0 (b - a) (fun h hh => hshift h hh)
  have hod := S1 N hN1 (b - a) (fun h hh => hshift h hh)
  rw [feed1122_highFull, Feed1122p2S133w3.upper_block]
  have hodd : (Finset.Ioc (3 * N / 4) N).filter (fun n : ℕ => ¬ Even (⌊F γ (n : ℝ)⌋ + 0)) =
      (Finset.Ioc (3 * N / 4) N).filter (fun n : ℕ => Even (⌊F γ (n : ℝ)⌋ + 1)) := by
    ext n; simp only [Finset.mem_filter, add_zero, Int.even_add_one]
  have hid : ∑ n ∈ Finset.Ioc (3 * N / 4) N, eC ((b - a) * F γ n) * (-1 : ℂ) ^ (nu γ n) =
      ∑ n ∈ (Finset.Ioc (3 * N / 4) N).filter (fun n : ℕ => Even (⌊F γ (n : ℝ)⌋ + 0)),
        eC ((b - a) * F γ n) -
      ∑ n ∈ (Finset.Ioc (3 * N / 4) N).filter (fun n : ℕ => Even (⌊F γ (n : ℝ)⌋ + 1)),
        eC ((b - a) * F γ n) := by
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.Ioc (3 * N / 4) N)
      (fun n : ℕ => Even (⌊F γ (n : ℝ)⌋ + 0)), hodd]
    have hX : ∑ n ∈ (Finset.Ioc (3 * N / 4) N).filter (fun n : ℕ => Even (⌊F γ (n : ℝ)⌋ + 0)),
        eC ((b - a) * F γ n) * (-1 : ℂ) ^ (nu γ n) =
        ∑ n ∈ (Finset.Ioc (3 * N / 4) N).filter (fun n : ℕ => Even (⌊F γ (n : ℝ)⌋ + 0)),
          eC ((b - a) * F γ n) := by
      refine Finset.sum_congr rfl (fun n hn => ?_)
      rw [Finset.mem_filter, add_zero] at hn
      have hnu : nu γ n = ⌊F γ (n : ℝ)⌋ := rfl
      rw [hnu, hn.2.neg_one_zpow, mul_one]
    have hY : ∑ n ∈ (Finset.Ioc (3 * N / 4) N).filter (fun n : ℕ => Even (⌊F γ (n : ℝ)⌋ + 1)),
        eC ((b - a) * F γ n) * (-1 : ℂ) ^ (nu γ n) =
        -∑ n ∈ (Finset.Ioc (3 * N / 4) N).filter (fun n : ℕ => Even (⌊F γ (n : ℝ)⌋ + 1)),
          eC ((b - a) * F γ n) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl (fun n hn => ?_)
      rw [Finset.mem_filter, Int.even_add_one, Int.not_even_iff_odd] at hn
      have hnu : nu γ n = ⌊F γ (n : ℝ)⌋ := rfl
      rw [hnu, hn.2.neg_one_zpow]; ring
    rw [hX, hY]; ring
  rw [hid]
  have hc1 : calE γ (2 * κ) N ^ (-(5 / 6) : ℝ) = Real.exp (-(5 / 6) * (2 * u)) := by
    rw [hE2, ← Real.exp_mul]; ring_nf
  have hc2 : calE γ κ N ^ (-(5 / 6 : ℝ)) = Real.exp (-(5 / 6) * u) := by
    rw [Feed1122p2S133w3.calE_rpow]
  rw [hc1] at hev hod
  rw [hc2]
  have hfin : 2 * Real.exp (-(5 / 6) * (2 * u)) ≤ Real.exp (-(5 / 6) * u) := by
    have hsplit : Real.exp (-(5 / 6) * u) = Real.exp ((5 / 6) * u) * Real.exp (-(5 / 6) * (2 * u)) := by
      rw [← Real.exp_add]; ring_nf
    rw [hsplit]
    have h2 : 2 ≤ Real.exp ((5 / 6) * u) := by
      have : Real.exp (u / 12) ≤ Real.exp ((5 / 6) * u) := Real.exp_le_exp.mpr (by linarith)
      linarith
    exact mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
  have hNn : (0 : ℝ) ≤ N := Nat.cast_nonneg _
  calc _ ≤ ‖∑ n ∈ (Finset.Ioc (3 * N / 4) N).filter (fun n : ℕ => Even (⌊F γ (n : ℝ)⌋ + 0)),
        eC ((b - a) * F γ n)‖ +
      ‖∑ n ∈ (Finset.Ioc (3 * N / 4) N).filter (fun n : ℕ => Even (⌊F γ (n : ℝ)⌋ + 1)),
        eC ((b - a) * F γ n)‖ := norm_sub_le _ _
    _ ≤ (N : ℝ) * Real.exp (-(5 / 6) * (2 * u)) + (N : ℝ) * Real.exp (-(5 / 6) * (2 * u)) :=
        add_le_add hev hod
    _ = (N : ℝ) * (2 * Real.exp (-(5 / 6) * (2 * u))) := by ring
    _ ≤ (N : ℝ) * Real.exp (-(5 / 6) * u) := mul_le_mul_of_nonneg_left hfin hNn

/-- The split matches the parent statement exactly. -/
example : type_of% @leaf_feed1122_high_j0_twisted_block_small_split =
    type_of% @leaf_feed1122_high_j0_twisted_block_small := rfl

#print axioms Feed1122p2S133w3.parity_core
#print axioms Feed1122p2S133w3.reduce
#print axioms Feed1122p2S133w3.parity_absorb

end LeanLab.ExceptionalSet.Decomp553b
