import LeanLab.ExceptionalSet.Feed1122_high_j0_large_phase_strip
import LeanLab.ExceptionalSet.SPLIT_leaf_interval_majorant524

/-!
Burst burst-20261122, session S133, wave 13, proving the HARD leaves. Split of `feed1122_high_j0_theorem2_block` and `feed1122_high_j0_parity_removal` of `Feed1122_high_j0_large_phase_strip.lean`.

Source: P0082, J. Brüdern and A. Perelli, Goldbach numbers in sparse sequences, Ann. Inst.
Fourier 48 (1998), section 7 page 370, the proof of Lemma 9, displays 40 and 41, and
Theorem 2 on page 354 with its proof from Karacuba's Lemma 10 on page 370.

Every split theorem below has the statement of its parent verbatim, checked by `type_of%`, and
its proof uses only these new leaves:
* `leaf_parity_detector_S133hj0`, MEDIUM: display 40 in majorant form, a statement about one real
  variable. The indicator of `[x]` even has a trigonometric approximant of period `2` and degree
  `H` with bounded coefficients, whose error is majorized by a real trigonometric polynomial of
  period `1` with mean at most `C/H`. Selberg's polynomials give it with `C = 2`, Vaaler, Bull.
  Amer. Math. Soc. 12 (1985), Theorem 6; Montgomery, Ten Lectures, chapter 1.
* `leaf_theorem2_subblock_S133hj0`, HARD, cited: Theorem 2 of page 354 for the plain sum over any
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

private lemma eC_add_t (a b : ℝ) : eC (a + b) = eC a * eC b := by
  simp only [LeanLab.ExceptionalSet.U1539.eC, ← Complex.exp_add]
  congr 1
  push_cast
  ring

private lemma eC_one_half_t : eC (1 / 2) = -1 := by
  simp only [LeanLab.ExceptionalSet.U1539.eC]
  rw [show (2 * (π : ℂ) * Complex.I * ((1 / 2 : ℝ) : ℂ)) = (π : ℂ) * Complex.I by
    push_cast; ring]
  exact Complex.exp_pi_mul_I

private lemma eC_half_nat_t (h : ℕ) : eC ((h : ℝ) / 2) = (-1 : ℂ) ^ h := by
  induction h with
  | zero => simp [LeanLab.ExceptionalSet.U1539.eC]
  | succ n ih =>
      rw [Nat.cast_succ]
      have : ((n : ℝ) + 1) / 2 = (n : ℝ) / 2 + 1 / 2 := by ring
      rw [this, eC_add_t, ih, eC_one_half_t, pow_succ]

private lemma eC_shift_half_t (h : ℕ) (x : ℝ) :
    eC ((h : ℝ) * ((x + 1) / 2)) =
      (if Odd h then (-1 : ℂ) else 1) * eC ((h : ℝ) * (x / 2)) := by
  have h1 : (h : ℝ) * ((x + 1) / 2) = (h : ℝ) * (x / 2) + (h : ℝ) / 2 := by ring
  rw [h1, eC_add_t, eC_half_nat_t]
  by_cases ho : Odd h
  · rw [if_pos ho, ho.neg_one_pow]; ring
  · rw [if_neg ho, (Nat.not_odd_iff_even.mp ho).neg_one_pow]; ring

private lemma sum_Icc_symm_t (f : ℤ → ℂ) (H : ℕ) :
    ∑ h ∈ Finset.Icc (-(H : ℤ)) (H : ℤ), f h =
      f 0 + ∑ h ∈ Finset.Icc (1 : ℕ) H, (f (h : ℤ) + f (-(h : ℤ))) := by
  induction H with
  | zero => simp
  | succ n ih =>
      push_cast
      have hset : Finset.Icc (-((n : ℤ) + 1)) ((n : ℤ) + 1)
          = insert (-((n : ℤ) + 1)) (insert ((n : ℤ) + 1) (Finset.Icc (-(n : ℤ)) (n : ℤ))) := by
        ext h
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      have h1 : -((n : ℤ) + 1) ∉ insert ((n : ℤ) + 1) (Finset.Icc (-(n : ℤ)) (n : ℤ)) := by
        simp only [Finset.mem_insert, Finset.mem_Icc]
        omega
      have h2 : ((n : ℤ) + 1) ∉ Finset.Icc (-(n : ℤ)) (n : ℤ) := by
        simp only [Finset.mem_Icc]; omega
      rw [hset, Finset.sum_insert h1, Finset.sum_insert h2, ih]
      rw [Finset.sum_Icc_succ_top (a := 1) (b := n) (by omega)]
      push_cast
      ring

private lemma even_floor_iff_fract_half_t (x : ℝ) : Even ⌊x⌋ ↔ Int.fract (x / 2) < 1 / 2 := by
  set r := Int.fract (x / 2) with hr
  have hr0 : 0 ≤ r := Int.fract_nonneg _
  have hr1 : r < 1 := Int.fract_lt_one _
  have hfx : ((⌊x / 2⌋ : ℤ) : ℝ) + r = x / 2 := Int.floor_add_fract (x / 2)
  have hx : x = ((2 * ⌊x / 2⌋ : ℤ) : ℝ) + 2 * r := by
    push_cast
    linarith
  have hfloor : ⌊x⌋ = 2 * ⌊x / 2⌋ + (if r < 1 / 2 then (0 : ℤ) else 1) := by
    conv_lhs => rw [hx]
    rw [Int.floor_intCast_add]
    congr 1
    split_ifs with h
    · rw [Int.floor_eq_iff]
      constructor
      · push_cast; linarith
      · push_cast; linarith
    · have hge : (1 : ℝ) ≤ 2 * r := by linarith
      rw [Int.floor_eq_iff]
      constructor
      · push_cast; linarith
      · push_cast; linarith
  rcases lt_or_ge r (1 / 2) with h | h
  · rw [hfloor, if_pos h]
    constructor
    · intro _; exact h
    · intro _; exact ⟨⌊x / 2⌋, by ring⟩
  · rw [hfloor, if_neg (not_lt.mpr h)]
    constructor
    · rintro ⟨k, hk⟩
      omega
    · intro hc; exact absurd hc (not_lt.mpr h)


private lemma conj_eC_t (θ : ℝ) : (starRingEnd ℂ) (eC θ) = eC (-θ) := by
  have h1 : eC θ = Complex.exp (((2 * π * θ : ℝ) : ℂ) * Complex.I) := by
    simp only [LeanLab.ExceptionalSet.U1539.eC]
    congr 1
    push_cast
    ring
  have h2 : eC (-θ) = Complex.exp (((-(2 * π * θ) : ℝ) : ℂ) * Complex.I) := by
    simp only [LeanLab.ExceptionalSet.U1539.eC]
    congr 1
    push_cast
    ring
  rw [h1, h2, ← Complex.exp_conj]
  congr 1
  rw [map_mul, Complex.conj_ofReal, Complex.conj_I, Complex.ofReal_neg]
  ring

private lemma re_ofReal_mul_t (r : ℝ) (z : ℂ) : ((r : ℂ) * z).re = r * z.re :=
  Complex.re_ofReal_mul r z

private lemma re_pair_t (c w : ℂ) :
    (starRingEnd ℂ) c / 2 * (starRingEnd ℂ) w + c / 2 * w = ((c * w).re : ℂ) := by
  rw [Complex.re_eq_add_conj, map_mul]
  ring

private lemma one_sub_neg_one_pow_t (h : ℕ) : (1 - (-1:ℝ)^h) = if Odd h then 2 else 0 := by
  by_cases ho : Odd h
  · rw [if_pos ho, ho.neg_one_pow]; norm_num
  · rw [if_neg ho, (Nat.not_odd_iff_even.mp ho).neg_one_pow]; norm_num

private lemma one_add_neg_one_pow_t (h : ℕ) : (1 + (-1:ℝ)^h) = if Even h then 2 else 0 := by
  by_cases he : Even h
  · rw [if_pos he, he.neg_one_pow]; norm_num
  · rw [if_neg he, (Nat.not_even_iff_odd.mp he).neg_one_pow]; norm_num

private lemma re_ite_sum_t (c : ℕ → ℂ) (H : ℕ) (x : ℝ) (P : ℕ → Prop) [DecidablePred P] :
    (∑ h ∈ Finset.Icc (1:ℕ) H, (if P h then c h * eC ((h:ℝ) * (x/2)) else 0)).re
      = ∑ h ∈ Finset.Icc (1:ℕ) H, (if P h then (c h * eC ((h:ℝ) * (x/2))).re else 0) := by
  rw [Complex.re_sum]
  exact Finset.sum_congr rfl (fun h _ => by by_cases hp : P h <;> simp [hp])

private lemma even_reindex_t (c : ℕ → ℂ) (H : ℕ) (x : ℝ) :
    ∑ h ∈ (Finset.Icc (1:ℕ) H).filter Even, c h * eC ((h:ℝ) * (x/2))
      = ∑ k ∈ Finset.Icc (1:ℕ) H, (if 1 ≤ k ∧ 2 * k ≤ H then c (2*k) * eC ((k:ℝ) * x) else 0) := by
  have himg : (Finset.Icc (1 : ℕ) H).filter Even =
      ((Finset.Icc (1 : ℕ) H).filter (fun k => 2 * k ≤ H)).image (fun k => 2 * k) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image]
    constructor
    · rintro ⟨⟨h1, h2⟩, ⟨k, hk⟩⟩
      exact ⟨k, ⟨⟨by omega, by omega⟩, by omega⟩, by omega⟩
    · rintro ⟨k, ⟨⟨h1, h2⟩, h3⟩, rfl⟩
      exact ⟨⟨by omega, h3⟩, ⟨k, by ring⟩⟩
  rw [himg, Finset.sum_image (fun a _ b _ hab => by omega), Finset.sum_filter]
  refine Finset.sum_congr rfl (fun k hk => ?_)
  rw [Finset.mem_Icc] at hk
  by_cases hc2 : 2 * k ≤ H
  · rw [if_pos hc2, if_pos ⟨hk.1, hc2⟩]
    rw [show (((2*k : ℕ)):ℝ) * (x/2) = (k:ℝ) * x by push_cast; ring]
  · rw [if_neg hc2, if_neg (fun h => hc2 h.2)]


private lemma odd_intCast_of_odd {h : ℕ} (ho : Odd h) : Odd ((h:ℤ)) := by
  obtain ⟨k, hk⟩ := ho
  exact ⟨(k:ℤ), by push_cast; omega⟩

private lemma odd_of_odd_intCast {h : ℕ} (ho : Odd ((h:ℤ))) : Odd h := by
  obtain ⟨k, hk⟩ := ho
  have hk0 : 0 ≤ k := by omega
  refine ⟨k.toNat, ?_⟩
  omega

/-- LEAF: P0082 page 370, display 40, the smoothed periodic detector of the parity of `[x]`,
in majorant form. Class MEDIUM. There is `C` such that for every `H ≥ 1` there are coefficients
`a h`, `|h| ≤ H`, and `q₀`, `b k`, `1 ≤ k ≤ H`, all bounded by `C`, with `q₀ ≤ C / H`, such that
for every real `x` the indicator of `[x]` even differs from
`P(x) = Σ_{|h| ≤ H} a h e(-h x / 2)` by at most `q₀ + Re Σ_{1 ≤ k ≤ H} b k e(k x)`.
Selberg's polynomials for the interval `[0, 1/2)` modulo `1` in the variable `x/2` give this
with `C = 2`: their difference is `(F_H(x/2) + F_H(x/2 - 1/2))/(H + 1)` with `F_H` the Fejér
kernel, which contains only the even frequencies, Vaaler 1985 Theorem 6. -/
theorem leaf_parity_detector_S133hj0 :
    ∃ C : ℝ, 0 < C ∧ ∀ H : ℕ, 1 ≤ H →
      ∃ (a : ℤ → ℂ) (q₀ : ℝ) (b : ℕ → ℂ),
        (∀ h, ‖a h‖ ≤ C) ∧ 0 ≤ q₀ ∧ q₀ ≤ C / H ∧ (∀ k, ‖b k‖ ≤ C) ∧
        ∀ x : ℝ,
          ‖(if Even ⌊x⌋ then (1 : ℂ) else 0) -
              ∑ h ∈ Finset.Icc (-(H : ℤ)) H, a h * eC (-((h : ℝ) / 2) * x)‖ ≤
            q₀ + (∑ k ∈ Finset.Icc (1 : ℕ) H, b k * eC ((k : ℝ) * x)).re := by
  refine ⟨16, by norm_num, fun H hH => ?_⟩
  by_cases hbig : 8 ≤ H
  · have hH8 : 8 ≤ H := by omega
    have hHr : (8:ℝ) ≤ (H:ℝ) := by exact_mod_cast hH8
    have hHpos : (0:ℝ) < (H:ℝ) := by linarith
    have hHp1 : (0:ℝ) < (H:ℝ) + 1 := by linarith
    have hC1 : (1:ℝ)/2 - 0 + 4/((H:ℝ)+1) < 1 := by
      have h4 : 4/((H:ℝ)+1) < 1/2 := by
        rw [div_lt_iff₀ hHp1]
        nlinarith
      linarith
    obtain ⟨c₀, c, hc₀, hc, hmaj⟩ :=
      LeanLab.ExceptionalSet.Decomp524a.leaf_majorant_large_width524 0 (1/2) (by norm_num) le_rfl
        (by norm_num) H (by omega) (by norm_num) hC1
    set A : ℝ → ℝ := fun x => c₀ + (∑ h ∈ Finset.Icc (1:ℕ) H, c h * eC ((h:ℝ) * (x/2))).re with hAdef
    have hmajA : ∀ x : ℝ, (if Int.fract (x/2) < 1/2 then (1:ℝ) else 0) ≤ A x := by
      intro x
      rw [hAdef]
      by_cases hc2 : Int.fract (x/2) < 1/2
      · rw [if_pos hc2]
        have h := hmaj (x/2)
        rw [if_pos ⟨Int.fract_nonneg _, hc2⟩] at h
        exact h
      · rw [if_neg hc2]
        have h := hmaj (x/2)
        rw [if_neg (fun hh => hc2 hh.2)] at h
        exact h
    have hA0 : ∀ x : ℝ, 0 ≤ A x := by
      intro x
      have h := hmajA x
      split_ifs at h
      · linarith
      · exact h
    have hAind : ∀ x : ℝ, (if Even ⌊x⌋ then (1:ℝ) else 0) ≤ A x := by
      intro x
      by_cases he : Even ⌊x⌋
      · have hlt : Int.fract (x/2) < 1/2 := (even_floor_iff_fract_half_t x).mp he
        rw [if_pos he]
        have := hmajA x
        rw [if_pos hlt] at this
        exact this
      · rw [if_neg he]; exact hA0 x
    have hAind' : ∀ x : ℝ, 1 - (if Even ⌊x⌋ then (1:ℝ) else 0) ≤ A (x+1) := by
      intro x
      by_cases he : Even ⌊x⌋
      · rw [if_pos he]; have := hA0 (x+1); linarith
      · rw [if_neg he]
        have he1 : Even ⌊x + 1⌋ := by
          rw [Int.floor_add_one, Int.even_add_one]
          exact he
        have := hAind (x+1)
        rw [if_pos he1] at this
        linarith
    have hshift : ∀ x : ℝ, (∑ h ∈ Finset.Icc (1:ℕ) H, c h * eC ((h:ℝ) * ((x+1)/2)))
        = ∑ h ∈ Finset.Icc (1:ℕ) H,
            (if Odd h then -(c h * eC ((h:ℝ) * (x/2))) else c h * eC ((h:ℝ) * (x/2))) := by
      intro x
      refine Finset.sum_congr rfl (fun h _ => ?_)
      rw [eC_shift_half_t]
      by_cases ho : Odd h
      · rw [if_pos ho, if_pos ho]; ring
      · rw [if_neg ho, if_neg ho]; ring
    have hP : ∀ x : ℝ, A x - A (x+1) =
        2 * (∑ h ∈ Finset.Icc (1:ℕ) H, (if Odd h then c h * eC ((h:ℝ) * (x/2)) else 0)).re := by
      intro x
      have hs := hshift x
      have hstep : (∑ h ∈ Finset.Icc (1:ℕ) H, c h * eC ((h:ℝ) * (x/2))).re
            - (∑ h ∈ Finset.Icc (1:ℕ) H,
                (if Odd h then -(c h * eC ((h:ℝ) * (x/2))) else c h * eC ((h:ℝ) * (x/2)))).re
          = 2 * (∑ h ∈ Finset.Icc (1:ℕ) H, (if Odd h then c h * eC ((h:ℝ) * (x/2)) else 0)).re := by
        rw [Complex.re_sum, Complex.re_sum, Complex.re_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]
        refine Finset.sum_congr rfl (fun h _ => ?_)
        by_cases ho : Odd h
        · simp only [if_pos ho, Complex.neg_re, Complex.zero_re]; ring
        · simp only [if_neg ho, Complex.zero_re]; ring
      simp only [hAdef]
      rw [hs]
      linarith [hstep]
    have hLam : ∀ x : ℝ, A x + A (x+1) - 1 = 2 * (c₀ - 1/2) +
        2 * (∑ h ∈ Finset.Icc (1:ℕ) H, (if Even h then c h * eC ((h:ℝ) * (x/2)) else 0)).re := by
      intro x
      have hs := hshift x
      have hstep : (∑ h ∈ Finset.Icc (1:ℕ) H, c h * eC ((h:ℝ) * (x/2))).re
            + (∑ h ∈ Finset.Icc (1:ℕ) H,
                (if Odd h then -(c h * eC ((h:ℝ) * (x/2))) else c h * eC ((h:ℝ) * (x/2)))).re
          = 2 * (∑ h ∈ Finset.Icc (1:ℕ) H, (if Even h then c h * eC ((h:ℝ) * (x/2)) else 0)).re := by
        rw [Complex.re_sum, Complex.re_sum, Complex.re_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
        refine Finset.sum_congr rfl (fun h _ => ?_)
        by_cases he : Even h
        · simp only [if_neg (Nat.not_odd_iff_even.mpr he), if_pos he, Complex.zero_re]; ring
        · have ho : Odd h := Nat.not_even_iff_odd.mp he
          simp only [if_pos ho, if_neg he, Complex.neg_re, Complex.zero_re]; ring
      simp only [hAdef]
      rw [hs]
      linarith [hstep]
    set a : ℤ → ℂ := fun m => if 1 ≤ m.natAbs ∧ m.natAbs ≤ H ∧ Odd m.natAbs then
        (if 0 < m then (starRingEnd ℂ) (c m.natAbs) / 2 else c m.natAbs / 2)
        else if m = 0 then (1/2 : ℂ) else 0 with hadef
    set b : ℕ → ℂ := fun k => if 1 ≤ k ∧ 2 * k ≤ H then c (2*k) else 0 with hbdef
    set q₀ : ℝ := max (c₀ - 1/2) 0 with hqdef
    have ha_bound : ∀ m : ℤ, ‖a m‖ ≤ 16 := by
      intro m
      rw [hadef]
      dsimp only
      by_cases hcond : 1 ≤ m.natAbs ∧ m.natAbs ≤ H ∧ Odd m.natAbs
      · rw [if_pos hcond]
        have hn1 : 1 ≤ m.natAbs := hcond.1
        have hn2 : m.natAbs ≤ H := hcond.2.1
        have hb := hc m.natAbs (by simp only [Finset.mem_Icc]; exact ⟨hn1, hn2⟩)
        have hn1r : (1:ℝ) ≤ (m.natAbs:ℝ) := by exact_mod_cast hn1
        have hposn : (0:ℝ) < (m.natAbs:ℝ) := by linarith
        have h4 : ‖c m.natAbs‖ ≤ 4 := by
          refine hb.trans ?_
          rw [div_le_iff₀ hposn]
          nlinarith
        by_cases hpos : 0 < m
        · rw [if_pos hpos]
          rw [norm_div, Complex.norm_conj]
          have h2n : ‖(2:ℂ)‖ = 2 := by norm_num
          rw [h2n]
          linarith
        · rw [if_neg hpos]
          rw [norm_div]
          have h2n : ‖(2:ℂ)‖ = 2 := by norm_num
          rw [h2n]
          linarith
      · rw [if_neg hcond]
        by_cases hzero : m = 0
        · rw [if_pos hzero]; norm_num
        · rw [if_neg hzero]; simp
    have hb_bound : ∀ k : ℕ, ‖b k‖ ≤ 16 := by
      intro k
      rw [hbdef]
      dsimp only
      by_cases hk : 1 ≤ k ∧ 2 * k ≤ H
      · rw [if_pos hk]
        have hb := hc (2*k) (by simp only [Finset.mem_Icc]; exact ⟨by omega, hk.2⟩)
        have hkpos : (0:ℝ) < ((2*k : ℕ) : ℝ) := by
          have : 0 < 2 * k := by omega
          exact_mod_cast this
        have h4 : ‖c (2*k)‖ ≤ 4 := by
          refine hb.trans ?_
          rw [div_le_iff₀ hkpos]
          have h1 : (1:ℝ) ≤ ((2*k : ℕ) : ℝ) := by
            have : 1 ≤ 2 * k := by omega
            exact_mod_cast this
          nlinarith
        linarith
      · rw [if_neg hk]; simp
    refine ⟨a, q₀, b, ha_bound, ?_, ?_, hb_bound, ?_⟩
    · rw [hqdef]; exact le_max_right _ _
    · rw [hqdef]
      refine max_le ?_ ?_
      · refine (show c₀ - 1/2 ≤ 4/((H:ℝ)+1) by linarith).trans ?_
        rw [div_le_div_iff₀ hHp1 hHpos]
        nlinarith
      · positivity
    · intro x
      have hkey : |(if Even ⌊x⌋ then (1:ℝ) else 0) - ((1/2 : ℝ) + (A x - A (x+1)) / 2)|
          ≤ (A x + A (x+1) - 1) / 2 := by
        have h1 := hAind x
        have h2 := hAind' x
        rw [abs_le]
        constructor <;> linarith
      set F : ℤ → ℂ := fun m => a m * eC (-((m:ℝ)/2) * x) with hFdef
      have hAsum : (∑ h ∈ Finset.Icc (-(H:ℤ)) (H:ℤ), a h * eC (-((h:ℝ)/2) * x))
          = (((1/2 : ℝ) + (A x - A (x+1)) / 2 : ℝ) : ℂ) := by
        have hrw : (∑ h ∈ Finset.Icc (-(H:ℤ)) (H:ℤ), a h * eC (-((h:ℝ)/2) * x))
            = ∑ h ∈ Finset.Icc (-(H:ℤ)) (H:ℤ), F h := rfl
        rw [hrw, sum_Icc_symm_t F H]
        have hF0 : F 0 = (1/2 : ℂ) := by
          rw [hFdef]; dsimp only
          rw [hadef]; dsimp only
          norm_num [LeanLab.ExceptionalSet.U1539.eC]
        rw [hF0]
        have hterm : ∀ h ∈ Finset.Icc (1:ℕ) H,
            F (h:ℤ) + F (-(h:ℤ)) = ((if Odd h then c h * eC ((h:ℝ) * (x/2)) else 0).re : ℂ) := by
          intro h hh
          rw [Finset.mem_Icc] at hh
          obtain ⟨h1, h2⟩ := hh
          have hna1 : ((h:ℤ)).natAbs = h := by omega
          have hna2 : (-(h:ℤ)).natAbs = h := by omega
          by_cases ho : Odd h
          · have hc1 : 1 ≤ ((h:ℤ)).natAbs ∧ ((h:ℤ)).natAbs ≤ H ∧ Odd ((h:ℤ)).natAbs := by
              rw [hna1]; exact ⟨h1, h2, ho⟩
            have hc2 : 1 ≤ (-(h:ℤ)).natAbs ∧ (-(h:ℤ)).natAbs ≤ H ∧ Odd (-(h:ℤ)).natAbs := by
              rw [hna2]; exact ⟨h1, h2, ho⟩
            have hpos : (0:ℤ) < (h:ℤ) := by omega
            have hnpos : ¬ (0:ℤ) < -(h:ℤ) := by omega
            have ha1 : a (h:ℤ) = (starRingEnd ℂ) (c h) / 2 := by
              rw [hadef]; dsimp only
              rw [if_pos hc1, if_pos hpos]
              simp only [hna1]
            have ha2 : a (-(h:ℤ)) = c h / 2 := by
              rw [hadef]; dsimp only
              rw [if_pos hc2, if_neg hnpos]
              simp only [hna2]
            rw [hFdef]; dsimp only
            rw [ha1, ha2, if_pos ho]
            push_cast
            have e1 : eC (-((h:ℝ)/2) * x) = (starRingEnd ℂ) (eC ((h:ℝ) * (x/2))) := by
              rw [conj_eC_t]; congr 1; ring
            have e2 : eC (-(-(h:ℝ)/2) * x) = eC ((h:ℝ) * (x/2)) := by
              congr 1; ring
            rw [e1, e2]
            exact re_pair_t (c h) (eC ((h:ℝ) * (x/2)))
          · have hno1 : ¬ Odd ((h:ℤ)) := fun hh' => ho (odd_of_odd_intCast hh')
            have hne : (h:ℤ) ≠ 0 := by omega
            have hne2 : (-(h:ℤ)) ≠ 0 := by omega
            have ha1 : a (h:ℤ) = 0 := by
              rw [hadef]; dsimp only
              rw [if_neg (fun hc => hno1 (odd_intCast_of_odd (by rw [← hna1]; exact hc.2.2)))]
              exact if_neg hne
            have ha2 : a (-(h:ℤ)) = 0 := by
              rw [hadef]; dsimp only
              rw [if_neg (fun hc => hno1 (odd_intCast_of_odd (by rw [← hna2]; exact hc.2.2)))]
              exact if_neg hne2
            rw [hFdef]; dsimp only
            rw [ha1, ha2, if_neg ho]
            simp
        have hS : (∑ h ∈ Finset.Icc (1:ℕ) H,
              ((if Odd h then c h * eC ((h:ℝ) * (x/2)) else 0)).re) = (A x - A (x+1)) / 2 := by
          have hp := hP x
          rw [Complex.re_sum] at hp
          linarith
        rw [Finset.sum_congr rfl hterm, ← Complex.ofReal_sum, hS]
        push_cast
        ring
      have hb_re : (∑ k ∈ Finset.Icc (1:ℕ) H, b k * eC ((k:ℝ) * x)).re
          = (A x + A (x+1) - 1)/2 - (c₀ - 1/2) := by
        have hl := hLam x
        have hbw : ∀ k ∈ Finset.Icc (1:ℕ) H, b k * eC ((k:ℝ) * x)
            = (if 1 ≤ k ∧ 2*k ≤ H then c (2*k) * eC ((k:ℝ)*x) else 0) := by
          intro k hk
          rw [hbdef]
          dsimp only
          by_cases hc2 : 1 ≤ k ∧ 2 * k ≤ H
          · rw [if_pos hc2, if_pos hc2]
          · rw [if_neg hc2, if_neg hc2]; simp
        have h2 : (∑ h ∈ Finset.Icc (1:ℕ) H, (if Even h then c h * eC ((h:ℝ) * (x/2)) else 0))
            = ∑ h ∈ (Finset.Icc (1:ℕ) H).filter Even, c h * eC ((h:ℝ) * (x/2)) := by
          rw [Finset.sum_filter]
        have hE1 : (∑ k ∈ Finset.Icc (1:ℕ) H, b k * eC ((k:ℝ) * x)).re
            = (∑ h ∈ Finset.Icc (1:ℕ) H, (if Even h then c h * eC ((h:ℝ) * (x/2)) else 0)).re := by
          rw [Finset.sum_congr rfl hbw, ← even_reindex_t c H x, h2]
        rw [hE1]
        linarith
      have hmain : |(if Even ⌊x⌋ then (1:ℝ) else 0) - ((1/2 : ℝ) + (A x - A (x+1)) / 2)|
          ≤ q₀ + (∑ k ∈ Finset.Icc (1:ℕ) H, b k * eC ((k:ℝ) * x)).re := by
        have hqle : c₀ - 1/2 ≤ q₀ := by rw [hqdef]; exact le_max_left _ _
        have h2 := hkey
        rw [hb_re]
        linarith
      have hnorm : ‖(if Even ⌊x⌋ then (1:ℂ) else 0)
            - (((1/2 : ℝ) + (A x - A (x+1)) / 2 : ℝ) : ℂ)‖
          = |(if Even ⌊x⌋ then (1:ℝ) else 0) - ((1/2 : ℝ) + (A x - A (x+1)) / 2)| := by
        have harg : (if Even ⌊x⌋ then (1:ℂ) else 0)
            - (((1/2 : ℝ) + (A x - A (x+1)) / 2 : ℝ) : ℂ)
            = (((if Even ⌊x⌋ then (1:ℝ) else 0) - ((1/2 : ℝ) + (A x - A (x+1)) / 2) : ℝ) : ℂ) := by
          push_cast
          split_ifs <;> simp
        rw [harg, Complex.norm_real, Real.norm_eq_abs]
      rw [hAsum, hnorm]
      exact hmain

  · have hsmall : H ≤ 7 := by omega
    refine ⟨fun _ => 0, 1, fun _ => 0, fun h => by simp, by norm_num, ?_, fun k => by simp, ?_⟩
    · rw [le_div_iff₀ (by exact_mod_cast (show 0 < H by omega))]
      have h7 : (H:ℝ) ≤ 7 := by exact_mod_cast hsmall
      nlinarith
    · intro x
      have hle : ‖(if Even ⌊x⌋ then (1:ℂ) else 0) -
          ∑ h ∈ Finset.Icc (-(H:ℤ)) (H:ℤ), (0:ℂ) * eC (-((h:ℝ)/2) * x)‖ ≤ 1 := by
        simp only [zero_mul, Finset.sum_const_zero, sub_zero]
        split_ifs <;> simp
      simpa using hle

/-- LEAF: P0082 Theorem 2 on page 354, from Karacuba's Lemma 10 on page 370, in the
sub-block form used on page 370 after display 41. Class HARD, a cited analytic theorem.
For `1 < γ < 3/2`, `0 < c < 1` and `0 < C' < γ - 1` there are `κ' > 0` and `A ≥ 0` such that
for every `N ≥ 1`, every sub-interval `(u, v]` of `(N/2, N]` and every `α` with
`F(N)^(-c) ≤ |α| ≤ F(N)^C'`, the sum `Σ_{u < n ≤ v} e(α F(n))` is at most
`A N exp(-κ' (log N)^(3 - 2γ))`. -/
theorem leaf_theorem2_subblock_S133hj0 (γ : ℝ) (h1 : 1 < γ) (h2 : γ < 3 / 2) :
    ∀ c C' : ℝ, 0 < c → c < 1 → 0 < C' → C' < γ - 1 →
      ∃ κ' A : ℝ, 0 < κ' ∧ 0 ≤ A ∧ ∀ N : ℕ, 1 ≤ N → ∀ u v : ℕ, N / 2 ≤ u → v ≤ N →
        ∀ α : ℝ, F γ N ^ (-c) ≤ |α| → |α| ≤ F γ N ^ C' →
          ‖∑ n ∈ Finset.Ioc u v, eC (α * F γ n)‖ ≤
            A * N * Real.exp (-κ' * Real.log N ^ (3 - 2 * γ)) := by
  sorry

namespace Feed1122p2S133hj0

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

end Feed1122p2S133hj0

namespace Feed1122p2S133hj0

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

end Feed1122p2S133hj0

namespace Feed1122p2S133hj0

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

end Feed1122p2S133hj0

namespace Feed1122p2S133hj0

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

end Feed1122p2S133hj0

/-- `feed1122_high_j0_theorem2_block`, statement verbatim, from the sub-block Theorem 2 leaf
`leaf_theorem2_subblock_S133hj0` and the proved bookkeeping `Feed1122p2S133hj0.reduce`. -/
theorem feed1122_high_j0_theorem2_block_split (γ : ℝ) (h1 : 1 < γ) (h2 : γ < 3 / 2) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ < δ₀ →
      ∃ κ₀ : ℝ, 0 < κ₀ ∧ ∀ κ : ℝ, 0 < κ → κ ≤ κ₀ →
        ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ β : ℝ,
          F γ N ^ (δ - 1) < |β| → |β| ≤ 2 * F γ N ^ δ →
            ‖∑ n ∈ (Finset.Ioc (N / 2) N).filter (fun n => ¬ n ≤ 3 * N / 4),
                eC (β * F γ n)‖ ≤ (N : ℝ) * calE γ κ N ^ (-2 : ℝ) := by
  obtain ⟨δ₀, hδ₀, H⟩ := Feed1122p2S133hj0.reduce γ h1 h2 (fun N => 3 * N / 4) (fun N => N)
    (fun N => by omega) (fun N => le_rfl) (leaf_theorem2_subblock_S133hj0 γ h1 h2) 2 (by norm_num)
    le_rfl 2 (by norm_num) (fun δ _ N => δ * Real.log N ^ γ) (Feed1122p2S133hj0.W_F γ h1)
  refine ⟨δ₀, hδ₀, fun δ hδ hδl => ?_⟩
  obtain ⟨κ₀, hκ₀, K⟩ := H δ hδ hδl
  refine ⟨κ₀, hκ₀, fun κ hκ hκl => ?_⟩
  obtain ⟨N₀, hN⟩ := K κ hκ hκl
  refine ⟨N₀, fun N hN0 β hlo hhi => ?_⟩
  rw [Feed1122p2S133hj0.upper_block]
  refine hN N hN0 β hlo ?_
  rw [← Feed1122p2S133hj0.F_rpow]
  exact hhi

/-- The split matches the parent statement exactly. -/
example : type_of% @feed1122_high_j0_theorem2_block_split = type_of% @feed1122_high_j0_theorem2_block := rfl

/-- `feed1122_high_j0_parity_removal`, statement verbatim, from the detector leaf `leaf_parity_detector_S133hj0` and the
sub-block Theorem 2 leaf `leaf_theorem2_subblock_S133hj0`, through the proved
`Feed1122p2S133hj0.parity_core`: the hypothesis on the shifts `|h| ≤ X^δ` covers `|h| ≤ 2 ℰ` once
`κ ≤ δ/2`. -/
theorem feed1122_high_j0_parity_removal_split (γ : ℝ) (h1 : 1 < γ) (h2 : γ < 3 / 2) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ < δ₀ →
      ∃ κ₀ : ℝ, 0 < κ₀ ∧ ∀ κ : ℝ, 0 < κ → κ ≤ κ₀ →
        ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ t : ℝ,
          (∀ h : ℤ, (|h| : ℝ) ≤ F γ N ^ δ →
            ‖∑ n ∈ (Finset.Ioc (N / 2) N).filter (fun n => ¬ n ≤ 3 * N / 4),
                eC ((t + (h : ℝ) / 2) * F γ n)‖ ≤ (N : ℝ) * calE γ κ N ^ (-2 : ℝ)) →
          ‖blockPhase (indices_high_j0 γ N) (fun n => F γ n - (0 : ℤ)) t‖ ≤
            (N : ℝ) * calE γ κ N ^ (-(5 / 6 : ℝ)) := by
  obtain ⟨δ₀, hδ₀, P⟩ := Feed1122p2S133hj0.parity_core γ h1 h2 (fun N => 3 * N / 4) (fun N => N)
    (fun N => by omega) (fun N => le_rfl) (leaf_theorem2_subblock_S133hj0 γ h1 h2)
    leaf_parity_detector_S133hj0 0 (Or.inl rfl)
  refine ⟨δ₀, hδ₀, fun δ hδ hδl => ?_⟩
  obtain ⟨κ₀, hκ₀, P2⟩ := P δ hδ hδl
  obtain ⟨N₁, h2E⟩ := Feed1122p2S133hj0.two_E_le_F γ h1 h2 δ hδ
  refine ⟨min κ₀ (δ / 2), lt_min hκ₀ (by linarith), fun κ hκ hκl => ?_⟩
  obtain ⟨N₀, P3⟩ := P2 κ hκ (hκl.trans (min_le_left _ _))
  refine ⟨max N₀ N₁, fun N hN t hyp => ?_⟩
  rw [Feed1122p2S133hj0.blockPhase_shift_norm (indices_high_j0 γ N) (fun n => F γ n) 0 t, indices_high_j0,
    Feed1122p2S133hj0.filter_parity_comm, Feed1122p2S133hj0.upper_block]
  refine P3 N (le_trans (le_max_left _ _) hN) t (fun h hh => ?_)
  have hF := h2E κ hκ (hκl.trans (min_le_right _ _)) N (le_trans (le_max_right _ _) hN)
  have hy := hyp (-h) (by push_cast; rw [abs_neg]; exact hh.trans hF)
  rw [Feed1122p2S133hj0.upper_block] at hy
  have e : ∀ n : ℕ, (t + (((-h : ℤ) : ℝ)) / 2) * F γ n = (t - (h : ℝ) / 2) * F γ n := by
    intro n; push_cast; ring
  simp only [e] at hy
  exact hy

/-- The split matches the parent statement exactly. -/
example : type_of% @feed1122_high_j0_parity_removal_split = type_of% @feed1122_high_j0_parity_removal := rfl

#print axioms Feed1122p2S133hj0.parity_core
#print axioms Feed1122p2S133hj0.reduce
#print axioms Feed1122p2S133hj0.parity_absorb

end LeanLab.ExceptionalSet.Decomp553b
