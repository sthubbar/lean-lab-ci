import LeanLab.ExceptionalSet.Decomp1524c
import LeanLab.Halupczok2012.Display4Proof398c
import LeanLab.PNTPort.BV.TypeI

/-!
The primitive character regrouping for PPS1984 page 531 display 4.
Each original modulus contributes all of its induced primitive characters.
The block on the right is a block of conductors.
AI wrote this Lean code. Goldbach is open.
-/

namespace LeanLab.Halupczok2012.Feed1122LargeModuliS136Char

open Finset
open scoped Classical
open LeanLab.Halupczok2012.Resplit398c in
/-- LEAF: PPS1984 page 531 display 4, second and third lines. The sum of the
absolute induced primitive character errors with reciprocal totient weights is
bounded by one primitive conductor block. Class MEDIUM. -/
theorem induced_sum_le_conductor_block (x Q y : ℝ) (hx : 3 ≤ x) (hQ : 1 ≤ Q)
    (hQx : Q ≤ x) (h z : ℕ → ℝ) (hh : ∀ q, 0 < h q ∧ h q ≤ y)
    (hz : ∀ q, x / 2 < z q ∧ z q ≤ x) :
    ∃ D : ℝ, 1 ≤ D ∧ D ≤ Q ∧ ∃ h' z' : (d : ℕ) → DirichletCharacter ℂ d → ℝ,
      (∀ d χ, 0 < h' d χ ∧ h' d χ ≤ y) ∧ (∀ d χ, x / 2 < z' d χ ∧ z' d χ ≤ x) ∧
      (∑ q ∈ Icc 1 ⌊Q⌋₊, (1 / (q.totient : ℝ)) *
        ∑ χ : DirichletCharacter ℂ q, ‖charE (z q) (h q) χ.primitiveCharacter‖) ≤
        24 * Kc (1 / 4) ^ 2 * (Real.log x ^ 3 / D * primSum D h' z') := by
  set N := ⌊Q⌋₊
  set L := Real.log x
  set K := Kc (1 / 4)
  have hN1 : 1 ≤ N := Nat.le_floor (by exact_mod_cast hQ)
  have hNx : (N : ℝ) ≤ x := (Nat.floor_le (by linarith)).trans hQx
  have hL1 : 1 ≤ L := one_le_log_of_three_le hx
  have hK : 0 ≤ K := (Real.exp_pos _).le
  have hne : (Icc 1 N).Nonempty := ⟨1, mem_Icc.mpr ⟨le_rfl, hN1⟩⟩
  have hsel : ∀ s : (Σ d : ℕ, DirichletCharacter ℂ d), ∃ q0 ∈ Icc 1 N, ∀ q ∈ Icc 1 N,
      ‖charE (z q) (h q) s.2‖ ≤ ‖charE (z q0) (h q0) s.2‖ :=
    fun s => exists_max_image _ _ hne
  choose q0 _ hq0max using hsel
  let h' : (d : ℕ) → DirichletCharacter ℂ d → ℝ := fun d χ => h (q0 ⟨d, χ⟩)
  let z' : (d : ℕ) → DirichletCharacter ℂ d → ℝ := fun d χ => z (q0 ⟨d, χ⟩)
  let G : (Σ d : ℕ, DirichletCharacter ℂ d) → ℝ :=
    fun s => ‖charE (z' s.1 s.2) (h' s.1 s.2) s.2‖
  let P : ℕ → ℝ := fun d => ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ d)).filter
    (fun χ => χ.IsPrimitive), G ⟨d, χ⟩
  have hP : ∀ d, 0 ≤ P d := fun d => sum_nonneg fun _ _ => norm_nonneg _
  obtain ⟨D, hD1, hDQ, hdyadic⟩ := dyadic_pigeonhole P hP hQ
  refine ⟨D, hD1, hDQ, h', z', fun d χ => hh _, fun d χ => hz _, ?_⟩
  have hprim : (∑ d ∈ (Icc 1 ⌊D⌋₊).filter (fun n : ℕ => D / 2 < (n : ℝ)), P d) =
      primSum D h' z' := rfl
  rw [hprim] at hdyadic
  have hscale : 0 ≤ 2 * K * L := by positivity
  have hcoeff : ∀ d ∈ Icc 1 N,
      (∑ q ∈ (Icc 1 N).filter (d ∣ ·), (1 : ℝ) / q.totient) ≤ (2 * K * L) ^ 2 / d := by
    intro d hd
    obtain ⟨hd1, hdN⟩ := mem_Icc.mp hd
    have hdpos : (0 : ℝ) < d := by exact_mod_cast hd1
    have hφ : (0 : ℝ) < d.totient := by exact_mod_cast Nat.totient_pos.mpr hd1
    have hlogN : 1 + Real.log N ≤ 2 * L := by
      have := Real.log_le_log (by exact_mod_cast hN1) hNx
      dsimp [L]
      linarith
    have hlogd : 1 + Real.log d ≤ 2 * L := by
      have := Real.log_le_log hdpos ((Nat.cast_le.mpr hdN).trans hNx)
      dsimp [L]
      linarith
    have hsum : (∑ m ∈ Icc 1 N, (1 : ℝ) / m.totient) ≤ 2 * K * L := by
      calc
        _ ≤ K * (1 + Real.log N) := sum_inv_totient_le N
        _ ≤ K * (2 * L) := mul_le_mul_of_nonneg_left hlogN hK
        _ = _ := by ring
    have hratio : (d : ℝ) / d.totient ≤ 2 * K * L := by
      calc
        _ ≤ K * (1 + Real.log d) := self_div_totient_le hd1
        _ ≤ K * (2 * L) := mul_le_mul_of_nonneg_left hlogd hK
        _ = _ := by ring
    calc
      _ ≤ (1 / (d.totient : ℝ)) * ∑ m ∈ Icc 1 N, (1 : ℝ) / m.totient :=
        sum_multiples_inv_totient_le d N hd1
      _ ≤ (1 / (d.totient : ℝ)) * (2 * K * L) :=
        mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = (2 * K * L) * ((d : ℝ) / d.totient) / d := by
        field_simp
      _ ≤ _ := div_le_div_of_nonneg_right
        (by simpa only [pow_two] using mul_le_mul_of_nonneg_left hratio hscale) hdpos.le
  have hlog2 : (Nat.log 2 N : ℝ) + 1 ≤ 3 * L := by
    have hpow : (2 : ℝ) ^ Nat.log 2 N ≤ x := by
      have hb : ((2 ^ Nat.log 2 N : ℕ) : ℝ) ≤ N := by
        exact_mod_cast Nat.pow_log_le_self 2 (show N ≠ 0 by omega)
      push_cast at hb
      exact hb.trans hNx
    have hl := Real.log_le_log (by positivity) hpow
    rw [Real.log_pow] at hl
    have hln2 := Real.log_two_gt_d9
    have hnat : 0 ≤ (Nat.log 2 N : ℝ) := Nat.cast_nonneg _
    change _ ≤ L at hl
    nlinarith
  have hDpos : 0 < D := by linarith
  have hblock :
      ∑ d ∈ Icc 1 N, P d / d ≤ (6 * L) * (primSum D h' z' / D) := by
    calc
      _ ≤ 2 * ((Nat.log 2 N : ℝ) + 1) / D * primSum D h' z' := hdyadic
      _ = 2 * ((Nat.log 2 N : ℝ) + 1) * (primSum D h' z' / D) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith)
        (div_nonneg (primSum_nonneg D h' z') hDpos.le)
  calc
    _ ≤ ∑ q ∈ Icc 1 N, (1 / (q.totient : ℝ)) *
        ∑ χ : DirichletCharacter ℂ q, G ⟨χ.conductor, χ.primitiveCharacter⟩ := by
      refine sum_le_sum fun q hq => mul_le_mul_of_nonneg_left
        (sum_le_sum fun χ _ => hq0max ⟨χ.conductor, χ.primitiveCharacter⟩ q hq) (by positivity)
    _ ≤ ∑ s ∈ (Icc 1 N).sigma (fun d => (univ : Finset (DirichletCharacter ℂ d)).filter
          (fun χ => χ.IsPrimitive)),
        G s * ∑ q ∈ (Icc 1 N).filter (s.1 ∣ ·), (1 : ℝ) / q.totient :=
      regroup_primitive N _ (fun _ => by positivity) G (fun _ => norm_nonneg _)
    _ = ∑ d ∈ Icc 1 N, P d * ∑ q ∈ (Icc 1 N).filter (d ∣ ·), (1 : ℝ) / q.totient := by
      rw [sum_sigma]
      refine sum_congr rfl fun d _ => ?_
      simp only [P, sum_mul]
    _ ≤ ∑ d ∈ Icc 1 N, P d * ((2 * K * L) ^ 2 / d) :=
      sum_le_sum fun d hd => mul_le_mul_of_nonneg_left (hcoeff d hd) (hP d)
    _ = (2 * K * L) ^ 2 * ∑ d ∈ Icc 1 N, P d / d := by
      rw [mul_sum]
      exact sum_congr rfl fun d _ => by ring
    _ ≤ (2 * K * L) ^ 2 * ((6 * L) * (primSum D h' z' / D)) :=
      mul_le_mul_of_nonneg_left hblock (sq_nonneg _)
    _ = _ := by ring

/-- LEAF: PPS1984 page 531 display 6, obstruction to closing the estimate by a global
Chebyshev triangle bound. A fixed positive multiple of the square root of the
main scale eventually exceeds its logarithm. Class EASY. -/
theorem triangle_log_loss (K : ℝ) (hK : 0 < K) :
    ∀ᶠ x : ℝ in Filter.atTop, Real.log x < K * x ^ (1 / 2 : ℝ) := by
  have hsmall := (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).def
    (half_pos hK)
  filter_upwards [hsmall, Filter.eventually_ge_atTop (1 : ℝ)] with x h hx
  have hxpow := Real.rpow_pos_of_pos (show 0 < x by linarith) (1 / 2 : ℝ)
  have hbound : Real.log x ≤ K / 2 * x ^ (1 / 2 : ℝ) := by
    simpa only [Real.norm_of_nonneg (Real.log_nonneg hx),
      Real.norm_of_nonneg hxpow.le] using h
  exact hbound.trans_lt (mul_lt_mul_of_pos_right (by linarith) hxpow)

/-- LEAF: PPS1984 page 533 display 11. The Type I upper bound is absorbed at the
printed modulus level when the interval length is at least the square root of
the main scale and the logarithmic exponent inequality holds. Class EASY. -/
theorem typeI_long_absorption {x y D L A B c : ℝ} (hx : 0 < x)
    (hy : x ^ (1 / 2 : ℝ) ≤ y) (hD : 0 ≤ D) (hL : 1 ≤ L)
    (hsize : D ≤ y * x ^ (-(1 / 2) : ℝ) * L ^ (-B))
    (hlogs : 3 * A + c - 3 * B / 2 ≤ -A - c) :
    x / y * D ^ (5 / 2 : ℝ) * L ^ (3 * A + c) ≤ y * D * L ^ (-A - c) := by
  have hy0 : 0 < y := (Real.rpow_pos_of_pos hx _).trans_le hy
  have hL0 : 0 < L := by linarith
  have hxpart : 0 ≤ x ^ (-(1 / 2) : ℝ) := Real.rpow_nonneg hx.le _
  have hDpower := Real.rpow_le_rpow hD hsize (by norm_num : (0 : ℝ) ≤ 3 / 2)
  have hform :
      (y * x ^ (-(1 / 2) : ℝ) * L ^ (-B)) ^ (3 / 2 : ℝ) =
        y ^ (3 / 2 : ℝ) * x ^ (-(3 / 4) : ℝ) * L ^ (-(3 * B / 2)) := by
    rw [Real.mul_rpow (mul_nonneg hy0.le hxpart) (Real.rpow_nonneg hL0.le _),
      Real.mul_rpow hy0.le hxpart, ← Real.rpow_mul hx.le, ← Real.rpow_mul hL0.le]
    congr 1
    · congr 1
      norm_num
    · congr 1
      ring
  rw [hform] at hDpower
  have hxpow : x * x ^ (-(3 / 4) : ℝ) = x ^ (1 / 4 : ℝ) := by
    calc
      _ = x ^ (1 : ℝ) * x ^ (-(3 / 4) : ℝ) := by rw [Real.rpow_one]
      _ = _ := by rw [← Real.rpow_add hx]; norm_num
  have hypow : y ^ (3 / 2 : ℝ) / y = y ^ (1 / 2 : ℝ) := by
    calc
      _ = y ^ (3 / 2 : ℝ) / y ^ (1 : ℝ) := by rw [Real.rpow_one]
      _ = _ := by rw [← Real.rpow_sub hy0]; norm_num
  have hroot : x ^ (1 / 4 : ℝ) ≤ y ^ (1 / 2 : ℝ) := by
    have h := Real.rpow_le_rpow (Real.rpow_nonneg hx.le _) hy
      (by norm_num : (0 : ℝ) ≤ 1 / 2)
    rw [← Real.rpow_mul hx.le] at h
    simpa only [show (1 / 2 : ℝ) * (1 / 2) = 1 / 4 by norm_num] using h
  have hscale : x / y * (y ^ (3 / 2 : ℝ) * x ^ (-(3 / 4) : ℝ)) ≤ y := by
    calc
      _ = (x * x ^ (-(3 / 4) : ℝ)) * (y ^ (3 / 2 : ℝ) / y) := by ring
      _ = x ^ (1 / 4 : ℝ) * y ^ (1 / 2 : ℝ) := by rw [hxpow, hypow]
      _ ≤ y ^ (1 / 2 : ℝ) * y ^ (1 / 2 : ℝ) :=
        mul_le_mul_of_nonneg_right hroot (Real.rpow_nonneg hy0.le _)
      _ = _ := by rw [← Real.rpow_add hy0]; norm_num
  have hDp : D ^ (5 / 2 : ℝ) = D * D ^ (3 / 2 : ℝ) := by
    by_cases h : D = 0
    · simp [h, Real.zero_rpow (by norm_num : (5 / 2 : ℝ) ≠ 0)]
    · rw [show (5 / 2 : ℝ) = 1 + 3 / 2 by norm_num,
        Real.rpow_add (lt_of_le_of_ne hD (Ne.symm h)), Real.rpow_one]
  calc
    _ = D * (x / y) * D ^ (3 / 2 : ℝ) * L ^ (3 * A + c) := by rw [hDp]; ring
    _ ≤ D * (x / y) * (y ^ (3 / 2 : ℝ) * x ^ (-(3 / 4) : ℝ) * L ^ (-(3 * B / 2))) *
        L ^ (3 * A + c) := by
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hDpower (by positivity)) (Real.rpow_nonneg hL0.le _)
    _ = D * (x / y * (y ^ (3 / 2 : ℝ) * x ^ (-(3 / 4) : ℝ))) *
        (L ^ (-(3 * B / 2)) * L ^ (3 * A + c)) := by ring
    _ = D * (x / y * (y ^ (3 / 2 : ℝ) * x ^ (-(3 / 4) : ℝ))) *
        L ^ (3 * A + c - 3 * B / 2) := by
      rw [← Real.rpow_add hL0]
      congr 1
      ring
    _ ≤ D * y * L ^ (-A - c) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hscale hD)
        (Real.rpow_le_rpow_of_exponent_le hL hlogs) (Real.rpow_nonneg hL0.le _)
        (mul_nonneg hD hy0.le)
    _ = _ := by ring

/-- LEAF: PPS1984 page 534 display 16. On the line with real part one half, the
Perron weight is bounded by a constant times the interval length over the square
root of the main scale. At nonzero height it is also bounded by a constant
times the square root of the main scale over the absolute height. Class EASY. -/
theorem perron_weight_le {x y z h : ℝ} {s : ℂ}
    (hx : 0 < x) (hhy : h ≤ y) (hyx : y ≤ x) (hh : 0 ≤ h)
    (hzl : x / 2 ≤ z) (hzu : z ≤ x) (hs : s.re = 1 / 2) :
    ‖(((z + h : ℝ) : ℂ) ^ s - (z : ℂ) ^ s) / s‖ ≤ 4 * y / Real.sqrt x ∧
      (s.im ≠ 0 → ‖(((z + h : ℝ) : ℂ) ^ s - (z : ℂ) ^ s) / s‖ ≤
        4 * Real.sqrt x / |s.im|) := by
  have hsz : s ≠ 0 := by
    intro h
    rw [h, Complex.zero_re] at hs
    norm_num at hs
  have hzs : 0 < z := by linarith
  have hzhs : 0 < z + h := by linarith
  have hsqrt := Real.sqrt_pos.2 hx
  constructor
  · let f : ℝ → ℂ := fun u => (u : ℂ) ^ s / s
    have hle : z ≤ z + h := le_add_of_nonneg_right hh
    have hderiv : ∀ u ∈ Set.Icc z (z + h),
        HasDerivWithinAt f ((u : ℂ) ^ (s - 1)) (Set.Icc z (z + h)) u := by
      intro u hu
      have hu₀ : 0 < u := hzs.trans_le hu.1
      have hd := (hasDerivAt_ofReal_cpow_const hu₀.ne' hsz).div_const s
      simpa only [f, mul_comm s, mul_div_cancel_right₀ _ hsz] using hd.hasDerivWithinAt
    have hnorm : ∀ u ∈ Set.Icc z (z + h), ‖(u : ℂ) ^ (s - 1)‖ ≤ 2 / Real.sqrt x := by
      intro u hu
      have hu₀ : 0 < u := hzs.trans_le hu.1
      have hux : x / 2 ≤ u := hzl.trans hu.1
      have hroots : Real.sqrt x ≤ 2 * Real.sqrt u := by
        apply (sq_le_sq₀ hsqrt.le (by positivity)).mp
        nlinarith [Real.sq_sqrt hx.le, Real.sq_sqrt hu₀.le]
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hu₀, Complex.sub_re, Complex.one_re, hs,
        show (1 / 2 : ℝ) - 1 = -(1 / 2) by norm_num, Real.rpow_neg hu₀.le,
        ← Real.sqrt_eq_rpow, ← one_div]
      exact (div_le_div_iff₀ (Real.sqrt_pos.2 hu₀) hsqrt).2 (by simpa using hroots)
    have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hderiv hnorm
      (convex_Icc z (z + h)) (Set.left_mem_Icc.2 hle) (Set.right_mem_Icc.2 hle)
    have hsub : z + h - z = h := by ring
    simp only [f, ← sub_div, hsub, Real.norm_eq_abs, abs_of_nonneg hh] at hmv
    refine hmv.trans ?_
    apply (le_div_iff₀ hsqrt).2
    calc 2 / Real.sqrt x * h * Real.sqrt x = 2 * h := by field_simp
      _ ≤ 4 * y := by linarith
  · intro ht
    have hroot : ∀ u : ℝ, 0 < u → u ≤ 2 * x → Real.sqrt u ≤ 2 * Real.sqrt x := by
      intro u hu hux
      apply (sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity)).mp
      nlinarith [Real.sq_sqrt hu.le, Real.sq_sqrt hx.le]
    have h₁ := hroot (z + h) hzhs (by linarith)
    have h₂ := hroot z hzs (by linarith)
    have hn := norm_sub_le (((z + h : ℝ) : ℂ) ^ s) ((z : ℂ) ^ s)
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hzhs, Complex.norm_cpow_eq_rpow_re_of_pos hzs,
      hs, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow] at hn
    have hb : ‖((z + h : ℝ) : ℂ) ^ s - (z : ℂ) ^ s‖ ≤ 4 * Real.sqrt x := by linarith
    rw [norm_div]
    exact (div_le_div_of_nonneg_right hb (norm_nonneg _)).trans
      (div_le_div_of_nonneg_left (by positivity) (abs_pos.2 ht) (Complex.abs_im_le_norm s))

open MeasureTheory in
/-- LEAF: PPS1984 page 535, Cauchy Schwarz in the proof of display 18.
The first absolute mean of a product over a finite character family and a
height interval is bounded by the two quadratic means. Class EASY. -/
theorem typeII_integral_cauchy {ι : Type*} (S : Finset ι) (a b : ℝ) (F G : ι → ℝ → ℂ)
    (hF : ∀ i ∈ S, MemLp (F i) 2 (volume.restrict (Set.Icc a b)))
    (hG : ∀ i ∈ S, MemLp (G i) 2 (volume.restrict (Set.Icc a b))) :
    ∑ i ∈ S, (∫ t in Set.Icc a b, ‖F i t * G i t‖) ≤
      Real.sqrt (∑ i ∈ S, ∫ t in Set.Icc a b, ‖F i t‖ ^ 2) *
        Real.sqrt (∑ i ∈ S, ∫ t in Set.Icc a b, ‖G i t‖ ^ 2) := by
  let μ := volume.restrict (Set.Icc a b)
  let P (i : ι) := ∫ t, ‖F i t‖ ^ 2 ∂μ
  let Q (i : ι) := ∫ t, ‖G i t‖ ^ 2 ∂μ
  have hP (i : ι) : 0 ≤ P i := integral_nonneg (fun _ => sq_nonneg _)
  have hQ (i : ι) : 0 ≤ Q i := integral_nonneg (fun _ => sq_nonneg _)
  calc
    _ ≤ ∑ i ∈ S, Real.sqrt (P i) * Real.sqrt (Q i) := by
      refine sum_le_sum fun i hi => ?_
      have h := integral_mul_norm_le_Lp_mul_Lq
        (show (2 : ℝ).HolderConjugate 2 by norm_num [Real.holderConjugate_iff])
        (by simpa using hF i hi) (by simpa using hG i hi)
      simpa only [P, Q, μ, norm_mul, Real.rpow_two, Real.sqrt_eq_rpow] using h
    _ ≤ _ := Real.sum_sqrt_mul_sqrt_le S hP hQ

/-- LEAF: PPS1984 page 535, Case I after display 18. A factor crossing the
specified lower threshold can serve as one polynomial block. Its complement
and the factor itself both obey the length cap. Class EASY. -/
theorem typeII_caseI_lengths {x y T L A M N : ℝ} (hx : 0 < x) (hy : 0 < y)
    (hT : 0 < T) (hL : 0 < L) (hprod : M * N ≤ x)
    (hsmall : N ≤ y * L ^ (-3 * A))
    (hlarge : T / (max (T / (x / y)) 1) ^ 2 * L ^ (3 * A) ≤ N) :
    max M N ≤ x / T * (max (T / (x / y)) 1) ^ 2 * L ^ (-3 * A) := by
  let V := max (T / (x / y)) 1
  let r := T / V ^ 2 * L ^ (3 * A)
  have hV1 : 1 ≤ V := le_max_right _ _
  have hV : 0 < V := by linarith
  have hpos : 0 < L ^ (3 * A) := Real.rpow_pos_of_pos hL _
  have hr : 0 < r := mul_pos (div_pos hT (pow_pos hV _)) hpos
  have hyV : y ≤ x / T * V ^ 2 := by
    calc
      _ = x / T * (T / (x / y)) := by field_simp
      _ ≤ x / T * V :=
        mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (V - 1)]) (by positivity)
  have hN : N ≤ x / T * V ^ 2 * L ^ (-3 * A) :=
    hsmall.trans (mul_le_mul_of_nonneg_right hyV (Real.rpow_nonneg hL.le _))
  have hM : M ≤ x / T * V ^ 2 * L ^ (-3 * A) := by
    calc
      _ ≤ x / N := (le_div_iff₀ (hr.trans_le hlarge)).mpr hprod
      _ ≤ x / r := div_le_div_of_nonneg_left hx.le hr hlarge
      _ = _ := by
        rw [show (-3 * A : ℝ) = -(3 * A) by ring, Real.rpow_neg hL.le]
        dsimp only [r]
        field_simp
  exact max_le hM hN

/-- LEAF: PPS1984 page 535, the scalar estimate in the proof of display 18.
After applying the two quadratic mean value bounds, the first term uses the
modulus cutoff and the mixed term uses the maximum polynomial length.
The product of the two lengths contributes the remaining term. Class MEDIUM. -/
theorem typeII_weighted_mean_bound {x y D T M N L A B : ℝ}
    (hx : 0 < x) (hy : 0 < y) (hD : 0 ≤ D) (hT : 0 < T)
    (hM : 0 ≤ M) (hN : 0 ≤ N) (hL : 0 < L)
    (hprod : M * N ≤ x) (hsize : D ≤ y / Real.sqrt x * L ^ (-B))
    (hlen : T * max M N ≤ x * (max (T / (x / y)) 1) ^ 2 * L ^ (-3 * A)) :
    min (y / Real.sqrt x) (Real.sqrt x / T) *
        (Real.sqrt (D ^ 2 * T + M) * Real.sqrt (D ^ 2 * T + N)) ≤
      y * D * (L ^ (-B) + 2 * L ^ (-(3 * A / 2))) + y := by
  let V := max (T / (x / y)) 1
  let W := min (y / Real.sqrt x) (Real.sqrt x / T)
  let P := D * Real.sqrt T
  have hV1 : 1 ≤ V := le_max_right _ _
  have hV : 0 < V := by linarith
  have hW : 0 ≤ W := le_min (by positivity) (by positivity)
  have hP : 0 ≤ P := by positivity
  have hs := Real.sqrt_pos.2 hx
  have hss := Real.sq_sqrt hx.le
  have hTdiv : T / V ≤ x / y := by
    have h := (div_le_iff₀ (div_pos hx hy)).mp (le_max_left (T / (x / y)) 1)
    change T ≤ V * (x / y) at h
    rw [div_le_iff₀ hV]
    simpa only [mul_comm V] using h
  have hWform : W = y / Real.sqrt x / V := by
    rcases le_or_gt (T / (x / y)) 1 with h | h
    · have ht : T ≤ x / y := by simpa using (div_le_iff₀ (div_pos hx hy)).mp h
      have hh : y / Real.sqrt x ≤ Real.sqrt x / T := by
        rw [div_le_div_iff₀ hs hT, ← sq, hss]
        simpa only [mul_comm y] using (le_div_iff₀ hy).mp ht
      simp [W, V, max_eq_right h, min_eq_left hh]
    · have ht : x / y ≤ T := by simpa using (le_div_iff₀ (div_pos hx hy)).mp h.le
      have hh : Real.sqrt x / T ≤ y / Real.sqrt x := by
        rw [div_le_div_iff₀ hT hs, ← sq, hss]
        simpa only [mul_comm T y] using (div_le_iff₀ hy).mp ht
      rw [show W = min (y / Real.sqrt x) (Real.sqrt x / T) from rfl,
        min_eq_right hh, show V = T / (x / y) from max_eq_left h.le]
      calc
        _ = Real.sqrt x * Real.sqrt x / (T * Real.sqrt x) := by
          exact (mul_div_mul_right _ _ hs.ne').symm
        _ = _ := by
          rw [← sq, hss]
          field_simp
  have hp2 : P ^ 2 = D ^ 2 * T := by rw [show P = D * Real.sqrt T from rfl, mul_pow, Real.sq_sqrt hT.le]
  have hsqrt_add (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
      Real.sqrt (a + b) ≤ Real.sqrt a + Real.sqrt b := by
    apply (sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity)).mp
    nlinarith [Real.sq_sqrt (add_nonneg ha hb), Real.sq_sqrt ha, Real.sq_sqrt hb,
      mul_nonneg (Real.sqrt_nonneg a) (Real.sqrt_nonneg b)]
  have hrootProd : Real.sqrt M * Real.sqrt N ≤ Real.sqrt x := by
    rw [← Real.sqrt_mul hM]
    exact Real.sqrt_le_sqrt hprod
  have hMs := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (le_max_left M N)) hP
  have hNs := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (le_max_right M N)) hP
  have htwo :
      Real.sqrt (D ^ 2 * T + M) * Real.sqrt (D ^ 2 * T + N) ≤
        D ^ 2 * T + 2 * (P * Real.sqrt (max M N)) + Real.sqrt x := by
    rw [← hp2]
    calc
      _ ≤ (P + Real.sqrt M) * (P + Real.sqrt N) := by
        have hm := hsqrt_add (P ^ 2) M (sq_nonneg _) hM
        have hn := hsqrt_add (P ^ 2) N (sq_nonneg _) hN
        rw [Real.sqrt_sq hP] at hm hn
        exact mul_le_mul hm hn (Real.sqrt_nonneg _) (by positivity)
      _ = P ^ 2 + P * Real.sqrt M + P * Real.sqrt N + Real.sqrt M * Real.sqrt N := by ring
      _ ≤ _ := by linarith
  have hsize' : D * (x / y) / Real.sqrt x ≤ L ^ (-B) := by
    calc
      _ ≤ (y / Real.sqrt x * L ^ (-B)) * (x / y) / Real.sqrt x :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hsize (by positivity)) hs.le
      _ = L ^ (-B) * (x / (Real.sqrt x ^ 2)) := by field_simp
      _ = _ := by rw [hss, div_self hx.ne', mul_one]
  have hfirst : W * (D ^ 2 * T) ≤ y * D * L ^ (-B) := by
    calc
      _ = y * D * (D * (T / V) / Real.sqrt x) := by rw [hWform]; ring
      _ ≤ y * D * (D * (x / y) / Real.sqrt x) :=
        mul_le_mul_of_nonneg_left
          (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hTdiv hD) hs.le) (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_left hsize' (by positivity)
  have hlen' : Real.sqrt T * Real.sqrt (max M N) ≤ Real.sqrt x * V * L ^ (-(3 * A / 2)) := by
    have hroot := Real.sqrt_le_sqrt hlen
    change Real.sqrt (T * max M N) ≤ Real.sqrt (x * V ^ 2 * L ^ (-3 * A)) at hroot
    rw [Real.sqrt_mul hT.le, Real.sqrt_mul (mul_nonneg hx.le (sq_nonneg V)),
      Real.sqrt_mul hx.le, Real.sqrt_sq hV.le, Real.sqrt_eq_rpow (L ^ (-3 * A)),
      ← Real.rpow_mul hL.le] at hroot
    convert hroot using 1
    congr 1
    ring
  have hmiddle : W * (P * Real.sqrt (max M N)) ≤ y * D * L ^ (-(3 * A / 2)) := by
    calc
      _ = W * D * (Real.sqrt T * Real.sqrt (max M N)) := by dsimp [P]; ring
      _ ≤ W * D * (Real.sqrt x * V * L ^ (-(3 * A / 2))) :=
        mul_le_mul_of_nonneg_left hlen' (mul_nonneg hW hD)
      _ = _ := by rw [hWform]; field_simp
  have hlast : W * Real.sqrt x ≤ y := by
    calc
      _ ≤ (y / Real.sqrt x) * Real.sqrt x :=
        mul_le_mul_of_nonneg_right (min_le_left _ _) hs.le
      _ = y := div_mul_cancel₀ _ hs.ne'
  change W * _ ≤ _
  calc
    _ ≤ W * (D ^ 2 * T + 2 * (P * Real.sqrt (max M N)) + Real.sqrt x) :=
      mul_le_mul_of_nonneg_left htwo hW
    _ = W * (D ^ 2 * T) + 2 * (W * (P * Real.sqrt (max M N))) + W * Real.sqrt x := by ring
    _ ≤ _ := by linarith

/-- LEAF: PPS1984 page 537 display 24. After reflection, the length
bounded by D times the upper height over the original factor length is
at most the stated power of the main scale, height ratio and logarithm.
Class EASY. -/
theorem reflected_polynomial_length {x y D T V N L A B : ℝ}
    (hx : 0 < x) (hy : 0 < y) (hD : 0 ≤ D) (hT : 0 ≤ T)
    (hV : 0 < V) (hL : 0 < L)
    (hsize : D ≤ y * x ^ (-(1 / 2) : ℝ) * L ^ (-B))
    (hheight : T ≤ x / y * V)
    (hfactor : x ^ (3 / 10 : ℝ) * V ^ (1 / 2 : ℝ) * L ^ (-2 * A) ≤ N) :
    D * T / N ≤ x ^ (1 / 5 : ℝ) * V ^ (1 / 2 : ℝ) * L ^ (2 * A - B) := by
  have hfactor0 : 0 < x ^ (3 / 10 : ℝ) * V ^ (1 / 2 : ℝ) * L ^ (-2 * A) := by positivity
  have hN : 0 < N := hfactor0.trans_le hfactor
  have hscale : x ^ (-(1 / 2) : ℝ) * x = x ^ (1 / 2 : ℝ) := by
    calc
      _ = x ^ (-(1 / 2) : ℝ) * x ^ (1 : ℝ) := by rw [Real.rpow_one]
      _ = _ := by rw [← Real.rpow_add hx]; norm_num
  have hprod : (y * x ^ (-(1 / 2) : ℝ) * L ^ (-B)) * (x / y * V) =
      x ^ (1 / 2 : ℝ) * V * L ^ (-B) := by
    calc
      _ = (x ^ (-(1 / 2) : ℝ) * x) * V * L ^ (-B) * (y / y) := by ring
      _ = _ := by rw [hscale, div_self hy.ne', mul_one]
  have hVpow : V / V ^ (1 / 2 : ℝ) = V ^ (1 / 2 : ℝ) := by
    calc
      _ = V ^ (1 : ℝ) / V ^ (1 / 2 : ℝ) := by rw [Real.rpow_one]
      _ = _ := by rw [← Real.rpow_sub hV]; norm_num
  calc
    _ ≤ (y * x ^ (-(1 / 2) : ℝ) * L ^ (-B)) * (x / y * V) / N :=
      div_le_div_of_nonneg_right (mul_le_mul hsize hheight hT (by positivity)) hN.le
    _ = x ^ (1 / 2 : ℝ) * V * L ^ (-B) / N := by rw [hprod]
    _ ≤ x ^ (1 / 2 : ℝ) * V * L ^ (-B) /
        (x ^ (3 / 10 : ℝ) * V ^ (1 / 2 : ℝ) * L ^ (-2 * A)) :=
      div_le_div_of_nonneg_left (by positivity) hfactor0 hfactor
    _ = (x ^ (1 / 2 : ℝ) / x ^ (3 / 10 : ℝ)) * (V / V ^ (1 / 2 : ℝ)) *
        (L ^ (-B) / L ^ (-2 * A)) := by ring
    _ = _ := by
      rw [hVpow, ← Real.rpow_sub hx, ← Real.rpow_sub hL,
        show (1 / 2 - 3 / 10 : ℝ) = 1 / 5 by norm_num,
        show -B - -2 * A = 2 * A - B by ring]

/-- LEAF: PPS1984 page 530 theorem and page 531 display 6. The modulus block in the
sealed target is nonempty on an unbounded family at the chosen exponent.
Take the interval length parameter equal to the main scale and block index zero. Class EASY. -/
theorem first_dyadic_block_eventually_nonempty (B : ℝ) :
    ∃ X0 : ℝ, ∀ x : ℝ, X0 ≤ x →
      x ^ (3 / 5 + 1 / 10 : ℝ) ≤ x ∧
      ((Icc 1 ⌊x * x ^ (-(1 / 2) : ℝ) * Real.log x ^ (-B)⌋₊).filter
        (fun q : ℕ => x ^ (1 / 100 : ℝ) < (q : ℝ) ∧
          (q : ℝ) < 2 * x ^ (1 / 100 : ℝ))).Nonempty := by
  obtain ⟨x0, hbound⟩ := eventually_log_rpow_le B (by norm_num : (0 : ℝ) < 1 / 4)
  refine ⟨max x0 32, ?_⟩
  intro x hx
  have hx32 : 32 ≤ x := (le_max_right _ _).trans hx
  have hxpos : 0 < x := by linarith
  have hx1 : 1 < x := by linarith
  have hLpos : 0 < Real.log x := Real.log_pos hx1
  refine ⟨Real.rpow_le_self_of_one_le hx1.le (by norm_num), ?_⟩
  set M := x ^ (1 / 100 : ℝ)
  have hM : 1 < M := Real.one_lt_rpow hx1 (by norm_num)
  have hpow : 2 ≤ x ^ (6 / 25 : ℝ) := by
    calc (2 : ℝ) = (32 : ℝ) ^ (1 / 5 : ℝ) := by
          rw [show (32 : ℝ) = 2 ^ (5 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
          norm_num
      _ ≤ x ^ (1 / 5 : ℝ) := Real.rpow_le_rpow (by norm_num) hx32 (by norm_num)
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hx1.le (by norm_num)
  have hMQ : 2 * M ≤ x * x ^ (-(1 / 2) : ℝ) * Real.log x ^ (-B) := by
    have hlog := hbound x ((le_max_left _ _).trans hx)
    calc
      _ ≤ x ^ (6 / 25 : ℝ) * M := mul_le_mul_of_nonneg_right hpow (by linarith)
      _ = x ^ (1 / 4 : ℝ) := by
        rw [show M = x ^ (1 / 100 : ℝ) from rfl, ← Real.rpow_add hxpos]
        norm_num
      _ = x ^ (1 / 2 : ℝ) / x ^ (1 / 4 : ℝ) := by
        rw [← Real.rpow_sub hxpos]
        norm_num
      _ ≤ x ^ (1 / 2 : ℝ) / Real.log x ^ B :=
        div_le_div_of_nonneg_left (Real.rpow_nonneg hxpos.le _) (Real.rpow_pos_of_pos hLpos _) hlog
      _ = _ := by
        rw [Real.rpow_neg hLpos.le, ← div_eq_mul_inv]
        have hX : x * x ^ (-(1 / 2) : ℝ) = x ^ (1 / 2 : ℝ) := by
          calc
            _ = x ^ (1 + -(1 / 2) : ℝ) := by rw [Real.rpow_add hxpos, Real.rpow_one]
            _ = _ := by norm_num
        rw [hX]
  let q := ⌊M⌋₊ + 1
  have hqM : M < (q : ℝ) := by
    dsimp [q]
    push_cast
    exact Nat.lt_floor_add_one M
  have hqM2 : (q : ℝ) < 2 * M := by
    have hfloor := Nat.floor_le (show 0 ≤ M by linarith)
    dsimp [q]
    push_cast
    linarith
  refine ⟨q, mem_filter.mpr ⟨mem_Icc.mpr ⟨by dsimp [q]; omega, ?_⟩, hqM, hqM2⟩⟩
  exact Nat.le_floor (hqM2.le.trans hMQ)

/-- LEAF: PPS1984 page 532, last display before display 11. For a primitive
character, the inner sum with the logarithmic weight has a Pólya Vinogradov
bound after Abel summation. The outer character and Möbius factors have norm
at most one. Class EASY. -/
theorem typeI_long_log_sum_le {ι : Type*} {q : ℕ} [NeZero q] (hq : 1 < q)
    {χ : DirichletCharacter ℂ q} (hχ : χ.IsPrimitive)
    (S : Finset ι) (a b : ι → ℕ) (w : ι → ℂ) (U : ℕ)
    (hw : ∀ i ∈ S, ‖w i‖ ≤ 1) (hb : ∀ i ∈ S, b i ≤ U) :
    ‖∑ i ∈ S, w i * ∑ n ∈ Ioc (a i) (b i), (Real.log n : ℂ) * χ (n : ZMod q)‖ ≤
      S.card * (4 * Real.log U * (Real.sqrt q * (1 + Real.log q))) := by
  let P := Real.sqrt q * (1 + Real.log q)
  have hP : 0 ≤ P :=
    mul_nonneg (Real.sqrt_nonneg _) (by linarith [Real.log_natCast_nonneg q])
  have hlogU : 0 ≤ Real.log U := Real.log_natCast_nonneg U
  have hLog (n : ℕ) (hn : n ≤ U) : Real.log (n : ℝ) ≤ Real.log U := by
    rcases Nat.eq_zero_or_pos n with rfl | hnpos
    · simpa using hlogU
    · exact Real.log_le_log (by exact_mod_cast hnpos) (by exact_mod_cast hn)
  let f (n : ℕ) : ℂ := (Real.log n : ℂ) * χ (n : ZMod q)
  have hIoc (r : ℕ) : Ioc 0 r = Icc 1 r := by
    ext n
    simp only [mem_Ioc, mem_Icc]
    omega
  have hprefix (r : ℕ) : ‖∑ n ∈ Ioc 0 r, f n‖ ≤ 2 * Real.log r * P := by
    rw [hIoc]
    exact LeanLab.PNTPort.BV.norm_sum_log_le χ P
      (LeanLab.PNTPort.BV.polya_vinogradov_Icc hq hχ) r
  have hinterval (m n : ℕ) (hn : n ≤ U) : ‖∑ k ∈ Ioc m n, f k‖ ≤ 4 * Real.log U * P := by
    rcases le_or_gt m n with hmn | hmn
    · have hsum : (∑ k ∈ Ioc m n, f k) =
          (∑ k ∈ Ioc 0 n, f k) - ∑ k ∈ Ioc 0 m, f k := by
        rw [eq_sub_iff_add_eq, add_comm]
        exact sum_Ioc_consecutive f (Nat.zero_le _) hmn
      rw [hsum]
      refine (norm_sub_le _ _).trans ((add_le_add (hprefix n) (hprefix m)).trans ?_)
      linarith [mul_le_mul_of_nonneg_right (hLog m (hmn.trans hn)) hP,
        mul_le_mul_of_nonneg_right (hLog n hn) hP]
    · rw [Ioc_eq_empty (not_lt_of_ge hmn.le), sum_empty, norm_zero]
      exact mul_nonneg (mul_nonneg (by norm_num) hlogU) hP
  calc
    _ ≤ ∑ i ∈ S, ‖w i * ∑ n ∈ Ioc (a i) (b i), f n‖ := norm_sum_le _ _
    _ ≤ ∑ i ∈ S, (4 * Real.log U * P) := by
      refine sum_le_sum fun i hi => ?_
      rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (hw i hi)).trans
        (hinterval (a i) (b i) (hb i hi))
    _ = _ := by rw [sum_const, nsmul_eq_mul]

/-- LEAF: PPS1984 page 535, display 18. The scalar quadratic mean bound
absorbs the coefficient logarithm and the constant term at the lower
conductor cutoff. This is the scalar implication used in the display.
Class MEDIUM. -/
theorem typeII_save_log {A B c : ℝ} (hA : 4 * c ≤ A) (hB : A + 2 * c ≤ B) :
    ∃ x0 : ℝ, ∀ x y D T M N : ℝ, x0 ≤ x → 0 < y → 0 < T → 0 ≤ M → 0 ≤ N →
      M * N ≤ x → x ^ (1 / 100 : ℝ) ≤ D → D ≤ y / Real.sqrt x * Real.log x ^ (-B) →
      T * max M N ≤ x * (max (T / (x / y)) 1) ^ 2 * Real.log x ^ (-3 * A) →
      min (y / Real.sqrt x) (Real.sqrt x / T) *
        (Real.sqrt (D ^ 2 * T + M) * Real.sqrt (D ^ 2 * T + N)) * Real.log x ^ c ≤
        4 * y * D * Real.log x ^ (-A - c) := by
  obtain ⟨x0, hbig⟩ := eventually_log_rpow_le (A + 2 * c) (by norm_num : (0 : ℝ) < 1 / 100)
  refine ⟨max x0 3, ?_⟩
  intro x y D T M N hx hy hT hM hN hMN hD hsize hlen
  have hx3 : 3 ≤ x := (le_max_right _ _).trans hx
  have hx0 : 0 < x := by linarith
  let L := Real.log x
  have hL1 : 1 ≤ L := one_le_log_of_three_le hx3
  have hL : 0 < L := by linarith
  have hD0 : 0 ≤ D := (Real.rpow_nonneg hx0.le _).trans hD
  have hcutoff : L ^ (A + 2 * c) ≤ D := (hbig x ((le_max_left _ _).trans hx)).trans hD
  have hfirst : L ^ (-B) * L ^ c ≤ L ^ (-A - c) := by
    rw [← Real.rpow_add hL]
    exact Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
  have hsecond : L ^ (-(3 * A / 2)) * L ^ c ≤ L ^ (-A - c) := by
    rw [← Real.rpow_add hL]
    exact Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
  have hthird : L ^ c ≤ D * L ^ (-A - c) := by
    have h := mul_le_mul_of_nonneg_right hcutoff (Real.rpow_nonneg hL.le (-A - c))
    rwa [← Real.rpow_add hL, show A + 2 * c + (-A - c) = c by ring] at h
  have hmean := typeII_weighted_mean_bound hx0 hy hD0 hT hM hN hL hMN hsize hlen
  refine (mul_le_mul_of_nonneg_right hmean (Real.rpow_nonneg hL.le _)).trans ?_
  calc
    _ = y * D * (L ^ (-B) * L ^ c) + 2 * y * D * (L ^ (-(3 * A / 2)) * L ^ c) +
        y * L ^ c := by ring
    _ ≤ y * D * L ^ (-A - c) + 2 * y * D * L ^ (-A - c) +
        y * (D * L ^ (-A - c)) :=
          add_le_add
            (add_le_add (mul_le_mul_of_nonneg_left hfirst (by positivity))
              (mul_le_mul_of_nonneg_left hsecond (by positivity)))
            (mul_le_mul_of_nonneg_left hthird hy.le)
    _ = _ := by ring

/-- LEAF: PPS1984 page 532 display 9. If an eight factor block meets
the interval in the prime sum, the product of its dyadic lengths lies
between fixed multiples of the main scale. Class EASY. -/
theorem dyadic_factor_product_bounds {x : ℝ} {N w : Fin 8 → ℝ}
    (hN : ∀ i, 0 < N i) (hw : ∀ i, N i < w i ∧ w i ≤ 2 * N i)
    (hprod : x / 2 < ∏ i, w i) (hprod' : (∏ i, w i) ≤ 2 * x) :
    x / 512 < ∏ i, N i ∧ (∏ i, N i) ≤ 2 * x := by
  have hUpper : (∏ i, w i) ≤ 256 * ∏ i, N i := by
    calc
      _ ≤ ∏ i : Fin 8, 2 * N i :=
        prod_le_prod₀ (fun i _ => ((hN i).trans (hw i).1).le) (fun i _ => (hw i).2)
      _ = _ := by rw [prod_mul_distrib, prod_const, card_univ]; norm_num
  have hLower : (∏ i, N i) ≤ ∏ i, w i :=
    prod_le_prod₀ (fun i _ => (hN i).le) (fun i _ => (hw i).1.le)
  exact ⟨by linarith, hLower.trans hprod'⟩

/-- LEAF: PPS1984 page 532, immediately before display 8. The number of
eight factor tuples of dyadic indices is bounded by the eighth power
of the number of available indices in one factor. Class EASY. -/
theorem dyadic_eight_tuple_count (x : ℝ) (hx : 1 ≤ x) (S : Finset (Fin 8 → ℕ))
    (hS : ∀ j ∈ S, ∀ i, (2 : ℝ) ^ (j i) ≤ 2 * x) :
    (S.card : ℝ) ≤ (1 + Real.log (2 * x) / Real.log 2) ^ (8 : ℕ) := by
  let L := Real.log (2 * x) / Real.log 2
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hL : 0 ≤ L := div_nonneg (Real.log_nonneg (by linarith)) hlog2.le
  have hsub : S ⊆ Fintype.piFinset (fun _ : Fin 8 => range (⌊L⌋₊ + 1)) := by
    intro j hj
    apply Fintype.mem_piFinset.mpr
    intro i
    have h := Real.log_le_log (show (0 : ℝ) < 2 ^ (j i) by positivity) (hS j hj i)
    rw [Real.log_pow] at h
    have hjL : (j i : ℝ) ≤ L := (le_div_iff₀ hlog2).mpr h
    exact mem_range.mpr (Nat.lt_succ_iff.mpr (Nat.le_floor hjL))
  have hc := card_le_card hsub
  rw [Fintype.card_piFinset_const, card_range] at hc
  have hcl : (S.card : ℝ) ≤ ((⌊L⌋₊ : ℝ) + 1) ^ (8 : ℕ) := by exact_mod_cast hc
  calc
    _ ≤ ((⌊L⌋₊ : ℝ) + 1) ^ (8 : ℕ) := hcl
    _ ≤ (1 + L) ^ (8 : ℕ) := pow_le_pow_left₀ (by positivity) (by linarith [Nat.floor_le hL]) _

open MeasureTheory in
/-- LEAF: PPS1984 pages 534 and 535, the quadratic mean value input
to display 18. The hybrid large sieve on the symmetric height interval
also bounds a restricted height interval and a dyadic conductor block.
Class MEDIUM. -/
theorem hybrid_quadratic_dyadic :
    ∃ C : ℝ, 0 < C ∧ ∀ (D : ℕ) (T a b : ℝ), 1 ≤ D → 1 ≤ T →
      -T ≤ a → a ≤ b → b ≤ T → ∀ (M N : ℕ) (f : ℕ → ℂ),
      ∑ q ∈ (Icc 1 D).filter (fun q : ℕ => (D : ℝ) / 2 < (q : ℝ)),
        ∑ χ : DirichletCharacter ℂ q with χ.IsPrimitive,
          ∫ t in Set.Icc a b, ‖∑ n ∈ Icc (M + 1) (M + N),
            f n * χ (n : ZMod q) * (n : ℂ) ^ ((t : ℂ) * Complex.I)‖ ^ 2 ≤
        C * (((M + N : ℕ) : ℝ) + (D : ℝ) ^ 2 * T) *
          ∑ n ∈ Icc (M + 1) (M + N), ‖f n‖ ^ 2 := by
  obtain ⟨C, hC, hlarge⟩ := LeanLab.ExceptionalSet.Decomp1524c.hybrid_large_sieve_proved
  refine ⟨C, hC, ?_⟩
  intro D T a b hD hT ha hab hb M N f
  refine le_trans ?_ (hlarge D hD T hT M N f)
  refine (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
    (fun q _ _ => sum_nonneg fun χ _ => integral_nonneg fun t => sq_nonneg _)).trans ?_
  refine sum_le_sum fun q _ => sum_le_sum fun χ _ => ?_
  let g (t : ℝ) : ℝ :=
    ‖∑ n ∈ Icc (M + 1) (M + N), f n * χ (n : ZMod q) * (n : ℂ) ^ ((t : ℂ) * Complex.I)‖ ^ 2
  change (∫ t in Set.Icc a b, g t) ≤ ∫ t in (-T)..T, g t
  have hg : Continuous g := by
    unfold g
    apply Continuous.pow
    apply Continuous.norm
    refine continuous_finsetSum _ fun n hn => ?_
    have hn0 : (n : ℂ) ≠ 0 := by
      exact_mod_cast (show n ≠ 0 by have := (mem_Icc.mp hn).1; omega)
    exact continuous_const.mul
      ((continuous_const_cpow' hn0).comp (Complex.continuous_ofReal.mul continuous_const))
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab]
  exact intervalIntegral.integral_mono_interval ha hab hb
    (Filter.Eventually.of_forall fun _ => sq_nonneg _) (hg.intervalIntegrable _ _)

open MeasureTheory in
/-- LEAF: PPS1984 page 535 display 18. The two quadratic mean bounds
and the printed length conditions imply the required product mean
bound with the uniform Perron weight. Class MEDIUM. -/
theorem typeII_integral_of_quadratic_bounds {A B c : ℝ} (hA : 4 * c ≤ A) (hB : A + 2 * c ≤ B) :
    ∃ x0 : ℝ, ∀ {ι : Type} (S : Finset ι) (a b x y D T M N C : ℝ),
      x0 ≤ x → 0 < y → 0 < T → 0 ≤ M → 0 ≤ N → 0 ≤ C →
      M * N ≤ x → x ^ (1 / 100 : ℝ) ≤ D → D ≤ y / Real.sqrt x * Real.log x ^ (-B) →
      T * max M N ≤ x * (max (T / (x / y)) 1) ^ 2 * Real.log x ^ (-3 * A) →
      ∀ (F G : ι → ℝ → ℂ),
      (∀ i ∈ S, MemLp (F i) 2 (volume.restrict (Set.Icc a b))) →
      (∀ i ∈ S, MemLp (G i) 2 (volume.restrict (Set.Icc a b))) →
      (∑ i ∈ S, ∫ t in Set.Icc a b, ‖F i t‖ ^ 2) ≤ C * Real.log x ^ c * (D ^ 2 * T + M) →
      (∑ i ∈ S, ∫ t in Set.Icc a b, ‖G i t‖ ^ 2) ≤ C * Real.log x ^ c * (D ^ 2 * T + N) →
      min (y / Real.sqrt x) (Real.sqrt x / T) * (∑ i ∈ S, ∫ t in Set.Icc a b, ‖F i t * G i t‖) ≤
        4 * C * y * D * Real.log x ^ (-A - c) := by
  obtain ⟨x0, hsave⟩ := typeII_save_log hA hB
  refine ⟨max x0 3, ?_⟩
  intro ι S a b x y D T M N C hx hy hT hM hN hC hp hD hd hl F G hF hG hF2 hG2
  let L := Real.log x
  let W := min (y / Real.sqrt x) (Real.sqrt x / T)
  have hx3 : 3 ≤ x := (le_max_right _ _).trans hx
  have hL : 0 < L := Real.log_pos (by linarith)
  have hW : 0 ≤ W := le_min (by positivity) (by positivity)
  have hCL : 0 ≤ C * L ^ c := mul_nonneg hC (Real.rpow_nonneg hL.le _)
  have hs := hsave x y D T M N ((le_max_left _ _).trans hx) hy hT hM hN hp hD hd hl
  have hmean := typeII_integral_cauchy S a b F G hF hG
  let PF := ∑ i ∈ S, ∫ t in Set.Icc a b, ‖F i t‖ ^ 2
  let PG := ∑ i ∈ S, ∫ t in Set.Icc a b, ‖G i t‖ ^ 2
  change W * _ ≤ _
  calc
    _ ≤ W * (Real.sqrt PF * Real.sqrt PG) := mul_le_mul_of_nonneg_left hmean hW
    _ ≤ W * (Real.sqrt (C * L ^ c * (D ^ 2 * T + M)) *
        Real.sqrt (C * L ^ c * (D ^ 2 * T + N))) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul (Real.sqrt_le_sqrt hF2) (Real.sqrt_le_sqrt hG2)
          (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) hW
    _ = C * (W * (Real.sqrt (D ^ 2 * T + M) * Real.sqrt (D ^ 2 * T + N)) * L ^ c) := by
      rw [Real.sqrt_mul hCL, Real.sqrt_mul hCL]
      calc
        _ = (Real.sqrt (C * L ^ c)) ^ 2 *
            (W * (Real.sqrt (D ^ 2 * T + M) * Real.sqrt (D ^ 2 * T + N))) := by ring
        _ = _ := by rw [Real.sq_sqrt hCL]; ring
    _ ≤ C * (4 * y * D * L ^ (-A - c)) := mul_le_mul_of_nonneg_left hs hC
    _ = _ := by ring

open MeasureTheory in
/-- LEAF: PPS1984 page 535 display 18. Two Dirichlet polynomials
satisfying the printed coefficient and length bounds have the claimed
weighted mean on the dyadic conductor block. Class MEDIUM. -/
theorem typeII_hybrid_polynomial_product {A B c : ℝ} (hA : 4 * c ≤ A) (hB : A + 2 * c ≤ B) :
    ∃ C x0 : ℝ, 0 < C ∧ ∀ (x y T a b : ℝ) (D M₁ N₁ M₂ N₂ : ℕ),
      x0 ≤ x → 0 < y → 1 ≤ T → -T ≤ a → a ≤ b → b ≤ T → 1 ≤ D →
      ((M₁ + N₁ : ℕ) : ℝ) * (M₂ + N₂ : ℕ) ≤ x →
      x ^ (1 / 100 : ℝ) ≤ (D : ℝ) → (D : ℝ) ≤ y / Real.sqrt x * Real.log x ^ (-B) →
      T * max (((M₁ + N₁ : ℕ) : ℝ)) (((M₂ + N₂ : ℕ) : ℝ)) ≤
        x * (max (T / (x / y)) 1) ^ 2 * Real.log x ^ (-3 * A) →
      ∀ f g : ℕ → ℂ,
      (∑ n ∈ Icc (M₁ + 1) (M₁ + N₁), ‖f n‖ ^ 2) ≤ Real.log x ^ c →
      (∑ n ∈ Icc (M₂ + 1) (M₂ + N₂), ‖g n‖ ^ 2) ≤ Real.log x ^ c →
      min (y / Real.sqrt x) (Real.sqrt x / T) *
        (∑ q ∈ (Icc 1 D).filter (fun q : ℕ => (D : ℝ) / 2 < (q : ℝ)),
          ∑ χ : DirichletCharacter ℂ q with χ.IsPrimitive,
            ∫ t in Set.Icc a b,
              ‖(∑ n ∈ Icc (M₁ + 1) (M₁ + N₁), f n * χ (n : ZMod q) *
                    (n : ℂ) ^ ((t : ℂ) * Complex.I)) *
                (∑ n ∈ Icc (M₂ + 1) (M₂ + N₂), g n * χ (n : ZMod q) *
                    (n : ℂ) ^ ((t : ℂ) * Complex.I))‖) ≤
        4 * C * y * D * Real.log x ^ (-A - c) := by
  obtain ⟨C, hC, hlarge⟩ := hybrid_quadratic_dyadic
  obtain ⟨x0, hprod⟩ := typeII_integral_of_quadratic_bounds hA hB
  refine ⟨C, max x0 3, hC, ?_⟩
  intro x y T a b D M₁ N₁ M₂ N₂ hx hy hT ha hab hb hD hxlen hDlo hDhi hlen f g hf hg
  let L := Real.log x
  let J := (Icc 1 D).filter (fun q : ℕ => (D : ℝ) / 2 < (q : ℝ))
  let chars (q : ℕ) := (univ : Finset (DirichletCharacter ℂ q)).filter (·.IsPrimitive)
  let S := J.sigma chars
  let P (M N : ℕ) (u : ℕ → ℂ) (i : Sigma fun q : ℕ => DirichletCharacter ℂ q) (t : ℝ) :=
    ∑ n ∈ Icc (M + 1) (M + N), u n * i.2 (n : ZMod i.1) * (n : ℂ) ^ ((t : ℂ) * Complex.I)
  have hLp (M N : ℕ) (u : ℕ → ℂ) (i : Sigma fun q : ℕ => DirichletCharacter ℂ q) :
      MemLp (P M N u i) 2 (volume.restrict (Set.Icc a b)) := by
    have hcont : Continuous (P M N u i) := by
      unfold P
      refine continuous_finsetSum _ fun n hn => ?_
      have hn0 : (n : ℂ) ≠ 0 := by
        exact_mod_cast (show n ≠ 0 by have := (mem_Icc.mp hn).1; omega)
      exact continuous_const.mul
        ((continuous_const_cpow' hn0).comp (Complex.continuous_ofReal.mul continuous_const))
    obtain ⟨K, hK⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont.continuousOn
    let _ : IsFiniteMeasure (volume.restrict (Set.Icc a b)) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact isCompact_Icc.measure_lt_top⟩
    apply MemLp.of_bound hcont.aestronglyMeasurable K
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    exact hK t ht
  have hEnergy (M N : ℕ) (u : ℕ → ℂ)
      (hcoef : (∑ n ∈ Icc (M + 1) (M + N), ‖u n‖ ^ 2) ≤ L ^ c) :
      (∑ i ∈ S, ∫ t in Set.Icc a b, ‖P M N u i t‖ ^ 2) ≤
        C * L ^ c * ((D : ℝ) ^ 2 * T + ((M + N : ℕ) : ℝ)) := by
    rw [show S = J.sigma chars from rfl, sum_sigma]
    refine (hlarge D T a b hD hT ha hab hb M N u).trans ?_
    calc
      _ ≤ C * (((M + N : ℕ) : ℝ) + (D : ℝ) ^ 2 * T) * L ^ c :=
        mul_le_mul_of_nonneg_left hcoef (by positivity)
      _ = _ := by ring
  have h := hprod S a b x y (D : ℝ) T ((M₁ + N₁ : ℕ) : ℝ) ((M₂ + N₂ : ℕ) : ℝ) C
    ((le_max_left _ _).trans hx) hy (zero_lt_one.trans_le hT)
    (Nat.cast_nonneg _) (Nat.cast_nonneg _) hC.le hxlen hDlo hDhi hlen
    (P M₁ N₁ f) (P M₂ N₂ g) (fun i _ => hLp _ _ _ i) (fun i _ => hLp _ _ _ i)
    (hEnergy _ _ _ hf) (hEnergy _ _ _ hg)
  rw [show S = J.sigma chars from rfl, sum_sigma] at h
  exact h

open MeasureTheory in
/-- LEAF: PPS1984 page 535 display 18, its conjugate form on the negative height interval.
The weighted product mean holds for arbitrary window endpoints satisfying
the paper's range. The coefficient functions include the inverse square
root factors from the critical line. Class MEDIUM. -/
theorem typeII_perron_polynomial_product {A B c : ℝ} (hA : 4 * c ≤ A) (hB : A + 2 * c ≤ B) :
    ∃ C x0 : ℝ, 0 < C ∧ ∀ (x y T : ℝ) (D M₁ N₁ M₂ N₂ : ℕ),
      x0 ≤ x → 0 < y → y ≤ x → 1 ≤ T → 1 ≤ D →
      ((M₁ + N₁ : ℕ) : ℝ) * (M₂ + N₂ : ℕ) ≤ x →
      x ^ (1 / 100 : ℝ) ≤ (D : ℝ) → (D : ℝ) ≤ y / Real.sqrt x * Real.log x ^ (-B) →
      T * max (((M₁ + N₁ : ℕ) : ℝ)) (((M₂ + N₂ : ℕ) : ℝ)) ≤
        x * (max (T / (x / y)) 1) ^ 2 * Real.log x ^ (-3 * A) →
      ∀ (f g : ℕ → ℂ) (h z : (q : ℕ) → DirichletCharacter ℂ q → ℝ),
      (∑ n ∈ Icc (M₁ + 1) (M₁ + N₁), ‖f n‖ ^ 2) ≤ Real.log x ^ c →
      (∑ n ∈ Icc (M₂ + 1) (M₂ + N₂), ‖g n‖ ^ 2) ≤ Real.log x ^ c →
      (∀ q χ, 0 ≤ h q χ ∧ h q χ ≤ y) → (∀ q χ, x / 2 ≤ z q χ ∧ z q χ ≤ x) →
      ∑ q ∈ (Icc 1 D).filter (fun q : ℕ => (D : ℝ) / 2 < (q : ℝ)),
        ∑ χ : DirichletCharacter ℂ q with χ.IsPrimitive,
          ∫ t in Set.Icc (T / 2) T,
            ‖(∑ n ∈ Icc (M₁ + 1) (M₁ + N₁), f n * χ (n : ZMod q) *
                  (n : ℂ) ^ ((t : ℂ) * Complex.I)) *
              (∑ n ∈ Icc (M₂ + 1) (M₂ + N₂), g n * χ (n : ZMod q) *
                  (n : ℂ) ^ ((t : ℂ) * Complex.I)) *
              ((((z q χ + h q χ : ℝ) : ℂ) ^ ((1 / 2 : ℂ) - (t : ℂ) * Complex.I) -
                (z q χ : ℂ) ^ ((1 / 2 : ℂ) - (t : ℂ) * Complex.I)) /
                ((1 / 2 : ℂ) - (t : ℂ) * Complex.I))‖ ≤
        C * y * D * Real.log x ^ (-A - c) := by
  obtain ⟨C, x0, hC, hprod⟩ := typeII_hybrid_polynomial_product hA hB
  refine ⟨32 * C, max x0 3, by positivity, ?_⟩
  intro x y T D M₁ N₁ M₂ N₂ hx hy hyx hT hD hxlen hDlo hDhi hlen f g h z hf hg hh hz
  have hx0 : 0 < x := by linarith [(le_max_right x0 3).trans hx]
  have hTp : 0 < T := by linarith
  let J := (Icc 1 D).filter (fun q : ℕ => (D : ℝ) / 2 < (q : ℝ))
  let W := min (y / Real.sqrt x) (Real.sqrt x / T)
  let s (t : ℝ) : ℂ := (1 / 2 : ℂ) - (t : ℂ) * Complex.I
  let w (q : ℕ) (χ : DirichletCharacter ℂ q) (t : ℝ) :=
    ((((z q χ + h q χ : ℝ) : ℂ) ^ s t) - (z q χ : ℂ) ^ s t) / s t
  let P (M N : ℕ) (u : ℕ → ℂ) (q : ℕ) (χ : DirichletCharacter ℂ q) (t : ℝ) :=
    ∑ n ∈ Icc (M + 1) (M + N), u n * χ (n : ZMod q) * (n : ℂ) ^ ((t : ℂ) * Complex.I)
  let F := P M₁ N₁ f
  let G := P M₂ N₂ g
  have hprod' := hprod x y T (T / 2) T D M₁ N₁ M₂ N₂ ((le_max_left _ _).trans hx)
    hy hT (by linarith) (by linarith) le_rfl hD hxlen hDlo hDhi hlen f g hf hg
  have hsRe (t : ℝ) : (s t).re = 1 / 2 := by
    norm_num [s, Complex.sub_re, Complex.mul_re, Complex.div_re]
  have hsIm (t : ℝ) : (s t).im = -t := by
    norm_num [s, Complex.sub_im, Complex.mul_im, Complex.div_im]
  have hweight (q : ℕ) (χ : DirichletCharacter ℂ q) (t : ℝ) (ht : t ∈ Set.Icc (T / 2) T) :
      ‖w q χ t‖ ≤ 8 * W := by
    have ht0 : 0 < t := (half_pos hTp).trans_le ht.1
    have him : (s t).im ≠ 0 := by rw [hsIm]; exact neg_ne_zero.mpr ht0.ne'
    have hw := perron_weight_le hx0 (hh q χ).2 hyx (hh q χ).1
      (hz q χ).1 (hz q χ).2 (hsRe t)
    have hfirst : ‖w q χ t‖ ≤ 8 * (y / Real.sqrt x) := by
      calc
        _ ≤ 4 * y / Real.sqrt x := hw.1
        _ = 4 * (y / Real.sqrt x) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
    have hsecond : ‖w q χ t‖ ≤ 8 * (Real.sqrt x / T) := by
      have hh' := hw.2 him
      rw [hsIm, abs_neg, abs_of_pos ht0] at hh'
      calc
        _ ≤ 4 * Real.sqrt x / t := hh'
        _ ≤ (8 * Real.sqrt x) / T := by
          rw [div_le_div_iff₀ ht0 hTp]
          nlinarith [mul_le_mul_of_nonneg_left ht.1 (Real.sqrt_nonneg x)]
        _ = _ := by ring
    rw [show W = min (y / Real.sqrt x) (Real.sqrt x / T) from rfl,
      mul_min_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 8)]
    exact le_min hfirst hsecond
  have hP (M N : ℕ) (u : ℕ → ℂ) (q : ℕ) (χ : DirichletCharacter ℂ q) : Continuous (P M N u q χ) := by
    unfold P
    refine continuous_finsetSum _ fun n hn => ?_
    have hn0 : (n : ℂ) ≠ 0 := by
      exact_mod_cast (show n ≠ 0 by have := (mem_Icc.mp hn).1; omega)
    exact continuous_const.mul
      ((continuous_const_cpow' hn0).comp (Complex.continuous_ofReal.mul continuous_const))
  have hwcont (q : ℕ) (χ : DirichletCharacter ℂ q) : Continuous (w q χ) := by
    have hZ : 0 < z q χ := (half_pos hx0).trans_le (hz q χ).1
    have hZH : 0 < z q χ + h q χ := hZ.trans_le (le_add_of_nonneg_right (hh q χ).1)
    have hs : Continuous s := continuous_const.sub (Complex.continuous_ofReal.mul continuous_const)
    have h0 (t : ℝ) : s t ≠ 0 := by
      intro hc
      have he := hsRe t
      rw [hc, Complex.zero_re] at he
      norm_num at he
    unfold w
    exact (((continuous_const_cpow' (Complex.ofReal_ne_zero.mpr hZH.ne')).comp hs).sub
      ((continuous_const_cpow' (Complex.ofReal_ne_zero.mpr hZ.ne')).comp hs)).div hs h0
  have hint (q : ℕ) (χ : DirichletCharacter ℂ q) :
      (∫ t in Set.Icc (T / 2) T, ‖F q χ t * G q χ t * w q χ t‖) ≤
        (8 * W) * ∫ t in Set.Icc (T / 2) T, ‖F q χ t * G q χ t‖ := by
    have hFG := (hP M₁ N₁ f q χ).mul (hP M₂ N₂ g q χ)
    rw [← integral_const_mul]
    apply setIntegral_mono_on ((hFG.mul (hwcont q χ)).norm.integrableOn_Icc)
      (hFG.norm.const_mul _).integrableOn_Icc measurableSet_Icc
    intro t ht
    change ‖F q χ t * G q χ t * w q χ t‖ ≤ (8 * W) * ‖F q χ t * G q χ t‖
    rw [norm_mul, mul_comm (8 * W)]
    exact mul_le_mul_of_nonneg_left (hweight q χ t ht) (norm_nonneg _)
  change (∑ q ∈ J, ∑ χ : DirichletCharacter ℂ q with χ.IsPrimitive,
      ∫ t in Set.Icc (T / 2) T, ‖F q χ t * G q χ t * w q χ t‖) ≤ _
  calc
    _ ≤ ∑ q ∈ J, ∑ χ : DirichletCharacter ℂ q with χ.IsPrimitive,
        (8 * W) * ∫ t in Set.Icc (T / 2) T, ‖F q χ t * G q χ t‖ :=
      sum_le_sum fun q _ => sum_le_sum fun χ _ => hint q χ
    _ = 8 * (W * ∑ q ∈ J, ∑ χ : DirichletCharacter ℂ q with χ.IsPrimitive,
        ∫ t in Set.Icc (T / 2) T, ‖F q χ t * G q χ t‖) := by simp only [mul_assoc, mul_sum]
    _ ≤ 8 * (4 * C * y * D * Real.log x ^ (-A - c)) :=
      mul_le_mul_of_nonneg_left hprod' (by norm_num)
    _ = _ := by ring

open MeasureTheory in
open scoped ComplexConjugate in
/-- LEAF: PPS1984 page 535 display 18 on its positive height interval.
Complex conjugation preserves the Perron norm and permutes primitive characters.
The coefficient functions include the inverse square root weights. Class MEDIUM. -/
theorem typeII_perron_polynomial_product_positive {A B c : ℝ} (hA : 4 * c ≤ A) (hB : A + 2 * c ≤ B) :
    ∃ C x0 : ℝ, 0 < C ∧ ∀ (x y T : ℝ) (D M₁ N₁ M₂ N₂ : ℕ),
      x0 ≤ x → 0 < y → y ≤ x → 1 ≤ T → 1 ≤ D →
      ((M₁ + N₁ : ℕ) : ℝ) * (M₂ + N₂ : ℕ) ≤ x →
      x ^ (1 / 100 : ℝ) ≤ (D : ℝ) → (D : ℝ) ≤ y / Real.sqrt x * Real.log x ^ (-B) →
      T * max (((M₁ + N₁ : ℕ) : ℝ)) (((M₂ + N₂ : ℕ) : ℝ)) ≤
        x * (max (T / (x / y)) 1) ^ 2 * Real.log x ^ (-3 * A) →
      ∀ (f g : ℕ → ℂ) (h z : (q : ℕ) → DirichletCharacter ℂ q → ℝ),
      (∑ n ∈ Icc (M₁ + 1) (M₁ + N₁), ‖f n‖ ^ 2) ≤ Real.log x ^ c →
      (∑ n ∈ Icc (M₂ + 1) (M₂ + N₂), ‖g n‖ ^ 2) ≤ Real.log x ^ c →
      (∀ q χ, 0 ≤ h q χ ∧ h q χ ≤ y) → (∀ q χ, x / 2 ≤ z q χ ∧ z q χ ≤ x) →
      ∑ q ∈ (Icc 1 D).filter (fun q : ℕ => (D : ℝ) / 2 < (q : ℝ)),
        ∑ χ : DirichletCharacter ℂ q with χ.IsPrimitive,
          ∫ t in Set.Icc (T / 2) T,
            ‖(∑ n ∈ Icc (M₁ + 1) (M₁ + N₁), f n * χ (n : ZMod q) *
                  (n : ℂ) ^ (-(t : ℂ) * Complex.I)) *
              (∑ n ∈ Icc (M₂ + 1) (M₂ + N₂), g n * χ (n : ZMod q) *
                  (n : ℂ) ^ (-(t : ℂ) * Complex.I)) *
              ((((z q χ + h q χ : ℝ) : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * Complex.I) -
                (z q χ : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)) /
                ((1 / 2 : ℂ) + (t : ℂ) * Complex.I))‖ ≤
        C * y * D * Real.log x ^ (-A - c) := by
  obtain ⟨C, x0, hC, hneg⟩ := typeII_perron_polynomial_product hA hB
  refine ⟨C, max x0 3, hC, ?_⟩
  intro x y T D M₁ N₁ M₂ N₂ hx hy hyx hT hD hlenprod hDlo hDhi hlen f g h z hf hg hh hz
  have hx0 : 0 < x := by linarith [(le_max_right x0 3).trans hx]
  have hmain := hneg x y T D M₁ N₁ M₂ N₂ ((le_max_left _ _).trans hx)
    hy hyx hT hD hlenprod hDlo hDhi hlen (fun n => conj (f n)) (fun n => conj (g n))
    (fun q χ => h q χ⁻¹) (fun q χ => z q χ⁻¹)
    (by simpa only [Complex.norm_conj] using hf) (by simpa only [Complex.norm_conj] using hg)
    (fun q χ => hh q χ⁻¹) (fun q χ => hz q χ⁻¹)
  refine le_trans (le_of_eq ?_) hmain
  apply sum_congr rfl
  intro q _
  have hinv (χ : DirichletCharacter ℂ q) (hχ : χ ∈ univ.filter fun ψ : DirichletCharacter ℂ q => ψ.IsPrimitive) :
      χ⁻¹ ∈ univ.filter fun ψ : DirichletCharacter ℂ q => ψ.IsPrimitive := by
    have hp := (mem_filter.mp hχ).2
    exact mem_filter.mpr ⟨mem_univ _, by
      simpa only [DirichletCharacter.IsPrimitive, DirichletCharacter.conductor_inv] using hp⟩
  refine sum_bij' (fun χ _ => χ⁻¹) (fun χ _ => χ⁻¹) hinv hinv
    (fun χ _ => inv_inv χ) (fun χ _ => inv_inv χ) ?_
  intro χ _
  apply setIntegral_congr_fun measurableSet_Icc
  intro t _
  simp only [inv_inv]
  let sp : ℂ := 1 / 2 + (t : ℂ) * Complex.I
  let sm : ℂ := 1 / 2 - (t : ℂ) * Complex.I
  let Z := z q χ
  let H := h q χ
  have hsp : conj sp = sm := by
    simp [sp, sm, Complex.conj_I, sub_eq_add_neg, map_ofNat]
  have harg (r : ℝ) (hr : 0 ≤ r) : (r : ℂ).arg ≠ Real.pi := by
    rw [Complex.arg_ofReal_of_nonneg hr]
    exact Real.pi_ne_zero.symm
  have hpow (r : ℝ) (hr : 0 ≤ r) (v : ℂ) :
      conj ((r : ℂ) ^ v) = (r : ℂ) ^ conj v := by
    simpa only [Complex.conj_ofReal] using (Complex.cpow_conj (r : ℂ) v (harg r hr)).symm
  have hpowN (n : ℕ) :
      conj ((n : ℂ) ^ (-(t : ℂ) * Complex.I)) = (n : ℂ) ^ ((t : ℂ) * Complex.I) := by
    rw [← Complex.ofReal_natCast, hpow _ (Nat.cast_nonneg n)]
    simp [Complex.conj_I]
  have hP (M N : ℕ) (u : ℕ → ℂ) :
      conj (∑ n ∈ Icc (M + 1) (M + N), u n * χ (n : ZMod q) *
        (n : ℂ) ^ (-(t : ℂ) * Complex.I)) =
      ∑ n ∈ Icc (M + 1) (M + N), conj (u n) * χ⁻¹ (n : ZMod q) *
        (n : ℂ) ^ ((t : ℂ) * Complex.I) := by
    simp only [map_sum, map_mul, hpowN, ← RCLike.star_def, MulChar.star_apply']
  have hZ : 0 ≤ Z := (by linarith : (0 : ℝ) ≤ x / 2).trans (hz q χ).1
  have hZH : 0 ≤ Z + H := add_nonneg hZ (hh q χ).1
  have hw : conj ((((Z + H : ℝ) : ℂ) ^ sp - (Z : ℂ) ^ sp) / sp) =
      ((((Z + H : ℝ) : ℂ) ^ sm - (Z : ℂ) ^ sm) / sm) := by
    rw [map_div₀, map_sub, hpow _ hZH, hpow _ hZ, hsp]
  change ‖(∑ n ∈ Icc (M₁ + 1) (M₁ + N₁), f n * χ (n : ZMod q) *
      (n : ℂ) ^ (-(t : ℂ) * Complex.I)) *
      (∑ n ∈ Icc (M₂ + 1) (M₂ + N₂), g n * χ (n : ZMod q) *
        (n : ℂ) ^ (-(t : ℂ) * Complex.I)) *
      ((((Z + H : ℝ) : ℂ) ^ sp - (Z : ℂ) ^ sp) / sp)‖ = _
  conv_lhs =>
    rw [← Complex.norm_conj, map_mul, map_mul, hP, hP, hw]

end LeanLab.Halupczok2012.Feed1122LargeModuliS136Char
