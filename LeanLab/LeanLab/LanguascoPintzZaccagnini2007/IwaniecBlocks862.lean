import LeanLab.LanguascoPintzZaccagnini2007.IwaniecRegion862
import LeanLab.LanguascoPintzZaccagnini2007.SPLIT_iwaniec_blocks_lemma7_1129

/-!
Partial summation and numerical comparisons for Iwaniec 1974 pages 101 and 102.
AI wrote the Lean code. Goldbach is open.
-/

namespace LeanLab.LPZ2007

open Finset Filter

noncomputable section

/-- Iwaniec 1974 page 101, Lemma 7. Conditional on the prefix bounds from Lemma 6 at
imaginary part `-s.im`, partial summation supplies the weight `N ^ (-s.re)`. -/
theorem iwaniec_lemma7_of_lemma6_prefix862
    (c : ℕ) (ψ : DirichletCharacter ℂ c) (s : ℂ) (hs : 0 < s.re)
    (z : ℝ) (N M : ℕ) (hN : 1 ≤ N) (hNM : N < M)
    (hprefix : ∀ M' : ℕ, N < M' → M' ≤ M →
      ‖∑ n ∈ Finset.Ico N M', ψ (n : ZMod c) *
          (n : ℂ) ^ (-(s.im : ℂ) * Complex.I)‖ ≤
        iwGammaK1129 (200 * z) * (N : ℝ) ^ (1 - iwEpsK1129 (600 * z))) :
    ‖iwPart1122 ψ s N M‖ ≤
      iwGammaK1129 (200 * z) * (N : ℝ) ^ (1 - s.re - iwEpsK1129 (600 * z)) := by
  let K := M - N
  let a (j : ℕ) : ℂ := ψ ((N + j : ℕ) : ZMod c) *
    ((N + j : ℕ) : ℂ) ^ (-(s.im : ℂ) * Complex.I)
  let w (j : ℕ) : ℝ := ((N + j : ℕ) : ℝ) ^ (-s.re)
  let B := iwGammaK1129 (200 * z) * (N : ℝ) ^ (1 - iwEpsK1129 (600 * z))
  have hB : 0 ≤ B := by dsimp [B, iwGammaK1129]; positivity
  have hw (j : ℕ) : 0 ≤ w j := by dsimp [w]; positivity
  have hanti : Antitone w := by
    intro i j hij
    apply Real.rpow_le_rpow_of_nonpos (by positivity)
      (by exact_mod_cast Nat.add_le_add_left hij N)
    linarith
  have hpref (j : ℕ) (hj : j ≤ K) : ‖∑ i ∈ Finset.range j, a i‖ ≤ B := by
    rcases Nat.eq_zero_or_pos j with rfl | hj0
    · simpa using hB
    have h := hprefix (N + j) (by omega) (by dsimp [K] at hj; omega)
    rw [Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel_left] at h
    simpa only [a, B, Nat.add_comm] using h
  have hsadd : -s = (-(s.im : ℂ) * Complex.I) + ((-s.re : ℝ) : ℂ) := by
    apply Complex.ext <;> simp
  have hterm (j : ℕ) :
      ψ ((N + j : ℕ) : ZMod c) * ((N + j : ℕ) : ℂ) ^ (-s) = w j • a j := by
    have hn : 0 < N + j := by omega
    rw [hsadd, Complex.cpow_add _ _ (by exact_mod_cast hn.ne')]
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_cpow (by positivity)]
    simp only [w, a, Complex.real_smul, Complex.ofReal_natCast]
    ring
  have heq : iwPart1122 ψ s N M = ∑ j ∈ Finset.range K, w j • a j := by
    unfold iwPart1122
    rw [Finset.sum_Ico_eq_sum_range]
    exact Finset.sum_congr rfl fun j _ => by
      simpa only [Nat.add_comm] using hterm j
  have hdiff (i : ℕ) (hi : i ∈ Finset.range (K - 1)) :
      ‖(w (i + 1) - w i) • ∑ j ∈ Finset.range (i + 1), a j‖ ≤
        (w i - w (i + 1)) * B := by
    have hneg : w (i + 1) - w i ≤ 0 := sub_nonpos.mpr (hanti (Nat.le_succ i))
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonpos hneg, neg_sub]
    exact mul_le_mul_of_nonneg_left (hpref (i + 1) (by
      have hi' := Finset.mem_range.mp hi
      omega)) (sub_nonneg.mpr (hanti (Nat.le_succ i)))
  have hbound : ‖iwPart1122 ψ s N M‖ ≤ w 0 * B := by
    rw [heq, Finset.sum_range_by_parts w a]
    refine (norm_sub_le _ _).trans ?_
    have hmain : ‖w (K - 1) • ∑ i ∈ Finset.range K, a i‖ ≤ w (K - 1) * B := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hw _)]
      exact mul_le_mul_of_nonneg_left (hpref K le_rfl) (hw _)
    refine (add_le_add hmain ((norm_sum_le _ _).trans (Finset.sum_le_sum hdiff))).trans_eq ?_
    rw [← Finset.sum_mul, Finset.sum_range_sub']
    ring
  refine hbound.trans_eq ?_
  simp only [w, B, add_zero]
  calc
    _ = iwGammaK1129 (200 * z) * ((N : ℝ) ^ (-s.re) *
        (N : ℝ) ^ (1 - iwEpsK1129 (600 * z))) := by ring
    _ = _ := by
      rw [← Real.rpow_add (by positivity)]
      rw [show -s.re + (1 - iwEpsK1129 (600 * z)) =
        1 - s.re - iwEpsK1129 (600 * z) by ring]

/-- Iwaniec 1974 page 101, Lemma 7, conditional on the closed interval bound in Lemma 6.
In the half-open encoding the first prefix has one term and is bounded separately. -/
theorem iwaniec_lemma7_of_lemma6_closed862
    (c : ℕ) (ψ : DirichletCharacter ℂ c) (s : ℂ) (hs : 0 < s.re)
    (z : ℝ) (hz : 1 / 2 ≤ z) (N M : ℕ) (hNM : N < M) (hM : M ≤ 2 * N)
    (h6 : ∀ U : ℕ, N < U → U < 2 * N →
      ‖∑ n ∈ Finset.Icc N U, ψ (n : ZMod c) *
          (n : ℂ) ^ (-(s.im : ℂ) * Complex.I)‖ <
        iwGammaK1129 (200 * z) * (N : ℝ) ^ (1 - iwEpsK1129 (600 * z))) :
    ‖iwPart1122 ψ s N M‖ ≤
      iwGammaK1129 (200 * z) * (N : ℝ) ^ (1 - s.re - iwEpsK1129 (600 * z)) := by
  have hN : 1 ≤ N := by omega
  refine iwaniec_lemma7_of_lemma6_prefix862 c ψ s hs z N M hN hNM ?_
  intro U hNU hUM
  by_cases hU : U = N + 1
  · subst U
    rw [show Finset.Ico N (N + 1) = {N} by simp, Finset.sum_singleton, norm_mul,
      Complex.norm_natCast_cpow_of_pos hN]
    have hone : (-(s.im : ℂ) * Complex.I).re = 0 := by simp
    rw [hone, Real.rpow_zero, mul_one]
    refine (DirichletCharacter.norm_le_one ψ _).trans ?_
    have hΓ : 1 ≤ iwGammaK1129 (200 * z) := Real.one_le_exp (by
      change 0 ≤ 200 * z * Real.log (6 * (200 * z)) ^ 2
      exact mul_nonneg (by linarith) (sq_nonneg _))
    have h1 : 1 ≤ (3 * (600 * z)) ^ 2 := by nlinarith
    have h2 : 1 ≤ Real.log (6 * (600 * z)) := by
      rw [Real.le_log_iff_exp_le (by linarith)]
      linarith [Real.exp_one_lt_d9]
    have hε : iwEpsK1129 (600 * z) ≤ 1 := by
      unfold iwEpsK1129
      calc
        _ ≤ 1 * (Real.log (6 * (600 * z)))⁻¹ :=
          mul_le_mul_of_nonneg_right (inv_le_one_of_one_le₀ h1) (by positivity)
        _ ≤ 1 := by simpa using inv_le_one_of_one_le₀ h2
    have hp : 1 ≤ (N : ℝ) ^ (1 - iwEpsK1129 (600 * z)) :=
      Real.one_le_rpow (by exact_mod_cast hN) (sub_nonneg.mpr hε)
    exact one_le_mul_of_one_le_of_one_le hΓ hp
  · have hIcc : Finset.Ico N U = Finset.Icc N (U - 1) := by
      ext k
      simp only [Finset.mem_Ico, Finset.mem_Icc]
      omega
    rw [hIcc]
    exact (h6 (U - 1) (by omega) (by omega)).le

/-- The radius bound proposed in DecompF10192 fails at `l = 2`. -/
theorem iwaniec_eta_gt_one_third_at_two862 :
    (1 / 3 : ℝ) < (Real.sqrt 2 * Real.log (2 * 2) ^ (3 / 4 : ℝ))⁻¹ := by
  have hlog : 1 < Real.log (2 * 2) := by
    rw [Real.lt_log_iff_exp_lt (by norm_num)]
    linarith [Real.exp_one_lt_d9]
  have hlog2 : Real.log (2 * 2) < 2 := by
    rw [Real.log_mul (by norm_num) (by norm_num)]
    linarith [Real.log_two_lt_d9]
  have hpow : Real.log (2 * 2) ^ (3 / 4 : ℝ) < 2 := by
    calc
      _ < Real.log (2 * 2) ^ (1 : ℝ) :=
        Real.rpow_lt_rpow_of_exponent_lt hlog (by norm_num)
      _ < 2 := by rwa [Real.rpow_one]
  have hs : Real.sqrt 2 < (3 / 2 : ℝ) := by
    rw [Real.sqrt_lt (by norm_num)] <;> norm_num
  have hpos : 0 < Real.sqrt 2 * Real.log (2 * 2) ^ (3 / 4 : ℝ) :=
    mul_pos (Real.sqrt_pos.mpr (by norm_num)) (Real.rpow_pos_of_pos (by linarith) _)
  rw [one_div]
  apply inv_strictAnti₀ hpos
  nlinarith [mul_pos (sub_pos.mpr hs) (sub_pos.mpr hpow),
    mul_nonneg (Real.sqrt_nonneg 2) (sub_pos.mpr hpow).le]


/-- The lower cutoff in DecompF10192 exceeds the ceiling of the actual cutoff at `l = 4096`. -/
theorem iwaniec_y_ceiling_lt_overstated_bound862 :
    (⌈iwY1122 4096⌉₊ : ℝ) <
      Real.exp (15 * 4096 * Real.log (2 * 4096) ^ (3 / 4 : ℝ)) := by
  let u := Real.log (2 * 4096)
  let a := 60 * ((4096 : ℝ) * u) ^ (3 / 4 : ℝ)
  have hu : 1 < u := by
    apply (Real.lt_log_iff_exp_lt (by norm_num)).mpr
    linarith [Real.exp_one_lt_d9]
  have h4096 : (4096 : ℝ) ^ (3 / 4 : ℝ) = 512 := by
    rw [show (4096 : ℝ) = 8 ^ (4 : ℝ) by norm_num]
    rw [← Real.rpow_mul (by norm_num)]
    norm_num
  have ha : a = 60 * 512 * u ^ (3 / 4 : ℝ) := by
    dsimp [a]
    rw [Real.mul_rpow (by norm_num) (by linarith), h4096, mul_assoc]
  have hE : 2 ≤ Real.exp a := by
    have hup := Real.one_le_rpow hu.le (show (0 : ℝ) ≤ 3 / 4 by norm_num)
    linarith [Real.add_one_le_exp a]
  have hceiling := Nat.ceil_lt_add_one ((Real.exp_pos a).le)
  calc
    (⌈iwY1122 4096⌉₊ : ℝ) < Real.exp a + 1 := hceiling
    _ ≤ Real.exp a * Real.exp a := by nlinarith
    _ = Real.exp (15 * 4096 * u ^ (3 / 4 : ℝ)) := by
      rw [← Real.exp_add, ha]
      congr 1
      ring

/-- Iwaniec 1974 pages 101 and 102. At the first circle centre a primitive character
has middle blocks with `z ≥ 1/2`. This gives a counterexample to the claimed strict
upper bound on `z` in DecompF10192. -/
theorem iwaniec_circle16_middle_contains_large_z862 (q : ℕ) (hq : 3 ≤ q)
    (χ : DirichletCharacter ℂ q) (hprim : χ.IsPrimitive) :
    ∃ (γ : ℝ) (N : ℕ), let l := Real.log ((q : ℝ) * (|γ| + 3))
      ⌈iwY1122 l⌉₊ ≤ N ∧ (∏ p ∈ q.primeFactors, p : ℕ) ^ 100 < N ∧
      N ≤ ⌊iwZ1122 l⌋₊ ∧ 1 / 2 ≤ iwZexp1129 χ.conductor γ N := by
  let d := (∏ p ∈ q.primeFactors, p : ℕ)
  have hd : 1 ≤ d := Nat.one_le_of_lt (Finset.prod_pos
    fun p hp => (Nat.prime_of_mem_primeFactors hp).pos)
  have hdR : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hr : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (show 0 < q by omega)
  have hb : Filter.Tendsto (fun t : ℝ => (q : ℝ) * (|t| + 3)) Filter.atTop Filter.atTop := by
    apply (tendsto_const_mul_atTop_of_pos hr).mpr
    exact tendsto_atTop_mono (fun t => le_trans (le_abs_self t) (by linarith)) tendsto_id
  have h : ∀ᶠ t : ℝ in Filter.atTop,
      iwaniecDenom481 q t < (4 * 10 ^ 4 / 60) *
        Real.log ((q : ℝ) * (|t| + 3)) ∧ (d : ℝ) ^ 100 < (q : ℝ) * (|t| + 3) :=
    (iwaniec_denom_lt_classical_eventually862 q (by omega) _ (by norm_num)).and
      (hb.eventually_gt_atTop _)
  obtain ⟨γ, hden, hbig⟩ := h.exists
  let l := Real.log ((q : ℝ) * (|γ| + 3))
  let Y := iwY1122 l
  let N := ⌈Real.exp l⌉₊
  have hx : 0 < (q : ℝ) * (|γ| + 3) := mul_pos hr (by positivity)
  have he : Real.exp l = (q : ℝ) * (|γ| + 3) := Real.exp_log hx
  have hp := iwaniec_radical_le_two_oddRad1122 q
  have hpR : (d : ℝ) ≤ 2 * (oddRad131 q : ℝ) := by exact_mod_cast hp
  have hrad := Real.log_nonneg (hdR.trans hpR)
  have hY : Y ≤ Real.exp l := by
    unfold Y iwY1122
    rw [Real.exp_le_exp]
    change 4 * 10 ^ 4 * (Real.log (2 * (oddRad131 q : ℝ)) +
      (l * Real.log (2 * l)) ^ (3 / 4 : ℝ)) < (4 * 10 ^ 4 / 60) * l at hden
    linarith
  have hNlow : Real.exp l ≤ (N : ℝ) := Nat.le_ceil _
  have hdN : d ^ 100 < N := by
    have hh : (d : ℝ) ^ 100 < (N : ℝ) := by rw [he] at hNlow; exact hbig.trans_le hNlow
    exact_mod_cast hh
  have hNgt : (1 : ℝ) < (N : ℝ) := by
    have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1) hdR 100
    rw [one_pow] at this
    have hh : (d : ℝ) ^ 100 < (N : ℝ) := by exact_mod_cast hdN
    exact this.trans_lt hh
  have he2 : 2 ≤ Real.exp l := by
    rw [he]
    have hqR : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
    nlinarith [abs_nonneg γ]
  have hNup : (N : ℝ) ≤ iwZ1122 l := by
    have hceil : (N : ℝ) < Real.exp l + 1 := Nat.ceil_lt_add_one (Real.exp_pos l).le
    unfold iwZ1122
    rw [two_mul, Real.exp_add]
    nlinarith
  refine ⟨γ, N, Nat.ceil_mono hY, hdN, ?_, ?_⟩
  · exact (Nat.le_floor_iff (Real.exp_pos _).le).mpr hNup
  · rw [iwZexp1129, show χ.conductor = q from hprim, le_div_iff₀ (Real.log_pos hNgt)]
    have hb := Real.log_le_log (show 0 < (N : ℝ) by linarith) hNup
    rw [iwZ1122, Real.log_exp] at hb
    change 1 / 2 * Real.log (N : ℝ) ≤ l
    linarith

/-- The large log estimate tolerates the extra logarithm from the displaced circles. -/
theorem iwaniec_lemma7_bound_at_large_log862 (l z : ℝ) (hl : 4096 ≤ l)
    (hu : 4096 ≤ Real.log (2 * l)) (hz : 1 / 2 ≤ z)
    (hzu : z ≤ (101 / 100) * (l / (60 * (l * Real.log (2 * l)) ^ (3 / 4 : ℝ)))) :
    let η := (Real.sqrt l * Real.log (2 * l) ^ (3 / 4 : ℝ))⁻¹
    η < iwEpsK1129 (600 * z) ∧
      3 * l * iwGammaK1129 (200 * z) * (iwY1122 l) ^ (η - iwEpsK1129 (600 * z)) < 1 := by
  let u := Real.log (2 * l)
  let x := l ^ (1 / 4 : ℝ)
  let y := u ^ (3 / 4 : ℝ)
  let a := 60 * (l * u) ^ (3 / 4 : ℝ)
  let w := (101 / 100 : ℝ) * (x / (60 * y))
  let η := (Real.sqrt l * y)⁻¹
  let G := Real.log (6 * (200 * z))
  let E := Real.log (6 * (600 * z))
  have hl0 : 0 < l := by linarith
  have hu0 : 0 < u := by dsimp [u]; linarith
  have hx : 0 < x := Real.rpow_pos_of_pos hl0 _
  have hy : 0 < y := Real.rpow_pos_of_pos hu0 _
  have ha0 : 0 < a := by dsimp [a]; positivity
  have hx4 : x ^ 4 = l := by
    dsimp [x]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hl0.le]
    norm_num
  have hy4 : y ^ 4 = u ^ 3 := by
    dsimp [y]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hu0.le]
    norm_num
  have h4096 : (4096 : ℝ) ^ (1 / 4 : ℝ) = 8 := by
    rw [show (4096 : ℝ) = 8 ^ (4 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
    norm_num
  have hx8 : 8 ≤ x := by
    rw [← h4096]
    exact Real.rpow_le_rpow (by norm_num) hl (by norm_num)
  have hu8 : 8 ≤ u ^ (1 / 4 : ℝ) := by
    rw [← h4096]
    exact Real.rpow_le_rpow (by norm_num) hu (by norm_num)
  have hy64 : 64 ≤ y := by
    have hpow := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 8) hu8 3
    rw [← Real.rpow_natCast (u ^ (1 / 4 : ℝ)) 3, ← Real.rpow_mul hu0.le] at hpow
    norm_num at hpow
    exact (by norm_num : (64 : ℝ) ≤ 512).trans hpow
  have huy : 8 * y ≤ u := by
    have h := mul_le_mul_of_nonneg_left hu8 hy.le
    rw [show y * u ^ (1 / 4 : ℝ) = u by
      dsimp [y]
      rw [← Real.rpow_add hu0]
      norm_num] at h
    nlinarith
  have ha : a = 60 * x ^ 3 * y := by
    dsimp [a, x, y]
    rw [Real.mul_rpow hl0.le hu0.le, ← Real.rpow_natCast (l ^ (1 / 4 : ℝ)) 3,
      ← Real.rpow_mul hl0.le]
    norm_num
    ring
  have hza : l / a = x / (60 * y) := by
    rw [ha]
    apply (div_eq_div_iff (by positivity) (by positivity)).2
    rw [← hx4]
    ring
  have hzw : z ≤ w := by
    change z ≤ (101 / 100 : ℝ) * (l / a) at hzu
    rw [hza] at hzu
    exact hzu
  have hηa : η * a = 60 * x := by
    have hsqrt : Real.sqrt l = x ^ 2 := by
      dsimp [x]
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hl0.le]
      norm_num
    dsimp [η]
    rw [hsqrt, ha]
    field_simp
  have hGEpos : 0 ≤ G ∧ 0 < E :=
    ⟨Real.log_nonneg (by linarith), Real.log_pos (by linarith)⟩
  have hE : E ≤ u / 4 := by
    have harg : 6 * (600 * z) ≤ x := by
      calc
        _ ≤ 6 * (600 * w) := by linarith
        _ = (303 / 5 : ℝ) * x / y := by dsimp [w]; ring
        _ ≤ x := by
          rw [div_le_iff₀ hy]
          nlinarith [mul_nonneg hx.le (sub_nonneg.mpr hy64)]
    have hlogx : Real.log x = Real.log l / 4 := by
      dsimp [x]
      rw [Real.log_rpow hl0]
      ring
    have hlu : Real.log l ≤ u := Real.log_le_log hl0 (by linarith)
    calc
      E ≤ Real.log x := Real.log_le_log (by linarith) harg
      _ ≤ u / 4 := by rw [hlogx]; linarith
  have hG : G ≤ u / 4 :=
    (Real.log_le_log (by linarith : 0 < 6 * (200 * z)) (by linarith : 6 * (200 * z) ≤ 6 * (600 * z))).trans hE
  have hγ : (200 * z) * G ^ 2 ≤ (101 / 480) * (x * (u ^ 2 / y)) := by
    have hsq := pow_le_pow_left₀ hGEpos.1 hG 2
    calc
      _ ≤ (200 * z) * (u / 4) ^ 2 := mul_le_mul_of_nonneg_left hsq (by linarith)
      _ ≤ (200 * w) * (u / 4) ^ 2 := by gcongr
      _ = _ := by dsimp [w]; field_simp; ring
  have hε : (40000 / 153015) * (x * (u ^ 2 / y)) ≤ iwEpsK1129 (600 * z) * a := by
    have heq : y ^ 3 / u = u ^ 2 / y := by
      apply (div_eq_div_iff hu0.ne' hy.ne').2
      calc
        _ = y ^ 4 := by ring
        _ = u ^ 3 := hy4
        _ = _ := by ring
    have hsq : (3 * (600 * z)) ^ 2 ≤ (3 * (600 * w)) ^ 2 :=
      pow_le_pow_left₀ (by linarith) (by linarith) 2
    have hEp := hGEpos.2
    have hsqp : 0 < (3 * (600 * z)) ^ 2 := by positivity
    unfold iwEpsK1129
    change _ ≤ (((3 * (600 * z)) ^ 2)⁻¹ * E⁻¹) * a
    calc
      _ = (40000 / 153015) * (x * (y ^ 3 / u)) := by rw [heq]
      _ = (100 / 101 : ℝ) ^ 2 * (x * y ^ 3 / (15 * (u / 4))) := by
        field_simp
        norm_num
      _ ≤ (100 / 101 : ℝ) ^ 2 * (x * y ^ 3 / (15 * E)) :=
        mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (by positivity)
          (by positivity) (by linarith)) (by positivity)
      _ = (((3 * (600 * w)) ^ 2)⁻¹ * E⁻¹) * a := by
        rw [ha]
        dsimp [w]
        field_simp
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (inv_anti₀ hsqp hsq) (by positivity)) ha0.le
  have hratio : 8 * u ≤ u ^ 2 / y := by
    rw [le_div_iff₀ hy]
    nlinarith [mul_nonneg hu0.le (sub_nonneg.mpr huy)]
  have hscaled := mul_le_mul_of_nonneg_left hratio hx.le
  have hsmall : 60 * x ≤ x * u / 15 := by
    have h900 : 900 ≤ u := by dsimp [u]; linarith
    nlinarith [mul_nonneg hx.le (sub_nonneg.mpr h900)]
  have hlarge : 3 * u ≤ 2 / 5 * x * u := by
    nlinarith [mul_nonneg hu0.le (sub_nonneg.mpr hx8)]
  have hmargin : 2 * u < iwEpsK1129 (600 * z) * a - η * a - (200 * z) * G ^ 2 := by
    nlinarith [hε, hγ, hscaled, hsmall, hlarge, hηa]
  have hlog : Real.log (3 * l) ≤ 2 * u := by
    calc
      _ ≤ Real.log (2 * (2 * l)) := Real.log_le_log (by positivity) (by linarith)
      _ = Real.log 2 + u := by rw [Real.log_mul (by norm_num) (by positivity), show Real.log (2 * l) = u from rfl]
      _ ≤ _ := by dsimp [u]; linarith [Real.log_two_lt_d9]
  change η < iwEpsK1129 (600 * z) ∧
    3 * l * Real.exp ((200 * z) * G ^ 2) *
      (Real.exp a) ^ (η - iwEpsK1129 (600 * z)) < 1
  constructor
  · have hh : η * a < iwEpsK1129 (600 * z) * a := by
      nlinarith [mul_nonneg (by linarith : 0 ≤ 200 * z) (sq_nonneg G)]
    exact lt_of_mul_lt_mul_right hh ha0.le
  · rw [← Real.exp_mul]
    conv_lhs => rw [← Real.exp_log (show 0 < 3 * l by positivity)]
    rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_zero, Real.exp_lt_exp]
    nlinarith only [hmargin, hlog]

/-- The numerical step in the proof of Lemma 8 holds once both logarithmic
parameters exceed 4096 and the middle interval is nonempty. -/
theorem iwaniec_easy_computation_at_large_log862 (l : ℝ) (hl : 4096 ≤ l)
    (hu : 4096 ≤ Real.log (2 * l)) (hYZ : iwY1122 l ≤ iwZ1122 l) :
    let a := 60 * (l * Real.log (2 * l)) ^ (3 / 4 : ℝ)
    let z := l / a
    let η := (Real.sqrt l * Real.log (2 * l) ^ (3 / 4 : ℝ))⁻¹
    η < iwEpsK1129 (600 * z) ∧
      3 * l * iwGammaK1129 (200 * z) * (iwY1122 l) ^ (η - iwEpsK1129 (600 * z)) < 1 := by
  let a := 60 * (l * Real.log (2 * l)) ^ (3 / 4 : ℝ)
  have ha : 0 < a := by dsimp [a]; positivity
  have hal : a ≤ 2 * l := by
    rw [iwY1122, iwZ1122, Real.exp_le_exp] at hYZ
    exact hYZ
  have hz : 1 / 2 ≤ l / a := by rw [le_div_iff₀ ha]; linarith
  have hz' : l / a ≤ (101 / 100) * (l / a) := by
    have h := mul_le_mul_of_nonneg_right (show (1 : ℝ) ≤ 101 / 100 by norm_num)
      (show 0 ≤ l / a by linarith)
    simpa only [one_mul] using h
  exact iwaniec_lemma7_bound_at_large_log862 l (l / a) hl hu hz hz'

/-- For sufficiently large logarithmic height, Lemma 7 reaches the first circle target.
This comparison also covers the second circle, whose target is twice as large. -/
theorem iwaniec_residual_empty_at_large_log862 (q c : ℕ) (hc : 1 ≤ c) (hcq : c ≤ q)
    (γ l η θ τ r : ℝ) (hl : l = Real.log ((q : ℝ) * (|γ| + 3)))
    (hlbig : 4096 ≤ l) (hlogbig : 4096 ≤ Real.log (2 * l))
    (hη : η = (Real.sqrt l * Real.log (2 * l) ^ (3 / 4 : ℝ))⁻¹)
    (hθ : 0 ≤ θ) (hτ : |τ| ≤ 2 * |γ|) (hr : r ≤ η)
    (s : ℂ) (hs : s ∈ Metric.ball (((1 + 5 * θ : ℝ) : ℂ) + (τ : ℂ) * Complex.I) r)
    (N : ℕ) (hNY : ⌈iwY1122 l⌉₊ ≤ N) (hz : 1 / 2 ≤ iwZexp1129 c s.im N) :
    iwGammaK1129 (200 * iwZexp1129 c s.im N) *
      (N : ℝ) ^ (1 - s.re - iwEpsK1129 (600 * iwZexp1129 c s.im N)) < 1 / (3 * l) := by
  let centre : ℂ := (((1 + 5 * θ : ℝ) : ℂ) + (τ : ℂ) * Complex.I)
  let a := 60 * (l * Real.log (2 * l)) ^ (3 / 4 : ℝ)
  let z := iwZexp1129 c s.im N
  have hl0 : 0 < l := by linarith
  have ha : 0 < a := by dsimp [a]; positivity
  have hη1 : η ≤ 1 := by
    rw [hη]
    apply inv_le_one_of_one_le₀
    exact one_le_mul_of_one_le_of_one_le
      (Real.one_le_sqrt.mpr (by linarith)) (Real.one_le_rpow (by linarith) (by norm_num))
  have hcr : centre.re = 1 + 5 * θ := by simp [centre, Complex.mul_re]
  have hci : centre.im = τ := by simp [centre, Complex.mul_im]
  have hd : ‖s - centre‖ ≤ r := by
    change s ∈ Metric.ball centre r at hs
    simpa only [Complex.dist_eq] using (Metric.mem_ball.mp hs).le
  have hre : 1 - η ≤ s.re := by
    have h := (abs_le.mp ((Complex.abs_re_le_norm (s - centre)).trans hd)).1
    rw [Complex.sub_re, hcr] at h
    linarith
  have him : |s.im| ≤ 2 * |γ| + η := by
    have h := (Complex.abs_im_le_norm (s - centre)).trans hd
    rw [Complex.sub_im, hci] at h
    calc
      |s.im| = |(s.im - τ) + τ| := by rw [sub_add_cancel]
      _ ≤ |s.im - τ| + |τ| := abs_add_le _ _
      _ ≤ _ := by linarith
  have hc' : (1 : ℝ) ≤ c := by exact_mod_cast hc
  have hq' : (c : ℝ) ≤ q := by exact_mod_cast hcq
  have hq0 : (0 : ℝ) < q := by linarith
  have hγ : (q : ℝ) * (|γ| + 3) = Real.exp l := by rw [hl, Real.exp_log (by positivity)]
  have hsize : (c : ℝ) * (|s.im| + 3) ≤ 2 * Real.exp l := by
    calc
      _ ≤ (q : ℝ) * (2 * (|γ| + 3)) := mul_le_mul hq' (by linarith)
        (by positivity) hq0.le
      _ = _ := by rw [← hγ]; ring
  have htlog : Real.log ((c : ℝ) * (|s.im| + 3)) ≤ (101 / 100) * l := by
    calc
      _ ≤ Real.log (2 * Real.exp l) := Real.log_le_log (by positivity) hsize
      _ = Real.log 2 + l := by rw [Real.log_mul (by norm_num) (Real.exp_ne_zero _), Real.log_exp]
      _ ≤ _ := by linarith [Real.log_two_lt_d9]
  have hNY' : Real.exp a ≤ (N : ℝ) := (Nat.le_ceil (Real.exp a)).trans (by exact_mod_cast hNY)
  have hN1 : 1 < (N : ℝ) := by
    exact (Real.one_lt_exp_iff.mpr ha).trans_le hNY'
  have hNa : a ≤ Real.log (N : ℝ) := (Real.le_log_iff_exp_le (by positivity)).mpr hNY'
  have hzu : z ≤ (101 / 100) * (l / a) := by
    unfold z iwZexp1129
    rw [div_le_iff₀ (Real.log_pos hN1)]
    refine htlog.trans ?_
    calc
      _ = ((101 / 100) * (l / a)) * a := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left hNa (by positivity)
  obtain ⟨he, hnum⟩ := iwaniec_lemma7_bound_at_large_log862 l z hlbig hlogbig hz hzu
  rw [← hη] at he hnum
  have hweight : (N : ℝ) ^ (1 - s.re - iwEpsK1129 (600 * z)) ≤
      (iwY1122 l) ^ (η - iwEpsK1129 (600 * z)) := by
    calc
      _ ≤ (N : ℝ) ^ (η - iwEpsK1129 (600 * z)) :=
        Real.rpow_le_rpow_of_exponent_le hN1.le (by linarith)
      _ ≤ _ := Real.rpow_le_rpow_of_nonpos (Real.exp_pos _) hNY' (by linarith)
  have hG : 0 ≤ iwGammaK1129 (200 * z) := (Real.exp_pos _).le
  refine (mul_le_mul_of_nonneg_left hweight hG).trans_lt ?_
  apply (lt_div_iff₀ (show 0 < 3 * l by positivity)).mpr
  calc
    _ = 3 * l * iwGammaK1129 (200 * z) * (iwY1122 l) ^ (η - iwEpsK1129 (600 * z)) := by ring
    _ < _ := hnum

/-- Iwaniec 1974 page 102. Short middle blocks satisfy the target by termwise comparison. -/
theorem iwaniec_short_block862 {c : ℕ} (ψ : DirichletCharacter ℂ c) (s : ℂ)
    (hs : 0 ≤ s.re) (N M : ℕ) (hN : 1 ≤ N) (B : ℝ)
    (hshort : ((M - N : ℕ) : ℝ) ≤ B * (N : ℝ) ^ s.re) :
    ‖iwPart1122 ψ s N M‖ ≤ B := by
  have hNpos : 0 < (N : ℝ) := by exact_mod_cast hN
  have hterm (n : ℕ) (hn : n ∈ Finset.Ico N M) :
      ‖ψ (n : ZMod c) * (n : ℂ) ^ (-s)‖ ≤ (N : ℝ) ^ (-s.re) := by
    have hNn := (Finset.mem_Ico.mp hn).1
    rw [norm_mul, Complex.norm_natCast_cpow_of_pos (hN.trans hNn), Complex.neg_re]
    exact (mul_le_of_le_one_left (by positivity) (DirichletCharacter.norm_le_one _ _)).trans
      (Real.rpow_le_rpow_of_nonpos hNpos (by exact_mod_cast hNn) (neg_nonpos.mpr hs))
  unfold iwPart1122
  calc
    _ ≤ ∑ n ∈ Finset.Ico N M, (N : ℝ) ^ (-s.re) :=
      (norm_sum_le _ _).trans (Finset.sum_le_sum hterm)
    _ = ((M - N : ℕ) : ℝ) * (N : ℝ) ^ (-s.re) := by
      rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
    _ ≤ B * (N : ℝ) ^ s.re * (N : ℝ) ^ (-s.re) :=
      mul_le_mul_of_nonneg_right hshort (by positivity)
    _ = B := by rw [mul_assoc, ← Real.rpow_add hNpos, add_neg_cancel, Real.rpow_zero, mul_one]

/-- A second-circle block in the residual range has exponent above one.
The proposed coarse bound is larger than the target on the same block. -/
theorem iwaniec_second_circle_residual_witness862 (ψ : DirichletCharacter ℂ 3)
    (hprim : ψ.IsPrimitive) :
    let l : ℝ := 10 ^ 12
    let γ := Real.exp l / 3 - 3
    let η := (Real.sqrt l * Real.log (2 * l) ^ (3 / 4 : ℝ))⁻¹
    let θ := 1 / (4 * 10 ^ 4 * (Real.log ((∏ p ∈ (3 : ℕ).primeFactors, p : ℕ) : ℝ) +
      (l * Real.log (2 * l)) ^ (3 / 4 : ℝ)))
    let centre := (((1 + 5 * θ : ℝ) : ℂ) + ((2 * γ : ℝ) : ℂ) * Complex.I)
    let s := (((1 + 5 * θ - 3 * η / 8 : ℝ) : ℂ) + ((2 * γ : ℝ) : ℂ) * Complex.I)
    let N := ⌈iwY1122 l⌉₊
    let z := iwZexp1129 ψ.conductor s.im N
    ψ ≠ 1 ∧ l = Real.log (3 * (|γ| + 3)) ∧ s ∈ Metric.ball centre (η / 2) ∧
    (∏ p ∈ (3 : ℕ).primeFactors, p : ℕ) ^ 100 < N ∧ N + 1 ≤ 2 * N ∧
    N ≤ ⌊iwZ1122 l⌋₊ ∧ 1 < z ∧
    2 / (3 * l) < iwGammaK1129 (200 * z) *
      (N : ℝ) ^ (1 - s.re - iwEpsK1129 (600 * z)) ∧
    2 / (3 * l) < (ψ.conductor : ℝ) * (N : ℝ) ^ (1 - s.re) *
      (2 * (1 + 1 / (2 * s.re))) := by
  let l : ℝ := 10 ^ 12
  let γ := Real.exp l / 3 - 3
  let u := Real.log (2 * l)
  let y := u ^ (3 / 4 : ℝ)
  let η := (Real.sqrt l * y)⁻¹
  let θ := 1 / (4 * 10 ^ 4 * (Real.log ((∏ p ∈ (3 : ℕ).primeFactors, p : ℕ) : ℝ) +
    (l * u) ^ (3 / 4 : ℝ)))
  let centre := (((1 + 5 * θ : ℝ) : ℂ) + ((2 * γ : ℝ) : ℂ) * Complex.I)
  let s := (((1 + 5 * θ - 3 * η / 8 : ℝ) : ℂ) + ((2 * γ : ℝ) : ℂ) * Complex.I)
  let a := 60 * (l * u) ^ (3 / 4 : ℝ)
  let N := ⌈iwY1122 l⌉₊
  let z := iwZexp1129 ψ.conductor s.im N
  have hl : (0 : ℝ) < l := by norm_num [l]
  have hu1 : 1 ≤ u := by
    change 1 ≤ Real.log (2 * l)
    rw [Real.le_log_iff_exp_le (by positivity)]
    have h := Real.exp_one_lt_d9
    norm_num [l]
    linarith
  have hu30 : u ≤ 30 := by
    change Real.log (2 * l) ≤ 30
    rw [Real.log_le_iff_le_exp (by positivity), show Real.exp 30 = Real.exp 1 ^ (30 : ℕ) by
      rw [← Real.exp_nat_mul]; norm_num]
    exact (by norm_num [l] : 2 * l ≤ (2.7 : ℝ) ^ (30 : ℕ)).trans
      (pow_le_pow_left₀ (by norm_num) (by linarith [Real.exp_one_gt_d9]) 30)
  have hy1 : 1 ≤ y := Real.one_le_rpow hu1 (by norm_num)
  have hy4 : y ^ 4 = u ^ 3 := by
    dsimp [y]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
    norm_num
  have hy13 : y ≤ 13 := by
    have h := pow_le_pow_left₀ (show 0 ≤ u by linarith) hu30 3
    rw [← hy4] at h
    exact le_of_not_gt fun hy => by
      have h' := pow_lt_pow_left₀ hy (by norm_num : (0 : ℝ) ≤ 13) (by norm_num : (4 : ℕ) ≠ 0)
      norm_num at h h'
      linarith
  have hlpow : l ^ (3 / 4 : ℝ) = 10 ^ 9 := by
    rw [show l = (1000 : ℝ) ^ (4 : ℝ) by norm_num [l]]
    rw [← Real.rpow_mul (by norm_num)]
    norm_num
  have hsqrt : Real.sqrt l = 10 ^ 6 := by
    rw [show l = ((10 : ℝ) ^ 6) ^ 2 by norm_num [l], Real.sqrt_sq (by positivity)]
  have hpowEq : (l * u) ^ (3 / 4 : ℝ) = (10 : ℝ) ^ 9 * y := by
    rw [Real.mul_rpow hl.le (by linarith), hlpow]
  have hηlo : (1 / 13000000 : ℝ) ≤ η := by
    dsimp [η]
    rw [hsqrt, one_div]
    exact inv_anti₀ (by positivity) (by nlinarith)
  have hηhi : η ≤ 1 / 1000000 := by
    dsimp [η]
    rw [hsqrt, one_div]
    exact inv_anti₀ (by norm_num) (by nlinarith)
  have hηpos : 0 < η := lt_of_lt_of_le (by norm_num) hηlo
  have hd : (∏ p ∈ (3 : ℕ).primeFactors, p : ℕ) = 3 := by rw [Nat.prime_three.primeFactors]; simp
  have hθpos : 0 < θ := by
    dsimp [θ]
    rw [hd, hpowEq]
    exact one_div_pos.mpr (mul_pos (by norm_num)
      (add_pos_of_nonneg_of_pos (Real.log_nonneg (by norm_num)) (by positivity)))
  have hθhi : θ ≤ 1 / 40000000000000 := by
    dsimp [θ]
    rw [hd, hpowEq]
    apply one_div_le_one_div_of_le (by norm_num)
    have hlog : 0 ≤ Real.log (↑(3 : ℕ)) := Real.log_nonneg (by norm_num)
    calc
      (40000000000000 : ℝ) = 4 * 10 ^ 4 * (10 ^ 9 * 1) := by norm_num
      _ ≤ _ := by gcongr; linarith
  have hγ : 0 ≤ γ := by
    dsimp [γ]
    have hl9 : (9 : ℝ) ≤ l := by norm_num [l]
    have he : (9 : ℝ) ≤ Real.exp l := hl9.trans ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp l))
    apply sub_nonneg.mpr
    rw [le_div_iff₀ (show (0 : ℝ) < 3 by norm_num)]
    calc
      (3 : ℝ) * 3 = 9 := by norm_num
      _ ≤ _ := he
  have hγl : l = Real.log (3 * (|γ| + 3)) := by
    rw [abs_of_nonneg hγ, show 3 * (γ + 3) = Real.exp l by dsimp [γ]; ring, Real.log_exp]
  have hre : s.re = 1 + 5 * θ - 3 * η / 8 := by simp [s, Complex.mul_re]
  have him : s.im = 2 * γ := by simp [s, Complex.mul_im]
  have hs : s ∈ Metric.ball centre (η / 2) := by
    rw [Metric.mem_ball, Complex.dist_eq]
    have hdiff : s - centre = ((-(3 * η / 8) : ℝ) : ℂ) := by
      apply Complex.ext <;> simp [s, centre, Complex.mul_re, Complex.mul_im]
    rw [hdiff, Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_pos (by positivity)]
    linarith
  have ha : a = 60 * ((10 : ℝ) ^ 9 * y) := by dsimp [a]; rw [hpowEq]
  have ha1 : 200 ≤ a := by rw [ha]; nlinarith
  have ha8 : a + 1 ≤ 4 / 5 * l := by rw [ha]; norm_num [l]; linarith
  have hNlow : Real.exp a ≤ (N : ℝ) := Nat.le_ceil _
  have he200 : (3 : ℝ) ^ 100 < Real.exp 200 := by
    rw [show Real.exp 200 = Real.exp 2 ^ (100 : ℕ) by rw [← Real.exp_nat_mul]; norm_num]
    have h3 : (3 : ℝ) < Real.exp 2 := by
      rw [show (3 : ℝ) = 2 + 1 by norm_num]
      exact Real.add_one_lt_exp (show (2 : ℝ) ≠ 0 by norm_num)
    exact pow_lt_pow_left₀ h3 (by norm_num) (by norm_num : (100 : ℕ) ≠ 0)
  have hNd : (∏ p ∈ (3 : ℕ).primeFactors, p : ℕ) ^ 100 < N := by
    rw [hd]
    exact_mod_cast he200.trans_le ((Real.exp_le_exp.mpr ha1).trans hNlow)
  have hN1 : (1 : ℝ) < (N : ℝ) := by
    have h := (Real.exp_lt_exp.mpr (show (0 : ℝ) < a by linarith)).trans_le hNlow
    rwa [Real.exp_zero] at h
  have hNup : Real.log (N : ℝ) ≤ 4 / 5 * l := by
    have hceil : (N : ℝ) < Real.exp a + 1 := Nat.ceil_lt_add_one (Real.exp_pos _).le
    have hone : 1 ≤ Real.exp a := Real.one_le_exp (by linarith)
    calc
      _ ≤ Real.log (2 * Real.exp a) := Real.log_le_log (by linarith) (by linarith)
      _ = Real.log 2 + a := by rw [Real.log_mul (by norm_num) (Real.exp_ne_zero a), Real.log_exp]
      _ ≤ _ := by linarith [Real.log_two_lt_d9]
  have hNZ : N ≤ ⌊iwZ1122 l⌋₊ := by
    unfold iwZ1122
    apply (Nat.le_floor_iff (Real.exp_pos _).le).mpr
    rw [← Real.exp_log (show (0 : ℝ) < (N : ℝ) by linarith), Real.exp_le_exp]
    linarith
  have hz : 5 / 4 ≤ z := by
    change 5 / 4 ≤ iwZexp1129 ψ.conductor s.im N
    rw [iwZexp1129, show ψ.conductor = 3 from hprim, le_div_iff₀ (Real.log_pos hN1)]
    have hlog : l ≤ Real.log ((3 : ℝ) * (|s.im| + 3)) := by
      rw [him, abs_of_nonneg (by linarith : 0 ≤ 2 * γ)]
      have ht : Real.exp l ≤ 3 * (2 * γ + 3) := by
        dsimp [γ] at *
        linarith
      simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos l) ht
    norm_num
    linarith
  have hε : iwEpsK1129 (600 * z) ≤ 1 / 40500000 := by
    have hlog : 8 ≤ Real.log (6 * (600 * z)) := by
      rw [Real.le_log_iff_exp_le (by linarith), show Real.exp 8 = Real.exp 1 ^ (8 : ℕ) by
        rw [← Real.exp_nat_mul]; norm_num]
      calc
        _ ≤ (2.72 : ℝ) ^ (8 : ℕ) :=
          pow_le_pow_left₀ (Real.exp_pos _).le (by linarith [Real.exp_one_lt_d9]) 8
        _ ≤ _ := by norm_num; linarith
    have hsq : (2250 : ℝ) ^ 2 ≤ (3 * (600 * z)) ^ 2 :=
      pow_le_pow_left₀ (by norm_num) (by linarith) 2
    unfold iwEpsK1129
    calc
      _ ≤ ((2250 : ℝ) ^ 2)⁻¹ * (8 : ℝ)⁻¹ := mul_le_mul
        (inv_anti₀ (by norm_num) hsq) (inv_anti₀ (by norm_num) hlog)
        (by positivity) (by positivity)
      _ = _ := by norm_num
  have hgain : 0 < 1 - s.re - iwEpsK1129 (600 * z) := by rw [hre]; linarith
  have hσ : 0 < s.re := by rw [hre]; linarith
  have hσ1 : 0 ≤ 1 - s.re := by
    have he0 : 0 ≤ iwEpsK1129 (600 * z) := by
      unfold iwEpsK1129
      exact mul_nonneg (by positivity) (inv_nonneg.mpr (Real.log_nonneg (by linarith)))
    linarith
  have hΓ : 1 ≤ iwGammaK1129 (200 * z) := Real.one_le_exp
    (mul_nonneg (by linarith) (sq_nonneg _))
  have htarget : 2 / (3 * l) < 1 := by norm_num [l]
  have hnonprincipal : ψ ≠ 1 := by
    intro heq
    rw [DirichletCharacter.isPrimitive_def, heq, DirichletCharacter.conductor_one] at hprim
    omega
  change ψ ≠ 1 ∧ l = Real.log (3 * (|γ| + 3)) ∧ s ∈ Metric.ball centre (η / 2) ∧
    (∏ p ∈ (3 : ℕ).primeFactors, p : ℕ) ^ 100 < N ∧ N + 1 ≤ 2 * N ∧
    N ≤ ⌊iwZ1122 l⌋₊ ∧ 1 < z ∧
    2 / (3 * l) < iwGammaK1129 (200 * z) *
      (N : ℝ) ^ (1 - s.re - iwEpsK1129 (600 * z)) ∧
    2 / (3 * l) < (ψ.conductor : ℝ) * (N : ℝ) ^ (1 - s.re) *
      (2 * (1 + 1 / (2 * s.re)))
  refine ⟨hnonprincipal, hγl, hs, hNd, by omega, hNZ, by linarith, ?_, ?_⟩
  · exact htarget.trans_le (one_le_mul_of_one_le_of_one_le hΓ (Real.one_le_rpow hN1.le hgain.le))
  · have hc : (1 : ℝ) ≤ ψ.conductor := by
      rw [show ψ.conductor = 3 from hprim]
      norm_num
    have hfac : 1 ≤ 2 * (1 + 1 / (2 * s.re)) := by
      linarith [show 0 ≤ 1 / (2 * s.re) by positivity]
    exact htarget.trans_le (one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le hc (Real.one_le_rpow hN1.le hσ1)) hfac)

end

end LeanLab.LPZ2007
