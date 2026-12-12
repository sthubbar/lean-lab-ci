import LeanLab.Verifications.Top50.BitSieve
import LeanLab.Verifications.Pratt
import LeanLab.BHP1997.SPLIT_prime_count_interval_log_saving
import LeanLab.Common.ThetaWindowDusart
import LeanLab.Common.PsiTheta.Bound

/-! Arithmetic for the proof of Dusart 2010 Theorem 5.2 on pages 4 and 5.
AI wrote this Lean code. -/

namespace LeanLab.KadiriLumley2014.Dusart811

open Real Chebyshev

/-- LEAF Dusart 2010 page 5, proof of Theorem 5.2. Class EASY.
The printed first analytic band has coefficient strictly below 0.04809. -/
theorem first_band_coefficient :
    (0.00006788 + 1.00007 / √(10 ^ 11 : ℝ) +
      1.78 / (10 ^ 11 : ℝ) ^ (2 / 3 : ℝ)) * 26 ^ 2 < 0.04809 := by
  have hs : (316200 : ℝ) ≤ √(10 ^ 11 : ℝ) :=
    (Real.le_sqrt_of_sq_le (by norm_num))
  have hc : (21500000 : ℝ) ≤ (10 ^ 11 : ℝ) ^ (2 / 3 : ℝ) := by
    apply le_of_pow_le_pow_left₀ (n := 3) (by norm_num) (by positivity)
    rw [← Real.rpow_mul_natCast (show (0 : ℝ) ≤ 10 ^ 11 by norm_num)]
    norm_num
  have h₁ := div_le_div_of_nonneg_left (show (0 : ℝ) ≤ 1.00007 by norm_num)
    (show (0 : ℝ) < 316200 by norm_num) hs
  have h₂ := div_le_div_of_nonneg_left (show (0 : ℝ) ≤ 1.78 by norm_num)
    (show (0 : ℝ) < 21500000 by norm_num) hc
  linarith

/-- LEAF Dusart 2010 pages 5 and 15, Table 6.3 at log of ten to the eleventh.
Class EASY. CONDITIONAL ON the printed psi row. The lab's prime power
bound suffices throughout this band. -/
theorem first_band_of_psi_row {x : ℝ} (hx : 10 ^ 11 ≤ x) (hL : log x ≤ 26)
    (hpsi : |ψ x - x| ≤ 0.00006788 * x) :
    |θ x - x| < 0.04856 * x / log x ^ 2 := by
  have hx0 : 0 < x := by linarith
  have hl := log_pos (show 1 < x by linarith)
  have hs : (316200 : ℝ) ≤ √x := Real.le_sqrt_of_sq_le (by linarith)
  have hgap := LeanLab.Common.PsiTheta.psi_sub_theta_lt_125 (y := x) (by linarith)
  have hscale : 316200 * √x ≤ x := by
    simpa [Real.mul_self_sqrt hx0.le] using
      mul_le_mul_of_nonneg_right hs (Real.sqrt_nonneg x)
  have htheta := theta_le_psi x
  rw [abs_le] at hpsi
  have hd : |θ x - x| ≤ (0.00006788 + 1.25 / 316200) * x := by
    rw [abs_le]
    constructor <;> linarith
  have hsq := pow_le_pow_left₀ hl.le hL 2
  have hm := mul_le_mul hd hsq (sq_nonneg _) (by positivity)
  rw [lt_div_iff₀ (sq_pos_of_pos hl)]
  linarith

/-- LEAF Dusart 2010 page 18, Table 6.6. Class EASY.
An interval bound for theta at the integer endpoints certifies every real point
of the cell. Compare Broadbent et al. page 14, display 3.30. -/
theorem theta_bound_on_cell {a b : ℕ} {x lo hi L : ℝ}
    (ha : 1 < a) (hax : (a : ℝ) ≤ x) (hxb : x < b)
    (hlo : lo ≤ θ a) (hhi : θ (b - 1 : ℕ) ≤ hi) (hL : log b ≤ L)
    (hbudget : 20 * max ((b : ℝ) - lo) (hi - a) * L ^ 2 < a) :
    |θ x - x| < 0.05 * x / log x ^ 2 := by
  have ha' : (1 : ℝ) < a := by exact_mod_cast ha
  have hx : 1 < x := ha'.trans_le hax
  have hfloor : ⌊x⌋₊ < b := (Nat.floor_lt (by linarith)).2 hxb
  have hthetaL := hlo.trans (theta_mono hax)
  have hthetaU : θ x ≤ hi := by
    rw [theta_eq_theta_coe_floor x]
    apply le_trans (theta_mono _) hhi
    exact_mod_cast (show ⌊x⌋₊ ≤ b - 1 by omega)
  have hd : |θ x - x| ≤ max ((b : ℝ) - lo) (hi - a) := by
    rw [abs_le]
    constructor
    · linarith [le_max_left ((b : ℝ) - lo) (hi - a)]
    · linarith [le_max_right ((b : ℝ) - lo) (hi - a)]
  have hlx := log_pos hx
  have hl := (log_le_log (by linarith) hxb.le).trans hL
  have hs := pow_le_pow_left₀ hlx.le hl 2
  have hm := mul_le_mul hd hs (sq_nonneg _) ((abs_nonneg _).trans hd)
  rw [lt_div_iff₀ (sq_pos_of_pos hlx)]
  linarith

/-- LEAF Dusart 2010 page 18, Table 6.6. Class MEDIUM.
Three integer power comparisons and one rational budget certify a cell
of the finite verification. The primorial at the right uses b minus one. -/
theorem theta_bound_on_dyadic_cell {a b k m j : ℕ} {x : ℝ}
    (ha : 1 < a) (hax : (a : ℝ) ≤ x) (hxb : x < b)
    (hk : 2 ^ k ≤ primorial a) (hm : primorial (b - 1) < 2 ^ m)
    (hj : b ^ 1024 < 2 ^ j)
    (hbudget : 20 * max ((b : ℚ) - 0.6931471803 * k) (0.6931471808 * m - a) *
      (0.6931471808 * j / 1024) ^ 2 < a) :
    |θ x - x| < 0.05 * x / log x ^ 2 := by
  have ha' : (1 : ℝ) < a := by exact_mod_cast ha
  have hb : 0 < (b : ℝ) := by linarith
  have hk' : (2 : ℝ)^k ≤ primorial a := by exact_mod_cast hk
  have hm' : (primorial (b - 1) : ℝ) < (2 : ℝ)^m := by exact_mod_cast hm
  have hj' : (b : ℝ)^1024 < (2 : ℝ)^j := by exact_mod_cast hj
  have hlo := log_le_log (by positivity) hk'
  have hhi := log_le_log (show (0 : ℝ) < primorial (b - 1) by
    exact_mod_cast primorial_pos _) hm'.le
  have hL := log_le_log (by positivity) hj'.le
  rw [log_pow] at hlo hhi
  rw [log_pow, log_pow] at hL
  apply theta_bound_on_cell ha hax hxb (lo := 0.6931471803 * k)
    (hi := 0.6931471808 * m) (L := 0.6931471808 * j / 1024)
  · rw [theta_eq_log_primorial, Nat.floor_natCast]
    exact (mul_le_mul_of_nonneg_right log_two_gt_d9.le (Nat.cast_nonneg k)).trans
      (by simpa [mul_comm] using hlo)
  · rw [theta_eq_log_primorial, Nat.floor_natCast]
    exact hhi.trans (by simpa [mul_comm] using
      mul_le_mul_of_nonneg_left log_two_lt_d9.le (Nat.cast_nonneg m))
  · have hs := mul_le_mul_of_nonneg_left log_two_lt_d9.le (Nat.cast_nonneg j : (0 : ℝ) ≤ j)
    norm_num at hL
    linarith
  · have h := (Rat.cast_lt (K := ℝ)).2 hbudget
    push_cast at h
    norm_num at h ⊢
    exact h

/-- LEAF Dusart 2010 page 4, Theorem 5.2. Class EASY.
CONDITIONAL ON the finite integer certificates and the cited 0.01 row
on page 4. This recovers the exact 0.05 row, including its left endpoint. -/
theorem dusart_row_of_dyadic_cover
    (hcover : ∀ n : ℕ, 122568683 ≤ n → n < 7713133853 →
      ∃ a b k m j : ℕ, 1 < a ∧ a ≤ n ∧ n < b ∧
        2 ^ k ≤ primorial a ∧ primorial (b - 1) < 2 ^ m ∧ b ^ 1024 < 2 ^ j ∧
        20 * max ((b : ℚ) - 0.6931471803 * k) (0.6931471808 * m - a) *
          (0.6931471808 * j / 1024) ^ 2 < a)
    (hDusart : LeanLab.Common.ThetaWindow.DusartThm52k2)
    (x : ℝ) (hx : 122568683 ≤ x) : |θ x - x| < 0.05 * x / log x ^ 2 := by
  by_cases hlarge : 7713133853 ≤ x
  · refine (hDusart x hlarge).trans_lt ?_
    apply div_lt_div_of_pos_right _ (sq_pos_of_pos (log_pos (by linarith)))
    linarith
  · have hx0 : 0 ≤ x := by linarith
    have hn : 122568683 ≤ ⌊x⌋₊ := Nat.le_floor (by exact_mod_cast hx)
    have hn' : ⌊x⌋₊ < 7713133853 := (Nat.floor_lt hx0).2 (by simpa using lt_of_not_ge hlarge)
    obtain ⟨a, b, k, m, j, ha, han, hnb, hk, hm, hj, hbudget⟩ := hcover _ hn hn'
    exact theta_bound_on_dyadic_cell ha ((Nat.le_floor_iff hx0).1 han)
      ((Nat.floor_lt hx0).1 hnb) hk hm hj hbudget

/-- LEAF Broadbent et al. arXiv 2002.11068v2 page 16, Corollary 11.2.
Class EASY. CONDITIONAL ON one finite theta upper bound. The proposed
lower threshold 112568683 fails at the displayed integer. -/
theorem earlier_threshold_obstruction
    (hfinite : θ 122567590 ≤ 122549707) :
    ¬ (∀ x : ℝ, 112568683 ≤ x → |θ x - x| < 0.05 * x / log x ^ 2) := by
  intro h
  have hbad := h 122567590 (by norm_num)
  have hexp : exp (93 : ℝ) < (122567590 : ℝ) ^ 5 := by
    have h93 : exp (93 : ℝ) = exp 1 ^ 93 := by rw [← exp_nat_mul]; norm_num
    rw [h93]
    calc
      exp 1 ^ 93 ≤ (2.719 : ℝ) ^ 93 :=
        pow_le_pow_left₀ (exp_pos _).le (by linarith [exp_one_lt_d9]) _
      _ < _ := by norm_num
  have hl := (lt_log_iff_exp_lt (by positivity)).2 hexp
  rw [log_pow] at hl
  norm_num at hl
  have hl' : (18.6 : ℝ) ≤ log 122567590 := by linarith
  have hs := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 18.6) hl' 2
  have hd : (17883 : ℝ) ≤ |θ 122567590 - 122567590| := by
    rw [abs_of_nonpos (by linarith)]
    linarith
  have hm := mul_le_mul hd hs (by norm_num) (abs_nonneg _)
  rw [lt_div_iff₀ (sq_pos_of_pos (by linarith))] at hbad
  linarith

/-- LEAF Dusart 2010 page 4, Theorem 5.2. Class EASY.
The coefficient 0.05 holds beyond some integer by the strong prime number
theorem. This auxiliary result supplies no printed threshold. -/
theorem eventually_dusart_row :
    ∃ N : ℕ, 7713133853 ≤ N ∧ ∀ x : ℝ, N ≤ x →
      |θ x - x| < 0.05 * x / log x ^ 2 := by
  obtain ⟨C, hC⟩ := LeanLab.BHP1997.Upper312Route.theta_log_power_saving 3 (by norm_num)
  obtain ⟨N, hN⟩ := exists_nat_gt (max (7713133853 : ℝ) (exp (20 * C)))
  have hbase : (7713133853 : ℝ) < N := (le_max_left _ _).trans_lt hN
  refine ⟨N, by exact_mod_cast hbase.le, ?_⟩
  intro x hx
  have hx2 : 2 ≤ x := by linarith
  have hl : 0 < log x := log_pos (by linarith)
  have he : exp (20 * C) < x := ((le_max_right _ _).trans_lt hN).trans_le hx
  have hc := (Real.lt_log_iff_exp_lt (by linarith)).2 he
  have h := hC x hx2
  rw [Real.rpow_neg hl.le, Real.rpow_ofNat] at h
  calc |θ x - x| ≤ C * x / log x ^ 3 := by simpa [div_eq_mul_inv] using h
    _ < 0.05 * x / log x ^ 2 := by
      rw [div_lt_div_iff₀ (pow_pos hl _) (pow_pos hl _)]
      have hc' : C < 0.05 * log x := by linarith
      have hm := mul_lt_mul_of_pos_right hc' (show 0 < x * log x ^ 2 by positivity)
      linarith only [hm]

/-- LEAF Dusart 2010 page 5, last range of Theorem 5.2. Class MEDIUM.
CONDITIONAL ON the pointwise exponential error of Dusart HDR Theorem 45
on page 37 with the value of R allowed on page 46. -/
theorem tail_of_exponential_error {x : ℝ} (hx : 5000 ≤ log x) (hx0 : 0 < x)
    (herror : |θ x - x| < x * sqrt (8 / Real.pi) *
      sqrt (sqrt (log x / 5.69693)) * exp (-sqrt (log x / 5.69693))) :
    |θ x - x| < 0.05 * x / log x ^ 2 := by
  let X := sqrt (log x / 5.69693)
  have hl : 0 < log x := by linarith
  have hX : 29 ≤ X := Real.le_sqrt_of_sq_le (by rw [le_div_iff₀ (by norm_num)]; linarith)
  have hX0 : 0 < X := by linarith
  have hlog : log x = 5.69693 * X ^ 2 := by
    dsimp [X]
    rw [sq_sqrt (by positivity)]
    ring
  have hpi : sqrt (8 / Real.pi) ≤ 2 := by
    rw [sqrt_le_iff]
    refine ⟨by norm_num, (div_le_iff₀ Real.pi_pos).2 ?_⟩
    linarith [Real.two_le_pi]
  have hroot : sqrt X ≤ X := (sqrt_le_iff).2 ⟨hX0.le, by nlinarith⟩
  have h18 := Real.pow_div_factorial_le_exp X hX0.le 18
  norm_num [Nat.factorial] at h18
  have h13 := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 29) hX 13
  have hmon := mul_le_mul_of_nonneg_right h13 (pow_nonneg hX0.le 5)
  have hdecay : 72 * X ^ 5 < 0.05 * exp X := by
    nlinarith only [h18, hmon, pow_pos hX0 5]
  change |θ x - x| < x * sqrt (8 / π) * sqrt X * exp (-X) at herror
  rw [exp_neg, ← div_eq_mul_inv] at herror
  refine herror.trans_le ?_
  rw [div_le_div_iff₀ (exp_pos X) (sq_pos_of_pos hl)]
  calc
    x * sqrt (8 / π) * sqrt X * log x ^ 2 ≤ x * 2 * X * log x ^ 2 := by gcongr
    _ ≤ x * (72 * X ^ 5) := by
      rw [hlog]
      nlinarith only [mul_nonneg hx0.le (pow_nonneg hX0.le 5)]
    _ ≤ 0.05 * x * exp X := by linarith only [mul_le_mul_of_nonneg_left hdecay.le hx0.le]

/-- LEAF Dusart 2010 page 5, proof of Theorem 5.2, and Table 6.3 on page 15.
Class EASY. CONDITIONAL ON one psi row and three theta rows.
Together they cover ten to the eleventh through exp 5000. -/
theorem table_bands {x : ℝ} (hx : 10 ^ 11 ≤ x) (hmax : log x ≤ 5000)
    (hpsi : |ψ x - x| ≤ 0.00006788 * x)
    (h26 : 26 ≤ log x → |θ x - x| ≤ 0.00005352 * x)
    (h30 : 30 ≤ log x → |θ x - x| ≤ 0.000009724 * x)
    (h60 : 60 ≤ log x → |θ x - x| ≤ 0.00000000003926 * x) :
    |θ x - x| < 0.05 * x / log x ^ 2 := by
  have hx0 : 0 < x := by linarith
  have hl := log_pos (show 1 < x by linarith)
  have band (E U : ℝ) (he : 0 ≤ E) (hu : log x ≤ U)
      (hrow : |θ x - x| ≤ E * x) (hnum : E * U ^ 2 < 0.05) :
      |θ x - x| < 0.05 * x / log x ^ 2 := by
    rw [lt_div_iff₀ (sq_pos_of_pos hl)]
    have hm := mul_le_mul hrow (pow_le_pow_left₀ hl.le hu 2)
      (sq_nonneg _) (mul_nonneg he hx0.le)
    linarith only [hm, mul_lt_mul_of_pos_right hnum hx0]
  rcases le_or_gt (log x) 26 with h | h
  · refine (first_band_of_psi_row hx h hpsi).trans ?_
    apply div_lt_div_of_pos_right _ (sq_pos_of_pos hl)
    linarith
  rcases le_or_gt (log x) 30 with h' | h'
  · exact band _ _ (by norm_num) h' (h26 h.le) (by norm_num)
  rcases le_or_gt (log x) 60 with h'' | h''
  · exact band _ _ (by norm_num) h'' (h30 h'.le) (by norm_num)
  exact band _ _ (by norm_num) hmax (h60 h''.le) (by norm_num)

/-- Dusart 2010 page 18 Table 6.6. For the interval starting at n times 10^e
the pair gives 100000 times a2 and minus 100000 times b2. -/
def table66Coefficients (e n : ℕ) : ℕ × ℕ :=
  let rows : List (ℕ × ℕ) := match e with
    | 8 => [(5062,851), (3847,1275), (3256,1131), (2447,988), (3039,1061),
            (2095,785), (2577,1054), (2268,916), (2398,1050)]
    | 9 => [(2009,455), (1427,401), (1340,333), (1087,390), (1026,410),
            (900,313), (1011,415), (774,367), (840,249)]
    | 10 => [(876,203), (584,152), (473,122), (431,183), (458,119),
             (356,167), (338,117), (276,164), (262,114)]
    | _ => []
  rows.getD (n - 1) (0, 0)

/-- LEAF Dusart 2010 page 18 Table 6.6. Class EASY.
The lower coefficient is strictly below 0.05 on each interval
from 200000000 through 100000000000. -/
theorem table66_coeff_lt {e n : ℕ} (he : 8 ≤ e) (he' : e ≤ 10)
    (hn : (if e = 8 then 2 else 1) ≤ n) (hn' : n ≤ 9) :
    (table66Coefficients e n).1 < 5000 := by
  interval_cases e <;> simp at hn <;> interval_cases n <;> decide

/-- LEAF Dusart 2010 page 18 Table 6.6. Class EASY.
CONDITIONAL ON the two printed bounds for the relevant row.
These bounds imply the strict 0.05 row throughout the finite table range. -/
theorem table66_band {x : ℝ} (hx : 200000000 ≤ x) (hx' : x < 10 ^ 11)
    (hrows : ∀ e n : ℕ, 8 ≤ e → e ≤ 10 → (if e = 8 then 2 else 1) ≤ n → n ≤ 9 →
      (n : ℝ) * 10 ^ e ≤ x → x ≤ (n + 1 : ℝ) * 10 ^ e →
      x - (table66Coefficients e n).1 / (100000 : ℝ) * x / log x ^ 2 ≤ θ x ∧
      θ x ≤ x - (table66Coefficients e n).2 / (100000 : ℝ) * x / log x ^ 2) :
    |θ x - x| < 0.05 * x / log x ^ 2 := by
  have hx0 : 0 < x := by linarith
  have hL : 0 < log x ^ 2 := sq_pos_of_pos (log_pos (by linarith))
  have useBand (e : ℕ) (he : 8 ≤ e) (he' : e ≤ 10)
      (hstart : ((if e = 8 then 2 else 1 : ℕ) : ℝ) * 10 ^ e ≤ x)
      (hstop : x < 10 * (10 : ℝ) ^ e) : |θ x - x| < 0.05 * x / log x ^ 2 := by
    have hd : 0 < (10 : ℝ) ^ e := by positivity
    let n : ℕ := ⌊x / (10 : ℝ) ^ e⌋₊
    have hnonneg : 0 ≤ x / (10 : ℝ)^e := by positivity
    have hn : (if e = 8 then 2 else 1) ≤ n := Nat.le_floor ((le_div_iff₀ hd).2 hstart)
    have hn' : n < 10 := (Nat.floor_lt hnonneg).2 ((div_lt_iff₀ hd).2 (by simpa using hstop))
    have hleft := (le_div_iff₀ hd).1 (Nat.floor_le hnonneg)
    have hright := (div_lt_iff₀ hd).1 (Nat.lt_floor_add_one (x / (10 : ℝ)^e))
    obtain ⟨hl, hu⟩ := hrows e n he he' hn (by omega) hleft hright.le
    have ha : ((table66Coefficients e n).1 : ℝ) < 5000 := by
      exact_mod_cast table66_coeff_lt he he' hn (by omega)
    have hratio : ((table66Coefficients e n).1 : ℝ) / 100000 < 0.05 := by linarith
    have hstrict := div_lt_div_of_pos_right (mul_lt_mul_of_pos_right hratio hx0) hL
    have hpos : 0 ≤ ((table66Coefficients e n).2 : ℝ) / 100000 * x / log x ^ 2 := by positivity
    have htol : 0 < 0.05 * x / log x ^ 2 := by positivity
    rw [abs_lt]
    constructor <;> linarith
  by_cases h : x < 10 ^ 9
  · exact useBand 8 (by decide) (by decide) (by norm_num; linarith) (by norm_num at *; linarith)
  by_cases h' : x < 10 ^ 10
  · exact useBand 9 (by decide) (by decide) (by norm_num at *; linarith) (by norm_num at *; linarith)
  exact useBand 10 (by decide) (by decide) (by norm_num at *; linarith) (by norm_num at *; linarith)

/-- LEAF Dusart 2010 pages 4 and 5, Theorem 5.2, with Tables 6.3 and 6.6
on pages 15 and 18. Class EASY. The finite certificates end at 200000000.
CONDITIONAL ON those certificates, the printed table inputs for their stated
ranges and the exponential estimate cited on page 5. -/
theorem dusart_row_of_printed_ranges {x : ℝ} (hx : 122568683 ≤ x)
    (hsmall : x < 200000000 → ∃ a b k m j : ℕ,
      1 < a ∧ (a : ℝ) ≤ x ∧ x < b ∧
      2 ^ k ≤ primorial a ∧ primorial (b - 1) < 2 ^ m ∧ b ^ 1024 < 2 ^ j ∧
      20 * max ((b : ℚ) - 0.6931471803 * k) (0.6931471808 * m - a) *
        (0.6931471808 * j / 1024) ^ 2 < a)
    (hrows : ∀ e n : ℕ, 8 ≤ e → e ≤ 10 → (if e = 8 then 2 else 1) ≤ n → n ≤ 9 →
      (n : ℝ) * 10 ^ e ≤ x → x ≤ (n + 1 : ℝ) * 10 ^ e →
      x - (table66Coefficients e n).1 / (100000 : ℝ) * x / log x ^ 2 ≤ θ x ∧
      θ x ≤ x - (table66Coefficients e n).2 / (100000 : ℝ) * x / log x ^ 2)
    (hpsi : 10 ^ 11 ≤ x → |ψ x - x| ≤ 0.00006788 * x)
    (h26 : 26 ≤ log x → |θ x - x| ≤ 0.00005352 * x)
    (h30 : 30 ≤ log x → |θ x - x| ≤ 0.000009724 * x)
    (h60 : 60 ≤ log x → |θ x - x| ≤ 0.00000000003926 * x)
    (htail : 5000 ≤ log x → |θ x - x| < x * sqrt (8 / Real.pi) *
      sqrt (sqrt (log x / 5.69693)) * exp (-sqrt (log x / 5.69693))) :
    |θ x - x| < 0.05 * x / log x ^ 2 := by
  rcases lt_or_ge x 200000000 with h | h
  · obtain ⟨a, b, k, m, j, ha, hax, hxb, hk, hm, hj, hb⟩ := hsmall h
    exact theta_bound_on_dyadic_cell ha hax hxb hk hm hj hb
  rcases lt_or_ge x (10 ^ 11) with h' | h'
  · exact table66_band h h' hrows
  rcases le_or_gt (log x) 5000 with hl | hl
  · exact table_bands h' hl (hpsi h') h26 h30 h60
  exact tail_of_exponential_error hl.le (lt_of_lt_of_le (by norm_num) hx) (htail hl.le)

/-- LEAF Dusart 2010 page 4, Theorem 5.2. Class EASY.
Theta jumps by log 122568683 at the stated threshold and is constant
until the next prime at 122568689. -/
theorem theta_at_first_cell :
    θ 122568683 = θ 122568682 + log 122568683 ∧
    θ 122568688 = θ 122568682 + log 122568683 := by
  have step (d : ℕ)
      (hp : (∏ p ∈ (Finset.Ico (122568682 + 1) (122568682 + d + 1)).filter Nat.Prime, p)
        = 122568683) :
      θ (↑(122568682 + d : ℕ) : ℝ) = θ 122568682 + log 122568683 := by
    rw [theta_eq_log_primorial, theta_eq_log_primorial (122568682 : ℝ),
      Nat.floor_natCast, primorial_add, hp, Nat.cast_mul,
      log_mul (by exact_mod_cast (primorial_ne_zero 122568682)) (by norm_num)]
    norm_num only [Nat.floor_ofNat, Nat.cast_ofNat]
  have hprime : Nat.Prime 122568683 := LeanLab.Verifications.Pratt.pB (by decide +kernel)
  have product (d : ℕ) (hd : 1 ≤ d) (hd' : d ≤ 6) :
      (∏ p ∈ (Finset.Ico (122568682 + 1) (122568682 + d + 1)).filter Nat.Prime, p)
        = 122568683 := by
    have hs : ((Finset.Ico (122568682 + 1) (122568682 + d + 1)).filter Nat.Prime)
        = {122568683} := by
      ext p
      simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_singleton]
      constructor
      · rintro ⟨⟨h1, h2⟩, hp⟩
        have h3 : p ≤ 122568688 := by omega
        norm_num at h1
        interval_cases p <;> first | rfl | norm_num at hp
      · rintro rfl
        exact ⟨⟨by decide, by omega⟩, hprime⟩
    simp [hs]
  exact ⟨step 1 (product 1 (by decide) (by decide)), step 6 (product 6 (by decide) (by decide))⟩

/-- LEAF Dusart 2010 page 4, Theorem 5.2. Class EASY.
CONDITIONAL ON a one-unit enclosure for theta at the preceding integer.
The 0.05 inequality fails there and holds on the first prime interval. -/
theorem dusart_first_cell_and_predecessor
    (ht : θ 122568682 ∈ Set.Icc (122551010 : ℝ) 122551011) :
    ¬ |θ 122568682 - 122568682| < 0.05 * 122568682 / log 122568682 ^ 2 ∧
    ∀ x : ℝ, 122568683 ≤ x → x < 122568689 → |θ x - x| < 0.05 * x / log x ^ 2 := by
  have hlo : (18.6229 : ℝ) ≤ log 122568682 := by
    have h := log_le_log (by positivity : 0 < (2 : ℝ)^3439)
      (show (2 : ℝ)^3439 ≤ 122568682 ^ 128 by exact_mod_cast (show (2 : ℕ)^3439 ≤ 122568682 ^ 128 by decide +kernel))
    rw [log_pow, log_pow] at h
    norm_num at h
    linarith [log_two_gt_d9]
  have hhi : log 122568689 ≤ 18.6257 := by
    have h := log_le_log (by positivity : 0 < (122568689 : ℝ)^256)
      (show (122568689 : ℝ)^256 ≤ 2 ^ 6879 by exact_mod_cast (show (122568689 : ℕ)^256 ≤ 2 ^ 6879 by decide +kernel))
    rw [log_pow, log_pow] at h
    norm_num at h
    linarith [log_two_lt_d9]
  obtain ⟨htl, htu⟩ := ht
  obtain ⟨hj, hj'⟩ := theta_at_first_cell
  have hmidL := log_le_log (by norm_num : (0 : ℝ) < 122568682)
    (by norm_num : (122568682 : ℝ) ≤ 122568683)
  have hmidU := log_le_log (by norm_num : (0 : ℝ) < 122568683)
    (by norm_num : (122568683 : ℝ) ≤ 122568689)
  constructor
  · intro h
    rw [abs_of_nonpos (by linarith), lt_div_iff₀ (sq_pos_of_pos (by linarith))] at h
    have hscale := mul_le_mul (show (17671 : ℝ) ≤ -(θ 122568682 - 122568682) by linarith)
      (pow_le_pow_left₀ (by norm_num) hlo 2) (by norm_num) (by linarith)
    linarith
  · intro x hx hx'
    apply theta_bound_on_cell (a := 122568683) (b := 122568689)
      (lo := 122551028) (hi := 122551030) (L := 18.6257) (by decide) hx hx'
    · norm_num
      linarith
    · norm_num
      linarith
    · exact hhi
    · norm_num

/-- LEAF Dusart 2010 page 18 Table 6.6 and page 2 Section 2. Class EASY.
A product of the primes in one block updates a dyadic enclosure of the
primorial. Only the discarded bits need outward rounding. -/
theorem primorial_mantissa_step {a d B l u s t l' u' : ℕ}
    (hB : (∏ p ∈ (Finset.Ico (a + 1) (a + d + 1)).filter Nat.Prime, p) = B)
    (hl : l * 2 ^ s ≤ primorial a) (hu : primorial a ≤ u * 2 ^ s)
    (hl' : l' * 2 ^ t ≤ l * B) (hu' : u * B ≤ u' * 2 ^ t) :
    l' * 2 ^ (s + t) ≤ primorial (a + d) ∧ primorial (a + d) ≤ u' * 2 ^ (s + t) := by
  rw [primorial_add, hB, pow_add]
  constructor
  · calc
      l' * (2 ^ s * 2 ^ t) = l' * 2 ^ t * 2 ^ s := by ring
      _ ≤ l * B * 2 ^ s := Nat.mul_le_mul_right _ hl'
      _ = l * 2 ^ s * B := by ring
      _ ≤ primorial a * B := Nat.mul_le_mul_right _ hl
  · calc
      primorial a * B ≤ u * 2 ^ s * B := Nat.mul_le_mul_right _ hu
      _ = u * B * 2 ^ s := by ring
      _ ≤ u' * 2 ^ t * 2 ^ s := Nat.mul_le_mul_right _ hu'
      _ = u' * (2 ^ s * 2 ^ t) := by ring

/-- LEAF Dusart 2010 page 18 Table 6.6 and page 2 Section 2. Class EASY.
The binary lengths of a positive lower mantissa and an upper mantissa give
the power-of-two comparisons used by the finite cell proof. -/
theorem dyadic_exponents_of_mantissa {a l u s : ℕ}
    (hl0 : 0 < l) (hl : l * 2 ^ s ≤ primorial a) (hu : primorial a ≤ u * 2 ^ s) :
    2 ^ (l.log2 + s) ≤ primorial a ∧ primorial a < 2 ^ (u.log2 + 1 + s) := by
  rw [pow_add, pow_add (2 : ℕ) (u.log2 + 1) s]
  exact ⟨(Nat.mul_le_mul_right _ (Nat.log2_self_le (by omega))).trans hl,
    hu.trans_lt (Nat.mul_lt_mul_of_pos_right Nat.lt_log2_self (by positivity))⟩

/-- LEAF Dusart 2010 page 4, Theorem 5.2. Class EASY.
The two integer mantissas from the prefix check suffice for a one-unit
enclosure of theta at the predecessor of the printed threshold. -/
theorem theta_predecessor_of_mantissas
    (hl : 705687811946344719523365 * 2 ^ 176803656 ≤ primorial 122568682)
    (hu : primorial 122568682 ≤ 705687811946344719534845 * 2 ^ 176803656) :
    θ 122568682 ∈ Set.Icc (122551010 : ℝ) 122551011 := by
  have hlo : (705687811946344719523365 : ℝ) * 2 ^ 176803656 ≤ primorial 122568682 := by
    exact_mod_cast hl
  have hhi : (primorial 122568682 : ℝ) ≤ 705687811946344719534845 * 2 ^ 176803656 := by
    exact_mod_cast hu
  have h1 := log_le_log (by positivity) hlo
  have h2 := log_le_log (show (0 : ℝ) < primorial 122568682 by exact_mod_cast primorial_pos _) hhi
  rw [log_mul (by norm_num) (pow_ne_zero _ (by norm_num)), log_pow] at h1 h2
  have h3 := log_le_log (show 0 < (2 : ℝ)^79 by positivity)
    (show (2 : ℝ)^79 ≤ 705687811946344719523365 by norm_num)
  have h4 := log_le_log (show 0 < (705687811946344719534845 : ℝ)^4 by positivity)
    (show (705687811946344719534845 : ℝ)^4 ≤ 2^317 by exact_mod_cast (show (705687811946344719534845 : ℕ)^4 ≤ 2^317 by decide +kernel))
  rw [log_pow] at h3
  rw [log_pow, log_pow] at h4
  rw [theta_eq_log_primorial, Nat.floor_ofNat]
  norm_num only [Nat.cast_ofNat] at h1 h2 h3 h4
  exact ⟨by linarith [log_two_gt_d9], by linarith [log_two_lt_d9]⟩

/-- LEAF Dusart 2010 page 18 Table 6.6 and page 2 Section 2. Class EASY.
Above the square root of the block endpoint, coprimality with the small
primorial detects every prime in the block. -/
theorem prime_iff_coprime_sieve {n b : ℕ} (hn : 2 ≤ n) (hnb : n ≤ b)
    (hroot : Nat.sqrt b < n) :
    n.Prime ↔ n.Coprime (primorial (Nat.sqrt b)) := by
  constructor
  · intro hp
    rw [hp.coprime_iff_not_dvd, hp.dvd_primorial_iff]
    omega
  · intro h
    by_contra hc
    have hp := Nat.minFac_prime (show n ≠ 1 by omega)
    have hsq := (Nat.minFac_sq_le_self (by omega) hc).trans hnb
    have hs : n.minFac ≤ Nat.sqrt b := Nat.le_sqrt.mpr (by simpa [pow_two] using hsq)
    exact (Nat.Prime.not_coprime_iff_dvd.mpr
      ⟨n.minFac, hp, Nat.minFac_dvd n, hp.dvd_primorial_iff.mpr hs⟩) h

/-- LEAF Dusart 2010 page 18 Table 6.6 and page 2 Section 2. Class EASY.
Sieving a finite block at its right endpoint gives its exact primorial
multiplier. The left endpoint is excluded and the right one is included. -/
theorem primorial_block_from_sieve {a d : ℕ} (ha : 1 ≤ a) (hroot : Nat.sqrt (a + d) ≤ a) :
    primorial (a + d) = primorial a *
      ∏ p ∈ (Finset.Ico (a + 1) (a + d + 1)).filter
        (fun p => p.Coprime (primorial (Nat.sqrt (a + d)))), p := by
  rw [primorial_add]
  congr 2
  apply Finset.filter_congr
  intro p hp
  obtain ⟨hl, hu⟩ := Finset.mem_Ico.mp hp
  exact prime_iff_coprime_sieve (by omega) (by omega) (by omega)

/-- Exact block product for the primorial computation on Dusart 2010 page 18.
The sieve multiplies an integer precisely when it is coprime to the wheel. -/
def blockProduct (wheel a : ℕ) : ℕ → ℕ
  | 0 => 1
  | d + 1 => blockProduct wheel a d *
      (if Nat.gcd (a + d + 1) wheel = 1 then a + d + 1 else 1)

/-- LEAF Dusart 2010 page 18 Table 6.6. Class EASY.
The interval product defining one sieve block equals its recursive computation. -/
theorem blockProduct_spec (wheel a d : ℕ) :
    (∏ p ∈ (Finset.Ico (a + 1) (a + d + 1)).filter (fun p => p.Coprime wheel), p) =
      blockProduct wheel a d := by
  classical
  rw [Finset.prod_filter, Finset.prod_Ico_eq_prod_range, show a + d + 1 - (a + 1) = d by omega]
  induction d with
  | zero => simp [blockProduct]
  | succ d ih =>
    rw [Finset.prod_range_succ, ih, blockProduct]
    simp only [Nat.Coprime, show a + 1 + d = a + d + 1 by omega]

/-- LEAF Dusart 2010 page 18 Table 6.6. Class EASY.
A wheel for the largest endpoint works for every block in the same sieve range. -/
theorem primorial_block_with_wheel {a d b wheel : ℕ} (ha : 1 ≤ a)
    (hmax : a + d ≤ b) (hs : Nat.sqrt b ≤ a) (hw : primorial (Nat.sqrt b) = wheel) :
    primorial (a + d) = primorial a * blockProduct wheel a d := by
  rw [primorial_add, ← blockProduct_spec]
  congr 2
  apply Finset.filter_congr
  intro p hp
  obtain ⟨hl, hu⟩ := Finset.mem_Ico.mp hp
  rw [← hw]
  exact prime_iff_coprime_sieve (by omega) (by omega) (by omega)

/-- Bisect an interval of binary exponents using comparisons of natural numbers. -/
def bisectExponent (v : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, hi => hi
  | k+1, lo, hi =>
    let m := (lo+hi)/2
    if v < 2^m then bisectExponent v k lo m else bisectExponent v k m hi

/-- LEAF Dusart 2010 page 18 Table 6.6. Class EASY.
Bisection preserves a strict upper power of two. -/
theorem bisectExponent_bound (v k lo hi : ℕ) (h : v < 2^hi) :
    v < 2^(bisectExponent v k lo hi) := by
  induction k generalizing lo hi with
  | zero => exact h
  | succ k ih =>
    simp only [bisectExponent]
    split
    · exact ih _ _ (by assumption)
    · exact ih _ _ h

/-- Upper binary exponent for n to the power 1024. Ten bisections refine
an initial interval of width 1024. Dusart 2010 page 18. -/
def cellExponent (n : ℕ) : ℕ :=
  bisectExponent (n^1024) 10 (1024*n.log2) (1024*(n.log2+1))

/-- LEAF Dusart 2010 page 18 Table 6.6. Class EASY.
The exponent from the ten comparisons is a valid strict upper bound. -/
theorem cellExponent_bound (n : ℕ) : n^1024 < 2^(cellExponent n) := by
  apply bisectExponent_bound
  rw [Nat.mul_comm 1024, pow_mul]
  exact Nat.pow_lt_pow_left Nat.lt_log2_self (by omega)

/-- Finite cell check using endpoint primorial mantissas. The scale stays
symbolic. Dusart 2010 page 18 Table 6.6. -/
def cellBudget (a d l u s : ℕ) : Bool :=
  let k : ℕ := l.log2 + s
  let m : ℕ := u.log2 + 1 + s
  let j := cellExponent (a+d+1)
  decide (0 < l ∧ 20 * max (((a + d + 1 : ℕ) : ℚ) - 0.6931471803 * k)
    (0.6931471808 * m - (a + 1 : ℕ)) * (0.6931471808 * j / 1024)^2 < (a + 1 : ℕ))

/-- LEAF Dusart 2010 page 18 Table 6.6. Class EASY.
A successful integer cell check proves the strict row throughout the real cell. -/
theorem checked_cell_sound {a d l u s : ℕ} {x : ℝ} (ha : 1 ≤ a)
    (hl : l * 2^s ≤ primorial (a+1)) (hu : primorial (a+d) ≤ u * 2^s)
    (hx : ((a+1 : ℕ) : ℝ) ≤ x) (hx' : x < ((a+d+1 : ℕ) : ℝ))
    (hc : cellBudget a d l u s = true) :
    |θ x - x| < 0.05*x/log x^2 := by
  obtain ⟨hl0, hb⟩ := of_decide_eq_true hc
  apply theta_bound_on_dyadic_cell (a := a+1) (b := a+d+1)
    (k := l.log2+s) (m := u.log2+1+s) (j := cellExponent (a+d+1)) (by omega) hx hx'
  · rw [pow_add]
    exact (Nat.mul_le_mul_right _ (Nat.log2_self_le (by omega))).trans hl
  · rw [show a+d+1-1 = a+d by omega, pow_add]
    exact hu.trans_lt (Nat.mul_lt_mul_of_pos_right Nat.lt_log2_self (by positivity))
  · exact cellExponent_bound _
  · exact hb

/-- Check successive real cells against one fixed sieve wheel. Full mantissas
are retained inside this block. Dusart 2010 page 18 Table 6.6. -/
def checkWidths (wheel s a l u : ℕ) : List ℕ → Bool
  | [] => true
  | d :: ds =>
    let B := blockProduct wheel a d
    cellBudget a d (l * blockProduct wheel a 1) (u * B) s &&
      checkWidths wheel s (a+d) (l*B) (u*B) ds

/-- LEAF Dusart 2010 page 18 Table 6.6. Class MEDIUM.
A list of successful cell checks covers every real point between its endpoints. -/
theorem checked_widths_sound {a b wheel l u s : ℕ} {ds : List ℕ} {x : ℝ}
    (ha : 1 ≤ a) (hs : Nat.sqrt b ≤ a) (hw : primorial (Nat.sqrt b) = wheel)
    (hmax : a + ds.sum ≤ b) (hl : l * 2^s ≤ primorial a) (hu : primorial a ≤ u * 2^s)
    (hcheck : checkWidths wheel s a l u ds = true)
    (hx : ((a+1 : ℕ) : ℝ) ≤ x) (hx' : x < ((a+ds.sum+1 : ℕ) : ℝ)) :
    |θ x - x| < 0.05*x/log x^2 := by
  induction ds generalizing a l u with
  | nil => simp only [List.sum_nil, Nat.add_zero] at hx'; linarith
  | cons d ds ih =>
    simp only [List.sum_cons] at hmax hx'
    obtain ⟨hc, ht⟩ := Bool.and_eq_true_iff.mp hcheck
    let B := blockProduct wheel a d
    have he : primorial (a+d) = primorial a * B :=
      primorial_block_with_wheel ha (by omega) hs hw
    have hlo : l*B*2^s ≤ primorial (a+d) := by
      rw [he, Nat.mul_right_comm]; exact Nat.mul_le_mul_right B hl
    have hup : primorial (a+d) ≤ u*B*2^s := by
      rw [he, Nat.mul_right_comm u]; exact Nat.mul_le_mul_right B hu
    by_cases h : x < ((a+d+1 : ℕ) : ℝ)
    · have hd : 0 < d := by
        by_contra! h0
        obtain rfl : d = 0 := by omega
        simp only [Nat.add_zero] at h
        linarith
      have he1 := primorial_block_with_wheel (d := 1) ha (by omega) hs hw
      apply checked_cell_sound ha (u := u*B) (s := s) ?_ hup hx h hc
      rw [he1, Nat.mul_right_comm]; exact Nat.mul_le_mul_right _ hl
    · apply ih (a := a+d) (l := l*B) (u := u*B) (by omega) (by omega) (by omega) hlo hup ht (le_of_not_gt h)
      simpa only [Nat.add_assoc] using hx'

/-- Wheel for the first real block of Dusart 2010 page 18, written in base ten to the sixtieth power. -/
def firstWheel : ℕ :=
  [1872014191971,
   191968668764258350914371148581111591945325127747071529951902,
   393222148209064873432220050230056399775202490892000073095120,
   157926590475261411950415763368128073893670559964480235214769,
   406664170561039429114880581856783454571273132286781434647461,
   677911304858277372368989392399419135246418435454287230806014,
   247459040642038554116652199343845427647108308044737854150921,
   492561307329637550377930671406996859276665743661298960701007,
   739244437981013648621539134434756326889029049115827753399316,
   273788463970812445477518645861741969957999238227961587016611,
   634300552457554554881308534533848556218156542293423813143666,
   331012330383853303403050507412005600464186619330423435383342,
   295885853432456152929829265585877806755823928113274598451682,
   92954186703261877748945290337009080847585942696549234530063,
   443170786483299624927569090560591055689649006761225866647893,
   460787952713057173627671271259829917568286010164115377649400,
   56564328949999060949954117844542780648036015740765541833496,
   298744896945032433185684692938684397243042633749696294237266,
   480194879280676483216358280101034293538196311794285926364418,
   439157261452101848532539263166514820676942460150749661918316,
   511562827332106411252056288389555742034456496974824859334012,
   183330647179251366628657204771139804531428896658535621122163,
   860234978423135899656403914938256292435879431119579370426799,
   148100856118341113136332084301479503038720062866860883084829,
   36299095483164759927017591194058955380813824695391625175395,
   186116562720972542714483755499413286133520186623730498180263,
   703200147751582864544135401478454803397069091338745380049371,
   273702566705019211149075972157518789747691634543915353217531,
   578137631412358111296373577580818572692643909147709946487704,
   424341484651391113605825363018026530493288704158100836777886,
   716377360369181902169575944962317438259789760799883665799410,
   968876425673360439070080990405286631549622159675512060503592,
   141162771021978909755288192439462155257474363739797484634089,
   600225088045178060618579306567878031084427141183115904699903,
   702261841704804710093584959807575285215108645673191676619985,
   152024413618365889410568394067581144704980073970960824282516,
   230138636638303792241263552155377178594570315161224293331557,
   533350315492741094326571980453408662577097390115526319755321,
   369541032057752876694237997103011492729974387132542001201904,
   162341656363754878382106307025149404215985905879770342434942,
   624047246176671589530194099858955327386686206332788946664243,
   47693306059119422172767281121689181077642638549304501930595,
   216598358053783087046963290365818027618441807062494321314780,
   710675904068835701626857450383862305902676160103931251765509,
   696335941827780617189624356007356414843136109735670688737793,
   429432476482065580191382686663169091717819192866298276488191,
   863603254997513291670475065161710708807062816275628136360915,
   599978186998554054116483203678076610225879158620485366242653,
   347177265974877755193845265828324285538573021536155162577382,
   533569301053645646012832254269428620090798809897932155782686,
   262848537671255352011949128677526244877141087123783026307073,
   289490961767236692231645314150637480587562742779572306901758,
   90223855121066674526770908959465051778903413815283919023025,
   244970071233833628141423099666852723899646719773606403333411,
   653829448871114830708636431003697096491327696640152669373231,
   421514700699355081129113657618389900111181132483430151893349,
   891878914223091707179884134426815190421263606468924149327335,
   455073830460773234738829944949272968576034845899995176518433,
   698339873470909330400215677324864325273194164517708560698172,
   275689089330674152698357257671759307656810226366425793049360,
   950643581009500402982924158287745273616020201366779176327177,
   468621250577868716440197453456274939577772861228882087793998,
   613132291753183971564730355080050750980655143249202552553507,
   921572230526504572498261182054839309865149618187710889241410,
   412927087437231043177639063339311492639705646107246287611474,
   958000774062259067388622761852631028761619622215032311943042,
   965300915624107241300723997298577454466017735545679249070717,
   397630296298541216319227053235771277070385004446508571116626,
   593874936207902978745019483200868770614263569779668626595020,
   294878682336379869125223237012148649543278916167524479292899,
   627521269278972727066431954103699287910675746335616381055651,
   596328295898477590448115755903152080699601499250558237519632,
   851601949553532563857746458090273580428189753522865641023673,
   824591392069006585258290469747039895984718503447950428193080,
   652628804285185403613843286800731622060493610184124815211750,
   942098653629303071040714252952231708872242489804303219146266,
   97973964968316528888599342565667566634747584091110509465208,
   358030191055473235836731687642256413950402778946877618013269,
   146709456197776512363076355321989461430408810874705582585653,
   388265927684248790429168261886233764554437995857615262799010].foldl (fun acc n : ℕ => acc * 10^60 + n) 0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
/-- LEAF Dusart 2010 page 18 Table 6.6. Class EASY.
The wheel for the first 4096 inputs equals the primorial through 11071. -/
theorem first_wheel_checked : primorial 11071 = firstWheel := by
  change primorial (105 + 10966) = _
  rw [primorial_block_with_wheel (b := 11071) (wheel := primorial 105)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- LEAF Dusart 2010 page 4 Theorem 5.2. Class EASY.
Any integer cutoff for the strict 0.05 row is at least 122568683,
conditional on the two predecessor mantissas. -/
theorem cutoff_minimal_of_mantissas {n : ℕ}
    (hl : 705687811946344719523365 * 2^176803656 ≤ primorial 122568682)
    (hu : primorial 122568682 ≤ 705687811946344719534845 * 2^176803656)
    (hrow : ∀ x : ℝ, (n : ℝ) ≤ x → |θ x - x| < 0.05*x/log x^2) :
    122568683 ≤ n := by
  by_contra! h
  have hbad := (dusart_first_cell_and_predecessor (theta_predecessor_of_mantissas hl hu)).1
  exact hbad (hrow 122568682 (by exact_mod_cast (show n ≤ 122568682 by omega)))

/-- Round the endpoints of a primorial enclosure outward after multiplication.
The shift keeps the leading 80 bits of the upper endpoint. Dusart 2010 page 18. -/
def roundMantissas (l u s B : ℕ) : ℕ × ℕ × ℕ :=
  let t := (u*B).log2 + 1 - 80
  let q := 2^t
  (l*B/q, (u*B+q-1)/q, s+t)

/-- LEAF Dusart 2010 page 18 Table 6.6. Class EASY.
The two rounded mantissas still enclose the new primorial. -/
theorem roundMantissas_sound {a d l u s B : ℕ}
    (hl : l * 2^s ≤ primorial a) (hu : primorial a ≤ u * 2^s)
    (hB : primorial (a+d) = primorial a * B) :
    let next := roundMantissas l u s B
    next.1 * 2^next.2.2 ≤ primorial (a+d) ∧ primorial (a+d) ≤ next.2.1 * 2^next.2.2 := by
  let t := (u*B).log2 + 1 - 80
  let q := 2^t
  have hq : 0 < q := by dsimp [q]; positivity
  have hup : u*B ≤ ((u*B+q-1)/q)*q := by
    rw [mul_comm _ q, ← Nat.ceilDiv_eq_add_pred_div]
    exact (ceilDiv_le_iff_le_mul hq).1 le_rfl
  change (l*B/q) * 2^(s+t) ≤ primorial (a+d) ∧ primorial (a+d) ≤ ((u*B+q-1)/q)*2^(s+t)
  rw [hB, pow_add, ← Nat.mul_assoc, Nat.mul_right_comm (l*B/q),
    ← Nat.mul_assoc, Nat.mul_right_comm ((u*B+q-1)/q)]
  constructor
  · calc
      _ ≤ (l*B)*2^s := Nat.mul_le_mul_right _ (Nat.div_mul_le_self _ _)
      _ = l*2^s*B := Nat.mul_right_comm _ _ _
      _ ≤ _ := Nat.mul_le_mul_right _ hl
  · calc
      _ ≤ u*2^s*B := Nat.mul_le_mul_right _ hu
      _ = u*B*2^s := Nat.mul_right_comm _ _ _
      _ ≤ _ := Nat.mul_le_mul_right _ hup

/-- Check block widths and outward-rounded successor mantissas. A recorded
successor is used only after its value has been checked. Dusart 2010 page 18. -/
def checkRoundedBlocks (wheel a l u s : ℕ) : List (ℕ × ℕ × ℕ × ℕ) → Bool
  | [] => true
  | (d, l', u', s') :: rows =>
    let B := blockProduct wheel a d
    decide (roundMantissas l u s B = (l',u',s')) &&
      cellBudget a d (l * blockProduct wheel a 1) (u * B) s &&
      checkRoundedBlocks wheel (a+d) l' u' s' rows

/-- LEAF Dusart 2010 page 18 Table 6.6. Class MEDIUM.
A successful rounded block replay proves the strict row for every real
point in its range, from a single starting primorial enclosure. -/
theorem checked_rounded_blocks_sound {a b wheel l u s : ℕ}
    {rows : List (ℕ × ℕ × ℕ × ℕ)} {x : ℝ}
    (ha : 1 ≤ a) (hs : Nat.sqrt b ≤ a) (hw : primorial (Nat.sqrt b) = wheel)
    (hmax : a + (rows.map Prod.fst).sum ≤ b)
    (hl : l * 2^s ≤ primorial a) (hu : primorial a ≤ u * 2^s)
    (hc : checkRoundedBlocks wheel a l u s rows = true)
    (hx : ((a+1 : ℕ) : ℝ) ≤ x) (hx' : x < ((a+(rows.map Prod.fst).sum+1 : ℕ) : ℝ)) :
    |θ x - x| < 0.05*x/log x^2 := by
  induction rows generalizing a l u s with
  | nil => simp only [List.map_nil, List.sum_nil, Nat.add_zero] at hx'; linarith
  | cons row rows ih =>
    rcases row with ⟨d,l',u',s'⟩
    simp only [List.map_cons, List.sum_cons] at hmax hx'
    simp only [checkRoundedBlocks, Bool.and_eq_true, decide_eq_true_eq] at hc
    obtain ⟨⟨hr, hb⟩, ht⟩ := hc
    have he := primorial_block_with_wheel (d := d) ha (by omega) hs hw
    have hend := roundMantissas_sound hl hu he
    dsimp only at hend
    rw [hr] at hend
    by_cases h : x < ((a+d+1 : ℕ) : ℝ)
    · have hd : 0 < d := by
        by_contra! h0
        obtain rfl : d = 0 := by omega
        simp only [Nat.add_zero] at h
        linarith
      have he1 := primorial_block_with_wheel (d := 1) ha (by omega) hs hw
      apply checked_cell_sound ha (u := u * blockProduct wheel a d) (s := s) ?_ ?_ hx h hb
      · rw [he1, Nat.mul_right_comm]; exact Nat.mul_le_mul_right _ hl
      · rw [he, Nat.mul_right_comm u]; exact Nat.mul_le_mul_right _ hu
    · apply ih (a := a+d) (l := l') (u := u') (s := s') (by omega) (by omega)
        (by omega) hend.1 hend.2 ht (le_of_not_gt h)
      simpa only [Nat.add_assoc] using hx'

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
/-- LEAF Dusart 2010 pages 4 and 18, the first finite range in the proof of Theorem 5.2.
Class MEDIUM. The first 4096 real units follow from two predecessor mantissas. -/
theorem first_block_of_mantissas {x : ℝ}
    (hl : 705687811946344719523365 * 2^176803656 ≤ primorial 122568682)
    (hu : primorial 122568682 ≤ 705687811946344719534845 * 2^176803656)
    (hx : 122568683 ≤ x) (hx' : x < 122572779) :
    |θ x - x| < 0.05*x/log x^2 := by
  let rows : List (ℕ × ℕ × ℕ × ℕ) :=
    [(8, 1177014754681659550310115, 1177014754681659550329263, 176803709),
     (8, 1177014754681659550310115, 1177014754681659550329263, 176803709),
     (16, 1074859325597086606142761, 1074859325597086606160248, 176803736),
     (16, 1074859325597086606142761, 1074859325597086606160248, 176803736),
     (16, 896378168611760765588007, 896378168611760765602591, 176803790),
     (16, 747534154493963463182517, 747534154493963463194680, 176803844),
     (16, 623405911117241355884534, 623405911117241355894679, 176803898),
     (32, 1039778763799802864210083, 1039778763799802864227004, 176803951),
     (64, 723138861357751049675060, 723138861357751049686830, 176804059),
     (64, 1101445508442854136115388, 1101445508442854136133316, 176804139),
     (64, 766029927382871077062178, 766029927382871077074648, 176804247),
     (64, 699546370413012111135179, 699546370413012111146568, 176804274),
     (32, 973039914398336236511168, 973039914398336236527011, 176804381),
     (32, 811471107197340980951302, 811471107197340980964515, 176804435),
     (64, 1128725534740181891864342, 1128725534740181891882721, 176804542),
     (64, 716879738477572925367329, 716879738477572925379003, 176804677),
     (64, 654663292848090667544913, 654663292848090667555575, 176804704),
     (64, 910617161139647070424337, 910617161139647070439169, 176804811),
     (64, 633322341524877623613231, 633322341524877623623547, 176804919),
     (64, 880936586437254987099554, 880936586437254987113904, 176805026),
     (64, 612682428803844557405536, 612682428803844557415518, 176805134),
     (64, 710727312948678849766998, 710727312948678849778578, 176805295),
     (64, 1082561143303047855145758, 1082561143303047855163397, 176805375),
     (128, 797610133037580002398171, 797610133037580002411168, 176805671),
     (128, 1109472546067454858387278, 1109472546067454858405358, 176805778),
     (128, 1073350971031519432740437, 1073350971031519432757929, 176805993),
     (128, 948298954420077934761872, 948298954420077934777327, 176806235),
     (128, 1204624850686528655836213, 1204624850686528655855847, 176806369),
     (128, 1064298413853523270848378, 1064298413853523270865726, 176806611),
     (128, 858727092036957731819439, 858727092036957731833437, 176806880),
     (128, 1090859110201708638341777, 1090859110201708638359560, 176807014),
     (256, 612183120549648634844396, 612183120549648634854377, 176807391),
     (256, 1046651738372918298059467, 1046651738372918298076533, 176807847),
     (256, 643222367041433217359247, 643222367041433217369736, 176808197),
     (256, 917213831591578876156502, 917213831591578876171460, 176808707),
     (256, 675913109631374568037017, 675913109631374568048041, 176809003),
     (256, 830836787945508118147523, 830836787945508118161075, 176809352),
     (256, 777855091320260247884693, 777855091320260247897381, 176809782),
     (256, 687355413861550774610073, 687355413861550774621286, 176810024)]
  have hw : primorial (Nat.sqrt 122572778) = firstWheel := by
    rw [show Nat.sqrt 122572778 = 11071 by decide +kernel]
    exact first_wheel_checked
  exact checked_rounded_blocks_sound (a := 122568682) (rows := rows) (b := 122572778)
    (by decide) (by decide +kernel) hw (by decide +kernel) hl hu (by decide +kernel)
    (by simpa only [Nat.reduceAdd, Nat.cast_ofNat] using hx)
    (by change x < 122572779; exact hx')

open LeanLab.Verifications.Top50.Bits

/-- LEAF Dusart 2010 page 18 Table 6.6. Class MEDIUM.
A shifted composite mask never marks a prime if every trial divisor is at least two. -/
theorem prime_not_marked {lo W i : ℕ} (hp : (lo+i).Prime) (ds : List ℕ)
    (hd : ∀ d ∈ ds, 2 ≤ d) : (wsieve lo W ds).testBit i = false := by
  induction ds with
  | nil => simp [wsieve]
  | cons d ds ih =>
    have hd2 := hd d (by simp)
    have ht := ih (fun q hq => hd q (by simp [hq]))
    simp only [wsieve, Nat.testBit_or, ht, Bool.or_false]
    by_contra! hm
    have hm' : ((rep d (jOf d W) <<< (firstMul d (max lo (d*d)) - lo)).testBit i) = true := by
      simpa using hm
    rw [Nat.testBit_shiftLeft] at hm'
    obtain ⟨hoff, hrep⟩ := Bool.and_eq_true_iff.mp hm'
    have ho := of_decide_eq_true hoff
    have hdvd := ((testBit_rep d (by omega) _ _).mp hrep).2
    have hf := le_firstMul d (max lo (d*d)) (by omega)
    have hdiv : d ∣ lo+i := by
      convert Nat.dvd_add (dvd_firstMul d (max lo (d*d))) hdvd using 1
      omega
    rcases hp.eq_one_or_self_of_dvd d hdiv with h | h
    · omega
    · have hsq : d*d ≤ lo+i := by omega
      nlinarith

/-- Mask of prime offsets made from a covering list of trial divisors.
The low W bits encode the window starting at lo. Dusart 2010 page 18. -/
def windowMask (lo W : ℕ) (ds : List ℕ) : ℕ :=
  (wsieve lo W ds % 2^W) ^^^ (2^W-1)

/-- LEAF Dusart 2010 page 18 Table 6.6. Class MEDIUM.
With every small prime available, a window bit is set exactly at a prime. -/
theorem windowMask_exact {lo W i : ℕ} {ds : List ℕ} (hl : 2 ≤ lo) (hi : i < W)
    (hd : ∀ d ∈ ds, 2 ≤ d)
    (hc : ∀ p : ℕ, p.Prime → p*p < lo+W → p ∈ ds) :
    (windowMask lo W ds).testBit i = true ↔ (lo+i).Prime := by
  simp only [windowMask, Nat.testBit_xor, Nat.testBit_mod_two_pow,
    Nat.testBit_two_pow_sub_one, hi, decide_true, Bool.true_and]
  constructor
  · intro hh
    by_contra hp
    let m := lo+i
    have hm : m ≠ 1 := by dsimp [m]; omega
    have hp' := Nat.minFac_prime hm
    have hsq : m.minFac*m.minFac ≤ m := by
      simpa [sq] using Nat.minFac_sq_le_self (n := m) (by dsimp [m]; omega) hp
    have hmW : m < lo+W := by dsimp [m]; omega
    have hmark := wsieve_of_dvd lo W m m.minFac hp'.one_lt.le hsq
      (by dsimp [m]; omega) hmW (Nat.minFac_dvd _) ds (hc _ hp' (by omega))
    rw [show m-lo = i by dsimp [m]; omega] at hmark
    simp [hmark] at hh
  · intro hp
    simp [prime_not_marked hp ds hd]

/-- Balanced product of set-bit positions in a power-of-two window.
Empty subwindows have product one. Dusart 2010 page 18. -/
def packedProduct : ℕ → ℕ → ℕ → ℕ
  | 0, a, v => if v.testBit 0 then a else 1
  | k+1, a, v =>
    if v = 0 then 1 else
      let w := 2^k
      packedProduct k a (v % 2^w) * packedProduct k (a+w) (v >>> w)

/-- LEAF Dusart 2010 page 18 Table 6.6. Class MEDIUM.
The balanced computation multiplies exactly the selected integers. -/
theorem packedProduct_spec (k a v : ℕ) :
    packedProduct k a v = ∏ i ∈ Finset.range (2^k), (if v.testBit i then a+i else 1) := by
  induction k generalizing a v with
  | zero => simp [packedProduct]
  | succ k ih =>
    by_cases hz : v = 0
    · subst v; simp [packedProduct]
    · simp only [packedProduct, hz, ↓reduceIte, ih, pow_succ, Nat.mul_two,
        Finset.prod_range_add]
      congr 1
      · apply Finset.prod_congr rfl
        intro i hi
        simp [Nat.testBit_mod_two_pow, Finset.mem_range.mp hi]
      · apply Finset.prod_congr rfl
        intro i hi
        simp [Nat.testBit_shiftRight, Nat.add_comm, Nat.add_left_comm]

/-- LEAF Dusart 2010 page 18 Table 6.6. Class MEDIUM.
The prime mask gives the exact multiplier between two primorials a power
of two apart. -/
theorem primorial_packed_update {a k : ℕ} {ds : List ℕ} (ha : 1 ≤ a)
    (hd : ∀ d ∈ ds, 2 ≤ d) (hc : ∀ p : ℕ, p.Prime → p*p < a+1+2^k → p ∈ ds) :
    primorial (a+2^k) = primorial a * packedProduct k (a+1) (windowMask (a+1) (2^k) ds) := by
  rw [primorial_add, Finset.prod_filter, Finset.prod_Ico_eq_prod_range,
    show a+2^k+1-(a+1) = (2^k : ℕ) by rw [Nat.add_right_comm a (2^k) 1, Nat.add_sub_cancel_left], packedProduct_spec]
  congr 1
  apply Finset.prod_congr rfl
  intro i hi
  simp only [windowMask_exact (by omega : 2 ≤ a+1) (Finset.mem_range.mp hi) hd hc]

/-- Trial primes for windows ending below 11072 squared. Dusart 2010 page 18. -/
def firstWindowPrimes : List ℕ := LeanLab.Verifications.Top50.P10k ++
  [10007, 10009, 10037, 10039, 10061, 10067, 10069, 10079, 10091, 10093, 10099, 10103,
   10111, 10133, 10139, 10141, 10151, 10159, 10163, 10169, 10177, 10181, 10193, 10211,
   10223, 10243, 10247, 10253, 10259, 10267, 10271, 10273, 10289, 10301, 10303, 10313,
   10321, 10331, 10333, 10337, 10343, 10357, 10369, 10391, 10399, 10427, 10429, 10433,
   10453, 10457, 10459, 10463, 10477, 10487, 10499, 10501, 10513, 10529, 10531, 10559,
   10567, 10589, 10597, 10601, 10607, 10613, 10627, 10631, 10639, 10651, 10657, 10663,
   10667, 10687, 10691, 10709, 10711, 10723, 10729, 10733, 10739, 10753, 10771, 10781,
   10789, 10799, 10831, 10837, 10847, 10853, 10859, 10861, 10867, 10883, 10889, 10891,
   10903, 10909, 10937, 10939, 10949, 10957, 10973, 10979, 10987, 10993, 11003, 11027,
   11047, 11057, 11059, 11069, 11071]

/-- LEAF Dusart 2010 page 18 Table 6.6. Class EASY.
The trial list consists of primes and its product is the complete wheel. -/
theorem firstWindowPrimes_spec :
    (∀ p ∈ firstWindowPrimes, p.Prime) ∧ firstWindowPrimes.prod = primorial 11071 := by
  constructor
  · intro q hq
    exact LeanLab.primeB_sound (List.all_eq_true.mp
      (show firstWindowPrimes.all LeanLab.primeB = true by decide +kernel) q hq)
  · rw [first_wheel_checked]
    decide +kernel

/-- LEAF Dusart 2010 page 18 Table 6.6. Class EASY.
Every required trial prime is present below the square of 11072. -/
theorem primorial_first_window {a k : ℕ} (ha : 1 ≤ a) (hbound : a+1+2^k ≤ 11072^2) :
    primorial (a+2^k) = primorial a * packedProduct k (a+1)
      (windowMask (a+1) (2^k) (firstWindowPrimes.filter (fun p => p*p < a+1+2^k))) := by
  apply primorial_packed_update ha
  · intro d hd
    exact (firstWindowPrimes_spec.1 d (List.mem_filter.mp hd).1).two_le
  · intro p hp hs
    apply List.mem_filter.mpr
    refine ⟨?_, by simpa using hs⟩
    have hsmall : p ≤ 11071 := by nlinarith
    have hdiv := hp.dvd_primorial_iff.mpr hsmall
    rw [← firstWindowPrimes_spec.2] at hdiv
    obtain ⟨q, hq, hd⟩ := (Nat.prime_iff.mp hp).dvd_prod_iff.mp hdiv
    have he := (Nat.prime_dvd_prime_iff_eq hp (firstWindowPrimes_spec.1 q hq)).mp hd
    rwa [he]

end LeanLab.KadiriLumley2014.Dusart811
