import LeanLab.HelfgottMajor.DigammaEnvelope684
import LeanLab.HelfgottMajor.Prep1121VIPiecesHigh

/-!
Rational interval certificates for the compact digamma main term envelope.
Derived support for P0014 page 34 display 4.10 and the sharper Binet remainder route.
All 29 cells are checked by norm_num and the existing Mercator estimate.
AI wrote this Lean code. Binary Goldbach is open.
-/

namespace LeanLab.HelfgottMajor.DigammaCompact684
open Real Complex Set
open DigammaEnvelope684
/-- The argument bound from a cubic arctangent expansion about one.
Derived support for P0014 page 34 display 4.10. -/
lemma arg_quarter_upper (t : ℝ) (ht : 0 < t) :
    Complex.arg ((5 / 2 : ℂ) + t * I) ≤
      Real.pi / 4 + (2 * t - 5) / (2 * t + 5) +
        |(2 * t - 5) / (2 * t + 5)| ^ 3 / 3 := by
  let x : ℝ := 2 * t / 5
  let y : ℝ := (2 * t - 5) / (2 * t + 5)
  have hx : 0 < x := by dsimp [x]; positivity
  have hy : y < 1 := by
    dsimp [y]
    rw [div_lt_one (by positivity)]
    linarith
  have hadd := Real.arctan_add (x := 1) (y := y) (by simpa using hy)
  rw [Real.arctan_one] at hadd
  have hrat : (1 + y) / (1 - y) = x := by
    dsimp [x, y]
    field_simp
    <;> ring
  simp only [one_mul] at hadd
  rw [hrat] at hadd
  have hbound : Real.arctan y ≤ y + |y| ^ 3 / 3 := by
    by_cases h0 : 0 ≤ y
    · linarith [Real.arctan_le_self h0, pow_nonneg (abs_nonneg y) 3]
    · have hh := BookL1614.arctan_ge_sub_cube (by linarith : 0 ≤ -y)
      rw [Real.arctan_neg] at hh
      rw [abs_of_nonpos (by linarith : y ≤ 0)]
      linarith
  rw [arg_on_line]
  change Real.arctan x ≤ Real.pi / 4 + y + |y| ^ 3 / 3
  linarith

set_option maxHeartbeats 1000000 in
/-- Endpoint bounds and a rational squared norm certificate control one compact cell.
Derived support for the P0014 page 34 digamma envelope. -/
lemma compact_cell (a b L R J : ℝ) (ha : 2 ≤ a) (hab : a ≤ b) (hb : b ≤ 3)
    (hL : Real.log (b ^ 2 + 25 / 4) ≤ L)
    (hR : L / 2 - 5 / (4 * (b ^ 2 + 25 / 4)) +
      (b ^ 2 - 25 / 4) / (12 * (b ^ 2 + 25 / 4) ^ 2) - 3 / (2 * (b ^ 2 + 9 / 4)) ≤ R)
    (hJ : (3.1415926536 : ℝ) / 4 + (2 * b - 5) / (2 * b + 5) +
      |(2 * b - 5) / (2 * b + 5)| ^ 3 / 3 + b / (2 * (a ^ 2 + 25 / 4)) +
      5 * b / (12 * (a ^ 2 + 25 / 4) ^ 2) + 2 * a / (a ^ 2 + 1 / 4) +
      a / (a ^ 2 + 9 / 4) ≤ J)
    (hbudget : R ^ 2 + J ^ 2 ≤
      (0.6931471803 + 1 - 2 / a + 3 / 2 - 2 / 9375) ^ 2)
    (t : ℝ) (hat : a ≤ t) (htb : t ≤ b) :
    ‖Complex.log ((5 / 2 : ℂ) + t * I) - 1 / (2 * ((5 / 2 : ℂ) + t * I)) -
          1 / (12 * ((5 / 2 : ℂ) + t * I) ^ 2) -
        (((-1 / 2 : ℂ) + t * I)⁻¹ + ((1 / 2 : ℂ) + t * I)⁻¹ + ((3 / 2 : ℂ) + t * I)⁻¹)‖ +
      2 / 9375 ≤ Real.log t + 3 / 2 := by
  let w : ℂ := (5 / 2 : ℂ) + t * I
  let A : ℂ := Complex.log w - 1 / (2 * w) - 1 / (12 * w ^ 2) -
      (((-1 / 2 : ℂ) + t * I)⁻¹ + ((1 / 2 : ℂ) + t * I)⁻¹ + ((3 / 2 : ℂ) + t * I)⁻¹)
  have ha0 : 0 < a := by linarith
  have ht : 2 ≤ t := le_trans ha hat
  have ht0 : 0 < t := by linarith
  have hb0 : 0 < b := by linarith
  have ht3 : t ≤ 3 := le_trans htb hb
  have hta2 : a ^ 2 ≤ t ^ 2 := by nlinarith
  have htb2 : t ^ 2 ≤ b ^ 2 := by nlinarith
  have ht2 : 4 ≤ t ^ 2 := by nlinarith
  have hb2 : b ^ 2 ≤ 9 := by nlinarith
  obtain ⟨hRe, hIm⟩ := main_term_parts t
  change A.re = _ at hRe
  change A.im = _ at hIm
  have hnsq : ‖w‖ ^ 2 = t ^ 2 + 25 / 4 := by
    rw [Complex.sq_norm]
    norm_num [w, Complex.normSq]
    <;> ring
  have hlognorm : 2 * Real.log ‖w‖ = Real.log (t ^ 2 + 25 / 4) := by
    rw [← hnsq, Real.log_pow]
    norm_num
  have hlogupper : Real.log ‖w‖ ≤ L / 2 := by
    have hh := Real.log_le_log (by positivity : (0 : ℝ) < t ^ 2 + 25 / 4)
      (by linarith : t ^ 2 + 25 / 4 ≤ b ^ 2 + 25 / 4)
    linarith
  have hcup : (t ^ 2 - 25 / 4) / (12 * (t ^ 2 + 25 / 4) ^ 2) ≤
      (b ^ 2 - 25 / 4) / (12 * (b ^ 2 + 25 / 4) ^ 2) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hprod : t ^ 2 * b ^ 2 ≤ 81 := by nlinarith [mul_nonneg (sub_nonneg.mpr ht2) (sub_nonneg.mpr hb2)]
    have hfac : 0 ≤ (3 * (25 / 4 : ℝ) ^ 2 + (25 / 4) * (t ^ 2 + b ^ 2) - t ^ 2 * b ^ 2) := by
      nlinarith [sq_nonneg t, sq_nonneg b]
    have hh := mul_nonneg (sub_nonneg.mpr htb2) hfac
    nlinarith only [hh]
  have hd : 5 / (4 * (b ^ 2 + 25 / 4)) ≤ 5 / (4 * (t ^ 2 + 25 / 4)) :=
    div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith)
  have he : 3 / (2 * (b ^ 2 + 9 / 4)) ≤ 3 / (2 * (t ^ 2 + 9 / 4)) :=
    div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith)
  have hRup : A.re ≤ R := by linarith only [hRe, hlogupper, hcup, hd, he, hR]
  have hRlo : 0 ≤ A.re := by
    have hn3 : (3 : ℝ) ≤ ‖w‖ := by nlinarith only [hnsq, ht2, norm_nonneg w]
    have hl := Real.log_le_log (by norm_num : (0 : ℝ) < 3) hn3
    have hd' : 5 / (4 * (t ^ 2 + 25 / 4)) ≤ 1 / 8 := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith only [ht2]
    have he' : 3 / (2 * (t ^ 2 + 9 / 4)) ≤ 6 / 25 := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith only [ht2]
    have hc' : -(1 / 120 : ℝ) ≤ (t ^ 2 - 25 / 4) / (12 * (t ^ 2 + 25 / 4) ^ 2) := by
      rw [le_div_iff₀ (by positivity)]
      nlinarith only [ht2, sq_nonneg (t ^ 2 - 4)]
    linarith only [hRe, hl, Real.log_three_gt_d9, hd', he', hc']
  have hJlo : 0 ≤ A.im := by
    have harg : 0 ≤ Complex.arg w := Complex.arg_nonneg_iff.mpr (by dsimp [w]; simpa using ht0.le)
    rw [hIm]
    positivity
  have ratio (c : ℝ) (hc : 0 ≤ c) (hca : c ≤ a ^ 2) :
      t / (t ^ 2 + c) ≤ a / (a ^ 2 + c) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hh : 0 ≤ a * t - c := by nlinarith
    nlinarith [mul_nonneg (sub_nonneg.mpr hat) hh]
  have hi1 : t / (2 * (t ^ 2 + 25 / 4)) ≤ b / (2 * (a ^ 2 + 25 / 4)) := by
    exact div_le_div₀ hb0.le htb (by positivity) (by linarith)
  have hi2 : 5 * t / (12 * (t ^ 2 + 25 / 4) ^ 2) ≤
      5 * b / (12 * (a ^ 2 + 25 / 4) ^ 2) := by
    have hs : (a ^ 2 + 25 / 4) ^ 2 ≤ (t ^ 2 + 25 / 4) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (by linarith) 2
    exact div_le_div₀ (by positivity) (by linarith) (by positivity) (by linarith)
  have hi3 := ratio (1 / 4) (by norm_num) (by nlinarith : (1 / 4 : ℝ) ≤ a ^ 2)
  have hi4 := ratio (9 / 4) (by norm_num) (by nlinarith : (9 / 4 : ℝ) ≤ a ^ 2)
  have haArg : Complex.arg w ≤ Complex.arg ((5 / 2 : ℂ) + b * I) := by
    rw [show w = (5 / 2 : ℂ) + t * I from rfl, arg_on_line, arg_on_line]
    exact Real.arctan_le_arctan_iff.mpr (by linarith)
  have haUpper := arg_quarter_upper b hb0
  have hJup : A.im ≤ J := by
    have hpi : Real.pi ≤ (3.1415926536 : ℝ) := by linarith [Real.pi_lt_d20]
    have harg : Complex.arg w ≤ (3.1415926536 : ℝ) / 4 + (2 * b - 5) / (2 * b + 5) +
        |(2 * b - 5) / (2 * b + 5)| ^ 3 / 3 := by
      linarith only [haArg, haUpper, hpi]
    have hi3' : 2 * t / (t ^ 2 + 1 / 4) ≤ 2 * a / (a ^ 2 + 1 / 4) := by
      simpa only [mul_div_assoc] using mul_le_mul_of_nonneg_left hi3 (by norm_num : (0 : ℝ) ≤ 2)
    have hsum := add_le_add (add_le_add (add_le_add (add_le_add harg hi1) hi2) hi3') hi4
    exact hIm.le.trans (hsum.trans hJ)
  have h2a : 2 / a ≤ (1 : ℝ) := (div_le_one ha0).mpr ha
  have hB0 : 0 ≤ (0.6931471803 + 1 - 2 / a + 3 / 2 - 2 / 9375 : ℝ) := by linarith
  have hnorm : ‖A‖ ≤ 0.6931471803 + 1 - 2 / a + 3 / 2 - 2 / 9375 := by
    apply (sq_le_sq₀ (norm_nonneg A) hB0).mp
    have hs := Complex.sq_norm A
    simp only [Complex.normSq_apply] at hs
    have hRsq := mul_nonneg (sub_nonneg.mpr hRup) (show 0 ≤ R + A.re by linarith)
    have hJsq := mul_nonneg (sub_nonneg.mpr hJup) (show 0 ≤ J + A.im by linarith)
    nlinarith only [hs, hRsq, hJsq, hbudget]
  have hloglower : 0.6931471803 + 1 - 2 / a ≤ Real.log t := by
    have hh := Real.log_le_sub_one_of_pos (div_pos (by norm_num : (0 : ℝ) < 2) ha0)
    rw [Real.log_div (by norm_num : (2 : ℝ) ≠ 0) ha0.ne'] at hh
    have hl := Real.log_le_log ha0 hat
    linarith [Real.log_two_gt_d9]
  change ‖A‖ + 2 / 9375 ≤ Real.log t + 3 / 2
  linarith only [hnorm, hloglower]
set_option maxHeartbeats 8000000 in
/-- The Stirling main term with the remainder budget is bounded on heights two to three.
The 29 rational intervals cover the full compact interval.
Source P0014 page 34 display 4.10, as a derived supporting envelope. -/
theorem compact_main_term_envelope (t : ℝ) (ht : 2 ≤ t) (ht3 : t ≤ 3) :
    ‖Complex.log ((5 / 2 : ℂ) + t * I) - 1 / (2 * ((5 / 2 : ℂ) + t * I)) -
          1 / (12 * ((5 / 2 : ℂ) + t * I) ^ 2) -
        (((-1 / 2 : ℂ) + t * I)⁻¹ + ((1 / 2 : ℂ) + t * I)⁻¹ + ((3 / 2 : ℂ) + t * I)⁻¹)‖ +
      2 / 9375 ≤ Real.log t + 3 / 2 := by
  by_cases h0 : t ≤ (20001 / 10000)
  ·
    have hL : Real.log ((20001 / 10000) ^ 2 + 25 / 4) ≤ (581829183 / 250000000) := by
      apply Prep1121VIPiecesHigh.log_le_series ((20001 / 10000) ^ 2 + 25 / 4)
        (((20001 / 10000) ^ 2 + 25 / 4) / 8) 3 14 (by norm_num) (by norm_num) (581829183 / 250000000)
      norm_num [Finset.sum_range_succ]
    exact compact_cell 2 (20001 / 10000) (581829183 / 250000000) (79994307 / 100000000) (1020721597 / 500000000)
      (by norm_num) (by norm_num) (by norm_num) hL
      (by norm_num) (by norm_num) (by norm_num) t (by linarith) h0
  by_cases h1 : t ≤ (2000233 / 1000000)
  ·
    have hL : Real.log ((2000233 / 1000000) ^ 2 + 25 / 4) ≤ (465473727 / 200000000) := by
      apply Prep1121VIPiecesHigh.log_le_series ((2000233 / 1000000) ^ 2 + 25 / 4)
        (((2000233 / 1000000) ^ 2 + 25 / 4) / 8) 3 14 (by norm_num) (by norm_num) (465473727 / 200000000)
      norm_num [Finset.sum_range_succ]
    exact compact_cell (20001 / 10000) (2000233 / 1000000) (465473727 / 200000000) (24999887 / 31250000) (2041432213 / 1000000000)
      (by norm_num) (by norm_num) (by norm_num) hL
      (by norm_num) (by norm_num) (by norm_num) t (by linarith) h1
  by_cases h2 : t ≤ (200041 / 100000)
  ·
    have hL : Real.log ((200041 / 100000) ^ 2 + 25 / 4) ≤ (2327437711 / 1000000000) := by
      apply Prep1121VIPiecesHigh.log_le_series ((200041 / 100000) ^ 2 + 25 / 4)
        (((200041 / 100000) ^ 2 + 25 / 4) / 8) 3 14 (by norm_num) (by norm_num) (2327437711 / 1000000000)
      norm_num [Finset.sum_range_succ]
    exact compact_cell (2000233 / 1000000) (200041 / 100000) (2327437711 / 1000000000) (800067333 / 1000000000) (2041417643 / 1000000000)
      (by norm_num) (by norm_num) (by norm_num) hL
      (by norm_num) (by norm_num) (by norm_num) t (by linarith) h2
  by_cases h3 : t ≤ (1000323 / 500000)
  ·
    have hL : Real.log ((1000323 / 500000) ^ 2 + 25 / 4) ≤ (2327529813 / 1000000000) := by
      apply Prep1121VIPiecesHigh.log_le_series ((1000323 / 500000) ^ 2 + 25 / 4)
        (((1000323 / 500000) ^ 2 + 25 / 4) / 8) 3 14 (by norm_num) (by norm_num) (2327529813 / 1000000000)
      norm_num [Finset.sum_range_succ]
    exact compact_cell (200041 / 100000) (1000323 / 500000) (2327529813 / 1000000000) (32006477 / 40000000) (1020699193 / 500000000)
      (by norm_num) (by norm_num) (by norm_num) hL
      (by norm_num) (by norm_num) (by norm_num) t (by linarith) h3
  by_cases h4 : t ≤ (2000961 / 1000000)
  ·
    have hL : Real.log ((2000961 / 1000000) ^ 2 + 25 / 4) ≤ (2327652751 / 1000000000) := by
      apply Prep1121VIPiecesHigh.log_le_series ((2000961 / 1000000) ^ 2 + 25 / 4)
        (((2000961 / 1000000) ^ 2 + 25 / 4) / 8) 3 14 (by norm_num) (by norm_num) (2327652751 / 1000000000)
      norm_num [Finset.sum_range_succ]
    exact compact_cell (1000323 / 500000) (2000961 / 1000000) (2327652751 / 1000000000) (800288173 / 1000000000) (2041372813 / 1000000000)
      (by norm_num) (by norm_num) (by norm_num) hL
      (by norm_num) (by norm_num) (by norm_num) t (by linarith) h4
  by_cases h5 : t ≤ (2001381 / 1000000)
  ·
    have hL : Real.log ((2001381 / 1000000) ^ 2 + 25 / 4) ≤ (93112667 / 40000000) := by
      apply Prep1121VIPiecesHigh.log_le_series ((2001381 / 1000000) ^ 2 + 25 / 4)
        (((2001381 / 1000000) ^ 2 + 25 / 4) / 8) 3 14 (by norm_num) (by norm_num) (93112667 / 40000000)
      norm_num [Finset.sum_range_succ]
    exact compact_cell (2000961 / 1000000) (2001381 / 1000000) (93112667 / 40000000) (160091297 / 200000000) (408267711 / 200000000)
      (by norm_num) (by norm_num) (by norm_num) hL
      (by norm_num) (by norm_num) (by norm_num) t (by linarith) h5
  by_cases h6 : t ≤ (2001941 / 1000000)
  ·
    have hL : Real.log ((2001941 / 1000000) ^ 2 + 25 / 4) ≤ (2328035251 / 1000000000) := by
      apply Prep1121VIPiecesHigh.log_le_series ((2001941 / 1000000) ^ 2 + 25 / 4)
        (((2001941 / 1000000) ^ 2 + 25 / 4) / 8) 3 14 (by norm_num) (by norm_num) (2328035251 / 1000000000)
      norm_num [Finset.sum_range_succ]
    exact compact_cell (2001381 / 1000000) (2001941 / 1000000) (2328035251 / 1000000000) (800680869 / 1000000000) (204129289 / 100000000)
      (by norm_num) (by norm_num) (by norm_num) hL
      (by norm_num) (by norm_num) (by norm_num) t (by linarith) h6
  by_cases h7 : t ≤ (31292 / 15625)
  ·
    have hL : Real.log ((31292 / 15625) ^ 2 + 25 / 4) ≤ (2328326837 / 1000000000) := by
      apply Prep1121VIPiecesHigh.log_le_series ((31292 / 15625) ^ 2 + 25 / 4)
        (((31292 / 15625) ^ 2 + 25 / 4) / 8) 3 14 (by norm_num) (by norm_num) (2328326837 / 1000000000)
      norm_num [Finset.sum_range_succ]
    exact compact_cell (2001941 / 1000000) (31292 / 15625) (2328326837 / 1000000000) (200245031 / 250000000) (16329857 / 8000000)
      (by norm_num) (by norm_num) (by norm_num) hL
      (by norm_num) (by norm_num) (by norm_num) t (by linarith) h7
  by_cases h8 : t ≤ (500921 / 250000)
  ·
    have hL : Real.log ((500921 / 250000) ^ 2 + 25 / 4) ≤ (465743131 / 200000000) := by
      apply Prep1121VIPiecesHigh.log_le_series ((500921 / 250000) ^ 2 + 25 / 4)
        (((500921 / 250000) ^ 2 + 25 / 4) / 8) 3 14 (by norm_num) (by norm_num) (465743131 / 200000000)
      norm_num [Finset.sum_range_succ]
    exact compact_cell (31292 / 15625) (500921 / 250000) (465743131 / 200000000) (801379031 / 1000000000) (81646039 / 40000000)
      (by norm_num) (by norm_num) (by norm_num) hL
      (by norm_num) (by norm_num) (by norm_num) t (by linarith) h8
  by_cases h9 : t ≤ (501253 / 250000)
  ·
    have hL : Real.log ((501253 / 250000) ^ 2 + 25 / 4) ≤ (465846829 / 200000000) := by
      apply Prep1121VIPiecesHigh.log_le_series ((501253 / 250000) ^ 2 + 25 / 4)
        (((501253 / 250000) ^ 2 + 25 / 4) / 8) 3 14 (by norm_num) (by norm_num) (465846829 / 200000000)
      norm_num [Finset.sum_range_succ]
    exact compact_cell (500921 / 250000) (501253 / 250000) (465846829 / 200000000) (801910727 / 1000000000) (408208569 / 200000000)
      (by norm_num) (by norm_num) (by norm_num) hL
      (by norm_num) (by norm_num) (by norm_num) t (by linarith) h9
  by_cases h10 : t ≤ (1003391 / 500000)
  ·
    have hL : Real.log ((1003391 / 500000) ^ 2 + 25 / 4) ≤ (58248133 / 25000000) := by
      apply Prep1121VIPiecesHigh.log_le_series ((1003391 / 500000) ^ 2 + 25 / 4)
        (((1003391 / 500000) ^ 2 + 25 / 4) / 8) 3 14 (by norm_num) (by norm_num) (58248133 / 25000000)
      norm_num [Finset.sum_range_succ]
    exact compact_cell (501253 / 250000) (1003391 / 500000) (58248133 / 25000000) (802619071 / 1000000000) (2040898599 / 1000000000)
      (by norm_num) (by norm_num) (by norm_num) hL
      (by norm_num) (by norm_num) (by norm_num) t (by linarith) h10
  by_cases h11 : t ≤ (1004571 / 500000)
  ·
    have hL : Real.log ((1004571 / 500000) ^ 2 + 25 / 4) ≤ (2330847093 / 1000000000) := by
      apply Prep1121VIPiecesHigh.log_le_series ((1004571 / 500000) ^ 2 + 25 / 4)
        (((1004571 / 500000) ^ 2 + 25 / 4) / 8) 3 14 (by norm_num) (by norm_num) (2330847093 / 1000000000)
      norm_num [Finset.sum_range_succ]
    exact compact_cell (1003391 / 500000) (1004571 / 500000) (2330847093 / 1000000000) (160712593 / 200000000) (1020353413 / 500000000)
      (by norm_num) (by norm_num) (by norm_num) hL
      (by norm_num) (by norm_num) (by norm_num) t (by linarith) h11
  by_cases h12 : t ≤ (2012289 / 1000000)
  ·
    have hL : Real.log ((2012289 / 1000000) ^ 2 + 25 / 4) ≤ (466415323 / 200000000) := by
      apply Prep1121VIPiecesHigh.log_le_series ((2012289 / 1000000) ^ 2 + 25 / 4)
        (((2012289 / 1000000) ^ 2 + 25 / 4) / 8) 3 14 (by norm_num) (by norm_num) (466415323 / 200000000)
      norm_num [Finset.sum_range_succ]
    exact compact_cell (1004571 / 500000) (2012289 / 1000000) (466415323 / 200000000) (804820619 / 1000000000) (63764113 / 31250000)
      (by norm_num) (by norm_num) (by norm_num) hL
      (by norm_num) (by norm_num) (by norm_num) t (by linarith) h12
  by_cases h13 : t ≤ (403297 / 200000)
  ·
    have hL : Real.log ((403297 / 200000) ^ 2 + 25 / 4) ≤ (291714577 / 125000000) := by
      apply Prep1121VIPiecesHigh.log_le_series ((403297 / 200000) ^ 2 + 25 / 4)
        (((403297 / 200000) ^ 2 + 25 / 4) / 8) 3 14 (by norm_num) (by norm_num) (291714577 / 125000000)
      norm_num [Finset.sum_range_succ]
    exact compact_cell (2012289 / 1000000) (403297 / 200000) (291714577 / 125000000) (806495707 / 1000000000) (1020055929 / 500000000)
      (by norm_num) (by norm_num) (by norm_num) hL
      (by norm_num) (by norm_num) (by norm_num) t (by linarith) h13
  by_cases h14 : t ≤ (6319 / 3125)
  ·
    have hL : Real.log ((6319 / 3125) ^ 2 + 25 / 4) ≤ (1167952269 / 500000000) := by
      apply Prep1121VIPiecesHigh.log_le_series ((6319 / 3125) ^ 2 + 25 / 4)
        (((6319 / 3125) ^ 2 + 25 / 4) / 8) 3 14 (by norm_num) (by norm_num) (1167952269 / 500000000)
      norm_num [Finset.sum_range_succ]
    exact compact_cell (403297 / 200000) (6319 / 3125) (1167952269 / 500000000) (20218153 / 25000000) (1019830081 / 500000000)
      (by norm_num) (by norm_num) (by norm_num) hL
      (by norm_num) (by norm_num) (by norm_num) t (by linarith) h14
  by_cases h15 : t ≤ (101477 / 50000)
  ·
    have hL : Real.log ((101477 / 50000) ^ 2 + 25 / 4) ≤ (584705933 / 250000000) := by
      apply Prep1121VIPiecesHigh.log_le_series ((101477 / 50000) ^ 2 + 25 / 4)
        (((101477 / 50000) ^ 2 + 25 / 4) / 8) 3 14 (by norm_num) (by norm_num) (584705933 / 250000000)
      norm_num [Finset.sum_range_succ]
    exact compact_cell (6319 / 3125) (101477 / 50000) (584705933 / 250000000) (405847187 / 500000000) (509764971 / 250000000)
      (by norm_num) (by norm_num) (by norm_num) hL
      (by norm_num) (by norm_num) (by norm_num) t (by linarith) h15
  by_cases h16 : t ≤ (1019743 / 500000)
  ·
    have hL : Real.log ((1019743 / 500000) ^ 2 + 25 / 4) ≤ (1171359577 / 500000000) := by
      apply Prep1121VIPiecesHigh.log_le_series ((1019743 / 500000) ^ 2 + 25 / 4)
        (((1019743 / 500000) ^ 2 + 25 / 4) / 8) 3 14 (by norm_num) (by norm_num) (1171359577 / 500000000)
      norm_num [Finset.sum_range_succ]
    exact compact_cell (101477 / 50000) (1019743 / 500000) (1171359577 / 500000000) (101955223 / 125000000) (20382631 / 10000000)
      (by norm_num) (by norm_num) (by norm_num) hL
      (by norm_num) (by norm_num) (by norm_num) t (by linarith) h16
  by_cases h17 : t ≤ (513187 / 250000)
  ·
    have hL : Real.log ((513187 / 250000) ^ 2 + 25 / 4) ≤ (18343119 / 7812500) := by
      apply Prep1121VIPiecesHigh.log_le_series ((513187 / 250000) ^ 2 + 25 / 4)
        (((513187 / 250000) ^ 2 + 25 / 4) / 8) 3 14 (by norm_num) (by norm_num) (18343119 / 7812500)
      norm_num [Finset.sum_range_succ]
    exact compact_cell (1019743 / 500000) (513187 / 250000) (18343119 / 7812500) (32835501 / 40000000) (1018603939 / 500000000)
      (by norm_num) (by norm_num) (by norm_num) hL
      (by norm_num) (by norm_num) (by norm_num) t (by linarith) h17
  by_cases h18 : t ≤ (207043 / 100000)
  ·
    have hL : Real.log ((207043 / 100000) ^ 2 + 25 / 4) ≤ (2354862541 / 1000000000) := by
      apply Prep1121VIPiecesHigh.log_le_series ((207043 / 100000) ^ 2 + 25 / 4)
        (((207043 / 100000) ^ 2 + 25 / 4) / 8) 3 14 (by norm_num) (by norm_num) (2354862541 / 1000000000)
      norm_num [Finset.sum_range_succ]
    exact compact_cell (513187 / 250000) (207043 / 100000) (2354862541 / 1000000000) (827850129 / 1000000000) (2035811971 / 1000000000)
      (by norm_num) (by norm_num) (by norm_num) hL
      (by norm_num) (by norm_num) (by norm_num) t (by linarith) h18
  by_cases h19 : t ≤ (1047003 / 500000)
  ·
    have hL : Real.log ((1047003 / 500000) ^ 2 + 25 / 4) ≤ (2364137393 / 1000000000) := by
      apply Prep1121VIPiecesHigh.log_le_series ((1047003 / 500000) ^ 2 + 25 / 4)
        (((1047003 / 500000) ^ 2 + 25 / 4) / 8) 3 14 (by norm_num) (by norm_num) (2364137393 / 1000000000)
      norm_num [Finset.sum_range_succ]
    exact compact_cell (207043 / 100000) (1047003 / 500000) (2364137393 / 1000000000) (209269473 / 250000000) (2033971191 / 1000000000)
      (by norm_num) (by norm_num) (by norm_num) hL
      (by norm_num) (by norm_num) (by norm_num) t (by linarith) h19
  by_cases h20 : t ≤ (2125441 / 1000000)
  ·
    have hL : Real.log ((2125441 / 1000000) ^ 2 + 25 / 4) ≤ (2376532289 / 1000000000) := by
      apply Prep1121VIPiecesHigh.log_le_series ((2125441 / 1000000) ^ 2 + 25 / 4)
        (((2125441 / 1000000) ^ 2 + 25 / 4) / 8) 3 14 (by norm_num) (by norm_num) (2376532289 / 1000000000)
      norm_num [Finset.sum_range_succ]
    exact compact_cell (1047003 / 500000) (2125441 / 1000000) (2376532289 / 1000000000) (212320797 / 250000000) (2031551529 / 1000000000)
      (by norm_num) (by norm_num) (by norm_num) hL
      (by norm_num) (by norm_num) (by norm_num) t (by linarith) h20
  by_cases h21 : t ≤ (1083677 / 500000)
  ·
    have hL : Real.log ((1083677 / 500000) ^ 2 + 25 / 4) ≤ (598276031 / 250000000) := by
      apply Prep1121VIPiecesHigh.log_le_series ((1083677 / 500000) ^ 2 + 25 / 4)
        (((1083677 / 500000) ^ 2 + 25 / 4) / 8) 3 14 (by norm_num) (by norm_num) (598276031 / 250000000)
      norm_num [Finset.sum_range_succ]
    exact compact_cell (2125441 / 1000000) (1083677 / 500000) (598276031 / 250000000) (865382997 / 1000000000) (2028384087 / 1000000000)
      (by norm_num) (by norm_num) (by norm_num) hL
      (by norm_num) (by norm_num) (by norm_num) t (by linarith) h21
  by_cases h22 : t ≤ (1111619 / 500000)
  ·
    have hL : Real.log ((1111619 / 500000) ^ 2 + 25 / 4) ≤ (2415269581 / 1000000000) := by
      apply Prep1121VIPiecesHigh.log_le_series ((1111619 / 500000) ^ 2 + 25 / 4)
        (((1111619 / 500000) ^ 2 + 25 / 4) / 8) 3 14 (by norm_num) (by norm_num) (2415269581 / 1000000000)
      norm_num [Finset.sum_range_succ]
    exact compact_cell (1083677 / 500000) (1111619 / 500000) (2415269581 / 1000000000) (886543943 / 1000000000) (506065079 / 250000000)
      (by norm_num) (by norm_num) (by norm_num) hL
      (by norm_num) (by norm_num) (by norm_num) t (by linarith) h22
  by_cases h23 : t ≤ (9191 / 4000)
  ·
    have hL : Real.log ((9191 / 4000) ^ 2 + 25 / 4) ≤ (488984489 / 200000000) := by
      apply Prep1121VIPiecesHigh.log_le_series ((9191 / 4000) ^ 2 + 25 / 4)
        (((9191 / 4000) ^ 2 + 25 / 4) / 8) 3 14 (by norm_num) (by norm_num) (488984489 / 200000000)
      norm_num [Finset.sum_range_succ]
    exact compact_cell (1111619 / 500000) (9191 / 4000) (488984489 / 200000000) (457112269 / 500000000) (2018926287 / 1000000000)
      (by norm_num) (by norm_num) (by norm_num) hL
      (by norm_num) (by norm_num) (by norm_num) t (by linarith) h23
  by_cases h24 : t ≤ (23971 / 10000)
  ·
    have hL : Real.log ((23971 / 10000) ^ 2 + 25 / 4) ≤ (2484580729 / 1000000000) := by
      apply Prep1121VIPiecesHigh.log_le_series ((23971 / 10000) ^ 2 + 25 / 4)
        (((23971 / 10000) ^ 2 + 25 / 4) / 8) 3 14 (by norm_num) (by norm_num) (2484580729 / 1000000000)
      norm_num [Finset.sum_range_succ]
    exact compact_cell (9191 / 4000) (23971 / 10000) (2484580729 / 1000000000) (237551551 / 250000000) (251510069 / 125000000)
      (by norm_num) (by norm_num) (by norm_num) hL
      (by norm_num) (by norm_num) (by norm_num) t (by linarith) h24
  by_cases h25 : t ≤ (1264783 / 500000)
  ·
    have hL : Real.log ((1264783 / 500000) ^ 2 + 25 / 4) ≤ (1268777609 / 500000000) := by
      apply Prep1121VIPiecesHigh.log_le_series ((1264783 / 500000) ^ 2 + 25 / 4)
        (((1264783 / 500000) ^ 2 + 25 / 4) / 8) 3 14 (by norm_num) (by norm_num) (1268777609 / 500000000)
      norm_num [Finset.sum_range_succ]
    exact compact_cell (23971 / 10000) (1264783 / 500000) (1268777609 / 500000000) (39863773 / 40000000) (200337241 / 100000000)
      (by norm_num) (by norm_num) (by norm_num) hL
      (by norm_num) (by norm_num) (by norm_num) t (by linarith) h25
  by_cases h26 : t ≤ (676547 / 250000)
  ·
    have hL : Real.log ((676547 / 250000) ^ 2 + 25 / 4) ≤ (2608118463 / 1000000000) := by
      apply Prep1121VIPiecesHigh.log_le_series ((676547 / 250000) ^ 2 + 25 / 4)
        (((676547 / 250000) ^ 2 + 25 / 4) / 8) 3 14 (by norm_num) (by norm_num) (2608118463 / 1000000000)
      norm_num [Finset.sum_range_succ]
    exact compact_cell (1264783 / 500000) (676547 / 250000) (2608118463 / 1000000000) (42230799 / 40000000) (996222603 / 500000000)
      (by norm_num) (by norm_num) (by norm_num) hL
      (by norm_num) (by norm_num) (by norm_num) t (by linarith) h26
  by_cases h27 : t ≤ (735421 / 250000)
  ·
    have hL : Real.log ((735421 / 250000) ^ 2 + 25 / 4) ≤ (168850833 / 62500000) := by
      apply Prep1121VIPiecesHigh.log_le_series ((735421 / 250000) ^ 2 + 25 / 4)
        (((735421 / 250000) ^ 2 + 25 / 4) / 8) 3 14 (by norm_num) (by norm_num) (168850833 / 62500000)
      norm_num [Finset.sum_range_succ]
    exact compact_cell (676547 / 250000) (735421 / 250000) (168850833 / 62500000) (565132541 / 500000000) (1979084893 / 1000000000)
      (by norm_num) (by norm_num) (by norm_num) hL
      (by norm_num) (by norm_num) (by norm_num) t (by linarith) h27
  have hL : Real.log (3 ^ 2 + 25 / 4) ≤ (68115127 / 25000000) := by
    apply Prep1121VIPiecesHigh.log_le_series (3 ^ 2 + 25 / 4)
      ((3 ^ 2 + 25 / 4) / 8) 3 14 (by norm_num) (by norm_num) (68115127 / 25000000)
    norm_num [Finset.sum_range_succ]
  exact compact_cell (735421 / 250000) 3 (68115127 / 25000000) (17937303 / 15625000) (119588611 / 62500000)
    (by norm_num) (by norm_num) (by norm_num) hL
    (by norm_num) (by norm_num) (by norm_num) t (by linarith) ht3

end LeanLab.HelfgottMajor.DigammaCompact684
