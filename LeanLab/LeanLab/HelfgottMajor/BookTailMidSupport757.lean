import LeanLab.HelfgottMajor.BookTailRates757
import LeanLab.HelfgottMajor.BookT143All

/-!
Rational interval enclosures for the scalar comparison behind Helfgott Major arcs page 41
Lemma 4.5 and book Part IV pages 437 to 439. The numerical rows are checked by Lean.
AI wrote the Lean code. Binary Goldbach is open.
-/

namespace LeanLab.HelfgottMajor.BookTail757
open Real S16LargeSide S16LargeNumeric

/-- The normalized left side is bounded by fixed lower rates and a fixed upper prefactor. -/
theorem book_tail_scalar_left_bound (q : ℕ) [NeZero q] (δ T B t₀ L₀ w₀ f₀ m n U : ℝ)
    (hδ : δ ≠ 0) (hT : max (4 * π ^ 2 * |δ|) 100 ≤ T)
    (ht : 0 < t₀) (htT : t₀ ≤ T) (hL₀ : 0 < L₀)
    (hL : L₀ ≤ log ((q : ℝ) * T / (2 * π)))
    (hw : w₀ ≤ arccos (1 / BookE.ups (T / (π * δ) ^ 2)) / 2)
    (hr₀ : 0 < w₀ - 1 / (2 * t₀) - 1 / (t₀ * L₀))
    (hf : (1 + 5.6 / T) * (√(2 * π) * min 1 (√T / (2 * π * |δ|))) ≤ f₀)
    (hm : 0 ≤ m) (hn : 0 ≤ n)
    (hB : 2 * B ≤ m * log ((q : ℝ) * T / (2 * π)) + n)
    (hU : f₀ * (1 / (w₀ - 1 / (2 * t₀) - 1 / (t₀ * L₀)) +
      π / (2 * t₀ * (w₀ - 1 / (2 * t₀)) * L₀) +
      2 * π * (m + n / L₀)) ≤ U) :
    bookEnv δ T * (log ((q : ℝ) * T / (2 * π)) / (2 * π * rateMain q δ T) +
        1 / (4 * T * rateInv δ T)) + 2 * bookEnv δ T * B ≤
      U * (log ((q : ℝ) * T / (2 * π)) / (2 * π) *
        exp (-BookE.E (T / (π * δ) ^ 2) * T)) := by
  let L := log ((q : ℝ) * T / (2 * π))
  let E := BookE.E (T / (π * δ) ^ 2)
  let F := (1 + 5.6 / T) * (√(2 * π) * min 1 (√T / (2 * π * |δ|)))
  let K := L / (2 * π) * exp (-E * T)
  have hT0 := ht.trans_le htT
  have hL0 : 0 < L := hL₀.trans_le hL
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hF : 0 ≤ F := by dsimp [F]; positivity
  have hf₀ := hF.trans hf
  let v₀ := w₀ - 1 / (2 * t₀)
  let u₀ := v₀ - 1 / (t₀ * L₀)
  have hv₀ : 0 < v₀ := hr₀.trans_le (sub_le_self _ (by positivity))
  have hv : v₀ ≤ rateInv δ T := by
    have ha : 1 / (2 * T) ≤ 1 / (2 * t₀) :=
      one_div_le_one_div_of_le (by positivity) (mul_le_mul_of_nonneg_left htT (by norm_num))
    unfold rateInv
    change w₀ - 1 / (2 * t₀) ≤ _
    have hb : 0 ≤ 1 / (2 * t₀) := by positivity
    split_ifs <;> linarith
  have hTL := mul_le_mul htT hL hL₀.le hT0.le
  have hu : u₀ ≤ rateMain q δ T := by
    have ha : 1 / (T * L) ≤ 1 / (t₀ * L₀) := one_div_le_one_div_of_le (by positivity) hTL
    change v₀ - 1 / (t₀ * L₀) ≤ rateInv δ T - 1 / (T * L)
    exact sub_le_sub hv ha
  obtain ⟨hR, hV⟩ := book_tail_rates_pos q δ T hδ hT
  have hA := one_div_le_one_div_of_le hr₀ hu
  have hden : 2 * t₀ * v₀ * L₀ ≤ 2 * T * rateInv δ T * L :=
    mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left htT (by norm_num)) hv hv₀.le
      (by positivity)) hL hL₀.le (by positivity)
  have hI := div_le_div_of_nonneg_left pi_pos.le (show 0 < 2 * t₀ * v₀ * L₀ by positivity) hden
  have hB' : 2 * B / L ≤ m + n / L₀ := by
    calc
      _ ≤ (m * L + n) / L := div_le_div_of_nonneg_right hB hL0.le
      _ = m + n / L := by field_simp [hL0.ne']
      _ ≤ _ := add_le_add_right (div_le_div_of_nonneg_left hn hL₀ hL) m
  have hB'' : 4 * π * B / L ≤ 2 * π * (m + n / L₀) := by
    convert mul_le_mul_of_nonneg_left hB' (show 0 ≤ 2 * π by positivity) using 1
    ring
  have hcoeff : 1 / rateMain q δ T + π / (2 * T * rateInv δ T * L) + 4 * π * B / L ≤
      1 / u₀ + π / (2 * t₀ * v₀ * L₀) + 2 * π * (m + n / L₀) :=
    add_le_add (add_le_add hA hI) hB''
  have hconst : 0 ≤ 1 / u₀ + π / (2 * t₀ * v₀ * L₀) + 2 * π * (m + n / L₀) := by
    have hu₀ : 0 < u₀ := hr₀
    positivity
  have henv : bookEnv δ T = F * exp (-E * T) := rfl
  calc
    _ = (F * (1 / rateMain q δ T + π / (2 * T * rateInv δ T * L) + 4 * π * B / L)) * K := by
      rw [henv]
      dsimp only [K]
      change F * exp (-E * T) * (L / (2 * π * rateMain q δ T) +
        1 / (4 * T * rateInv δ T)) + 2 * (F * exp (-E * T)) * B = _
      field_simp [hR.ne', hV.ne', hL0.ne', hT0.ne', pi_ne_zero]
      ring
    _ ≤ (F * (1 / u₀ + π / (2 * t₀ * v₀ * L₀) + 2 * π * (m + n / L₀))) * K :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcoeff hF) hK
    _ ≤ (f₀ * (1 / u₀ + π / (2 * t₀ * v₀ * L₀) + 2 * π * (m + n / L₀))) * K :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hf hconst) hK
    _ ≤ U * K := mul_le_mul_of_nonneg_right hU hK

/-- The two exponential terms admit a common affine lower bound from any anchor height. -/
theorem two_tail_exp_ge_tangent {A D a b C G H T : ℝ}
    (hC : 0 ≤ C) (hG : 0 ≤ G) (hA : C ≤ A * exp (a * H)) (hD : G ≤ D * exp (b * H)) :
    C + G + (C * a + G * b) * (T - H) ≤ A * exp (a * T) + D * exp (b * T) := by
  have hfirst := mul_le_mul_of_nonneg_left (add_one_le_exp (a * (T - H))) hC
  have hsecond := mul_le_mul_of_nonneg_left (add_one_le_exp (b * (T - H))) hG
  have ha' := mul_le_mul_of_nonneg_right hA (exp_pos (a * (T - H))).le
  have hb' := mul_le_mul_of_nonneg_right hD (exp_pos (b * (T - H))).le
  rw [mul_assoc, ← exp_add, show a * H + a * (T - H) = a * T by ring] at ha'
  rw [mul_assoc, ← exp_add, show b * H + b * (T - H) = b * T by ring] at hb'
  calc
    _ = C * (a * (T - H) + 1) + G * (b * (T - H) + 1) := by ring
    _ ≤ _ := add_le_add (hfirst.trans ha') (hsecond.trans hb')

/-- An interval certificate for both normalized terms gives the original scalar inequality. -/
theorem book_tail_scalar_cell (q : ℕ) [NeZero q] (δ T B : ℝ)
    {rl rh t₀ L₀ w₀ f₀ m n U a b d : ℝ}
    (hδ : δ ≠ 0) (hT : max (4 * π ^ 2 * |δ|) 100 ≤ T)
    (hrl : 0 < rl) (hl : rl ≤ T / (π * δ) ^ 2) (hh : T / (π * δ) ^ 2 ≤ rh)
    (ht : 0 < t₀) (htT : t₀ ≤ T) (hL₀ : 0 < L₀)
    (hL : L₀ ≤ log ((q : ℝ) * T / (2 * π)))
    (hw : w₀ ≤ arccos (1 / BookE.ups (T / (π * δ) ^ 2)) / 2)
    (hr₀ : 0 < w₀ - 1 / (2 * t₀) - 1 / (t₀ * L₀))
    (hf : √(2 * π) * √rh / 2 ≤ f₀)
    (hm : 0 ≤ m) (hn : 0 ≤ n)
    (hB : 2 * B ≤ m * log ((q : ℝ) * T / (2 * π)) + n)
    (hU : ((1 + 5.6 / t₀) * f₀) *
      (1 / (w₀ - 1 / (2 * t₀) - 1 / (t₀ * L₀)) +
        π / (2 * t₀ * (w₀ - 1 / (2 * t₀)) * L₀) +
        2 * π * (m + n / L₀)) ≤ U)
    (ha : a ≤ BookE.E (T / (π * δ) ^ 2) - 0.1598)
    (hb : b ≤ BookE.E (T / (π * δ) ^ 2) - 0.1065 * (T / (π * δ) ^ 2))
    (hd₀ : 0 ≤ d)
    (hd : d ≤ 4.226 / (0.213 * rh) * (1 - 1 / (0.213 * (rl * t₀))))
    (hbound : U ≤ ((4.226 - 1 / 10 ^ 6) / 0.1598) * exp (a * T) + d * exp (b * T)) :
    let L := log ((q : ℝ) * T / (2 * π))
    let c := 0.1065 / (π * δ) ^ 2
    bookEnv δ T * (L / (2 * π * rateMain q δ T) + 1 / (4 * T * rateInv δ T)) +
      2 * bookEnv δ T * B ≤
      (4.226 - 1 / 10 ^ 6) * (exp (-0.1598 * T) * L / (2 * π * 0.1598)) +
        4.226 * (exp (-c * T ^ 2) * (L / (2 * π)) *
          ((1 - 1 / (2 * c * T ^ 2)) / (2 * c * T))) := by
  dsimp only
  let p := (π * δ) ^ 2
  let r := T / p
  let L := log ((q : ℝ) * T / (2 * π))
  let E := BookE.E r
  let K := L / (2 * π) * exp (-E * T)
  let A : ℝ := (4.226 - 1 / 10 ^ 6) / 0.1598
  let D := 4.226 / (0.213 * r) * (1 - 1 / (0.213 * (r * T)))
  have hT0 := ht.trans_le htT
  have hL0 : 0 < L := hL₀.trans_le hL
  have hr := hrl.trans_le hl
  have hrh := hr.trans_le hh
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hratio : √T / (2 * π * |δ|) = √r / 2 := by
    have he : √r = √T / (π * |δ|) := by
      dsimp [r, p]
      rw [sqrt_div hT0.le, sqrt_sq_eq_abs, abs_mul, abs_of_pos pi_pos]
    rw [he]
    ring
  have hs : √(2 * π) * min 1 (√T / (2 * π * |δ|)) ≤ f₀ := by
    rw [hratio]
    calc
      _ ≤ √(2 * π) * (√r / 2) := mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)
      _ = √(2 * π) * √r / 2 := by ring
      _ ≤ _ := (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (sqrt_le_sqrt hh) (by positivity)) (by norm_num)).trans hf
  have hframe : (1 + 5.6 / T) * (√(2 * π) * min 1 (√T / (2 * π * |δ|))) ≤
      (1 + 5.6 / t₀) * f₀ := by
    have hf' := div_le_div_of_nonneg_left (show (0 : ℝ) ≤ 5.6 by norm_num) ht htT
    exact mul_le_mul (add_le_add_right hf' 1) hs (by positivity) (by positivity)
  have hleft := book_tail_scalar_left_bound q δ T B t₀ L₀ w₀ _ m n U
    hδ hT ht htT hL₀ hL hw hr₀ hframe hm hn hB hU
  have hd' : d ≤ D := by
    have hpred : 0 ≤ 1 - 1 / (0.213 * (rl * t₀)) :=
      nonneg_of_mul_nonneg_right (hd₀.trans hd) (show 0 < 4.226 / (0.213 * rh) by positivity)
    have hf₁ : 4.226 / (0.213 * rh) ≤ 4.226 / (0.213 * r) :=
      div_le_div_of_nonneg_left (by norm_num) (by positivity)
        (mul_le_mul_of_nonneg_left hh (by norm_num))
    have hf₂ : 1 - 1 / (0.213 * (rl * t₀)) ≤ 1 - 1 / (0.213 * (r * T)) := by
      apply sub_le_sub_left
      exact one_div_le_one_div_of_le (by positivity)
        (mul_le_mul_of_nonneg_left (mul_le_mul hl htT ht.le hr.le) (by norm_num))
    exact hd.trans (mul_le_mul hf₁ hf₂ hpred (by positivity))
  have hcoef : U ≤ A * exp ((E - 0.1598) * T) + D * exp ((E - 0.1065 * r) * T) := by
    apply hbound.trans
    exact add_le_add (mul_le_mul_of_nonneg_left (exp_le_exp.2 (mul_le_mul_of_nonneg_right ha hT0.le))
      (by norm_num [A])) (mul_le_mul hd' (exp_le_exp.2 (mul_le_mul_of_nonneg_right hb hT0.le))
      (exp_pos _).le (hd₀.trans hd'))
  have hrightExp : exp (-0.1598 * T) = exp ((E - 0.1598) * T) * exp (-E * T) := by
    rw [← exp_add]
    congr 1
    ring
  have hrightGauss : exp (-(0.1065 / p) * T ^ 2) =
      exp ((E - 0.1065 * r) * T) * exp (-E * T) := by
    rw [← exp_add]
    congr 1
    dsimp [r]
    ring
  have hright₁ : 2 * (0.1065 / p) * T = 0.213 * r := by dsimp [r]; ring
  have hright₂ : 2 * (0.1065 / p) * T ^ 2 = 0.213 * (r * T) := by dsimp [r]; ring
  calc
    _ ≤ U * K := hleft
    _ ≤ (A * exp ((E - 0.1598) * T) + D * exp ((E - 0.1065 * r) * T)) * K :=
      mul_le_mul_of_nonneg_right hcoef hK
    _ = _ := by
      change _ = (4.226 - 1 / 10 ^ 6) * (exp (-0.1598 * T) * L / (2 * π * 0.1598)) +
        4.226 * (exp (-(0.1065 / p) * T ^ 2) * (L / (2 * π)) *
          ((1 - 1 / (2 * (0.1065 / p) * T ^ 2)) / (2 * (0.1065 / p) * T)))
      rw [hrightExp, hrightGauss, hright₁, hright₂]
      dsimp only [A, D, K]
      ring

end LeanLab.HelfgottMajor.BookTail757

namespace LeanLab.HelfgottMajor.BookTail757
open Real Set

/-- Taylor bounds with a rational error and an eighth power scaling. -/
theorem exp_scaled_enclosure {x : ℝ} (hx : |x| ≤ 8)
    (hn : 0 ≤ expNear 10 (x / 8) 0 - 0.00000031) :
    (expNear 10 (x / 8) 0 - 0.00000031) ^ 8 ≤ exp x ∧
      exp x ≤ (expNear 10 (x / 8) 0 + 0.00000031) ^ 8 := by
  have hdiv : |x / 8| ≤ 1 := by
    rw [abs_div, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 8), div_le_iff₀ (by norm_num)]
    linarith
  have he := Real.exp_bound hdiv (n := 10) (by norm_num)
  have hpow : |x / 8| ^ 10 ≤ 1 := by
    simpa using pow_le_pow_left₀ (abs_nonneg _) hdiv 10
  have herr : |exp (x / 8) - expNear 10 (x / 8) 0| ≤ 0.00000031 := by
    rw [Real.expNear, mul_zero, add_zero]
    refine he.trans ?_
    norm_num
    linarith
  have hlow : expNear 10 (x / 8) 0 - 0.00000031 ≤ exp (x / 8) := by
    linarith only [(abs_le.mp herr).1]
  have hhigh : exp (x / 8) ≤ expNear 10 (x / 8) 0 + 0.00000031 := by
    linarith only [(abs_le.mp herr).2]
  have hs : exp x = exp (x / 8) ^ 8 := by rw [← exp_nat_mul]; congr 1; ring
  rw [hs]
  exact ⟨pow_le_pow_left₀ hn hlow 8, pow_le_pow_left₀ (exp_pos _).le hhigh 8⟩

/-- At a positive lower ratio, square witnesses give a lower bound for the tangent angle. -/
theorem tail_angle_ge_of_witness {r l s X w : ℝ}
    (hl : 0 < l) (hr : l ≤ r) (hs : s ^ 2 ≤ 1 + l ^ 2)
    (hX : 0 ≤ X) (hsX : X ^ 2 ≤ (s - 1) / 2) (hw : 2 * w ≤ BookT143Range.P19 X) :
    w ≤ arccos (1 / BookE.ups r) / 2 := by
  have hsu : s ≤ √(1 + l ^ 2) := le_sqrt_of_sq_le hs
  have hu := (S16EnvProof.ups_gt_one hl)
  have hrU := S16EnvProof.ups_mono hl.le hr
  have hAngle := arccos_le_arccos (one_div_le_one_div_of_le (zero_lt_one.trans hu) hrU)
  have hsq : BookE.ups l ^ 2 = (1 + √(1 + l ^ 2)) / 2 := by
    unfold BookE.ups
    exact sq_sqrt (by positivity)
  have hxr : X ≤ √(BookE.ups l ^ 2 - 1) :=
    le_sqrt_of_sq_le (by linarith only [hsu, hsX, hsq])
  have hlow := (BookT143Range.atanA_19 hX hw).trans (arctan_strictMono.monotone hxr)
  rw [← BookE.arccos_inv hu.le] at hlow
  linarith

/-- A lower bound at the lower ratio bounds the exponential slope on the entire interval. -/
theorem tail_exp_slope_ge {r l e a : ℝ} (hl : 0 < l) (hr : l ≤ r)
    (he : e ≤ BookE.E l) (ha : a ≤ e - 0.1598) : a ≤ BookE.E r - 0.1598 :=
  ha.trans (sub_le_sub_right (he.trans
    (BookT143All.E_mono (show l ∈ Ioi (0 : ℝ) from hl)
      (show r ∈ Ioi (0 : ℝ) from hl.trans_le hr) hr)) _)

/-- A lower bound at the upper ratio bounds the Gaussian slope on the interval. -/
theorem tail_gauss_slope_ge {r l u e b : ℝ} (hl : 0 < l) (hrl : l ≤ r) (hru : r ≤ u)
    (he : e ≤ BookE.E u)
    (hb : b ≤ min ((e / u - 0.1065) * l) ((e / u - 0.1065) * u)) :
    b ≤ BookE.E r - 0.1065 * r := by
  have hr : 0 < r := hl.trans_le hrl
  have hu := hr.trans_le hru
  have hEr := BookL1523.lemma_15_23 (show r ∈ Ioi (0 : ℝ) from hr)
      (show u ∈ Ioi (0 : ℝ) from hu) hru
  have hdiv := (div_le_div_of_nonneg_right he hu.le).trans hEr
  have hE := (le_div_iff₀ hr).1 hdiv
  have hb' : b ≤ (e / u - 0.1065) * r := by
    rcases le_or_gt 0 (e / u - 0.1065) with hp | hp
    · exact (hb.trans (min_le_left _ _)).trans (mul_le_mul_of_nonneg_left hrl hp)
    · exact (hb.trans (min_le_right _ _)).trans (mul_le_mul_of_nonpos_left hru hp.le)
  nlinarith only [hb', hE]

/-- The twist and cutoff imply the product bound for a ratio cell. -/
theorem tail_cell_height_ge {δ T u t₀ : ℝ} (hδ : δ ≠ 0)
    (hT : max (4 * π ^ 2 * |δ|) 100 ≤ T) (hru : T / (π * δ) ^ 2 ≤ u)
    (ht : t₀ * u ≤ 16 * (3.141592 : ℝ) ^ 2) :
    t₀ ≤ T := by
  have hT0 : 0 < T := by linarith [(le_max_right (4 * π ^ 2 * |δ|) (100 : ℝ)).trans hT]
  have hp : 0 < (π * δ) ^ 2 := by positivity
  have hu := (div_pos hT0 hp).trans_le hru
  have hscale : 16 * π ^ 2 * (π * δ) ^ 2 ≤ T ^ 2 := by
    calc
      _ = (4 * π ^ 2 * |δ|) ^ 2 := by rw [mul_pow (4 * π ^ 2) |δ|, sq_abs]; ring
      _ ≤ _ := pow_le_pow_left₀ (by positivity) ((le_max_left _ _).trans hT) 2
  have hTprod : 16 * π ^ 2 ≤ T * (T / (π * δ) ^ 2) := by
    rw [show T * (T / (π * δ) ^ 2) = T ^ 2 / (π * δ) ^ 2 by ring, le_div_iff₀ hp]
    exact hscale
  apply le_of_mul_le_mul_right _ hu
  calc
    _ ≤ 16 * (3.141592 : ℝ) ^ 2 := ht
    _ ≤ 16 * π ^ 2 := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by norm_num) (by linarith [Real.pi_gt_d20]) 2) (by norm_num)
    _ ≤ T * (T / (π * δ) ^ 2) := hTprod
    _ ≤ _ := mul_le_mul_of_nonneg_left hru hT0.le

end LeanLab.HelfgottMajor.BookTail757
namespace LeanLab.HelfgottMajor.BookTail757
open Real Set S16LargeSide S16LargeNumeric

/-- The lower tangent enclosure on a finite height interval. -/
theorem two_tail_exp_ge_on_box {A D a b C G H J T U : ℝ}
    (hC : 0 ≤ C) (hG : 0 ≤ G) (hA : C ≤ A * exp (a * H)) (hD : G ≤ D * exp (b * H))
    (hHT : H ≤ T) (hTJ : T ≤ J)
    (hU : U ≤ C + G + min 0 (C * a + G * b) * (J - H)) :
    U ≤ A * exp (a * T) + D * exp (b * T) := by
  apply hU.trans
  apply le_trans _ (two_tail_exp_ge_tangent hC hG hA hD)
  apply add_le_add_right
  calc
    _ ≤ min 0 (C * a + G * b) * (T - H) :=
      mul_le_mul_of_nonpos_left (sub_le_sub_right hTJ H) (min_le_left _ _)
    _ ≤ _ := mul_le_mul_of_nonneg_right (min_le_right _ _) (sub_nonneg.mpr hHT)

/-- The lower tangent enclosure above the second cutoff. -/
theorem two_tail_exp_ge_on_tail {A D a b C G H J T U : ℝ}
    (hC : 0 ≤ C) (hG : 0 ≤ G) (hA : C ≤ A * exp (a * H)) (hD : G ≤ D * exp (b * H))
    (hJT : J ≤ T) (hslope : 0 ≤ C * a + G * b)
    (hU : U ≤ C + G + (C * a + G * b) * (J - H)) :
    U ≤ A * exp (a * T) + D * exp (b * T) := by
  apply hU.trans
  apply le_trans _ (two_tail_exp_ge_tangent hC hG hA hD)
  exact add_le_add_right (mul_le_mul_of_nonneg_left (sub_le_sub_right hJT H) hslope) _

/-- An exponential enclosure at a cutoff bounds the logarithmic density above it. -/
theorem tail_log_ge {q : ℕ} [NeZero q] {J T L : ℝ}
    (hJ : 0 < J) (hT : J ≤ T) (hL : exp L ≤ (q : ℝ) * J / (2 * 3.141593)) :
    L ≤ log ((q : ℝ) * T / (2 * π)) := by
  have hT0 := hJ.trans_le hT
  have hq : 0 < (q : ℝ) := by exact_mod_cast NeZero.pos q
  apply (le_log_iff_exp_le (by positivity)).2
  calc
    _ ≤ (q : ℝ) * J / (2 * 3.141593) := hL
    _ ≤ (q : ℝ) * T / (2 * 3.141593) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hT hq.le) (by norm_num)
    _ ≤ _ := div_le_div_of_nonneg_left (by positivity) (by positivity)
      (mul_le_mul_of_nonneg_left pi_lt_d6.le (by norm_num))

/-- Square bounds give a rational upper coefficient for the envelope. -/
theorem tail_sqrt_frame_le {r f : ℝ} (hr : 0 ≤ r) (hf : 0 ≤ f)
    (hsq : (3.141593 : ℝ) * r / 2 ≤ f ^ 2) :
    √(2 * π) * √r / 2 ≤ f := by
  apply (sq_le_sq₀ (by positivity) hf).1
  rw [div_pow, mul_pow, sq_sqrt (by positivity), sq_sqrt hr]
  nlinarith only [hsq, mul_le_mul_of_nonneg_right pi_lt_d6.le hr]

/-- A rational upper estimate for the normalized left side coefficients. -/
theorem tail_upper_coeff {J L w f m n U : ℝ}
    (hJ : 0 < J) (hL : 0 < L) (hf : 0 ≤ f) (hm : 0 ≤ m) (hn : 0 ≤ n)
    (hw : 0 < w - 1 / (2 * J) - 1 / (J * L))
    (hU : ((1 + 5.6 / J) * f) *
      (1 / (w - 1 / (2 * J) - 1 / (J * L)) +
        3.141593 / (2 * J * (w - 1 / (2 * J)) * L) +
        (2 * 3.141593) * (m + n / L)) ≤ U) :
    ((1 + 5.6 / J) * f) *
      (1 / (w - 1 / (2 * J) - 1 / (J * L)) +
        π / (2 * J * (w - 1 / (2 * J)) * L) +
        2 * π * (m + n / L)) ≤ U := by
  have hv : 0 < w - 1 / (2 * J) := hw.trans_le (sub_le_self _ (by positivity))
  apply le_trans _ hU
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply add_le_add
  · exact add_le_add_right (div_le_div_of_nonneg_right pi_lt_d6.le (by positivity)) _
  · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left pi_lt_d6.le (by norm_num)) (by positivity)

end LeanLab.HelfgottMajor.BookTail757
namespace LeanLab.HelfgottMajor.BookTail757
open Real Set S16LargeSide S16LargeNumeric

/-- Two rational height certificates give the corrected comparison on a full ratio interval.
The default proof arguments discharge the displayed conditions with exact arithmetic. -/
theorem book_tail_scalar_mid_from_certificate (q : ℕ) [NeZero q] (δ T B : ℝ)
    (rl rh t₀ t₁ m n f a b : ℝ)
    (sLL xL AL eL eH : ℝ)
    (L₀ U₀ d₀ C₀ G₀ L₁ U₁ d₁ H₁ C₁ G₁ : ℝ)
    (hδ : δ ≠ 0) (hT : max (4 * π ^ 2 * |δ|) 100 ≤ T)
    (hl : rl ≤ T / (π * δ) ^ 2) (hh : T / (π * δ) ^ 2 ≤ rh)
    (hB : 2 * B ≤ m * log ((q : ℝ) * T / (2 * π)) + n)
    (hEL : eL ≤ BookE.E rl) (hEH : eH ≤ BookE.E rh)
    (hRl : 0 < rl := by norm_num)
    (hFloor : t₀ ≤ 100 ∨ t₀ * rh ≤ 16 * (3.141592 : ℝ) ^ 2 := by norm_num)
    (hAngle : sLL ^ 2 ≤ 1 + rl ^ 2 ∧ 0 ≤ xL ∧ xL ^ 2 ≤ (sLL - 1) / 2 ∧
        2 * (AL / 2) ≤ BookT143Range.P19 xL := by norm_num [BookT143Range.P19])
    (hsA : a ≤ eL - 0.1598 := by norm_num)
    (hsB : b ≤ min ((eH / rh - 0.1065) * rl) ((eH / rh - 0.1065) * rh) := by norm_num [min_def])
    (hFrame : √(2 * π) * √rh / 2 ≤ f := by
      exact tail_sqrt_frame_le (by norm_num) (by norm_num) (by norm_num))
    (hM : 0 ≤ m := by norm_num) (hN : 0 ≤ n := by norm_num)
    (ht0 : 0 < t₀ := by norm_num) (ht1 : 0 < t₁ := by norm_num)
    (hl0 : 0 < L₀ := by norm_num) (hl1 : 0 < L₁ := by norm_num)
    (hLog0 : exp L₀ ≤ (q : ℝ) * t₀ / (2 * 3.141593) := by
      refine le_trans (exp_scaled_enclosure (by norm_num)
        (by norm_num [Real.expNear, Finset.sum_range_succ])).2 ?_
      norm_num [Real.expNear, Finset.sum_range_succ])
    (hLog1 : exp L₁ ≤ (q : ℝ) * t₁ / (2 * 3.141593) := by
      refine le_trans (exp_scaled_enclosure (by norm_num)
        (by norm_num [Real.expNear, Finset.sum_range_succ])).2 ?_
      norm_num [Real.expNear, Finset.sum_range_succ])
    (hR0 : 0 < AL / 2 - 1 / (2 * t₀) - 1 / (t₀ * L₀) := by norm_num)
    (hR1 : 0 < AL / 2 - 1 / (2 * t₁) - 1 / (t₁ * L₁) := by norm_num)
    (hU0 : ((1 + 5.6 / t₀) * f) *
      (1 / (AL / 2 - 1 / (2 * t₀) - 1 / (t₀ * L₀)) +
        π / (2 * t₀ * (AL / 2 - 1 / (2 * t₀)) * L₀) +
        2 * π * (m + n / L₀)) ≤ U₀ := by
      exact tail_upper_coeff (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    (hU1 : ((1 + 5.6 / t₁) * f) *
      (1 / (AL / 2 - 1 / (2 * t₁) - 1 / (t₁ * L₁)) +
        π / (2 * t₁ * (AL / 2 - 1 / (2 * t₁)) * L₁) +
        2 * π * (m + n / L₁)) ≤ U₁ := by
      exact tail_upper_coeff (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    (hd0 : 0 ≤ d₀ := by norm_num) (hd1 : 0 ≤ d₁ := by norm_num)
    (hD0 : d₀ ≤ 4.226 / (0.213 * rh) * (1 - 1 / (0.213 * (rl * t₀))) := by norm_num)
    (hD1 : d₁ ≤ 4.226 / (0.213 * rh) * (1 - 1 / (0.213 * (rl * t₁))) := by norm_num)
    (hc0 : 0 ≤ C₀ := by norm_num) (hg0 : 0 ≤ G₀ := by norm_num)
    (hc1 : 0 ≤ C₁ := by norm_num) (hg1 : 0 ≤ G₁ := by norm_num)
    (hA0 : C₀ ≤ ((4.226 - 1 / 10 ^ 6) / 0.1598) * exp (a * t₀) := by
      refine le_trans ?_ (mul_le_mul_of_nonneg_left (exp_scaled_enclosure (by norm_num)
        (by norm_num [Real.expNear, Finset.sum_range_succ])).1 (by norm_num))
      norm_num [Real.expNear, Finset.sum_range_succ])
    (hG0 : G₀ ≤ d₀ * exp (b * t₀) := by
      refine le_trans ?_ (mul_le_mul_of_nonneg_left (exp_scaled_enclosure (by norm_num)
        (by norm_num [Real.expNear, Finset.sum_range_succ])).1 (by norm_num))
      norm_num [Real.expNear, Finset.sum_range_succ])
    (hA1 : C₁ ≤ ((4.226 - 1 / 10 ^ 6) / 0.1598) * exp (a * H₁) := by
      refine le_trans ?_ (mul_le_mul_of_nonneg_left (exp_scaled_enclosure (by norm_num)
        (by norm_num [Real.expNear, Finset.sum_range_succ])).1 (by norm_num))
      norm_num [Real.expNear, Finset.sum_range_succ])
    (hG1 : G₁ ≤ d₁ * exp (b * H₁) := by
      refine le_trans ?_ (mul_le_mul_of_nonneg_left (exp_scaled_enclosure (by norm_num)
        (by norm_num [Real.expNear, Finset.sum_range_succ])).1 (by norm_num))
      norm_num [Real.expNear, Finset.sum_range_succ])
    (hEarly : U₀ ≤ C₀ + G₀ + min 0 (C₀ * a + G₀ * b) * (t₁ - t₀) := by norm_num [min_def])
    (hLateSlope : 0 ≤ C₁ * a + G₁ * b := by norm_num)
    (hLate : U₁ ≤ C₁ + G₁ + (C₁ * a + G₁ * b) * (t₁ - H₁) := by norm_num) :
    let L := log ((q : ℝ) * T / (2 * π))
    let c := 0.1065 / (π * δ) ^ 2
    bookEnv δ T * (L / (2 * π * rateMain q δ T) + 1 / (4 * T * rateInv δ T)) +
      2 * bookEnv δ T * B ≤
      (4.226 - 1 / 10 ^ 6) * (exp (-0.1598 * T) * L / (2 * π * 0.1598)) +
        4.226 * (exp (-c * T ^ 2) * (L / (2 * π)) *
          ((1 - 1 / (2 * c * T ^ 2)) / (2 * c * T))) := by
  obtain ⟨hsLL, hx0, hxL, hA⟩ := hAngle
  have hfloor : t₀ ≤ T := hFloor.elim
    (fun h => h.trans ((le_max_right _ _).trans hT))
    (fun h => tail_cell_height_ge hδ hT hh h)
  have hangle := tail_angle_ge_of_witness hRl hl hsLL hx0 hxL hA
  have ha := tail_exp_slope_ge hRl hl hEL hsA
  have hb := tail_gauss_slope_ge hRl hl hh hEH hsB
  by_cases hnear : T ≤ t₁
  · exact book_tail_scalar_cell q δ T B hδ hT hRl hl hh ht0 hfloor hl0
      (tail_log_ge ht0 hfloor hLog0) hangle hR0 hFrame hM hN hB hU0 ha hb hd0 hD0
      (two_tail_exp_ge_on_box hc0 hg0 hA0 hG0 hfloor hnear hEarly)
  · have hfar := (le_of_not_ge hnear)
    exact book_tail_scalar_cell q δ T B hδ hT hRl hl hh ht1 hfar hl1
      (tail_log_ge ht1 hfar hLog1) hangle hR1 hFrame hM hN hB hU1 ha hb hd1 hD1
      (two_tail_exp_ge_on_tail hc1 hg1 hA1 hG1 hfar hLateSlope hLate)

end LeanLab.HelfgottMajor.BookTail757
