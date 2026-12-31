/-
Split of the negative-frequency prefix mean-square estimate into the outer and inner
halves of its integration segment. Each leaf bounds one half of the integral over the
negative range, and the assembly adds the two bounds using the ordering of the two
endpoints of the range and additivity of the interval integral.
-/
import LeanLab.BHP1997.SPLIT_leaf_518_M1_prefix_pos
import LeanLab.BHP1997.P01OuterReflection
import LeanLab.BHP1997.Fable1129DirichletMvtWeak

namespace LeanLab.BHP1997.Fable1129M1Split
open Classical Complex DecompC165b LowerShortC165 DQLeaf518Split
open scoped BigOperators
open MeasureTheory


/-! ### Private helpers for the outer leaf -/

private lemma norm_div_half_sq_eq_b9x2f7 {m : ℕ} (hm : 1 ≤ m) (c : ℂ) :
    ‖c / (m : ℂ) ^ (1 / 2 : ℂ)‖ ^ 2 = ‖c‖ ^ 2 / (m : ℝ) := by
  have hm0n : 0 < m := by omega
  have hm0 : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm0n
  have hnorm : ‖(m : ℂ) ^ (1 / 2 : ℂ)‖ = Real.sqrt (m : ℝ) := by
    rw [Complex.norm_natCast_cpow_of_pos hm0n]
    have hre : ((1 / 2 : ℂ)).re = (1 / 2 : ℝ) := by norm_num
    rw [hre, Real.sqrt_eq_rpow]
  rw [norm_div, hnorm, div_pow, Real.sq_sqrt hm0.le]

private lemma prefix_poly_eq_mvt_b9x2f7 (S : Finset ℕ) (c : ℕ → ℂ) (t : ℝ)
    (hpos : ∀ m ∈ S, 1 ≤ m) :
    (∑ m ∈ S, c m / (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)) =
      ∑ m ∈ S, (c m / (m : ℂ) ^ (1 / 2 : ℂ)) * (m : ℂ) ^ (-((t : ℂ) * I)) := by
  refine Finset.sum_congr rfl fun m hm => ?_
  have hm1 : 1 ≤ m := hpos m hm
  have hm0n : 0 < m := by omega
  have hmc : (m : ℂ) ≠ 0 := by exact_mod_cast hm0n.ne'
  have hA0 : (m : ℂ) ^ (1 / 2 : ℂ) ≠ 0 := by
    intro h
    exact hmc ((Complex.cpow_eq_zero_iff _ _).mp h).1
  have hB0 : (m : ℂ) ^ ((t : ℂ) * I) ≠ 0 := by
    intro h
    exact hmc ((Complex.cpow_eq_zero_iff _ _).mp h).1
  rw [Complex.cpow_add (1 / 2 : ℂ) ((t : ℂ) * I) hmc,
    Complex.cpow_neg (m : ℂ) ((t : ℂ) * I)]
  field_simp [hA0, hB0]

private lemma norm_cfun_sq_le_b9x2f7 (ε x : ℝ) (q : ℕ) (m : ℕ) :
    ‖(rawLower ε x m : ℂ) * (1 : DirichletCharacter ℂ q) (m : ZMod q)‖ ^ 2 ≤
      (rawLower ε x m) ^ 2 := by
  have hchi : ‖(1 : DirichletCharacter ℂ q) (m : ZMod q)‖ ≤ 1 :=
    DirichletCharacter.norm_le_one _ _
  have h1 : ‖(rawLower ε x m : ℂ) * (1 : DirichletCharacter ℂ q) (m : ZMod q)‖ ≤
      |rawLower ε x m| := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    calc |rawLower ε x m| * ‖(1 : DirichletCharacter ℂ q) (m : ZMod q)‖
        ≤ |rawLower ε x m| * 1 := mul_le_mul_of_nonneg_left hchi (abs_nonneg _)
      _ = |rawLower ε x m| := by ring
  rw [← sq_abs (rawLower ε x m)]
  exact pow_le_pow_left₀ (norm_nonneg _) h1 2

private lemma rawLower_sq_le_b9x2f7 {Cdiv : ℝ} (_hCdiv : 0 < Cdiv)
    (hdiv : ∀ m : ℕ, 1 ≤ m → (m.divisors.card : ℝ) ≤
      Cdiv * (m : ℝ) ^ ((100 : ℝ)⁻¹))
    (ε x : ℝ) (m : ℕ) (hm : 1 ≤ m) :
    (rawLower ε x m) ^ 2 ≤ 9 * Cdiv ^ 8 * (m : ℝ) ^ (2 / 25 : ℝ) := by
  have hm0 : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hraw := abs_rawLower_le ε x m
  have htau := hdiv m hm
  have htau0 : 0 ≤ (m.divisors.card : ℝ) := by positivity
  have hsq1 : |rawLower ε x m| ^ 2 ≤ (3 * ((m.divisors.card : ℝ)) ^ 4) ^ 2 :=
    pow_le_pow_left₀ (abs_nonneg _) hraw 2
  have h1 : ((m.divisors.card : ℝ)) ^ 4 ≤
      (Cdiv * (m : ℝ) ^ ((100 : ℝ)⁻¹)) ^ 4 :=
    pow_le_pow_left₀ htau0 htau 4
  have hbig : (3 * ((m.divisors.card : ℝ)) ^ 4) ^ 2 ≤
      (3 * (Cdiv * (m : ℝ) ^ ((100 : ℝ)⁻¹)) ^ 4) ^ 2 := by
    have h' : 3 * ((m.divisors.card : ℝ)) ^ 4 ≤
        3 * (Cdiv * (m : ℝ) ^ ((100 : ℝ)⁻¹)) ^ 4 :=
      mul_le_mul_of_nonneg_left h1 (by norm_num)
    exact pow_le_pow_left₀ (by positivity) h' 2
  have hpow : ((m : ℝ) ^ ((100 : ℝ)⁻¹)) ^ 8 = (m : ℝ) ^ (2 / 25 : ℝ) := by
    rw [← Real.rpow_natCast ((m : ℝ) ^ ((100 : ℝ)⁻¹)) 8]
    rw [← Real.rpow_mul hm0.le]
    congr 1
    norm_num
  rw [← sq_abs (rawLower ε x m)]
  calc |rawLower ε x m| ^ 2
      ≤ (3 * ((m.divisors.card : ℝ)) ^ 4) ^ 2 := hsq1
    _ ≤ (3 * (Cdiv * (m : ℝ) ^ ((100 : ℝ)⁻¹)) ^ 4) ^ 2 := hbig
    _ = 9 * Cdiv ^ 8 * ((m : ℝ) ^ ((100 : ℝ)⁻¹)) ^ 8 := by ring
    _ = 9 * Cdiv ^ 8 * (m : ℝ) ^ (2 / 25 : ℝ) := by rw [hpow]

private lemma one_le_of_mem_rightInterval_b9x2f7 {ε x : ℝ}
    (hY : 1 ≤ x ^ (11 / 20 + ε)) {m : ℕ} (hm : m ∈ rightInterval ε x) : 1 ≤ m := by
  unfold rightInterval at hm
  rw [Finset.mem_Ioc] at hm
  have hfloor1 : 1 ≤ ⌊x ^ (11 / 20 + ε)⌋₊ := Nat.le_floor (by simpa using hY)
  omega

private lemma sum_rawLower_sq_div_le_b9x2f7 {ε x Cdiv : ℝ}
    (_hε : 0 < ε) (hCdiv : 0 < Cdiv)
    (hdiv : ∀ m : ℕ, 1 ≤ m → (m.divisors.card : ℝ) ≤
      Cdiv * (m : ℝ) ^ ((100 : ℝ)⁻¹))
    (hY : 1 ≤ x ^ (11 / 20 + ε)) :
    ∑ m ∈ rightInterval ε x, (rawLower ε x m) ^ 2 / (m : ℝ) ≤
      27 * Cdiv ^ 8 * (x ^ (11 / 20 + ε)) ^ (2 / 25 : ℝ) := by
  set Y : ℝ := x ^ (11 / 20 + ε) with hYdef
  have hYge1 : 1 ≤ Y := by rw [hYdef]; exact hY
  have hYpos : 0 < Y := lt_of_lt_of_le zero_lt_one hYge1
  have hfloor1 : 1 ≤ ⌊Y⌋₊ := Nat.le_floor (by simpa using hYge1)
  have hterm : ∀ m ∈ rightInterval ε x,
      (rawLower ε x m) ^ 2 / (m : ℝ) ≤ 9 * Cdiv ^ 8 * Y ^ (-(23 / 25 : ℝ)) := by
    intro m hm
    unfold rightInterval at hm
    rw [Finset.mem_Ioc] at hm
    rw [← hYdef] at hm
    have hm1 : 1 ≤ m := by omega
    have hm0 : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm1
    have hYm : Y < (m : ℝ) := by
      have hlt := Nat.lt_floor_add_one Y
      have hle : (⌊Y⌋₊ + 1 : ℕ) ≤ m := by omega
      have hle' : ((⌊Y⌋₊ : ℕ) : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast hle
      linarith
    have hsq := rawLower_sq_le_b9x2f7 hCdiv hdiv ε x m hm1
    have ht : (m : ℝ) ^ (2 / 25 : ℝ) / (m : ℝ) = (m : ℝ) ^ (-(23 / 25 : ℝ)) := by
      rw [div_eq_mul_inv, ← Real.rpow_neg_one (m : ℝ), ← Real.rpow_add hm0]
      congr 1
      norm_num
    have hleY : (m : ℝ) ^ (-(23 / 25 : ℝ)) ≤ Y ^ (-(23 / 25 : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos hYpos hYm.le (by norm_num)
    calc (rawLower ε x m) ^ 2 / (m : ℝ)
        ≤ (9 * Cdiv ^ 8 * (m : ℝ) ^ (2 / 25 : ℝ)) / (m : ℝ) :=
          div_le_div_of_nonneg_right hsq hm0.le
      _ = 9 * Cdiv ^ 8 * ((m : ℝ) ^ (2 / 25 : ℝ) / (m : ℝ)) := by ring
      _ = 9 * Cdiv ^ 8 * (m : ℝ) ^ (-(23 / 25 : ℝ)) := by rw [ht]
      _ ≤ 9 * Cdiv ^ 8 * Y ^ (-(23 / 25 : ℝ)) :=
          mul_le_mul_of_nonneg_left hleY (by positivity)
  have hcard : ((rightInterval ε x).card : ℝ) ≤ 3 * Y := by
    unfold rightInterval
    have hsub : Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊ ⊆ Finset.range (⌊2 * Y⌋₊ + 1) := by
      intro m hm
      rw [Finset.mem_Ioc] at hm
      rw [Finset.mem_range]
      omega
    have hcardnat := Finset.card_le_card hsub
    rw [Finset.card_range] at hcardnat
    have hcast : ((Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊).card : ℝ) ≤ (⌊2 * Y⌋₊ : ℝ) + 1 := by
      exact_mod_cast hcardnat
    have hfloorle : (⌊2 * Y⌋₊ : ℝ) ≤ 2 * Y := Nat.floor_le (by linarith [hYpos])
    have h3 : 2 * Y + 1 ≤ 3 * Y := by linarith [hYge1]
    linarith
  calc ∑ m ∈ rightInterval ε x, (rawLower ε x m) ^ 2 / (m : ℝ)
      ≤ ∑ m ∈ rightInterval ε x, (9 * Cdiv ^ 8 * Y ^ (-(23 / 25 : ℝ))) :=
        Finset.sum_le_sum hterm
    _ = ((rightInterval ε x).card : ℝ) * (9 * Cdiv ^ 8 * Y ^ (-(23 / 25 : ℝ))) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (3 * Y) * (9 * Cdiv ^ 8 * Y ^ (-(23 / 25 : ℝ))) :=
        mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = 27 * Cdiv ^ 8 * Y ^ (2 / 25 : ℝ) := by
        have hpow : Y * Y ^ (-(23 / 25 : ℝ)) = Y ^ (2 / 25 : ℝ) := by
          calc Y * Y ^ (-(23 / 25 : ℝ))
              = Y ^ (1 : ℝ) * Y ^ (-(23 / 25 : ℝ)) := by rw [Real.rpow_one]
            _ = Y ^ ((1 : ℝ) + -(23 / 25 : ℝ)) := by rw [Real.rpow_add hYpos]
            _ = Y ^ (2 / 25 : ℝ) := by congr 1; norm_num
        calc (3 * Y) * (9 * Cdiv ^ 8 * Y ^ (-(23 / 25 : ℝ)))
            = 27 * Cdiv ^ 8 * (Y * Y ^ (-(23 / 25 : ℝ))) := by ring
          _ = 27 * Cdiv ^ 8 * Y ^ (2 / 25 : ℝ) := by rw [hpow]
    _ = 27 * Cdiv ^ 8 * (x ^ (11 / 20 + ε)) ^ (2 / 25 : ℝ) := by rw [hYdef]

private lemma absorb_log_rpow_b9x2f7 {ε : ℝ} (hε : 0 < ε) (A : ℝ) :
    ∃ X : ℝ, 1 ≤ X ∧ ∀ x : ℝ, X ≤ x →
      Real.log x ^ A * (x ^ (11 / 20 + ε)) ^ (2 / 25 : ℝ) ≤
        (x ^ (11 / 20 + ε)) ^ (1 / 8 - 2 / 10 ^ 5 : ℝ) / 16 := by
  set c : ℝ := 11 / 20 + ε with hcdef
  have hc : 0 < c := by rw [hcdef]; linarith
  set delta : ℝ := (1 / 8 - 2 / 10 ^ 5 : ℝ) - (2 / 25 : ℝ) with hddef
  have hdelta : 0 < delta := by rw [hddef]; norm_num
  set b : ℝ := c * delta with hbdef
  have hb : 0 < b := mul_pos hc hdelta
  have htend := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero A b hb).comp
    Real.tendsto_log_atTop
  have hev := htend.eventually_lt_const (by norm_num : (0 : ℝ) < 1 / 16)
  obtain ⟨X0, hX0⟩ := Filter.eventually_atTop.mp hev
  refine ⟨max X0 1, le_max_right _ _, fun x hx => ?_⟩
  have hxX0 : X0 ≤ x := le_trans (le_max_left _ _) hx
  have hx1 : 1 ≤ x := le_trans (le_max_right _ _) hx
  have hx0 : 0 < x := by linarith
  have hlt : Real.log x ^ A * Real.exp (-b * Real.log x) < 1 / 16 := by
    have := hX0 x hxX0
    simpa [Function.comp] using this
  have hexp : 0 < Real.exp (b * Real.log x) := Real.exp_pos _
  have hLA : Real.log x ^ A ≤ Real.exp (b * Real.log x) / 16 := by
    have h1 : Real.log x ^ A * Real.exp (-b * Real.log x) *
        Real.exp (b * Real.log x) < (1 / 16) * Real.exp (b * Real.log x) :=
      mul_lt_mul_of_pos_right hlt hexp
    have he : Real.exp (-b * Real.log x) * Real.exp (b * Real.log x) = 1 := by
      rw [← Real.exp_add]
      have : -b * Real.log x + b * Real.log x = 0 := by ring
      rw [this, Real.exp_zero]
    have h2 : Real.log x ^ A = Real.log x ^ A * Real.exp (-b * Real.log x) *
        Real.exp (b * Real.log x) := by
      rw [mul_assoc, he, mul_one]
    rw [h2]
    linarith
  have hYpos : 0 < x ^ c := Real.rpow_pos_of_pos hx0 _
  have hYdelta : (x ^ c) ^ delta = Real.exp (b * Real.log x) := by
    rw [← Real.rpow_mul hx0.le, Real.rpow_def_of_pos hx0]
    congr 1
    rw [hbdef]
    ring
  have hYq : (x ^ c) ^ (1 / 8 - 2 / 10 ^ 5 : ℝ) =
      (x ^ c) ^ (2 / 25 : ℝ) * Real.exp (b * Real.log x) := by
    have hdeq : (1 / 8 - 2 / 10 ^ 5 : ℝ) = (2 / 25 : ℝ) + delta := by
      rw [hddef]
      ring
    rw [hdeq, Real.rpow_add hYpos (2 / 25 : ℝ) delta, hYdelta]
  calc Real.log x ^ A * (x ^ c) ^ (2 / 25 : ℝ)
      ≤ (Real.exp (b * Real.log x) / 16) * (x ^ c) ^ (2 / 25 : ℝ) :=
        mul_le_mul_of_nonneg_right hLA (Real.rpow_nonneg hYpos.le _)
    _ = ((x ^ c) ^ (2 / 25 : ℝ) * Real.exp (b * Real.log x)) / 16 := by ring
    _ = (x ^ c) ^ (1 / 8 - 2 / 10 ^ 5 : ℝ) / 16 := by rw [hYq]

private lemma sieveQ_sq_ge_b9x2f7 {ε : ℝ} (hε : 0 < ε) :
    ∃ X : ℝ, Real.exp 8 ≤ X ∧ ∀ x : ℝ, X ≤ x →
      (x ^ (11 / 20 + ε)) ^ (1 / 8 - 2 / 10 ^ 5 : ℝ) / 16 ≤
        (sieveQ ε x : ℝ) ^ 2 := by
  set c : ℝ := 11 / 20 + ε with hcdef
  have hc : 0 < c := by rw [hcdef]; linarith
  set d : ℝ := 1 / 16 - 1 / 10 ^ 5 with hddef
  have hd : 0 < d := by rw [hddef]; norm_num
  have hYtend : Filter.Tendsto (fun x : ℝ => x ^ c) Filter.atTop Filter.atTop :=
    tendsto_rpow_atTop hc
  have hYdtend : Filter.Tendsto (fun x : ℝ => (x ^ c) ^ d) Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop hd).comp hYtend
  have hev := hYdtend.eventually (Filter.eventually_ge_atTop (4 : ℝ))
  obtain ⟨X0, hX0⟩ := Filter.eventually_atTop.mp hev
  refine ⟨max X0 (max 1 (Real.exp 8)), ?_, fun x hx => ?_⟩
  · exact le_trans (le_max_right 1 _) (le_max_right _ _)
  have hxX0 : X0 ≤ x := le_trans (le_max_left _ _) hx
  have hx1 : 1 ≤ x :=
    le_trans (le_trans (le_max_left 1 (Real.exp 8)) (le_max_right X0 (max 1 (Real.exp 8)))) hx
  have hxe8 : Real.exp 8 ≤ x :=
    le_trans (le_trans (le_max_right 1 (Real.exp 8))
      (le_max_right X0 (max 1 (Real.exp 8)))) hx
  have hx0 : 0 < x := by
    have : (0 : ℝ) < Real.exp 8 := Real.exp_pos 8
    linarith
  have hYpos : 0 < x ^ c := Real.rpow_pos_of_pos hx0 _
  have hYd4 : (4 : ℝ) ≤ (x ^ c) ^ d := hX0 x hxX0
  have harg : (((x ^ c) ^ ((2 : ℝ) * (1 / 16 - 1 / 10 ^ 5))) ^ (1 / 2 : ℝ)) / 2 =
      (x ^ c) ^ d / 2 := by
    rw [← hddef]
    have hpow : ((x ^ c) ^ ((2 : ℝ) * d)) ^ (1 / 2 : ℝ) = (x ^ c) ^ d := by
      rw [← Real.rpow_mul hYpos.le ((2 : ℝ) * d) (1 / 2 : ℝ)]
      congr 1
      ring
    rw [hpow]
  have hQeq : (sieveQ ε x : ℝ) = (⌊(x ^ c) ^ d / 2⌋₊ : ℝ) := by
    unfold sieveQ
    rw [← hcdef, harg]
  set b : ℝ := (x ^ c) ^ d / 2 with hbdef
  have hb2 : 2 ≤ b := by
    rw [hbdef, le_div_iff₀ (by norm_num : (0 : ℝ) < 2)]
    linarith
  have hfloor_ge : b / 2 ≤ (⌊b⌋₊ : ℝ) := by
    have hlt := Nat.lt_floor_add_one b
    linarith
  have hQlower : (x ^ c) ^ d / 4 ≤ (sieveQ ε x : ℝ) := by
    rw [hQeq]
    have : b / 2 = (x ^ c) ^ d / 4 := by rw [hbdef]; ring
    linarith
  have hYsq : ((x ^ c) ^ d) ^ 2 = (x ^ c) ^ (1 / 8 - 2 / 10 ^ 5 : ℝ) := by
    rw [← Real.rpow_natCast ((x ^ c) ^ d) 2]
    rw [← Real.rpow_mul hYpos.le]
    congr 1
    rw [hddef]
    norm_num
  have hbase_nonneg : 0 ≤ (x ^ c) ^ d / 4 := by positivity
  have hsq := pow_le_pow_left₀ hbase_nonneg hQlower 2
  have hgoal : ((x ^ c) ^ d / 4) ^ 2 =
      (x ^ c) ^ (1 / 8 - 2 / 10 ^ 5 : ℝ) / 16 := by
    rw [← hYsq]
    ring
  calc (x ^ c) ^ (1 / 8 - 2 / 10 ^ 5 : ℝ) / 16
      = ((x ^ c) ^ d / 4) ^ 2 := hgoal.symm
    _ ≤ (sieveQ ε x : ℝ) ^ 2 := hsq


/-- LEAF: bound the outer half of the negative-frequency integral of the prefix polynomial, from `-x^(11/20+ε)` to the midpoint of `-x^(11/20+ε)` and `-exp(log x^(1/3))`, by a constant times the standard main factor and a negative logarithm power, uniformly over the prefix cut `i`. -/
theorem leaf_518_M1_prefix_neg_outer (h4 : Thm4.Theorem4Paper) (h9 : MeanValue132.Lemma9)
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1/10^8) :
    ∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ q : ℕ, 1 ≤ q → q ≤ sieveQ ε x →
      ∀ i ∈ Finset.Icc ⌊x ^ (11 / 20 + ε)⌋₊ ⌊2 * x ^ (11 / 20 + ε)⌋₊,
      (∫ t in (-x ^ (11 / 20 + ε))..(-((x ^ (11 / 20 + ε) +
              Real.exp (Real.log x ^ (1 / 3 : ℝ))) / 2)),
          ‖∑ m ∈ (rightInterval ε x).filter (fun m => m ≤ i), (rawLower ε x m : ℂ) *
              (1 : DirichletCharacter ℂ q) (m : ZMod q) / (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 /
            ((x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2 + t ^ 2)) ≤
        C * (x ^ (11 / 20 + ε) / (x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2) *
          Real.log x ^ (-A) := by
  intro A hA
  obtain ⟨Cmvt, hCmvt0, hCmvt⟩ :=
    LeanLab.BHP1997.Fable1129DirichletMvtWeak.dirichlet_mvt_weak
  obtain ⟨Cdiv, hCdivpos, hdiv⟩ :=
    LeanLab.HeathBrown1985.card_divisors_le_rpow 100 (by norm_num)
  obtain ⟨Xabs, hXabs1, hXabs⟩ := absorb_log_rpow_b9x2f7 (ε := ε) hε A
  obtain ⟨XsQ, hXsQ8, hXsQ⟩ := sieveQ_sq_ge_b9x2f7 (ε := ε) hε
  set C0 : ℝ := 324 * Cmvt * Cdiv ^ 8 with hC0def
  have hC0_nonneg : 0 ≤ C0 := by rw [hC0def]; positivity
  set Cfin : ℝ := max (max C0 1) (max XsQ (max Xabs (Real.exp 8))) with hCfindef
  refine ⟨Cfin, fun x hx q hq hqQ i hi => ?_⟩
  have hx' : max (max C0 1) (max XsQ (max Xabs (Real.exp 8))) ≤ x := by
    simpa [hCfindef] using hx
  have hx1C : (1 : ℝ) ≤ Cfin := by
    rw [hCfindef]
    exact le_trans (le_max_right C0 1)
      (le_max_left (max C0 1) (max XsQ (max Xabs (Real.exp 8))))
  have hx1 : (1 : ℝ) ≤ x := le_trans hx1C hx
  have hx_XsQ : XsQ ≤ x := by
    have h1 : XsQ ≤ max XsQ (max Xabs (Real.exp 8)) := le_max_left _ _
    have h2 : max XsQ (max Xabs (Real.exp 8)) ≤
        max (max C0 1) (max XsQ (max Xabs (Real.exp 8))) := le_max_right _ _
    exact le_trans (le_trans h1 h2) hx'
  have hx_Xabs : Xabs ≤ x := by
    have h1 : Xabs ≤ max Xabs (Real.exp 8) := le_max_left _ _
    have h2 : max Xabs (Real.exp 8) ≤ max XsQ (max Xabs (Real.exp 8)) := le_max_right _ _
    have h3 : max XsQ (max Xabs (Real.exp 8)) ≤
        max (max C0 1) (max XsQ (max Xabs (Real.exp 8))) := le_max_right _ _
    exact le_trans (le_trans (le_trans h1 h2) h3) hx'
  have hx_exp8 : Real.exp 8 ≤ x := by
    have h1 : Real.exp 8 ≤ max Xabs (Real.exp 8) := le_max_right _ _
    have h2 : max Xabs (Real.exp 8) ≤ max XsQ (max Xabs (Real.exp 8)) := le_max_right _ _
    have h3 : max XsQ (max Xabs (Real.exp 8)) ≤
        max (max C0 1) (max XsQ (max Xabs (Real.exp 8))) := le_max_right _ _
    exact le_trans (le_trans (le_trans h1 h2) h3) hx'
  have hx0 : 0 < x := by
    have : (0 : ℝ) < Real.exp 8 := Real.exp_pos 8
    linarith
  set Y : ℝ := x ^ (11 / 20 + ε) with hYdef
  have hYpos : 0 < Y := by rw [hYdef]; exact Real.rpow_pos_of_pos hx0 _
  have hY1 : (1 : ℝ) ≤ Y := by
    rw [hYdef]
    exact Real.one_le_rpow hx1 (by linarith)
  have hY1' : (1 : ℝ) ≤ x ^ (11 / 20 + ε) := by rw [← hYdef]; exact hY1
  set E0 : ℝ := Real.exp (Real.log x ^ (1 / 3 : ℝ)) with hEdef
  have hEpos : 0 < E0 := Real.exp_pos _
  have hEY : E0 ≤ Y := by
    have h := LeanLab.BHP1997.Fable1129CharPrincipal.T0_le_Y (ε := ε) hε hx_exp8
    simpa [hYdef, hEdef] using h
  have hSlo : Y / 2 ≤ (Y + E0) / 2 := by linarith
  have hShi : (Y + E0) / 2 ≤ Y := by linarith
  have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hQ1 : 1 ≤ sieveQ ε x := le_trans hq hqQ
  have hQpos : (0 : ℝ) < (sieveQ ε x : ℝ) := by exact_mod_cast hQ1
  set T : ℝ := Y / ((q : ℝ) * (sieveQ ε x : ℝ)) with hTdef
  have hTpos : 0 < T := by
    rw [hTdef]
    exact div_pos hYpos (mul_pos hqpos hQpos)
  let Nset : Finset ℕ := (rightInterval ε x).filter (fun m => m ≤ i)
  let cfun : ℕ → ℂ := fun m =>
    (rawLower ε x m : ℂ) * (1 : DirichletCharacter ℂ q) (m : ZMod q)
  let P : ℝ → ℂ := fun t =>
    ∑ m ∈ Nset, cfun m / (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)
  let g : ℝ → ℝ := fun t => ‖P t‖ ^ 2 / (T ^ 2 + t ^ 2)
  have hPcont : Continuous P := dirichlet_poly_continuous Nset cfun
  have hP2cont : Continuous (fun t : ℝ => ‖P t‖ ^ 2) := by
    have hnorm : Continuous (fun t : ℝ => ‖P t‖) := hPcont.norm
    have hmul : Continuous (fun t : ℝ => ‖P t‖ * ‖P t‖) := hnorm.mul hnorm
    simpa [sq] using hmul
  have hg_nonneg : ∀ t : ℝ, 0 ≤ g t := fun t => by
    have hden : 0 < T ^ 2 + t ^ 2 := by
      have hT2 : 0 < T ^ 2 := sq_pos_of_pos hTpos
      have ht2 : 0 ≤ t ^ 2 := sq_nonneg t
      linarith
    exact div_nonneg (sq_nonneg _) hden.le
  have hgcont : Continuous g := by
    change Continuous (fun t : ℝ => ‖P t‖ ^ 2 / (T ^ 2 + t ^ 2))
    refine Continuous.div hP2cont ?_ ?_
    · fun_prop
    · intro t
      have hT2 : 0 < T ^ 2 := sq_pos_of_pos hTpos
      have ht2 : 0 ≤ t ^ 2 := sq_nonneg t
      exact ne_of_gt (by linarith)
  have hIsmall : IntervalIntegrable g volume (-Y) (-(Y / 2)) :=
    hgcont.intervalIntegrable _ _
  have hout_le_mid : (∫ t in (-Y)..(-((Y + E0) / 2)), g t) ≤
      (∫ t in (-Y)..(-(Y / 2)), g t) := by
    have hca : -Y ≤ -Y := le_rfl
    have hab : -Y ≤ -((Y + E0) / 2) := by linarith
    have hbd : -((Y + E0) / 2) ≤ -(Y / 2) := by linarith
    exact intervalIntegral.integral_mono_interval (f := g)
      (c := -Y) (d := -(Y / 2)) (a := -Y) (b := -((Y + E0) / 2))
      hca hab hbd (Filter.Eventually.of_forall fun t => hg_nonneg t) hIsmall
  have hmid_le_sq : (∫ t in (-Y)..(-(Y / 2)), g t) ≤
      (4 / Y ^ 2) * (∫ t in (-Y)..(-(Y / 2)), ‖P t‖ ^ 2) := by
    have hab : -Y ≤ -(Y / 2) := by linarith
    have hP2int : IntervalIntegrable (fun t : ℝ => ‖P t‖ ^ 2) volume (-Y) (-(Y / 2)) :=
      hP2cont.intervalIntegrable _ _
    have hconstint : IntervalIntegrable (fun t : ℝ => (4 / Y ^ 2) * ‖P t‖ ^ 2) volume
        (-Y) (-(Y / 2)) := hP2int.const_mul _
    have hpt : ∀ t ∈ Set.Icc (-Y) (-(Y / 2)),
        g t ≤ (4 / Y ^ 2) * ‖P t‖ ^ 2 := by
      intro t ht
      have htneg : t ≤ 0 := by linarith [ht.2]
      have hge : Y / 2 ≤ -t := by linarith [ht.2]
      have htsq : (Y / 2) ^ 2 ≤ t ^ 2 := by
        have hsq' : (Y / 2) ^ 2 ≤ (-t) ^ 2 :=
          pow_le_pow_left₀ (by linarith) hge 2
        simpa [neg_sq] using hsq'
      have hYsq : (Y / 2) ^ 2 = Y ^ 2 / 4 := by ring
      have hdenpos : 0 < T ^ 2 + t ^ 2 := by
        have hT2 : 0 < T ^ 2 := sq_pos_of_pos hTpos
        have ht2 : 0 ≤ t ^ 2 := sq_nonneg t
        linarith
      have hdenge : Y ^ 2 / 4 ≤ T ^ 2 + t ^ 2 := by
        have hT2 : 0 ≤ T ^ 2 := sq_nonneg T
        nlinarith
      have hd0 : 0 < Y ^ 2 / 4 := by positivity
      have hle1 : ‖P t‖ ^ 2 / (T ^ 2 + t ^ 2) ≤ ‖P t‖ ^ 2 / (Y ^ 2 / 4) :=
        div_le_div_of_nonneg_left (sq_nonneg _) hd0 hdenge
      have hrew : ‖P t‖ ^ 2 / (Y ^ 2 / 4) = (4 / Y ^ 2) * ‖P t‖ ^ 2 := by
        field_simp [hYpos.ne']
      calc g t = ‖P t‖ ^ 2 / (T ^ 2 + t ^ 2) := rfl
        _ ≤ ‖P t‖ ^ 2 / (Y ^ 2 / 4) := hle1
        _ = (4 / Y ^ 2) * ‖P t‖ ^ 2 := hrew
    have hmono := intervalIntegral.integral_mono_on (a := -Y) (b := -(Y / 2))
      hab hIsmall hconstint hpt
    have hmul : (∫ t in (-Y)..(-(Y / 2)), (4 / Y ^ 2) * ‖P t‖ ^ 2) =
        (4 / Y ^ 2) * (∫ t in (-Y)..(-(Y / 2)), ‖P t‖ ^ 2) :=
      intervalIntegral.integral_const_mul _ _
    rwa [hmul] at hmono
  have hP2_le_R : (∫ t in (-Y)..(-(Y / 2)), ‖P t‖ ^ 2) ≤
      (∫ t in (-Y)..Y, ‖P t‖ ^ 2) := by
    have hP2intbig : IntervalIntegrable (fun t : ℝ => ‖P t‖ ^ 2) volume (-Y) Y :=
      hP2cont.intervalIntegrable _ _
    exact intervalIntegral.integral_mono_interval (f := fun t : ℝ => ‖P t‖ ^ 2)
      (c := -Y) (d := Y) (a := -Y) (b := -(Y / 2))
      le_rfl (by linarith) (by linarith)
      (Filter.Eventually.of_forall fun t => sq_nonneg _) hP2intbig
  have hS1 : ∀ m ∈ Nset, 1 ≤ m := by
    intro m hm
    have hmr : m ∈ rightInterval ε x := (Finset.mem_filter.mp hm).1
    exact one_le_of_mem_rightInterval_b9x2f7 hY1' hmr
  let afun : ℕ → ℂ := fun m => cfun m / (m : ℂ) ^ (1 / 2 : ℂ)
  have hmvt := hCmvt Nset afun Y hYpos.le hS1
  have hP_eq_mvt : (∫ t in (-Y)..Y, ‖P t‖ ^ 2) =
      ∫ t in (-Y)..Y,
        ‖∑ m ∈ Nset, afun m * (m : ℂ) ^ (-((t : ℂ) * I))‖ ^ 2 := by
    apply intervalIntegral.integral_congr
    intro t _
    simp only [P, afun]
    rw [prefix_poly_eq_mvt_b9x2f7 Nset cfun t hS1]
  have hmvt' : (∫ t in (-Y)..Y, ‖P t‖ ^ 2) ≤
      Cmvt * ∑ m ∈ Nset, (Y + (m : ℝ)) * ‖afun m‖ ^ 2 := by
    rw [hP_eq_mvt]
    exact hmvt
  have htermN : ∀ m ∈ Nset, (Y + (m : ℝ)) * ‖afun m‖ ^ 2 ≤
      3 * Y * ((rawLower ε x m) ^ 2 / (m : ℝ)) := by
    intro m hm
    have hmr : m ∈ rightInterval ε x := (Finset.mem_filter.mp hm).1
    have hm1 : 1 ≤ m := one_le_of_mem_rightInterval_b9x2f7 hY1' hmr
    have hm0 : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm1
    have hmle2Y : (m : ℝ) ≤ 2 * Y := by
      unfold rightInterval at hmr
      rw [Finset.mem_Ioc] at hmr
      have h1 : m ≤ ⌊2 * Y⌋₊ := hmr.2
      have h2 : (m : ℝ) ≤ (⌊2 * Y⌋₊ : ℝ) := by exact_mod_cast h1
      have h3 : (⌊2 * Y⌋₊ : ℝ) ≤ 2 * Y := Nat.floor_le (by linarith [hYpos])
      linarith
    have hYm : Y + (m : ℝ) ≤ 3 * Y := by linarith
    have hnormeq := norm_div_half_sq_eq_b9x2f7 (m := m) hm1 (cfun m)
    have hnormle : ‖cfun m‖ ^ 2 ≤ (rawLower ε x m) ^ 2 :=
      norm_cfun_sq_le_b9x2f7 ε x q m
    have hnorma : ‖afun m‖ ^ 2 ≤ (rawLower ε x m) ^ 2 / (m : ℝ) := by
      show ‖cfun m / (m : ℂ) ^ (1 / 2 : ℂ)‖ ^ 2 ≤ _
      rw [hnormeq, div_eq_mul_inv, div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_right hnormle (inv_nonneg.mpr hm0.le)
    calc (Y + (m : ℝ)) * ‖afun m‖ ^ 2
        ≤ (Y + (m : ℝ)) * ((rawLower ε x m) ^ 2 / (m : ℝ)) :=
          mul_le_mul_of_nonneg_left hnorma (by linarith [hYpos, hm0])
      _ ≤ (3 * Y) * ((rawLower ε x m) ^ 2 / (m : ℝ)) :=
          mul_le_mul_of_nonneg_right hYm (div_nonneg (sq_nonneg _) hm0.le)
  have hsum1 : ∑ m ∈ Nset, (Y + (m : ℝ)) * ‖afun m‖ ^ 2 ≤
      3 * Y * ∑ m ∈ Nset, (rawLower ε x m) ^ 2 / (m : ℝ) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum htermN
  have hNsub : Nset ⊆ rightInterval ε x := by
    intro m hm
    exact (Finset.mem_filter.mp hm).1
  have hsum2 : ∑ m ∈ Nset, (rawLower ε x m) ^ 2 / (m : ℝ) ≤
      ∑ m ∈ rightInterval ε x, (rawLower ε x m) ^ 2 / (m : ℝ) := by
    refine Finset.sum_le_sum_of_subset_of_nonneg hNsub ?_
    intro m hm _
    have hm1 : 1 ≤ m := one_le_of_mem_rightInterval_b9x2f7 hY1' hm
    have hm0 : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm1
    exact div_nonneg (sq_nonneg _) hm0.le
  have hsum_raw := sum_rawLower_sq_div_le_b9x2f7 (ε := ε) (x := x) hε hCdivpos hdiv hY1'
  rw [← hYdef] at hsum_raw
  have hsum_mvt_le : ∑ m ∈ Nset, (Y + (m : ℝ)) * ‖afun m‖ ^ 2 ≤
      81 * Cdiv ^ 8 * Y ^ (27 / 25 : ℝ) := by
    have h1 : 3 * Y * ∑ m ∈ Nset, (rawLower ε x m) ^ 2 / (m : ℝ) ≤
        3 * Y * (27 * Cdiv ^ 8 * Y ^ (2 / 25 : ℝ)) :=
      mul_le_mul_of_nonneg_left (le_trans hsum2 hsum_raw) (by positivity)
    have h2 : 3 * Y * (27 * Cdiv ^ 8 * Y ^ (2 / 25 : ℝ)) =
        81 * Cdiv ^ 8 * Y ^ (27 / 25 : ℝ) := by
      have hpow : Y * Y ^ (2 / 25 : ℝ) = Y ^ (27 / 25 : ℝ) := by
        calc Y * Y ^ (2 / 25 : ℝ)
            = Y ^ (1 : ℝ) * Y ^ (2 / 25 : ℝ) := by rw [Real.rpow_one]
          _ = Y ^ ((1 : ℝ) + (2 / 25 : ℝ)) := by rw [Real.rpow_add hYpos]
          _ = Y ^ (27 / 25 : ℝ) := by congr 1; norm_num
      calc 3 * Y * (27 * Cdiv ^ 8 * Y ^ (2 / 25 : ℝ))
          = 81 * Cdiv ^ 8 * (Y * Y ^ (2 / 25 : ℝ)) := by ring
        _ = 81 * Cdiv ^ 8 * Y ^ (27 / 25 : ℝ) := by rw [hpow]
    exact le_trans hsum1 (le_trans h1 (le_of_eq h2))
  have hP2_bound : (∫ t in (-Y)..Y, ‖P t‖ ^ 2) ≤
      81 * Cdiv ^ 8 * Cmvt * Y ^ (27 / 25 : ℝ) := by
    have hmul := mul_le_mul_of_nonneg_left hsum_mvt_le hCmvt0
    have h4 := le_trans hmvt' hmul
    calc (∫ t in (-Y)..Y, ‖P t‖ ^ 2)
        ≤ Cmvt * (81 * Cdiv ^ 8 * Y ^ (27 / 25 : ℝ)) := h4
      _ = 81 * Cdiv ^ 8 * Cmvt * Y ^ (27 / 25 : ℝ) := by ring
  have hmid_bound : (∫ t in (-Y)..(-(Y / 2)), g t) ≤
      324 * Cmvt * Cdiv ^ 8 * Y ^ (-(23 / 25 : ℝ)) := by
    calc (∫ t in (-Y)..(-(Y / 2)), g t)
        ≤ (4 / Y ^ 2) * (∫ t in (-Y)..(-(Y / 2)), ‖P t‖ ^ 2) := hmid_le_sq
      _ ≤ (4 / Y ^ 2) * (∫ t in (-Y)..Y, ‖P t‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hP2_le_R (by positivity)
      _ ≤ (4 / Y ^ 2) * (81 * Cdiv ^ 8 * Cmvt * Y ^ (27 / 25 : ℝ)) :=
          mul_le_mul_of_nonneg_left hP2_bound (by positivity)
      _ = 324 * Cmvt * Cdiv ^ 8 * Y ^ (-(23 / 25 : ℝ)) := by
          have hpow : Y ^ (27 / 25 : ℝ) / Y ^ 2 = Y ^ (-(23 / 25 : ℝ)) := by
            rw [← Real.rpow_natCast Y 2, ← Real.rpow_sub hYpos]
            congr 1
            norm_num
          calc (4 / Y ^ 2) * (81 * Cdiv ^ 8 * Cmvt * Y ^ (27 / 25 : ℝ))
              = 324 * Cmvt * Cdiv ^ 8 * (Y ^ (27 / 25 : ℝ) / Y ^ 2) := by ring
            _ = 324 * Cmvt * Cdiv ^ 8 * Y ^ (-(23 / 25 : ℝ)) := by rw [hpow]
  have houter_bound : (∫ t in (-Y)..(-((Y + E0) / 2)), g t) ≤
      324 * Cmvt * Cdiv ^ 8 * Y ^ (-(23 / 25 : ℝ)) :=
    le_trans hout_le_mid hmid_bound
  have hQ_sq_ge : Y ^ (1 / 8 - 2 / 10 ^ 5 : ℝ) / 16 ≤
      (sieveQ ε x : ℝ) ^ 2 := by
    have h := hXsQ x hx_XsQ
    simpa [hYdef] using h
  have hYpow : Y ^ (-(23 / 25 : ℝ)) = Y ^ (2 / 25 : ℝ) / Y := by
    have h1 : -(23 / 25 : ℝ) = (2 / 25 : ℝ) - (1 : ℝ) := by norm_num
    rw [h1, Real.rpow_sub hYpos, Real.rpow_one]
  have hLpos : 0 < Real.log x := by
    have h1e : (1 : ℝ) < Real.exp 1 := by
      rw [← Real.exp_zero]
      exact Real.exp_lt_exp.mpr (by norm_num)
    have hxexp : Real.exp 1 ≤ x := le_trans (Real.exp_le_exp.mpr (by norm_num)) hx_exp8
    exact Real.log_pos (lt_of_lt_of_le h1e hxexp)
  have hLmul : Real.log x ^ A * Real.log x ^ (-A) = 1 := by
    rw [← Real.rpow_add hLpos A (-A)]
    have hzero : A + -A = 0 := by ring
    rw [hzero, Real.rpow_zero]
  have hYterm : Y ^ (2 / 25 : ℝ) =
      (Real.log x ^ A * Y ^ (2 / 25 : ℝ)) * Real.log x ^ (-A) := by
    calc Y ^ (2 / 25 : ℝ)
        = (Real.log x ^ A * Real.log x ^ (-A)) * Y ^ (2 / 25 : ℝ) := by
            rw [hLmul, one_mul]
      _ = (Real.log x ^ A * Y ^ (2 / 25 : ℝ)) * Real.log x ^ (-A) := by ring
  have habs := hXabs x hx_Xabs
  rw [← hYdef] at habs
  have hLAQ : Real.log x ^ A * Y ^ (2 / 25 : ℝ) ≤ (sieveQ ε x : ℝ) ^ 2 :=
    le_trans habs hQ_sq_ge
  have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hQle : (sieveQ ε x : ℝ) ≤ (q : ℝ) * (sieveQ ε x : ℝ) := by
    have := mul_le_mul_of_nonneg_right hq1 (le_of_lt hQpos)
    simpa using this
  have hR_le : (sieveQ ε x : ℝ) ^ 2 ≤
      ((q : ℝ) * (sieveQ ε x : ℝ)) ^ 2 :=
    pow_le_pow_left₀ (le_of_lt hQpos) hQle 2
  have hR2pos : 0 ≤ ((q : ℝ) * (sieveQ ε x : ℝ)) ^ 2 := sq_nonneg _
  have hC0_le_Cfin : 324 * Cmvt * Cdiv ^ 8 ≤ Cfin := by
    have h1 : 324 * Cmvt * Cdiv ^ 8 = C0 := rfl
    rw [h1]
    exact le_trans (le_max_left _ _) (le_max_left _ _)
  have hcore : 324 * Cmvt * Cdiv ^ 8 * Y ^ (2 / 25 : ℝ) ≤
      Cfin * ((q : ℝ) * (sieveQ ε x : ℝ)) ^ 2 * Real.log x ^ (-A) := by
    have h1eq : (324 * Cmvt * Cdiv ^ 8) * (Real.log x ^ A * Y ^ (2 / 25 : ℝ)) *
          Real.log x ^ (-A) = 324 * Cmvt * Cdiv ^ 8 * Y ^ (2 / 25 : ℝ) := by
      calc (324 * Cmvt * Cdiv ^ 8) * (Real.log x ^ A * Y ^ (2 / 25 : ℝ)) *
            Real.log x ^ (-A)
          = (324 * Cmvt * Cdiv ^ 8) * (Y ^ (2 / 25 : ℝ) *
              (Real.log x ^ A * Real.log x ^ (-A))) := by ring
        _ = (324 * Cmvt * Cdiv ^ 8) * Y ^ (2 / 25 : ℝ) := by rw [hLmul, mul_one]
    rw [← h1eq]
    have h2 : (324 * Cmvt * Cdiv ^ 8) * (Real.log x ^ A * Y ^ (2 / 25 : ℝ)) ≤
        (324 * Cmvt * Cdiv ^ 8) * ((q : ℝ) * (sieveQ ε x : ℝ)) ^ 2 := by
      have hc0 : 0 ≤ 324 * Cmvt * Cdiv ^ 8 := by positivity
      exact mul_le_mul_of_nonneg_left (le_trans hLAQ hR_le) hc0
    have h3 : (324 * Cmvt * Cdiv ^ 8) * ((q : ℝ) * (sieveQ ε x : ℝ)) ^ 2 ≤
        Cfin * ((q : ℝ) * (sieveQ ε x : ℝ)) ^ 2 :=
      mul_le_mul_of_nonneg_right hC0_le_Cfin hR2pos
    have hLneg : 0 ≤ Real.log x ^ (-A) := Real.rpow_nonneg hLpos.le _
    calc (324 * Cmvt * Cdiv ^ 8) * (Real.log x ^ A * Y ^ (2 / 25 : ℝ)) *
          Real.log x ^ (-A)
        ≤ ((324 * Cmvt * Cdiv ^ 8) * ((q : ℝ) * (sieveQ ε x : ℝ)) ^ 2) *
            Real.log x ^ (-A) :=
          mul_le_mul_of_nonneg_right h2 hLneg
      _ ≤ (Cfin * ((q : ℝ) * (sieveQ ε x : ℝ)) ^ 2) * Real.log x ^ (-A) :=
          mul_le_mul_of_nonneg_right h3 hLneg
      _ = Cfin * ((q : ℝ) * (sieveQ ε x : ℝ)) ^ 2 * Real.log x ^ (-A) := by ring
  have hT_eq : Y / T ^ 2 = ((q : ℝ) * (sieveQ ε x : ℝ)) ^ 2 / Y := by
    rw [hTdef]
    have hqQ : (q : ℝ) * (sieveQ ε x : ℝ) ≠ 0 :=
      ne_of_gt (mul_pos hqpos hQpos)
    field_simp [hYpos.ne', hqQ]
  have hfinal_bound : (∫ t in (-Y)..(-((Y + E0) / 2)), g t) ≤
      Cfin * (Y / T ^ 2) * Real.log x ^ (-A) := by
    have hdivide : (324 * Cmvt * Cdiv ^ 8 * Y ^ (2 / 25 : ℝ)) / Y ≤
        (Cfin * ((q : ℝ) * (sieveQ ε x : ℝ)) ^ 2 * Real.log x ^ (-A)) / Y :=
      div_le_div_of_nonneg_right hcore (le_of_lt hYpos)
    have hleft : 324 * Cmvt * Cdiv ^ 8 * Y ^ (-(23 / 25 : ℝ)) =
        (324 * Cmvt * Cdiv ^ 8 * Y ^ (2 / 25 : ℝ)) / Y := by
      rw [hYpow]
      ring
    have hright : (Cfin * ((q : ℝ) * (sieveQ ε x : ℝ)) ^ 2 * Real.log x ^ (-A)) / Y =
        Cfin * (Y / T ^ 2) * Real.log x ^ (-A) := by
      rw [hT_eq]
      ring
    calc (∫ t in (-Y)..(-((Y + E0) / 2)), g t)
        ≤ 324 * Cmvt * Cdiv ^ 8 * Y ^ (-(23 / 25 : ℝ)) := houter_bound
      _ = (324 * Cmvt * Cdiv ^ 8 * Y ^ (2 / 25 : ℝ)) / Y := hleft
      _ ≤ (Cfin * ((q : ℝ) * (sieveQ ε x : ℝ)) ^ 2 * Real.log x ^ (-A)) / Y := hdivide
      _ = Cfin * (Y / T ^ 2) * Real.log x ^ (-A) := hright
  simpa only [hYdef, hEdef, hTdef, Nset, cfun, P, g] using hfinal_bound

/-- LEAF: bound the inner half of the negative-frequency integral of the prefix polynomial, from the midpoint of `-x^(11/20+ε)` and `-exp(log x^(1/3))` to `-exp(log x^(1/3))`, by a constant times the standard main factor and a negative logarithm power, uniformly over the prefix cut `i`.
Page 43 display 5.2. CONDITIONAL on leaf_518_M1_prefix_pos_low, Theorem 4 and Lemma 9. -/
theorem leaf_518_M1_prefix_neg_inner (h4 : Thm4.Theorem4Paper) (h9 : MeanValue132.Lemma9)
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1/10^8) :
    ∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ q : ℕ, 1 ≤ q → q ≤ sieveQ ε x →
      ∀ i ∈ Finset.Icc ⌊x ^ (11 / 20 + ε)⌋₊ ⌊2 * x ^ (11 / 20 + ε)⌋₊,
      (∫ t in (-((x ^ (11 / 20 + ε) +
              Real.exp (Real.log x ^ (1 / 3 : ℝ))) / 2))..(-Real.exp (Real.log x ^ (1 / 3 : ℝ))),
          ‖∑ m ∈ (rightInterval ε x).filter (fun m => m ≤ i), (rawLower ε x m : ℂ) *
              (1 : DirichletCharacter ℂ q) (m : ZMod q) / (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 /
            ((x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2 + t ^ 2)) ≤
        C * (x ^ (11 / 20 + ε) / (x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2) *
          Real.log x ^ (-A) := by
  intro A hA
  obtain ⟨C, hC⟩ := leaf_518_M1_prefix_pos_low h4 h9 hε hε8 A hA
  refine ⟨C, fun x hx q hq hqQ i hi => ?_⟩
  let Y := x ^ (11 / 20 + ε)
  let U := Real.exp (Real.log x ^ (1 / 3 : ℝ))
  let T : ℝ := Y / (q * sieveQ ε x)
  let J := (rightInterval ε x).filter (fun m => m ≤ i)
  let f (t : ℝ) := ‖∑ m ∈ J, (rawLower ε x m : ℂ) *
    (1 : DirichletCharacter ℂ q) (m : ZMod q) /
    (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 / (T ^ 2 + t ^ 2)
  change (∫ t in (-((Y + U) / 2))..(-U), f t) ≤ _
  rw [add_comm Y U]
  have hreflect : (∫ t in (-((U + Y) / 2))..(-U), f t) =
      ∫ t in U..((U + Y) / 2), f (-t) := by norm_num
  rw [hreflect]
  have hf : (∫ t in U..((U + Y) / 2), f (-t)) =
      ∫ t in U..((U + Y) / 2), f t := by
    apply intervalIntegral.integral_congr
    intro t _
    simpa only [f, inv_one] using Recut941.dirichlet_kernel_reflection
      (1 : DirichletCharacter ℂ q) J (rawLower ε x) T t
  rw [hf]
  exact hC x hx q hq hqQ i hi

/-- Assembly: the negative-frequency integral is the sum of its outer and inner halves by interval additivity on the ordered segment, and the two leaf bounds add with a constant uniform in the prefix cut. -/
theorem leaf_518_M1_prefix_neg_split (h4 : Thm4.Theorem4Paper) (h9 : MeanValue132.Lemma9)
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1/10^8) :
    ∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ q : ℕ, 1 ≤ q → q ≤ sieveQ ε x →
      ∀ i ∈ Finset.Icc ⌊x ^ (11 / 20 + ε)⌋₊ ⌊2 * x ^ (11 / 20 + ε)⌋₊,
      (∫ t in (-x ^ (11 / 20 + ε))..(-Real.exp (Real.log x ^ (1 / 3 : ℝ))),
          ‖∑ m ∈ (rightInterval ε x).filter (fun m => m ≤ i), (rawLower ε x m : ℂ) *
              (1 : DirichletCharacter ℂ q) (m : ZMod q) / (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 /
            ((x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2 + t ^ 2)) ≤
        C * (x ^ (11 / 20 + ε) / (x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2) *
          Real.log x ^ (-A) := by
  intro A hA
  obtain ⟨Co, ho⟩ := leaf_518_M1_prefix_neg_outer h4 h9 hε hε8 A hA
  obtain ⟨Ci, hi⟩ := leaf_518_M1_prefix_neg_inner h4 h9 hε hε8 A hA
  let Cconst : ℝ := max (Co + Ci) (max (max Co Ci) (max 1 (Real.exp 8)))
  refine ⟨Cconst, fun x hx q hq hqs i hi_mem => ?_⟩
  have hCsum : Co + Ci ≤ Cconst := le_max_left _ _
  have hCoC : Co ≤ Cconst :=
    le_trans (le_trans (le_max_left Co Ci) (le_max_left _ _)) (le_max_right _ _)
  have hCiC : Ci ≤ Cconst :=
    le_trans (le_trans (le_max_right Co Ci) (le_max_left _ _)) (le_max_right _ _)
  have hC1 : 1 ≤ Cconst :=
    le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _)
  have hCexp : Real.exp 8 ≤ Cconst :=
    le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_right _ _)
  have hx8 : Real.exp 8 ≤ x := le_trans hCexp hx
  have hx1 : 1 ≤ x := by
    have h1 : (1 : ℝ) ≤ Real.exp 8 := by
      rw [← Real.exp_zero]
      exact Real.exp_le_exp.mpr (by norm_num)
    linarith
  have hx0 : 0 < x := by linarith
  have hCoX : Co ≤ x := le_trans hCoC hx
  have hCiX : Ci ≤ x := le_trans hCiC hx
  set Yv : ℝ := x ^ (11 / 20 + ε) with hYv
  set Ev : ℝ := Real.exp (Real.log x ^ (1 / 3 : ℝ)) with hEv
  have hYpos : 0 < Yv := by
    rw [hYv]
    exact Real.rpow_pos_of_pos hx0 _
  have hEpos : 0 < Ev := by
    rw [hEv]
    exact Real.exp_pos _
  have hEY : Ev ≤ Yv := by
    have h := LeanLab.BHP1997.Fable1129CharPrincipal.T0_le_Y (ε := ε) hε hx8
    rw [hYv, hEv]
    exact h
  set Sv : ℝ := (Yv + Ev) / 2 with hSv
  have hSlo : -Yv ≤ -Sv := by rw [hSv]; linarith
  have hShi : -Sv ≤ -Ev := by rw [hSv]; linarith
  have hqpos : (0 : ℝ) < q := by exact_mod_cast hq
  have hs1 : (1 : ℝ) ≤ sieveQ ε x := by exact_mod_cast le_trans hq hqs
  have hs0 : (0 : ℝ) < sieveQ ε x := by linarith
  set Tv : ℝ := Yv / ((q : ℝ) * sieveQ ε x) with hTv
  have hTpos : 0 < Tv := by
    rw [hTv]
    exact div_pos hYpos (mul_pos hqpos hs0)
  let Nset : Finset ℕ := (rightInterval ε x).filter (fun m => m ≤ i)
  let c : ℕ → ℂ := fun m => (rawLower ε x m : ℂ) *
    (1 : DirichletCharacter ℂ q) (m : ZMod q)
  let g : ℝ → ℝ := fun t : ℝ =>
    ‖∑ m ∈ Nset, c m / (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 / (Tv ^ 2 + t ^ 2)
  have hgcont : Continuous g := by
    refine Continuous.div ?_ ?_ ?_
    · exact (dirichlet_poly_continuous Nset c).norm.pow 2
    · fun_prop
    · intro t
      have hT2 : 0 < Tv ^ 2 := sq_pos_of_pos hTpos
      have ht2 : 0 ≤ t ^ 2 := sq_nonneg t
      exact ne_of_gt (by linarith)
  have hI1 : IntervalIntegrable g volume (-Yv) (-Sv) := hgcont.intervalIntegrable _ _
  have hI2 : IntervalIntegrable g volume (-Sv) (-Ev) := hgcont.intervalIntegrable _ _
  have hsplit : (∫ t in (-Yv)..(-Ev), g t) =
      (∫ t in (-Yv)..(-Sv), g t) + (∫ t in (-Sv)..(-Ev), g t) :=
    (intervalIntegral.integral_add_adjacent_intervals hI1 hI2).symm
  have hbo := ho x hCoX q hq hqs i hi_mem
  have hbi := hi x hCiX q hq hqs i hi_mem
  have hbo' : (∫ t in (-Yv)..(-Sv), g t) ≤
      Co * (Yv / Tv ^ 2) * Real.log x ^ (-A) := by
    simpa only [hYv, hEv, hSv, hTv, Nset, c, g] using hbo
  have hbi' : (∫ t in (-Sv)..(-Ev), g t) ≤
      Ci * (Yv / Tv ^ 2) * Real.log x ^ (-A) := by
    simpa only [hYv, hEv, hSv, hTv, Nset, c, g] using hbi
  set K : ℝ := (Yv / Tv ^ 2) * Real.log x ^ (-A) with hK
  have hK0 : 0 ≤ K := by
    rw [hK]
    refine mul_nonneg (div_nonneg (le_of_lt hYpos) (sq_nonneg Tv)) ?_
    exact Real.rpow_nonneg (Real.log_nonneg hx1) (-A)
  have hmul : ∀ C : ℝ, C * (Yv / Tv ^ 2) * Real.log x ^ (-A) = C * K := by
    intro C
    rw [hK]
    ring
  rw [hmul Co] at hbo'
  rw [hmul Ci] at hbi'
  rw [hmul Cconst]
  have hgoal : (∫ t in (-Yv)..(-Ev), g t) =
      (∫ t in (-Yv)..(-Sv), g t) + (∫ t in (-Sv)..(-Ev), g t) := hsplit
  show (∫ t in (-Yv)..(-Ev), g t) ≤ Cconst * K
  rw [hgoal]
  calc
    (∫ t in (-Yv)..(-Sv), g t) + (∫ t in (-Sv)..(-Ev), g t)
        ≤ Co * K + Ci * K := add_le_add hbo' hbi'
    _ = (Co + Ci) * K := by ring
    _ ≤ Cconst * K := mul_le_mul_of_nonneg_right hCsum hK0

end LeanLab.BHP1997.Fable1129M1Split
