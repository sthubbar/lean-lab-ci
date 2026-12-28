import LeanLab.Cai2002.SPLIT_leaf_wuHuxley_zero_free
import LeanLab.Perelli1996.ZeroDensityAllModuli1225
import LeanLab.GoldbachAverage.WindowCauchy444
import LeanLab.PNTPort.Gallagher.GaussZeros
import LeanLab.PNTPort.Selberg.Count
import LeanLab.Halupczok2012.Feed1122SmallModuli

/-!
P0079 page 8, Lemma 7. Conditional assembly at the logarithmic endpoint.
The four steps are the explicit formula, the zero increment mean square,
the weighted zero sum, and the prime power correction.
Saffari and Vaughan section 6, https://doi.org/10.5802/aif.649.
AI wrote this Lean code. Goldbach is open.
-/

noncomputable section
open Real Finset MeasureTheory Filter Asymptotics
open scoped ArithmeticFunction.vonMangoldt
namespace LeanLab.LZPowersOfTwo.Burst8P2

/-- P0079 page 8, display (31): the Selberg integral `J(X, h) = ∫_{εX}^{X} (θ(x+h) - θ(x) - h)^2 dx`. -/
def selbergJ (ε X h : ℝ) : ℝ :=
  ∫ x in (ε * X)..X, (Chebyshev.theta (x + h) - Chebyshev.theta x - h) ^ 2

end LeanLab.LZPowersOfTwo.Burst8P2

namespace LeanLab.LZPowersOfTwo.SaffariVaughan927

private theorem primePowerIncrement_eq_sum {a b : ℝ} (hab : a ≤ b) :
    (Chebyshev.psi b - Chebyshev.theta b) - (Chebyshev.psi a - Chebyshev.theta a) =
      ∑ n ∈ Ioc ⌊a⌋₊ ⌊b⌋₊, if n.Prime then 0 else Λ n := by
  simp only [Chebyshev.psi_sub_theta_eq_sum_not_prime, Finset.sum_filter, ite_not]
  rw [← Finset.Ioc_union_Ioc_eq_Ioc (Nat.zero_le _) (Nat.floor_mono hab),
    Finset.sum_union (Finset.Ioc_disjoint_Ioc.mpr (by simp))]
  ring

private theorem primePower_mono : Monotone (fun x : ℝ => Chebyshev.psi x - Chebyshev.theta x) := by
  intro a b hab
  apply sub_nonneg.mp
  rw [primePowerIncrement_eq_sum hab]
  exact Finset.sum_nonneg fun n _ => by split_ifs <;> positivity

private theorem primePowerIncrement_le {a b U : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (hb : b ≤ U) (hU : 1 ≤ U) :
    (Chebyshev.psi b - Chebyshev.theta b) - (Chebyshev.psi a - Chebyshev.theta a) ≤
      (b - a + 1) * log U := by
  rw [primePowerIncrement_eq_sum hab]
  calc
    _ ≤ ∑ _n ∈ Ioc ⌊a⌋₊ ⌊b⌋₊, log U := by
      apply Finset.sum_le_sum
      intro n hn
      split_ifs
      · exact log_nonneg hU
      have hn' := Finset.mem_Ioc.mp hn
      have hn0 : 0 < (n : ℝ) := by exact_mod_cast (Nat.zero_le _).trans_lt hn'.1
      have hnU : (n : ℝ) ≤ U :=
        ((Nat.cast_le.mpr hn'.2).trans (Nat.floor_le (ha.trans hab))).trans hb
      exact ArithmeticFunction.vonMangoldt_le_log.trans (Real.log_le_log hn0 hnU)
    _ = ((⌊b⌋₊ : ℝ) - ⌊a⌋₊) * log U := by
      rw [Finset.sum_const, Nat.card_Ioc, nsmul_eq_mul, Nat.cast_sub (Nat.floor_mono hab)]
    _ ≤ (b - a + 1) * log U :=
      mul_le_mul_of_nonneg_right (by linarith [Nat.floor_le (ha.trans hab), Nat.lt_floor_add_one a])
        (log_nonneg hU)

/-- LEAF: Saffari and Vaughan, section 6, page 22. The square integral of the
prime power correction is bounded by its maximum times its first moment. -/
theorem primePower_square_mean {a X h : ℝ} (ha : 0 ≤ a) (haX : a ≤ X)
    (hX : 1 ≤ X) (hh : 0 ≤ h) (hhX : h ≤ X) :
    (∫ x in a..X, ((Chebyshev.psi (x + h) - Chebyshev.theta (x + h)) -
      (Chebyshev.psi x - Chebyshev.theta x)) ^ 2) ≤
      ((h + 1) * log (2 * X)) * (h * (Chebyshev.psi (2 * X) - Chebyshev.theta (2 * X))) := by
  let g := fun x : ℝ => Chebyshev.psi x - Chebyshev.theta x
  let d := fun x : ℝ => g (x + h) - g x
  let M := (h + 1) * log (2 * X)
  have hg : Monotone g := primePower_mono
  have hgshift : Monotone (fun x : ℝ => g (x + h)) := fun x y hxy => hg (by linarith)
  have hd : IntervalIntegrable d volume a X := hgshift.intervalIntegrable.sub hg.intervalIntegrable
  have hd0 (x : ℝ) : 0 ≤ d x := sub_nonneg.mpr (hg (by linarith))
  have hdM (x : ℝ) (hx : x ∈ Set.Icc a X) : d x ≤ M := by
    have := primePowerIncrement_le (ha.trans hx.1) (show x ≤ x + h by linarith)
      (show x + h ≤ 2 * X by linarith [hx.2]) (show 1 ≤ 2 * X by linarith)
    convert this using 1
    ring
  have hd2 : IntervalIntegrable (fun x => d x ^ 2) volume a X := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le haX]
    apply IntegrableOn.of_bound measure_Icc_lt_top
      ((hgshift.measurable.sub hg.measurable).pow_const 2).aestronglyMeasurable (M ^ 2)
    rw [ae_restrict_iff' measurableSet_Icc]
    exact Eventually.of_forall fun x hx => by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (hd0 x) (hdM x hx) 2
  have hmoment : (∫ x in a..X, d x) ≤ h * g (2 * X) := by
    change (∫ x in a..X, g (x + h) - g x) ≤ _
    rw [intervalIntegral.integral_sub hgshift.intervalIntegrable hg.intervalIntegrable,
      intervalIntegral.integral_comp_add_right]
    have hleft := intervalIntegral.integral_add_adjacent_intervals
      (μ := volume) (f := g) (a := a) (b := a + h) (c := X + h)
      hg.intervalIntegrable hg.intervalIntegrable
    have hright := intervalIntegral.integral_add_adjacent_intervals
      (μ := volume) (f := g) (a := a) (b := X) (c := X + h)
      hg.intervalIntegrable hg.intervalIntegrable
    have hnonneg : 0 ≤ ∫ x in a..a + h, g x :=
      intervalIntegral.integral_nonneg_of_forall (by linarith) fun x => sub_nonneg.mpr (Chebyshev.theta_le_psi x)
    have hup : (∫ x in X..X + h, g x) ≤ h * g (2 * X) := by
      calc
        _ ≤ ∫ _x in X..X + h, g (2 * X) :=
          intervalIntegral.integral_mono_on (by linarith) hg.intervalIntegrable
            intervalIntegrable_const fun _ hx => hg (by linarith [hx.2])
        _ = _ := by rw [intervalIntegral.integral_const, smul_eq_mul]; ring
    linarith
  change (∫ x in a..X, d x ^ 2) ≤ M * (h * g (2 * X))
  calc
    _ ≤ ∫ x in a..X, M * d x :=
      intervalIntegral.integral_mono_on haX hd2 (hd.const_mul M) fun x hx => by
        rw [sq, mul_comm M]
        exact mul_le_mul_of_nonneg_left (hdM x hx) (hd0 x)
    _ = M * (∫ x in a..X, d x) := intervalIntegral.integral_const_mul _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left hmoment (mul_nonneg (by linarith) (log_nonneg (by linarith)))


private theorem eventually_log_rpow_le_rpow (D : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ X : ℝ in atTop, log X ^ D ≤ X ^ δ := by
  have h := (isLittleO_log_rpow_rpow_atTop D hδ).bound (c := 1) one_pos
  filter_upwards [h, tendsto_log_atTop.eventually_ge_atTop 1,
    eventually_ge_atTop (1 : ℝ)] with X hX hlog hX1
  simpa only [one_mul, Real.norm_of_nonneg (Real.rpow_nonneg (by linarith : 0 ≤ log X) _),
    Real.norm_of_nonneg (Real.rpow_nonneg (by linarith : 0 ≤ X) _)] using hX

private theorem log_two_mul_le {X : ℝ} (hX : 2 ≤ X) : log (2 * X) ≤ 2 * log X := by
  rw [Real.log_mul (by norm_num) (by linarith)]
  linarith [Real.log_le_log (by norm_num : 0 < (2 : ℝ)) hX]

/-- The prime power correction admits every fixed logarithmic saving. Saffari
and Vaughan, section 6, page 22. -/
theorem primePower_square_saving (A : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℝ in atTop, ∀ a h : ℝ, 0 ≤ a → a ≤ X → 1 ≤ h → h ≤ X →
      (∫ x in a..X, ((Chebyshev.psi (x + h) - Chebyshev.theta (x + h)) -
        (Chebyshev.psi x - Chebyshev.theta x)) ^ 2) ≤ C * h ^ 2 * X / log X ^ A := by
  obtain ⟨C, hC⟩ := Chebyshev.psi_sub_theta_le_mul_sqrt
  let K := max C 1
  have hK : 0 < K := zero_lt_one.trans_le (le_max_right _ _)
  refine ⟨8 * K, by positivity, ?_⟩
  filter_upwards [eventually_log_rpow_le_rpow (A + 1) (by norm_num : (0 : ℝ) < 1 / 2),
    eventually_ge_atTop (2 : ℝ), tendsto_log_atTop.eventually_ge_atTop 1] with
    X hlog hX hL a h ha haX hh hhX
  have hX0 : 0 < X := by linarith
  have hL0 : 0 < log X := by linarith
  have hL_A : 0 < log X ^ A := Real.rpow_pos_of_pos hL0 _
  have he : log X * log X ^ A ≤ √X := by
    rw [sqrt_eq_rpow]
    rw [Real.rpow_add hL0, Real.rpow_one, mul_comm] at hlog
    exact hlog
  have hsqrt : √(2 * X) ≤ 2 * √X := by
    rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
    exact mul_le_mul_of_nonneg_right (by norm_num [Real.sqrt_le_iff]) (Real.sqrt_nonneg _)
  have hg : Chebyshev.psi (2 * X) - Chebyshev.theta (2 * X) ≤ 2 * K * √X := by
    calc
      _ ≤ C * √(2 * X) := hC _
      _ ≤ K * √(2 * X) := mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.sqrt_nonneg _)
      _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_left hsqrt hK.le]
  have hfit : log X * √X ≤ X / log X ^ A := by
    rw [le_div_iff₀ hL_A]
    calc
      _ = (log X * log X ^ A) * √X := by ring
      _ ≤ √X * √X := mul_le_mul_of_nonneg_right he (Real.sqrt_nonneg _)
      _ = X := Real.mul_self_sqrt hX0.le
  calc
    _ ≤ ((h + 1) * log (2 * X)) * (h * (Chebyshev.psi (2 * X) - Chebyshev.theta (2 * X))) :=
      primePower_square_mean ha haX (by linarith) (by linarith) hhX
    _ ≤ (2 * h * (2 * log X)) * (h * (2 * K * √X)) := by
      gcongr
      · exact mul_nonneg (by linarith) (sub_nonneg.mpr (Chebyshev.theta_le_psi _))
      · exact log_nonneg (by linarith)
      · linarith
      · exact log_two_mul_le hX
    _ = (8 * K * h ^ 2) * (log X * √X) := by ring
    _ ≤ _ := by
      rw [mul_div_assoc]
      exact mul_le_mul_of_nonneg_left hfit (by positivity)

private theorem sq_of_mono_diff_intervalIntegrable {a b c : ℝ} {f g : ℝ → ℝ}
    (hab : a ≤ b) (hf : Monotone f) (hg : Monotone g) :
    IntervalIntegrable (fun x => (f x - g x - c) ^ 2) volume a b := by
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le hab]
  let M := |f a| + |f b| + |g a| + |g b| + |c|
  apply IntegrableOn.of_bound measure_Icc_lt_top
    (((hf.measurable.sub hg.measurable).sub_const c).pow_const 2).aestronglyMeasurable (M ^ 2)
  rw [ae_restrict_iff' measurableSet_Icc]
  refine Eventually.of_forall fun x hx => ?_
  have hx' : |f x - g x - c| ≤ M := by
    dsimp [M]
    rw [abs_le]
    constructor <;> linarith [hf hx.1, hf hx.2, hg hx.1, hg hx.2,
      neg_abs_le (f a), neg_abs_le (g a), neg_abs_le c,
      le_abs_self (f b), le_abs_self (g b), le_abs_self c,
      abs_nonneg (f a), abs_nonneg (f b), abs_nonneg (g a), abs_nonneg (g b)]
  change ‖(f x - g x - c) ^ 2‖ ≤ _
  rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs (f x - g x - c)]
  exact pow_le_pow_left₀ (abs_nonneg _) hx' 2

private theorem square_integral_three {a b E : ℝ} {f d z : ℝ → ℝ} (hab : a ≤ b)
    (hf : IntervalIntegrable (fun x => f x ^ 2) volume a b)
    (hd : IntervalIntegrable (fun x => d x ^ 2) volume a b)
    (hz : IntervalIntegrable (fun x => z x ^ 2) volume a b)
    (h : ∀ x ∈ Set.Icc a b, |f x| ≤ |d x| + z x + E) :
    (∫ x in a..b, f x ^ 2) ≤
      3 * (∫ x in a..b, d x ^ 2) + 3 * (∫ x in a..b, z x ^ 2) + 3 * ((b - a) * E ^ 2) := by
  calc
    _ ≤ ∫ x in a..b, 3 * d x ^ 2 + 3 * z x ^ 2 + 3 * E ^ 2 := by
      apply intervalIntegral.integral_mono_on hab hf
        (((hd.const_mul 3).add (hz.const_mul 3)).add intervalIntegrable_const)
      intro x hx
      have hsq := pow_le_pow_left₀ (abs_nonneg _) (h x hx) 2
      rw [sq_abs] at hsq
      have t := sq_abs (d x)
      nlinarith [sq_nonneg (|d x| - z x), sq_nonneg (|d x| - E), sq_nonneg (z x - E)]
    _ = _ := by
      rw [intervalIntegral.integral_add ((hd.const_mul 3).add (hz.const_mul 3))
        intervalIntegrable_const, intervalIntegral.integral_add (hd.const_mul 3) (hz.const_mul 3),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const, smul_eq_mul]
      ring

private theorem truncation_height (ε A b : ℝ) (hε : 0 < ε) (hA : 0 < A) (hb : 0 < b) :
    ∀ᶠ X : ℝ in atTop, 2 ≤ X ∧ 2 ≤ ε * X ∧ 1 ≤ log X ∧
      ∀ h : ℝ, X ^ ((1 : ℝ) / 6) * log X ^ (b + (A + 3)) ≤ h → h ≤ X →
        let T := (X / h) * log X ^ (A + 3)
        1 ≤ h ∧ 2 ≤ T ∧ T ≤ ε * X ∧ T ≤ X ^ ((5 : ℝ) / 6) / log X ^ b ∧
          ∀ u ∈ Set.Icc (ε * X) (2 * X),
            u * log u ^ 2 / T + log u ≤ 10 * h / log X ^ A := by
  have hp := tendsto_rpow_atTop (show (0 : ℝ) < 1 / 6 by norm_num)
  filter_upwards [eventually_ge_atTop (2 : ℝ), eventually_ge_atTop (2 / ε),
    tendsto_log_atTop.eventually_ge_atTop 2, hp.eventually_ge_atTop ε⁻¹,
    eventually_log_rpow_le_rpow (A + 1) (by norm_num : (0 : ℝ) < 1 / 6)] with
    X hX hεbound hL hεinv hsmall
  have hεX : 2 ≤ ε * X := by
    have := (div_le_iff₀ hε).mp hεbound
    linarith
  have hX0 : 0 < X := by linarith
  have hL0 : 0 < log X := by linarith
  have hL1 : 1 ≤ log X := by linarith
  refine ⟨hX, hεX, hL1, ?_⟩
  intro h hlo hhi
  let L := log X
  let T := X / h * L ^ (A + 3)
  have hLb : 1 ≤ L ^ b := Real.one_le_rpow hL1 hb.le
  have hLc : 2 ≤ L ^ (A + 3) := by
    calc
      2 ≤ L := hL
      _ = L ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
  have hH : X ^ ((1 : ℝ) / 6) * (L ^ b * L ^ (A + 3)) ≤ h := by
    rwa [← Real.rpow_add hL0]
  have hxh : X ^ ((1 : ℝ) / 6) ≤ h := by
    refine le_trans ?_ hH
    simpa only [mul_one] using mul_le_mul_of_nonneg_left
      (one_le_mul_of_one_le_of_one_le hLb (by linarith : 1 ≤ L ^ (A + 3)))
      (Real.rpow_nonneg hX0.le _)
  have hh1 : 1 ≤ h := (Real.one_le_rpow (by linarith) (by norm_num)).trans hxh
  have hh0 : 0 < h := by linarith
  have hT : 2 ≤ T := by
    have hratio : 1 ≤ X / h := (le_div_iff₀ hh0).mpr (by simpa using hhi)
    dsimp [T]
    simpa only [one_mul] using mul_le_mul hratio hLc (by norm_num) (by positivity : 0 ≤ X / h)
  have hpow : X ^ ((5 : ℝ) / 6) * X ^ ((1 : ℝ) / 6) = X := by
    rw [← Real.rpow_add hX0]
    norm_num
  have hcap : T ≤ X ^ ((5 : ℝ) / 6) / L ^ b := by
    rw [le_div_iff₀ (by linarith : 0 < L ^ b)]
    dsimp [T]
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_iff₀ hh0]
    calc
      _ = (X ^ ((5 : ℝ) / 6) * X ^ ((1 : ℝ) / 6)) * (L ^ b * L ^ (A + 3)) := by rw [hpow]; ring
      _ = X ^ ((5 : ℝ) / 6) * (X ^ ((1 : ℝ) / 6) * (L ^ b * L ^ (A + 3))) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hH (Real.rpow_nonneg hX0.le _)
  have hcap' : T ≤ ε * X := by
    calc
      T ≤ X ^ ((5 : ℝ) / 6) / L ^ b := hcap
      _ ≤ X ^ ((5 : ℝ) / 6) := div_le_self (Real.rpow_nonneg hX0.le _) hLb
      _ = ε * (X ^ ((5 : ℝ) / 6) * ε⁻¹) := by field_simp
      _ ≤ ε * (X ^ ((5 : ℝ) / 6) * X ^ ((1 : ℝ) / 6)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hεinv (Real.rpow_nonneg hX0.le _)) hε.le
      _ = ε * X := by rw [hpow]
  refine ⟨hh1, hT, hcap', hcap, ?_⟩
  intro u hu
  have hu2 := hεX.trans hu.1
  have hu0 : 0 < u := by linarith
  have hlu0 : 0 ≤ log u := log_nonneg (by linarith)
  have hlu : log u ≤ 2 * L :=
    (Real.log_le_log hu0 hu.2).trans (log_two_mul_le hX)
  have hlA : 0 < L ^ A := Real.rpow_pos_of_pos hL0 _
  have hT0 : 0 < T := by linarith
  have huv : u * log u ^ 2 ≤ 8 * X * L ^ 2 := by
    calc
      _ ≤ (2 * X) * (2 * L) ^ 2 :=
        mul_le_mul hu.2 (pow_le_pow_left₀ hlu0 hlu 2) (sq_nonneg _) (by positivity)
      _ = _ := by ring
  have hexp : L ^ 2 * L ^ A ≤ L ^ (A + 3) := by
    rw [← Real.rpow_natCast, ← Real.rpow_add hL0]
    exact Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num; linarith)
  have hfirst : 8 * X * L ^ 2 / T ≤ 8 * h / L ^ A := by
    rw [div_le_div_iff₀ hT0 hlA]
    calc
      _ = (8 * X) * (L ^ 2 * L ^ A) := by ring
      _ ≤ (8 * X) * L ^ (A + 3) := mul_le_mul_of_nonneg_left hexp (by positivity)
      _ = 8 * h * T := by dsimp [T]; field_simp
  have hlast : 2 * L ≤ 2 * h / L ^ A := by
    rw [le_div_iff₀ hlA]
    have hs : L ^ (A + 1) ≤ h := hsmall.trans hxh
    rw [Real.rpow_add hL0, Real.rpow_one] at hs
    nlinarith
  calc
    _ ≤ 8 * X * L ^ 2 / T + 2 * L := add_le_add (div_le_div_of_nonneg_right huv hT0.le) hlu
    _ ≤ 8 * h / L ^ A + 2 * h / L ^ A := add_le_add hfirst hlast
    _ = _ := by ring

/-- The closed-height rectangle of nontrivial zeta zeros. Davenport,
chapter 17, page 109, and Huxley page 164, display 1.4. -/
def svZeros (T : ℝ) : Set ℂ :=
  {ρ | riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧ |ρ.im| ≤ T}

/-- The analytic multiplicity of a zero. Davenport, chapter 17, page 109. -/
def svMult (ρ : ℂ) : ℕ := analyticOrderNatAt riemannZeta ρ

/-- The zeros in the bounded rectangle form a finite set. Davenport,
chapter 17, page 109, auxiliary finiteness. -/
private theorem svZeros_finite (T : ℝ) : (svZeros T).Finite := by
  have hrect := (IsCompact.reProdIm (isCompact_Icc : IsCompact (Set.Icc (0 : ℝ) 1))
    (isCompact_Icc : IsCompact (Set.Icc (-T) T))).inter_riemannZetaZeros_finite
  apply hrect.subset
  intro ρ hρ
  exact ⟨⟨⟨hρ.2.1.le, hρ.2.2.1.le⟩, abs_le.mp hρ.2.2.2⟩, hρ.1⟩

open LeanLab.LZPowersOfTwo.Burst8P2 (selbergJ)

/-- The multiplicity weighted zero sum in the truncated explicit formula.
Davenport, chapter 17, page 109. -/
def zeroCorrection (T x : ℝ) : ℂ :=
  ∑ ρ ∈ (svZeros_finite T).toFinset, (svMult ρ : ℂ) * (x : ℂ) ^ ρ / ρ

/-- The zero weight after the mean square estimate. The exponent matches the
factor in Saffari and Vaughan, section 6, page 21, display 6.13. -/
def zeroWeight (X T : ℝ) : ℝ :=
  ∑ ρ ∈ (svZeros_finite T).toFinset, (svMult ρ : ℝ) * X ^ (2 * (ρ.re - 1))

private theorem eventually_loglog_le_rpow (d k : ℝ) (hk : 0 < k) :
    ∀ᶠ X : ℝ in atTop, d * log (log X) ≤ k * log X ^ ((1 : ℝ) / 4) := by
  let K := max d 1
  have hK : 0 < K := zero_lt_one.trans_le (le_max_right _ _)
  have hl := (isLittleO_log_rpow_rpow_atTop 1 (by norm_num : (0 : ℝ) < 1 / 4)).bound
    (c := k / K) (div_pos hk hK)
  filter_upwards [tendsto_log_atTop.eventually hl,
    tendsto_log_atTop.eventually_ge_atTop 1] with X hlo hL
  have hL0 : 0 ≤ log X := by linarith
  have hLL0 := log_nonneg hL
  rw [Real.rpow_one, Real.norm_of_nonneg hLL0,
    Real.norm_of_nonneg (Real.rpow_nonneg hL0 _)] at hlo
  calc
    _ ≤ K * log (log X) := mul_le_mul_of_nonneg_right (le_max_left _ _) hLL0
    _ ≤ K * (k / K * log X ^ ((1 : ℝ) / 4)) := mul_le_mul_of_nonneg_left hlo hK.le
    _ = _ := by field_simp

private theorem density_exponent_bound (A D c : ℝ) (hA : 0 < A) (hD : 0 ≤ D)
    (hc : 0 < c) :
    ∀ᶠ X : ℝ in atTop, 2 ≤ X ∧ 1 ≤ log X ∧ ∀ T α : ℝ,
      2 ≤ T → T ≤ X ^ ((5 : ℝ) / 6) / log X ^ (3 * (A + D + 2)) →
      0 ≤ α → α ≤ 1 → c / log X ^ ((3 : ℝ) / 4) ≤ 1 - α →
        X ^ (2 * (α - 1)) *
          T ^ ((if α ≤ 5 / 6 then 12 / 5 else 2) * (1 - α)) * log T ^ D ≤
          1 / log X ^ (A + 2) := by
  filter_upwards [eventually_loglog_le_rpow (A + D + 2) (c / 3) (by positivity),
    eventually_ge_atTop (2 : ℝ), tendsto_log_atTop.eventually_ge_atTop 1] with
    X hfast hX hL
  refine ⟨hX, hL, ?_⟩
  intro T α hT hcap _ hα hgap
  let L := log X
  let B := 3 * (A + D + 2)
  have hB : 0 < B := by dsimp [B]; linarith
  have hX0 : 0 < X := by linarith
  have hT0 : 0 < T := by linarith
  have hL0 : 0 < L := by change 0 < log X; linarith
  have hlogT : 0 < log T := log_pos (by linarith)
  have hLL0 : 0 ≤ log L := log_nonneg hL
  have hlogcap : log T ≤ (5 / 6) * L - B * log L := by
    have hcap' := Real.log_le_log hT0 hcap
    rw [Real.log_div (Real.rpow_pos_of_pos hX0 _).ne' (Real.rpow_pos_of_pos hL0 _).ne',
      Real.log_rpow hX0, Real.log_rpow hL0] at hcap'
    exact hcap'
  have hlogT' : log T ≤ L := by
    exact hlogcap.trans (by nlinarith [mul_nonneg hB.le hLL0])
  have hDlog := mul_le_mul_of_nonneg_left (Real.log_le_log hlogT hlogT') hD
  have ht (r : ℝ) (hb : 2 * (α - 1) * L + (r * (1 - α)) * log T ≤
      -(A + D + 2) * log L) :
      X ^ (2 * (α - 1)) * T ^ (r * (1 - α)) * log T ^ D ≤ 1 / L ^ (A + 2) := by
    have hfirst : 0 < X ^ (2 * (α - 1)) := Real.rpow_pos_of_pos hX0 _
    have hsecond : 0 < T ^ (r * (1 - α)) := Real.rpow_pos_of_pos hT0 _
    have hthird : 0 < log T ^ D := Real.rpow_pos_of_pos hlogT _
    have hLexp : 0 < L ^ (A + 2) := Real.rpow_pos_of_pos hL0 _
    apply (Real.log_le_log_iff (by positivity) (div_pos one_pos hLexp)).mp
    rw [Real.log_mul (mul_pos hfirst hsecond).ne' hthird.ne',
      Real.log_mul hfirst.ne' hsecond.ne', Real.log_div one_ne_zero hLexp.ne',
      Real.log_one, Real.log_rpow hX0, Real.log_rpow hT0, Real.log_rpow hlogT,
      Real.log_rpow hL0]
    change 2 * (α - 1) * L + (r * (1 - α)) * log T + D * log (log T) ≤ _
    linarith
  by_cases hα' : α ≤ 5 / 6
  · rw [ite_eq_left hα']
    apply ht (12 / 5)
    have hcoef : A + D + 2 ≤ (12 / 5) * B * (1 - α) := by
      have hmul := mul_le_mul_of_nonneg_left (show (1 : ℝ) / 6 ≤ 1 - α by linarith)
        (show 0 ≤ (12 / 5) * B by positivity)
      dsimp [B] at hmul ⊢
      nlinarith
    have hmul := mul_le_mul_of_nonneg_left hlogcap
      (show 0 ≤ (12 / 5 : ℝ) * (1 - α) by positivity)
    have hcoef' := mul_le_mul_of_nonneg_right hcoef hLL0
    linarith only [hmul, hcoef']
  · rw [ite_eq_right hα']
    apply ht 2
    have hcap' : log T ≤ (5 / 6) * L := hlogcap.trans (by nlinarith [mul_nonneg hB.le hLL0])
    have hmul := mul_le_mul_of_nonneg_left hcap' (show 0 ≤ 2 * (1 - α) by positivity)
    have hscale : c / 3 * L ^ ((1 : ℝ) / 4) ≤ (1 - α) * L / 3 := by
      have hp : L ^ ((1 : ℝ) / 4) * L ^ ((3 : ℝ) / 4) = L := by
        rw [← Real.rpow_add hL0]
        norm_num
      have hd : 0 < L ^ ((3 : ℝ) / 4) := Real.rpow_pos_of_pos hL0 _
      have hg := mul_le_mul_of_nonneg_right hgap (show 0 ≤ L / 3 by positivity)
      change c / L ^ ((3 : ℝ) / 4) * (L / 3) ≤ _ at hg
      calc
        _ = c / L ^ ((3 : ℝ) / 4) * ((L ^ ((1 : ℝ) / 4) * L ^ ((3 : ℝ) / 4)) / 3) := by field_simp
        _ = c / L ^ ((3 : ℝ) / 4) * (L / 3) := by rw [hp]
        _ ≤ _ := by linarith
    change (A + D + 2) * log L ≤ c / 3 * L ^ ((1 : ℝ) / 4) at hfast
    linarith only [hmul, hfast, hscale]

/-- Multiplicity weighted count of zeros to the right of a real cutoff.
Huxley 1972 page 164, display 1.4. -/
def zeroCount (α T : ℝ) : ℝ :=
  ∑ ρ ∈ (svZeros_finite T).toFinset.filter (fun ρ => α ≤ ρ.re), (svMult ρ : ℝ)

/-- LEAF: CITED. Huxley 1972 page 165, display 1.10, with the count on
page 164, display 1.4. On the closed high real-part range, the weighted
count is bounded uniformly by the stated power of the height and log.
Use the zeta rectangle without either LPZ2007 encoding. -/
theorem huxley_near_one_density :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ α T : ℝ, 5 / 6 ≤ α → α ≤ 1 → 2 ≤ T →
      ∀ G : Finset ℂ,
        (∀ ρ ∈ G, riemannZeta ρ = 0 ∧ α ≤ ρ.re ∧ ρ.re ≤ 1 ∧ |ρ.im| ≤ T) →
        (∑ ρ ∈ G, (analyticOrderNatAt riemannZeta ρ : ℝ)) ≤
          C * T ^ (2 * (1 - α)) * Real.log T ^ 44 := by
  sorry

/-- LEAF: Huxley 1972 pages 164 to 165, displays 1.5 and 1.10.
The total zero count extends the lower density range below one half.
CONDITIONAL ON leaf_zero_density_all_moduli at modulus one and
huxley_near_one_density. -/
theorem two_range_zero_density :
    ∃ C D : ℝ, 0 < C ∧ 0 ≤ D ∧ ∀ T α : ℝ, 2 ≤ T → 0 ≤ α → α ≤ 1 →
      zeroCount α T ≤ C * T ^ ((if α ≤ 5 / 6 then 12 / 5 else 2) * (1 - α)) * log T ^ D := by
  obtain ⟨H, hH, htotal⟩ := LeanLab.PNTPort.Selberg.head_count
  obtain ⟨K, B, hK, _, hlow⟩ := LeanLab.Perelli1996.Decomp582a.leaf_zero_density_all_moduli
  obtain ⟨J, hJ, hhigh⟩ := huxley_near_one_density
  let M := H * 3 * (3 + 2 / log 2)
  let D := max B 44
  let P := M / log 2 ^ (D - 1)
  let Q := K / log 2 ^ (D - B)
  let R := J / log 2 ^ (D - 44)
  let C := P + Q + R
  have hlog2 : 0 < log 2 := log_pos (by norm_num)
  have hD44 : 44 ≤ D := le_max_right _ _
  have hDB : B ≤ D := le_max_left _ _
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hP : 0 ≤ P := by dsimp [P]; positivity
  have hQ : 0 < Q := by dsimp [Q]; positivity
  have hR : 0 ≤ R := by dsimp [R]; positivity
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C, D, hC, by linarith, fun T α hT _ hα => ?_⟩
  have hL := log_le_log (show 0 < (2 : ℝ) by norm_num) hT
  have hL0 := hlog2.trans_le hL
  have hmerge (a R b : ℝ) (ha : 0 ≤ a) (hR : 0 ≤ R) (hb : b ≤ D)
      (haC : a / log 2 ^ (D - b) ≤ C) : a * R * log T ^ b ≤ C * R * log T ^ D := by
    have hp := Real.rpow_le_rpow hlog2.le hL (sub_nonneg.mpr hb)
    have he : log T ^ b = log T ^ D / log T ^ (D - b) := by
      rw [← Real.rpow_sub hL0, sub_sub_cancel]
    calc
      _ = (a * R) * log T ^ D / log T ^ (D - b) := by rw [he]; ring
      _ ≤ (a * R) * log T ^ D / log 2 ^ (D - b) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hp
      _ = (a / log 2 ^ (D - b)) * R * log T ^ D := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right haC hR) (by positivity)
  let S := (svZeros_finite T).toFinset.filter (fun ρ => α ≤ ρ.re)
  by_cases hα₁ : α ≤ 5 / 6
  · rw [ite_eq_left hα₁]
    rcases le_or_gt (1 / 2 : ℝ) α with hα₂ | hα₂
    · have hc : zeroCount α T ≤ K * T ^ (12 / 5 * (1 - α)) * log T ^ B := by
        have hz := hlow 1 T α hT hα₂ hα (fun _ => S) fun χ ρ hρ => by
          obtain ⟨hmem, hre⟩ := Finset.mem_filter.mp hρ
          obtain ⟨hz, _, h1, him⟩ := (svZeros_finite T).mem_toFinset.mp hmem
          exact ⟨by simpa only [DirichletCharacter.LFunction_modOne_eq] using hz, hre, h1, him⟩
        have hs : zeroCount α T ≤ ∑ χ : DirichletCharacter ℂ 1,
            ∑ ρ ∈ S, (analyticOrderNatAt χ.LFunction ρ : ℝ) := by
          simpa only [zeroCount, S, svMult, DirichletCharacter.LFunction_modOne_eq] using
            (Finset.single_le_sum
              (f := fun χ : DirichletCharacter ℂ 1 =>
                ∑ ρ ∈ S, (analyticOrderNatAt χ.LFunction ρ : ℝ))
              (fun χ _ => Finset.sum_nonneg fun _ _ => by positivity)
              (Finset.mem_univ (1 : DirichletCharacter ℂ 1)))
        have hexp : 12 * (1 - α) / 5 = 12 / 5 * (1 - α) := by ring
        exact hs.trans (by simpa only [Nat.cast_one, one_mul, hexp] using hz)
      exact hc.trans (hmerge K _ B hK.le (by positivity) hDB (show Q ≤ C by dsimp [C]; linarith))
    · have htot : zeroCount α T ≤ H * (3 * T) * (log (3 * T) + 2) := by
        change (∑ ρ ∈ S, LeanLab.PNTPort.Selberg.mz ρ) ≤ _
        apply htotal (3 * T) (by linarith) S
        intro ρ hρ
        have hz := (svZeros_finite T).mem_toFinset.mp (Finset.mem_filter.mp hρ).1
        change (riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1) ∧ ‖ρ‖ ≤ 3 * T
        refine ⟨⟨hz.1, hz.2.1, hz.2.2.1⟩, (Complex.norm_le_abs_re_add_abs_im ρ).trans ?_⟩
        rw [abs_of_pos hz.2.1]
        linarith [hz.2.2.1, hz.2.2.2]
      have hlog3 : log (3 * T) + 2 ≤ (3 + 2 / log 2) * log T := by
        have h3 : log (3 : ℝ) ≤ 2 * log 2 := by
          have h := log_le_log (by norm_num : 0 < (3 : ℝ)) (show (3 : ℝ) ≤ 2 ^ 2 by norm_num)
          rw [Real.log_pow] at h
          exact h
        have h2 : (2 : ℝ) ≤ (2 / log 2) * log T := by
          calc
            2 = (2 / log 2) * log 2 := by field_simp
            _ ≤ _ := mul_le_mul_of_nonneg_left hL (by positivity)
        rw [Real.log_mul (by norm_num) (by linarith), add_mul]
        linarith
      have ht : T ≤ T ^ (12 / 5 * (1 - α)) := calc
        T = T ^ (1 : ℝ) := (Real.rpow_one _).symm
        _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
      calc
        _ ≤ H * (3 * T) * (log (3 * T) + 2) := htot
        _ ≤ H * (3 * T) * ((3 + 2 / log 2) * log T) :=
          mul_le_mul_of_nonneg_left hlog3 (by positivity)
        _ = M * T * log T := by dsimp [M]; ring
        _ ≤ M * T ^ (12 / 5 * (1 - α)) * log T :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht hM) hL0.le
        _ ≤ _ := by
          simpa only [Real.rpow_one] using
            hmerge M _ 1 hM (by positivity) (by linarith) (show P ≤ C by dsimp [C]; linarith)
  · rw [ite_eq_right hα₁]
    have hc : zeroCount α T ≤ J * T ^ (2 * (1 - α)) * log T ^ 44 := by
      apply hhigh α T (le_of_not_ge hα₁) hα hT S
      intro ρ hρ
      obtain ⟨hmem, hre⟩ := Finset.mem_filter.mp hρ
      have hz := (svZeros_finite T).mem_toFinset.mp hmem
      exact ⟨hz.1, hre, hz.2.2.1.le, hz.2.2.2⟩
    refine hc.trans ?_
    simpa only [Real.rpow_ofNat] using
      hmerge J _ 44 hJ (by positivity) hD44 (show R ≤ C by dsimp [C]; linarith)

/-- LEAF: Ford 2002, Theorem 5, and Saffari and Vaughan page 23, display 6.17.
Use a weaker width sufficient at the logarithmic endpoint.
CONDITIONAL ON leaf_wuHux_zero_free_large through the Cai split. -/
theorem zero_free_gap_at_height :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ X : ℝ in atTop, ∀ T : ℝ, T ≤ X →
      ∀ ρ ∈ (svZeros_finite T).toFinset, c / log X ^ ((3 : ℝ) / 4) ≤ 1 - ρ.re := by
  obtain ⟨c, hc, hzero⟩ := LeanLab.Cai2002.leaf_wuHux_zero_free_split
  refine ⟨c / 2 ^ ((3 : ℝ) / 4), by positivity, ?_⟩
  have hlarge : Tendsto (fun X : ℝ => 2 * log X) atTop atTop :=
    (tendsto_const_mul_atTop_of_pos (show 0 < (2 : ℝ) by norm_num)).2 tendsto_log_atTop
  have hlogbound := hlarge.eventually (eventually_log_rpow_le_rpow 1
    (by norm_num : (0 : ℝ) < 1 / 4))
  filter_upwards [hlogbound, eventually_ge_atTop (3 : ℝ)] with X hLL hX T hTX ρ hρ
  rw [Real.rpow_one] at hLL
  have hX0 : 0 < X := by linarith
  have hL0 : 0 < log X := log_pos (by linarith)
  obtain ⟨hζ, hre0, hre1, him⟩ := (svZeros_finite T).mem_toFinset.mp hρ
  let u := |ρ.im| + 3
  have hu : 0 < u := by dsimp [u]; positivity
  have hu3 : 3 ≤ u := by dsimp [u]; linarith [abs_nonneg ρ.im]
  have huX : u ≤ X ^ 2 := by
    dsimp [u]
    have hh := him.trans hTX
    nlinarith
  have hlog : log u ≤ 2 * log X := by
    have ht := log_le_log hu huX
    rw [Real.log_pow] at ht
    exact ht
  have hlog3 : 1 < log (3 : ℝ) :=
    (Real.lt_log_iff_exp_lt (by norm_num)).mpr Real.exp_one_lt_three
  have hlog1 : 1 < log u := hlog3.trans_le (log_le_log (by norm_num) hu3)
  have hlog0 : 0 < log u := by linarith
  have hloglog0 := log_pos hlog1
  have hloglog : log (log u) ≤ (2 * log X) ^ ((1 : ℝ) / 4) :=
    (log_le_log hlog0 hlog).trans hLL
  have hden0 : 0 < log u ^ ((2 : ℝ) / 3) * log (log u) ^ ((1 : ℝ) / 3) :=
    mul_pos (Real.rpow_pos_of_pos hlog0 _) (Real.rpow_pos_of_pos (log_pos hlog1) _)
  have hden : log u ^ ((2 : ℝ) / 3) * log (log u) ^ ((1 : ℝ) / 3) ≤
      2 ^ ((3 : ℝ) / 4) * log X ^ ((3 : ℝ) / 4) := calc
    _ ≤ (2 * log X) ^ ((2 : ℝ) / 3) * ((2 * log X) ^ ((1 : ℝ) / 4)) ^ ((1 : ℝ) / 3) :=
      mul_le_mul (Real.rpow_le_rpow hlog0.le hlog (by norm_num))
        (Real.rpow_le_rpow hloglog0.le hloglog (by norm_num)) (by positivity) (by positivity)
    _ = _ := by
      rw [← Real.rpow_mul (by positivity : 0 ≤ 2 * log X), ← Real.rpow_add (by positivity)]
      rw [show (2 : ℝ) / 3 + 1 / 4 * (1 / 3) = 3 / 4 by norm_num]
      exact Real.mul_rpow (by norm_num) hL0.le
  have hb := hzero ρ hζ hre0 hre1
  change ρ.re ≤ 1 - c / (log u ^ ((2 : ℝ) / 3) * log (log u) ^ ((1 : ℝ) / 3)) at hb
  rw [div_div]
  exact (div_le_div_of_nonneg_left hc.le hden0 hden).trans (by linarith)

/-- LEAF: Saffari and Vaughan, section 6, pages 23 to 24, displays 6.16 to 6.18.
The logarithmic endpoint follows by bounding each weighted cumulative count
and summing over real parts. CONDITIONAL ON two_range_zero_density and
zero_free_gap_at_height. -/
theorem weighted_zero_saving (A : ℝ) (hA : 0 < A) :
    ∃ B : ℝ, 0 < B ∧ ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℝ in atTop, ∀ T : ℝ,
      2 ≤ T → T ≤ X ^ ((5 : ℝ) / 6) / log X ^ B →
        zeroWeight X T ≤ C / log X ^ A := by
  obtain ⟨C, D, hC, hD, hcount⟩ := two_range_zero_density
  obtain ⟨c, hc, hgap⟩ := zero_free_gap_at_height
  let B := 3 * (A + D + 2)
  refine ⟨B, by dsimp [B]; linarith, 3 * exp 1 * C, by positivity, ?_⟩
  filter_upwards [density_exponent_bound A D c hA hD hc, hgap] with X hfac hgap T hT hcap
  obtain ⟨hX, hL, hfac⟩ := hfac
  have hX0 : 0 < X := by linarith
  have hX2 : 1 < X ^ 2 := by nlinarith
  have hTle : T ≤ X := by
    calc
      _ ≤ X ^ ((5 : ℝ) / 6) / log X ^ B := hcap
      _ ≤ X ^ ((5 : ℝ) / 6) := div_le_self (by positivity) (Real.one_le_rpow hL (by dsimp [B]; linarith))
      _ ≤ X ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
      _ = _ := Real.rpow_one _
  let S := (svZeros_finite T).toFinset
  have hco (α : ℝ) : (X ^ 2) ^ α = X ^ 2 * X ^ (2 * (α - 1)) := by
    rw [← Real.rpow_two X, ← Real.rpow_mul hX0.le, ← Real.rpow_add hX0]
    congr 1
    ring
  have hctl (α : ℝ) (ha : 0 ≤ α) (ha' : α ≤ 1) :
      X ^ (2 * (α - 1)) * zeroCount α T ≤ C / log X ^ (A + 2) := by
    by_cases hαgap : c / log X ^ ((3 : ℝ) / 4) ≤ 1 - α
    · calc
        _ ≤ X ^ (2 * (α - 1)) *
            (C * T ^ ((if α ≤ 5 / 6 then 12 / 5 else 2) * (1 - α)) * log T ^ D) :=
          mul_le_mul_of_nonneg_left (hcount T α hT ha ha') (by positivity)
        _ = C * (X ^ (2 * (α - 1)) * T ^ ((if α ≤ 5 / 6 then 12 / 5 else 2) * (1 - α)) *
            log T ^ D) := by ring
        _ ≤ C * (1 / log X ^ (A + 2)) := mul_le_mul_of_nonneg_left
          (hfac T α hT hcap ha ha' hαgap) hC.le
        _ = _ := by ring
    · have hempty : S.filter (fun ρ => α ≤ ρ.re) = ∅ := by
        refine Finset.eq_empty_iff_forall_notMem.mpr ?_
        intro ρ hρ
        have hρ' := Finset.mem_filter.mp hρ
        exact hαgap ((hgap T hTle ρ hρ'.1).trans (by linarith [hρ'.2]))
      change X ^ (2 * (α - 1)) *
        (∑ ρ ∈ S.filter (fun ρ => α ≤ ρ.re), (svMult ρ : ℝ)) ≤ _
      rw [hempty, Finset.sum_empty, mul_zero]
      positivity
  have hweighted := LeanLab.Halupczok2012.Feed1122SmallModuli.huxley_iwaniec_weighted_count
    S Complex.re (fun ρ => (svMult ρ : ℝ)) (X ^ 2) (X ^ 2 * (C / log X ^ (A + 2))) hX2
    (by positivity) (fun ρ hρ => by
      have hp := (svZeros_finite T).mem_toFinset.mp hρ
      exact ⟨hp.2.1.le, hp.2.2.1.le⟩) (fun _ _ => by positivity) (fun α hα hα' => by
      change (X ^ 2) ^ α * zeroCount α T ≤ _
      rw [hco, mul_assoc]
      exact mul_le_mul_of_nonneg_left (hctl α hα hα') (sq_nonneg _))
  have heq : (∑ ρ ∈ S, (svMult ρ : ℝ) * (X ^ 2) ^ ρ.re) = X ^ 2 * zeroWeight X T := by
    rw [zeroWeight, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro ρ _
    rw [hco]
    ring
  rw [heq] at hweighted
  have hdiv : zeroWeight X T ≤ (log (X ^ 2) + 1) * exp 1 * (C / log X ^ (A + 2)) := by
    apply (le_of_mul_le_mul_left ?_ (by positivity : 0 < X ^ 2))
    exact hweighted.trans_eq (by ring)
  have hlog : log (X ^ 2) + 1 ≤ 3 * log X ^ 2 := by
    rw [Real.log_pow]
    push_cast
    nlinarith
  calc
    _ ≤ (log (X ^ 2) + 1) * exp 1 * (C / log X ^ (A + 2)) := hdiv
    _ ≤ (3 * log X ^ 2) * exp 1 * (C / log X ^ (A + 2)) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hlog (by positivity)) (by positivity)
    _ = _ := by
      rw [Real.rpow_add (by linarith : 0 < log X), Real.rpow_two]
      field_simp

/-- LEAF: Davenport, chapter 17, page 109, displays 9 and 10. The uniform
truncated explicit formula. This is the same estimate as the lab's DERZ1997
explicit_formula_zeta_split, stated here to keep its larger dependency chain
out of the endpoint split. CITED. -/
theorem truncated_psi_formula {u T : ℝ} (hu : 2 ≤ u) (hT : 2 ≤ T) (hTu : T ≤ u) :
    ‖(Chebyshev.psi u : ℂ) - u + zeroCorrection T u‖ ≤
      1000 * (u * log u ^ 2 / T + log u) := by
  sorry

private theorem zeroCorrection_continuous (T : ℝ) : Continuous (zeroCorrection T) := by
  unfold zeroCorrection
  apply continuous_finsetSum
  intro ρ hρ
  have hβ := ((svZeros_finite T).mem_toFinset.mp hρ).2.1
  exact (Complex.continuous_ofReal_cpow_const hβ).const_mul (svMult ρ : ℂ) |>.div_const ρ

private theorem sliding_integral_square_le {a b h : ℝ} {g G : ℝ → ℂ}
    (hab : a ≤ b) (hh : 0 ≤ h) (hg : ContinuousOn g (Set.Icc a (b + h)))
    (hG : Continuous G)
    (hFTC : ∀ x ∈ Set.Icc a b, G (x + h) - G x = ∫ t in x..x + h, g t) :
    (∫ x in a..b, ‖G (x + h) - G x‖ ^ 2) ≤
      h ^ 2 * ∫ t in a..b + h, ‖g t‖ ^ 2 := by
  let F := fun p : ℝ × ℝ => ‖g (p.1 + p.2)‖ ^ 2
  let μ := volume.restrict (Set.Ioc a b)
  let ν := volume.restrict (Set.Ioc 0 h)
  have hF : Integrable F (μ.prod ν) := by
    dsimp [μ, ν]
    rw [Measure.prod_restrict]
    have hc : ContinuousOn F (Set.Icc a b ×ˢ Set.Icc 0 h) := by
      refine (hg.comp (continuous_fst.add continuous_snd).continuousOn ?_).norm.pow 2
      intro p hp
      change p.1 + p.2 ∈ Set.Icc a (b + h)
      exact ⟨by linarith [hp.1.1, hp.2.1], by linarith [hp.1.2, hp.2.2]⟩
    exact (hc.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)
  let q := fun t : ℝ => ‖g t‖ ^ 2
  have hq := (hg.norm.pow 2).intervalIntegrable_of_Icc (μ := volume) (a := a) (b := b + h) (by linarith)
  have hsq : ∀ᵐ x ∂μ, ‖G (x + h) - G x‖ ^ 2 ≤ h * ∫ v, F (x, v) ∂ν := by
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioc (a := a) (b := b))] with x hx
    have hx' : x ∈ Set.Icc a b := Set.Ioc_subset_Icc_self hx
    have hcont : ContinuousOn g (Set.Icc x (x + h)) :=
      hg.mono (Set.Icc_subset_Icc hx'.1 (by linarith [hx'.2]))
    obtain ⟨M, hM⟩ := isCompact_Icc.bddAbove_image hcont.norm
    have hLp : MemLp g 2 (volume.restrict (Set.Ioc x (x + h))) := by
      apply MemLp.of_bound ((hcont.integrableOn_compact isCompact_Icc).mono_set
        Set.Ioc_subset_Icc_self).aestronglyMeasurable M
      filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioc (a := x) (b := x + h))] with t ht
      exact hM (Set.mem_image_of_mem _ (Set.Ioc_subset_Icc_self ht))
    have hc := LeanLab.GoldbachAverage.WindowCauchy444.norm_integral_square_le g x (x + h)
      (by linarith) hLp
    rw [hFTC x hx']
    have hshift := intervalIntegral.integral_comp_add_left (a := 0) (b := h) q x
    rw [add_zero, intervalIntegral.integral_of_le hh] at hshift
    have heq : (∫ v, F (x, v) ∂ν) = ∫ t in x..x + h, q t := hshift
    simpa only [heq, add_sub_cancel_left] using hc
  have hi : Integrable (fun x => ‖G (x + h) - G x‖ ^ 2) μ :=
    (((hG.comp (continuous_id.add continuous_const)).sub hG).norm.pow 2).continuousOn.integrableOn_compact
      (K := Set.Icc a b) isCompact_Icc |>.mono_set Set.Ioc_subset_Icc_self
  have hcompare : (∫ v, (∫ x, F (x, v) ∂μ) ∂ν) ≤ h * ∫ t in a..b + h, q t := by
    calc
      _ ≤ ∫ _v, (∫ t in a..b + h, q t) ∂ν := by
        apply integral_mono_ae hF.integral_prod_right (integrable_const _)
        filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioc (a := 0) (b := h))] with v hv
        have hshift := intervalIntegral.integral_comp_add_right (a := a) (b := b) q v
        rw [intervalIntegral.integral_of_le hab] at hshift
        change (∫ x in Set.Ioc a b, q (x + v)) ≤ _
        rw [hshift]
        exact intervalIntegral.integral_mono_interval (by linarith [hv.1])
          (by linarith) (by linarith [hv.2])
          (Eventually.of_forall (fun _ => sq_nonneg _)) hq
      _ = _ := by
        change (∫ _v in Set.Ioc 0 h, (∫ t in a..b + h, q t)) = _
        rw [← intervalIntegral.integral_of_le hh, intervalIntegral.integral_const, smul_eq_mul, sub_zero]
  rw [intervalIntegral.integral_of_le hab]
  calc
    _ ≤ ∫ x, h * (∫ v, F (x, v) ∂ν) ∂μ :=
      integral_mono_ae hi (hF.integral_prod_left.const_mul h) hsq
    _ = h * (∫ v, (∫ x, F (x, v) ∂μ) ∂ν) := by
      rw [integral_const_mul, integral_integral_swap hF]
    _ ≤ h * (h * ∫ t in a..b + h, q t) := mul_le_mul_of_nonneg_left hcompare hh
    _ = _ := by ring

/-- The finite zero derivative field on positive reals. Saffari and Vaughan,
section 6, pages 20 to 22, finite additive version of display 6.8. -/
def zeroField (T x : ℝ) : ℂ :=
  ∑ ρ ∈ (svZeros_finite T).toFinset, (svMult ρ : ℂ) * (x : ℂ) ^ (ρ - 1)

private theorem zeroCorrection_hasDerivAt {T x : ℝ} (hx : 0 < x) :
    HasDerivAt (zeroCorrection T) (zeroField T x) x := by
  unfold zeroCorrection zeroField
  apply HasDerivAt.fun_sum
  intro ρ hρ
  have hβ : 0 < ρ.re := ((svZeros_finite T).mem_toFinset.mp hρ).2.1
  have hρ0 : ρ ≠ 0 := by
    intro h
    simp [h] at hβ
  have h := ((hasDerivAt_ofReal_cpow_const hx.ne' hρ0).const_mul
    (svMult ρ : ℂ)).div_const ρ
  convert h using 1
  field_simp

private theorem gaussian_modes_bound {ι : Type*} (S : Finset ι) (a v : ι → ℂ)
    (hv : ∀ i ∈ S, |(v i).re| ≤ 1 / 2) :
    Integrable (fun u : ℝ => ‖∑ i ∈ S, a i * Complex.exp (v i * u)‖ ^ 2 * Real.exp (-(u ^ 2) / 2)) ∧
    (∫ u : ℝ, ‖∑ i ∈ S, a i * Complex.exp (v i * u)‖ ^ 2 * Real.exp (-(u ^ 2) / 2)) ≤
      ‖((Real.pi : ℂ) / (1 / 2 : ℂ)) ^ (1 / 2 : ℂ)‖ * Real.exp (1 / 2) *
        ∑ i ∈ S, ∑ j ∈ S,
          ‖a i‖ * ‖a j‖ * Real.exp (-((v i).im - (v j).im) ^ 2 / 2) := by
  let K : ℂ := ((Real.pi : ℂ) / (1 / 2 : ℂ)) ^ (1 / 2 : ℂ)
  let w (i j : ι) := v i + starRingEnd ℂ (v j)
  let Q (i j : ι) (u : ℝ) :=
    a i * starRingEnd ℂ (a j) * Complex.exp (-(1 / 2 : ℂ) * (u : ℂ) ^ 2 + w i j * u + 0)
  have hneg : (-(1 / 2 : ℂ)).re < 0 := by norm_num
  have hint (i j : ι) : Integrable (Q i j) :=
    (integrable_cexp_quadratic' hneg (w i j) 0).const_mul _
  have hterm (i j : ι) : (∫ u, Q i j u) =
      a i * starRingEnd ℂ (a j) * (K * Complex.exp ((w i j) ^ 2 / 2)) := by
    dsimp [Q]
    rw [integral_const_mul, integral_cexp_quadratic hneg, neg_neg]
    congr 3
    ring
  have hpoint (u : ℝ) :
      ((‖∑ i ∈ S, a i * Complex.exp (v i * u)‖ ^ 2 * Real.exp (-(u ^ 2) / 2) : ℝ) : ℂ) =
        ∑ i ∈ S, ∑ j ∈ S, Q i j u := by
    rw [Complex.ofReal_mul, Complex.ofReal_pow, ← Complex.mul_conj', map_sum,
      Finset.sum_mul_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i hi
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j hj
    rw [map_mul, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.ofReal_exp]
    dsimp [Q, w]
    have he : -(1 / 2 : ℂ) * (u : ℂ) ^ 2 + (v i + starRingEnd ℂ (v j)) * u + 0 =
        v i * u + starRingEnd ℂ (v j) * u + (((-(u ^ 2) / 2) : ℝ) : ℂ) := by
      push_cast
      ring
    rw [he, Complex.exp_add, Complex.exp_add]
    ring
  have hIC : Integrable (fun u : ℝ => ((‖∑ i ∈ S, a i * Complex.exp (v i * u)‖ ^ 2 *
      Real.exp (-(u ^ 2) / 2) : ℝ) : ℂ)) := by
    simp_rw [hpoint]
    exact integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hint i j
  refine ⟨hIC.re.congr (ae_of_all _ fun _ => rfl), ?_⟩
  have hc : ((∫ u : ℝ, ‖∑ i ∈ S, a i * Complex.exp (v i * u)‖ ^ 2 *
        Real.exp (-(u ^ 2) / 2) : ℝ) : ℂ) =
      ∑ i ∈ S, ∑ j ∈ S, a i * starRingEnd ℂ (a j) * (K * Complex.exp ((w i j) ^ 2 / 2)) := by
    rw [← integral_complex_ofReal]
    simp_rw [hpoint]
    rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hint i j]
    apply sum_congr rfl
    intro i _
    rw [integral_finsetSum _ fun j _ => hint i j]
    exact sum_congr rfl fun j _ => hterm i j
  have hexp_le (i j : ι) (hi : i ∈ S) (hj : j ∈ S) :
      ‖Complex.exp ((w i j) ^ 2 / 2)‖ ≤
        Real.exp (1 / 2) * Real.exp (-((v i).im - (v j).im) ^ 2 / 2) := by
    have hw_re : |(w i j).re| ≤ 1 := by
      dsimp [w]
      exact (abs_add_le _ _).trans (by linarith [hv i hi, hv j hj])
    have hr : (w i j).re ^ 2 ≤ 1 := by
      simpa only [sq_abs, one_pow] using pow_le_pow_left₀ (abs_nonneg _) hw_re 2
    have hw_im : (w i j).im = (v i).im - (v j).im := by
      simp [w, Complex.add_im, sub_eq_add_neg]
    rw [Complex.norm_exp, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    calc
      _ = ((w i j).re ^ 2 - (w i j).im ^ 2) / 2 := by
        rw [show (w i j) ^ 2 / 2 = (w i j) ^ 2 * ((1 / 2 : ℝ) : ℂ) by push_cast; ring]
        simp [Complex.mul_re, pow_two]
        ring
      _ ≤ _ := by rw [hw_im]; linarith
  calc
    _ ≤ ‖((∫ u : ℝ, ‖∑ i ∈ S, a i * Complex.exp (v i * u)‖ ^ 2 *
          Real.exp (-(u ^ 2) / 2) : ℝ) : ℂ)‖ := by
        rw [Complex.norm_real, Real.norm_eq_abs]
        exact le_abs_self _
    _ = ‖∑ i ∈ S, ∑ j ∈ S, a i * starRingEnd ℂ (a j) * (K * Complex.exp ((w i j) ^ 2 / 2))‖ :=
      congrArg norm hc
    _ ≤ ∑ i ∈ S, ∑ j ∈ S, (‖K‖ * Real.exp (1 / 2)) *
        (‖a i‖ * ‖a j‖ * Real.exp (-((v i).im - (v j).im) ^ 2 / 2)) := by
      apply (norm_sum_le _ _).trans
      apply sum_le_sum
      intro i hi
      apply (norm_sum_le _ _).trans
      apply sum_le_sum
      intro j hj
      rw [norm_mul, norm_mul, norm_mul, Complex.norm_conj]
      have hb := mul_le_mul_of_nonneg_left (hexp_le i j hi hj) (norm_nonneg K)
      calc
        _ ≤ (‖a i‖ * ‖a j‖) *
            (‖K‖ * (Real.exp (1 / 2) * Real.exp (-((v i).im - (v j).im) ^ 2 / 2))) :=
          mul_le_mul_of_nonneg_left hb (by positivity)
        _ = _ := by ring
    _ = _ := by simp_rw [Finset.mul_sum]; rfl

private theorem symmetric_weight_sum {ι : Type*} (S : Finset ι) (m b : ι → ℝ) (K : ι → ι → ℝ)
    (hm : ∀ i ∈ S, 0 ≤ m i) (hK : ∀ i j, 0 ≤ K i j) (hsym : ∀ i j, K i j = K j i) :
    (∑ i ∈ S, ∑ j ∈ S, (m i * b i) * (m j * b j) * K i j) ≤
      ∑ i ∈ S, m i * b i ^ 2 * ∑ j ∈ S, m j * K i j := by
  let F (i j : ι) := m i * b i ^ 2 * (m j * K i j)
  have hpoint (i j : ι) (hi : i ∈ S) (hj : j ∈ S) :
      (m i * b i) * (m j * b j) * K i j ≤ (F i j + F j i) / 2 := by
    have h := mul_nonneg (mul_nonneg (hm i hi) (hm j hj)) (hK i j)
    calc
      _ = (m i * m j * K i j) * (b i * b j) := by ring
      _ ≤ (m i * m j * K i j) * ((b i ^ 2 + b j ^ 2) / 2) :=
        mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (b i - b j)]) h
      _ = _ := by dsimp [F]; rw [hsym j i]; ring
  have hswap : ∑ i ∈ S, ∑ j ∈ S, F j i = ∑ i ∈ S, ∑ j ∈ S, F i j := Finset.sum_comm
  calc
    _ ≤ ∑ i ∈ S, ∑ j ∈ S, (F i j + F j i) / 2 :=
      Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun j hj => hpoint i j hi hj
    _ = ((∑ i ∈ S, ∑ j ∈ S, F i j) + ∑ i ∈ S, ∑ j ∈ S, F j i) / 2 := by
      rw [← Finset.sum_add_distrib, Finset.sum_div]
      exact Finset.sum_congr rfl fun i _ => by rw [← Finset.sum_add_distrib, Finset.sum_div]
    _ = _ := by
      rw [hswap, add_self_div_two]
      apply Finset.sum_congr rfl
      intro i _
      unfold F
      rw [Finset.mul_sum]

private theorem gaussian_zero_rows :
    ∃ B : ℝ, 0 < B ∧ ∀ T t : ℝ, 2 ≤ T → |t| ≤ T →
      (∑ ρ ∈ (svZeros_finite T).toFinset,
        (svMult ρ : ℝ) * exp (-(t - ρ.im) ^ 2 / 2)) ≤ B * log T := by
  obtain ⟨C, hC, hlarge⟩ := LeanLab.PNTPort.Gallagher.gauss_zero_sum
  let S₀ := (svZeros_finite 4).toFinset
  let M : ℝ := ∑ ρ ∈ S₀, (svMult ρ : ℝ)
  have hM : 0 ≤ M := Finset.sum_nonneg fun _ _ => by positivity
  have hlog2 : 0 < log 2 := log_pos (by norm_num)
  refine ⟨3 * C + M / log 2, by positivity, fun T t hT ht => ?_⟩
  let S := (svZeros_finite T).toFinset
  let G (ρ : ℂ) := (svMult ρ : ℝ) * exp (-(t - ρ.im) ^ 2 / 2)
  let P (ρ : ℂ) := 4 ≤ |ρ.im|
  have hlog := Real.log_le_log (show 0 < (2 : ℝ) by norm_num) hT
  have hhigh : (∑ ρ ∈ S.filter P, G ρ) ≤ 3 * C * log T := by
    have hc := hlarge t (S.filter P) fun ρ hρ =>
      ⟨((svZeros_finite T).mem_toFinset.mp (Finset.mem_filter.mp hρ).1).1, (Finset.mem_filter.mp hρ).2⟩
    have hl : log (|t| + 4) ≤ 3 * log T := by
      calc
        _ ≤ log (4 * T) := Real.log_le_log (by positivity) (by linarith)
        _ = 2 * log 2 + log T := by
          rw [Real.log_mul (by norm_num) (by linarith), show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
          norm_num
        _ ≤ _ := by linarith
    exact hc.trans ((mul_le_mul_of_nonneg_left hl hC.le).trans_eq (by ring))
  have hlow : (∑ ρ ∈ S.filter (fun ρ => ¬ P ρ), G ρ) ≤ M := by
    calc
      _ ≤ ∑ ρ ∈ S.filter (fun ρ => ¬ P ρ), (svMult ρ : ℝ) := by
        apply Finset.sum_le_sum
        intro ρ hρ
        exact mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg (t - ρ.im)]))
      _ ≤ _ := by
        apply Finset.sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => by positivity)
        intro ρ hρ
        have hf := Finset.mem_filter.mp hρ
        have hp := (svZeros_finite T).mem_toFinset.mp hf.1
        exact (svZeros_finite 4).mem_toFinset.mpr ⟨hp.1, hp.2.1, hp.2.2.1, (lt_of_not_ge hf.2).le⟩
  change (∑ ρ ∈ S, G ρ) ≤ _
  rw [← Finset.sum_filter_add_sum_filter_not S P]
  have hlow' : M ≤ M / log 2 * log T := by
    calc
      M = M / log 2 * log 2 := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left hlog (div_nonneg hM hlog2.le)
  rw [add_mul]
  exact add_le_add hhigh (hlow.trans hlow')

/-- LEAF: Saffari and Vaughan, section 6, pages 20 to 22, displays 6.8 to 6.13.
The finite zero-field mean square follows from the Gaussian pair integral
and the multiplicity weighted local zero count. -/
theorem zero_field_square_mean (ε : ℝ) (hε : 0 < ε) (hε' : ε < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ X T : ℝ, 0 < X → 2 ≤ T →
      (∫ t in (ε * X)..(2 * X), ‖zeroField T t‖ ^ 2) ≤
        C * X * log T ^ 2 * zeroWeight X T := by
  obtain ⟨B, hB, hrows⟩ := gaussian_zero_rows
  let M := |log ε| + |log (2 : ℝ)|
  let K := ‖((Real.pi : ℂ) / (1 / 2 : ℂ)) ^ (1 / 2 : ℂ)‖ * exp (1 / 2)
  let C := exp (M ^ 2 / 2) * K * B / log 2
  have hK : 0 ≤ K := by positivity
  have hC : 0 ≤ C := div_nonneg (by positivity) (log_nonneg (by norm_num))
  refine ⟨C + 1, by linarith, fun X T hX hT => ?_⟩
  let S := (svZeros_finite T).toFinset
  let m (ρ : ℂ) : ℝ := svMult ρ
  let u (ρ : ℂ) : ℂ := (X : ℂ) ^ (ρ - 1)
  let v (ρ : ℂ) : ℂ := ρ - 1 / 2
  let G (t : ℝ) := ∑ ρ ∈ S, (m ρ : ℂ) * u ρ * Complex.exp (v ρ * t)
  have hg : Continuous G := by
    unfold G
    apply continuous_finsetSum
    intro ρ _
    fun_prop
  have hstrip (ρ : ℂ) (hρ : ρ ∈ S) : |(v ρ).re| ≤ 1 / 2 := by
    have h := (svZeros_finite T).mem_toFinset.mp hρ
    dsimp [v]
    rw [abs_le]
    constructor <;> norm_num <;> linarith [h.2.1, h.2.2.1]
  obtain ⟨hIg, hgauss⟩ := gaussian_modes_bound S (fun ρ => (m ρ : ℂ) * u ρ) v hstrip
  have him (ρ : ℂ) : (v ρ).im = ρ.im := by simp [v]
  have hm (ρ : ℂ) : 0 ≤ m ρ := by positivity
  have hmnorm (ρ : ℂ) : ‖(m ρ : ℂ) * u ρ‖ = m ρ * ‖u ρ‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hm ρ)]
  let W (i j : ℂ) := exp (-((i.im - j.im) ^ 2) / 2)
  have hgauss' : (∫ t : ℝ, ‖G t‖ ^ 2 * exp (-(t ^ 2) / 2)) ≤
      K * (B * log T) * zeroWeight X T := by
    simp_rw [him, hmnorm] at hgauss
    refine hgauss.trans ?_
    apply le_trans (mul_le_mul_of_nonneg_left
      (symmetric_weight_sum S m (fun ρ => ‖u ρ‖) W (fun ρ _ => hm ρ) (fun _ _ => by positivity)
        (fun i j => by dsimp [W]; congr 1; ring)) hK)
    have hinner (ρ : ℂ) (hρ : ρ ∈ S) :
        ∑ σ ∈ S, m σ * W ρ σ ≤ B * log T :=
      hrows T ρ.im hT ((svZeros_finite T).mem_toFinset.mp hρ).2.2.2
    have hnorm (ρ : ℂ) : ‖u ρ‖ ^ 2 = X ^ (2 * (ρ.re - 1)) := by
      dsimp [u]
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hX, ← Real.rpow_two, ← Real.rpow_mul hX.le,
        Complex.sub_re, Complex.one_re, mul_comm]
    calc
      K * (∑ ρ ∈ S, m ρ * ‖u ρ‖ ^ 2 * ∑ σ ∈ S, m σ * W ρ σ) ≤
          K * ((B * log T) * zeroWeight X T) := by
        apply mul_le_mul_of_nonneg_left _ hK
        rw [zeroWeight, mul_sum]
        apply Finset.sum_le_sum
        intro ρ hρ
        rw [hnorm, mul_comm (B * log T)]
        exact mul_le_mul_of_nonneg_left (hinner ρ hρ) (by positivity)
      _ = _ := by ring
  have hG (t : ℝ) : G t = (exp (t / 2) : ℂ) * zeroField T (X * exp t) := by
    dsimp [G, zeroField]
    rw [mul_sum]
    apply sum_congr rfl
    intro ρ _
    have hpow : ((exp t : ℝ) : ℂ) ^ (ρ - 1) = Complex.exp ((ρ - 1) * t) := by
      rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (exp_pos t).ne'),
        ← Complex.ofReal_log (exp_nonneg _), Real.log_exp, mul_comm]
    rw [Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg hX.le (exp_nonneg _) _, hpow,
      Complex.ofReal_exp]
    dsimp [m, u]
    have he : v ρ * t = ((t / 2 : ℝ) : ℂ) + (ρ - 1) * t := by dsimp [v]; push_cast; ring
    rw [he, Complex.exp_add]
    ring
  have hGa : (∫ t in (ε * X)..(2 * X), ‖zeroField T t‖ ^ 2) =
      X * ∫ t in (log ε)..(log 2), ‖G t‖ ^ 2 := by
    let f (t : ℝ) := X * exp t
    have hbounds : log ε ≤ log 2 := log_le_log hε (by linarith)
    have hεa : f (log ε) = ε * X := by dsimp [f]; rw [Real.exp_log hε]; ring
    have h2b : f (log 2) = 2 * X := by dsimp [f]; rw [Real.exp_log (by norm_num)]; ring
    have hf (t : ℝ) : HasDerivAt f (f t) t := (Real.hasDerivAt_exp t).const_mul X
    have hfcont : Continuous f := continuous_const.mul Real.continuous_exp
    have hmaps : Set.MapsTo f (Set.uIcc (log ε) (log 2)) (Set.Icc (ε * X) (2 * X)) := by
      rw [Set.uIcc_of_le hbounds]
      have hmono : Monotone f := fun a b h => mul_le_mul_of_nonneg_left (exp_le_exp.mpr h) hX.le
      intro t ht
      exact ⟨hεa ▸ hmono ht.1, h2b ▸ hmono ht.2⟩
    have hfc : ContinuousOn (zeroField T) (Set.Icc (ε * X) (2 * X)) := by
      unfold zeroField
      apply continuousOn_finsetSum
      intro ρ hρ y hy
      exact ((Complex.continuousAt_ofReal_cpow_const y (ρ - 1)
        (Or.inr ((mul_pos hε hX).trans_le hy.1).ne')).const_mul (svMult ρ : ℂ)).continuousWithinAt
    have hh := intervalIntegral.integral_comp_mul_deriv'
      (fun t _ => hf t) hfcont.continuousOn ((hfc.norm.pow 2).mono hmaps.image_subset)
    change (∫ t in log ε..log 2, ‖zeroField T (f t)‖ ^ 2 * f t) =
      (∫ t in f (log ε)..f (log 2), ‖zeroField T t‖ ^ 2) at hh
    rw [hεa, h2b] at hh
    rw [← hh, ← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro t _
    change ‖zeroField T (f t)‖ ^ 2 * f t = X * ‖G t‖ ^ 2
    rw [hG t, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (exp_pos _),
      mul_pow, ← Real.exp_nat_mul]
    rw [show ((2 : ℕ) : ℝ) * (t / 2) = t by push_cast; ring]
    dsimp [f, Function.comp_def]
    ring
  have hlocal : (∫ t in log ε..log 2, ‖G t‖ ^ 2) ≤
      exp (M ^ 2 / 2) * ∫ t : ℝ, ‖G t‖ ^ 2 * exp (-(t ^ 2) / 2) := by
    have hbounds : log ε ≤ log 2 := log_le_log hε (by linarith)
    have hcont : Continuous (fun t : ℝ => ‖G t‖ ^ 2 * exp (-(t ^ 2) / 2)) := by
      apply (hg.norm.pow 2).mul
      fun_prop
    calc
      _ ≤ ∫ t in log ε..log 2, exp (M ^ 2 / 2) * (‖G t‖ ^ 2 * exp (-(t ^ 2) / 2)) := by
        apply intervalIntegral.integral_mono_on hbounds ((hg.norm.pow 2).intervalIntegrable _ _)
          ((hcont.intervalIntegrable _ _).const_mul _)
        intro t ht
        have htM : |t| ≤ M := by
          dsimp [M]
          rw [abs_le]
          constructor <;> linarith [ht.1, ht.2, le_abs_self (log (2 : ℝ)), neg_abs_le (log ε),
            abs_nonneg (log (2 : ℝ)), abs_nonneg (log ε)]
        have htsq : t ^ 2 ≤ M ^ 2 := by
          simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) htM 2
        rw [show exp (M ^ 2 / 2) * (‖G t‖ ^ 2 * exp (-(t ^ 2) / 2)) =
            ‖G t‖ ^ 2 * exp (M ^ 2 / 2 - t ^ 2 / 2) by rw [sub_eq_add_neg, Real.exp_add]; ring]
        exact le_mul_of_one_le_right (sq_nonneg _) (Real.one_le_exp (by linarith))
      _ ≤ _ := by
        rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le hbounds]
        exact mul_le_mul_of_nonneg_left
          (setIntegral_le_integral hIg (Eventually.of_forall (fun _ => by positivity))) (by positivity)
  have hZT : 0 ≤ zeroWeight X T := Finset.sum_nonneg fun ρ _ => by positivity
  have hlog2 : 0 < log 2 := log_pos (by norm_num)
  have hlog := log_le_log (show 0 < (2 : ℝ) by norm_num) hT
  have hlog' : log T ≤ log T ^ 2 / log 2 := by
    rw [le_div_iff₀ hlog2]
    nlinarith [mul_le_mul_of_nonneg_left hlog (hlog2.le.trans hlog)]
  rw [hGa]
  calc
    _ ≤ X * (exp (M ^ 2 / 2) * (K * (B * log T) * zeroWeight X T)) :=
      mul_le_mul_of_nonneg_left (hlocal.trans (mul_le_mul_of_nonneg_left hgauss' (by positivity))) hX.le
    _ ≤ X * (exp (M ^ 2 / 2) * (K * (B * (log T ^ 2 / log 2)) * zeroWeight X T)) := by
      gcongr
    _ = C * X * log T ^ 2 * zeroWeight X T := by dsimp [C]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) hX.le) (sq_nonneg _)) hZT

/-- LEAF: Saffari and Vaughan, section 6, pages 20 to 22, displays 6.8 to 6.13.
Passing from the derivative field to the additive increment costs the square
of the interval length. -/
theorem zero_increment_square_mean (ε : ℝ) (hε : 0 < ε) (hε' : ε < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ X T h : ℝ, 0 < X → 2 ≤ T → 0 ≤ h → h ≤ X →
      (∫ x in (ε * X)..X, ‖zeroCorrection T (x + h) - zeroCorrection T x‖ ^ 2) ≤
        C * h ^ 2 * X * log T ^ 2 * zeroWeight X T := by
  obtain ⟨C, hC, hfield⟩ := zero_field_square_mean ε hε hε'
  refine ⟨C, hC, fun X T h hX hT hh hhX => ?_⟩
  have ha : ε * X ≤ X := by nlinarith
  have hεX : 0 < ε * X := mul_pos hε hX
  have hg : ContinuousOn (zeroField T) (Set.Icc (ε * X) (2 * X)) := by
    unfold zeroField
    apply continuousOn_finsetSum
    intro ρ hρ x hx
    exact ((Complex.continuousAt_ofReal_cpow_const x (ρ - 1)
      (Or.inr (hεX.trans_le hx.1).ne')).const_mul (svMult ρ : ℂ)).continuousWithinAt
  have hslide := sliding_integral_square_le (G := zeroCorrection T) ha hh
    (hg.mono (Set.Icc_subset_Icc le_rfl (by linarith))) (zeroCorrection_continuous T) (by
      intro x hx
      symm
      have hx0 : 0 < x := hεX.trans_le hx.1
      have hxx : x ≤ x + h := by linarith
      apply intervalIntegral.integral_eq_sub_of_hasDerivAt
      · rw [Set.uIcc_of_le hxx]
        exact fun t ht => zeroCorrection_hasDerivAt (hx0.trans_le ht.1)
      · exact (hg.mono (Set.Icc_subset_Icc hx.1 (by linarith [hx.2]))).intervalIntegrable_of_Icc hxx)
  calc
    _ ≤ h ^ 2 * ∫ t in (ε * X)..(X + h), ‖zeroField T t‖ ^ 2 := hslide
    _ ≤ h ^ 2 * ∫ t in (ε * X)..(2 * X), ‖zeroField T t‖ ^ 2 := by
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
      exact intervalIntegral.integral_mono_interval le_rfl (by linarith) (by linarith)
        (Eventually.of_forall fun _ => sq_nonneg _) ((hg.norm.pow 2).intervalIntegrable_of_Icc (by linarith))
    _ ≤ h ^ 2 * (C * X * log T ^ 2 * zeroWeight X T) :=
      mul_le_mul_of_nonneg_left (hfield X T hX hT) (sq_nonneg _)
    _ = _ := by ring

private theorem theta_error_bound {x h T E : ℝ}
    (hx : ‖(Chebyshev.psi x : ℂ) - x + zeroCorrection T x‖ ≤ E)
    (hxh : ‖(Chebyshev.psi (x + h) : ℂ) - ((x + h : ℝ) : ℂ) + zeroCorrection T (x + h)‖ ≤ E) :
    |Chebyshev.theta (x + h) - Chebyshev.theta x - h| ≤
      |(Chebyshev.psi (x + h) - Chebyshev.theta (x + h)) -
        (Chebyshev.psi x - Chebyshev.theta x)| +
      ‖zeroCorrection T (x + h) - zeroCorrection T x‖ + 2 * E := by
  let d := (Chebyshev.psi (x + h) - Chebyshev.theta (x + h)) -
    (Chebyshev.psi x - Chebyshev.theta x)
  let z := zeroCorrection T (x + h) - zeroCorrection T x
  let R (u : ℝ) : ℂ := (Chebyshev.psi u : ℂ) - u + zeroCorrection T u
  have hidentity : ((Chebyshev.theta (x + h) - Chebyshev.theta x - h : ℝ) : ℂ) =
      R (x + h) - R x - z - d := by
    dsimp [R, z, d]
    push_cast
    ring
  calc
    _ = ‖((Chebyshev.theta (x + h) - Chebyshev.theta x - h : ℝ) : ℂ)‖ :=
      (Complex.norm_real _).symm
    _ = ‖R (x + h) - R x - z - d‖ := congrArg norm hidentity
    _ ≤ (‖R (x + h)‖ + ‖R x‖ + ‖z‖) + ‖(d : ℂ)‖ :=
      (norm_sub_le _ _).trans (add_le_add
        ((norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)) le_rfl)
    _ ≤ _ := by
      change ‖R x‖ ≤ E at hx
      change ‖R (x + h)‖ ≤ E at hxh
      change ‖R (x + h)‖ + ‖R x‖ + ‖z‖ + ‖(d : ℂ)‖ ≤ |d| + ‖z‖ + 2 * E
      rw [Complex.norm_real, Real.norm_eq_abs]
      linarith

/-- P0079, page 8, Lemma 7 and display 31. Exact conclusion of the sealed
theorem. CONDITIONAL ON leaf_zero_density_all_moduli, huxley_near_one_density,
leaf_wuHux_zero_free_large and truncated_psi_formula. -/
theorem saffari_vaughan_lemma7_p2_split (ε : ℝ) (hε : 0 < ε) (hε' : ε < 1) (A : ℝ) (hA : 0 < A) :
    ∃ B : ℝ, 0 < B ∧ ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℝ in atTop, ∀ h : ℝ,
      X ^ ((1 : ℝ) / 6) * (log X) ^ B ≤ h → h ≤ X →
        selbergJ ε X h ≤ C * h ^ 2 * X / (log X) ^ A := by
  obtain ⟨b, hb, Cs, hCs, hsum⟩ := weighted_zero_saving (A + 2) (by linarith)
  obtain ⟨Cm, hCm, hmean⟩ := zero_increment_square_mean ε hε hε'
  obtain ⟨Cp, hCp, hpp⟩ := primePower_square_saving A
  refine ⟨b + (A + 3), by linarith, 3 * Cp + 3 * (Cm * Cs) + 3 * 20000 ^ 2, by positivity, ?_⟩
  filter_upwards [truncation_height ε A b hε hA hb, hsum, hpp] with X htr hsum hpp
  obtain ⟨hX, hεX, hL, htr⟩ := htr
  intro h hlo hhi
  let a := ε * X
  let T := (X / h) * log X ^ (A + 3)
  let E := 10000 * h / log X ^ A
  obtain ⟨hh1, hT, hTa, hcap, herror⟩ := htr h hlo hhi
  have hX0 : 0 < X := by linarith
  have ha : a ≤ X := by dsimp [a]; nlinarith
  have ha0 : 0 ≤ a := by positivity
  have hh0 : 0 ≤ h := by linarith
  have hL0 : 0 < log X := by linarith
  have hLA : 0 < log X ^ A := Real.rpow_pos_of_pos hL0 _
  have hLA1 : 1 ≤ log X ^ A := Real.one_le_rpow hL hA.le
  have hpp' := hpp a h ha0 ha hh1 hhi
  have hzmean := hmean X T h hX0 hT hh0 hhi
  have hzsum := hsum T hT hcap
  have hlogT : log T ^ 2 ≤ log X ^ 2 := by
    apply pow_le_pow_left₀ (Real.log_nonneg (by linarith))
    exact Real.log_le_log (by linarith) (hTa.trans ha)
  have hzmean' : (∫ x in a..X, ‖zeroCorrection T (x + h) - zeroCorrection T x‖ ^ 2) ≤
      (Cm * Cs) * h ^ 2 * X / log X ^ A := by
    calc
      _ ≤ Cm * h ^ 2 * X * log T ^ 2 * zeroWeight X T := hzmean
      _ ≤ Cm * h ^ 2 * X * log X ^ 2 * (Cs / log X ^ (A + 2)) := by
        apply mul_le_mul
        · exact mul_le_mul_of_nonneg_left hlogT (by positivity)
        · exact hzsum
        · unfold zeroWeight
          exact Finset.sum_nonneg fun _ _ => by positivity
        · positivity
      _ = _ := by
        rw [Real.rpow_add hL0, Real.rpow_two]
        field_simp
  have hEsq : (X - a) * (2 * E) ^ 2 ≤ 20000 ^ 2 * h ^ 2 * X / log X ^ A := by
    have hE : 2 * E = 20000 * h / log X ^ A := by dsimp [E]; ring
    rw [hE, div_pow]
    have hd : (X - a) ≤ X * log X ^ A := by
      calc
        _ ≤ X := by linarith
        _ ≤ _ := by simpa only [mul_one] using mul_le_mul_of_nonneg_left hLA1 hX0.le
    calc
      _ = (20000 * h) ^ 2 * (X - a) / (log X ^ A) ^ 2 := by ring
      _ ≤ (20000 * h) ^ 2 * (X * log X ^ A) / (log X ^ A) ^ 2 :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hd (sq_nonneg _)) (sq_nonneg _)
      _ = _ := by field_simp
  let f := fun x : ℝ => Chebyshev.theta (x + h) - Chebyshev.theta x - h
  let d := fun x : ℝ => (Chebyshev.psi (x + h) - Chebyshev.theta (x + h)) -
    (Chebyshev.psi x - Chebyshev.theta x)
  let z := fun x : ℝ => ‖zeroCorrection T (x + h) - zeroCorrection T x‖
  have hfI : IntervalIntegrable (fun x => f x ^ 2) volume a X :=
    sq_of_mono_diff_intervalIntegrable ha
      (fun _ _ hxy => Chebyshev.theta_mono (add_le_add hxy le_rfl)) Chebyshev.theta_mono
  have hdI : IntervalIntegrable (fun x => d x ^ 2) volume a X := by
    simpa only [sub_zero] using sq_of_mono_diff_intervalIntegrable (c := 0) ha
      (fun _ _ hxy => primePower_mono (add_le_add hxy le_rfl)) primePower_mono
  have hzI : IntervalIntegrable (fun x => z x ^ 2) volume a X := by
    have hc := zeroCorrection_continuous T
    exact (((hc.comp (continuous_id.add continuous_const)).sub hc).norm.pow 2).intervalIntegrable _ _
  have hformula (u : ℝ) (hu : u ∈ Set.Icc a (2 * X)) :
      ‖(Chebyshev.psi u : ℂ) - u + zeroCorrection T u‖ ≤ E :=
    (truncated_psi_formula (hεX.trans hu.1) hT (hTa.trans hu.1)).trans (by
      calc
        _ ≤ 1000 * (10 * h / log X ^ A) := mul_le_mul_of_nonneg_left (herror u hu) (by norm_num)
        _ = E := by dsimp [E]; ring)
  have hsplit := square_integral_three (E := 2 * E) ha hfI hdI hzI (by
    intro x hx
    apply theta_error_bound
    · exact hformula x ⟨hx.1, by linarith [hx.2]⟩
    · exact hformula (x + h) ⟨by linarith [hx.1], by linarith [hx.2]⟩)
  unfold selbergJ
  calc
    _ ≤ 3 * (∫ x in a..X, d x ^ 2) + 3 * (∫ x in a..X, z x ^ 2) + 3 * ((X - a) * (2 * E) ^ 2) := hsplit
    _ ≤ 3 * (Cp * h ^ 2 * X / log X ^ A) + 3 * ((Cm * Cs) * h ^ 2 * X / log X ^ A) +
          3 * (20000 ^ 2 * h ^ 2 * X / log X ^ A) :=
      add_le_add (add_le_add (mul_le_mul_of_nonneg_left hpp' (by norm_num))
        (mul_le_mul_of_nonneg_left hzmean' (by norm_num))) (mul_le_mul_of_nonneg_left hEsq (by norm_num))
    _ = _ := by ring

end LeanLab.LZPowersOfTwo.SaffariVaughan927
