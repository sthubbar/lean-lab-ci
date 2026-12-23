import LeanLab.HardyLittlewood1923.Decomp415c
import LeanLab.HardyLittlewood1923.GammaMoment

namespace LeanLab.HardyLittlewood1923.Decomp448d
open Complex Real Set Filter MeasureTheory
open LeanLab.HardyLittlewood1923.U1438
open LeanLab.HardyLittlewood1923.Decomp276a
open LeanLab.HardyLittlewood1923.Decomp415c
set_option maxRecDepth 100000

theorem three_le_abs_add_four_k7q2 (τ : ℝ) : (3 : ℝ) ≤ |τ| + 4 := by
  have h0 : (0 : ℝ) ≤ |τ| := abs_nonneg τ
  calc
    (3 : ℝ) ≤ 4 := by norm_num
    _ ≤ 4 + |τ| := le_add_of_nonneg_right h0
    _ = |τ| + 4 := by ring

theorem primitive_level_one_iff_k7q2 {q : ℕ} [NeZero q]
    {χ : DirichletCharacter ℂ q} (hχ : χ.IsPrimitive) :
    q = 1 ↔ χ = 1 := by
  constructor
  · intro hq
    subst q
    ext n
    have hn : (n : ZMod 1) = 1 := Subsingleton.elim _ _
    rw [hn]
    simp
  · intro hχ1
    rw [hχ1] at hχ
    unfold DirichletCharacter.IsPrimitive at hχ
    rw [DirichletCharacter.conductor_one] at hχ
    exact hχ.symm

theorem characterError_eq_weighted_k7q2 {n q : ℕ} [NeZero q]
    {χ : DirichletCharacter ℂ q} (hχ : χ.IsPrimitive) (θ : ℝ) :
    characterError n q χ θ =
      Task52.weightedSum χ (Decomp276b.localY n θ) -
        (if q = 1 then (Decomp276b.localY n θ)⁻¹ else 0) := by
  unfold characterError
  have hiff := primitive_level_one_iff_k7q2 hχ
  by_cases hq : q = 1
  · have hχ1 : χ = 1 := hiff.mp hq
    simp [hq, hχ1]
  · have hχ1 : χ ≠ 1 := fun h => hq (hiff.mpr h)
    simp [hq, hχ1]

theorem localY_pos_re_k7q2 {n : ℕ} (hn : 0 < n) (θ : ℝ) :
    0 < (Decomp276b.localY n θ).re := by
  rw [Decomp276b.localY_re]
  exact one_div_pos.mpr (Nat.cast_pos.mpr hn)

theorem localY_norm_le_k7q2 {n : ℕ} (hn : 4 ≤ n) {θ : ℝ} (hθ : |θ| ≤ 2 * π) :
    ‖Decomp276b.localY n θ‖ ≤ 2 * π + 1 / 4 := by
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hn4 : (1 : ℝ) / n ≤ 1 / 4 :=
    one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 4) (by exact_mod_cast hn)
  have h1pos : (0 : ℝ) ≤ 1 / (n : ℝ) := by positivity
  have he : Decomp276b.localY n θ = ((1 / (n : ℝ) : ℝ) : ℂ) + ((-θ : ℝ) : ℂ) * Complex.I := by
    unfold Decomp276b.localY
    push_cast
    ring
  rw [he]
  calc
    ‖((1 / (n : ℝ) : ℝ) : ℂ) + ((-θ : ℝ) : ℂ) * Complex.I‖
        ≤ ‖((1 / (n : ℝ) : ℝ) : ℂ)‖ + ‖((-θ : ℝ) : ℂ) * Complex.I‖ :=
          norm_add_le _ _
    _ = 1 / (n : ℝ) + |θ| := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg h1pos]
      rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_neg]
    _ ≤ 2 * π + 1 / 4 := by linarith

theorem angularGap_le_pi_div_two_k7q2 (n : ℕ) (θ : ℝ) :
    Decomp276c.angularGap n θ ≤ π / 2 := by
  unfold Decomp276c.angularGap
  have h := abs_nonneg (Complex.arg (Decomp276b.localY n θ))
  linarith

theorem rpow_mul_exp_le_k7q2 {p c x : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hc : 0 < c) (hx : 2 ≤ x) :
    x ^ p * Real.exp (-(c * x)) ≤ 2 * c ^ (-p) := by
  have hxpos : 0 < x := by linarith
  rcases eq_or_lt_of_le hp0 with hpzero | hppos
  · subst p
    have hx0 : x ^ (0 : ℝ) = 1 := by rw [Real.rpow_zero]
    have hc0 : c ^ (-(0 : ℝ)) = 1 := by rw [neg_zero, Real.rpow_zero]
    rw [hx0, hc0]
    have hexp : Real.exp (-(c * x)) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      have : 0 < c * x := mul_pos hc hxpos
      linarith
    nlinarith
  · have hpne : p ≠ 0 := ne_of_gt hppos
    have hypos : 0 < (c * x) / p := by positivity
    have hlogy := Real.log_le_sub_one_of_pos hypos
    have hmul : ((c * x) / p) * (p / c) = x := by
      field_simp [hc.ne', hpne]
    have hlogpos1 : 0 < (c * x) / p := hypos
    have hlogpos2 : 0 < p / c := by positivity
    have hlogx : Real.log x = Real.log ((c * x) / p) + Real.log (p / c) := by
      calc
        Real.log x = Real.log (((c * x) / p) * (p / c)) := by rw [hmul]
        _ = Real.log ((c * x) / p) + Real.log (p / c) :=
          Real.log_mul hlogpos1.ne' hlogpos2.ne'
    have hlogp : Real.log p ≤ 0 := Real.log_nonpos hp0 hp1
    have hlogL : Real.log (x ^ p * Real.exp (-(c * x))) = p * Real.log x - c * x := by
      rw [Real.log_mul (Real.rpow_pos_of_pos hxpos p).ne' (Real.exp_pos _).ne',
        Real.log_rpow hxpos p, Real.log_exp]
      ring
    have hlogR : Real.log (2 * c ^ (-p)) = Real.log 2 - p * Real.log c := by
      rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) (Real.rpow_pos_of_pos hc (-p)).ne',
        Real.log_rpow hc (-p)]
      ring
    have hlog_le : Real.log (x ^ p * Real.exp (-(c * x))) ≤ Real.log (2 * c ^ (-p)) := by
      rw [hlogL, hlogR, hlogx]
      have hlogpc : Real.log (p / c) = Real.log p - Real.log c :=
        Real.log_div hpne hc.ne'
      rw [hlogpc]
      -- log 2 ≥ 0
      have hl2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
      have hkey : p * Real.log ((c * x) / p) ≤ c * x - p := by
        have h1 : p * Real.log ((c * x) / p) ≤ p * ((c * x) / p - 1) :=
          mul_le_mul_of_nonneg_left hlogy hppos.le
        have h2 : p * ((c * x) / p - 1) = c * x - p := by field_simp [hpne]
        exact h1.trans (le_of_eq h2)
      have hplogp : p * Real.log p ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hp0 hlogp
      nlinarith [hkey, hplogp, hl2, hppos]
    exact (Real.log_le_log_iff (by positivity) (by positivity)).mp hlog_le

theorem geom_half_sum_eq_k7q2 (N : ℕ) :
    ∑ n ∈ Finset.range (N + 1), ((n : ℝ) + 2) * ((1 / 2 : ℝ) ^ n) =
      6 - ((N : ℝ) + 4) / (2 : ℝ) ^ N := by
  induction N with
  | zero => norm_num
  | succ N ih =>
    rw [Finset.sum_range_succ, ih]
    have hpow : (2 : ℝ) ^ (N + 1) = 2 * (2 : ℝ) ^ N := by
      rw [pow_succ]
      ring
    have hhalf : (1 / 2 : ℝ) ^ (N + 1) = (1 / 2) * (1 / 2 : ℝ) ^ N := by
      rw [pow_succ]
      ring
    rw [hpow, hhalf]
    have hhalfN : (1 / 2 : ℝ) ^ N = ((2 : ℝ) ^ N)⁻¹ := by
      rw [show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num, inv_pow]
    rw [hhalfN]
    have h2N : (2 : ℝ) ^ N ≠ 0 := pow_ne_zero _ (by norm_num)
    field_simp [h2N]
    push_cast
    ring

theorem sum_pow_exp_le_k7q2 {p δ : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hδ0 : 0 < δ) (hδ2 : δ ≤ 2) (N : ℕ) :
    ∑ n ∈ Finset.range (N + 1), ((n : ℝ) + 2) ^ p * Real.exp (-(δ * n)) ≤
      100 * δ ^ (-(p + 1)) := by
  have hbase : ∀ n : ℕ,
      ((n : ℝ) + 2) ^ p * Real.exp (-(δ * n)) ≤
        if δ ≤ 1 then
          Real.exp δ * (2 * (δ / 2) ^ (-p)) * Real.exp (-(δ * n / 2))
        else
          ((n : ℝ) + 2) * ((1 / 2 : ℝ) ^ n) := by
    intro n
    have hn2 : (2 : ℝ) ≤ (n : ℝ) + 2 := by
      have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      linarith
    split_ifs with hδle1
    · have hle := rpow_mul_exp_le_k7q2 hp0 hp1 (by positivity : 0 < δ / 2) hn2
      have hexp : Real.exp (-(δ * n)) =
          Real.exp δ * Real.exp (-(δ / 2 * ((n : ℝ) + 2))) * Real.exp (-(δ * n / 2)) := by
        rw [← Real.exp_add, ← Real.exp_add]
        congr 1
        ring
      have hstep := mul_le_mul_of_nonneg_left hle (Real.exp_pos δ).le
      calc
        ((n : ℝ) + 2) ^ p * Real.exp (-(δ * n))
            = (Real.exp δ * (((n : ℝ) + 2) ^ p *
                Real.exp (-(δ / 2 * ((n : ℝ) + 2))))) *
                Real.exp (-(δ * n / 2)) := by rw [hexp]; ring
        _ ≤ (Real.exp δ * (2 * (δ / 2) ^ (-p))) *
                Real.exp (-(δ * n / 2)) :=
              mul_le_mul_of_nonneg_right hstep (Real.exp_pos _).le
        _ = Real.exp δ * (2 * (δ / 2) ^ (-p)) * Real.exp (-(δ * n / 2)) := by
              ring
    · have hδgt : 1 < δ := lt_of_not_ge hδle1
      have hpow_le : ((n : ℝ) + 2) ^ p ≤ (n : ℝ) + 2 := by
        calc
          ((n : ℝ) + 2) ^ p ≤ ((n : ℝ) + 2) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by linarith) hp1
          _ = (n : ℝ) + 2 := Real.rpow_one _
      have hexp_le : Real.exp (-(δ * n)) ≤ (1 / 2 : ℝ) ^ n := by
        have hlog2le1 : Real.log 2 ≤ 1 := by
          have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
          norm_num at this ⊢
          linarith
        have hloghalf : Real.log (1 / 2) = -Real.log 2 := by
          rw [show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num, Real.log_inv]
        have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
        have hδn_ge_n : (n : ℝ) ≤ δ * n := by
          have h := mul_le_mul_of_nonneg_right hδgt.le hn0
          simpa using h
        have hnlog_le_n : (n : ℝ) * Real.log 2 ≤ n := by nlinarith
        have hyp : -(δ * n) ≤ (n : ℝ) * Real.log (1 / 2) := by
          rw [hloghalf]
          nlinarith
        have hstep := Real.exp_le_exp.mpr hyp
        have heq : Real.exp ((n : ℝ) * Real.log (1 / 2)) = (1 / 2 : ℝ) ^ n := by
          rw [← Real.rpow_natCast (1 / 2 : ℝ) n,
            Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 1 / 2), mul_comm]
        rwa [heq] at hstep
      exact mul_le_mul hpow_le hexp_le (Real.exp_pos _).le (by linarith)
  have hsum_if : ∑ n ∈ Finset.range (N + 1), ((n : ℝ) + 2) ^ p * Real.exp (-(δ * n))
      ≤ ∑ n ∈ Finset.range (N + 1),
          (if δ ≤ 1 then
            Real.exp δ * (2 * (δ / 2) ^ (-p)) * Real.exp (-(δ * n / 2))
          else
            ((n : ℝ) + 2) * ((1 / 2 : ℝ) ^ n)) := by
    exact Finset.sum_le_sum fun n _ => hbase n
  apply le_trans hsum_if
  by_cases hδle1 : δ ≤ 1
  · have hsum_eq : ∑ n ∈ Finset.range (N + 1),
        (if δ ≤ 1 then
          Real.exp δ * (2 * (δ / 2) ^ (-p)) * Real.exp (-(δ * n / 2))
        else
          ((n : ℝ) + 2) * ((1 / 2 : ℝ) ^ n)) =
        ∑ n ∈ Finset.range (N + 1),
          Real.exp δ * (2 * (δ / 2) ^ (-p)) * Real.exp (-(δ * n / 2)) :=
      Finset.sum_congr rfl fun n _ => if_pos hδle1
    rw [hsum_eq]
    have hfac : Real.exp δ * (2 * (δ / 2) ^ (-p)) ≤ 12 * δ ^ (-p) := by
      have h2p : (2 : ℝ) ^ p ≤ 2 := by
        calc
          (2 : ℝ) ^ p ≤ (2 : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) hp1
          _ = 2 := Real.rpow_one _
      have hsub : (δ / 2) ^ (-p) = (2 : ℝ) ^ p * δ ^ (-p) := by
        rw [Real.div_rpow hδ0.le (by norm_num : (0 : ℝ) ≤ 2)]
        rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2) p]
        rw [div_eq_mul_inv, inv_inv]
        ring
      have hexpδ : Real.exp δ ≤ 3 := by
        calc
          Real.exp δ ≤ Real.exp 1 := Real.exp_le_exp.mpr hδle1
          _ ≤ 3 := Real.exp_one_lt_three.le
      have hdp : 0 < δ ^ (-p) := Real.rpow_pos_of_pos hδ0 (-p)
      have hmul_le : (2 : ℝ) ^ p * δ ^ (-p) ≤ 2 * δ ^ (-p) :=
        mul_le_mul_of_nonneg_right h2p hdp.le
      rw [hsub]
      have h1 : Real.exp δ * (2 * ((2 : ℝ) ^ p * δ ^ (-p))) ≤
          3 * (2 * ((2 : ℝ) ^ p * δ ^ (-p))) :=
        mul_le_mul_of_nonneg_right hexpδ (by positivity)
      have h2le : 3 * (2 * ((2 : ℝ) ^ p * δ ^ (-p))) ≤
          3 * (2 * (2 * δ ^ (-p))) := by
        have h2a := mul_le_mul_of_nonneg_left hmul_le (by norm_num : (0 : ℝ) ≤ 2)
        have h2b := mul_le_mul_of_nonneg_left h2a (by norm_num : (0 : ℝ) ≤ 3)
        exact h2b
      calc
        Real.exp δ * (2 * ((2 : ℝ) ^ p * δ ^ (-p)))
            ≤ 3 * (2 * ((2 : ℝ) ^ p * δ ^ (-p))) := h1
        _ ≤ 3 * (2 * (2 * δ ^ (-p))) := h2le
        _ = 12 * δ ^ (-p) := by ring
    have hgeom : ∑ n ∈ Finset.range (N + 1), Real.exp (-(δ * n / 2)) ≤ 4 / δ := by
      have hden : 0 < 1 - Real.exp (-(δ / 2)) := by
        have hlt : Real.exp (-(δ / 2)) < 1 := by
          rw [Real.exp_lt_one_iff]; linarith
        linarith
      have hden_lb : δ / 4 ≤ 1 - Real.exp (-(δ / 2)) := by
        have hx : 0 < δ / 2 := by positivity
        have hxle : δ / 2 ≤ 1 / 2 := by linarith
        have h1 : Real.exp (-(δ / 2)) = (Real.exp (δ / 2))⁻¹ := by
          rw [← Real.exp_neg]
        have hadd := Real.add_one_le_exp (δ / 2)
        have hadd' : 1 + δ / 2 ≤ Real.exp (δ / 2) := by linarith
        have hinv : (Real.exp (δ / 2))⁻¹ ≤ (1 + δ / 2)⁻¹ := by
          exact inv_anti₀ (by positivity) hadd'
        have hfrac : 1 - (1 + δ / 2)⁻¹ = (δ / 2) / (1 + δ / 2) := by
          field_simp
          ring
        have hfrac_ge : δ / 4 ≤ (δ / 2) / (1 + δ / 2) := by
          rw [le_div_iff₀ (by positivity)]
          nlinarith
        rw [h1]
        linarith
      have hsum_le : ∑ n ∈ Finset.range (N + 1), Real.exp (-(δ * n / 2)) ≤
          (1 - Real.exp (-(δ / 2)))⁻¹ := by
        have hpow_eq : ∀ n : ℕ, Real.exp (-(δ * n / 2)) = (Real.exp (-(δ / 2))) ^ n := by
          intro n
          rw [show -(δ * (n : ℝ) / 2) = (n : ℝ) * (-(δ / 2)) by ring, Real.exp_nat_mul]
        have hlt : Real.exp (-(δ / 2)) < 1 := by
          rw [Real.exp_lt_one_iff]
          linarith
        have hne : Real.exp (-(δ / 2)) ≠ 1 := ne_of_lt hlt
        have hgeom_eq :
            ∑ n ∈ Finset.range (N + 1), (Real.exp (-(δ / 2))) ^ n =
              (1 - (Real.exp (-(δ / 2))) ^ (N + 1)) /
                (1 - Real.exp (-(δ / 2))) := by
          rw [geom_sum_eq hne (N + 1)]
          have h1 : Real.exp (-(δ / 2)) - 1 ≠ 0 := sub_ne_zero.mpr hne
          have h2 : 1 - Real.exp (-(δ / 2)) ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
          field_simp [h1, h2]
          ring
        calc
          ∑ n ∈ Finset.range (N + 1), Real.exp (-(δ * n / 2))
              = ∑ n ∈ Finset.range (N + 1), (Real.exp (-(δ / 2))) ^ n := by
                apply Finset.sum_congr rfl; intro n _; exact hpow_eq n
          _ = (1 - (Real.exp (-(δ / 2))) ^ (N + 1)) /
                (1 - Real.exp (-(δ / 2))) := hgeom_eq
          _ ≤ (1 - Real.exp (-(δ / 2)))⁻¹ := by
            have hpow_nonneg : 0 ≤ (Real.exp (-(δ / 2))) ^ (N + 1) :=
              pow_nonneg (le_of_lt (Real.exp_pos _)) _
            have hnum : 1 - (Real.exp (-(δ / 2))) ^ (N + 1) ≤ 1 := by linarith
            have hdiv := div_le_div_of_nonneg_right hnum hden.le
            simpa [one_div] using hdiv
      have hinvden : (1 - Real.exp (-(δ / 2)))⁻¹ ≤ 4 / δ := by
        have h := inv_anti₀ (by positivity : 0 < δ / 4) hden_lb
        have heq : (δ / 4)⁻¹ = 4 / δ := by field_simp
        rwa [heq] at h
      exact hsum_le.trans hinvden
    have hfac_combine : ∑ n ∈ Finset.range (N + 1),
          Real.exp δ * (2 * (δ / 2) ^ (-p)) * Real.exp (-(δ * n / 2)) =
        (Real.exp δ * (2 * (δ / 2) ^ (-p))) *
          ∑ n ∈ Finset.range (N + 1), Real.exp (-(δ * n / 2)) := by
      rw [Finset.mul_sum]
    rw [hfac_combine]
    have hsum_nonneg : 0 ≤ ∑ n ∈ Finset.range (N + 1),
        Real.exp (-(δ * n / 2)) :=
      Finset.sum_nonneg fun n _ => (Real.exp_pos _).le
    have hprod := mul_le_mul hfac hgeom hsum_nonneg (by positivity)
    have h16 : (12 * δ ^ (-p)) * (4 / δ) = 48 * δ ^ (-(p + 1)) := by
      have hexp_combine : δ ^ (-p) * δ⁻¹ = δ ^ (-(p + 1)) := by
        rw [← Real.rpow_neg_one, ← Real.rpow_add hδ0]
        ring_nf
      rw [show 12 * δ ^ (-p) * (4 / δ) = 48 * (δ ^ (-p) / δ) by ring]
      rw [div_eq_mul_inv, hexp_combine]
    have hpos : 0 < δ ^ (-(p + 1)) := Real.rpow_pos_of_pos hδ0 _
    calc
      (Real.exp δ * (2 * (δ / 2) ^ (-p))) *
          ∑ n ∈ Finset.range (N + 1), Real.exp (-(δ * n / 2))
          ≤ (12 * δ ^ (-p)) * (4 / δ) := hprod
      _ = 48 * δ ^ (-(p + 1)) := h16
      _ ≤ 100 * δ ^ (-(p + 1)) := by nlinarith
  · have hsum_eq : ∑ n ∈ Finset.range (N + 1),
        (if δ ≤ 1 then
          Real.exp δ * (2 * (δ / 2) ^ (-p)) * Real.exp (-(δ * n / 2))
        else
          ((n : ℝ) + 2) * ((1 / 2 : ℝ) ^ n)) =
        ∑ n ∈ Finset.range (N + 1), ((n : ℝ) + 2) * ((1 / 2 : ℝ) ^ n) :=
      Finset.sum_congr rfl fun n _ => if_neg hδle1
    rw [hsum_eq]
    have hδgt : 1 < δ := lt_of_not_ge hδle1
    calc
      ∑ n ∈ Finset.range (N + 1), ((n : ℝ) + 2) * ((1 / 2 : ℝ) ^ n)
          = 6 - ((N : ℝ) + 4) / (2 : ℝ) ^ N := geom_half_sum_eq_k7q2 N
      _ ≤ 6 := by
            have h2N : (0 : ℝ) < (2 : ℝ) ^ N := pow_pos (by norm_num) N
            have hnum : (0 : ℝ) ≤ (N : ℝ) + 4 := by positivity
            have : 0 ≤ ((N : ℝ) + 4) / (2 : ℝ) ^ N := div_nonneg hnum h2N.le
            linarith
      _ ≤ 100 * δ ^ (-(p + 1)) := by
            have hpow_le4 : δ ^ (p + 1) ≤ 4 := by
              calc
                δ ^ (p + 1) ≤ (2 : ℝ) ^ (p + 1) :=
                  Real.rpow_le_rpow hδ0.le hδ2 (by linarith [hp0])
                _ ≤ (2 : ℝ) ^ (2 : ℝ) :=
                  Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith [hp1])
                _ = 4 := by norm_num
            have hpos : 0 < δ ^ (p + 1) := Real.rpow_pos_of_pos hδ0 _
            have hinv : (1 / 4 : ℝ) ≤ δ ^ (-(p + 1)) := by
              rw [Real.rpow_neg hδ0.le]
              have h := one_div_le_one_div_of_le hpos hpow_le4
              simpa [one_div] using h
            nlinarith

theorem log_pow_exp_sum_le_small_k7q2 {p δ : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1 / 2)
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (N : ℕ) :
    ∑ n ∈ Finset.range (N + 1),
      Real.log ((n : ℝ) + 2) * ((n : ℝ) + 2) ^ p * Real.exp (-(δ * n)) ≤
      1000 * δ ^ (-(p + 1)) * Real.log (1 / δ + 2) := by
  set L : ℝ := Real.log (1 / δ + 2) with hLdef
  have hLpos : 0 < L := by
    rw [hLdef]
    apply Real.log_pos
    have : 0 < 1 / δ := one_div_pos.mpr hδ0
    linarith
  have hLge1 : 1 ≤ L := by
    have hinvge : (1 : ℝ) ≤ 1 / δ := by
      simpa using (one_div_le_one_div_of_le hδ0 hδ1)
    have harg : (3 : ℝ) ≤ 1 / δ + 2 := by linarith
    exact (U1463.one_le_log_of_three (n := 3) (by norm_num)).trans
      (Real.log_le_log (by norm_num) harg)
  have hpoint : ∀ n : ℕ,
      Real.log ((n : ℝ) + 2) ≤ 6 * L + 4 * δ ^ (1 / 4 : ℝ) * ((n : ℝ) + 2) ^ (1 / 4 : ℝ) := by
    intro n
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have hx2 : (2 : ℝ) ≤ (n : ℝ) + 2 := by linarith
    have hxpos : 0 < (n : ℝ) + 2 := by linarith
    have hratio : (n : ℝ) + 2 ≤ (2 / δ + 2) * (1 + δ * (n : ℝ)) := by
      have hexpand : (2 / δ + 2) * (1 + δ * (n : ℝ)) =
          2 / δ + 2 + 2 * (n : ℝ) + 2 * δ * (n : ℝ) := by
        field_simp [hδ0.ne']
        ring
      have h1 : 0 ≤ 2 / δ := by positivity
      have h2 : 0 ≤ δ * (n : ℝ) := mul_nonneg hδ0.le hn0
      nlinarith [mul_nonneg h1 (by linarith : (0 : ℝ) ≤ 1 + δ * (n : ℝ)),
        mul_nonneg h2 (by norm_num : (0 : ℝ) ≤ 2), hn0]
    have hlogbound1 : Real.log ((n : ℝ) + 2) ≤
        Real.log (2 / δ + 2) + Real.log (1 + δ * (n : ℝ)) := by
      calc
        Real.log ((n : ℝ) + 2) ≤ Real.log ((2 / δ + 2) * (1 + δ * (n : ℝ))) :=
          Real.log_le_log hxpos hratio
        _ = _ := Real.log_mul (by positivity) (by positivity)
    have hlog1 : Real.log (2 / δ + 2) ≤ 2 * L := by
      have hinvpos : 0 < 1 / δ := one_div_pos.mpr hδ0
      have hsq : 2 / δ + 2 ≤ (1 / δ + 2) ^ 2 := by
        have h2d : 2 / δ = 2 * (1 / δ) := by ring
        rw [h2d]
        nlinarith [sq_nonneg (1 / δ + 1), hinvpos]
      calc
        Real.log (2 / δ + 2) ≤ Real.log ((1 / δ + 2) ^ 2) :=
          Real.log_le_log (by positivity) hsq
        _ = 2 * Real.log (1 / δ + 2) := by
          rw [Real.log_pow]; norm_num
        _ = 2 * L := by rw [hLdef]
    have hlogden : Real.log (1 + δ * (n : ℝ)) ≤
        4 + 4 * δ ^ (1 / 4 : ℝ) * ((n : ℝ) + 2) ^ (1 / 4 : ℝ) := by
      have hu0 : 0 ≤ δ * (n : ℝ) := mul_nonneg hδ0.le hn0
      have hu1 : (0 : ℝ) ≤ 1 + δ * (n : ℝ) := by linarith
      have hstep1 := Real.log_le_rpow_div hu1 (by norm_num : (0 : ℝ) < 1 / 4)
      have hstep2 : (1 + δ * (n : ℝ)) ^ (1 / 4 : ℝ) ≤
          1 + (δ * (n : ℝ)) ^ (1 / 4 : ℝ) := by
        have h := Real.rpow_add_le_add_rpow (a := (1 : ℝ)) (b := δ * (n : ℝ))
          (p := (1 / 4 : ℝ)) (by norm_num) hu0 (by norm_num) (by norm_num)
        simpa using h
      have hstep3 : (δ * (n : ℝ)) ^ (1 / 4 : ℝ) =
          δ ^ (1 / 4 : ℝ) * (n : ℝ) ^ (1 / 4 : ℝ) := by
        rw [Real.mul_rpow hδ0.le hn0]
      have hstep4 : (n : ℝ) ^ (1 / 4 : ℝ) ≤ ((n : ℝ) + 2) ^ (1 / 4 : ℝ) :=
        Real.rpow_le_rpow hn0 (by linarith) (by norm_num)
      have hden_ge : (1 + δ * (n : ℝ)) ^ (1 / 4 : ℝ) ≤
          1 + δ ^ (1 / 4 : ℝ) * ((n : ℝ) + 2) ^ (1 / 4 : ℝ) := by
        rw [hstep3] at hstep2
        nlinarith [mul_le_mul_of_nonneg_left hstep4 (Real.rpow_nonneg hδ0.le (1 / 4))]
      have hinv4 : (1 / 4 : ℝ)⁻¹ = 4 := by norm_num
      calc
        Real.log (1 + δ * (n : ℝ)) ≤ (1 + δ * (n : ℝ)) ^ (1 / 4 : ℝ) / (1 / 4 : ℝ) := hstep1
        _ = 4 * (1 + δ * (n : ℝ)) ^ (1 / 4 : ℝ) := by
            rw [div_eq_mul_inv, hinv4]; ring
        _ ≤ 4 * (1 + δ ^ (1 / 4 : ℝ) * ((n : ℝ) + 2) ^ (1 / 4 : ℝ)) := by linarith
        _ = 4 + 4 * δ ^ (1 / 4 : ℝ) * ((n : ℝ) + 2) ^ (1 / 4 : ℝ) := by ring
    have h6L : 2 * L + 4 ≤ 6 * L := by linarith [hLge1]
    linarith [hlogbound1, hlog1, hlogden, h6L]
  have hsum_p := sum_pow_exp_le_k7q2 (p := p) (δ := δ) hp0 (by linarith) hδ0
    (by linarith [hδ1]) N
  have hsum_q := sum_pow_exp_le_k7q2 (p := p + 1 / 4) (δ := δ) (by linarith)
    (by linarith) hδ0 (by linarith [hδ1]) N
  calc
    ∑ n ∈ Finset.range (N + 1),
        Real.log ((n : ℝ) + 2) * ((n : ℝ) + 2) ^ p * Real.exp (-(δ * n))
        ≤ ∑ n ∈ Finset.range (N + 1),
            (6 * L * (((n : ℝ) + 2) ^ p * Real.exp (-(δ * n))) +
              4 * δ ^ (1 / 4 : ℝ) *
                (((n : ℝ) + 2) ^ (p + 1 / 4) * Real.exp (-(δ * n)))) := by
      apply Finset.sum_le_sum
      intro n _
      have hn2pos : 0 < (n : ℝ) + 2 := by positivity
      have hpt := hpoint n
      have hmul := mul_le_mul_of_nonneg_right hpt
        (by positivity : 0 ≤ ((n : ℝ) + 2) ^ p * Real.exp (-(δ * n)))
      have hsplit2 : ((n : ℝ) + 2) ^ (1 / 4 : ℝ) * ((n : ℝ) + 2) ^ p =
          ((n : ℝ) + 2) ^ (p + 1 / 4 : ℝ) := by
        rw [Real.rpow_add hn2pos]
        ring
      calc
        Real.log ((n : ℝ) + 2) * ((n : ℝ) + 2) ^ p * Real.exp (-(δ * n))
            = Real.log ((n : ℝ) + 2) * (((n : ℝ) + 2) ^ p * Real.exp (-(δ * n))) := by ring
        _ ≤ (6 * L + 4 * δ ^ (1 / 4 : ℝ) * ((n : ℝ) + 2) ^ (1 / 4 : ℝ)) *
              (((n : ℝ) + 2) ^ p * Real.exp (-(δ * n))) := hmul
        _ = 6 * L * (((n : ℝ) + 2) ^ p * Real.exp (-(δ * n))) +
              4 * δ ^ (1 / 4 : ℝ) *
                (((n : ℝ) + 2) ^ (p + 1 / 4) * Real.exp (-(δ * n))) := by
              calc
                (6 * L + 4 * δ ^ (1 / 4 : ℝ) * ((n : ℝ) + 2) ^ (1 / 4 : ℝ)) *
                    (((n : ℝ) + 2) ^ p * Real.exp (-(δ * n)))
                    = 6 * L * (((n : ℝ) + 2) ^ p * Real.exp (-(δ * n))) +
                        4 * δ ^ (1 / 4 : ℝ) *
                          ((((n : ℝ) + 2) ^ (1 / 4 : ℝ) * ((n : ℝ) + 2) ^ p) *
                            Real.exp (-(δ * n))) := by ring
                _ = 6 * L * (((n : ℝ) + 2) ^ p * Real.exp (-(δ * n))) +
                        4 * δ ^ (1 / 4 : ℝ) *
                          (((n : ℝ) + 2) ^ (p + 1 / 4) * Real.exp (-(δ * n))) := by
                      rw [hsplit2]
    _ ≤ 6 * L * (100 * δ ^ (-(p + 1))) +
          4 * δ ^ (1 / 4 : ℝ) * (100 * δ ^ (-(p + 1 / 4 + 1))) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
          apply add_le_add
          · exact mul_le_mul_of_nonneg_left hsum_p (by positivity)
          · exact mul_le_mul_of_nonneg_left hsum_q (by positivity)
    _ ≤ 1000 * δ ^ (-(p + 1)) * L := by
      have hcombine : δ ^ (1 / 4 : ℝ) * δ ^ (-(p + 1 / 4 + 1)) = δ ^ (-(p + 1)) := by
        rw [← Real.rpow_add hδ0]
        congr 1
        ring
      have hrewrite : 6 * L * (100 * δ ^ (-(p + 1))) +
            4 * δ ^ (1 / 4 : ℝ) * (100 * δ ^ (-(p + 1 / 4 + 1))) =
          (600 * L + 400) * δ ^ (-(p + 1)) := by
        calc
          6 * L * (100 * δ ^ (-(p + 1))) +
              4 * δ ^ (1 / 4 : ℝ) * (100 * δ ^ (-(p + 1 / 4 + 1)))
              = 600 * L * δ ^ (-(p + 1)) +
                  400 * (δ ^ (1 / 4 : ℝ) * δ ^ (-(p + 1 / 4 + 1))) := by ring
          _ = 600 * L * δ ^ (-(p + 1)) + 400 * δ ^ (-(p + 1)) := by rw [hcombine]
          _ = (600 * L + 400) * δ ^ (-(p + 1)) := by ring
      rw [hrewrite]
      have hfactor_pos : 0 < δ ^ (-(p + 1)) := Real.rpow_pos_of_pos hδ0 _
      have h400 : 400 ≤ 400 * L := by nlinarith
      nlinarith [mul_le_mul_of_nonneg_right h400 hfactor_pos.le]

theorem log_pow_exp_sum_le_k7q2 {p δ : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1 / 2)
    (hδ0 : 0 < δ) (hδ2 : δ ≤ 2) (N : ℕ) :
    ∑ n ∈ Finset.range (N + 1),
      Real.log ((n : ℝ) + 2) * ((n : ℝ) + 2) ^ p * Real.exp (-(δ * n)) ≤
      10000 * δ ^ (-(p + 1)) * Real.log (1 / δ + 2) := by
  rcases le_or_gt δ 1 with hδ1 | hδgt
  · have h := log_pow_exp_sum_le_small_k7q2 hp0 hp1 hδ0 hδ1 N
    have hfac : 0 ≤ δ ^ (-(p + 1)) * Real.log (1 / δ + 2) := by
      have hLpos : 0 < Real.log (1 / δ + 2) := by
        apply Real.log_pos
        have : 0 < 1 / δ := one_div_pos.mpr hδ0
        linarith
      positivity
    calc
      ∑ n ∈ Finset.range (N + 1),
          Real.log ((n : ℝ) + 2) * ((n : ℝ) + 2) ^ p * Real.exp (-(δ * n))
          ≤ 1000 * δ ^ (-(p + 1)) * Real.log (1 / δ + 2) := h
      _ ≤ 10000 * δ ^ (-(p + 1)) * Real.log (1 / δ + 2) := by nlinarith
  · have hsum1 := log_pow_exp_sum_le_small_k7q2 hp0 hp1 (by norm_num : (0 : ℝ) < 1)
      (le_refl (1 : ℝ)) N
    have hle : ∑ n ∈ Finset.range (N + 1),
          Real.log ((n : ℝ) + 2) * ((n : ℝ) + 2) ^ p * Real.exp (-(δ * n))
        ≤ ∑ n ∈ Finset.range (N + 1),
          Real.log ((n : ℝ) + 2) * ((n : ℝ) + 2) ^ p * Real.exp (-((1 : ℝ) * n)) := by
      apply Finset.sum_le_sum
      intro n _
      have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      have hlogpos : 0 ≤ Real.log ((n : ℝ) + 2) := Real.log_nonneg (by linarith)
      have hpowpos : 0 ≤ ((n : ℝ) + 2) ^ p := Real.rpow_nonneg (by positivity) p
      have hexp : Real.exp (-(δ * n)) ≤ Real.exp (-((1 : ℝ) * n)) := by
        apply Real.exp_le_exp.mpr
        nlinarith
      exact mul_le_mul_of_nonneg_left hexp (mul_nonneg hlogpos hpowpos)
    have hlow : (1 / 4 : ℝ) ≤ δ ^ (-(p + 1)) := by
      have hδpow_le : δ ^ (p + 1) ≤ 4 := by
        calc
          δ ^ (p + 1) ≤ (2 : ℝ) ^ (p + 1) :=
            Real.rpow_le_rpow hδ0.le hδ2 (by linarith)
          _ ≤ (2 : ℝ) ^ (2 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
          _ = 4 := by norm_num
      have hpos : 0 < δ ^ (p + 1) := Real.rpow_pos_of_pos hδ0 _
      rw [Real.rpow_neg hδ0.le]
      have h := one_div_le_one_div_of_le hpos hδpow_le
      simpa [one_div] using h
    have hLδ_low : Real.log (5 / 2 : ℝ) ≤ Real.log (1 / δ + 2) := by
      apply Real.log_le_log (by norm_num)
      have h1δ : (1 / 2 : ℝ) ≤ 1 / δ := by
        simpa using (one_div_le_one_div_of_le hδ0 hδ2)
      linarith
    have h1pow : (1 : ℝ) ^ (-(p + 1)) = 1 := Real.one_rpow _
    have hconst1 : ∑ n ∈ Finset.range (N + 1),
          Real.log ((n : ℝ) + 2) * ((n : ℝ) + 2) ^ p * Real.exp (-((1 : ℝ) * n))
        ≤ 1000 * Real.log 3 := by
      have hsum1' := hsum1
      rw [Real.one_rpow, mul_one] at hsum1'
      have h3 : (1 / (1 : ℝ) + 2) = 3 := by norm_num
      rw [h3] at hsum1'
      exact hsum1'
    have hlog3_lt : Real.log 3 ≤ 1.1 := by
      have := Real.log_three_lt_d9
      linarith
    have hlog2_gt : 0.693 ≤ Real.log (5 / 2 : ℝ) := by
      have h2 : Real.log 2 ≤ Real.log (5 / 2 : ℝ) :=
        Real.log_le_log (by norm_num) (by norm_num)
      nlinarith [Real.log_two_gt_d9]
    have hL25 : 0 < Real.log (5 / 2 : ℝ) := Real.log_pos (by norm_num)
    have hδfac : (1 / 4 : ℝ) * Real.log (5 / 2 : ℝ) ≤
        δ ^ (-(p + 1)) * Real.log (1 / δ + 2) :=
      mul_le_mul hlow hLδ_low hL25.le (by positivity)
    calc
      ∑ n ∈ Finset.range (N + 1),
          Real.log ((n : ℝ) + 2) * ((n : ℝ) + 2) ^ p * Real.exp (-(δ * n))
          ≤ ∑ n ∈ Finset.range (N + 1),
              Real.log ((n : ℝ) + 2) * ((n : ℝ) + 2) ^ p *
                Real.exp (-((1 : ℝ) * n)) := hle
      _ ≤ 1000 * Real.log 3 := hconst1
      _ ≤ 10000 * (δ ^ (-(p + 1)) * Real.log (1 / δ + 2)) := by
            have hm := mul_le_mul_of_nonneg_left hδfac (by norm_num : (0 : ℝ) ≤ 10000)
            nlinarith
      _ = 10000 * δ ^ (-(p + 1)) * Real.log (1 / δ + 2) := by ring
theorem bc_wide_general_k7q2 {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    {c : ℂ} {a M : ℝ} (ha : 0 < a)
    {lam r' r R' R : ℝ} (hlam1 : 1 ≤ lam) (hr' : 0 < r') (hr'r : r' < r)
    (hr1 : r < 1) (hrR' : r < R') (hR'R : R' < R) (hR1 : R < 1)
    (hfc : a ≤ ‖f c‖)
    (hM : ∀ z : ℂ, ‖z - c‖ ≤ lam * R → ‖f z‖ ≤ M) (haM : a < M)
    {s : ℂ} (hs : ‖s - c‖ ≤ lam * r') (hfs : f s ≠ 0) {η : ℝ} (hη : 0 < η)
    (hd : ∀ ρ : ℂ, f ρ = 0 → ‖ρ - c‖ ≤ lam * r → η ≤ ‖s - ρ‖) :
    ‖deriv f s / f s‖ ≤
      (16 * r ^ 2 / (r - r') ^ 3 +
        1 / ((R ^ 2 / R' - R') * Real.log (R / R')) +
        1 / (Real.log (R / r) * η)) * Real.log (M / a) := by
  have hlam : 0 < lam := lt_of_lt_of_le zero_lt_one hlam1
  have hfc0 : f c ≠ 0 := by
    intro h
    rw [h, norm_zero] at hfc
    linarith
  set g : ℂ → ℂ := fun z ↦ f (c + (lam : ℂ) * z) / f c with hgdef
  have hlin : Differentiable ℂ (fun z : ℂ ↦ c + (lam : ℂ) * z) :=
    (differentiable_const c).add (differentiable_id.const_mul _)
  have hgd : Differentiable ℂ g := (hf.comp hlin).div_const _
  have hgA : AnalyticOnNhd ℂ g (Metric.closedBall (0 : ℂ) 1) := fun z _ ↦ hgd.analyticAt z
  have hg0 : g 0 = 1 := by simp [hgdef, hfc0]
  have hfin := U1503.finite_zeros_of_entire hgd (by rw [hg0]; exact one_ne_zero)
  set B : ℝ := M / a with hBdef
  have hB : 1 < B := (one_lt_div ha).2 haM
  have hnorm_lam : ‖(lam : ℂ)‖ = lam := by
    rw [Complex.norm_real, Real.norm_of_nonneg hlam.le]
  have hgB : ∀ z : ℂ, ‖z‖ ≤ R → ‖g z‖ ≤ B := by
    intro z hz
    simp only [hgdef, norm_div]
    have h1 : ‖(c + (lam : ℂ) * z) - c‖ ≤ lam * R := by
      rw [add_sub_cancel_left, norm_mul, hnorm_lam]
      exact mul_le_mul_of_nonneg_left hz hlam.le
    exact div_le_div₀ (by linarith) (hM _ h1) ha hfc
  set z₀ : ℂ := (s - c) / (lam : ℂ) with hz₀def
  have hcz : c + (lam : ℂ) * z₀ = s := by
    rw [hz₀def]
    have hlamC : (lam : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hlam.ne'
    field_simp [hlamC]
    ring
  have hz₀ : ‖z₀‖ ≤ r' := by
    rw [hz₀def, norm_div, hnorm_lam, div_le_iff₀ hlam]
    simpa [mul_comm] using hs
  have hgz : g z₀ ≠ 0 := by
    simp only [hgdef, hcz]
    exact div_ne_zero hfs hfc0
  have hmem : z₀ ∈ Metric.closedBall (0 : ℂ) r' \ SetOfZeros R' g :=
    ⟨by rw [Metric.mem_closedBall, dist_zero_right]; exact hz₀, fun h ↦ hgz h.2⟩
  have hFB := FinalBound hB hr' hr'r hr1 hrR' hR'R hR1 hgA hg0 hfin hgB hmem
  have hZB := ZerosBound (lt_trans hr' hr'r) hr1 (lt_trans hrR' hR'R) hR1
    hgA hg0 hfin hgB
  push_cast at hZB
  set S := (finiteSetOfZeros_mono hr1 hfin).toFinset with hSdef
  have hderiv : deriv g z₀ = (lam : ℂ) * deriv f s / f c := by
    have h1 : HasDerivAt (fun z : ℂ ↦ c + (lam : ℂ) * z) (lam : ℂ) z₀ := by
      simpa using ((hasDerivAt_id z₀).const_mul (lam : ℂ)).const_add c
    have h2 : HasDerivAt f (deriv f s) (c + (lam : ℂ) * z₀) := by
      rw [hcz]
      exact (hf s).hasDerivAt
    have h3 := (h2.comp z₀ h1).div_const (f c)
    exact h3.deriv.trans (by ring)
  have hratio : deriv g z₀ / g z₀ = (lam : ℂ) * (deriv f s / f s) := by
    rw [hderiv]
    simp only [hgdef, hcz]
    field_simp
  set L : ℝ := Real.log B with hLdef
  have hL0 : 0 ≤ L := Real.log_nonneg hB.le
  have hsum : ‖∑ ρ ∈ S, (analyticOrderNatAt g ρ : ℂ) / (z₀ - ρ)‖ ≤
      lam / η * ∑ ρ ∈ S, (analyticOrderNatAt g ρ : ℝ) := by
    refine (norm_sum_le _ _).trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun ρ hρ ↦ ?_
    have hρ' : ρ ∈ SetOfZeros r g := (Set.Finite.mem_toFinset _).1 hρ
    obtain ⟨hρn, hgρ⟩ := hρ'
    have hfρ : f (c + (lam : ℂ) * ρ) = 0 := by
      simp only [hgdef, div_eq_zero_iff] at hgρ
      rcases hgρ with h | h
      · exact h
      · exact absurd h hfc0
    have hρc : ‖(c + (lam : ℂ) * ρ) - c‖ ≤ lam * r := by
      rw [add_sub_cancel_left, norm_mul, hnorm_lam]
      exact mul_le_mul_of_nonneg_left hρn hlam.le
    have hdist := hd _ hfρ hρc
    have he : s - (c + (lam : ℂ) * ρ) = (lam : ℂ) * (z₀ - ρ) := by
      rw [← hcz]
      ring
    rw [he, norm_mul, hnorm_lam] at hdist
    have hpos : 0 < ‖z₀ - ρ‖ := by
      have hposmul : 0 < lam * ‖z₀ - ρ‖ := lt_of_lt_of_le hη (by simpa using hdist)
      exact pos_of_mul_pos_right hposmul hlam.le
    rw [norm_div, Complex.norm_natCast, div_le_iff₀ hpos]
    have hm : (0 : ℝ) ≤ (analyticOrderNatAt g ρ : ℝ) := Nat.cast_nonneg _
    calc
      (analyticOrderNatAt g ρ : ℝ) = (analyticOrderNatAt g ρ : ℝ) * 1 := by ring
      _ ≤ (analyticOrderNatAt g ρ : ℝ) * (lam / η * ‖z₀ - ρ‖) := by
          apply mul_le_mul_of_nonneg_left _ hm
          rw [div_mul_eq_mul_div, le_div_iff₀ hη]
          simpa using hdist
      _ = lam / η * (analyticOrderNatAt g ρ : ℝ) * ‖z₀ - ρ‖ := by ring
  have hsum2 : ‖∑ ρ ∈ S, (analyticOrderNatAt g ρ : ℂ) / (z₀ - ρ)‖ ≤
      lam / η * (1 / Real.log (R / r) * L) :=
    hsum.trans (mul_le_mul_of_nonneg_left hZB (by positivity))
  set Kpart : ℝ := 16 * r ^ 2 / (r - r') ^ 3 +
    1 / ((R ^ 2 / R' - R') * Real.log (R / R')) with hKpartdef
  have h0r : 0 < r := lt_trans hr' hr'r
  have hR'pos : 0 < R' := lt_trans h0r hrR'
  have hRpos : 0 < R := lt_trans hR'pos hR'R
  have hrrpos : 0 < r - r' := sub_pos.mpr hr'r
  have hLratio : 0 < Real.log (R / R') := by
    apply Real.log_pos
    rw [one_lt_div hR'pos]
    exact hR'R
  have hlpos : 0 < Real.log (R / r) := by
    apply Real.log_pos
    rw [one_lt_div (lt_trans hr' hr'r)]
    exact lt_trans hrR' hR'R
  have hdenpos : 0 < R ^ 2 / R' - R' := by
    rw [sub_pos, lt_div_iff₀ hR'pos]
    have hdiff : 0 < (R - R') * (R + R') :=
      mul_pos (sub_pos.mpr hR'R) (by linarith only [hRpos, hR'pos])
    nlinarith only [hdiff]
  have hKpart0 : 0 ≤ Kpart := by
    rw [hKpartdef]
    have h1 : 0 < 16 * r ^ 2 / (r - r') ^ 3 := by positivity
    have h2 : 0 < 1 / ((R ^ 2 / R' - R') * Real.log (R / R')) := by positivity
    linarith only [h1, h2]
  have htot : lam * ‖deriv f s / f s‖ ≤ Kpart * L + lam / η * (1 / Real.log (R / r) * L) := by
    have e1 : lam * ‖deriv f s / f s‖ = ‖deriv g z₀ / g z₀‖ := by
      rw [hratio, norm_mul, hnorm_lam]
    rw [e1]
    have hFB' : ‖deriv g z₀ / g z₀ - ∑ ρ ∈ S, (analyticOrderNatAt g ρ : ℂ) / (z₀ - ρ)‖ ≤
        Kpart * L := by
      simpa [hKpartdef] using hFB
    calc
      ‖deriv g z₀ / g z₀‖
          = ‖(deriv g z₀ / g z₀ - ∑ ρ ∈ S, (analyticOrderNatAt g ρ : ℂ) / (z₀ - ρ)) +
              ∑ ρ ∈ S, (analyticOrderNatAt g ρ : ℂ) / (z₀ - ρ)‖ := by
            rw [sub_add_cancel]
      _ ≤ _ := (norm_add_le _ _).trans (add_le_add hFB' hsum2)
  have he2 : lam / η * (1 / Real.log (R / r) * L) =
      lam * (1 / (Real.log (R / r) * η) * L) := by ring
  rw [he2] at htot
  have hKL : 0 ≤ Kpart * L := mul_nonneg hKpart0 hL0
  have htot' : lam * ‖deriv f s / f s‖ ≤
      lam * ((Kpart + 1 / (Real.log (R / r) * η)) * L) := by
    have hkl_le : Kpart * L ≤ lam * (Kpart * L) := by
      have hmul := mul_le_mul_of_nonneg_right hlam1 hKL
      simpa using hmul
    calc
      lam * ‖deriv f s / f s‖ ≤ Kpart * L + lam * (1 / (Real.log (R / r) * η) * L) := htot
      _ ≤ lam * (Kpart * L) + lam * (1 / (Real.log (R / r) * η) * L) := by linarith only [hkl_le]
      _ = lam * ((Kpart + 1 / (Real.log (R / r) * η)) * L) := by ring
  have hres := (mul_le_mul_iff_right₀ hlam).mp htot'
  simpa [hKpartdef] using hres

theorem gamma_kernel_twentieth_k7q2 :
    ∃ C : ℝ, 0 < C ∧ ∀ (z s : ℂ), 0 < z.re → 1 / 5 ≤ s.re → s.re ≤ 3 / 2 →
      ‖Complex.Gamma s * z ^ (-s)‖ ≤
        C * ‖z‖ ^ (-s.re) * (1 + |s.im|) ^ (s.re - 1 / 2) *
          Real.exp (-((π / 2 - |Complex.arg z|) * |s.im|)) := by
  refine ⟨2000, by norm_num, fun z s hzre hs1 hs2 => ?_⟩
  have hz0 : z ≠ 0 := by
    intro h; rw [h] at hzre; simp at hzre
  have hcpow : ‖z ^ (-s)‖ = ‖z‖ ^ (-s.re) * Real.exp (Complex.arg z * s.im) := by
    rw [Complex.norm_cpow_of_ne_zero hz0]
    simp [Real.exp_neg, div_eq_mul_inv]
  have hexp_combine : Real.exp (Complex.arg z * s.im) * Real.exp (-(π * |s.im| / 2)) ≤
      Real.exp (-((π / 2 - |Complex.arg z|) * |s.im|)) := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have ha : Complex.arg z * s.im ≤ |Complex.arg z| * |s.im| := by
      calc
        Complex.arg z * s.im ≤ |Complex.arg z * s.im| := le_abs_self _
        _ = |Complex.arg z| * |s.im| := abs_mul _ _
    nlinarith
  have hbase_bound : ∀ C0 : ℝ, 0 < C0 →
      ‖Complex.Gamma s‖ ≤
        C0 * (1 + |s.im|) ^ (s.re - 1 / 2) * Real.exp (-(π * |s.im| / 2)) →
      ‖Complex.Gamma s * z ^ (-s)‖ ≤
        C0 * ‖z‖ ^ (-s.re) * (1 + |s.im|) ^ (s.re - 1 / 2) *
          Real.exp (-((π / 2 - |Complex.arg z|) * |s.im|)) := by
    intro C0 hC0 hΓ
    rw [norm_mul, hcpow]
    have h1 := mul_le_mul_of_nonneg_right hΓ (by positivity : 0 ≤ ‖z‖ ^ (-s.re))
    calc
      ‖Complex.Gamma s‖ * (‖z‖ ^ (-s.re) * Real.exp (Complex.arg z * s.im))
          = ‖Complex.Gamma s‖ * ‖z‖ ^ (-s.re) * Real.exp (Complex.arg z * s.im) := by ring
      _ ≤ (C0 * (1 + |s.im|) ^ (s.re - 1 / 2) *
              Real.exp (-(π * |s.im| / 2))) * ‖z‖ ^ (-s.re) *
            Real.exp (Complex.arg z * s.im) := by
          gcongr
      _ = C0 * ‖z‖ ^ (-s.re) * (1 + |s.im|) ^ (s.re - 1 / 2) *
            (Real.exp (-(π * |s.im| / 2)) * Real.exp (Complex.arg z * s.im)) := by ring
      _ ≤ C0 * ‖z‖ ^ (-s.re) * (1 + |s.im|) ^ (s.re - 1 / 2) *
            Real.exp (-((π / 2 - |Complex.arg z|) * |s.im|)) := by
          have hpos : 0 ≤ C0 * ‖z‖ ^ (-s.re) * (1 + |s.im|) ^ (s.re - 1 / 2) := by positivity
          have hcomm : Real.exp (-(π * |s.im| / 2)) * Real.exp (Complex.arg z * s.im) =
              Real.exp (Complex.arg z * s.im) * Real.exp (-(π * |s.im| / 2)) := by ring
          rw [hcomm]
          gcongr
  rcases le_or_gt (1 / 2 : ℝ) s.re with hhalf | hlow
  · have hline := Task52.norm_line_add_one_sharp hhalf hs2 s.im
    have hΓ : ‖Complex.Gamma s‖ ≤
        2000 * (1 + |s.im|) ^ (s.re - 1 / 2) * Real.exp (-(π * |s.im| / 2)) := by
      have hgv := Task52.gamma_vertical hhalf hs2 (s := s)
      have hnorm_s1 : ‖s + 1‖ ^ (s.re - 1 / 2) ≤ (5 / 2) * (1 + |s.im|) ^ (s.re - 1 / 2) := by
        simpa [Complex.re_add_im] using hline
      have hconst : √(2 * π) * Real.exp (5 / 2) * (5 / 2) ≤ 2000 := by
        have hexp : Real.exp (5 / 2) ≤ 18 := by
          have h2 : Real.exp (5 / 2) = Real.exp 2 * Real.exp (1 / 2) := by
            rw [← Real.exp_add]; norm_num
          have he2 : Real.exp 2 ≤ 9 := by
            have h3 := Real.exp_one_lt_three
            calc
              Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
              _ ≤ 3 * 3 := mul_le_mul h3.le h3.le (Real.exp_pos _).le (by norm_num)
              _ = 9 := by norm_num
          have hhalfexp : Real.exp (1 / 2) ≤ 2 := by
            have h := Real.exp_le_exp.mpr
              (show (1 / 2 : ℝ) ≤ Real.log 2 by nlinarith [Real.log_two_gt_d9])
            rwa [Real.exp_log (by norm_num : (0 : ℝ) < 2)] at h
          have hprod := mul_le_mul he2 hhalfexp (Real.exp_pos (1 / 2)).le (by norm_num : (0 : ℝ) ≤ 9)
          nlinarith
        have hsqrt : √(2 * π) ≤ 3 := by
          rw [Real.sqrt_le_left (by positivity)]
          have hpi := Real.pi_lt_d2
          nlinarith
        have hprod : √(2 * π) * Real.exp (5 / 2) ≤ 3 * 18 :=
          mul_le_mul hsqrt hexp (Real.exp_pos _).le (by norm_num)
        nlinarith
      calc
        ‖Complex.Gamma s‖ ≤ √(2 * π) * Real.exp (5 / 2) * ‖s + 1‖ ^ (s.re - 1 / 2) *
              Real.exp (-(π * |s.im| / 2)) := hgv
        _ ≤ √(2 * π) * Real.exp (5 / 2) *
              ((5 / 2) * (1 + |s.im|) ^ (s.re - 1 / 2)) *
              Real.exp (-(π * |s.im| / 2)) := by gcongr
        _ ≤ 2000 * (1 + |s.im|) ^ (s.re - 1 / 2) *
              Real.exp (-(π * |s.im| / 2)) := by
          have hnonneg : 0 ≤ (1 + |s.im|) ^ (s.re - 1 / 2) *
              Real.exp (-(π * |s.im| / 2)) := by positivity
          nlinarith
    have hfin := hbase_bound 2000 (by norm_num) hΓ
    exact hfin
  · have hslt : s.re < 1 / 2 := hlow
    have hs0 : s ≠ 0 := by
      intro h
      have : s.re = 0 := by rw [h]; simp
      linarith
    have hgs : Complex.Gamma s = Complex.Gamma (s + 1) / s := by
      have hadd := Complex.Gamma_add_one s hs0
      rw [hadd]
      field_simp [hs0]
    have hre1 : (1 / 2 : ℝ) ≤ (s + 1).re := by simp; linarith [hs1]
    have hre2 : (s + 1).re ≤ 3 / 2 := by simp; linarith
    have hgv := Task52.gamma_vertical hre1 hre2 (s := s + 1)
    have hsp2_bound : ‖s + 2‖ ≤ 3 * (1 + |s.im|) := by
      have he : s + 2 = ((s.re + 2 : ℝ) : ℂ) + ((s.im : ℝ) : ℂ) * Complex.I := by
        apply Complex.ext <;> simp
      rw [he]
      calc
        ‖((s.re + 2 : ℝ) : ℂ) + ((s.im : ℝ) : ℂ) * Complex.I‖
            ≤ ‖((s.re + 2 : ℝ) : ℂ)‖ + ‖((s.im : ℝ) : ℂ) * Complex.I‖ := norm_add_le _ _
        _ = |s.re + 2| + |s.im| := by
          rw [Complex.norm_real, Real.norm_eq_abs, norm_mul, Complex.norm_I, mul_one,
            Complex.norm_real, Real.norm_eq_abs]
        _ ≤ 3 * (1 + |s.im|) := by
          have hpos : 0 ≤ s.re + 2 := by linarith
          rw [abs_of_nonneg hpos]
          nlinarith [abs_nonneg s.im, hslt]
    have hpow2 : ‖s + 2‖ ^ (s.re + 1 / 2) ≤
        3 * (1 + |s.im|) ^ (s.re + 1 / 2) := by
      have hrexp : 0 ≤ s.re + 1 / 2 := by linarith [hs1]
      have hpow_le : ‖s + 2‖ ^ (s.re + 1 / 2) ≤
          (3 * (1 + |s.im|)) ^ (s.re + 1 / 2) :=
        Real.rpow_le_rpow (norm_nonneg _) hsp2_bound hrexp
      have hmul : (3 * (1 + |s.im|)) ^ (s.re + 1 / 2) =
          3 ^ (s.re + 1 / 2) * (1 + |s.im|) ^ (s.re + 1 / 2) :=
        Real.mul_rpow (by norm_num) (by positivity)
      have h3 : (3 : ℝ) ^ (s.re + 1 / 2) ≤ 3 := by
        calc
          (3 : ℝ) ^ (s.re + 1 / 2) ≤ (3 : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
          _ = 3 := Real.rpow_one _
      calc
        ‖s + 2‖ ^ (s.re + 1 / 2) ≤ (3 * (1 + |s.im|)) ^ (s.re + 1 / 2) := hpow_le
        _ = 3 ^ (s.re + 1 / 2) * (1 + |s.im|) ^ (s.re + 1 / 2) := hmul
        _ ≤ 3 * (1 + |s.im|) ^ (s.re + 1 / 2) := by
          exact mul_le_mul_of_nonneg_right h3 (by positivity)
    have hinv_s : ‖s‖⁻¹ ≤ 10 / (1 + |s.im|) := by
      have hlow_norm : (1 + |s.im|) / 10 ≤ ‖s‖ := by
        have hre_abs : |s.re| ≤ ‖s‖ := Complex.abs_re_le_norm s
        have him_abs : |s.im| ≤ ‖s‖ := Complex.abs_im_le_norm s
        have hre_pos : |s.re| = s.re := abs_of_nonneg (by linarith [hs1])
        rcases le_total |s.im| 1 with him | him
        · have hre_low : (1 / 5 : ℝ) ≤ ‖s‖ := by
            rw [hre_pos] at hre_abs
            linarith
          nlinarith [abs_nonneg s.im]
        · nlinarith [abs_nonneg s.im]
      have hpos : 0 < (1 + |s.im|) / 10 := by positivity
      calc
        ‖s‖⁻¹ ≤ ((1 + |s.im|) / 10)⁻¹ := inv_anti₀ hpos hlow_norm
        _ = 10 / (1 + |s.im|) := by field_simp
    have hΓ1 : ‖Complex.Gamma (s + 1)‖ ≤
        √(2 * π) * Real.exp (5 / 2) * 3 * (1 + |s.im|) ^ (s.re + 1 / 2) *
          Real.exp (-(π * |s.im| / 2)) := by
      calc
        ‖Complex.Gamma (s + 1)‖ ≤ √(2 * π) * Real.exp (5 / 2) *
            ‖(s + 1) + 1‖ ^ ((s + 1).re - 1 / 2) *
            Real.exp (-(π * |(s + 1).im| / 2)) := hgv
        _ = √(2 * π) * Real.exp (5 / 2) * ‖s + 2‖ ^ (s.re + 1 / 2) *
            Real.exp (-(π * |s.im| / 2)) := by
          have harg : (s + 1) + 1 = s + 2 := by ring
          have hre : (s + 1).re - 1 / 2 = s.re + 1 / 2 := by simp; ring
          have him : (s + 1).im = s.im := by simp
          rw [harg, hre, him]
        _ ≤ √(2 * π) * Real.exp (5 / 2) * (3 * (1 + |s.im|) ^ (s.re + 1 / 2)) *
            Real.exp (-(π * |s.im| / 2)) := by gcongr
        _ = _ := by ring
    have hΓ : ‖Complex.Gamma s‖ ≤
        2000 * (1 + |s.im|) ^ (s.re - 1 / 2) * Real.exp (-(π * |s.im| / 2)) := by
      rw [hgs, norm_div]
      have hmul1 : ‖Complex.Gamma (s + 1)‖ * ‖s‖⁻¹ ≤
          (√(2 * π) * Real.exp (5 / 2) * 3 * (1 + |s.im|) ^ (s.re + 1 / 2) *
            Real.exp (-(π * |s.im| / 2))) * ‖s‖⁻¹ :=
        mul_le_mul_of_nonneg_right hΓ1 (by positivity)
      have hmul := mul_le_mul_of_nonneg_left hinv_s (by positivity :
        0 ≤ √(2 * π) * Real.exp (5 / 2) * 3 * (1 + |s.im|) ^ (s.re + 1 / 2) *
          Real.exp (-(π * |s.im| / 2)))
      -- hmul gives Γ(s+1)*||s||^-1 ≤ (...)* (10/(1+|im|))
      have hpow_shift : (1 + |s.im|) ^ (s.re + 1 / 2) * (1 + |s.im|)⁻¹ =
          (1 + |s.im|) ^ (s.re - 1 / 2) := by
        have hbase : (0 : ℝ) < 1 + |s.im| := by positivity
        rw [← Real.rpow_neg_one, ← Real.rpow_add hbase]
        congr 1; ring
      have hconst : √(2 * π) * Real.exp (5 / 2) * 3 * 10 ≤ 2000 := by
        have hexp : Real.exp (5 / 2) ≤ 18 := by
          have h2 : Real.exp (5 / 2) = Real.exp 2 * Real.exp (1 / 2) := by
            rw [← Real.exp_add]; norm_num
          have he2 : Real.exp 2 ≤ 9 := by
            have h3 := Real.exp_one_lt_three
            calc
              Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
              _ ≤ 3 * 3 := mul_le_mul h3.le h3.le (Real.exp_pos _).le (by norm_num)
              _ = 9 := by norm_num
          have hhalfexp : Real.exp (1 / 2) ≤ 2 := by
            have h := Real.exp_le_exp.mpr
              (show (1 / 2 : ℝ) ≤ Real.log 2 by nlinarith [Real.log_two_gt_d9])
            rwa [Real.exp_log (by norm_num : (0 : ℝ) < 2)] at h
          have hprod := mul_le_mul he2 hhalfexp (Real.exp_pos (1 / 2)).le (by norm_num : (0 : ℝ) ≤ 9)
          nlinarith
        have hsqrt : √(2 * π) ≤ 3 := by
          rw [Real.sqrt_le_left (by positivity)]
          nlinarith [Real.pi_lt_d2]
        have hprod : √(2 * π) * Real.exp (5 / 2) ≤ 3 * 18 :=
          mul_le_mul hsqrt hexp (Real.exp_pos _).le (by norm_num)
        nlinarith
      calc
        ‖Complex.Gamma (s + 1)‖ / ‖s‖
            = ‖Complex.Gamma (s + 1)‖ * ‖s‖⁻¹ := by rw [div_eq_mul_inv]
        _ ≤ (√(2 * π) * Real.exp (5 / 2) * 3 * (1 + |s.im|) ^ (s.re + 1 / 2) *
              Real.exp (-(π * |s.im| / 2))) * ‖s‖⁻¹ := hmul1
        _ ≤ (√(2 * π) * Real.exp (5 / 2) * 3 * (1 + |s.im|) ^ (s.re + 1 / 2) *
              Real.exp (-(π * |s.im| / 2))) * (10 / (1 + |s.im|)) := hmul
        _ = (√(2 * π) * Real.exp (5 / 2) * 3 * 10) *
              ((1 + |s.im|) ^ (s.re + 1 / 2) * (1 + |s.im|)⁻¹) *
              Real.exp (-(π * |s.im| / 2)) := by
            rw [div_eq_mul_inv]; ring
        _ = (√(2 * π) * Real.exp (5 / 2) * 3 * 10) *
              (1 + |s.im|) ^ (s.re - 1 / 2) *
              Real.exp (-(π * |s.im| / 2)) := by rw [hpow_shift]
        _ ≤ 2000 * (1 + |s.im|) ^ (s.re - 1 / 2) *
              Real.exp (-(π * |s.im| / 2)) := by
          have hnonneg : 0 ≤ (1 + |s.im|) ^ (s.re - 1 / 2) *
              Real.exp (-(π * |s.im| / 2)) := by positivity
          nlinarith
    exact hbase_bound 2000 (by norm_num) hΓ
theorem wide_disc_bounds_135_k7q2 {t : ℝ} {z : ℂ}
    (hz : ‖z - LeanLab.PNTPort.DirichletZF.U1482.cen t‖ ≤ 27 / 20) :
    3 / 20 ≤ z.re ∧ ‖z‖ ≤ |t| + 3 := by
  constructor
  · have h1 : |(z - LeanLab.PNTPort.DirichletZF.U1482.cen t).re| ≤
        ‖z - LeanLab.PNTPort.DirichletZF.U1482.cen t‖ := Complex.abs_re_le_norm _
    have h2 : (z - LeanLab.PNTPort.DirichletZF.U1482.cen t).re = z.re - 3 / 2 := by
      simp [LeanLab.PNTPort.DirichletZF.U1482.cen]
    rw [h2] at h1
    have := (abs_le.mp (h1.trans hz)).1
    linarith
  · have h3 : ‖z‖ ≤ ‖z - LeanLab.PNTPort.DirichletZF.U1482.cen t‖ +
        ‖LeanLab.PNTPort.DirichletZF.U1482.cen t‖ := by
      calc
        ‖z‖ = ‖(z - LeanLab.PNTPort.DirichletZF.U1482.cen t) +
            LeanLab.PNTPort.DirichletZF.U1482.cen t‖ := by rw [sub_add_cancel]
        _ ≤ _ := norm_add_le _ _
    have hc := LeanLab.PNTPort.DirichletZF.U1482.norm_cen_le t
    linarith

theorem L_zero_disc_isNTZero_k7q2 {q : ℕ} [NeZero q]
    {χ : DirichletCharacter ℂ q} (hχ1 : χ ≠ 1) {ρ : ℂ} {τ : ℝ}
    (hzero : DirichletCharacter.LFunction χ ρ = 0)
    (hdisc : ‖ρ - LeanLab.PNTPort.DirichletZF.U1482.cen τ‖ ≤ 33 / 25) :
    U1479.IsNTZero χ ρ := by
  have h1 : |(ρ - LeanLab.PNTPort.DirichletZF.U1482.cen τ).re| ≤ 33 / 25 := by
    have := Complex.abs_re_le_norm (ρ - LeanLab.PNTPort.DirichletZF.U1482.cen τ)
    linarith
  have hre_eq : (ρ - LeanLab.PNTPort.DirichletZF.U1482.cen τ).re = ρ.re - 3 / 2 := by
    simp [LeanLab.PNTPort.DirichletZF.U1482.cen]
  rw [hre_eq] at h1
  have hre_low : 0 < ρ.re := by
    have := (abs_le.mp h1).1
    linarith
  have hre_high : ρ.re < 1 := by
    by_contra hnot
    push Not at hnot
    exact DirichletCharacter.LFunction_ne_zero_of_one_le_re (χ := χ) (Or.inl hχ1) hnot hzero
  exact ⟨hzero, hre_low, hre_high⟩

theorem gZ_zero_disc_isNTZero_k7q2 {τ : ℝ} {ρ : ℂ}
    (hzero : LeanLab.PNTPort.DirichletZF.U1482.gZ ρ = 0)
    (hdisc : ‖ρ - LeanLab.PNTPort.DirichletZF.U1482.cen τ‖ ≤ 33 / 25) :
    U1479.IsNTZero (1 : DirichletCharacter ℂ 1) ρ := by
  have hρne1 : ρ ≠ 1 := by
    intro h
    rw [h, LeanLab.PNTPort.DirichletZF.U1482.gZ_one] at hzero
    exact one_ne_zero hzero
  have hζ : riemannZeta ρ = 0 := by
    rw [LeanLab.PNTPort.DirichletZF.U1482.gZ_of_ne hρne1] at hzero
    rcases mul_eq_zero.mp hzero with h | h
    · exact absurd h (sub_ne_zero.mpr hρne1)
    · exact h
  have h1 : |(ρ - LeanLab.PNTPort.DirichletZF.U1482.cen τ).re| ≤ 33 / 25 := by
    have := Complex.abs_re_le_norm (ρ - LeanLab.PNTPort.DirichletZF.U1482.cen τ)
    linarith
  have hre_eq : (ρ - LeanLab.PNTPort.DirichletZF.U1482.cen τ).re = ρ.re - 3 / 2 := by
    simp [LeanLab.PNTPort.DirichletZF.U1482.cen]
  rw [hre_eq] at h1
  have hre_low : 0 < ρ.re := by
    have := (abs_le.mp h1).1
    linarith
  have hre_high : ρ.re < 1 := by
    by_contra hnot
    push Not at hnot
    have hLzero : DirichletCharacter.LFunction (1 : DirichletCharacter ℂ 1) ρ = 0 := by
      rw [DirichletCharacter.LFunction_modOne_eq]
      exact hζ
    have := DirichletCharacter.LFunction_ne_zero_of_one_le_re
      (χ := (1 : DirichletCharacter ℂ 1)) (Or.inr hρne1) hnot
    exact this hLzero
  refine ⟨?_, hre_low, hre_high⟩
  rw [DirichletCharacter.LFunction_modOne_eq]
  exact hζ
theorem mult_ge_one_k7q2 {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hχ : χ.IsPrimitive) {ρ : ℂ} (hρ : U1479.IsNTZero χ ρ) :
    (1 : ℝ) ≤ U1479.mult χ ρ := by
  have hρ1 : ρ ≠ 1 := by
    intro h
    have := hρ.2.2
    rw [h] at this
    norm_num at this
  have hψ : q = 1 ∨ χ ≠ 1 := by
    by_cases hq : q = 1
    · exact Or.inl hq
    · exact Or.inr (U1503.ne_one_of_primitive hχ hq)
  have hAn : AnalyticAt ℂ (DirichletCharacter.LFunction χ) ρ := U1482.L_analyticAt χ hρ1
  have htop : analyticOrderAt (DirichletCharacter.LFunction χ) ρ ≠ ⊤ :=
    U1482.L_ord_ne_top χ hψ hρ1
  have hne0top : analyticOrderAt (DirichletCharacter.LFunction χ) ρ ≠ 0 :=
    hAn.analyticOrderAt_ne_zero.mpr hρ.1
  have hne0 : analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ ≠ 0 := by
    intro hzero
    apply hne0top
    have hcast := Nat.cast_analyticOrderNatAt (f := DirichletCharacter.LFunction χ)
      (z₀ := ρ) htop
    rw [← hcast, hzero]
    simp
  have hge : (1 : ℕ) ≤ analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ :=
    Nat.succ_le_of_lt (Nat.pos_of_ne_zero hne0)
  unfold U1479.mult
  exact_mod_cast hge

end LeanLab.HardyLittlewood1923.Decomp448d

