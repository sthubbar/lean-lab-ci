import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Push
import Mathlib.Tactic.FunProp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.NumberTheory.EulerProduct.DirichletLSeries
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
/-!
Private helper bundle (envelope part A1) for Decomp359g, generated from the
proved developments in Circle419 and Decomp419a. AI wrote the Lean code.
Binary Goldbach is OPEN.
-/
namespace LeanLab.RamareSaouter2003.HelpersEnvA1_k7q2
open Real Complex MeasureTheory Set
set_option maxHeartbeats 6000000
theorem envA1_bundle_k7q2 (logEnv : ℝ → ℝ → ℝ)
    (hlogEnv : ∀ (T φ : ℝ), logEnv T φ =
      (let σ := 5 / 4 + 1.32 * Real.cos φ
       if 5 / 4 ≤ σ then
         Real.log (max 1 ‖riemannZeta ((max (5 / 4) σ : ℝ) : ℂ)‖)
       else if 1 ≤ σ then Real.log (Real.log (T + 1.32))
       else if 0 ≤ σ then
         Real.log ((T - 1.32) ^ 2 / ((T - 1.32) ^ 2 - 4)) +
           (1 - σ) / 2 * Real.log ((T + 1.32) / (2 * π)) + Real.log (Real.log (T + 1.32))
       else (1 / 2 - σ) * Real.log ((T + 1.32) / (2 * π)) + Real.log (Real.log (T + 1.32)))) :
    (∀ (a b : ℂ) (N : ℕ) (E : ℝ), 0 ≤ E → ‖a‖ ≤ Real.exp E → ‖b‖ ≤ Real.exp E →
        Real.log ‖(a ^ N + b ^ N) / 2‖ ≤ (N : ℝ) * E) ∧
    (∀ (σ T : ℝ), 1 < σ →
        ‖riemannZeta ((2 * σ : ℝ) : ℂ) / riemannZeta (σ : ℂ)‖ ≤
          ‖riemannZeta ((σ : ℂ) + T * I)‖) ∧
    (∀ (T φ : ℝ), 1400 ≤ T → 0 ≤ logEnv T φ) ∧
    (∀ T : ℝ, IntervalIntegrable (logEnv T) volume 0 π) ∧
(∀ (s : ℝ), ∀ (hs : 1 < s), ‖riemannZeta (s : ℂ)‖ ≤ ∑' n : ℕ, (n : ℝ) ^ (-s)) ∧
    (∀ {n c : ℝ}, ∀ (hn : 0 < n), ∀ {p k : ℕ}, ∀ (hp : 0 < p), ∀ (hk : 0 < k), ∀ (hc : 0 < c), ∀ (h : 1 ≤ c ^ k * n ^ p), n ^ (-((p : ℝ) / k)) ≤ c) ∧
    (∀ (s : ℝ), ∀ (hs : 1 < s), ∀ {S : ℝ}, ∀ (hS : ∑ n ∈ Finset.range 20, (n : ℝ) ^ (-s) ≤ S), ∑' n : ℕ, (n : ℝ) ^ (-s) ≤ S + (19 : ℝ) ^ (1 - s) / (s - 1)) ∧
    (∑' n : ℕ, (n : ℝ) ^ (-((5 : ℝ) / 4)) ≤ 4.609) ∧
    (∑' n : ℕ, (n : ℝ) ^ (-((3 : ℝ) / 2)) ≤ 2.620) ∧
    (∑' n : ℕ, (n : ℝ) ^ (-((7 : ℝ) / 4)) ≤ 1.967) ∧
    (∑' n : ℕ, (n : ℝ) ^ (-((2 : ℝ) / 1)) ≤ 1.648) ∧
    (∑' n : ℕ, (n : ℝ) ^ (-((9 : ℝ) / 4)) ≤ 1.463) ∧
    (∑' n : ℕ, (n : ℝ) ^ (-((5 : ℝ) / 2)) ≤ 1.344) ∧
    (∀ {s t : ℝ}, ∀ (hs : 1 < s), ∀ (hst : s ≤ t), ∑' n : ℕ, (n : ℝ) ^ (-t) ≤ ∑' n : ℕ, (n : ℝ) ^ (-s)) ∧
    (∀ {a b θ : ℝ}, ∀ (ha : 1 < a), ∀ (hab : a ≤ b), ∀ (hθ0 : 0 ≤ θ), ∀ (hθ1 : θ ≤ 1), ∀ {Ua Ub : ℝ}, ∀ (hUa : 0 < Ua), ∀ (hUb : 0 < Ub), ∀ (hA : ∑' n : ℕ, (n : ℝ) ^ (-a) ≤ Ua), ∀ (hB : ∑' n : ℕ, (n : ℝ) ^ (-b) ≤ Ub), Real.log ‖riemannZeta (((1 - θ) * a + θ * b : ℝ) : ℂ)‖ ≤ (1 - θ) * Real.log Ua + θ * Real.log Ub) ∧
    (∀ {T φ : ℝ}, ∀ (hφ : φ ∈ Set.Icc (0 : ℝ) (π / 2)), logEnv T φ = Real.log (max 1 ‖riemannZeta (((5 : ℝ) / 4 + 1.32 * Real.cos φ : ℝ))‖)) ∧
    (∀ {a b : ℝ}, ∀ (ha : 0 ≤ a), ∀ (hab : a ≤ b), ∀ (hb : b < 1), Real.arcsin b - Real.arcsin a ≤ 2 * (Real.sqrt (1 - a) - Real.sqrt (1 - b)) / Real.sqrt (1 + a)) ∧
    (Real.arcsin ((25 : ℝ)/528) - Real.arcsin ((0 : ℝ)/528) ≤ 0.04793) := by
  have hasProd_nnnorm_k7q2 (f : Nat.Primes → ℂ) (x : ℂ) (hfx : HasProd f x) :
      HasProd (fun p => ‖f p‖₊) ‖x‖₊ := by
    simp only [HasProd, ← nnnorm_prod, SummationFilter.unconditional_filter] at ⊢ hfx
    exact hfx.nnnorm
  have multipliable_nnnorm_k7q2 (f : Nat.Primes → ℂ) (hf : Multipliable f) :
      Multipliable (fun p => ‖f p‖₊) := by
    let ⟨x, hx⟩ := hf
    exact ⟨‖x‖₊, hasProd_nnnorm_k7q2 f x hx⟩
  have multipliable_nnnorm_tprod_k7q2 (f : Nat.Primes → ℂ) (hf : Multipliable f) :
      ‖∏' i, f i‖₊ = ∏' i, ‖f i‖₊ := by
    exact (hasProd_nnnorm_k7q2 f (∏' i, f i) hf.hasProd).tprod_eq.symm
  have center_euler_lower (σ T : ℝ) (hσ : 1 < σ) :
      ‖riemannZeta ((2 * σ : ℝ) : ℂ) / riemannZeta (σ : ℂ)‖ ≤
        ‖riemannZeta ((σ : ℂ) + T * I)‖ := by
    have mp : ∀ {s : ℂ}, 1 < s.re → Multipliable fun p : Nat.Primes =>
        (1 - (p : ℂ) ^ (-s))⁻¹ := fun hs => ⟨_, riemannZeta_eulerProduct_hasProd hs⟩
    have h₁ : 1 < (σ : ℂ).re := by simpa using hσ
    have h₂ : 1 < ((2 * σ : ℝ) : ℂ).re := by simp; linarith
    have h₃ : 1 < ((σ : ℂ) + T * I).re := by simpa using hσ
    suffices h : ‖riemannZeta ((2 * σ : ℝ) : ℂ) / riemannZeta (σ : ℂ)‖₊ ≤
        ‖riemannZeta ((σ : ℂ) + T * I)‖₊ by exact_mod_cast h
    rw [nnnorm_div, div_le_iff₀ (nnnorm_pos.mpr (riemannZeta_ne_zero_of_one_lt_re h₁)),
      ← riemannZeta_eulerProduct_tprod h₁, ← riemannZeta_eulerProduct_tprod h₂,
      ← riemannZeta_eulerProduct_tprod h₃, multipliable_nnnorm_tprod_k7q2 _ (mp h₁), multipliable_nnnorm_tprod_k7q2 _ (mp h₂),
      multipliable_nnnorm_tprod_k7q2 _ (mp h₃), ← (multipliable_nnnorm_k7q2 _ (mp h₃)).tprod_mul (multipliable_nnnorm_k7q2 _ (mp h₁))]
    refine (multipliable_nnnorm_k7q2 _ (mp h₂)).tprod_le_tprod (fun p => ?_) ((multipliable_nnnorm_k7q2 _ (mp h₃)).mul (multipliable_nnnorm_k7q2 _ (mp h₁)))
    simp only [nnnorm_inv, ← mul_inv]
    have hfact : ‖1 - (p : ℂ) ^ (-((2 * σ : ℝ) : ℂ))‖₊ =
        ‖1 + (p : ℂ) ^ (-(σ : ℂ))‖₊ * ‖1 - (p : ℂ) ^ (-(σ : ℂ))‖₊ := by
      rw [← nnnorm_mul]
      congr 1
      have hh : (p : ℂ) ^ (-((2 * σ : ℝ) : ℂ)) = ((p : ℂ) ^ (-(σ : ℂ))) ^ 2 := by
        convert Complex.cpow_nat_mul (p : ℂ) 2 (-(σ : ℂ)) using 2 <;> push_cast <;> ring
      calc
        _ = 1 - ((p : ℂ) ^ (-(σ : ℂ))) ^ 2 := congrArg (fun w : ℂ => 1 - w) hh
        _ = _ := by ring
    have hne : ∀ {s : ℂ}, 1 < s.re → (1 - (p : ℂ) ^ (-s)) ≠ 0 :=
      fun hs => Complex.one_sub_prime_cpow_ne_zero p.2 hs
    rw [inv_le_inv₀, hfact]
    · apply _root_.mul_le_mul_left
      rw [← norm_toNNReal, ← norm_toNNReal]
      apply Real.toNNReal_le_toNNReal
      calc
        ‖1 - (p : ℂ) ^ (-((σ : ℂ) + T * I))‖ ≤
            1 + ‖(p : ℂ) ^ (-((σ : ℂ) + T * I))‖ := by
          simpa using norm_sub_le (1 : ℂ) ((p : ℂ) ^ (-((σ : ℂ) + T * I)))
        _ = ‖1 + (p : ℂ) ^ (-(σ : ℂ))‖ := by
          have hpos : 0 ≤ 1 + (p : ℝ) ^ (-σ) := by positivity
          rw [Complex.norm_natCast_cpow_of_pos p.2.pos]
          simp only [neg_re, add_re, ofReal_re, mul_re, ofReal_im, I_re, I_im,
            mul_zero, zero_mul, sub_self, add_zero]
          rw [← Real.norm_of_nonneg hpos, ← Complex.norm_real, Complex.ofReal_add,
            Complex.ofReal_cpow (Nat.cast_nonneg (p : ℕ))]
          simp
    · exact norm_pos_iff.mpr (hne h₂)
    · exact mul_pos (norm_pos_iff.mpr (hne h₃)) (norm_pos_iff.mpr (hne h₁))
  have log_average_pow_le (a b : ℂ) (N : ℕ) (E : ℝ) (hE : 0 ≤ E)
      (ha : ‖a‖ ≤ Real.exp E) (hb : ‖b‖ ≤ Real.exp E) :
      Real.log ‖(a ^ N + b ^ N) / 2‖ ≤ (N : ℝ) * E := by
    have hn : ‖(a ^ N + b ^ N) / 2‖ ≤ Real.exp ((N : ℝ) * E) := by
      rw [norm_div, Complex.norm_ofNat]
      have h := norm_add_le (a ^ N) (b ^ N)
      rw [norm_pow, norm_pow] at h
      have hpa := pow_le_pow_left₀ (norm_nonneg a) ha N
      have hpb := pow_le_pow_left₀ (norm_nonneg b) hb N
      rw [← Real.exp_nat_mul] at hpa hpb
      linarith
    by_cases hz : (a ^ N + b ^ N) / 2 = 0
    · simp only [hz, norm_zero, Real.log_zero]
      positivity
    · exact (Real.log_le_iff_le_exp (norm_pos_iff.mpr hz)).mpr hn
  have logEnvelope_nonneg (T φ : ℝ) (hT : 1400 ≤ T) : 0 ≤ logEnv T φ := by
    have ht : 1 ≤ Real.log (T + 1.32) := by
      have he : Real.exp 1 ≤ T + 1.32 := by
        have h := Real.exp_one_lt_d9
        linarith
      have h := Real.log_le_log (Real.exp_pos 1) he
      rwa [Real.log_exp] at h
    have hl := Real.log_nonneg ht
    have hb : 0 ≤ Real.log ((T + 1.32) / (2 * π)) := by
      apply Real.log_nonneg
      apply (one_le_div (by positivity : 0 < 2 * π)).mpr
      linarith [Real.pi_lt_four]
    have hc : 0 ≤ Real.log ((T - 1.32) ^ 2 / ((T - 1.32) ^ 2 - 4)) := by
      apply Real.log_nonneg
      have hd : 0 < (T - 1.32) ^ 2 - 4 := by nlinarith
      exact (one_le_div hd).mpr (by linarith)
    rw [hlogEnv]
    dsimp only
    split_ifs with h₁ h₂ h₃
    · exact Real.log_nonneg (le_max_left _ _)
    · exact hl
    · have he : 0 ≤ (1 - (5 / 4 + 1.32 * Real.cos φ)) / 2 := by linarith
      exact add_nonneg (add_nonneg hc (mul_nonneg he hb)) hl
    · have he : 0 ≤ 1 / 2 - (5 / 4 + 1.32 * Real.cos φ) := by linarith
      exact add_nonneg (mul_nonneg he hb) hl
  have logEnvelope_integrable (T : ℝ) :
      IntervalIntegrable (logEnv T) volume 0 π := by
    classical
    have hc : Continuous (fun φ : ℝ => 5 / 4 + 1.32 * Real.cos φ) := by fun_prop
    have hz : Continuous (fun φ : ℝ =>
        riemannZeta ((max (5 / 4) (5 / 4 + 1.32 * Real.cos φ) : ℝ) : ℂ)) := by
      apply continuous_iff_continuousAt.mpr
      intro φ
      apply (differentiableAt_riemannZeta ?_).continuousAt.comp
      · exact (Complex.continuous_ofReal.comp (continuous_const.max hc)).continuousAt
      · intro h
        have he := congrArg Complex.re h
        have hh := le_max_left (5 / 4 : ℝ) (5 / 4 + 1.32 * Real.cos φ)
        simp only [Complex.ofReal_re, Complex.one_re] at he
        linarith
    have hfirst : Continuous (fun φ : ℝ =>
        Real.log (max 1 ‖riemannZeta ((max (5 / 4) (5 / 4 + 1.32 * Real.cos φ) : ℝ) : ℂ)‖)) :=
      (continuous_const.max hz.norm).log (fun φ => ne_of_gt (lt_of_lt_of_le zero_lt_one (le_max_left _ _)))
    have hite {p : ℝ → Prop} {f g : ℝ → ℝ}
        (hp : MeasurableSet {φ | p φ})
        (hf : IntervalIntegrable f volume 0 π) (hg : IntervalIntegrable g volume 0 π) :
        IntervalIntegrable (fun φ => if p φ then f φ else g φ) volume 0 π := by
      apply intervalIntegrable_iff.mpr
      exact Integrable.piecewise hp.nullMeasurableSet hf.def'.integrableOn hg.def'.integrableOn
    have hlogEnvT : logEnv T = fun φ => (let σ := 5 / 4 + 1.32 * Real.cos φ
        if 5 / 4 ≤ σ then Real.log (max 1 ‖riemannZeta ((max (5 / 4) σ : ℝ) : ℂ)‖)
        else if 1 ≤ σ then Real.log (Real.log (T + 1.32))
        else if 0 ≤ σ then Real.log ((T - 1.32) ^ 2 / ((T - 1.32) ^ 2 - 4)) +
          (1 - σ) / 2 * Real.log ((T + 1.32) / (2 * π)) + Real.log (Real.log (T + 1.32))
        else (1 / 2 - σ) * Real.log ((T + 1.32) / (2 * π)) + Real.log (Real.log (T + 1.32))) := by
      funext φ
      rw [hlogEnv]
    rw [hlogEnvT]
    apply hite (isClosed_le continuous_const hc).measurableSet (hfirst.intervalIntegrable 0 π)
    apply hite (isClosed_le continuous_const hc).measurableSet intervalIntegrable_const
    apply hite (isClosed_le continuous_const hc).measurableSet
    · exact (by fun_prop : Continuous (fun φ : ℝ =>
          Real.log ((T - 1.32) ^ 2 / ((T - 1.32) ^ 2 - 4)) +
            (1 - (5 / 4 + 1.32 * Real.cos φ)) / 2 * Real.log ((T + 1.32) / (2 * π)) +
              Real.log (Real.log (T + 1.32)))).intervalIntegrable _ _
    · exact (by fun_prop : Continuous (fun φ : ℝ =>
          (1 / 2 - (5 / 4 + 1.32 * Real.cos φ)) * Real.log ((T + 1.32) / (2 * π)) +
            Real.log (Real.log (T + 1.32)))).intervalIntegrable _ _
  have zeta_norm_le_tsum (s : ℝ) (hs : 1 < s) :
      ‖riemannZeta (s : ℂ)‖ ≤ ∑' n : ℕ, (n : ℝ) ^ (-s) := by
    have hre : 1 < ((s : ℂ)).re := by simpa using hs
    have hterm : ∀ n : ℕ, ‖(1 : ℂ) / (n : ℂ) ^ (s : ℂ)‖ = (n : ℝ) ^ (-s) := by
      intro n
      rcases Nat.eq_zero_or_pos n with hn | hn
      · subst hn
        have h0 : ((0 : ℂ)) ^ (s : ℂ) = 0 := by
          rw [Complex.zero_cpow]
          simp only [Complex.ofReal_ne_zero]
          linarith
        simp [h0, Real.zero_rpow (by linarith : (-s) ≠ 0)]
      · have hn' : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
        rw [norm_div, norm_one, Complex.norm_natCast_cpow_of_pos hn, Complex.ofReal_re, one_div,
          Real.rpow_neg hn']
    have hsummable : Summable fun n : ℕ => ‖(1 : ℂ) / (n : ℂ) ^ (s : ℂ)‖ := by
      have h : Summable fun n : ℕ => (n : ℝ) ^ (-s) :=
        Real.summable_nat_rpow.2 (by linarith)
      exact h.congr (fun n => (hterm n).symm)
    calc ‖riemannZeta (s : ℂ)‖
        = ‖∑' n : ℕ, (1 : ℂ) / (n : ℂ) ^ (s : ℂ)‖ := by
          rw [zeta_eq_tsum_one_div_nat_cpow hre]
      _ ≤ ∑' n : ℕ, ‖(1 : ℂ) / (n : ℂ) ^ (s : ℂ)‖ := norm_tsum_le_tsum_norm hsummable
      _ = ∑' n : ℕ, (n : ℝ) ^ (-s) := tsum_congr hterm
  have rpow_rat_le {n c : ℝ} (hn : 0 < n) {p k : ℕ} (hp : 0 < p) (hk : 0 < k) (hc : 0 < c)
      (h : 1 ≤ c ^ k * n ^ p) : n ^ (-((p : ℝ) / k)) ≤ c := by
    rw [← neg_div]
    have hn0 : (0 : ℝ) ≤ n := le_of_lt hn
    have hc0 : (0 : ℝ) ≤ c := le_of_lt hc
    have hk0 : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
    have hexp : (-(p : ℝ) / k) = (-(p : ℝ)) * (1 / (k : ℝ)) := by field_simp
    rw [hexp, Real.rpow_mul hn0]
    have key : n ^ (-(p : ℝ)) ≤ c ^ (k : ℝ) := by
      rw [Real.rpow_neg hn0, Real.rpow_natCast, Real.rpow_natCast, ← one_div, div_le_iff₀ (pow_pos hn p)]
      simpa only [mul_comm] using h
    calc (n ^ (-(p : ℝ))) ^ (1 / (k : ℝ))
        ≤ (c ^ (k : ℝ)) ^ (1 / (k : ℝ)) := Real.rpow_le_rpow (Real.rpow_nonneg hn0 _) key (by positivity)
      _ = c := by
          rw [← Real.rpow_mul hc0, show (k : ℝ) * (1 / (k : ℝ)) = 1 by field_simp, Real.rpow_one]
  have tsum_rpow_le_of (s : ℝ) (hs : 1 < s) {S : ℝ}
      (hS : ∑ n ∈ Finset.range 20, (n : ℝ) ^ (-s) ≤ S) :
      ∑' n : ℕ, (n : ℝ) ^ (-s) ≤ S + (19 : ℝ) ^ (1 - s) / (s - 1) := by
    have hs0 : (0 : ℝ) < s - 1 := by linarith
    have hsumm : Summable fun n : ℕ => (n : ℝ) ^ (-s) := Real.summable_nat_rpow.2 (by linarith)
    have hle : ∑ n ∈ Finset.range 20, (n : ℝ) ^ (-s) ≤ ∑' n : ℕ, (n : ℝ) ^ (-s) :=
      hsumm.sum_le_tsum (Finset.range 20) fun i _ => by positivity
    have hcast : (((20 : ℕ) : ℝ) - 1) = 19 := by norm_num
    have hanti : AntitoneOn (fun t : ℝ => t ^ (-s)) (Set.Ici (((20 : ℕ) : ℝ) - 1)) := by
      intro x hx y hy hxy
      simp only [Set.mem_Ici] at hx hy
      have hx0 : (0 : ℝ) ≤ x := le_trans (by norm_num [hcast]) hx
      have hy0 : (0 : ℝ) ≤ y := le_trans hx0 hxy
      have hxy' : x ^ s ≤ y ^ s := Real.rpow_le_rpow hx0 hxy (le_of_lt (by linarith))
      show y ^ (-s) ≤ x ^ (-s)
      rw [Real.rpow_neg hx0, Real.rpow_neg hy0]
      simpa only [one_div] using one_div_le_one_div_of_le (by positivity : (0:ℝ) < x ^ s) hxy'
    have hint : IntegrableOn (fun t : ℝ => t ^ (-s)) (Set.Ioi (((20 : ℕ) : ℝ) - 1)) := by
      rw [hcast]
      exact integrableOn_Ioi_rpow_of_lt (by linarith : -s < -1) (by norm_num)
    have hnn : ∀ t ∈ Set.Ioi (((20 : ℕ) : ℝ) - 1), 0 ≤ t ^ (-s) := by
      intro t ht
      simp only [Set.mem_Ioi] at ht
      exact Real.rpow_nonneg (le_of_lt (lt_of_le_of_lt (by norm_num [hcast]) ht)) _
    have hkey := AntitoneOn.abs_tsum_sub_sum_range_le_integral (f := fun t : ℝ => t ^ (-s))
      (N := 20) (by norm_num) hanti hint hnn
    have hval : (∫ x : ℝ in Set.Ioi (((20 : ℕ) : ℝ) - 1), x ^ (-s)) = (19 : ℝ) ^ (1 - s) / (s - 1) := by
      rw [hcast, integral_Ioi_rpow_of_lt (by linarith : -s < -1) (by norm_num : (0 : ℝ) < 19),
        show (-s + 1) = -(s - 1) by ring, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 19)]
      field_simp
      rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 19), show (s - 1) + (1 - s) = 0 by ring,
        Real.rpow_zero]
    rw [hval] at hkey
    have h2 := abs_le.mp hkey
    linarith [h2.1, h2.2, hle]
  have zsum_54 : ∑' n : ℕ, (n : ℝ) ^ (-((5 : ℝ) / 4)) ≤ 4.609 := by
    have t2 : (2 : ℝ) ^ (-((5 : ℝ) / 4)) ≤ 0.4205 := by
      simpa using rpow_rat_le (n := 2) (p := 5) (k := 4) (c := 0.4205) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have t3 : (3 : ℝ) ^ (-((5 : ℝ) / 4)) ≤ 0.2533 := by
      simpa using rpow_rat_le (n := 3) (p := 5) (k := 4) (c := 0.2533) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have t4 : (4 : ℝ) ^ (-((5 : ℝ) / 4)) ≤ 0.1768 := by
      simpa using rpow_rat_le (n := 4) (p := 5) (k := 4) (c := 0.1768) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have t5 : (5 : ℝ) ^ (-((5 : ℝ) / 4)) ≤ 0.1338 := by
      simpa using rpow_rat_le (n := 5) (p := 5) (k := 4) (c := 0.1338) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have t6 : (6 : ℝ) ^ (-((5 : ℝ) / 4)) ≤ 0.1065 := by
      simpa using rpow_rat_le (n := 6) (p := 5) (k := 4) (c := 0.1065) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have t7 : (7 : ℝ) ^ (-((5 : ℝ) / 4)) ≤ 0.0879 := by
      simpa using rpow_rat_le (n := 7) (p := 5) (k := 4) (c := 0.0879) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have t8 : (8 : ℝ) ^ (-((5 : ℝ) / 4)) ≤ 0.0744 := by
      simpa using rpow_rat_le (n := 8) (p := 5) (k := 4) (c := 0.0744) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have t9 : (9 : ℝ) ^ (-((5 : ℝ) / 4)) ≤ 0.0642 := by
      simpa using rpow_rat_le (n := 9) (p := 5) (k := 4) (c := 0.0642) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have t10 : (10 : ℝ) ^ (-((5 : ℝ) / 4)) ≤ 0.0563 := by
      simpa using rpow_rat_le (n := 10) (p := 5) (k := 4) (c := 0.0563) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have t11 : (11 : ℝ) ^ (-((5 : ℝ) / 4)) ≤ 0.05 := by
      simpa using rpow_rat_le (n := 11) (p := 5) (k := 4) (c := 0.05) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have t12 : (12 : ℝ) ^ (-((5 : ℝ) / 4)) ≤ 0.0448 := by
      simpa using rpow_rat_le (n := 12) (p := 5) (k := 4) (c := 0.0448) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have t13 : (13 : ℝ) ^ (-((5 : ℝ) / 4)) ≤ 0.0406 := by
      simpa using rpow_rat_le (n := 13) (p := 5) (k := 4) (c := 0.0406) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have t14 : (14 : ℝ) ^ (-((5 : ℝ) / 4)) ≤ 0.037 := by
      simpa using rpow_rat_le (n := 14) (p := 5) (k := 4) (c := 0.037) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have t15 : (15 : ℝ) ^ (-((5 : ℝ) / 4)) ≤ 0.0339 := by
      simpa using rpow_rat_le (n := 15) (p := 5) (k := 4) (c := 0.0339) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have t16 : (16 : ℝ) ^ (-((5 : ℝ) / 4)) ≤ 0.0313 := by
      simpa using rpow_rat_le (n := 16) (p := 5) (k := 4) (c := 0.0313) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have t17 : (17 : ℝ) ^ (-((5 : ℝ) / 4)) ≤ 0.029 := by
      simpa using rpow_rat_le (n := 17) (p := 5) (k := 4) (c := 0.029) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have t18 : (18 : ℝ) ^ (-((5 : ℝ) / 4)) ≤ 0.027 := by
      simpa using rpow_rat_le (n := 18) (p := 5) (k := 4) (c := 0.027) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have t19 : (19 : ℝ) ^ (-((5 : ℝ) / 4)) ≤ 0.0253 := by
      simpa using rpow_rat_le (n := 19) (p := 5) (k := 4) (c := 0.0253) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hS : ∑ n ∈ Finset.range 20, (n : ℝ) ^ (-((5 : ℝ) / 4)) ≤ 2.693 := by
      have z0 : (0:ℝ) ^ (-((5 : ℝ) / 4)) = 0 := Real.zero_rpow (by norm_num)
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, z0, Real.one_rpow, zero_add]
      linarith
    have hI := tsum_rpow_le_of (s := (5 : ℝ) / 4) (by norm_num) hS
    have hT : (19:ℝ) ^ (1 - (5 : ℝ) / 4) / ((5 : ℝ) / 4 - 1) ≤ 1.916 := by
      rw [div_le_iff₀ (by norm_num : (0:ℝ) < (5 : ℝ) / 4 - 1)]
      have h19 : (19:ℝ) ^ (-((1 : ℝ) / 4)) ≤ 1.916 * ((5 : ℝ) / 4 - 1) := by
        simpa using rpow_rat_le (n := 19) (p := 1) (k := 4) (c := 1.916 * ((5 : ℝ) / 4 - 1)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      rwa [show (1:ℝ) - (5 : ℝ) / 4 = -((1 : ℝ) / 4) by norm_num]
    linarith
  have zsum_32 : ∑' n : ℕ, (n : ℝ) ^ (-((3 : ℝ) / 2)) ≤ 2.620 := by
    have t2 : (2 : ℝ) ^ (-((3 : ℝ) / 2)) ≤ 0.3536 := by
      simpa using rpow_rat_le (n := 2) (p := 3) (k := 2) (c := 0.3536) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have t3 : (3 : ℝ) ^ (-((3 : ℝ) / 2)) ≤ 0.1925 := by
      simpa using rpow_rat_le (n := 3) (p := 3) (k := 2) (c := 0.1925) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have t4 : (4 : ℝ) ^ (-((3 : ℝ) / 2)) ≤ 0.125 := by
      simpa using rpow_rat_le (n := 4) (p := 3) (k := 2) (c := 0.125) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have t5 : (5 : ℝ) ^ (-((3 : ℝ) / 2)) ≤ 0.0895 := by
      simpa using rpow_rat_le (n := 5) (p := 3) (k := 2) (c := 0.0895) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have t6 : (6 : ℝ) ^ (-((3 : ℝ) / 2)) ≤ 0.0681 := by
      simpa using rpow_rat_le (n := 6) (p := 3) (k := 2) (c := 0.0681) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have t7 : (7 : ℝ) ^ (-((3 : ℝ) / 2)) ≤ 0.054 := by
      simpa using rpow_rat_le (n := 7) (p := 3) (k := 2) (c := 0.054) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have t8 : (8 : ℝ) ^ (-((3 : ℝ) / 2)) ≤ 0.0442 := by
      simpa using rpow_rat_le (n := 8) (p := 3) (k := 2) (c := 0.0442) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have t9 : (9 : ℝ) ^ (-((3 : ℝ) / 2)) ≤ 0.0371 := by
      simpa using rpow_rat_le (n := 9) (p := 3) (k := 2) (c := 0.0371) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have t10 : (10 : ℝ) ^ (-((3 : ℝ) / 2)) ≤ 0.0317 := by
      simpa using rpow_rat_le (n := 10) (p := 3) (k := 2) (c := 0.0317) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have t11 : (11 : ℝ) ^ (-((3 : ℝ) / 2)) ≤ 0.0275 := by
      simpa using rpow_rat_le (n := 11) (p := 3) (k := 2) (c := 0.0275) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have t12 : (12 : ℝ) ^ (-((3 : ℝ) / 2)) ≤ 0.0241 := by
      simpa using rpow_rat_le (n := 12) (p := 3) (k := 2) (c := 0.0241) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have t13 : (13 : ℝ) ^ (-((3 : ℝ) / 2)) ≤ 0.0214 := by
      simpa using rpow_rat_le (n := 13) (p := 3) (k := 2) (c := 0.0214) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have t14 : (14 : ℝ) ^ (-((3 : ℝ) / 2)) ≤ 0.0191 := by
      simpa using rpow_rat_le (n := 14) (p := 3) (k := 2) (c := 0.0191) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have t15 : (15 : ℝ) ^ (-((3 : ℝ) / 2)) ≤ 0.0173 := by
      simpa using rpow_rat_le (n := 15) (p := 3) (k := 2) (c := 0.0173) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have t16 : (16 : ℝ) ^ (-((3 : ℝ) / 2)) ≤ 0.0157 := by
      simpa using rpow_rat_le (n := 16) (p := 3) (k := 2) (c := 0.0157) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have t17 : (17 : ℝ) ^ (-((3 : ℝ) / 2)) ≤ 0.0143 := by
      simpa using rpow_rat_le (n := 17) (p := 3) (k := 2) (c := 0.0143) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have t18 : (18 : ℝ) ^ (-((3 : ℝ) / 2)) ≤ 0.0131 := by
      simpa using rpow_rat_le (n := 18) (p := 3) (k := 2) (c := 0.0131) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have t19 : (19 : ℝ) ^ (-((3 : ℝ) / 2)) ≤ 0.0121 := by
      simpa using rpow_rat_le (n := 19) (p := 3) (k := 2) (c := 0.0121) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hS : ∑ n ∈ Finset.range 20, (n : ℝ) ^ (-((3 : ℝ) / 2)) ≤ 2.161 := by
      have z0 : (0:ℝ) ^ (-((3 : ℝ) / 2)) = 0 := Real.zero_rpow (by norm_num)
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, z0, Real.one_rpow, zero_add]
      linarith
    have hI := tsum_rpow_le_of (s := (3 : ℝ) / 2) (by norm_num) hS
    have hT : (19:ℝ) ^ (1 - (3 : ℝ) / 2) / ((3 : ℝ) / 2 - 1) ≤ 0.459 := by
      rw [div_le_iff₀ (by norm_num : (0:ℝ) < (3 : ℝ) / 2 - 1)]
      have h19 : (19:ℝ) ^ (-((1 : ℝ) / 2)) ≤ 0.459 * ((3 : ℝ) / 2 - 1) := by
        simpa using rpow_rat_le (n := 19) (p := 1) (k := 2) (c := 0.459 * ((3 : ℝ) / 2 - 1)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      rwa [show (1:ℝ) - (3 : ℝ) / 2 = -((1 : ℝ) / 2) by norm_num]
    linarith
  have zsum_74 : ∑' n : ℕ, (n : ℝ) ^ (-((7 : ℝ) / 4)) ≤ 1.967 := by
    have t2 : (2 : ℝ) ^ (-((7 : ℝ) / 4)) ≤ 0.2974 := by
      simpa using rpow_rat_le (n := 2) (p := 7) (k := 4) (c := 0.2974) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have t3 : (3 : ℝ) ^ (-((7 : ℝ) / 4)) ≤ 0.1463 := by
      simpa using rpow_rat_le (n := 3) (p := 7) (k := 4) (c := 0.1463) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have t4 : (4 : ℝ) ^ (-((7 : ℝ) / 4)) ≤ 0.0884 := by
      simpa using rpow_rat_le (n := 4) (p := 7) (k := 4) (c := 0.0884) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have t5 : (5 : ℝ) ^ (-((7 : ℝ) / 4)) ≤ 0.0599 := by
      simpa using rpow_rat_le (n := 5) (p := 7) (k := 4) (c := 0.0599) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have t6 : (6 : ℝ) ^ (-((7 : ℝ) / 4)) ≤ 0.0435 := by
      simpa using rpow_rat_le (n := 6) (p := 7) (k := 4) (c := 0.0435) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have t7 : (7 : ℝ) ^ (-((7 : ℝ) / 4)) ≤ 0.0332 := by
      simpa using rpow_rat_le (n := 7) (p := 7) (k := 4) (c := 0.0332) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have t8 : (8 : ℝ) ^ (-((7 : ℝ) / 4)) ≤ 0.0263 := by
      simpa using rpow_rat_le (n := 8) (p := 7) (k := 4) (c := 0.0263) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have t9 : (9 : ℝ) ^ (-((7 : ℝ) / 4)) ≤ 0.0214 := by
      simpa using rpow_rat_le (n := 9) (p := 7) (k := 4) (c := 0.0214) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have t10 : (10 : ℝ) ^ (-((7 : ℝ) / 4)) ≤ 0.0178 := by
      simpa using rpow_rat_le (n := 10) (p := 7) (k := 4) (c := 0.0178) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have t11 : (11 : ℝ) ^ (-((7 : ℝ) / 4)) ≤ 0.0151 := by
      simpa using rpow_rat_le (n := 11) (p := 7) (k := 4) (c := 0.0151) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have t12 : (12 : ℝ) ^ (-((7 : ℝ) / 4)) ≤ 0.013 := by
      simpa using rpow_rat_le (n := 12) (p := 7) (k := 4) (c := 0.013) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have t13 : (13 : ℝ) ^ (-((7 : ℝ) / 4)) ≤ 0.0113 := by
      simpa using rpow_rat_le (n := 13) (p := 7) (k := 4) (c := 0.0113) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have t14 : (14 : ℝ) ^ (-((7 : ℝ) / 4)) ≤ 0.0099 := by
      simpa using rpow_rat_le (n := 14) (p := 7) (k := 4) (c := 0.0099) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have t15 : (15 : ℝ) ^ (-((7 : ℝ) / 4)) ≤ 0.0088 := by
      simpa using rpow_rat_le (n := 15) (p := 7) (k := 4) (c := 0.0088) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have t16 : (16 : ℝ) ^ (-((7 : ℝ) / 4)) ≤ 0.0079 := by
      simpa using rpow_rat_le (n := 16) (p := 7) (k := 4) (c := 0.0079) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have t17 : (17 : ℝ) ^ (-((7 : ℝ) / 4)) ≤ 0.0071 := by
      simpa using rpow_rat_le (n := 17) (p := 7) (k := 4) (c := 0.0071) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have t18 : (18 : ℝ) ^ (-((7 : ℝ) / 4)) ≤ 0.0064 := by
      simpa using rpow_rat_le (n := 18) (p := 7) (k := 4) (c := 0.0064) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have t19 : (19 : ℝ) ^ (-((7 : ℝ) / 4)) ≤ 0.0058 := by
      simpa using rpow_rat_le (n := 19) (p := 7) (k := 4) (c := 0.0058) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hS : ∑ n ∈ Finset.range 20, (n : ℝ) ^ (-((7 : ℝ) / 4)) ≤ 1.82 := by
      have z0 : (0:ℝ) ^ (-((7 : ℝ) / 4)) = 0 := Real.zero_rpow (by norm_num)
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, z0, Real.one_rpow, zero_add]
      linarith
    have hI := tsum_rpow_le_of (s := (7 : ℝ) / 4) (by norm_num) hS
    have hT : (19:ℝ) ^ (1 - (7 : ℝ) / 4) / ((7 : ℝ) / 4 - 1) ≤ 0.147 := by
      rw [div_le_iff₀ (by norm_num : (0:ℝ) < (7 : ℝ) / 4 - 1)]
      have h19 : (19:ℝ) ^ (-((3 : ℝ) / 4)) ≤ 0.147 * ((7 : ℝ) / 4 - 1) := by
        simpa using rpow_rat_le (n := 19) (p := 3) (k := 4) (c := 0.147 * ((7 : ℝ) / 4 - 1)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      rwa [show (1:ℝ) - (7 : ℝ) / 4 = -((3 : ℝ) / 4) by norm_num]
    linarith
  have zsum_2 : ∑' n : ℕ, (n : ℝ) ^ (-((2 : ℝ) / 1)) ≤ 1.648 := by
    have t2 : (2 : ℝ) ^ (-((2 : ℝ) / 1)) ≤ 0.25 := by
      simpa using rpow_rat_le (n := 2) (p := 2) (k := 1) (c := 0.25) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have t3 : (3 : ℝ) ^ (-((2 : ℝ) / 1)) ≤ 0.1112 := by
      simpa using rpow_rat_le (n := 3) (p := 2) (k := 1) (c := 0.1112) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have t4 : (4 : ℝ) ^ (-((2 : ℝ) / 1)) ≤ 0.0625 := by
      simpa using rpow_rat_le (n := 4) (p := 2) (k := 1) (c := 0.0625) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have t5 : (5 : ℝ) ^ (-((2 : ℝ) / 1)) ≤ 0.04 := by
      simpa using rpow_rat_le (n := 5) (p := 2) (k := 1) (c := 0.04) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have t6 : (6 : ℝ) ^ (-((2 : ℝ) / 1)) ≤ 0.0278 := by
      simpa using rpow_rat_le (n := 6) (p := 2) (k := 1) (c := 0.0278) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have t7 : (7 : ℝ) ^ (-((2 : ℝ) / 1)) ≤ 0.0205 := by
      simpa using rpow_rat_le (n := 7) (p := 2) (k := 1) (c := 0.0205) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have t8 : (8 : ℝ) ^ (-((2 : ℝ) / 1)) ≤ 0.0157 := by
      simpa using rpow_rat_le (n := 8) (p := 2) (k := 1) (c := 0.0157) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have t9 : (9 : ℝ) ^ (-((2 : ℝ) / 1)) ≤ 0.0124 := by
      simpa using rpow_rat_le (n := 9) (p := 2) (k := 1) (c := 0.0124) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have t10 : (10 : ℝ) ^ (-((2 : ℝ) / 1)) ≤ 0.01 := by
      simpa using rpow_rat_le (n := 10) (p := 2) (k := 1) (c := 0.01) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have t11 : (11 : ℝ) ^ (-((2 : ℝ) / 1)) ≤ 0.0083 := by
      simpa using rpow_rat_le (n := 11) (p := 2) (k := 1) (c := 0.0083) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have t12 : (12 : ℝ) ^ (-((2 : ℝ) / 1)) ≤ 0.007 := by
      simpa using rpow_rat_le (n := 12) (p := 2) (k := 1) (c := 0.007) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have t13 : (13 : ℝ) ^ (-((2 : ℝ) / 1)) ≤ 0.006 := by
      simpa using rpow_rat_le (n := 13) (p := 2) (k := 1) (c := 0.006) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have t14 : (14 : ℝ) ^ (-((2 : ℝ) / 1)) ≤ 0.0052 := by
      simpa using rpow_rat_le (n := 14) (p := 2) (k := 1) (c := 0.0052) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have t15 : (15 : ℝ) ^ (-((2 : ℝ) / 1)) ≤ 0.0045 := by
      simpa using rpow_rat_le (n := 15) (p := 2) (k := 1) (c := 0.0045) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have t16 : (16 : ℝ) ^ (-((2 : ℝ) / 1)) ≤ 0.004 := by
      simpa using rpow_rat_le (n := 16) (p := 2) (k := 1) (c := 0.004) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have t17 : (17 : ℝ) ^ (-((2 : ℝ) / 1)) ≤ 0.0035 := by
      simpa using rpow_rat_le (n := 17) (p := 2) (k := 1) (c := 0.0035) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have t18 : (18 : ℝ) ^ (-((2 : ℝ) / 1)) ≤ 0.0031 := by
      simpa using rpow_rat_le (n := 18) (p := 2) (k := 1) (c := 0.0031) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have t19 : (19 : ℝ) ^ (-((2 : ℝ) / 1)) ≤ 0.0028 := by
      simpa using rpow_rat_le (n := 19) (p := 2) (k := 1) (c := 0.0028) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hS : ∑ n ∈ Finset.range 20, (n : ℝ) ^ (-((2 : ℝ) / 1)) ≤ 1.595 := by
      have z0 : (0:ℝ) ^ (-((2 : ℝ) / 1)) = 0 := Real.zero_rpow (by norm_num)
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, z0, Real.one_rpow, zero_add]
      linarith
    have hI := tsum_rpow_le_of (s := (2 : ℝ) / 1) (by norm_num) hS
    have hT : (19:ℝ) ^ (1 - (2 : ℝ) / 1) / ((2 : ℝ) / 1 - 1) ≤ 0.053 := by
      rw [div_le_iff₀ (by norm_num : (0:ℝ) < (2 : ℝ) / 1 - 1)]
      have h19 : (19:ℝ) ^ (-((1 : ℝ) / 1)) ≤ 0.053 * ((2 : ℝ) / 1 - 1) := by
        simpa using rpow_rat_le (n := 19) (p := 1) (k := 1) (c := 0.053 * ((2 : ℝ) / 1 - 1)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      rwa [show (1:ℝ) - (2 : ℝ) / 1 = -((1 : ℝ) / 1) by norm_num]
    linarith
  have zsum_94 : ∑' n : ℕ, (n : ℝ) ^ (-((9 : ℝ) / 4)) ≤ 1.463 := by
    have t2 : (2 : ℝ) ^ (-((9 : ℝ) / 4)) ≤ 0.2103 := by
      simpa using rpow_rat_le (n := 2) (p := 9) (k := 4) (c := 0.2103) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have t3 : (3 : ℝ) ^ (-((9 : ℝ) / 4)) ≤ 0.0845 := by
      simpa using rpow_rat_le (n := 3) (p := 9) (k := 4) (c := 0.0845) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have t4 : (4 : ℝ) ^ (-((9 : ℝ) / 4)) ≤ 0.0442 := by
      simpa using rpow_rat_le (n := 4) (p := 9) (k := 4) (c := 0.0442) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have t5 : (5 : ℝ) ^ (-((9 : ℝ) / 4)) ≤ 0.0268 := by
      simpa using rpow_rat_le (n := 5) (p := 9) (k := 4) (c := 0.0268) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have t6 : (6 : ℝ) ^ (-((9 : ℝ) / 4)) ≤ 0.0178 := by
      simpa using rpow_rat_le (n := 6) (p := 9) (k := 4) (c := 0.0178) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have t7 : (7 : ℝ) ^ (-((9 : ℝ) / 4)) ≤ 0.0126 := by
      simpa using rpow_rat_le (n := 7) (p := 9) (k := 4) (c := 0.0126) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have t8 : (8 : ℝ) ^ (-((9 : ℝ) / 4)) ≤ 0.0093 := by
      simpa using rpow_rat_le (n := 8) (p := 9) (k := 4) (c := 0.0093) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have t9 : (9 : ℝ) ^ (-((9 : ℝ) / 4)) ≤ 0.0072 := by
      simpa using rpow_rat_le (n := 9) (p := 9) (k := 4) (c := 0.0072) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have t10 : (10 : ℝ) ^ (-((9 : ℝ) / 4)) ≤ 0.0057 := by
      simpa using rpow_rat_le (n := 10) (p := 9) (k := 4) (c := 0.0057) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have t11 : (11 : ℝ) ^ (-((9 : ℝ) / 4)) ≤ 0.0046 := by
      simpa using rpow_rat_le (n := 11) (p := 9) (k := 4) (c := 0.0046) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have t12 : (12 : ℝ) ^ (-((9 : ℝ) / 4)) ≤ 0.0038 := by
      simpa using rpow_rat_le (n := 12) (p := 9) (k := 4) (c := 0.0038) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have t13 : (13 : ℝ) ^ (-((9 : ℝ) / 4)) ≤ 0.0032 := by
      simpa using rpow_rat_le (n := 13) (p := 9) (k := 4) (c := 0.0032) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have t14 : (14 : ℝ) ^ (-((9 : ℝ) / 4)) ≤ 0.0027 := by
      simpa using rpow_rat_le (n := 14) (p := 9) (k := 4) (c := 0.0027) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have t15 : (15 : ℝ) ^ (-((9 : ℝ) / 4)) ≤ 0.0023 := by
      simpa using rpow_rat_le (n := 15) (p := 9) (k := 4) (c := 0.0023) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have t16 : (16 : ℝ) ^ (-((9 : ℝ) / 4)) ≤ 0.002 := by
      simpa using rpow_rat_le (n := 16) (p := 9) (k := 4) (c := 0.002) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have t17 : (17 : ℝ) ^ (-((9 : ℝ) / 4)) ≤ 0.0018 := by
      simpa using rpow_rat_le (n := 17) (p := 9) (k := 4) (c := 0.0018) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have t18 : (18 : ℝ) ^ (-((9 : ℝ) / 4)) ≤ 0.0015 := by
      simpa using rpow_rat_le (n := 18) (p := 9) (k := 4) (c := 0.0015) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have t19 : (19 : ℝ) ^ (-((9 : ℝ) / 4)) ≤ 0.0014 := by
      simpa using rpow_rat_le (n := 19) (p := 9) (k := 4) (c := 0.0014) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hS : ∑ n ∈ Finset.range 20, (n : ℝ) ^ (-((9 : ℝ) / 4)) ≤ 1.442 := by
      have z0 : (0:ℝ) ^ (-((9 : ℝ) / 4)) = 0 := Real.zero_rpow (by norm_num)
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, z0, Real.one_rpow, zero_add]
      linarith
    have hI := tsum_rpow_le_of (s := (9 : ℝ) / 4) (by norm_num) hS
    have hT : (19:ℝ) ^ (1 - (9 : ℝ) / 4) / ((9 : ℝ) / 4 - 1) ≤ 0.021 := by
      rw [div_le_iff₀ (by norm_num : (0:ℝ) < (9 : ℝ) / 4 - 1)]
      have h19 : (19:ℝ) ^ (-((5 : ℝ) / 4)) ≤ 0.021 * ((9 : ℝ) / 4 - 1) := by
        simpa using rpow_rat_le (n := 19) (p := 5) (k := 4) (c := 0.021 * ((9 : ℝ) / 4 - 1)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      rwa [show (1:ℝ) - (9 : ℝ) / 4 = -((5 : ℝ) / 4) by norm_num]
    linarith
  have zsum_52 : ∑' n : ℕ, (n : ℝ) ^ (-((5 : ℝ) / 2)) ≤ 1.344 := by
    have t2 : (2 : ℝ) ^ (-((5 : ℝ) / 2)) ≤ 0.1768 := by
      simpa using rpow_rat_le (n := 2) (p := 5) (k := 2) (c := 0.1768) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have t3 : (3 : ℝ) ^ (-((5 : ℝ) / 2)) ≤ 0.0642 := by
      simpa using rpow_rat_le (n := 3) (p := 5) (k := 2) (c := 0.0642) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have t4 : (4 : ℝ) ^ (-((5 : ℝ) / 2)) ≤ 0.0313 := by
      simpa using rpow_rat_le (n := 4) (p := 5) (k := 2) (c := 0.0313) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have t5 : (5 : ℝ) ^ (-((5 : ℝ) / 2)) ≤ 0.0179 := by
      simpa using rpow_rat_le (n := 5) (p := 5) (k := 2) (c := 0.0179) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have t6 : (6 : ℝ) ^ (-((5 : ℝ) / 2)) ≤ 0.0114 := by
      simpa using rpow_rat_le (n := 6) (p := 5) (k := 2) (c := 0.0114) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have t7 : (7 : ℝ) ^ (-((5 : ℝ) / 2)) ≤ 0.0078 := by
      simpa using rpow_rat_le (n := 7) (p := 5) (k := 2) (c := 0.0078) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have t8 : (8 : ℝ) ^ (-((5 : ℝ) / 2)) ≤ 0.0056 := by
      simpa using rpow_rat_le (n := 8) (p := 5) (k := 2) (c := 0.0056) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have t9 : (9 : ℝ) ^ (-((5 : ℝ) / 2)) ≤ 0.0042 := by
      simpa using rpow_rat_le (n := 9) (p := 5) (k := 2) (c := 0.0042) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have t10 : (10 : ℝ) ^ (-((5 : ℝ) / 2)) ≤ 0.0032 := by
      simpa using rpow_rat_le (n := 10) (p := 5) (k := 2) (c := 0.0032) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have t11 : (11 : ℝ) ^ (-((5 : ℝ) / 2)) ≤ 0.0025 := by
      simpa using rpow_rat_le (n := 11) (p := 5) (k := 2) (c := 0.0025) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have t12 : (12 : ℝ) ^ (-((5 : ℝ) / 2)) ≤ 0.0021 := by
      simpa using rpow_rat_le (n := 12) (p := 5) (k := 2) (c := 0.0021) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have t13 : (13 : ℝ) ^ (-((5 : ℝ) / 2)) ≤ 0.0017 := by
      simpa using rpow_rat_le (n := 13) (p := 5) (k := 2) (c := 0.0017) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have t14 : (14 : ℝ) ^ (-((5 : ℝ) / 2)) ≤ 0.0014 := by
      simpa using rpow_rat_le (n := 14) (p := 5) (k := 2) (c := 0.0014) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have t15 : (15 : ℝ) ^ (-((5 : ℝ) / 2)) ≤ 0.0012 := by
      simpa using rpow_rat_le (n := 15) (p := 5) (k := 2) (c := 0.0012) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have t16 : (16 : ℝ) ^ (-((5 : ℝ) / 2)) ≤ 0.001 := by
      simpa using rpow_rat_le (n := 16) (p := 5) (k := 2) (c := 0.001) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have t17 : (17 : ℝ) ^ (-((5 : ℝ) / 2)) ≤ 0.0009 := by
      simpa using rpow_rat_le (n := 17) (p := 5) (k := 2) (c := 0.0009) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have t18 : (18 : ℝ) ^ (-((5 : ℝ) / 2)) ≤ 0.0008 := by
      simpa using rpow_rat_le (n := 18) (p := 5) (k := 2) (c := 0.0008) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have t19 : (19 : ℝ) ^ (-((5 : ℝ) / 2)) ≤ 0.0007 := by
      simpa using rpow_rat_le (n := 19) (p := 5) (k := 2) (c := 0.0007) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hS : ∑ n ∈ Finset.range 20, (n : ℝ) ^ (-((5 : ℝ) / 2)) ≤ 1.335 := by
      have z0 : (0:ℝ) ^ (-((5 : ℝ) / 2)) = 0 := Real.zero_rpow (by norm_num)
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, z0, Real.one_rpow, zero_add]
      linarith
    have hI := tsum_rpow_le_of (s := (5 : ℝ) / 2) (by norm_num) hS
    have hT : (19:ℝ) ^ (1 - (5 : ℝ) / 2) / ((5 : ℝ) / 2 - 1) ≤ 0.009 := by
      rw [div_le_iff₀ (by norm_num : (0:ℝ) < (5 : ℝ) / 2 - 1)]
      have h19 : (19:ℝ) ^ (-((3 : ℝ) / 2)) ≤ 0.009 * ((5 : ℝ) / 2 - 1) := by
        simpa using rpow_rat_le (n := 19) (p := 3) (k := 2) (c := 0.009 * ((5 : ℝ) / 2 - 1)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      rwa [show (1:ℝ) - (5 : ℝ) / 2 = -((3 : ℝ) / 2) by norm_num]
    linarith
  have zsum_mono {s t : ℝ} (hs : 1 < s) (hst : s ≤ t) :
      ∑' n : ℕ, (n : ℝ) ^ (-t) ≤ ∑' n : ℕ, (n : ℝ) ^ (-s) := by
    have ht : 1 < t := lt_of_lt_of_le hs hst
    refine (Real.summable_nat_rpow.2 (show -t < -1 by linarith)).tsum_le_tsum (fun n => ?_)
      (Real.summable_nat_rpow.2 (show -s < -1 by linarith))
    rcases Nat.eq_zero_or_pos n with hn | hn
    · subst hn; simp [Real.zero_rpow (by linarith : -t ≠ 0), Real.zero_rpow (by linarith : -s ≠ 0)]
    · have hn0 : (0:ℝ) < (n:ℝ) := by exact_mod_cast hn
      have h1 : (1:ℝ) ≤ (n:ℝ) := by exact_mod_cast hn
      have hst' : (n:ℝ) ^ s ≤ (n:ℝ) ^ t := Real.rpow_le_rpow_of_exponent_le h1 hst
      rw [Real.rpow_neg hn0.le, Real.rpow_neg hn0.le]
      simpa only [one_div] using
        one_div_le_one_div_of_le (by positivity : (0:ℝ) < (n:ℝ) ^ s) hst'
  have log_zeta_chord {a b θ : ℝ} (ha : 1 < a) (hab : a ≤ b) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
      {Ua Ub : ℝ} (hUa : 0 < Ua) (hUb : 0 < Ub)
      (hA : ∑' n : ℕ, (n : ℝ) ^ (-a) ≤ Ua) (hB : ∑' n : ℕ, (n : ℝ) ^ (-b) ≤ Ub) :
      Real.log ‖riemannZeta (((1 - θ) * a + θ * b : ℝ) : ℂ)‖ ≤
        (1 - θ) * Real.log Ua + θ * Real.log Ub := by
    have hb : 1 < b := lt_of_lt_of_le ha hab
    have hA0 : (0 : ℝ) ≤ ∑' n : ℕ, (n : ℝ) ^ (-a) := tsum_nonneg fun n => by positivity
    have hB0 : (0 : ℝ) ≤ ∑' n : ℕ, (n : ℝ) ^ (-b) := tsum_nonneg fun n => by positivity
    rcases eq_or_lt_of_le hθ0 with h0 | h0
    · 
      subst h0
      have h1 : ‖riemannZeta ((a : ℝ) : ℂ)‖ ≤ ∑' n : ℕ, (n : ℝ) ^ (-a) := zeta_norm_le_tsum a ha
      have h2 : (0 : ℝ) < ‖riemannZeta ((a : ℝ) : ℂ)‖ :=
        norm_pos_iff.mpr (riemannZeta_ne_zero_of_one_lt_re (by simpa using ha))
      have h3 := Real.log_le_log h2 (h1.trans hA)
      simpa using h3
    rcases eq_or_lt_of_le hθ1 with h1' | h1'
    · 
      subst h1'
      have key : ‖riemannZeta ((b : ℝ) : ℂ)‖ ≤ ∑' n : ℕ, (n : ℝ) ^ (-b) := zeta_norm_le_tsum b hb
      have hpos : (0 : ℝ) < ‖riemannZeta ((b : ℝ) : ℂ)‖ :=
        norm_pos_iff.mpr (riemannZeta_ne_zero_of_one_lt_re (by simpa using hb))
      have h3 := Real.log_le_log hpos (key.trans hB)
      simpa using h3
    set σ : ℝ := (1 - θ) * a + θ * b with hσdef
    have hσ1 : 1 < σ := by
      have : σ = a + θ * (b - a) := by rw [hσdef]; ring
      rw [this]; nlinarith
    have hstep : ‖riemannZeta (σ : ℂ)‖ ≤ ∑' n : ℕ, (n : ℝ) ^ (-σ) := zeta_norm_le_tsum σ hσ1
    have hposσ : (0 : ℝ) < ‖riemannZeta (σ : ℂ)‖ :=
      norm_pos_iff.mpr (riemannZeta_ne_zero_of_one_lt_re (by simpa using hσ1))
    set p : ℝ := 1 / (1 - θ) with hpdef
    set q : ℝ := 1 / θ with hqdef
    have hp0 : 0 < p := by rw [hpdef]; positivity
    have hq0 : 0 < q := by rw [hqdef]; positivity
    have hinv : p⁻¹ + q⁻¹ = 1 := by
      rw [hpdef, hqdef]
      field_simp
      ring
    have hpq : p.HolderConjugate q := ⟨by simpa using hinv, hp0, hq0⟩
    set f : ℕ → ℝ := fun n => (n : ℝ) ^ ((-a) * (1 - θ)) with hfdef
    set g : ℕ → ℝ := fun n => (n : ℝ) ^ ((-b) * θ) with hgdef
    have hf0 : ∀ n, 0 ≤ f n := fun n => by positivity
    have hg0 : ∀ n, 0 ≤ g n := fun n => by positivity
    have hfp : ∀ n : ℕ, f n ^ p = (n : ℝ) ^ (-a) := by
      intro n
      rcases Nat.eq_zero_or_pos n with hn | hn
      · subst hn
        have e1 : ((-a) * (1 - θ)) ≠ 0 := by
          intro hh; rcases mul_eq_zero.mp hh with hh | hh
          · linarith
          · linarith
        have e2 : (-a) ≠ 0 := by linarith
        simp only [hfdef, Nat.cast_zero, Real.zero_rpow e1, Real.zero_rpow e2, Real.zero_rpow (ne_of_gt hp0)]
      · have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
        have hnp : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
        rw [hfdef, ← Real.rpow_mul hn0, hpdef]
        have : (-a) * (1 - θ) * (1 / (1 - θ)) = -a := by field_simp
        rw [this]
    have hgq : ∀ n : ℕ, g n ^ q = (n : ℝ) ^ (-b) := by
      intro n
      rcases Nat.eq_zero_or_pos n with hn | hn
      · subst hn
        have e1 : ((-b) * θ) ≠ 0 := by
          intro hh; rcases mul_eq_zero.mp hh with hh | hh
          · linarith
          · linarith
        have e2 : (-b) ≠ 0 := by linarith
        simp only [hgdef, Nat.cast_zero, Real.zero_rpow e1, Real.zero_rpow e2, Real.zero_rpow (ne_of_gt hq0)]
      · have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
        have hnp : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
        rw [hgdef, ← Real.rpow_mul hn0, hqdef]
        have : (-b) * θ * (1 / θ) = -b := by field_simp
        rw [this]
    have hfg : ∀ n : ℕ, f n * g n = (n : ℝ) ^ (-σ) := by
      intro n
      rcases Nat.eq_zero_or_pos n with hn | hn
      · subst hn
        have e1 : ((-a) * (1 - θ)) ≠ 0 := by
          intro hh; rcases mul_eq_zero.mp hh with hh | hh
          · linarith
          · linarith
        have e2 : ((-b) * θ) ≠ 0 := by
          intro hh; rcases mul_eq_zero.mp hh with hh | hh
          · linarith
          · linarith
        have e3 : (-σ) ≠ 0 := by
          intro hh; rw [neg_eq_zero] at hh; linarith
        simp only [hfdef, hgdef, Nat.cast_zero, Real.zero_rpow e1, Real.zero_rpow e2,
          Real.zero_rpow e3, mul_zero]
      · have hnp : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
        rw [hfdef, hgdef, ← Real.rpow_add hnp]
        have : (-a) * (1 - θ) + (-b) * θ = -σ := by rw [hσdef]; ring
        rw [this]
    have hsum_a : Summable fun n : ℕ => f n ^ p := by
      have h : Summable fun n : ℕ => (n : ℝ) ^ (-a) := Real.summable_nat_rpow.2 (by linarith)
      exact h.congr (fun n => (hfp n).symm)
    have hsum_b : Summable fun n : ℕ => g n ^ q := by
      have h : Summable fun n : ℕ => (n : ℝ) ^ (-b) := Real.summable_nat_rpow.2 (by linarith)
      exact h.congr (fun n => (hgq n).symm)
    have hholder := Real.inner_le_Lp_mul_Lq_tsum_of_nonneg hpq hf0 hg0 hsum_a hsum_b
    rw [tsum_congr hfg] at hholder
    have hpa : (∑' n : ℕ, f n ^ p) ^ (1 / p) ≤ Ua ^ (1 / p) := by
      have hE : (∑' n : ℕ, f n ^ p) = ∑' n : ℕ, (n : ℝ) ^ (-a) := tsum_congr hfp
      rw [hE]
      exact Real.rpow_le_rpow hA0 hA (by positivity)
    have hpb : (∑' n : ℕ, g n ^ q) ^ (1 / q) ≤ Ub ^ (1 / q) := by
      have hE : (∑' n : ℕ, g n ^ q) = ∑' n : ℕ, (n : ℝ) ^ (-b) := tsum_congr hgq
      rw [hE]
      exact Real.rpow_le_rpow hB0 hB (by positivity)
    have hmul := mul_le_mul hpa hpb (by positivity) (by positivity)
    have hp1 : Ua ^ (1 / p) = Ua ^ (1 - θ) := by rw [hpdef, one_div_one_div]
    have hq1 : Ub ^ (1 / q) = Ub ^ θ := by rw [hqdef, one_div_one_div]
    rw [hp1, hq1] at hmul
    have hfin : ∑' n : ℕ, (n : ℝ) ^ (-σ) ≤ Ua ^ (1 - θ) * Ub ^ θ := hholder.trans hmul
    have hlog : Real.log (∑' n : ℕ, (n : ℝ) ^ (-σ)) ≤
        (1 - θ) * Real.log Ua + θ * Real.log Ub := by
      have hsumpos : (0:ℝ) < ∑' n : ℕ, (n : ℝ) ^ (-σ) := by linarith [hstep, hposσ]
      refine (Real.log_le_log hsumpos hfin).trans (le_of_eq ?_)
      rw [Real.log_mul (by positivity) (by positivity), Real.log_rpow hUa, Real.log_rpow hUb]
    exact (Real.log_le_log hposσ hstep).trans hlog
  have logEnvelope_branch1 {T φ : ℝ} (hφ : φ ∈ Set.Icc (0 : ℝ) (π / 2)) :
      logEnv T φ = Real.log (max 1 ‖riemannZeta (((5 : ℝ) / 4 + 1.32 * Real.cos φ : ℝ))‖) := by
    have hcos : 0 ≤ Real.cos φ :=
      Real.cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith [hφ.1, Real.pi_pos]) hφ.2
    have h : (5 : ℝ) / 4 ≤ 5 / 4 + 1.32 * Real.cos φ := by linarith
    rw [hlogEnv]
    dsimp only
    rw [if_pos h, max_eq_right h]
  have arcsin_sub_le_sqrt {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b < 1) :
      Real.arcsin b - Real.arcsin a ≤ 2 * (Real.sqrt (1 - a) - Real.sqrt (1 - b)) / Real.sqrt (1 + a) := by
    have hpa : (0:ℝ) < Real.sqrt (1 + a) := Real.sqrt_pos.mpr (by linarith)
    have hmem : ∀ x ∈ Set.uIcc a b, x < 1 := by
      intro x hx
      rw [Set.uIcc_of_le hab] at hx
      linarith [hx.2]
    have hmem0 : ∀ x ∈ Set.uIcc a b, a ≤ x := by
      intro x hx
      rw [Set.uIcc_of_le hab] at hx
      linarith [hx.1]
    have hme1 : ∀ x ∈ Set.uIcc a b, -1 < x := by
      intro x hx
      linarith [hmem0 x hx]
    have hInt1 : IntervalIntegrable (fun x : ℝ => 1 / √(1 - x ^ 2)) volume a b := by
      apply ContinuousOn.intervalIntegrable
      refine ContinuousOn.div continuousOn_const ?_ ?_
      · exact (Real.continuous_sqrt.comp (by fun_prop : Continuous fun x : ℝ => 1 - x ^ 2)).continuousOn
      · intro x hx
        exact ne_of_gt (Real.sqrt_pos.mpr (by nlinarith [hmem x hx, hme1 x hx]))
    have hInt2 : IntervalIntegrable (fun x : ℝ => 1 / (√(1 - x) * √(1 + a))) volume a b := by
      apply ContinuousOn.intervalIntegrable
      refine ContinuousOn.div continuousOn_const ?_ ?_
      · exact ContinuousOn.mul (ContinuousOn.sqrt (by fun_prop)) continuousOn_const
      · intro x hx
        have h1 : (0:ℝ) < √(1 - x) := Real.sqrt_pos.mpr (by linarith [hmem x hx])
        positivity
    have hfund : (∫ x in a..b, 1 / √(1 - x ^ 2)) = Real.arcsin b - Real.arcsin a := by
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x hx => ?_) hInt1
      exact Real.hasDerivAt_arcsin (ne_of_gt (hme1 x hx)) (ne_of_lt (hmem x hx))
    rw [← hfund]
    have hmono : (∫ x in a..b, 1 / √(1 - x ^ 2)) ≤ ∫ x in a..b, 1 / (√(1 - x) * √(1 + a)) := by
      apply intervalIntegral.integral_mono_on hab hInt1 hInt2
      intro x hx
      have hx1 : (0:ℝ) < 1 - x := by linarith [hx.2]
      have e : (1:ℝ) - x ^ 2 = (1 - x) * (1 + x) := by ring
      rw [e, Real.sqrt_mul hx1.le]
      have hp : (0:ℝ) < √(1 - x) := Real.sqrt_pos.mpr hx1
      have hle : Real.sqrt (1 + a) ≤ Real.sqrt (1 + x) := Real.sqrt_le_sqrt (by linarith [hx.1])
      have hprod : √(1 - x) * √(1 + a) ≤ √(1 - x) * √(1 + x) :=
        mul_le_mul_of_nonneg_left hle hp.le
      exact one_div_le_one_div_of_le (by positivity) hprod
    refine hmono.trans (le_of_eq ?_)
    rw [show (fun x : ℝ => 1 / (√(1 - x) * √(1 + a))) = (fun x : ℝ => (1 / √(1 + a)) * (1 / √(1 - x))) by
      funext x; field_simp, intervalIntegral.integral_const_mul]
    have hder : ∀ x ∈ Set.uIcc a b, HasDerivAt (fun y : ℝ => -2 * Real.sqrt (1 - y)) (1 / √(1 - x)) x := by
      intro x hx
      have hx1 : (0:ℝ) < 1 - x := by linarith [hmem x hx]
      have hcomp : HasDerivAt (fun y : ℝ => Real.sqrt (1 - y)) (-(1 / (2 * Real.sqrt (1 - x)))) x := by
        have h1 : HasDerivAt (fun y : ℝ => 1 - y) (-1) x := by
          simpa using (hasDerivAt_id x).const_sub (1:ℝ)
        have h2 : HasDerivAt Real.sqrt (1 / (2 * Real.sqrt (1 - x))) (1 - x) :=
          Real.hasDerivAt_sqrt (ne_of_gt hx1)
        have h3 := h2.comp x h1
        convert h3 using 1
        · funext y; rfl
        · ring
      have h3 := hcomp.const_mul (-2)
      have hv : -2 * -(1 / (2 * Real.sqrt (1 - x))) = 1 / Real.sqrt (1 - x) := by
        field_simp
      rw [hv] at h3
      exact h3
    have hIntv : IntervalIntegrable (fun x : ℝ => 1 / √(1 - x)) volume a b := by
      apply ContinuousOn.intervalIntegrable
      refine ContinuousOn.div continuousOn_const (ContinuousOn.sqrt (by fun_prop)) ?_
      · intro x hx
        exact ne_of_gt (Real.sqrt_pos.mpr (by linarith [hmem x hx]))
    have hval : (∫ x in a..b, 1 / √(1 - x)) = 2 * (Real.sqrt (1 - a) - Real.sqrt (1 - b)) := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hder hIntv]
      ring
    rw [hval, div_eq_mul_inv]
    ring
  have arcsin_step {a b w : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b < 1) (hw0 : 0 < w)
      (hw : 1 ≤ w ^ 2 * (1 - b ^ 2)) : Real.arcsin b - Real.arcsin a ≤ (b - a) * w := by
    have hmem : ∀ x ∈ Set.uIcc a b, x < 1 := by
      intro x hx
      rw [Set.uIcc_of_le hab] at hx
      linarith [hx.2]
    have hme1 : ∀ x ∈ Set.uIcc a b, -1 < x := by
      intro x hx
      rw [Set.uIcc_of_le hab] at hx
      linarith [hx.1]
    have hInt : IntervalIntegrable (fun x : ℝ => 1 / √(1 - x ^ 2)) volume a b := by
      apply ContinuousOn.intervalIntegrable
      refine ContinuousOn.div continuousOn_const ?_ ?_
      · exact (Real.continuous_sqrt.comp (by fun_prop : Continuous fun x : ℝ => 1 - x ^ 2)).continuousOn
      · intro x hx
        exact ne_of_gt (Real.sqrt_pos.mpr (by nlinarith [hmem x hx, hme1 x hx]))
    have hfund : (∫ x in a..b, 1 / √(1 - x ^ 2)) = Real.arcsin b - Real.arcsin a := by
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x hx => ?_) hInt
      exact Real.hasDerivAt_arcsin (ne_of_gt (hme1 x hx)) (ne_of_lt (hmem x hx))
    rw [← hfund]
    have hmono : (∫ x in a..b, 1 / √(1 - x ^ 2)) ≤ ∫ x in a..b, w := by
      apply intervalIntegral.integral_mono_on hab hInt intervalIntegrable_const
      intro x hx
      have hx1 : x < 1 := by linarith [hx.2]
      have hposb : (0:ℝ) < √(1 - b ^ 2) := Real.sqrt_pos.mpr (by nlinarith [hb, ha, hab])
      have h1 : 1 / √(1 - x ^ 2) ≤ 1 / √(1 - b ^ 2) := by
        apply one_div_le_one_div_of_le hposb
        apply Real.sqrt_le_sqrt
        nlinarith [hx.1, hx.2, ha, hab]
      have h2 : 1 / √(1 - b ^ 2) ≤ w := by
        rw [div_le_iff₀ hposb]
        have hs : √(1 - b ^ 2) * √(1 - b ^ 2) = 1 - b ^ 2 := Real.mul_self_sqrt (by nlinarith [hb, ha, hab])
        nlinarith [hs, mul_nonneg hw0.le (Real.sqrt_nonneg (1 - b ^ 2))]
      linarith
    calc (∫ x in a..b, 1 / √(1 - x ^ 2)) ≤ ∫ x in a..b, w := hmono
      _ = (b - a) * w := by rw [intervalIntegral.integral_const]; ring
  have asub_0 : Real.arcsin ((25 : ℝ)/528) - Real.arcsin ((0 : ℝ)/528) ≤ 0.04793 := by
    have h := arcsin_sub_le_sqrt (a := (0 : ℝ)/528) (b := (25 : ℝ)/528)
      (by norm_num) (by norm_num) (by norm_num)
    have hA : Real.sqrt (1 - (0 : ℝ)/528) ≤ (1.0000000 : ℝ) := by
      rw [Real.sqrt_le_left (by norm_num)]; norm_num
    have hB : (0.9760386 : ℝ) ≤ Real.sqrt (1 - (25 : ℝ)/528) := by
      rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
    have hC : (1.0000000 : ℝ) ≤ Real.sqrt (1 + (0 : ℝ)/528) := by
      rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
    have hpos : (0 : ℝ) < Real.sqrt (1 + (0 : ℝ)/528) := Real.sqrt_pos.mpr (by norm_num)
    have hkey : 2 * (Real.sqrt (1 - (0 : ℝ)/528) - Real.sqrt (1 - (25 : ℝ)/528)) /
        Real.sqrt (1 + (0 : ℝ)/528) ≤ (0.04793 : ℝ) := by
      rw [div_le_iff₀ hpos]
      have e1 : 2 * (Real.sqrt (1 - (0 : ℝ)/528) - Real.sqrt (1 - (25 : ℝ)/528)) ≤
          2 * ((1.0000000 : ℝ) - (0.9760386 : ℝ)) := by linarith
      have e2 : 2 * ((1.0000000 : ℝ) - (0.9760386 : ℝ)) ≤ (0.04793 : ℝ) * (1.0000000 : ℝ) := by norm_num
      have e3 : (0.04793 : ℝ) * (1.0000000 : ℝ) ≤
          (0.04793 : ℝ) * Real.sqrt (1 + (0 : ℝ)/528) := by nlinarith [hC]
      linarith
    linarith
  exact ⟨log_average_pow_le, center_euler_lower, logEnvelope_nonneg,
    logEnvelope_integrable, zeta_norm_le_tsum, rpow_rat_le, tsum_rpow_le_of, zsum_54, zsum_32, zsum_74, zsum_2, zsum_94, zsum_52, zsum_mono, log_zeta_chord, logEnvelope_branch1, arcsin_sub_le_sqrt, asub_0⟩
end LeanLab.RamareSaouter2003.HelpersEnvA1_k7q2
