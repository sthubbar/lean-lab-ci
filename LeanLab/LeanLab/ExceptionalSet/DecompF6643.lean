import LeanLab.ExceptionalSet.Feed1122p4_S133_completion_lj1
import LeanLab.ExceptionalSet.Decomp1539a
import LeanLab.ExceptionalSet.DyadicScale745

/-!
Task6643 splits the twisted upper-half estimate into a doubled-block estimate,
a logarithm comparison, a unit-norm interval estimate and a finite-range bound.
The analytic input is the derivative-class argument on pages 370 to 377 of
Brüdern and Perelli, Goldbach numbers in sparse sequences.
The arbitrary linear twist is handled by erasing derivative order one.
The scale reduction below retains at most one extra endpoint.

AI wrote the Lean code. Binary Goldbach is open.
-/

namespace LeanLab.ExceptionalSet.Decomp553c

open Real Finset Filter
open LeanLab.ExceptionalSet.U1539 (nu calE majorArcs eC)
open LeanLab.ExceptionalSet.BrudernPerelli1998 (F)

/-- LEAF The derivative-class estimate bounds a doubled block with an arbitrary
linear twist. Its frequency window uses the two endpoints separately. -/
theorem leaf_double_block_F6643 (γ c C : ℝ) (h1 : 1 < γ) (h2 : γ < 3 / 2)
    (hc0 : 0 < c) (hc1 : c < 1) (hC0 : 0 < C) (hC1 : C < γ - 1) :
    ∃ κ A : ℝ, 0 < κ ∧ 0 < A ∧ ∀ N : ℕ, 1 ≤ N → ∀ α : ℝ,
      F γ (2 * N) ^ (-c) ≤ |α| → |α| ≤ F γ N ^ C → ∀ β : ℝ,
        ‖∑ n ∈ Ioc N (2 * N), eC (α * F γ n + β * n)‖ ≤
          A * N * Real.exp (-κ * Real.log N ^ (3 - 2 * γ)) := by
  obtain ⟨κ, A, hκ, hA0, hbound⟩ :=
    leaf_theorem2_twisted_S133lj1 γ h1 h2 c C hc0 hc1 hC0 hC1
  refine ⟨κ, max (2 * A) 1, hκ, ?_, ?_⟩
  · positivity
  · intro N hN α hlo hhi β
    have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
    have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
    have hNle2N : (N : ℝ) ≤ 2 * (N : ℝ) := by linarith
    have hlogN0 : 0 ≤ Real.log N := Real.log_nonneg hN1
    have hlog_le : Real.log N ≤ Real.log (2 * (N : ℝ)) :=
      Real.log_le_log hNpos hNle2N
    have hq : 0 < 3 - 2 * γ := by linarith
    have hpow_le : Real.log N ^ (3 - 2 * γ) ≤
        Real.log (2 * (N : ℝ)) ^ (3 - 2 * γ) :=
      Real.rpow_le_rpow hlogN0 hlog_le hq.le
    have hdecay : Real.exp (-κ * Real.log (2 * (N : ℝ)) ^ (3 - 2 * γ)) ≤
        Real.exp (-κ * Real.log N ^ (3 - 2 * γ)) := by
      apply Real.exp_le_exp.mpr
      nlinarith [hpow_le, hκ]
    have hFmono : F γ N ≤ F γ (2 * (N : ℝ)) := by
      simp only [F]
      apply Real.exp_le_exp.mpr
      exact Real.rpow_le_rpow hlogN0 hlog_le (by linarith : 0 ≤ γ)
    have hlo' : F γ ((2 * N : ℕ) : ℝ) ^ (-c) ≤ |α| := by
      simpa only [Nat.cast_mul, Nat.cast_ofNat] using hlo
    have hFn : 0 ≤ F γ (N : ℝ) := by
      simp only [F]
      positivity
    have hhi' : |α| ≤ F γ ((2 * N : ℕ) : ℝ) ^ C := by
      refine hhi.trans ?_
      have hH := Real.rpow_le_rpow hFn hFmono hC0.le
      simpa only [Nat.cast_mul, Nat.cast_ofNat] using hH
    have hb := hbound (2 * N) (by omega) α hlo' hhi' β
    have hidx : (2 * N) / 2 = N := Nat.mul_div_cancel_left N (by norm_num)
    rw [hidx] at hb
    have hNcast : ((2 * N : ℕ) : ℝ) = 2 * (N : ℝ) := by push_cast; ring
    rw [hNcast] at hb
    calc
      ‖∑ n ∈ Ioc N (2 * N), eC (α * F γ n + β * n)‖
          ≤ A * (2 * (N : ℝ)) *
              Real.exp (-κ * Real.log (2 * (N : ℝ)) ^ (3 - 2 * γ)) := hb
      _ = (2 * A) * (N : ℝ) *
              Real.exp (-κ * Real.log (2 * (N : ℝ)) ^ (3 - 2 * γ)) := by ring
      _ ≤ (2 * A) * (N : ℝ) *
              Real.exp (-κ * Real.log N ^ (3 - 2 * γ)) := by
        exact mul_le_mul_of_nonneg_left hdecay
          (mul_nonneg (by positivity) (Nat.cast_nonneg N))
      _ ≤ max (2 * A) 1 * (N : ℝ) *
              Real.exp (-κ * Real.log N ^ (3 - 2 * γ)) := by
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (le_max_left _ _) (Nat.cast_nonneg N))
          (Real.exp_pos _).le

/-- LEAF Comparing a scale with a power of the original scale compares
the corresponding nonnegative powers of their logarithms. -/
theorem leaf_log_scale_F6643 (N m p q : ℝ) (hN : 1 ≤ N) (hp : 0 ≤ p)
    (hq : 0 ≤ q) (hm : N ^ p ≤ m) :
    p ^ q * Real.log N ^ q ≤ Real.log m ^ q := by
  exact DyadicScale745.log_power_le_of_rpow_le N m p q hN hp hq hm

/-- LEAF A sum of unit-norm terms over an integer interval is bounded
by the number of terms. This controls the endpoint and small scales. -/
theorem leaf_interval_norm_F6643 (f : ℕ → ℂ) (hunit : ∀ n, ‖f n‖ ≤ 1) (u v : ℕ) :
    ‖∑ n ∈ Ioc u v, f n‖ ≤ ((v - u : ℕ) : ℝ) := by
  calc
    _ ≤ ∑ n ∈ Ioc u v, ‖f n‖ := norm_sum_le _ _
    _ ≤ ∑ _n ∈ Ioc u v, (1 : ℝ) := sum_le_sum (fun n _ => hunit n)
    _ = _ := by simp [Nat.card_Ioc]

/-- LEAF On a fixed finite range a positive exponential envelope absorbs
the elementary bound N plus one, with a constant independent of the phase. -/
theorem leaf_finite_envelope_F6643 (γ κ : ℝ) (T : ℕ) :
    ∃ A : ℝ, ∀ N : ℕ, 1 ≤ N → N < T →
      (N : ℝ) + 1 ≤ A * N * Real.exp (-κ * Real.log N ^ (3 - 2 * γ)) := by
  exact U1539.leaf_T2_small γ κ T

/-- The elementary scale reduction from doubled blocks to upper halves.
The explicit input supplies only doubled blocks, not the conclusion. -/
theorem half_block_of_double_block_F6643 (γ : ℝ) (h1 : 1 < γ) (h2 : γ < 3 / 2)
    (hdouble : ∀ c C : ℝ, 0 < c → c < 1 → 0 < C → C < γ - 1 →
      ∃ κ A : ℝ, 0 < κ ∧ 0 < A ∧ ∀ N : ℕ, 1 ≤ N → ∀ α : ℝ,
        F γ (2 * N) ^ (-c) ≤ |α| → |α| ≤ F γ N ^ C → ∀ β : ℝ,
          ‖∑ n ∈ Ioc N (2 * N), eC (α * F γ n + β * n)‖ ≤
            A * N * Real.exp (-κ * Real.log N ^ (3 - 2 * γ))) :
    ∀ c C : ℝ, 0 < c → c < 1 → 0 < C → C < γ - 1 →
      ∃ κ A : ℝ, 0 < κ ∧ 0 ≤ A ∧ ∀ N : ℕ, 1 ≤ N → ∀ α : ℝ,
        F γ N ^ (-c) ≤ |α| → |α| ≤ F γ N ^ C → ∀ β : ℝ,
          ‖∑ n ∈ Ioc (N / 2) N, eC (α * F γ n + β * n)‖ ≤
            A * N * Real.exp (-κ * Real.log N ^ (3 - 2 * γ)) := by
  intro c C hc0 hc1 hC0 hC1
  let c' := (1 + c) / 2
  let C' := (γ - 1 + C) / 2
  have hc'0 : 0 < c' := by dsimp [c']; linarith
  have hc'1 : c' < 1 := by dsimp [c']; linarith
  have hc' : c < c' := by dsimp [c']; linarith
  have hC'0 : 0 < C' := by dsimp [C']; linarith
  have hC'1 : C' < γ - 1 := by dsimp [C']; linarith
  have hC' : C < C' := by dsimp [C']; linarith
  obtain ⟨κ, A, hκ, hA, hbound⟩ :=
    hdouble c' C' hc'0 hc'1 hC'0 hC'1
  let t := max (c / c') (C / C')
  have ht0 : 0 < t := (div_pos hc0 hc'0).trans_le (le_max_left _ _)
  have ht1 : t < 1 := max_lt (by rwa [div_lt_one hc'0]) (by rwa [div_lt_one hC'0])
  let p := (1 + t) / 2
  have hp0 : 0 < p := by dsimp [p]; linarith
  have hpHalf : 1 / 2 ≤ p := by dsimp [p]; linarith
  have hp1 : p < 1 := by dsimp [p]; linarith
  have htp : t ≤ p ^ γ := by
    have hP2 : t ≤ p ^ (2 : ℕ) := by
      dsimp [p]
      nlinarith [sq_nonneg (1 - t)]
    refine hP2.trans ?_
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_ge hp0 hp1.le (by norm_num; linarith)
  have hcp : c ≤ c' * p ^ γ := by
    have ht' : c / c' ≤ t := le_max_left _ _
    simpa only [mul_comm] using (div_le_iff₀ hc'0).mp (ht'.trans htp)
  have hCp : C ≤ C' * p ^ γ := by
    have ht' : C / C' ≤ t := le_max_right _ _
    simpa only [mul_comm] using (div_le_iff₀ hC'0).mp (ht'.trans htp)
  have hq : 0 < 3 - 2 * γ := by linarith
  have hq1 : 3 - 2 * γ ≤ 1 := by linarith
  have hpq : (1 / 2 : ℝ) ≤ p ^ (3 - 2 * γ) := by
    calc
      _ ≤ (1 / 2 : ℝ) ^ (3 - 2 * γ) := by
        simpa only [Real.rpow_one] using
          (Real.rpow_le_rpow_of_exponent_ge (by norm_num : (0 : ℝ) < 1 / 2)
            (by norm_num : (1 / 2 : ℝ) ≤ 1) hq1)
      _ ≤ _ := Real.rpow_le_rpow (by norm_num) hpHalf hq.le
  have hNreal : Tendsto (fun N : ℕ => (N : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp
    (((tendsto_rpow_atTop (sub_pos.mpr hp1)).comp hNreal).eventually_ge_atTop 3)
  obtain ⟨N₁, hN₁⟩ := U1539.leaf_T2_large_one γ (κ / 2) h1 h2
  let T := max N₀ (max N₁ 2)
  obtain ⟨A₀, hA₀⟩ := leaf_finite_envelope_F6643 γ (κ / 2) T
  refine ⟨κ / 2, max A₀ (A + 1), half_pos hκ, (by positivity : 0 ≤ A + 1).trans
    (le_max_right _ _), ?_⟩
  intro N hN α hlo hhi β
  let e := Real.exp (-(κ / 2) * Real.log N ^ (3 - 2 * γ))
  have he : 0 ≤ (N : ℝ) * e := by unfold e; positivity
  let f : ℕ → ℂ := fun n => eC (α * F γ n + β * n)
  let M := N / 2
  have hCard (u v : ℕ) : ‖∑ n ∈ Ioc u v, f n‖ ≤ ((v - u : ℕ) : ℝ) :=
    leaf_interval_norm_F6643 f (fun n => (U1539.norm_eC _).le) u v
  change ‖∑ n ∈ Ioc M N, f n‖ ≤ max A₀ (A + 1) * N * e
  by_cases hbig : T ≤ N
  · have hn₀ : N₀ ≤ N := (le_max_left _ _).trans hbig
    have hn₁ : N₁ ≤ N := ((le_max_left _ _).trans (le_max_right _ _)).trans hbig
    have hn₂ : 2 ≤ N := ((le_max_right _ _).trans (le_max_right _ _)).trans hbig
    have hm : 1 ≤ M := by dsimp [M]; omega
    have hmN : M ≤ 2 * M := by omega
    have htwo : 2 * M ≤ N := by dsimp [M]; omega
    have hlast : N - 2 * M ≤ 1 := by dsimp [M]; omega
    have hmR : (M : ℝ) ≤ N := by exact_mod_cast (show M ≤ N by omega)
    have hNp : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
    have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
    have hlogN : 0 ≤ Real.log N := Real.log_nonneg hN1
    have hR : (N : ℝ) ^ p ≤ M := by
      have hpN := hN₀ N hn₀
      change (3 : ℝ) ≤ (N : ℝ) ^ (1 - p) at hpN
      have heq : (N : ℝ) ^ p * (N : ℝ) ^ (1 - p) = N := by
        rw [← Real.rpow_add hNp]
        simp
      have h3 : (N : ℝ) ≤ 3 * (M : ℝ) := by
        exact_mod_cast (show N ≤ 3 * M by dsimp [M]; omega)
      have hmul := mul_le_mul_of_nonneg_left hpN (Real.rpow_nonneg hNp.le p)
      rw [heq] at hmul
      linarith
    have h2M : (M : ℝ) ≤ 2 * (M : ℝ) := by linarith [(show (0 : ℝ) ≤ M by positivity)]
    have hpM := leaf_log_scale_F6643 N M p γ hN1 hp0.le (by linarith) hR
    have hp2M := leaf_log_scale_F6643 N (2 * (M : ℝ)) p γ hN1
      hp0.le (by linarith) (hR.trans h2M)
    have hAlphaLo : F γ (2 * (M : ℝ)) ^ (-c') ≤ |α| := by
      refine le_trans ?_ hlo
      simp only [F, ← Real.exp_mul]
      apply Real.exp_le_exp.mpr
      have h₁ := mul_le_mul_of_nonneg_right hcp (Real.rpow_nonneg hlogN γ)
      have h₂ := mul_le_mul_of_nonneg_left hp2M hc'0.le
      nlinarith only [h₁, h₂]
    have hAlphaHi : |α| ≤ F γ M ^ C' := by
      refine hhi.trans ?_
      simp only [F, ← Real.exp_mul]
      apply Real.exp_le_exp.mpr
      have h₁ := mul_le_mul_of_nonneg_right hCp (Real.rpow_nonneg hlogN γ)
      have h₂ := mul_le_mul_of_nonneg_left hpM hC'0.le
      nlinarith only [h₁, h₂]
    have hdecay : Real.exp (-κ * Real.log M ^ (3 - 2 * γ)) ≤ e := by
      apply Real.exp_le_exp.mpr
      have h₁ := leaf_log_scale_F6643 N M p (3 - 2 * γ) hN1 hp0.le hq.le hR
      have h₂ := mul_le_mul_of_nonneg_right hpq (Real.rpow_nonneg hlogN (3 - 2 * γ))
      have h₃ := mul_le_mul_of_nonneg_left (h₂.trans h₁) hκ.le
      linarith
    have hRate : A * (M : ℝ) * Real.exp (-κ * Real.log M ^ (3 - 2 * γ)) ≤ A * N * e := by
      refine mul_le_mul (by gcongr) hdecay (Real.exp_pos _).le (by positivity)
    have h1e : (1 : ℝ) ≤ N * e := hN₁ N hn₁
    rw [← sum_Ioc_consecutive f hmN htwo]
    calc
      _ ≤ ‖∑ n ∈ Ioc M (2 * M), f n‖ + ‖∑ n ∈ Ioc (2 * M) N, f n‖ := norm_add_le _ _
      _ ≤ A * (M : ℝ) * Real.exp (-κ * Real.log M ^ (3 - 2 * γ)) + 1 := by
        exact add_le_add (hbound M hm α hAlphaLo hAlphaHi β)
          ((hCard _ _).trans (by exact_mod_cast hlast))
      _ ≤ (A + 1) * N * e := by linarith [hRate, h1e]
      _ ≤ _ := by
        simpa only [mul_assoc] using
          mul_le_mul_of_nonneg_right (le_max_right A₀ (A + 1)) he
  · calc
      _ ≤ ((N - M : ℕ) : ℝ) := hCard _ _
      _ ≤ (N : ℝ) + 1 := by
        have : ((N - M : ℕ) : ℝ) ≤ N := by exact_mod_cast Nat.sub_le N M
        linarith
      _ ≤ A₀ * N * e := hA₀ N hN (lt_of_not_ge hbig)
      _ ≤ _ := by
        simpa only [mul_assoc] using
          mul_le_mul_of_nonneg_right (le_max_left A₀ (A + 1)) he

/-- Assembly of the four leaves through the elementary scale reduction,
with the assigned statement unchanged. -/
theorem leaf_theorem2_twisted_S133lj1_F6643 (γ : ℝ) (h1 : 1 < γ) (h2 : γ < 3 / 2) : ∀ c C' : ℝ, 0 < c → c < 1 → 0 < C' → C' < γ - 1 → ∃ κ' A : ℝ, 0 < κ' ∧ 0 ≤ A ∧ ∀ N : ℕ, 1 ≤ N → ∀ α : ℝ, F γ N ^ (-c) ≤ |α| → |α| ≤ F γ N ^ C' → ∀ β : ℝ, ‖∑ n ∈ Finset.Ioc (N / 2) N, eC (α * F γ n + β * n)‖ ≤ A * N * Real.exp (-κ' * Real.log N ^ (3 - 2 * γ)) := by
  exact half_block_of_double_block_F6643 γ h1 h2
    (fun c C hc0 hc1 hC0 hC1 => leaf_double_block_F6643 γ c C h1 h2 hc0 hc1 hC0 hC1)

example : type_of% @leaf_theorem2_twisted_S133lj1_F6643 =
    type_of% @leaf_theorem2_twisted_S133lj1 := rfl

example : 1 < (5 / 4 : ℝ) ∧ (5 / 4 : ℝ) < 3 / 2 ∧
    0 < (1 / 2 : ℝ) ∧ (1 / 2 : ℝ) < 1 ∧
    0 < (1 / 8 : ℝ) ∧ (1 / 8 : ℝ) < 5 / 4 - 1 := by
  norm_num

example : F (5 / 4) (2 * (1 : ℝ)) ^ (-(1 / 2 : ℝ)) ≤ |(1 : ℝ)| ∧
    |(1 : ℝ)| ≤ F (5 / 4) 1 ^ (1 / 8 : ℝ) := by
  have hF : 1 ≤ F (5 / 4) (2 * (1 : ℝ)) := by
    exact Real.one_le_exp (Real.rpow_nonneg (Real.log_nonneg (by norm_num)) _)
  constructor
  · simpa using Real.rpow_le_one_of_one_le_of_nonpos hF (by norm_num : -(1 / 2 : ℝ) ≤ 0)
  · norm_num [F]

example : (1 / 2 : ℝ) ^ (2 : ℝ) * Real.log 1 ^ (2 : ℝ) ≤
    Real.log 1 ^ (2 : ℝ) := by norm_num

example : ‖∑ _n ∈ Ioc (1 : ℕ) 3, (1 : ℂ)‖ = (2 : ℝ) := by norm_num

example (N : ℕ) (hN : 1 ≤ N) (hT : N < 2) :
    (N : ℝ) + 1 ≤ 2 * N * Real.exp (-(1 : ℝ) * Real.log N ^ (3 - 2 * (5 / 4 : ℝ))) := by
  have : N = 1 := by omega
  subst N
  norm_num

example : (3 : ℕ) - 2 * (3 / 2) = 1 := by decide
example : (4 : ℕ) - 2 * (4 / 2) = 0 := by decide

#print axioms leaf_double_block_F6643
#print axioms leaf_log_scale_F6643
#print axioms leaf_interval_norm_F6643
#print axioms leaf_finite_envelope_F6643
#print axioms half_block_of_double_block_F6643
#print axioms leaf_theorem2_twisted_S133lj1_F6643

end LeanLab.ExceptionalSet.Decomp553c
