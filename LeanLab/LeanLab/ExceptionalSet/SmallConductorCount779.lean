import LeanLab.ExceptionalSet.UpJ200.Decomp527a
import LeanLab.ExceptionalSet.ConductorLog779
import LeanLab.ExceptionalSet.Lemma4Consequences767
import LeanLab.ExceptionalSet.DivisorErrorSupply722
import LeanLab.ExceptionalSet.UpJ200.Decomp559bBase

namespace LeanLab.ExceptionalSet.UpJ200.Decomp559b

open Finset
open BrudernPerelli1998 (F)
open U1539 (calE nu)

/-- P0082 pages 363 and 364, after displays 20 and 22.
The full large gcd count gives any fixed logarithmic saving in the
selected small conductor range. AI wrote the Lean code. Goldbach is open. -/
theorem small_conductor_large_gcd_log_count (γ a t : ℝ)
    (h1 : 1 < γ) (h2 : γ < 3 / 2) (ha : 0 < a) (ht : 0 < t) :
    ∃ κ K : ℝ, 0 < κ ∧ 0 < K ∧ ∀ N : ℕ, 2 ≤ N →
      ∀ P : ℝ, 1 < P → ∀ r : ℕ, 1 < r → (r : ℝ) ≤ F γ N ^ (1 / 2 : ℝ) →
        (r : ℝ) ≤ calE γ κ N ^ (1 / 7 : ℝ) → SelectedRealZero a P r → ∀ j : ℤ,
          (((Ioc (N / 2) N).filter (fun n =>
            (r : ℝ) / 24 ≤ (Int.gcd (nu γ n + j) r : ℝ))).card : ℝ) ≤
              K * N * (Real.log P) ^ (-t) := by
  obtain ⟨κ, C, hκ, hC, hcount⟩ := Task767.large_gcd_count_full γ h1 h2
  obtain ⟨D, hD, htau⟩ := leaf_tau_le_rpow (1 / 2) (by norm_num)
  obtain ⟨B, hB, hlog⟩ := real_zero_conductor_log_bound a (1 / 2) t ha (by norm_num) ht
  refine ⟨κ, 48 * C * D * B, hκ, by positivity, ?_⟩
  intro N hN P hP r hr hrX hsmall hsel j
  have hr' : (0 : ℝ) < r := by exact_mod_cast (by omega : 0 < r)
  obtain ⟨hrz, χ, β, _, hsq, hne, _, hleft, hright, hz, _⟩ :=
    hsel.resolve_left (fun h => (by omega : r ≠ 1) h.1)
  letI : NeZero r := hrz
  have hβ := hlog P hP r χ hne hsq β hleft hright.le hz
  let E := calE γ κ N
  have hE : 0 < E := Real.exp_pos _
  have hE1 : 1 ≤ E := by
    by_contra! h
    have hpow := Real.rpow_lt_one hE.le h (by norm_num : 0 < (1 / 7 : ℝ))
    have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast (by omega : 1 ≤ r)
    exact (not_lt_of_ge hr1) (hsmall.trans_lt hpow)
  have hrE : (r : ℝ) ≤ E := hsmall.trans <| by
    simpa using Real.rpow_le_rpow_of_exponent_le hE1 (by norm_num : (1 / 7 : ℝ) ≤ 1)
  have hsum : (∑ d ∈ r.divisors, (d : ℝ)) ≤ r.divisors.card * (r : ℝ) := by
    calc
      _ ≤ ∑ _d ∈ r.divisors, (r : ℝ) := by
        apply sum_le_sum
        intro d hd
        exact_mod_cast Nat.le_of_dvd (by omega : 0 < r) (Nat.mem_divisors.mp hd).1
      _ = _ := by simp
  have hsumE : (∑ d ∈ r.divisors, (d : ℝ)) / E ≤ r.divisors.card := by
    apply (div_le_iff₀ hE).2
    exact hsum.trans (mul_le_mul_of_nonneg_left hrE (by positivity))
  have hscale : (r : ℝ) ^ (1 / 2 : ℝ) / r = (r : ℝ) ^ (-(1 / 2 : ℝ)) := by
    rw [show -(1 / 2 : ℝ) = 1 / 2 - 1 by norm_num, Real.rpow_sub hr', Real.rpow_one]
  calc
    _ ≤ _ := hcount N hN r (by omega) hrX j
    _ ≤ 48 * C * N * r.divisors.card / r := by
      apply div_le_div_of_nonneg_right _ hr'.le
      have h := mul_le_mul_of_nonneg_left hsumE (show 0 ≤ C * N by positivity)
      dsimp [E] at h
      simp only [div_eq_mul_inv] at h ⊢
      nlinarith only [h]
    _ ≤ 48 * C * N * (D * (r : ℝ) ^ (1 / 2 : ℝ)) / r := by
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (htau r) (by positivity)) hr'.le
    _ = 48 * C * N * D * ((r : ℝ) ^ (1 / 2 : ℝ) / r) := by ring
    _ ≤ 48 * C * N * D * (B * (Real.log P) ^ (-t)) := by
      rw [hscale]
      exact mul_le_mul_of_nonneg_left hβ (by positivity)
    _ = _ := by ring

open scoped Classical in
/-- P0082 pages 363 and 364, cases ii c and ii d. At each scale choose
the conductor from display 9. For each shift its small conductor empty
product indices have any prescribed fixed logarithmic saving. -/
theorem selected_empty_small_log_count (γ t : ℝ)
    (h1 : 1 < γ) (h2 : γ < 3 / 2) (ht : 0 < t) :
    ∃ a κ K : ℝ, 0 < a ∧ 0 < κ ∧ 0 < K ∧ ∀ N : ℕ, 2 ≤ N →
      ∀ P : ℝ, 2 ≤ P → P ≤ F γ N ^ (1 / 2 : ℝ) →
        ∃ r : ℕ, 1 ≤ r ∧ (r : ℝ) ≤ P ∧ SelectedRealZero a P r ∧ ∀ j : ℤ,
          (((Ioc (N / 2) N).filter (fun n =>
            r ≠ 1 ∧ (r : ℝ) ≤ calE γ κ N ^ (1 / 7 : ℝ) ∧
              ¬ ∃ p : ℕ, p.Prime ∧ p ∣ r ∧ 3 < p ∧ ¬ (p : ℤ) ∣ nu γ n + j)).card : ℝ) ≤
                K * N * (Real.log P) ^ (-t) := by
  classical
  obtain ⟨a, ha, hchoose⟩ := leaf_selected_real_zero
  obtain ⟨κ, K, hκ, hK, hcount⟩ := small_conductor_large_gcd_log_count γ a t h1 h2 ha ht
  refine ⟨a, κ, K, ha, hκ, hK, fun N hN P hP hPX => ?_⟩
  obtain ⟨r, hr, hrP, hsel⟩ := hchoose P hP
  refine ⟨r, hr, hrP, hsel, fun j => ?_⟩
  by_cases hsmall : r ≠ 1 ∧ (r : ℝ) ≤ calE γ κ N ^ (1 / 7 : ℝ)
  · obtain ⟨hrz, χ, hp, hsq, hne⟩ := (selected_shape _ _ _ hsel).resolve_left hsmall.1
    letI : NeZero r := hrz
    obtain ⟨k,u,hru,hk,hu,hs⟩ := Decomp527a.real_primitive_conductor r χ hp hsq hne
    have hcard := hcount N hN P (by linarith) r (by have := hsmall.1; omega)
      (hrP.trans hPX) hsmall.2 hsel j
    apply le_trans _ hcard
    apply Nat.cast_le.mpr
    apply Finset.card_le_card
    intro n hn
    obtain ⟨hn, _, _, hempty⟩ := Finset.mem_filter.mp hn
    exact Finset.mem_filter.mpr ⟨hn, Decomp527a.empty_product_large_gcd r k u _ hru hk hu hs hempty⟩
  · have hzero : ∀ n : ℕ, ¬ (r ≠ 1 ∧ (r : ℝ) ≤ calE γ κ N ^ (1 / 7 : ℝ) ∧
          ¬ ∃ p : ℕ, p.Prime ∧ p ∣ r ∧ 3 < p ∧ ¬ (p : ℤ) ∣ nu γ n + j) :=
      fun _ h => hsmall ⟨h.1, h.2.1⟩
    simp only [hzero, filter_false, card_empty, Nat.cast_zero]
    exact mul_nonneg (mul_nonneg hK.le (Nat.cast_nonneg N))
      (Real.rpow_nonneg (Real.log_nonneg (by linarith)) _)

open Real Filter in
/-- P0082 page 364, after display 22. Every fixed power of log P is
eventually smaller than any positive multiple of the twelfth root of E.
Thus a fixed logarithmic saving alone falls short of the count in Lemma 7. -/
theorem fixed_log_saving_below_exception_scale (γ δ κ t C : ℝ) (h2 : γ < 3 / 2)
    (hδ : 0 < δ) (hκ : 0 < κ) (hC : 0 < C) :
    ∀ᶠ N : ℕ in Filter.atTop,
      C * Real.log (F γ N ^ (6 * δ)) ^ t < calE γ κ N ^ (1 / 12 : ℝ) := by
  let a := 3 - 2 * γ
  have ha : 0 < a := by dsimp [a]; linarith
  have hb : 0 < κ / 12 := by positivity
  have hd : 0 < 6 * δ := by positivity
  have hp := ((isLittleO_rpow_exp_pos_mul_atTop (γ * t / a) hb).const_mul_left
    (C * (6 * δ) ^ t)).bound (by norm_num : (0 : ℝ) < 1 / 2)
  have htend : Filter.Tendsto (fun N : ℕ => Real.log (N : ℝ) ^ a) Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop ha).comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  filter_upwards [htend.eventually hp, Filter.eventually_ge_atTop 2] with N hN hN2
  have hL := Real.log_pos (show (1 : ℝ) < N by exact_mod_cast (by omega : 1 < N))
  have hexp := Real.exp_pos (κ / 12 * Real.log (N : ℝ) ^ a)
  have hpow : (Real.log (N : ℝ) ^ a) ^ (γ * t / a) = Real.log (N : ℝ) ^ (γ * t) := by
    rw [← Real.rpow_mul hL.le]
    congr 1
    field_simp
  rw [Real.norm_eq_abs, Real.norm_eq_abs, hpow,
    abs_of_pos (mul_pos (mul_pos hC (Real.rpow_pos_of_pos hd _)) (Real.rpow_pos_of_pos hL _)),
    abs_of_pos hexp] at hN
  rw [BrudernPerelli1998.F, Real.log_rpow (Real.exp_pos _), Real.log_exp, Real.mul_rpow hd.le (Real.rpow_nonneg hL.le _),
    ← Real.rpow_mul hL.le, calE, ← Real.exp_mul]
  change C * ((6 * δ) ^ t * Real.log (N : ℝ) ^ (γ * t)) <
    Real.exp (κ * Real.log (N : ℝ) ^ a * (1 / 12))
  rw [show κ * Real.log (N : ℝ) ^ a * (1 / 12) = κ / 12 * Real.log (N : ℝ) ^ a by ring]
  linarith only [hN, hexp]

end LeanLab.ExceptionalSet.UpJ200.Decomp559b
