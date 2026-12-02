import LeanLab.ExceptionalSet.AffinePhase553
import LeanLab.ExceptionalSet.DyadicScale745
import LeanLab.ExceptionalSet.Lemma9Proved1129

/-!
Linear twists of the Brüdern and Perelli exponential sum.
Theorem 2 on page 354 and the derivative class argument on page 377.
https://doi.org/10.5802/aif.1621
AI wrote the Lean code. Goldbach is open.
-/

namespace LeanLab.ExceptionalSet.TwistedPhase745

open Real Finset Filter
open U1539
open LeanLab.ExceptionalSet.BrudernPerelli1998 (F)

/-- The dyadic sum of Theorem 2 keeps its saving with an arbitrary linear twist
when written with the open lower endpoint of Lemma 10. -/
theorem twisted_double_block (γ c C : ℝ) (h1 : 1 < γ) (h2 : γ < 3 / 2)
    (hc0 : 0 < c) (hc1 : c < 1) (hC0 : 0 < C) (hC1 : C < γ - 1) :
    ∃ κ A : ℝ, 0 < κ ∧ 0 < A ∧ ∀ N : ℕ, 1 ≤ N → ∀ α : ℝ,
      F γ (2 * N) ^ (-c) ≤ |α| → |α| ≤ F γ N ^ C → ∀ β : ℝ,
        ‖∑ n ∈ Ioc N (2 * N), eC (α * F γ n + β * n)‖ ≤
          A * N * Real.exp (-κ * Real.log N ^ (3 - 2 * γ)) := by
  let θ := min (1 / 4 : ℝ) ((γ - 1 - C) / (2 * γ))
  have hθ0 : 0 < θ := lt_min (by norm_num) (div_pos (by linarith) (by linarith))
  have hθ1 : θ < 1 / 2 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have hθC : 1 + C < γ * (1 - θ) := by
    have hm : θ ≤ (γ - 1 - C) / (2 * γ) := min_le_right _ _
    have hγθ : γ * θ ≤ (γ - 1 - C) / 2 := by
      calc γ * θ ≤ γ * ((γ - 1 - C) / (2 * γ)) :=
        mul_le_mul_of_nonneg_left hm (by linarith)
        _ = (γ - 1 - C) / 2 := by
          have : γ ≠ 0 := by linarith
          field_simp
    nlinarith
  have hd1 : 1 / (1 - θ / 2) < 1 / (1 - θ) :=
    one_div_lt_one_div_of_lt (by linarith) (by linarith)
  have hd2 : 1 / (1 - θ) ≤ 2 := by rw [div_le_iff₀ (by linarith)]; linarith
  have hd3 : 0 < 1 / (1 - θ / 2) := div_pos one_pos (by linarith)
  have hδ0 : 0 < deltaK c θ := by
    unfold deltaK
    have : 0 < 1 / (1 - θ) - 1 / (1 - θ / 2) := by linarith
    have : 0 < 1 - c := by linarith
    positivity
  have hδ1 : deltaK c θ < 1 := by
    unfold deltaK
    have : (1 - c) * (1 / (1 - θ) - 1 / (1 - θ / 2)) < 2 := by nlinarith
    nlinarith
  obtain ⟨B, d, hB, hd, hK⟩ := AffinePhase553.bound_affine_twist_of_lemma10
    KaracubaSplit.lemma10_proved θ (θ / 2) (3 / 4) (deltaK c θ)
    hδ0 hδ1 (by linarith) (by linarith) (by linarith) (by norm_num)
  obtain ⟨-, -, -, -, -, h16a, h16b⟩ := section8_derivative_inputs
  obtain ⟨N₀, hN₀⟩ := classMembership_of_leaves h16a h16b γ c C θ
    h1 h2 hc0 hc1 hC0 hC1 hθ0 hθ1 hθC
  have hNreal : Tendsto (fun N : ℕ => (N : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hlog := Real.tendsto_log_atTop.comp hNreal
  have hpow := (tendsto_rpow_atTop (sub_pos.mpr h1)).comp hlog
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp
    (hpow.eventually_ge_atTop (2 / (9 * deltaK c θ)))
  let T := max N₀ (max N₁ 2)
  obtain ⟨B₀, hB₀⟩ := leaf_T2_small γ (d / 100) T
  refine ⟨d / 100, max B₀ B, by positivity, hB.trans_le (le_max_right _ _), ?_⟩
  intro N hN α hlo hhi β
  have hF : 0 < F γ (2 * N) ^ (-c) := Real.rpow_pos_of_pos (Real.exp_pos _) _
  have hE : 0 ≤ (N : ℝ) * Real.exp (-(d / 100) * Real.log N ^ (3 - 2 * γ)) :=
    mul_nonneg (Nat.cast_nonneg _) (Real.exp_pos _).le
  by_cases hbig : T ≤ N
  · have hlarge (a b : ℝ) (ha : 0 < a) (haLo : F γ (2 * N) ^ (-c) ≤ a)
        (haHi : a ≤ F γ N ^ C) :
        ‖∑ n ∈ Ioc N (2 * N), eC (a * F γ n + b * n)‖ ≤
          max B₀ B * N * Real.exp (-(d / 100) * Real.log N ^ (3 - 2 * γ)) := by
      have hn₀ : N₀ ≤ N := (le_max_left _ _).trans hbig
      have hn₁ : N₁ ≤ N := ((le_max_left _ _).trans (le_max_right _ _)).trans hbig
      have hn₂ : 2 ≤ N := ((le_max_right _ _).trans (le_max_right _ _)).trans hbig
      obtain ⟨hc, hk, hku⟩ := hN₀ N hn₀ a ha haLo haHi
      have hbudget : 2 ≤ deltaK c θ * (kN γ N : ℝ) := by
        have hpowN := hN₁ N hn₁
        change 2 / (9 * deltaK c θ) ≤ Real.log N ^ (γ - 1) at hpowN
        have hlog := (div_le_iff₀ (by positivity : 0 < 9 * deltaK c θ)).mp hpowN
        have hklo : 9 * Real.log N ^ (γ - 1) ≤ (kN γ N : ℝ) := by
          unfold kN
          push_cast
          exact (Nat.lt_floor_add_one _).le
        nlinarith [mul_le_mul_of_nonneg_left hklo hδ0.le]
      have hbound := hK N hN (fun x => a * F γ x) (kN γ N) hc hbudget b 0
      simp only [add_zero] at hbound
      refine hbound.trans ?_
      have hconv := leaf_T2_conv γ d h1 hd N hn₂ (kN γ N) hk hku
      calc
        B * (N : ℝ) ^ (1 - d / (kN γ N : ℝ) ^ 2) ≤
            B * ((N : ℝ) * Real.exp (-(d / 100) * Real.log N ^ (3 - 2 * γ))) :=
          mul_le_mul_of_nonneg_left hconv hB.le
        _ ≤ _ := by
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_right (le_max_right _ _) hE
    rcases le_or_gt 0 α with hα | hα
    · rw [abs_of_nonneg hα] at hlo hhi
      exact hlarge α β (hF.trans_le hlo) hlo hhi
    · rw [abs_of_neg hα] at hlo hhi
      have heq : (∑ n ∈ Ioc N (2 * N), eC (α * F γ n + β * n)) =
          (starRingEnd ℂ) (∑ n ∈ Ioc N (2 * N), eC ((-α) * F γ n + (-β) * n)) := by
        rw [map_sum]
        apply sum_congr rfl
        intro n _
        rw [← eC_neg]
        congr 1
        ring
      rw [heq, Complex.norm_conj]
      exact hlarge (-α) (-β) (neg_pos.mpr hα) hlo hhi
  · calc
      _ ≤ ∑ n ∈ Ioc N (2 * N), ‖eC (α * F γ n + β * n)‖ := norm_sum_le _ _
      _ ≤ (N : ℝ) + 1 := by
        simp only [norm_eC, sum_const, nsmul_eq_mul, mul_one, Nat.card_Ioc,
          show 2 * N - N = N by omega]
        linarith
      _ ≤ B₀ * N * Real.exp (-(d / 100) * Real.log N ^ (3 - 2 * γ)) :=
        hB₀ N hN (lt_of_not_ge hbig)
      _ ≤ _ := by
        simp only [mul_assoc]
        exact mul_le_mul_of_nonneg_right (le_max_left _ _) hE

/-- The dyadic bound with an arbitrary linear twist on the upper half of
the first N integers. This is the common completion input in the parity routes. -/
theorem twisted_half_block (γ : ℝ) (h1 : 1 < γ) (h2 : γ < 3 / 2) :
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
    twisted_double_block γ c' C' h1 h2 hc'0 hc'1 hC'0 hC'1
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
  obtain ⟨N₁, hN₁⟩ := leaf_T2_large_one γ (κ / 2) h1 h2
  let T := max N₀ (max N₁ 2)
  obtain ⟨A₀, hA₀⟩ := leaf_T2_small γ (κ / 2) T
  refine ⟨κ / 2, max A₀ (A + 1), half_pos hκ, (by positivity : 0 ≤ A + 1).trans
    (le_max_right _ _), ?_⟩
  intro N hN α hlo hhi β
  let e := Real.exp (-(κ / 2) * Real.log N ^ (3 - 2 * γ))
  have he : 0 ≤ (N : ℝ) * e := by unfold e; positivity
  let f : ℕ → ℂ := fun n => eC (α * F γ n + β * n)
  let M := N / 2
  have hCard (u v : ℕ) : ‖∑ n ∈ Ioc u v, f n‖ ≤ ((v - u : ℕ) : ℝ) := by
    refine (norm_sum_le _ _).trans_eq ?_
    simp [f, norm_eC, Nat.card_Ioc]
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
    have hpM := DyadicScale745.log_power_le_of_rpow_le N M p γ hN1 hp0.le (by linarith) hR
    have hp2M := DyadicScale745.log_power_le_of_rpow_le N (2 * (M : ℝ)) p γ hN1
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
      have h₁ := DyadicScale745.log_power_le_of_rpow_le N M p (3 - 2 * γ) hN1 hp0.le hq.le hR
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
      _ ≤ _ := by simpa only [mul_assoc] using mul_le_mul_of_nonneg_right (le_max_right A₀ (A + 1)) he
  · calc
      _ ≤ ((N - M : ℕ) : ℝ) := hCard _ _
      _ ≤ (N : ℝ) + 1 := by
        have : ((N - M : ℕ) : ℝ) ≤ N := by exact_mod_cast Nat.sub_le N M
        linarith
      _ ≤ A₀ * N * e := hA₀ N hN (lt_of_not_ge hbig)
      _ ≤ _ := by simpa only [mul_assoc] using mul_le_mul_of_nonneg_right (le_max_left A₀ (A + 1)) he

end LeanLab.ExceptionalSet.TwistedPhase745
