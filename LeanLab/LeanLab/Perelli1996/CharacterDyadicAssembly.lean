import LeanLab.Perelli1996.Char1122
import LeanLab.Perelli1996.CharacterEdges784

/-!
The contribution of a dyadic block to Perelli 1996 equation 25.
AI wrote the Lean code. Binary Goldbach is open.
-/

namespace LeanLab.Perelli1996.CharacterDyadicAssembly
open Finset Real
open LeanLab.PNTPort
open LeanLab.Perelli1996.Char1122
open scoped ArithmeticFunction.vonMangoldt Classical

/-- Page 485 equation 25. Bound the block of Gallagher windows using the
common endpoint formulas and the dyadic variance of the zero increments.
CONDITIONAL ON those estimates, density in equation 21 and reflection
and the gap for the good zeros. -/
theorem good_window_block_bound_of_zero_estimates (C d c ε B : ℝ)
    (hC : 0 < C) (hd : 0 < d) (hc : 1 ≤ c) (hε : 0 < ε) (hε' : ε ≤ 2 / 3)
    (hB : 5 * (d + 6) ≤ B) (hDensity : DensityInput C d)
    (hformula :
      ∃ C T₀ : ℝ, 0 < C ∧ 5 ≤ T₀ ∧ ∀ T : ℝ, T₀ ≤ T → ∃ U ∈ Set.Icc T (T + 1),
        ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), ∃ Z : Finset ℂ,
          (∀ ρ, ρ ∈ Z ↔ χ.LFunction ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧
            (if χ = 1 then |ρ.im| ≤ U else |ρ.im| < U)) ∧
          ∀ a b M : ℕ, T + 1 ≤ (a : ℝ) → a ≤ b → b < M →
            ‖Gallagher.win (fun n => (Λ n : ℂ) * χ (n : ZMod q) - (if χ = 1 then 1 else 0))
                M (b - a) b +
              ∑ ρ ∈ Z, (analyticOrderNatAt χ.LFunction ρ : ℂ) *
                ((b : ℂ) ^ ρ - (a : ℂ) ^ ρ) / ρ‖ ≤
              C * ((b : ℝ) / T * Real.log ((q : ℝ) * b * U) ^ 2 +
                (1 + Real.log ((q : ℝ) * b * U)) ^ 2))
    (hsampled : ∀ A d η K : ℝ, 0 < A → 0 ≤ d → 0 < η → η ≤ 5 / 6 → 0 ≤ K →
      ∃ C : ℝ, 0 < C ∧ ∀ N : ℝ, Real.exp 1 ≤ N → ∀ (q : ℕ+) (h T : ℝ),
        1 ≤ h → 6 * h ≤ N → (q : ℝ) ≤ (N / (3 * h)) ^ 3 →
        (q : ℝ) * (6 * N / h) ≤ N ^ (5 / 6 - η) → 6 * N / h ≤ T → T ≤ N →
        (q : ℝ) * T ≤ N ^ 2 → ∀ (a b : ℕ), N ≤ (a : ℝ) → a ≤ b → (b : ℝ) ≤ 2 * N →
        ∀ Z : DirichletCharacter ℂ (q : ℕ) → Finset ℂ,
          (∀ χ ρ, ρ ∈ Z χ → χ.LFunction ρ = 0 ∧ 0 < ρ.re ∧ |ρ.im| ≤ T ∧ ρ.re < 1 ∧
            (1 / 2 ≤ ρ.re → ρ.re ≤ 1 - 5 * (A + d + 3) / (12 * η) *
              (Real.log (Real.log N) / Real.log N))) →
          (∀ χ ρ, ρ ∈ Z χ → ρ.re < 1 / 2 → 1 - ρ ∈ Z χ⁻¹) →
          (∀ V : ℝ, N / (3 * h) ≤ V → V ≤ T → (q : ℝ) ≤ V ^ 3 → ∀ σ : ℝ, 1 / 2 ≤ σ → σ ≤ 1 →
            (∑ χ : DirichletCharacter ℂ (q : ℕ), ∑ ρ ∈ (Z χ).filter (fun ρ => σ ≤ ρ.re ∧ |ρ.im| ≤ V),
              (analyticOrderNatAt χ.LFunction ρ : ℝ)) ≤
              K * ((q : ℝ) * V) ^ (12 * (1 - σ) / 5) * Real.log ((q : ℝ) * V) ^ d) →
          (∑ n ∈ Ico a b, ∑ χ : DirichletCharacter ℂ (q : ℕ), ‖∑ ρ ∈ Z χ,
            (analyticOrderNatAt χ.LFunction ρ : ℂ) *
              ((((n : ℝ) + h : ℝ) : ℂ) ^ ρ - (n : ℂ) ^ ρ) / ρ‖ ^ 2) ≤
            C * h ^ 2 * N * Real.log N ^ (-A))
    (hreflection : ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (N : ℝ) (ρ : ℂ),
      goodCharacter B ε N χ → χ.LFunction ρ = 0 → 0 < ρ.re → ρ.re < 1 →
      goodCharacter B ε N χ⁻¹ ∧ χ⁻¹.LFunction (1 - ρ) = 0)
    (hgood_gap : ∀ {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q} {N X : ℝ},
      0 < B → 0 < ε → Real.exp 2 ≤ N → N ^ (1 / 2 : ℝ) ≤ X → X ≤ N ^ 2 →
      goodCharacter B ε N χ → ∀ {ρ : ℂ}, χ.LFunction ρ = 0 → ρ.re < 1 → |ρ.im| ≤ N →
      ρ.re < 1 - (5 / 2) * (B / ε) * (Real.log (Real.log X) / Real.log X)) :
    ∃ K T₀ : ℝ, 0 < K ∧ 5 ≤ T₀ ∧ ∀ N : ℝ, Real.exp 2 ≤ N →
      ∀ (q : ℕ) [NeZero q] (L a b M : ℕ),
        N ^ (99 / 100 : ℝ) ≤ (a : ℝ) → (a : ℝ) ≤ c * N → (a : ℝ) ≤ N ^ 2 →
        T₀ ≤ min (a : ℝ) N / 2 → 12 * c ≤ (L : ℝ) → 6 * (L : ℝ) ≤ a →
        (q : ℝ) ≤ a → (q : ℝ) ≤ ((a : ℝ) / (3 * L)) ^ 3 →
        (q : ℝ) * (6 * (a : ℝ) / L) ≤ (a : ℝ) ^ (5 / 6 - ε / 5) →
        a ≤ b → b ≤ 2 * a → b + L ≤ M →
        (∑ n ∈ Ico a b, (q : ℝ) / q.totient *
          ∑ χ : DirichletCharacter ℂ q, if goodCharacter B ε N χ then
            ‖Gallagher.win (fun k => (Λ k : ℂ) * χ (k : ZMod q) - (if χ = 1 then 1 else 0))
              M L (n + L)‖ ^ 2 else 0) ≤
          K * ((L : ℝ) ^ 2 * a * Real.log N ^ (-B) + (q : ℝ) * a * Real.log N ^ (4 : ℕ)) := by
  classical
  have hB0 : 0 < B := by linarith
  obtain ⟨F, T₀, hF, hT₀, hformula⟩ := hformula
  obtain ⟨D, hD, hvariance⟩ := hsampled
    (B + 3) d (ε / 5) C (by linarith) hd.le (by positivity) (by linarith) hC.le
  let G := 6 + Real.log 3
  let E := F * (6 * c + 1) * G ^ 2
  let K₁ := 8 * D * (1 / 2 : ℝ) ^ (-B)
  have hG : 0 < G := by dsimp [G]; linarith [Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 3)]
  have hE : 0 < E := by dsimp [E]; positivity
  have hK₁ : 0 < K₁ := by dsimp [K₁]; positivity
  refine ⟨K₁ + 2 * E ^ 2, T₀, by positivity, hT₀, ?_⟩
  intro N hN q _ L a b M halo hahi ha2 hTa hLlo hLhi hqa hqcrit hcrit hab hba hbM
  let X : ℝ := a
  let T := min X N / 2
  let A := Real.log N
  let P := (q : ℝ) / q.totient
  have hN1 : 1 ≤ N :=
    (Real.one_le_exp (by norm_num : (0 : ℝ) ≤ 2)).trans hN
  have hN0 : 0 < N := by linarith
  have hA : 2 ≤ A := by simpa [A] using Real.log_le_log (Real.exp_pos 2) hN
  have hA0 : 0 < A := by linarith
  have hP : 0 ≤ P := by dsimp [P]; positivity
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast NeZero.pos q
  have hq0 : (0 : ℝ) < q := by linarith
  have hL0 : (0 : ℝ) < L := by linarith
  have hL1 : (1 : ℝ) ≤ L := by linarith
  have hXlo : N ^ (1 / 2 : ℝ) ≤ X :=
    (Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)).trans halo
  have hX0 := (Real.rpow_pos_of_pos hN0 (1 / 2 : ℝ)).trans_le hXlo
  have hloghalf : A / 2 ≤ Real.log X := by
    have hh := Real.log_le_log (Real.rpow_pos_of_pos hN0 (1 / 2 : ℝ)) hXlo
    rw [Real.log_rpow hN0] at hh
    dsimp [A]
    linarith
  have hlogX : 1 ≤ Real.log X := by linarith
  have hXexp : Real.exp 1 ≤ X := (Real.le_log_iff_exp_le hX0).1 hlogX
  have hT5 : 5 ≤ T := hT₀.trans hTa
  have hT0 : 0 < T := by linarith
  have hTX : 2 * T ≤ X := by dsimp [T]; linarith [min_le_left X N]
  have hTN : 2 * T ≤ N := by dsimp [T]; linarith [min_le_right X N]
  have hXT : X ≤ 2 * c * T := by
    dsimp [T]
    rcases le_total X N with h | h
    · rw [min_eq_left h]
      nlinarith only [mul_le_mul_of_nonneg_right hc hX0.le]
    · rw [min_eq_right h]
      change X ≤ c * N at hahi
      linarith only [hahi]
  have hLT : 6 * X / (L : ℝ) ≤ T := by
    apply (div_le_iff₀ hL0).2
    have hh := mul_le_mul_of_nonneg_right hLlo hT0.le
    linarith only [hXT, hh]
  obtain ⟨U, hU, hf⟩ := hformula T hTa
  have hU0 : 0 < U := hT0.trans_le hU.1
  have hUX : U ≤ X := by linarith [hU.2]
  have hUN : U ≤ N := by linarith [hU.2]
  have hqU : (q : ℝ) * U ≤ X ^ 2 := by
    simpa only [pow_two] using mul_le_mul hqa hUX hU0.le hX0.le
  choose Z hZ hFχ using hf q
  let S (χ : DirichletCharacter ℂ q) := if goodCharacter B ε N χ then Z χ else ∅
  have hmem (χ : DirichletCharacter ℂ q) (ρ : ℂ) :
      ρ ∈ S χ ↔ goodCharacter B ε N χ ∧ χ.LFunction ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧
        (if χ = 1 then |ρ.im| ≤ U else |ρ.im| < U) := by
    by_cases hg : goodCharacter B ε N χ
    · simp only [S, hg, ite_true, true_and, hZ, iff_self]
    · simp [S, hg]
  have hvalid (χ : DirichletCharacter ℂ q) (ρ : ℂ) (hρ : ρ ∈ S χ) :
      χ.LFunction ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧ |ρ.im| ≤ U := by
    obtain ⟨_, hz, hβ, hβ', ht⟩ := (hmem χ ρ).1 hρ
    refine ⟨hz, hβ, hβ', ?_⟩
    split_ifs at ht with hχ
    · exact ht
    · exact ht.le
  have href (χ : DirichletCharacter ℂ q) (ρ : ℂ) (hρ : ρ ∈ S χ) : 1 - ρ ∈ S χ⁻¹ := by
    obtain ⟨hg, hz, hβ, hβ', ht⟩ := (hmem χ ρ).1 hρ
    obtain ⟨hg', hz'⟩ := hreflection q χ N ρ hg hz hβ hβ'
    refine (hmem χ⁻¹ (1 - ρ)).2 ⟨hg', hz', ?_, ?_, ?_⟩
    · simp only [Complex.sub_re, Complex.one_re]
      linarith
    · simp only [Complex.sub_re, Complex.one_re]
      linarith
    · simpa only [inv_eq_one, Complex.sub_im, Complex.one_im, zero_sub, abs_neg] using ht
  have hgap (χ : DirichletCharacter ℂ q) (ρ : ℂ) (hρ : ρ ∈ S χ) :
      ρ.re ≤ 1 - 5 * (B + 3 + d + 3) / (12 * (ε / 5)) *
        (Real.log (Real.log X) / Real.log X) := by
    obtain ⟨hz, _, hβ', ht⟩ := hvalid χ ρ hρ
    have hg := hgood_gap hB0 hε hN hXlo ha2
      ((hmem χ ρ).1 hρ).1 hz hβ' (ht.trans hUN)
    have hcoef : 5 * (B + 3 + d + 3) / (12 * (ε / 5)) ≤ (5 / 2) * (B / ε) := by
      rw [show 5 * (B + 3 + d + 3) / (12 * (ε / 5)) = (25 / 12 * (B + d + 6)) / ε by ring,
        ← mul_div_assoc]
      exact div_le_div_of_nonneg_right (by linarith) hε.le
    exact hg.le.trans (sub_le_sub_left
      (mul_le_mul_of_nonneg_right hcoef (div_nonneg (Real.log_nonneg hlogX) (by linarith))) 1)
  let q' : ℕ+ := ⟨q, NeZero.pos q⟩
  have habR : (a : ℝ) ≤ b := by exact_mod_cast hab
  have hbR : (b : ℝ) ≤ 2 * X := by
    change (b : ℝ) ≤ 2 * (a : ℝ)
    exact_mod_cast hba
  have hzerovariance := hvariance X hXexp q' (L : ℝ) U hL1 hLhi hqcrit hcrit
    (hLT.trans hU.1) hUX hqU a b le_rfl hab hbR S
    (fun χ ρ hρ =>
      let ⟨hz, hβ, hβ', ht⟩ := hvalid χ ρ hρ
      ⟨hz, hβ, ht, hβ', fun _ => hgap χ ρ hρ⟩) (fun χ ρ hρ _ => href χ ρ hρ)
    (by
      intro V hV _ _ σ hσ hσ'
      have hV2 : 2 ≤ V :=
        ((le_div_iff₀ (by positivity : 0 < 3 * (L : ℝ))).2 (by linarith)).trans hV
      exact hDensity q V σ hV2 hσ hσ' (fun χ => (S χ).filter (fun ρ => σ ≤ ρ.re ∧ |ρ.im| ≤ V))
        (fun χ ρ hρ => by
          obtain ⟨hρ, hσρ, hVρ⟩ := mem_filter.mp hρ
          obtain ⟨hz, _, hβ, _⟩ := hvalid χ ρ hρ
          exact ⟨hz, hσρ, hβ, hVρ⟩))
  let W (n : ℕ) (χ : DirichletCharacter ℂ q) := if goodCharacter B ε N χ then
    Gallagher.win (fun k => (Λ k : ℂ) * χ (k : ZMod q) - (if χ = 1 then 1 else 0)) M L (n + L) else 0
  let V (n : ℕ) (χ : DirichletCharacter ℂ q) := ∑ ρ ∈ S χ,
    (analyticOrderNatAt χ.LFunction ρ : ℂ) * ((↑((n : ℝ) + L) : ℂ) ^ ρ - (n : ℂ) ^ ρ) / ρ
  change (∑ n ∈ Ico a b, ∑ χ, ‖V n χ‖ ^ 2) ≤ D * (L : ℝ) ^ 2 * X * Real.log X ^ (-(B + 3))
    at hzerovariance
  have herr (n : ℕ) (hn : n ∈ Ico a b) (χ : DirichletCharacter ℂ q) :
      ‖W n χ + V n χ‖ ≤ E * A ^ 2 := by
    by_cases hg : goodCharacter B ε N χ
    · obtain ⟨hnlo, hnhi⟩ := mem_Ico.mp hn
      have hnR : X ≤ (n : ℝ) := by
        change (a : ℝ) ≤ n
        exact_mod_cast hnlo
      have ha' : T + 1 ≤ (n : ℝ) := by linarith
      have hb' : n + L < M := by omega
      have hmain := hFχ χ n (n + L) M ha' (by omega) hb'
      rw [Nat.add_sub_cancel_left] at hmain
      let y : ℝ := ((n + L : ℕ) : ℝ)
      let x := Real.log ((q : ℝ) * y * U)
      have hy1 : 1 ≤ y := by
        dsimp [y]
        push_cast
        linarith
      have hyX : y ≤ 3 * X := by
        have hnR' : (n : ℝ) ≤ b := by exact_mod_cast hnhi.le
        dsimp [y]
        push_cast
        linarith
      have hyT : y / T ≤ 6 * c := by
        apply (div_le_iff₀ hT0).2
        linarith only [hyX, hXT]
      have hlog0 : 0 ≤ x :=
        Real.log_nonneg (one_le_mul_of_one_le_of_one_le
          (one_le_mul_of_one_le_of_one_le hq1 hy1) (by linarith [hU.1]))
      have hlog : 1 + x ≤ G * A := by
        have harg : (q : ℝ) * y * U ≤ 3 * N ^ 5 := by
          calc
            _ ≤ N ^ 2 * (3 * N ^ 2) * N := by
              gcongr
              · exact hqa.trans ha2
              · linarith only [hyX, ha2]
            _ = _ := by ring
        have h := Real.log_le_log (show 0 < (q : ℝ) * y * U by positivity) harg
        rw [Real.log_mul (by norm_num) (pow_ne_zero 5 hN0.ne'), Real.log_pow] at h
        dsimp [x, A, G]
        have hA1 : 1 ≤ Real.log N := by dsimp [A] at hA; linarith
        have h3 := le_mul_of_one_le_right (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 3)) hA1
        push_cast at h
        nlinarith only [h, hA1, h3]
      have hsq := pow_le_pow_left₀ (show 0 ≤ 1 + x by linarith) hlog 2
      have hsq' := pow_le_pow_left₀ hlog0 (show x ≤ G * A by linarith) 2
      have hbound : F * (y / T * x ^ 2 + (1 + x) ^ 2) ≤ E * A ^ 2 := by
        calc
          _ ≤ F * (6 * c * (G * A) ^ 2 + (G * A) ^ 2) := by
            gcongr
          _ = _ := by dsimp only [E]; ring
      have hfinal := hmain.trans hbound
      simp only [W, V, S, hg, ite_true, Complex.ofReal_add, Complex.ofReal_natCast]
      by_cases hχ : χ = 1 <;> simpa only [hχ, ite_true, ite_false, Nat.cast_add]
        using hfinal
    · simp only [W, V, S, hg, ite_false, Finset.sum_empty, add_zero, norm_zero]
      positivity
  have hcharacter := CharacterEdges784.character_endpoint_error_energy q (Ico a b) W V (E * A ^ 2) herr
  have hPbound : 2 * P ≤ 8 * Real.log X := by
    have hh := TotientRatio320.ratio_le_log q (NeZero.pos q)
    have hl := Real.log_le_log hq0 hqa
    dsimp [P]
    linarith only [hh, hl, hlogX]
  have hpow : Real.log X ^ (-B) ≤ (1 / 2 : ℝ) ^ (-B) * A ^ (-B) := by
    rw [← Real.mul_rpow (by norm_num) hA0.le]
    exact Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by linarith)
  have hzero : 2 * P * (∑ n ∈ Ico a b, ∑ χ, ‖V n χ‖ ^ 2) ≤ K₁ * ((L : ℝ) ^ 2 * X * A ^ (-B)) := by
    calc
      _ ≤ (8 * Real.log X) * (D * (L : ℝ) ^ 2 * X * Real.log X ^ (-(B + 3))) :=
        mul_le_mul hPbound hzerovariance (by positivity) (by positivity)
      _ = (8 * D) * ((L : ℝ) ^ 2 * X * Real.log X ^ (-B - 2)) := by
        have hh : Real.log X * Real.log X ^ (-(B + 3)) = Real.log X ^ (-B - 2) := by
          nth_rw 1 [← Real.rpow_one (Real.log X)]
          rw [← Real.rpow_add (by linarith : 0 < Real.log X)]
          congr 1
          ring
        linear_combination (8 * D * (L : ℝ) ^ 2 * X) * hh
      _ ≤ (8 * D) * ((L : ℝ) ^ 2 * X * ((1 / 2 : ℝ) ^ (-B) * A ^ (-B))) := by
        gcongr
        exact (Real.rpow_le_rpow_of_exponent_le hlogX (by linarith)).trans hpow
      _ = _ := by dsimp only [K₁]; ring
  have hcard : ((Ico a b).card : ℝ) ≤ X := by
    rw [Nat.card_Ico, Nat.cast_sub hab]
    linarith only [hbR]
  calc
    _ = P * (∑ n ∈ Ico a b, ∑ χ, ‖W n χ‖ ^ 2) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun n _ => congrArg (P * ·) ?_)
      refine Finset.sum_congr rfl (fun χ _ => ?_)
      by_cases hg : goodCharacter B ε N χ
      · simp only [W, hg, ite_true]
      · simp [W, hg]
    _ ≤ _ := hcharacter
    _ ≤ K₁ * ((L : ℝ) ^ 2 * X * A ^ (-B)) + 2 * (q : ℝ) * X * (E * A ^ 2) ^ 2 :=
      add_le_add hzero (by gcongr)
    _ ≤ _ := by
      have hzero0 : 0 ≤ (L : ℝ) ^ 2 * X * A ^ (-B) := by positivity
      have herror0 : 0 ≤ (q : ℝ) * X * A ^ (4 : ℕ) := by positivity
      change _ ≤ (K₁ + 2 * E ^ 2) * ((L : ℝ) ^ 2 * X * A ^ (-B) + (q : ℝ) * X * A ^ (4 : ℕ))
      nlinarith only [mul_nonneg (show 0 ≤ 2 * E ^ 2 by positivity) hzero0,
        mul_nonneg hK₁.le herror0]

end LeanLab.Perelli1996.CharacterDyadicAssembly
