/-
Teräväinen, display 2.2 on page 6, Hypothesis 6.4 on page 22,
and the reduction to a single phase on page 30.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.Teravainen2016.BohrFourier
import LeanLab.Teravainen2016.WeightedPrimeSplit
import LeanLab.Teravainen2016.Display71PrimeEstimates

open Finset
open scoped Classical

namespace LeanLab.Teravainen2016

/-- A bound for each phase on the same cutoff interval gives a discrepancy
bound for the affine Fourier test. Each inner discrepancy is a complex
linear functional. The outer weights are nonnegative. -/
theorem display71_cutoff_fourier_discrepancy {ι : Type*} {C : ℕ}
    (s : Finset ι) (D : ι → (ℕ → ℂ) →ₗ[ℂ] ℂ) (w : ι → ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) (I : Finset ℕ) (Q : ℕ) (t c₀ : ℤ)
    (χ : ℤ → ℝ) (c : Fin C → ℂ) (α : Fin C → ℝ) (hc : ∀ k, ‖c k‖ ≤ C)
    (hχ : ∀ n : ℤ, (χ n : ℂ) = ∑ k, c k * eC (α k * n))
    (E : ℝ)
    (hphase : ∀ k : Fin C, ∑ i ∈ s, w i *
      ‖D i (fun m => if m ∈ I then eC (-(Q : ℝ) * α k * m) else 0)‖ ≤ E) :
    ∑ i ∈ s, w i * ‖D i (fun m => if m ∈ I then (χ (t - Q * m - c₀) : ℂ) else 0)‖
      ≤ (C : ℝ) ^ 2 * E := by
  let u (k : Fin C) := c k * eC (α k * (t - c₀ : ℤ))
  let F (k : Fin C) (m : ℕ) := if m ∈ I then eC (-(Q : ℝ) * α k * m) else 0
  have hu (k : Fin C) : ‖u k‖ ≤ C := by simpa only [u, norm_mul, eC_norm, mul_one] using hc k
  have hcut : (fun m : ℕ => if m ∈ I then (χ (t - Q * m - c₀) : ℂ) else 0) =
      ∑ k, u k • F k := by
    funext m
    rw [Finset.sum_apply]
    simp only [Pi.smul_apply, smul_eq_mul]
    by_cases hm : m ∈ I
    · simp only [hm, ite_eq_left, F, hχ, u, mul_assoc, ← Lemma53Port.eC_add_l]
      refine sum_congr rfl (fun k _ => ?_)
      congr 2
      push_cast
      ring
    · simp [F, hm]
  have hD (i : ι) : ‖D i (∑ k, u k • F k)‖ ≤
      ∑ k, ‖u k‖ * ‖D i (F k)‖ := by
    rw [map_sum]
    simpa only [map_smul, norm_smul] using
      (norm_sum_le Finset.univ (fun k : Fin C => D i (u k • F k)))
  rw [hcut]
  calc
    _ ≤ ∑ i ∈ s, w i * ∑ k, ‖u k‖ * ‖D i (F k)‖ :=
      sum_le_sum (fun i hi => mul_le_mul_of_nonneg_left (hD i) (hw i hi))
    _ = ∑ k, ‖u k‖ * ∑ i ∈ s, w i * ‖D i (F k)‖ := by
      simp only [mul_sum]
      rw [Finset.sum_comm]
      exact sum_congr rfl (fun k _ => sum_congr rfl (fun i _ => by ring))
    _ ≤ ∑ _k : Fin C, (C : ℝ) * E := by
      refine sum_le_sum (fun k _ => mul_le_mul (hu k) (hphase k) ?_ (Nat.cast_nonneg _))
      exact sum_nonneg (fun i hi => mul_nonneg (hw i hi) (norm_nonneg _))
    _ = _ := by simp; ring

/-- An aggregate bound for each common prefix gives an aggregate
bound for the twisted discrepancies. The sum of norms controls the
signed discrepancy in Hypothesis 6.4 by the triangle inequality. -/
theorem display71_sum_norm_twist_of_prefix_bound {ι : Type*}
    (S : Finset ι) (w : ι → ℝ) (hw : ∀ i ∈ S, 0 ≤ w i) (N : ℕ)
    (g : ι → ℕ → ℂ) (α Δ : ℝ)
    (H : ∀ k ≤ N, ∑ i ∈ S, w i * ‖∑ j ∈ range k, g i j‖ ≤ Δ) :
    ∑ i ∈ S, w i * ‖∑ j ∈ range N, eC (-(α * j)) * g i j‖ ≤
      (1 + 2 * Real.pi * distInt α * N) * Δ := by
  let a (j : ℕ) := eC (-(α * j))
  let G (i : ι) (k : ℕ) := ∑ j ∈ range k, g i j
  let K := 2 * Real.pi * distInt α
  have hK : 0 ≤ K := by dsimp [K, distInt]; positivity
  have hΔ : 0 ≤ Δ := (sum_nonneg (fun i hi => mul_nonneg (hw i hi) (norm_nonneg _))).trans
    (H N le_rfl)
  have hdiff (j : ℕ) : ‖a (j + 1) - a j‖ ≤ K := by
    have hstep : a (j + 1) = a j * eC (-α) := by
      dsimp only [a]
      rw [← Lemma53Port.eC_add_l]
      congr 1
      push_cast
      ring
    rw [hstep, ← mul_sub_one, norm_mul, show ‖a j‖ = 1 from eC_norm _, one_mul,
      norm_sub_rev]
    exact eC_neg_error α
  have hterm (i : ι) : ‖∑ j ∈ range N, a j * g i j‖ ≤
      ‖G i N‖ + ∑ j ∈ range (N - 1), K * ‖G i (j + 1)‖ := by
    have hparts := Finset.sum_range_by_parts a (g i) N
    simp only [smul_eq_mul] at hparts
    rw [hparts]
    calc
      _ ≤ ‖a (N - 1) * G i N‖ + ∑ j ∈ range (N - 1), ‖(a (j + 1) - a j) * G i (j + 1)‖ :=
        (norm_sub_le _ _).trans (add_le_add_right (norm_sum_le _ _) _)
      _ ≤ _ := by
        rw [norm_mul, show ‖a (N - 1)‖ = 1 from eC_norm _, one_mul]
        exact add_le_add_right (sum_le_sum fun j _ => by
          rw [norm_mul]
          exact mul_le_mul_of_nonneg_right (hdiff j) (norm_nonneg _)) _
  change ∑ i ∈ S, w i * ‖∑ j ∈ range N, a j * g i j‖ ≤ (1 + K * N) * Δ
  calc
    _ ≤ ∑ i ∈ S, w i * (‖G i N‖ + ∑ j ∈ range (N - 1), K * ‖G i (j + 1)‖) :=
      sum_le_sum (fun i hi => mul_le_mul_of_nonneg_left (hterm i) (hw i hi))
    _ = (∑ i ∈ S, w i * ‖G i N‖) +
        ∑ j ∈ range (N - 1), K * ∑ i ∈ S, w i * ‖G i (j + 1)‖ := by
      simp only [mul_add, mul_sum, sum_add_distrib]
      rw [sum_comm (s := S)]
      simp only [mul_left_comm]
    _ ≤ Δ + ∑ _j ∈ range (N - 1), K * Δ := by
      refine add_le_add (H N le_rfl) (sum_le_sum fun j hj => ?_)
      have hjN : j + 1 ≤ N := by have := mem_range.mp hj; omega
      exact mul_le_mul_of_nonneg_left (H (j + 1) hjN) hK
    _ ≤ _ := by
      rw [sum_const, card_range, nsmul_eq_mul]
      have hlen : ((N - 1 : ℕ) : ℝ) ≤ N := by exact_mod_cast Nat.sub_le N 1
      nlinarith only [mul_le_mul_of_nonneg_right hlen (mul_nonneg hK hΔ)]


/-- The affine prime-prefix estimate controls the sum of the norms of
the twisted semilinear discrepancies, with separate sieve weights. -/
theorem semilinear_major_arc_sum_norm (A : ℝ) (hA : 0 < A) :
    ∃ B : ℝ, 0 < B ∧ ∃ C : ℝ, 0 ≤ C ∧
      ∀ (X K b L N : ℕ), 2 ≤ X → 0 < K → b ≤ K → 2 ≤ K * L →
        K * (L + N) + b ≤ X + 1 → b.Coprime K →
      ∀ (S : Finset ℕ),
        (∀ d ∈ S, 1 ≤ d ∧ K.Coprime d ∧
          (K * d : ℝ) ≤ Real.sqrt X / Real.log X ^ B) →
      ∀ (w : ℕ → ℝ), (∀ d ∈ S, 0 ≤ w d ∧ w d ≤ 1) → ∀ α : ℝ,
      ∑ d ∈ S, w d * ‖∑ j ∈ range N, eC (-(α * j)) *
        (((if (K * (L + j) + b).Prime ∧ K * (L + j) + b ≡ 1 [MOD d]
          then 1 else 0) - K / ((K * d).totient : ℝ) /
          Real.log (K * (L + j) : ℕ) : ℝ) : ℂ)‖ ≤
        (1 + 2 * Real.pi * distInt α * N) *
          (2 * C * X / Real.log X ^ A + 2 * K * S.card / Real.log (K * L : ℕ)) := by
  obtain ⟨B, hB, C, hC, hPrefix⟩ := semilinear_prefix_of_bvPi A hA
  refine ⟨B, hB, C, hC, ?_⟩
  intro X K b L N hX hK hb hL hEnd hCop S hS w hw α
  let a (d : ℕ) := if h : K.Coprime d then (Nat.chineseRemainder h b 1 : ℕ) else 1
  have ha (d : ℕ) (hd : d ∈ S) : K.Coprime d ∧ a d ≡ b [MOD K] ∧ a d ≡ 1 [MOD d] := by
    have h := (hS d hd).2.1
    exact ⟨h, by simpa only [a, dite_eq_left h] using (Nat.chineseRemainder h b 1).property⟩
  have hProd (d : ℕ) (hd : d ∈ S) : (a d).Coprime (K * d) := by
    obtain ⟨_, hModK, hModD⟩ := ha d hd
    rw [Nat.coprime_mul_iff_right]
    constructor
    · simpa only [Nat.Coprime, hModK.gcd_eq] using hCop
    · simp only [Nat.Coprime, hModD.gcd_eq, Nat.gcd_one_left]
  let g (d j : ℕ) : ℝ :=
    (if (K * (L + j) + b).Prime ∧ K * (L + j) + b ≡ 1 [MOD d] then 1 else 0) -
      K / ((K * d).totient : ℝ) / Real.log (K * (L + j) : ℕ)
  change ∑ d ∈ S, w d * ‖∑ j ∈ range N, eC (-(α * j)) * (g d j : ℂ)‖ ≤ _
  apply display71_sum_norm_twist_of_prefix_bound S w (fun d hd => (hw d hd).1)
  intro k hk
  have hEndk := (Nat.add_le_add_right (Nat.mul_le_mul_left K (Nat.add_le_add_left hk L)) b).trans hEnd
  have hBv := hPrefix X K b L (L + k) hX hK hb hL (Nat.le_add_right L k) hEndk S a
    (fun d hd => ⟨(hS d hd).1, hProd d hd, (hS d hd).2.2⟩)
  refine le_trans (sum_le_sum (fun d hd => ?_)) hBv
  obtain ⟨hKd, hbK, hbD⟩ := ha d hd
  have hModel :
      K / ((K * d).totient : ℝ) * (∑ n ∈ Ico L (L + k), 1 / Real.log (K * n : ℕ)) =
        ∑ j ∈ range k, K / ((K * d).totient : ℝ) / Real.log (K * (L + j) : ℕ) := by
    rw [sum_Ico_eq_sum_range, Nat.add_sub_cancel_left, mul_sum]
    exact sum_congr rfl (fun j _ => by ring)
  have hCount :
      (∑ j ∈ range k, if (K * (L + j) + b).Prime ∧ K * (L + j) + b ≡ 1 [MOD d]
        then (1 : ℝ) else 0) = (((Ico (K * L + b) (K * (L + k) + b)).filter
          (fun p => p.Prime ∧ p ≡ a d [MOD K * d])).card : ℝ) := by
    rw [← show (∑ n ∈ Ico L (L + k),
        if (K * n + b).Prime ∧ K * n + b ≡ 1 [MOD d] then (1 : ℝ) else 0) =
        ∑ j ∈ range k, if (K * (L + j) + b).Prime ∧ K * (L + j) + b ≡ 1 [MOD d]
          then 1 else 0 by rw [sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]]
    rw [sum_boole, semilinear_prime_prefix_crt hK hKd hbK hbD]
  rw [← Complex.ofReal_sum, Complex.norm_real, Real.norm_eq_abs, hModel]
  simp only [g, sum_sub_distrib, hCount]
  exact mul_le_of_le_one_left (abs_nonneg _) (hw d hd).2


/-- Bounds for signed sums of complex discrepancies give a bound for
the sum of their norms. One sign choice handles each coordinate. -/
theorem sum_norm_le_of_signed_sum_bounds {ι : Type*} (S : Finset ι) (z : ι → ℂ)
    (w : ι → ℝ) (hw : ∀ i ∈ S, 0 ≤ w i ∧ w i ≤ 1) (D : ℝ)
    (H : ∀ t : ι → ℝ, (∀ i ∈ S, |t i| ≤ 1) → ‖∑ i ∈ S, (t i : ℂ) * z i‖ ≤ D) :
    ∑ i ∈ S, w i * ‖z i‖ ≤ 2 * D := by
  have hCoord (f : ℂ →ₗ[ℝ] ℝ) (hf : ∀ z, f z ≤ ‖z‖) :
      ∑ i ∈ S, w i * |f (z i)| ≤ D := by
    let t i := if 0 ≤ f (z i) then w i else -w i
    have ht (i : ι) (hi : i ∈ S) : |t i| ≤ 1 := by
      dsimp only [t]
      split_ifs <;> simpa only [abs_neg, abs_of_nonneg (hw i hi).1] using (hw i hi).2
    have hsum : f (∑ i ∈ S, (t i : ℂ) * z i) = ∑ i ∈ S, w i * |f (z i)| := by
      rw [map_sum]
      refine sum_congr rfl (fun i _ => ?_)
      rw [← Complex.real_smul, map_smul]
      change t i * f (z i) = w i * |f (z i)|
      by_cases h : 0 ≤ f (z i)
      · simp only [t, ite_eq_left h, abs_of_nonneg h]
      · rw [abs_of_neg (lt_of_not_ge h)]
        simp only [t, ite_eq_right h, neg_mul, mul_neg]
    rw [← hsum]
    exact (hf _).trans (H t ht)
  calc
    _ ≤ ∑ i ∈ S, w i * (|(z i).re| + |(z i).im|) := by
      exact sum_le_sum (fun i hi => mul_le_mul_of_nonneg_left
        (Complex.norm_le_abs_re_add_abs_im _) (hw i hi).1)
    _ ≤ _ := by
      simp only [mul_add, sum_add_distrib]
      have hre : (∑ i ∈ S, w i * |(z i).re|) ≤ D :=
        hCoord Complex.reCLM.toLinearMap Complex.re_le_norm
      have him : (∑ i ∈ S, w i * |(z i).im|) ≤ D :=
        hCoord Complex.imCLM.toLinearMap Complex.im_le_norm
      linarith only [hre, him]


/-- The logarithmic major arc bound in Section 10.2 also controls
the sum of the norms of the individual semilinear discrepancies. -/
theorem semilinear_major_arc_abs {ρ : ℝ} (hρ : 0 ≤ ρ) (hρhalf : ρ < 1 / 2)
    (B E A : ℕ) :
    ∃ M : ℝ, 0 < M ∧ ∃ L₀ : ℕ,
      ∀ L K b N D : ℕ, L₀ ≤ L → 0 < K → b < K → b.Coprime K → N ≤ L →
        (K : ℝ) ≤ Real.log L ^ B → (D : ℝ) ≤ (L : ℝ) ^ ρ →
      ∀ (S : Finset ℕ), (∀ d ∈ S, d ∈ Icc 1 D ∧ K.Coprime d) →
      ∀ (w : ℕ → ℝ), (∀ d ∈ S, 0 ≤ w d ∧ w d ≤ 1) →
      ∀ α : ℝ, distInt α * L ≤ Real.log L ^ E →
      ∑ d ∈ S, w d * ‖∑ j ∈ range N, eC (-(α * j)) *
        (((if (K * (L + j) + b).Prime ∧ K * (L + j) + b ≡ 1 [MOD d]
          then 1 else 0) - K / ((K * d).totient : ℝ) /
          Real.log (K * (L + j) : ℕ) : ℝ) : ℂ)‖ ≤
        M * L / Real.log L ^ A := by
  obtain ⟨M, hM, L₀, H⟩ := semilinear_major_arc hρ hρhalf B E A
  refine ⟨2 * M, by positivity, L₀, ?_⟩
  intro L K b N D hL hK hb hbK hN hKlog hD S hS w hw α hα
  let g (d j : ℕ) : ℝ :=
    (if (K * (L + j) + b).Prime ∧ K * (L + j) + b ≡ 1 [MOD d] then 1 else 0) -
      K / ((K * d).totient : ℝ) / Real.log (K * (L + j) : ℕ)
  let z (d : ℕ) : ℂ := ∑ j ∈ range N, eC (-(α * j)) * (g d j : ℂ)
  change ∑ d ∈ S, w d * ‖z d‖ ≤ _
  rw [show 2 * M * (L : ℝ) / Real.log L ^ A =
    2 * (M * (L : ℝ) / Real.log L ^ A) by ring]
  apply sum_norm_le_of_signed_sum_bounds S z w hw
  intro t ht
  have hSum : (∑ d ∈ S, (t d : ℂ) * z d) =
      ∑ j ∈ range N, eC (-(α * j)) * ((∑ d ∈ S, t d * g d j : ℝ) : ℂ) := by
    simp only [z, Complex.ofReal_sum, Complex.ofReal_mul, mul_sum]
    rw [sum_comm (s := S)]
    exact sum_congr rfl (fun j _ => sum_congr rfl (fun d _ => by ring))
  rw [hSum]
  exact H L K b N D hL hK hb hbK hN hKlog hD S hS t ht α hα


#print axioms semilinear_major_arc_abs
#print axioms sum_norm_le_of_signed_sum_bounds
#print axioms semilinear_major_arc_sum_norm
#print axioms display71_sum_norm_twist_of_prefix_bound
#print axioms display71_cutoff_fourier_discrepancy

end LeanLab.Teravainen2016
