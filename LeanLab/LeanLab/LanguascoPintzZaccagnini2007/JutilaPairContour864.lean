import LeanLab.LanguascoPintzZaccagnini2007.JutilaPrincipalShift864
import LeanLab.LanguascoPintzZaccagnini2007.JutilaPrincipalPole864
import LeanLab.LanguascoPintzZaccagnini2007.JutilaWeightedPair864
import LeanLab.LanguascoPintzZaccagnini2007.JutilaHarmonicUpper864

namespace LeanLab.LPZ2007

open Complex Finset

noncomputable section

/-- The divisor-scaled residue on Jutila page 53.
Multiplication by the Dirichlet factor leaves the original residue times the
principal character at the divisor divided by the divisor.
AI wrote the Lean code. Goldbach is open. -/
theorem jutila_principal_residue_divisor864 {q : ℕ} [NeZero q]
    (s : ℂ) (hs : s.re < 1) (A B : ℝ) (hA : 0 < A) (hB : 0 < B) (d : ℕ) (hd : 0 < d) :
    let χ : DirichletCharacter ℂ q := 1
    let F (A B : ℝ) (w : ℂ) := χ.LFunction (1 + s + w) *
      ((B : ℂ) ^ w - (A : ℂ) ^ w) * Gamma w
    LSeries.term (fun n : ℕ => χ n) (1 + s) d * residue (F (A / d) (B / d)) (-s) =
      (χ d / (d : ℂ)) * residue (F A B) (-s) := by
  intro χ F
  have hd₀ : (0 : ℝ) < d := by exact_mod_cast hd
  have hdC : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  change LSeries.term (fun n : ℕ => χ n) (1 + s) d *
      residue (F (A / d) (B / d)) (-s) = _
  rw [show residue (F (A / d) (B / d)) (-s) = _ from
      jutila_principal_pole_residue864 q s hs _ _ (div_pos hA hd₀) (div_pos hB hd₀),
    show residue (F A B) (-s) = _ from jutila_principal_pole_residue864 q s hs A B hA hB,
    LSeries.term_of_ne_zero hd.ne']
  by_cases h : s = 0
  · simp only [h, add_zero, cpow_one, ite_true]
    rw [Real.log_div hB.ne' hd₀.ne', Real.log_div hA.ne' hd₀.ne']
    rw [show Real.log B - Real.log d - (Real.log A - Real.log d) =
      Real.log B - Real.log A by ring]
  · simp only [ite_eq_right h]
    have hpow (Y : ℝ) (hY : 0 ≤ Y) :
        ((↑(Y / d) : ℂ) ^ (-s)) = (Y : ℂ) ^ (-s) * (d : ℂ) ^ s := by
      have h' := div_cpow_ofReal_nonneg hY (Nat.cast_nonneg d) (-s)
      simpa only [ofReal_div, cpow_neg (d : ℂ) s, div_inv_eq_mul, ofReal_natCast] using h'
    rw [hpow A hA.le, hpow B hB.le, cpow_add 1 s hdC, cpow_one]
    field_simp [cpow_ne_zero_iff.mpr (Or.inl hdC)]

/-- The contour remainder after the substitution n equals d times k.
The bound is uniform in the divisor. The extra factor d to the power minus
epsilon can be dropped for positive integer d. -/
theorem jutila_smoothed_divisor_error864 (ε : ℝ) (hε : 0 < ε) (hsmall : ε ≤ 1 / 100) :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) [NeZero q], ∀ (χ : DirichletCharacter ℂ q)
      (s : ℂ) (T A B : ℝ) (d : ℕ), 0 ≤ s.re → s.re ≤ 2 * ε → 1 ≤ T →
      |s.im| ≤ 2 * T → 0 < A → A ≤ B → 0 < d →
      let f (n : ℕ) := LSeries.term (fun n : ℕ => χ n) (1 + s) n
      let F (w : ℂ) := χ.LFunction (1 + s + w) * ((B : ℂ) ^ w - (A : ℂ) ^ w) * Gamma w
      let P := if χ = 1 then (χ d / (d : ℂ)) * residue F (-s) else 0
      ‖f d * (∑' n : ℕ, f n *
          ((Real.exp (-((n : ℝ) / (B / d))) : ℂ) - (Real.exp (-((n : ℝ) / (A / d))) : ℂ))) - P‖ ≤
        C * ((q : ℝ) * T) ^ (1 / 2 : ℝ) * A ^ (ε - 1) := by
  classical
  obtain ⟨K, hK, hp⟩ := jutila_principal_smoothed_sum864 ε hε hsmall
  obtain ⟨L, hL, hn⟩ := jutila_nonprincipal_smoothed_sum864 ε hε hsmall
  refine ⟨K + L, add_pos hK hL, ?_⟩
  intro q _ χ s T A B d hs₀ hs₂ hT ht hA hAB hd f F P
  let G (w : ℂ) := χ.LFunction (1 + s + w) *
    (((↑(B / d) : ℂ) ^ w) - ((↑(A / d) : ℂ) ^ w)) * Gamma w
  let Z := ∑' n : ℕ, f n *
    ((Real.exp (-((n : ℝ) / (B / d))) : ℂ) - (Real.exp (-((n : ℝ) / (A / d))) : ℂ))
  let E := if χ = 1 then residue G (-s) else 0
  let X := ((q : ℝ) * T) ^ (1 / 2 : ℝ)
  have hd₀ : (0 : ℝ) < d := by exact_mod_cast hd
  have hd₁ : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hA' := div_pos hA hd₀
  have hAB' := div_le_div_of_nonneg_right hAB hd₀.le
  have hP : P = f d * E := by
    dsimp only [P, E]
    by_cases h : χ = 1
    · subst χ
      rw [ite_eq_left rfl, ite_eq_left rfl]
      exact (jutila_principal_residue_divisor864 s (by linarith) A B hA (hA.trans_le hAB) d hd).symm
    · rw [ite_eq_right h, ite_eq_right h, mul_zero]
  have hE : ‖Z - E‖ ≤ (K + L) * X * (A / d) ^ (ε - 1) := by
    dsimp only [E]
    by_cases h : χ = 1
    · subst χ
      rw [ite_eq_left rfl]
      refine (hp q s T (A / d) (B / d) hs₀ hs₂ hT ht hA' hAB').trans ?_
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
        (by positivity)
    · rw [ite_eq_right h, sub_zero]
      refine (hn q χ h s T (A / d) (B / d) hs₀ hs₂ hT ht hA' hAB').trans ?_
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
        (by positivity)
  have hf : ‖f d‖ ≤ (d : ℝ)⁻¹ := by
    dsimp only [f]
    rw [LSeries.term_of_ne_zero hd.ne', norm_div, norm_natCast_cpow_of_pos hd, add_re, one_re]
    refine (div_le_div_of_nonneg_right (χ.norm_le_one _) (by positivity)).trans ?_
    rw [← one_div]
    exact one_div_le_one_div_of_le hd₀
      (by simpa using Real.rpow_le_rpow_of_exponent_le hd₁ (by linarith : (1 : ℝ) ≤ 1 + s.re))
  have hdscale : (d : ℝ)⁻¹ * (A / d) ^ (ε - 1) ≤ A ^ (ε - 1) := by
    have hpow : (d : ℝ) ^ (ε - 1) * (d : ℝ) = (d : ℝ) ^ ε := by
      calc
        _ = (d : ℝ) ^ (ε - 1) * (d : ℝ) ^ (1 : ℝ) := by rw [Real.rpow_one]
        _ = _ := by rw [← Real.rpow_add hd₀]; congr 1; ring
    calc
      _ = A ^ (ε - 1) / ((d : ℝ) ^ (ε - 1) * (d : ℝ)) := by
        rw [Real.div_rpow hA.le hd₀.le]
        field_simp
      _ ≤ _ := by
        rw [hpow]
        exact div_le_self (by positivity) (Real.one_le_rpow hd₁ hε.le)
  change ‖f d * Z - P‖ ≤ (K + L) * X * A ^ (ε - 1)
  rw [hP, ← mul_sub, norm_mul]
  calc
    _ ≤ (d : ℝ)⁻¹ * ((K + L) * X * (A / d) ^ (ε - 1)) :=
      mul_le_mul hf hE (norm_nonneg _) (by positivity)
    _ = (K + L) * X * ((d : ℝ)⁻¹ * (A / d) ^ (ε - 1)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hdscale
      (mul_nonneg (add_nonneg hK.le hL.le) (by positivity))

/-- The total contour remainder for one character pair on Jutila page 53.
The absolute divisor coefficient sum contributes the factor R squared. -/
theorem jutila_weighted_pair_error864 (ε : ℝ) (hε : 0 < ε) (hsmall : ε ≤ 1 / 100) :
    ∃ C : ℝ, 0 < C ∧ ∀ (m : ℕ) [NeZero m], ∀ (χ : DirichletCharacter ℂ m)
      (q q' : ℕ) (R : ℕ) (s : ℂ) (T A B : ℝ), 0 ≤ s.re → s.re ≤ 2 * ε →
      1 ≤ T → |s.im| ≤ 2 * T → 0 < A → A ≤ B →
      let S (q : ℕ) := (range (R + 1)).filter (fun r => Nat.Coprime r q ∧ Squarefree r)
      let f (n : ℕ) := LSeries.term (fun n : ℕ => χ n) (1 + s) n
      let W (A B : ℝ) (n : ℕ) :=
        (Real.exp (-((n : ℝ) / B)) : ℂ) - (Real.exp (-((n : ℝ) / A)) : ℂ)
      let F (w : ℂ) := χ.LFunction (1 + s + w) * ((B : ℂ) ^ w - (A : ℂ) ^ w) * Gamma w
      let P (d : ℕ) := if χ = 1 then (χ d / (d : ℂ)) * residue F (-s) else 0
      ‖(∑' n : ℕ, ((jutC1129 R q n * jutC1129 R q' n : ℝ) : ℂ) * (f n * W A B n)) -
        ∑ r ∈ S q, ∑ r' ∈ S q', ∑ d ∈ (r * r').divisors,
          ((jutH1129 (fun p => 1 - (p : ℝ)) r r' d / ((r : ℝ) * r') : ℝ) : ℂ) * P d‖ ≤
        C * ((m : ℝ) * T) ^ (1 / 2 : ℝ) * A ^ (ε - 1) * (R : ℝ) ^ 2 := by
  classical
  obtain ⟨K, hK, herr⟩ := jutila_smoothed_divisor_error864 ε hε hsmall
  refine ⟨4 * K, by positivity, ?_⟩
  intro m _ χ q q' R s T A B hs₀ hs₂ hT ht hA hAB S f W F P
  let H (r r' d : ℕ) := jutH1129 (fun p => 1 - (p : ℝ)) r r' d
  let E (d : ℕ) := f d * (∑' n, f n * W (A / d) (B / d) n) - P d
  let Y := K * ((m : ℝ) * T) ^ (1 / 2 : ℝ) * A ^ (ε - 1)
  have hY : 0 ≤ Y := by dsimp [Y]; positivity
  have hE (d : ℕ) (hd : 0 < d) : ‖E d‖ ≤ Y :=
    herr m χ s T A B d hs₀ hs₂ hT ht hA hAB hd
  have hS (q r : ℕ) (hr : r ∈ S q) : r ≤ R ∧ Squarefree r :=
    ⟨Nat.lt_succ_iff.mp (mem_range.mp (mem_filter.mp hr).1), (mem_filter.mp hr).2.2⟩
  have hcoeff := jutila_contour_coefficient_sum864 R (S q) (S q') (hS q) (hS q')
  have hu : 0 ≤ (1 + s).re := by rw [add_re, one_re]; linarith
  have heq := jutila_weighted_pair_smoothed864 χ q q' (R : ℝ) (1 + s) hu A B hA (hA.trans_le hAB)
  dsimp only at heq
  simp only [Nat.floor_natCast] at heq
  change (∑' n : ℕ, ((jutC1129 R q n * jutC1129 R q' n : ℝ) : ℂ) * (f n * W A B n)) =
    ∑ r ∈ S q, ∑ r' ∈ S q', ∑ d ∈ (r * r').divisors,
      ((H r r' d / ((r : ℝ) * r') : ℝ) : ℂ) * (f d * ∑' n, f n * W (A / d) (B / d) n) at heq
  rw [heq]
  simp_rw [← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ r ∈ S q, ∑ r' ∈ S q', ∑ d ∈ (r * r').divisors,
        (|H r r' d| / ((r : ℝ) * r')) * Y := by
      refine (norm_sum_le _ _).trans (sum_le_sum fun r hr => ?_)
      refine (norm_sum_le _ _).trans (sum_le_sum fun r' hr' => ?_)
      refine (norm_sum_le _ _).trans (sum_le_sum fun d hd => ?_)
      change ‖((H r r' d / ((r : ℝ) * r') : ℝ) : ℂ) *
        (f d * ∑' n, f n * W (A / d) (B / d) n) -
        ((H r r' d / ((r : ℝ) * r') : ℝ) : ℂ) * P d‖ ≤ _
      rw [← mul_sub, norm_mul, norm_real, Real.norm_eq_abs, abs_div, abs_of_nonneg (by positivity : 0 ≤ (r : ℝ) * r')]
      exact mul_le_mul_of_nonneg_left (hE d (Nat.pos_of_mem_divisors hd)) (by positivity)
    _ = (∑ r ∈ S q, ∑ r' ∈ S q', (∑ d ∈ (r * r').divisors, |H r r' d|) /
        ((r : ℝ) * r')) * Y := by simp_rw [Finset.sum_div, Finset.sum_mul]
    _ ≤ (4 * (R : ℝ) ^ 2) * Y := mul_le_mul_of_nonneg_right hcoeff hY
    _ = _ := by dsimp only [Y]; ring

/-- The arithmetic factor multiplying the principal residue on page 53.
Each divisor is coprime to the conductor and Lemma 3 leaves the diagonal. -/
theorem jutila_principal_pair_pole864 (q : ℕ) [NeZero q] (R : ℝ) (V : ℂ) :
    let S := (range (⌊R⌋₊ + 1)).filter (fun r => Nat.Coprime r q ∧ Squarefree r)
    let χ : DirichletCharacter ℂ q := 1
    (∑ r ∈ S, ∑ r' ∈ S, ∑ d ∈ (r * r').divisors,
        ((jutH1129 (fun p => 1 - (p : ℝ)) r r' d / ((r : ℝ) * r') : ℝ) : ℂ) *
          ((χ d / (d : ℂ)) * V)) =
      (↑(∑ r ∈ S, (Nat.totient r : ℝ) / (r : ℝ) ^ 2) : ℂ) * V := by
  classical
  intro S χ
  let H (r r' d : ℕ) := jutH1129 (fun p => 1 - (p : ℝ)) r r' d
  have hdiag := jutila_c_diagonal_task855 R q q
  simp only [and_assoc, and_left_comm, and_self] at hdiag
  calc
    _ = (↑(∑ r ∈ S, ∑ r' ∈ S, (∑ d ∈ (r * r').divisors, H r r' d / d) /
        ((r : ℝ) * r')) : ℂ) * V := by
      push_cast
      simp only [Finset.sum_div, Finset.sum_mul]
      refine sum_congr rfl fun r hr => sum_congr rfl fun r' hr' => sum_congr rfl fun d hd => ?_
      have hdvd := Nat.dvd_of_mem_divisors hd
      have hrq := (Finset.mem_filter.mp hr).2.1
      have hr'q := (Finset.mem_filter.mp hr').2.1
      have hcop := (Nat.coprime_mul_iff_left.mpr ⟨hrq, hr'q⟩).coprime_dvd_left hdvd
      have hχ : χ d = 1 := MulChar.one_apply ((ZMod.isUnit_iff_coprime d q).mpr hcop)
      rw [hχ]
      change (↑(H r r' d) / ((r : ℂ) * r')) * ((1 / (d : ℂ)) * V) =
        ((↑(H r r' d) / (d : ℂ)) / ((r : ℂ) * r')) * V
      ring
    _ = _ := by
      change (↑(∑ r ∈ S, ∑ r' ∈ S, (∑ d ∈ (r * r').divisors, H r r' d / d) /
        ((r : ℝ) * r')) : ℂ) * V = _
      rw [show (∑ r ∈ S, ∑ r' ∈ S, (∑ d ∈ (r * r').divisors, H r r' d / d) /
        ((r : ℝ) * r')) = ∑ r ∈ S, (Nat.totient r : ℝ) / (r : ℝ) ^ 2 by simpa [S, H, and_comm] using hdiag]

end

end LeanLab.LPZ2007

#print axioms LeanLab.LPZ2007.jutila_principal_residue_divisor864
#print axioms LeanLab.LPZ2007.jutila_smoothed_divisor_error864
#print axioms LeanLab.LPZ2007.jutila_weighted_pair_error864
#print axioms LeanLab.LPZ2007.jutila_principal_pair_pole864
