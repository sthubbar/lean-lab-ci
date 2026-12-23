import LeanLab.LanguascoPintzZaccagnini2007.SPLIT_iwaniec_centre_lower1122

/-!
A further split of the two HARD leaves `iwaniec_lemma9_circle16_1122` and
`iwaniec_lemma9_circle17_1122` of `SPLIT_iwaniec_display16_17_1122`, along the proof of Lemma 9
on page 102 of H. Iwaniec, On zeros of Dirichlet's L series, Invent. Math. 23, 1974, 97 to 104,
read on the page image of `papers/Iwaniec1974.pdf`.

The printed proof is one line: from Lemma 8, page 101, for the primitive character `χ*`
inducing `χ`,
`|L(s, χ)| < η⁻¹ ∏_{p ∣ d} (1 + p^(η-1)) (d^(100η) + exp (60 l^(1/4))) < M`.
It has three steps:
* Lemma 8 for `χ*`: `η |L(s, χ*)| < d^(100η) + exp (60 l^(1/4))`, the Vinogradov input;
* the Euler factors removed from `L(s, χ*)`: `|L(s, χ)| ≤ |L(s, χ*)| ∏_{p ∣ q} (1 + p^(η-1))`
  for `Re s > 1 - η`, proved here from Mathlib's `LFunction_changeLevel`;
* the numerical inequality `η⁻¹ ∏ (1 + p^(η-1)) (d^(100η) + exp (60 l^(1/4))) ≤ M`.

Lemma 10 of page 102, the leaf `iwaniec_lemma10_1122`, is not cut: the paper proves it only by
a citation, so it stays CITED-LEFT.

AI wrote the Lean code. Goldbach is open.
-/

namespace LeanLab.LPZ2007

open Finset Real

noncomputable section

/-- Sum of reciprocals over a finset of distinct positive integers is at most the harmonic number
of its cardinality. -/
private lemma lpz_sum_inv_le_harmonic (n : ℕ) (S : Finset ℕ) (hS : S.card = n)
    (h1 : ∀ x ∈ S, 1 ≤ x) :
    ∑ x ∈ S, (1 : ℝ) / (x : ℝ) ≤ ((harmonic n : ℚ) : ℝ) := by
  induction n using Nat.strong_induction_on generalizing S with
  | _ n ih =>
    rcases S.eq_empty_or_nonempty with rfl | hne
    · have hn : n = 0 := by simpa using hS.symm
      subst hn
      simp [harmonic_zero]
    · set m := S.max' hne with hm
      have hmem : m ∈ S := S.max'_mem hne
      have hle : ∀ x ∈ S, x ≤ m := fun x hx => S.le_max' x hx
      have hnpos : 1 ≤ n := by
        have hc := Finset.card_pos.mpr hne
        omega
      have hErase : (S.erase m).card = n - 1 := by
        have h1 : (S.erase m).card + 1 = n := by
          rw [Finset.card_erase_add_one hmem, hS]
        omega
      have h1' : ∀ x ∈ S.erase m, 1 ≤ x := fun x hx => h1 x (Finset.mem_of_mem_erase hx)
      have ih' := ih (n - 1) (by omega) (S.erase m) hErase h1'
      have hsubset : S ⊆ Finset.Icc 1 m := by
        intro x hx
        exact Finset.mem_Icc.mpr ⟨h1 x hx, hle x hx⟩
      have hmge : n ≤ m := by
        calc n = S.card := hS.symm
          _ ≤ (Finset.Icc 1 m).card := Finset.card_le_card hsubset
          _ = m := by simp
      have hstep : (1 : ℝ) / (m : ℝ) ≤ 1 / (n : ℝ) := by
        apply one_div_le_one_div_of_le (by exact_mod_cast hnpos)
        exact_mod_cast hmge
      have hsplit : ∑ x ∈ S, (1 : ℝ) / (x : ℝ)
          = (1 : ℝ) / (m : ℝ) + ∑ x ∈ S.erase m, (1 : ℝ) / (x : ℝ) := by
        rw [← Finset.sum_erase_add S (fun x => (1 : ℝ) / (x : ℝ)) hmem]; ring
      have hcast : ((harmonic n : ℚ) : ℝ)
          = ((harmonic (n - 1) : ℚ) : ℝ) + (1 : ℝ) / (n : ℝ) := by
        have hn' : n = (n - 1) + 1 := by omega
        rw [hn', harmonic_succ]
        push_cast
        ring
      rw [hsplit, hcast]
      linarith

/-- `∑ p^(η-1)` over a finset of naturals `≥ 1` is controlled by the harmonic bound on `∑ 1/p`. -/
private lemma lpz_sum_rpow_pred_le (S : Finset ℕ) (hS : ∀ x ∈ S, 1 ≤ x) (η : ℝ)
    (hη0 : 0 ≤ η) (hη1 : η < 1) :
    ∑ p ∈ S, (p : ℝ) ^ (η - 1) ≤
      (1 + Real.log (S.card : ℝ)) ^ (1 - η) * (S.card : ℝ) ^ η := by
  rcases S.eq_empty_or_nonempty with rfl | hne
  · simp only [Finset.sum_empty, Finset.card_empty, Nat.cast_zero]
    positivity
  · have hcard1 : 1 ≤ S.card := Finset.card_pos.mpr hne
    have hcardpos : (0 : ℝ) < (S.card : ℝ) := by exact_mod_cast hcard1
    have h1mη : (0 : ℝ) < 1 - η := by linarith
    have h1mη' : η - 1 = -(1 - η) := by ring
    have hterm : ∀ p ∈ S, (p : ℝ) ^ (η - 1) = (1 / (p : ℝ)) ^ (1 - η) := by
      intro p hp
      have hp0 : (0 : ℝ) < (p : ℝ) := by
        have := hS p hp
        exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one this
      rw [h1mη', Real.rpow_neg (le_of_lt hp0), one_div, Real.inv_rpow (le_of_lt hp0)]
    rw [Finset.sum_congr rfl hterm]
    have hH := Real.rpow_sum_le_const_mul_sum_rpow_of_nonneg (s := S)
      (f := fun p => (1 / (p : ℝ)) ^ (1 - η)) (p := 1 / (1 - η))
      (one_le_one_div h1mη (by linarith))
      (fun p _ => Real.rpow_nonneg (by positivity) _)
    have hsimp : ∑ p ∈ S, ((1 / (p : ℝ)) ^ (1 - η)) ^ (1 / (1 - η)) = ∑ p ∈ S, 1 / (p : ℝ) := by
      refine Finset.sum_congr rfl (fun p hp => ?_)
      rw [← Real.rpow_mul (by positivity)]
      have : (1 - η) * (1 / (1 - η)) = 1 := by field_simp
      rw [this, Real.rpow_one]
    rw [hsimp] at hH
    have hharm : ∑ p ∈ S, (1 : ℝ) / (p : ℝ) ≤ 1 + Real.log (S.card : ℝ) := by
      have h1 := lpz_sum_inv_le_harmonic S.card S rfl hS
      have h2 := harmonic_le_one_add_log S.card
      linarith
    have hbase : (0 : ℝ) ≤ 1 + Real.log (S.card : ℝ) := by
      have hc1 : (1 : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast hcard1
      have := Real.log_nonneg hc1
      linarith
    have hstep : (∑ p ∈ S, (1 / (p : ℝ)) ^ (1 - η)) ^ (1 / (1 - η)) ≤
        (S.card : ℝ) ^ (η / (1 - η)) * (1 + Real.log (S.card : ℝ)) := by
      have hcardpow : ((S.card : ℝ)) ^ (1 / (1 - η) - 1) = (S.card : ℝ) ^ (η / (1 - η)) := by
        congr 1
        field_simp
        ring
      calc (∑ p ∈ S, (1 / (p : ℝ)) ^ (1 - η)) ^ (1 / (1 - η))
          ≤ (S.card : ℝ) ^ (1 / (1 - η) - 1) * ∑ p ∈ S, 1 / (p : ℝ) := hH
        _ = (S.card : ℝ) ^ (η / (1 - η)) * ∑ p ∈ S, 1 / (p : ℝ) := by rw [hcardpow]
        _ ≤ (S.card : ℝ) ^ (η / (1 - η)) * (1 + Real.log (S.card : ℝ)) :=
            mul_le_mul_of_nonneg_left hharm (Real.rpow_nonneg (le_of_lt hcardpos) _)
    have hsum0 : (0 : ℝ) ≤ ∑ p ∈ S, (1 / (p : ℝ)) ^ (1 - η) :=
      Finset.sum_nonneg (fun p hp => Real.rpow_nonneg (by positivity) _)
    have hbase2 : (0 : ℝ) ≤ (∑ p ∈ S, (1 / (p : ℝ)) ^ (1 - η)) ^ (1 / (1 - η)) :=
      Real.rpow_nonneg hsum0 _
    have hraise := Real.rpow_le_rpow hbase2 hstep (le_of_lt h1mη)
    rw [← Real.rpow_mul hsum0, div_mul_cancel₀ 1 (ne_of_gt h1mη), Real.rpow_one] at hraise
    refine le_trans hraise (le_of_eq ?_)
    rw [Real.mul_rpow (Real.rpow_nonneg (le_of_lt hcardpos) _) hbase,
      ← Real.rpow_mul (le_of_lt hcardpos)]
    have hexp : η / (1 - η) * (1 - η) = η := by field_simp
    rw [hexp]
    ring

/-- Size facts for the parameters of Lemma 9: `l ≥ 2`, `0 < η`, `η < 1`. -/
private lemma lpz_params9_basic (q : ℕ) (hq : 3 ≤ q) (γ l η : ℝ)
    (hl : l = Real.log ((q : ℝ) * (|γ| + 3)))
    (hη : η = (Real.sqrt l * Real.log (2 * l) ^ (3 / 4 : ℝ))⁻¹) :
    2 ≤ l ∧ 0 < η ∧ η < 1 ∧ 1 ≤ Real.log (2 * l) ∧ 1 ≤ l ^ (1 / 4 : ℝ) ∧ 0 < l := by
  have hq' : (9 : ℝ) ≤ (q : ℝ) * (|γ| + 3) := by
    have := abs_nonneg γ
    have h3 : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
    nlinarith
  have hexp2 : Real.exp 2 < 9 := by
    have h1 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
    rw [h1]; nlinarith [Real.exp_one_lt_d9, Real.exp_pos 1]
  have hl2 : 2 ≤ l := by
    rw [hl, Real.le_log_iff_exp_le (by linarith)]
    linarith
  have hexp1 : Real.exp 1 < 4 := by linarith [Real.exp_one_lt_d9]
  have hlog4 : 1 < Real.log (2 * l) := by
    rw [Real.lt_log_iff_exp_lt (by linarith)]
    linarith
  have hlog1 : 1 ≤ Real.log (2 * l) := le_of_lt hlog4
  have hsqrt : Real.sqrt l = l ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow l
  have hlhalf : 1 ≤ l ^ (1 / 2 : ℝ) := Real.one_le_rpow (by linarith) (by norm_num)
  have hp34 : 1 < Real.log (2 * l) ^ (3 / 4 : ℝ) := Real.one_lt_rpow (by linarith) (by norm_num)
  have hA1 : 1 < Real.sqrt l * Real.log (2 * l) ^ (3 / 4 : ℝ) := by
    rw [hsqrt]
    nlinarith [hlhalf, hp34]
  have hApos : 0 < Real.sqrt l * Real.log (2 * l) ^ (3 / 4 : ℝ) := by linarith
  refine ⟨hl2, ?_, ?_, hlog1, Real.one_le_rpow (by linarith) (by norm_num), by linarith⟩
  · rw [hη]; positivity
  · rw [hη]
    exact inv_lt_one_iff₀.mpr (Or.inr hA1)

/-- The exponent of the modulus: the number of prime factors of `q` is at most `2 l`. -/
private lemma lpz_card_primeFactors_le (q : ℕ) (hq : 3 ≤ q) (γ l : ℝ)
    (hl : l = Real.log ((q : ℝ) * (|γ| + 3))) :
    (q.primeFactors.card : ℝ) * Real.log 2 ≤ l ∧ (q.primeFactors.card : ℝ) ≤ 2 * l := by
  have hq' : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have h2card : 2 ^ q.primeFactors.card ≤ ∏ p ∈ q.primeFactors, p := by
    have h := Finset.prod_le_prod (s := q.primeFactors) (f := fun _ => 2) (g := fun p => p)
      (fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le)
    simpa [Finset.prod_const] using h
  have hle : (∏ p ∈ q.primeFactors, p : ℕ) ≤ q :=
    Nat.le_of_dvd (by omega) (Nat.prod_primeFactors_dvd q)
  have hpos : (0 : ℝ) < (q : ℝ) * (|γ| + 3) := by
    have := abs_nonneg γ; nlinarith
  have hqle : (q : ℝ) ≤ (q : ℝ) * (|γ| + 3) := by
    have := abs_nonneg γ; nlinarith
  have hexp : (q : ℝ) * (|γ| + 3) = Real.exp l := by rw [hl, Real.exp_log hpos]
  have hmain : ((2 : ℝ) ^ q.primeFactors.card) ≤ Real.exp l := by
    have h1 : ((2 : ℝ) ^ q.primeFactors.card) = ((2 ^ q.primeFactors.card : ℕ) : ℝ) := by push_cast; ring
    rw [h1]
    have h2 : ((2 ^ q.primeFactors.card : ℕ) : ℝ) ≤ ((∏ p ∈ q.primeFactors, p : ℕ) : ℝ) := by
      exact_mod_cast h2card
    have h3 : ((∏ p ∈ q.primeFactors, p : ℕ) : ℝ) ≤ (q : ℝ) := by exact_mod_cast hle
    linarith
  have hlog : ((q.primeFactors.card : ℝ)) * Real.log 2 ≤ l := by
    have := Real.log_le_log (by positivity : (0:ℝ) < (2:ℝ) ^ q.primeFactors.card) hmain
    rwa [Real.log_pow, Real.log_exp] at this
  have hlog2half : (1 / 2 : ℝ) ≤ Real.log 2 := by nlinarith [Real.log_two_gt_d9]
  refine ⟨hlog, ?_⟩
  have : ((q.primeFactors.card : ℝ)) * (1 / 2) ≤ ((q.primeFactors.card : ℝ)) * Real.log 2 := by
    have hc : (0 : ℝ) ≤ (q.primeFactors.card : ℝ) := by
      exact_mod_cast Nat.zero_le q.primeFactors.card
    nlinarith
  linarith

/-- `log η⁻¹ ≤ 6 l^(1/4)`. -/
private lemma lpz_log_eta_inv_le (l η : ℝ) (hl2 : 2 ≤ l)
    (hη : η = (Real.sqrt l * Real.log (2 * l) ^ (3 / 4 : ℝ))⁻¹) :
    Real.log η⁻¹ ≤ 6 * l ^ (1 / 4 : ℝ) := by
  have hl0 : (0 : ℝ) < l := by linarith
  have hlog4 : 1 < Real.log (2 * l) := by
    rw [Real.lt_log_iff_exp_lt (by linarith)]
    linarith [Real.exp_one_lt_d9]
  have hlogpos : (0 : ℝ) < Real.log (2 * l) := by linarith
  have hηinv : η⁻¹ = Real.sqrt l * Real.log (2 * l) ^ (3 / 4 : ℝ) := by
    rw [hη, inv_inv]
  have hηinvpos : (0 : ℝ) < η⁻¹ := by rw [hηinv]; positivity
  have hkey : Real.log η⁻¹ = Real.log l / 2 + 3 / 4 * Real.log (Real.log (2 * l)) := by
    rw [hηinv, Real.log_mul (by positivity) (by positivity), Real.sqrt_eq_rpow,
      Real.log_rpow hl0, Real.log_rpow hlogpos]
    ring
  rw [hkey]
  have hL1 : (1 : ℝ) ≤ l ^ (1 / 4 : ℝ) := Real.one_le_rpow (by linarith) (by norm_num)
  have h1 : Real.log l / 2 ≤ 2 * l ^ (1 / 4 : ℝ) := by
    have h := Real.log_le_rpow_div (show (0 : ℝ) ≤ l by linarith) (show (0 : ℝ) < 1 / 4 by norm_num)
    have h' : l ^ (1 / 4 : ℝ) / (1 / 4) = 4 * l ^ (1 / 4 : ℝ) := by ring
    linarith
  have h2 : 3 / 4 * Real.log (Real.log (2 * l)) ≤ 4 * l ^ (1 / 4 : ℝ) := by
    have hb : Real.log (Real.log (2 * l)) ≤ 4 * (Real.log (2 * l)) ^ (1 / 4 : ℝ) := by
      have h := Real.log_le_rpow_div (show (0 : ℝ) ≤ Real.log (2 * l) by linarith)
        (show (0 : ℝ) < 1 / 4 by norm_num)
      linarith
    have h24 : (2 : ℝ) ^ (1 / 4 : ℝ) ≤ 1.2 := by
      have h1 : (2 : ℝ) ≤ (1.2 : ℝ) ^ 4 := by norm_num
      have h2 : ((1.2 : ℝ) ^ 4) ^ (1 / 4 : ℝ) = 1.2 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
        norm_num
      calc (2 : ℝ) ^ (1 / 4 : ℝ) ≤ ((1.2 : ℝ) ^ 4) ^ (1 / 4 : ℝ) :=
            Real.rpow_le_rpow (by norm_num) h1 (by norm_num)
        _ = 1.2 := h2
    have hlogle : Real.log (2 * l) ≤ 2 * l := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 * l by linarith)
      linarith
    have hsplit : (Real.log (2 * l)) ^ (1 / 4 : ℝ) ≤ 1.2 * l ^ (1 / 4 : ℝ) := by
      calc (Real.log (2 * l)) ^ (1 / 4 : ℝ) ≤ (2 * l) ^ (1 / 4 : ℝ) :=
            Real.rpow_le_rpow (by linarith) hlogle (by norm_num)
        _ = (2 : ℝ) ^ (1 / 4 : ℝ) * l ^ (1 / 4 : ℝ) := Real.mul_rpow (by norm_num) (by linarith)
        _ ≤ 1.2 * l ^ (1 / 4 : ℝ) := by
            exact mul_le_mul_of_nonneg_right h24 (Real.rpow_nonneg (by linarith) _)
    have hLpos : (0 : ℝ) ≤ l ^ (1 / 4 : ℝ) := Real.rpow_nonneg (by linarith) _
    nlinarith
  linarith

/-- `η log(2l) ≤ 1`. -/
private lemma lpz_eta_log_le (l η : ℝ) (hl2 : 2 ≤ l)
    (hη : η = (Real.sqrt l * Real.log (2 * l) ^ (3 / 4 : ℝ))⁻¹) :
    η * Real.log (2 * l) ≤ 1 := by
  have hl0 : (0 : ℝ) < l := by linarith
  have hY : (0 : ℝ) < Real.log (2 * l) := by
    have : 1 < Real.log (2 * l) := by
      rw [Real.lt_log_iff_exp_lt (by linarith)]
      linarith [Real.exp_one_lt_d9]
    linarith
  have hY1 : Real.log (2 * l)
      = Real.log (2 * l) ^ (1 / 4 : ℝ) * Real.log (2 * l) ^ (3 / 4 : ℝ) := by
    rw [← Real.rpow_add hY]; norm_num
  have hle : Real.log (2 * l) ≤ Real.sqrt l * Real.log (2 * l) ^ (3 / 4 : ℝ) := by
    have hq1 : Real.log (2 * l) ^ (1 / 4 : ℝ) ≤ (2 * l) ^ (1 / 4 : ℝ) := by
      apply Real.rpow_le_rpow (le_of_lt hY)
      · have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 * l by linarith); linarith
      · norm_num
    have hq2 : (2 * l) ^ (1 / 4 : ℝ) = (2 : ℝ) ^ (1 / 4 : ℝ) * l ^ (1 / 4 : ℝ) :=
      Real.mul_rpow (by norm_num) (by linarith)
    have h24 : (2 : ℝ) ^ (1 / 4 : ℝ) ≤ l ^ (1 / 4 : ℝ) :=
      Real.rpow_le_rpow (by norm_num) hl2 (by norm_num)
    have hl14 : (0 : ℝ) ≤ l ^ (1 / 4 : ℝ) := Real.rpow_nonneg (by linarith) _
    have hY34 : (0 : ℝ) ≤ Real.log (2 * l) ^ (3 / 4 : ℝ) := Real.rpow_nonneg (le_of_lt hY) _
    conv_lhs => rw [hY1]
    calc Real.log (2 * l) ^ (1 / 4 : ℝ) * Real.log (2 * l) ^ (3 / 4 : ℝ)
        ≤ (2 * l) ^ (1 / 4 : ℝ) * Real.log (2 * l) ^ (3 / 4 : ℝ) :=
          mul_le_mul_of_nonneg_right hq1 hY34
      _ = ((2 : ℝ) ^ (1 / 4 : ℝ) * l ^ (1 / 4 : ℝ)) * Real.log (2 * l) ^ (3 / 4 : ℝ) := by
          rw [hq2]
      _ ≤ (l ^ (1 / 4 : ℝ) * l ^ (1 / 4 : ℝ)) * Real.log (2 * l) ^ (3 / 4 : ℝ) := by
          apply mul_le_mul_of_nonneg_right _ hY34
          exact mul_le_mul_of_nonneg_right h24 hl14
      _ = l ^ (1 / 2 : ℝ) * Real.log (2 * l) ^ (3 / 4 : ℝ) := by
          rw [← Real.rpow_add hl0]; norm_num
      _ = Real.sqrt l * Real.log (2 * l) ^ (3 / 4 : ℝ) := by rw [Real.sqrt_eq_rpow]
  have hApos : 0 < Real.sqrt l * Real.log (2 * l) ^ (3 / 4 : ℝ) := by positivity
  rw [hη, inv_mul_eq_div, div_le_one hApos]
  exact hle

/-- `∑ p^(η-1)` over the primes dividing `q` is at most `6 + 6 log l`. -/
private lemma lpz_sum_rpow_bound (q : ℕ) (hq : 3 ≤ q) (γ l η : ℝ)
    (hl : l = Real.log ((q : ℝ) * (|γ| + 3)))
    (hη : η = (Real.sqrt l * Real.log (2 * l) ^ (3 / 4 : ℝ))⁻¹) :
    ∑ p ∈ q.primeFactors, (p : ℝ) ^ (η - 1) ≤ 6 + 6 * Real.log l := by
  obtain ⟨hl2, hη0, hη1, hlog1, hL1, hl0⟩ := lpz_params9_basic q hq γ l η hl hη
  obtain ⟨hωlog, hω2l⟩ := lpz_card_primeFactors_le q hq γ l hl
  have hq2 : 1 < q := by omega
  have hne : q.primeFactors.Nonempty := Nat.nonempty_primeFactors.mpr hq2
  have hcard1 : 1 ≤ q.primeFactors.card := Finset.card_pos.mpr hne
  have hcardpos : (0 : ℝ) < (q.primeFactors.card : ℝ) := by exact_mod_cast hcard1
  have hp1 : ∀ p ∈ q.primeFactors, 1 ≤ p :=
    fun p hp => (Nat.prime_of_mem_primeFactors hp).one_lt.le
  have hstep1 := lpz_sum_rpow_pred_le q.primeFactors hp1 η (le_of_lt hη0) hη1
  have hcard1' : (1 : ℝ) ≤ (q.primeFactors.card : ℝ) := by exact_mod_cast hcard1
  have hlogω0 : (0 : ℝ) ≤ Real.log (q.primeFactors.card : ℝ) := Real.log_nonneg hcard1'
  have hbase1 : (1 : ℝ) ≤ 1 + Real.log (q.primeFactors.card : ℝ) := by linarith
  have hbase2 : (1 + Real.log (q.primeFactors.card : ℝ)) ^ (1 - η)
      ≤ 1 + Real.log (q.primeFactors.card : ℝ) := by
    have h := Real.rpow_le_rpow_of_exponent_le hbase1 (show (1 : ℝ) - η ≤ 1 by linarith)
    rwa [Real.rpow_one] at h
  have hlogω_le : Real.log (q.primeFactors.card : ℝ) ≤ Real.log (2 * l) := by
    apply Real.log_le_log hcardpos
    linarith
  have hYpos : (0 : ℝ) < Real.log (2 * l) := by
    have : 1 < Real.log (2 * l) := by
      rw [Real.lt_log_iff_exp_lt (by linarith)]
      linarith [Real.exp_one_lt_d9]
    linarith
  have hηlog : η * Real.log (2 * l) ≤ 1 := lpz_eta_log_le l η hl2 hη
  have hωpow : (q.primeFactors.card : ℝ) ^ η ≤ Real.exp 1 := by
    rw [Real.rpow_def_of_pos hcardpos η]
    apply Real.exp_le_exp.mpr
    nlinarith
  have hexp1le : Real.exp 1 ≤ 2.72 := by linarith [Real.exp_one_lt_d9]
  have hlog2le : Real.log 2 ≤ 0.6932 := by linarith [Real.log_two_lt_d9]
  have hloglle : Real.log 2 ≤ Real.log l := Real.log_le_log (by norm_num) hl2
  calc ∑ p ∈ q.primeFactors, (p : ℝ) ^ (η - 1)
      ≤ (1 + Real.log (q.primeFactors.card : ℝ)) ^ (1 - η) * (q.primeFactors.card : ℝ) ^ η :=
        hstep1
    _ ≤ (1 + Real.log (q.primeFactors.card : ℝ)) * Real.exp 1 :=
        mul_le_mul hbase2 hωpow (Real.rpow_nonneg (le_of_lt hcardpos) _) (by linarith)
    _ ≤ (1 + Real.log (2 * l)) * Real.exp 1 := by
        apply mul_le_mul_of_nonneg_right _ (Real.exp_pos 1).le
        linarith
    _ = (1 + (Real.log 2 + Real.log l)) * Real.exp 1 := by
        rw [Real.log_mul (by norm_num) (by linarith)]
    _ ≤ 6 + 6 * Real.log l := by
        have hA : (1 + (Real.log 2 + Real.log l)) ≤ 1 + (0.6932 + Real.log l) := by linarith
        have hA0 : (0 : ℝ) ≤ 1 + (0.6932 + Real.log l) := by
          have hl' : (0 : ℝ) ≤ Real.log l := Real.log_nonneg (by linarith)
          linarith
        have hexp0 : (0 : ℝ) < Real.exp 1 := Real.exp_pos 1
        calc (1 + (Real.log 2 + Real.log l)) * Real.exp 1
            ≤ (1 + (0.6932 + Real.log l)) * 2.72 := mul_le_mul hA hexp1le hexp0.le hA0
          _ ≤ 6 + 6 * Real.log l := by
              nlinarith [Real.log_two_gt_d9, hloglle]

/-- Size facts for the Iwaniec parameters, same as `iwaniec_params1122` in the display file. -/
theorem iwaniec_params_for_circles_t11938 (q : ℕ) (hq : 3 ≤ q) (γ l η θ : ℝ)
    (hl : l = Real.log ((q : ℝ) * (|γ| + 3)))
    (hη : η = (Real.sqrt l * Real.log (2 * l) ^ (3 / 4 : ℝ))⁻¹)
    (hθ : θ = 1 / (4 * 10 ^ 4 * (Real.log ((∏ p ∈ q.primeFactors, p : ℕ) : ℝ) +
      (l * Real.log (2 * l)) ^ (3 / 4 : ℝ)))) :
    0 < θ ∧ θ ≤ 1 / 25 ∧ 0 < η ∧ 12 * θ < η := by
  have hq' : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have ht : 0 ≤ |γ| := abs_nonneg _
  have hbase : (9 : ℝ) ≤ (q : ℝ) * (|γ| + 3) := by nlinarith
  have he1 : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
  have he2 : Real.exp 2 < 9 := by
    have : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
    rw [this]; nlinarith [Real.exp_pos 1]
  have hl2 : 2 ≤ l := by
    rw [hl, Real.le_log_iff_exp_le (by linarith)]
    linarith
  have hL1 : 1 ≤ Real.log (2 * l) := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    linarith
  set L := Real.log (2 * l) with hL
  have hd : (1 : ℝ) ≤ ((∏ p ∈ q.primeFactors, p : ℕ) : ℝ) := by
    have : 0 < ∏ p ∈ q.primeFactors, p :=
      Finset.prod_pos (fun p hp => (Nat.prime_of_mem_primeFactors hp).pos)
    exact_mod_cast this
  have hlogd : 0 ≤ Real.log ((∏ p ∈ q.primeFactors, p : ℕ) : ℝ) := Real.log_nonneg hd
  set D := Real.log ((∏ p ∈ q.primeFactors, p : ℕ) : ℝ) with hD
  have hl0 : (0 : ℝ) ≤ l := by linarith
  have hL0 : (0 : ℝ) ≤ L := by linarith
  have hsplit : (l * L) ^ (3 / 4 : ℝ) = l ^ (3 / 4 : ℝ) * L ^ (3 / 4 : ℝ) :=
    Real.mul_rpow hl0 hL0
  have hlpow : l ^ (1 / 2 : ℝ) ≤ l ^ (3 / 4 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  have hsqrt : Real.sqrt l = l ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow l
  have hLpow : 1 ≤ L ^ (3 / 4 : ℝ) := Real.one_le_rpow hL1 (by norm_num)
  have hlhalf : 1 ≤ l ^ (1 / 2 : ℝ) := Real.one_le_rpow (by linarith) (by norm_num)
  have hl34 : 1 ≤ l ^ (3 / 4 : ℝ) := Real.one_le_rpow (by linarith) (by norm_num)
  have hP : 1 ≤ (l * L) ^ (3 / 4 : ℝ) := by
    rw [hsplit]; exact one_le_mul_of_one_le_of_one_le hl34 hLpow
  have hden : 1 ≤ D + (l * L) ^ (3 / 4 : ℝ) := by linarith
  have hθpos : 0 < θ := by rw [hθ]; positivity
  have hθle : θ ≤ 1 / 25 := by
    rw [hθ, div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  set E := l ^ (1 / 2 : ℝ) * L ^ (3 / 4 : ℝ) with hE
  have hEpos : 1 ≤ E := by rw [hE]; exact one_le_mul_of_one_le_of_one_le hlhalf hLpow
  have hηE : η = 1 / E := by rw [hη, hsqrt, hE]; exact (one_div _).symm
  have hηpos : 0 < η := by rw [hηE]; positivity
  have hEle : E ≤ (l * L) ^ (3 / 4 : ℝ) := by
    rw [hsplit, hE]
    exact mul_le_mul_of_nonneg_right hlpow (by linarith)
  refine ⟨hθpos, hθle, hηpos, ?_⟩
  rw [hθ, hηE, mul_one_div, div_lt_div_iff₀ (by positivity) (by linarith)]
  linarith

/-- LEAF: Iwaniec 1974 page 101, Lemma 8, as page 102 uses it for Lemma 9 and page 103 in the circle before display (16).
Class: HARD.
H. Iwaniec, On zeros of Dirichlet's L series, Invent. Math. 23, 1974, page 101, Lemma 8: for a
nonprincipal primitive `χ*` and `Re s > 1 - η`, `η |L(s, χ*)| < d^(100η) + exp (60 l^(1/4))`.
Stated for the primitive character inducing `χ`, in the circle `|s - s₀| < η`,
`s₀ = 1 + 5θ + iγ`, with `d`, `l`, `η` those of the modulus `q` at the height `γ`, as page 103
uses them; see the QUESTION in the notes. -/
theorem iwaniec_lemma8_circle16_1122 (q : ℕ) (hq : 3 ≤ q) (χ : DirichletCharacter ℂ q)
    (hχ : χ ≠ 1) (γ l η θ : ℝ)
    (hl : l = Real.log ((q : ℝ) * (|γ| + 3)))
    (hη : η = (Real.sqrt l * Real.log (2 * l) ^ (3 / 4 : ℝ))⁻¹)
    (hθ : θ = 1 / (4 * 10 ^ 4 * (Real.log ((∏ p ∈ q.primeFactors, p : ℕ) : ℝ) +
      (l * Real.log (2 * l)) ^ (3 / 4 : ℝ))))
    (s : ℂ) (hs : s ∈ Metric.ball (((1 + 5 * θ : ℝ) : ℂ) + (γ : ℂ) * Complex.I) η) :
    η * ‖Lfun481 χ.primitiveCharacter s‖ ≤
      ((∏ p ∈ q.primeFactors, p : ℕ) : ℝ) ^ (100 * η) + Real.exp (60 * l ^ (1 / 4 : ℝ)) := by
  sorry

/-- LEAF: Iwaniec 1974 page 101, Lemma 8, as page 103 uses it in the circle before display (17).
Class: HARD.
H. Iwaniec, On zeros of Dirichlet's L series, Invent. Math. 23, 1974, page 101, Lemma 8, for the
primitive character inducing a nonprincipal `ψ`, here `χ²`, in the circle `|s - s₁| < η/2`,
`s₁ = 1 + 5θ + 2iγ`, with `d`, `l`, `η` of the modulus `q` at the height `γ` and the factor `2`
that page 103 puts in `2M`; see the QUESTION in the notes. -/
theorem iwaniec_lemma8_circle17_1122 (q : ℕ) (hq : 3 ≤ q) (ψ : DirichletCharacter ℂ q)
    (hψ : ψ ≠ 1) (γ l η θ : ℝ)
    (hl : l = Real.log ((q : ℝ) * (|γ| + 3)))
    (hη : η = (Real.sqrt l * Real.log (2 * l) ^ (3 / 4 : ℝ))⁻¹)
    (hθ : θ = 1 / (4 * 10 ^ 4 * (Real.log ((∏ p ∈ q.primeFactors, p : ℕ) : ℝ) +
      (l * Real.log (2 * l)) ^ (3 / 4 : ℝ))))
    (s : ℂ) (hs : s ∈ Metric.ball (((1 + 5 * θ : ℝ) : ℂ) + ((2 * γ : ℝ) : ℂ) * Complex.I) (η / 2)) :
    η * ‖Lfun481 ψ.primitiveCharacter s‖ ≤
      2 * (((∏ p ∈ q.primeFactors, p : ℕ) : ℝ) ^ (100 * η) +
        Real.exp (60 * l ^ (1 / 4 : ℝ))) := by
  sorry

/-- LEAF: Iwaniec 1974 page 102, the closing inequality of the proof of Lemma 9.
Class: MEDIUM.
H. Iwaniec, On zeros of Dirichlet's L series, Invent. Math. 23, 1974, page 102, proof of
Lemma 9: `η⁻¹ ∏_{p ∣ d} (1 + p^(η-1)) (d^(100η) + exp (60 l^(1/4))) < M` with
`M = (d^η exp l^(1/4))^100`. A floating point check over all `q < 3000`, the primorials up to
the product of the first 299 primes and powers of two, at heights up to `10^100`, gives a margin
of at least `66` in the logarithm. -/
theorem iwaniec_lemma9_numeric1122 (q : ℕ) (hq : 3 ≤ q) (γ l η M : ℝ)
    (hl : l = Real.log ((q : ℝ) * (|γ| + 3)))
    (hη : η = (Real.sqrt l * Real.log (2 * l) ^ (3 / 4 : ℝ))⁻¹)
    (hM : M = (((∏ p ∈ q.primeFactors, p : ℕ) : ℝ) ^ η * Real.exp (l ^ (1 / 4 : ℝ))) ^ 100) :
    η⁻¹ * (∏ p ∈ q.primeFactors, (1 + (p : ℝ) ^ (η - 1))) *
      (((∏ p ∈ q.primeFactors, p : ℕ) : ℝ) ^ (100 * η) + Real.exp (60 * l ^ (1 / 4 : ℝ))) ≤
      M := by
  obtain ⟨hl2, hη0, hη1, hlog1, hL1, hl0⟩ := lpz_params9_basic q hq γ l η hl hη
  set D : ℝ := ((∏ p ∈ q.primeFactors, p : ℕ) : ℝ) with hD
  set L : ℝ := l ^ (1 / 4 : ℝ) with hL
  set P : ℝ := ∏ p ∈ q.primeFactors, (1 + (p : ℝ) ^ (η - 1)) with hP
  have hq2 : 1 < q := by omega
  have hne : q.primeFactors.Nonempty := Nat.nonempty_primeFactors.mpr hq2
  have hD1 : 1 ≤ D := by
    rw [hD]
    have hpos : 0 < ∏ p ∈ q.primeFactors, p :=
      Finset.prod_pos (fun p hp => (Nat.prime_of_mem_primeFactors hp).pos)
    exact_mod_cast hpos
  have hDpos : 0 < D := by linarith
  have hPpos : 0 < P := by
    rw [hP]; exact Finset.prod_pos (fun p hp => by positivity)
  have hηinvpos : 0 < η⁻¹ := by positivity
  have hLpos : 0 < L := by rw [hL]; exact Real.rpow_pos_of_pos hl0 _
  -- the logarithm of `P`
  have hlogP : Real.log P ≤ 6 + 6 * Real.log l := by
    have h1 : Real.log P = ∑ p ∈ q.primeFactors, Real.log (1 + (p : ℝ) ^ (η - 1)) := by
      rw [hP, Real.log_prod]
      intro p hp
      positivity
    have h2 : ∀ p ∈ q.primeFactors, Real.log (1 + (p : ℝ) ^ (η - 1)) ≤ (p : ℝ) ^ (η - 1) := by
      intro p hp
      have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1 + (p : ℝ) ^ (η - 1) by positivity)
      linarith
    have h3 : ∑ p ∈ q.primeFactors, (p : ℝ) ^ (η - 1) ≤ 6 + 6 * Real.log l :=
      lpz_sum_rpow_bound q hq γ l η hl hη
    calc Real.log P = ∑ p ∈ q.primeFactors, Real.log (1 + (p : ℝ) ^ (η - 1)) := h1
      _ ≤ ∑ p ∈ q.primeFactors, (p : ℝ) ^ (η - 1) := Finset.sum_le_sum h2
      _ ≤ 6 + 6 * Real.log l := h3
  have hlogη : Real.log η⁻¹ ≤ 6 * L := by
    rw [hL]; exact lpz_log_eta_inv_le l η hl2 hη
  have hlog2 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
  have hlogl : Real.log l ≤ 4 * L := by
    rw [hL]
    have h := Real.log_le_rpow_div (le_of_lt hl0) (show (0 : ℝ) < 1 / 4 by norm_num)
    have h' : l ^ (1 / 4 : ℝ) / (1 / 4) = 4 * l ^ (1 / 4 : ℝ) := by ring
    linarith
  have hmain : 2 * η⁻¹ * P ≤ Real.exp (40 * L) := by
    have hpos : (0 : ℝ) < 2 * η⁻¹ * P := by positivity
    refine (Real.log_le_iff_le_exp hpos).mp ?_
    rw [Real.log_mul (by positivity) (ne_of_gt hPpos),
      Real.log_mul (by norm_num) (ne_of_gt hηinvpos)]
    nlinarith
  -- `X + E ≤ X * (2 * E)` and the final product
  have hE1 : 1 ≤ Real.exp (60 * L) := Real.one_le_exp (by positivity)
  have hX1 : 1 ≤ D ^ (100 * η) := Real.one_le_rpow hD1 (by positivity)
  have hsum : D ^ (100 * η) + Real.exp (60 * L)
      ≤ D ^ (100 * η) * (2 * Real.exp (60 * L)) := by
    have hEpos : (0 : ℝ) < Real.exp (60 * L) := Real.exp_pos _
    have h1 : Real.exp (60 * L) ≤ D ^ (100 * η) * Real.exp (60 * L) := by
      nlinarith
    nlinarith
  have hEnd : D ^ (100 * η) * Real.exp (100 * L) = M := by
    rw [hM, mul_pow]
    have hstep1 : (D ^ η) ^ 100 = D ^ (100 * η) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hDpos)]
      congr 1
      push_cast
      ring
    have hstep2 : (Real.exp L) ^ 100 = Real.exp (100 * L) := by
      rw [← Real.exp_nat_mul]
      congr 1
    rw [hstep1, hstep2]
  calc η⁻¹ * P * (D ^ (100 * η) + Real.exp (60 * L))
      ≤ η⁻¹ * P * (D ^ (100 * η) * (2 * Real.exp (60 * L))) :=
        mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = (2 * η⁻¹ * P) * D ^ (100 * η) * Real.exp (60 * L) := by ring
    _ ≤ Real.exp (40 * L) * D ^ (100 * η) * Real.exp (60 * L) := by
        have h2 : (2 * η⁻¹ * P) * D ^ (100 * η) ≤ Real.exp (40 * L) * D ^ (100 * η) :=
          mul_le_mul_of_nonneg_right hmain (by positivity)
        exact mul_le_mul_of_nonneg_right h2 (by positivity)
    _ = D ^ (100 * η) * Real.exp (100 * L) := by
        have hexp : Real.exp (40 * L) * Real.exp (60 * L) = Real.exp (100 * L) := by
          rw [← Real.exp_add]; ring_nf
        rw [← hexp]; ring
    _ = M := hEnd


/-- Iwaniec 1974 page 102, proof of Lemma 9, the Euler factors: for `Re s > 1 - η`,
`|L(s, χ)| ≤ |L(s, χ*)| ∏_{p ∣ q} (1 + p^(η-1))`, from Mathlib's `LFunction_changeLevel`. -/
theorem iwaniec_euler_factors1122 {q : ℕ} (hq : q ≠ 0) (χ : DirichletCharacter ℂ q)
    (hχ : χ ≠ 1) (η : ℝ) (s : ℂ) (hs : 1 - η < s.re) :
    ‖Lfun481 χ s‖ ≤ ‖Lfun481 χ.primitiveCharacter s‖ *
      ∏ p ∈ q.primeFactors, (1 + (p : ℝ) ^ (η - 1)) := by
  haveI : NeZero q := ⟨hq⟩
  have hc : χ.conductor ≠ 0 := χ.conductor_ne_zero
  haveI : NeZero χ.conductor := ⟨hc⟩
  have hprim1 : χ.primitiveCharacter ≠ 1 := by
    intro h
    apply hχ
    rw [← χ.changeLevel_primitiveCharacter, h]
    exact map_one _
  have hL : Lfun481 χ s = DirichletCharacter.LFunction χ s := by
    simp only [Lfun481, dif_neg hq]
  have hL' : Lfun481 χ.primitiveCharacter s =
      DirichletCharacter.LFunction χ.primitiveCharacter s := by
    simp only [Lfun481, dif_neg hc]
  rw [hL, hL']
  conv_lhs => rw [← χ.changeLevel_primitiveCharacter]
  rw [DirichletCharacter.LFunction_changeLevel _ _ (Or.inl hprim1), norm_mul, norm_prod]
  refine mul_le_mul_of_nonneg_left
    (Finset.prod_le_prod₀ (fun p _ => norm_nonneg _) (fun p hp => ?_)) (norm_nonneg _)
  have hp1 : 1 ≤ p := (Nat.prime_of_mem_primeFactors hp).one_lt.le
  have hp0 : 0 < p := hp1
  calc ‖1 - χ.primitiveCharacter (p : ZMod χ.conductor) * (p : ℂ) ^ (-s)‖
      ≤ ‖(1 : ℂ)‖ + ‖χ.primitiveCharacter (p : ZMod χ.conductor) * (p : ℂ) ^ (-s)‖ :=
        norm_sub_le _ _
    _ ≤ 1 + (p : ℝ) ^ (η - 1) := by
        rw [norm_one, norm_mul, Complex.norm_natCast_cpow_of_pos hp0]
        have h1 := DirichletCharacter.norm_le_one χ.primitiveCharacter (p : ZMod χ.conductor)
        have h2 : (p : ℝ) ^ (-s).re ≤ (p : ℝ) ^ (η - 1) := by
          apply Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hp1)
          rw [Complex.neg_re]; linarith
        have h3 : 0 ≤ (p : ℝ) ^ (-s).re := Real.rpow_nonneg (by positivity) _
        nlinarith

/-- The leaf `iwaniec_lemma9_circle16_1122` of `SPLIT_iwaniec_display16_17_1122`, exact
statement, from Lemma 8 in the circle, the Euler factors and the numerical inequality. -/
theorem iwaniec_lemma9_circle16_1122_split (q : ℕ) (hq : 3 ≤ q) (χ : DirichletCharacter ℂ q)
    (hχ : χ ≠ 1) (γ l η M θ : ℝ)
    (hl : l = Real.log ((q : ℝ) * (|γ| + 3)))
    (hη : η = (Real.sqrt l * Real.log (2 * l) ^ (3 / 4 : ℝ))⁻¹)
    (hM : M = (((∏ p ∈ q.primeFactors, p : ℕ) : ℝ) ^ η * Real.exp (l ^ (1 / 4 : ℝ))) ^ 100)
    (hθ : θ = 1 / (4 * 10 ^ 4 * (Real.log ((∏ p ∈ q.primeFactors, p : ℕ) : ℝ) +
      (l * Real.log (2 * l)) ^ (3 / 4 : ℝ))))
    (s : ℂ) (hs : s ∈ Metric.ball (((1 + 5 * θ : ℝ) : ℂ) + (γ : ℂ) * Complex.I) η) :
    ‖Lfun481 χ s‖ ≤ M := by
  obtain ⟨hθpos, _, hηpos, _⟩ := iwaniec_params_for_circles_t11938 q hq γ l η θ hl hη hθ
  have hq0 : q ≠ 0 := by omega
  have hre : 1 - η < s.re := by
    have h1 := Complex.re_le_norm ((((1 + 5 * θ : ℝ) : ℂ) + (γ : ℂ) * Complex.I) - s)
    have h0 : ((((1 + 5 * θ : ℝ) : ℂ) + (γ : ℂ) * Complex.I) - s).re = 1 + 5 * θ - s.re := by
      simp
    rw [Metric.mem_ball, dist_comm, dist_eq_norm] at hs
    linarith
  have hE := iwaniec_euler_factors1122 hq0 χ hχ η s hre
  have h8 := iwaniec_lemma8_circle16_1122 q hq χ hχ γ l η θ hl hη hθ s hs
  have hN := iwaniec_lemma9_numeric1122 q hq γ l η M hl hη hM
  set P := ∏ p ∈ q.primeFactors, (1 + (p : ℝ) ^ (η - 1)) with hP
  set A := ((∏ p ∈ q.primeFactors, p : ℕ) : ℝ) ^ (100 * η) + Real.exp (60 * l ^ (1 / 4 : ℝ))
  have hPnn : 0 ≤ P := Finset.prod_nonneg (fun p _ => by positivity)
  have hLs : ‖Lfun481 χ.primitiveCharacter s‖ ≤ η⁻¹ * A := by
    rw [le_inv_mul_iff₀ hηpos]; exact h8
  calc ‖Lfun481 χ s‖ ≤ ‖Lfun481 χ.primitiveCharacter s‖ * P := hE
    _ ≤ η⁻¹ * A * P := mul_le_mul_of_nonneg_right hLs hPnn
    _ = η⁻¹ * P * A := by ring
    _ ≤ M := hN

/-- The leaf `iwaniec_lemma9_circle17_1122` of `SPLIT_iwaniec_display16_17_1122`, exact
statement, from Lemma 8 in the circle, the Euler factors and the numerical inequality. -/
theorem iwaniec_lemma9_circle17_1122_split (q : ℕ) (hq : 3 ≤ q) (ψ : DirichletCharacter ℂ q)
    (hψ : ψ ≠ 1) (γ l η M θ : ℝ)
    (hl : l = Real.log ((q : ℝ) * (|γ| + 3)))
    (hη : η = (Real.sqrt l * Real.log (2 * l) ^ (3 / 4 : ℝ))⁻¹)
    (hM : M = (((∏ p ∈ q.primeFactors, p : ℕ) : ℝ) ^ η * Real.exp (l ^ (1 / 4 : ℝ))) ^ 100)
    (hθ : θ = 1 / (4 * 10 ^ 4 * (Real.log ((∏ p ∈ q.primeFactors, p : ℕ) : ℝ) +
      (l * Real.log (2 * l)) ^ (3 / 4 : ℝ))))
    (s : ℂ) (hs : s ∈ Metric.ball (((1 + 5 * θ : ℝ) : ℂ) + ((2 * γ : ℝ) : ℂ) * Complex.I) (η / 2)) :
    ‖Lfun481 ψ s‖ ≤ 2 * M := by
  obtain ⟨hθpos, _, hηpos, _⟩ := iwaniec_params_for_circles_t11938 q hq γ l η θ hl hη hθ
  have hq0 : q ≠ 0 := by omega
  have hre : 1 - η < s.re := by
    have h1 := Complex.re_le_norm ((((1 + 5 * θ : ℝ) : ℂ) + ((2 * γ : ℝ) : ℂ) * Complex.I) - s)
    have h0 : ((((1 + 5 * θ : ℝ) : ℂ) + ((2 * γ : ℝ) : ℂ) * Complex.I) - s).re = 1 + 5 * θ - s.re := by
      simp
    rw [Metric.mem_ball, dist_comm, dist_eq_norm] at hs
    linarith
  have hE := iwaniec_euler_factors1122 hq0 ψ hψ η s hre
  have h8 := iwaniec_lemma8_circle17_1122 q hq ψ hψ γ l η θ hl hη hθ s hs
  have hN := iwaniec_lemma9_numeric1122 q hq γ l η M hl hη hM
  set P := ∏ p ∈ q.primeFactors, (1 + (p : ℝ) ^ (η - 1)) with hP
  set A := ((∏ p ∈ q.primeFactors, p : ℕ) : ℝ) ^ (100 * η) + Real.exp (60 * l ^ (1 / 4 : ℝ))
  have hPnn : 0 ≤ P := Finset.prod_nonneg (fun p _ => by positivity)
  have hLs : ‖Lfun481 ψ.primitiveCharacter s‖ ≤ η⁻¹ * (2 * A) := by
    rw [le_inv_mul_iff₀ hηpos]; exact h8
  calc ‖Lfun481 ψ s‖ ≤ ‖Lfun481 ψ.primitiveCharacter s‖ * P := hE
    _ ≤ η⁻¹ * (2 * A) * P := mul_le_mul_of_nonneg_right hLs hPnn
    _ = 2 * (η⁻¹ * P * A) := by ring
    _ ≤ 2 * M := by linarith

end

end LeanLab.LPZ2007
