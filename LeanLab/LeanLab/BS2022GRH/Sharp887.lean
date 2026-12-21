/- AI wrote this Lean code. Bordignon and Starichkova, journal pp. 1221 to 1222.
   Fixed-level product bound from Lemma 7. Goldbach is open. -/
import LeanLab.BS2022GRH.DecompC169c

namespace LeanLab.BS2022GRH.Sharp887

open Finset Real

/-- The coefficient in journal display 6 at the cutoff 400 exceeds the proposed coefficient. -/
theorem journal_coefficient_above_target : (1 / 39500 : ℝ) < ChenThresholdGRH.epsJ 400 := by
  let a : {p : ℕ // p.Prime ∧ (400 : ℝ) ≤ (p : ℝ)} :=
    ⟨401, by norm_num, by norm_num⟩
  let b : {p : ℕ // p.Prime ∧ (400 : ℝ) ≤ (p : ℝ)} :=
    ⟨409, by norm_num, by norm_num⟩
  let c : {p : ℕ // p.Prime ∧ (400 : ℝ) ≤ (p : ℝ)} :=
    ⟨419, by norm_num, by norm_num⟩
  have hab : a ≠ b := by decide
  have hac : a ≠ c := by decide
  have hbc : b ≠ c := by decide
  have hs := (Decomp138.square_tail_summable 400).sum_le_tsum {a, b, c}
    (fun _ _ => by positivity)
  have hs' : (1 : ℝ) / 401 ^ 2 + 1 / 409 ^ 2 + 1 / 419 ^ 2 ≤
      Decomp138.squareTail 400 := by
    classical
    simpa [Decomp138.squareTail, a, b, c, hab, hac, hbc, add_assoc] using hs
  have hm := mul_le_mul_of_nonneg_left hs'
    (by norm_num : (0 : ℝ) ≤ 400 / (400 - 2) + 0.501)
  have he := Real.add_one_le_exp
    (1.131e-7 + ((400 : ℝ) / (400 - 2) + 0.501) * Decomp138.squareTail 400)
  change (1 / 39500 : ℝ) <
    exp (1.131e-7 + (400 / (400 - 2) + 0.501) * Decomp138.squareTail 400) - 1
  linarith

/-- In the square tail of journal display 6, odd primes use half of the integer telescope. -/
theorem square_tail_le_odd (u : ℝ) (hu : 400 ≤ u) :
    Decomp138.squareTail u ≤ 1 / (2 * (u - 1)) := by
  classical
  unfold Decomp138.squareTail
  apply Real.tsum_le_of_sum_le (fun _ => by positivity)
  intro s
  let f : {p : ℕ // p.Prime ∧ u ≤ (p : ℝ)} → ℕ := fun p => (p.1 + 1) / 2
  let m := ⌈(u + 1) / 2⌉₊
  let n := m + s.sup f + 1
  have hf (p : {p : ℕ // p.Prime ∧ u ≤ (p : ℝ)}) : p.1 + 1 = 2 * f p := by
    have hp400 : 400 ≤ p.1 := by exact_mod_cast hu.trans p.2.2
    have odd := p.2.1.eq_two_or_odd.resolve_left (by omega)
    dsimp [f]
    omega
  have hfR (p : {p : ℕ // p.Prime ∧ u ≤ (p : ℝ)}) :
      (p.1 : ℝ) + 1 = 2 * (f p : ℝ) := by exact_mod_cast hf p
  have hi : Function.Injective f := by
    intro a b hab
    apply Subtype.ext
    have ha := hf a
    have hb := hf b
    omega
  have hmR : (u + 1) / 2 ≤ (m : ℝ) := Nat.le_ceil _
  have hm : 2 ≤ m := by
    have : (2 : ℝ) ≤ (m : ℝ) := by linarith
    exact_mod_cast this
  have hmn : m ≤ n := by dsimp [n]; omega
  have hsub : s.image f ⊆ Ico m n := by
    intro q hq
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hq
    refine mem_Ico.mpr ⟨Nat.ceil_le.mpr ?_, ?_⟩
    · linarith [hfR p, p.2.2]
    · have h := Finset.le_sup (f := f) hp
      dsimp [n]
      omega
  have hterm (p : {p : ℕ // p.Prime ∧ u ≤ (p : ℝ)}) :
      (1 : ℝ) / (p.1 : ℝ) ^ 2 ≤ (1 / 4) * (1 / (((f p : ℕ) : ℝ) - 1) / (f p : ℝ)) := by
    have hp := p.2.2
    have hfr := hfR p
    have hpositive : 0 < ((f p : ℕ) : ℝ) - 1 := by linarith
    have hfpos : (0 : ℝ) < f p := by linarith
    have hden : 0 < 4 * (((f p : ℕ) : ℝ) - 1) * (f p : ℝ) :=
      mul_pos (mul_pos (by norm_num) hpositive) hfpos
    rw [show (1 / 4 : ℝ) * (1 / (((f p : ℕ) : ℝ) - 1) / (f p : ℝ)) =
      1 / (4 * (((f p : ℕ) : ℝ) - 1) * (f p : ℝ)) by
        field_simp [hpositive.ne', hfpos.ne']]
    apply one_div_le_one_div_of_le hden
    nlinarith [congrArg (fun t : ℝ => t ^ 2) hfr]
  calc
    _ ≤ ∑ p ∈ s, (1 / 4 : ℝ) * (1 / ((f p : ℝ) - 1) / (f p : ℝ)) :=
      sum_le_sum fun p _ => hterm p
    _ = (1 / 4 : ℝ) * ∑ q ∈ s.image f, 1 / (((q : ℝ) - 1) * q) := by
      rw [mul_sum, sum_image hi.injOn]
      simp only [div_div]
    _ ≤ (1 / 4 : ℝ) * ∑ q ∈ Ico m n, 1 / (((q : ℝ) - 1) * q) := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      apply sum_le_sum_of_subset_of_nonneg hsub
      intro q hq _
      have hq' : (2 : ℝ) ≤ q := by exact_mod_cast hm.trans (mem_Ico.mp hq).1
      exact one_div_nonneg.mpr (mul_nonneg (by linarith) (by positivity))
    _ = (1 / 4 : ℝ) * (1 / ((m : ℝ) - 1) - 1 / ((n : ℝ) - 1)) := by
      rw [LeanLab.BS2022GRH.tele2 m hm n hmn]
    _ ≤ (1 / 4 : ℝ) * (1 / ((m : ℝ) - 1)) := by
      have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hm.trans hmn
      have hnonneg : 0 ≤ (1 : ℝ) / ((n : ℝ) - 1) := one_div_nonneg.mpr (by linarith)
      linarith
    _ ≤ _ := by
      have hm0 : (m : ℝ) - 1 ≠ 0 := by linarith
      rw [show (1 / 4 : ℝ) * (1 / ((m : ℝ) - 1)) =
        1 / (4 * ((m : ℝ) - 1)) by field_simp [hm0]]
      exact one_div_le_one_div_of_le (by linarith) (by linarith)

/-- The cutoff products have the same finite prime set. -/
theorem prime_strip_eq_band (u z : ℝ) :
    (Ico ⌈u⌉₊ ⌈z⌉₊).filter Nat.Prime = Decomp138.band u z := by
  ext p
  simp only [Decomp138.band, mem_filter, mem_Ico, mem_range, Nat.lt_ceil, Nat.ceil_le]
  tauto

/-- The two factors from journal displays 7 and 10 give an odd-prime correction term. -/
theorem prod2_le_exp_of_reciprocal (u z : ℝ) (hu : 400 ≤ u) :
    (∏ p ∈ (Ico ⌈u⌉₊ ⌈z⌉₊).filter Nat.Prime, (1 - 1 / ((p : ℝ) - 1))⁻¹) ≤ exp ((∑ p ∈ Decomp138.band u z, (1 : ℝ) / p) + 0.76 / (u - 1)) := by
  rw [prime_strip_eq_band, Decomp138.product_split z u hu]
  have hnonneg : 0 ≤ ∏ p ∈ Decomp138.band u z, (1 - 1 / (p : ℝ))⁻¹ := by
    apply prod_nonneg
    intro p hp
    have hpu : u ≤ (p : ℝ) := (mem_filter.mp hp).2.2.1
    have hp0 : 0 < (p : ℝ) := by linarith
    have hp1 : (1 : ℝ) / p < 1 := (div_lt_one hp0).2 (by linarith)
    positivity
  have ht0 : 0 ≤ Decomp138.squareTail u := tsum_nonneg fun _ => by positivity
  have hcoeff : u / (u - 2) + 0.501 ≤ 1.52 := by
    rw [show u / (u - 2) + (0.501 : ℝ) ≤ 1.52 ↔
      u / (u - 2) ≤ 1.019 by constructor <;> intro h <;> linarith,
      div_le_iff₀ (by linarith : 0 < u - 2)]
    linarith
  calc
    _ ≤ exp (u / (u - 2) * Decomp138.squareTail u) *
        exp ((∑ p ∈ Decomp138.band u z, (1 : ℝ) / p) +
          0.501 * ∑ p ∈ Decomp138.band u z, (1 : ℝ) / (p : ℝ) ^ 2) :=
      mul_le_mul (Decomp138.correction_product_le z u u hu le_rfl)
        (Decomp138.inverse_product_le z u hu) hnonneg (by positivity)
    _ ≤ _ := by
      rw [← exp_add]
      apply exp_le_exp.mpr
      have hsum := mul_le_mul_of_nonneg_left (Decomp138.square_sum_le_tail z u u le_rfl)
        (by norm_num : (0 : ℝ) ≤ 0.501)
      have htail := mul_le_mul hcoeff (square_tail_le_odd u hu) ht0 (by norm_num)
      rw [show (1.52 : ℝ) * (1 / (2 * (u - 1))) = 0.76 / (u - 1) by
        field_simp; norm_num] at htail
      linarith [mul_add (Decomp138.squareTail u) (u / (u - 2)) 0.501,
        add_mul (u / (u - 2)) 0.501 (Decomp138.squareTail u)]

/-- The sharp fixed-level product follows once the reciprocal sum pays the odd-prime correction. -/
theorem prod2_le_sharp (u z : ℝ) (hu : 400 ≤ u) (huz : u < z)
    (hrec : (∑ p ∈ Decomp138.band u z, (1 : ℝ) / p) + 0.76 / (u - 1) ≤
      log (log z) - log (log u) + 1 / 39501) :
    (∏ p ∈ (Ico ⌈u⌉₊ ⌈z⌉₊).filter Nat.Prime, (1 - 1 / ((p : ℝ) - 1))⁻¹) ≤ (1 + 1 / 39500) * (log z / log u) := by
  have hlu : 0 < log u := log_pos (by linarith)
  have hlz : 0 < log z := log_pos (by linarith)
  have hexp : exp (1 / 39501 : ℝ) ≤ 1 + 1 / 39500 := by
    calc
      _ ≤ (1 - (1 / 39501 : ℝ))⁻¹ := LeanLab.BS2022GRH.exp_le_inv (by norm_num)
      _ = _ := by norm_num
  calc
    _ ≤ exp (log (log z) - log (log u) + 1 / 39501) :=
      (prod2_le_exp_of_reciprocal u z hu).trans (exp_le_exp.mpr hrec)
    _ = exp (1 / 39501 : ℝ) * (log z / log u) := by
      rw [add_comm, exp_add, exp_sub, exp_log hlz, exp_log hlu]
    _ ≤ _ := mul_le_mul_of_nonneg_right hexp (div_nonneg hlz.le hlu.le)

/-- On the tail starting at 31000, the sharp product follows from journal Lemma 6. -/
theorem sharp_tail_of_lemma6 (M : ℝ) (h6 : Lemma6Input138.Lemma6J M)
    (z u : ℝ) (hz : exp 2753 < z) (hu : 31000 ≤ u) (huz : u < z) :
    (∏ p ∈ (Ico ⌈u⌉₊ ⌈z⌉₊).filter Nat.Prime, (1 - 1 / ((p : ℝ) - 1))⁻¹) ≤
      (1 + 1 / 39500) * (log z / log u) := by
  apply prod2_le_sharp u z (by linarith) huz
  have hrec := Mertens138.reciprocal_sum_lt_of_mertens z u M hz (by linarith) huz
    (Lemma6Input138.upper_strict_below M h6 z hz)
    (Lemma6Input138.lower_uniform M h6 u (by linarith))
  have hc : (0.76 : ℝ) / (u - 1) ≤ 0.76 / 30999 := by
    gcongr
    linarith
  linarith

/-- The coarse unconditional Mertens estimate gives the sharp coefficient on a farther tail. -/
theorem sharp_far_tail (u z : ℝ) (hu : exp 1100000 ≤ u) (huz : u < z) :
    (∏ p ∈ (Ico ⌈u⌉₊ ⌈z⌉₊).filter Nat.Prime, (1 - 1 / ((p : ℝ) - 1))⁻¹) ≤
      (1 + 1 / 39500) * (log z / log u) := by
  have hu' : (1100001 : ℝ) ≤ u := by linarith [add_one_le_exp (1100000 : ℝ)]
  have hlu : (1100000 : ℝ) ≤ log u := by
    rw [← log_exp 1100000]
    exact log_le_log (exp_pos _) hu
  have hlz : (1100000 : ℝ) ≤ log z :=
    hlu.trans (log_le_log (by linarith) huz.le)
  have hupper := (abs_le.mp (DecompC169c.reciprocal_strict_error_le_thirteen z (by linarith))).2
  have hlower := (abs_le.mp (DecompC169c.reciprocal_strict_error_le_thirteen u (by linarith))).1
  have h1 : (13 : ℝ) / log u ≤ 13 / 1100000 :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) hlu
  have h2 : (13 : ℝ) / log z ≤ 13 / 1100000 :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) hlz
  have h3 : (0.76 : ℝ) / (u - 1) ≤ 0.76 / 1100000 :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
  apply prod2_le_sharp u z (by linarith) huz
  rw [Mertens138.sum_band_eq_sub u z huz.le]
  linarith

end LeanLab.BS2022GRH.Sharp887

#print axioms LeanLab.BS2022GRH.Sharp887.journal_coefficient_above_target
#print axioms LeanLab.BS2022GRH.Sharp887.square_tail_le_odd
#print axioms LeanLab.BS2022GRH.Sharp887.prime_strip_eq_band
#print axioms LeanLab.BS2022GRH.Sharp887.prod2_le_exp_of_reciprocal
#print axioms LeanLab.BS2022GRH.Sharp887.prod2_le_sharp
#print axioms LeanLab.BS2022GRH.Sharp887.sharp_tail_of_lemma6
#print axioms LeanLab.BS2022GRH.Sharp887.sharp_far_tail
