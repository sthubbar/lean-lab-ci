import LeanLab.AlmostPrimeSums.TogashiUchiyamaBrunUpper10875

/-!
AI wrote this Lean code. Goldbach is open.
Elementary inputs for the Brun sieve estimates of Togashi and Uchiyama.
-/

open Filter Real Finset

namespace LeanLab.AlmostPrimeSums
open TogashiUchiyamaScale

/-- The error in the p. 63 displays is eventually at most any
positive multiple of the paper's main scale. -/
theorem brun_seed_error_eventually_le875 {T η : ℝ} (hT : 0 < T) (hη : 0 < η)
    (C : ℝ) (hC : 0 < C) :
    ∀ᶠ N : ℕ in atTop,
      C * (N.totient : ℝ) * (log (log N)) ^ 2 / (log N) ^ 3 ≤ η * M T N := by
  have hlog : Tendsto (fun N : ℕ => log (N : ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have ht := (isLittleO_log_rpow_atTop (r := (1 / 2 : ℝ)) (by norm_num)).tendsto_div_nhds_zero
  have hs := ((ht.comp hlog).pow 2).const_mul C
  simp only [Function.comp_apply, zero_pow (by norm_num : (2 : ℕ) ≠ 0), mul_zero] at hs
  have hsmall := hs.eventually (eventually_lt_nhds (mul_pos hη (a_pos hT)))
  filter_upwards [hsmall, eventually_ge_atTop (2 : ℕ)] with N hn hN
  let L := log (N : ℝ)
  have hL : 0 < L := log_pos (by exact_mod_cast (show 1 < N by omega))
  have heq : (L ^ (1 / 2 : ℝ)) ^ (2 : ℕ) = L := by
    rw [← rpow_mul_natCast hL.le]
    norm_num
  change C * (log L / L ^ (1 / 2 : ℝ)) ^ (2 : ℕ) < η * a T at hn
  rw [div_pow, heq] at hn
  have hφ : 0 ≤ (N.totient : ℝ) / L ^ 2 := div_nonneg (Nat.cast_nonneg _) (sq_nonneg _)
  calc
    _ = C * ((log L) ^ 2 / L) * ((N.totient : ℝ) / L ^ 2) := by
      change C * (N.totient : ℝ) * (log L) ^ 2 / L ^ 3 = _
      field_simp [hL.ne']
    _ ≤ (η * a T) * ((N.totient : ℝ) / L ^ 2) := mul_le_mul_of_nonneg_right hn.le hφ
    _ ≤ _ := by
      simpa only [← mul_assoc, mul_div_assoc] using mul_le_mul_of_nonneg_left (M_lower hT N) hη.le

attribute [local instance] Classical.propDecidable

/-- The five printed P0072 seed estimates follow with a common error
constant from the strict gaps in the certified Brun coefficients. -/
theorem brun_seed_estimates_proved875 :
    ∀ (T : ℝ), 0 < T →
    HasProd (fun p : {p : ℕ // p.Prime ∧ 2 < p} =>
      ((p : ℝ) - 1) ^ 2 / ((p : ℝ) * ((p : ℝ) - 2))) T →
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop, Even N →
      let P (u : ℝ) : ℝ := ((TogashiUchiyamaSection5.Aset N).filter fun n =>
        ∀ p : ℕ, p.Prime → (p : ℝ) ≤ (N : ℝ) ^ (1 / u) → ¬ p ∣ n * (N - n)).card
      let E := C * (N.totient : ℝ) * (log (log N)) ^ 2 / (log N) ^ 3
      224.9997 * M T N - E < P 15 ∧
      P 14 < 196.0022 * M T N + E ∧
      P 12 < 144.1328 * M T N + E ∧
      98 * M T N - E < P 10 ∧
      P 10 < 101.6 * M T N + E := by
  intro T hT hTpaper
  refine ⟨1, by norm_num, ?_⟩
  filter_upwards [brun_seed_lower15_strict875 hT hTpaper, brun_seed_upper14_strict875 hT hTpaper,
    brun_seed_upper12_strict875 hT hTpaper, brun_seed_lower10_strict875 hT hTpaper,
    brun_seed_upper10_strict875 hT hTpaper, eventually_ge_atTop (2 : ℕ)] with N h15 h14 h12 h10 h10' hN hEven
  dsimp only
  have hN' : (1 : ℝ) < N := by exact_mod_cast (show 1 < N by omega)
  have hE : 0 ≤ (1 : ℝ) * ↑N.totient * log (log (N : ℝ)) ^ 2 / log (N : ℝ) ^ 3 :=
    div_nonneg (by positivity) (pow_nonneg (log_nonneg hN'.le) 3)
  exact ⟨(sub_le_self _ hE).trans_lt (h15 hEven), (h14 hEven).trans_le (le_add_of_nonneg_right hE),
    (h12 hEven).trans_le (le_add_of_nonneg_right hE), (sub_le_self _ hE).trans_lt (h10 hEven),
    (h10' hEven).trans_le (le_add_of_nonneg_right hE)⟩

end LeanLab.AlmostPrimeSums
