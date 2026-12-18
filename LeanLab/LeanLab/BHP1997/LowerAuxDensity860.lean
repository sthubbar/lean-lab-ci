/-
P0069 pages 26, 32 and 33. Reference density of the
lab outer truncation with empty discard regions.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.BHP1997.Route1127PrimeDensity
import LeanLab.BHP1997.Decomp312aCut1210
namespace LeanLab.BHP1997.LowerSupply795
open Classical Filter Decomp312a Decomp312aCut1210 Decomp312c MinorantDefs1208

/-- With empty discard regions, the fixed outer-truncation candidate
has reference density one at every positive truncation exponent.
P0069 page 33, the density before losses, with the lab outer
truncation from page 26. -/
theorem lowerAux_empty_discards_referenceDensity {g : ℝ} (hg : 0 < g)
    (w : ℝ) (z6 : (Fin 7 → ℕ) → Fin 7 → ℝ) :
    ReferenceDensity 1 (lowerAux ⟨w, fun _ => False, fun _ => False, z6, g⟩) := by
  apply Decomp528a.referenceDensity_of_error Route1127PrimeDensity.lowerRho_referenceDensity_one
  intro A _
  refine ⟨0, eventually_atTop.mp ?_⟩
  filter_upwards [eventually_ge_atTop (4 : ℝ),
    Decomp528f.roughness_eventually_le_power (show (0 : ℝ) < 1 / 2 by norm_num)] with x hx hw
  rw [zero_mul, zero_mul]
  apply le_of_eq
  apply Finset.sum_eq_zero
  intro k hk
  have hk' := Finset.mem_Ioc.mp hk
  have hk0 : k ≠ 0 := by omega
  have hx0 : 0 < x := by linarith
  have hlo := (Nat.floor_lt' hk0).mp hk'.1
  have hhi := (Nat.le_floor_iff hx0.le).mp hk'.2
  have hwidth := Decomp528a.referenceWidth_lt_quarter (show 3 ≤ x by linarith)
  have hklo : 3 * x / 4 ≤ (k : ℝ) := by linarith
  have hs : Real.sqrt x ≤ x / 2 := by
    apply (Real.sqrt_le_left (by linarith)).mpr
    nlinarith [mul_nonneg hx0.le (show 0 ≤ x - 4 by linarith)]
  have hk2 : 2 ≤ k := by
    have : (2 : ℝ) ≤ (k : ℝ) := by linarith
    exact_mod_cast this
  have hC0 : lowerC0 ⟨w, fun _ => False, fun _ => False, z6, g⟩ x k = lowerRho x k := by
    simp [lowerC0, hk0, lowerMinorant, buchstabSum]
  rw [lowerAux, hC0, lowerRho_eq_primeWeight hk2 (by linarith) hhi]
  by_cases hp : k.Prime
  · let P := Thm2.primorialBelow (Real.exp (Real.log x ^ (9 / 10 : ℝ)))
    have hno : ¬ k ∣ P := by
      intro hdiv
      have hlt := prime_lt_of_dvd_primorial hp hdiv
      rw [← Real.sqrt_eq_rpow] at hw
      linarith
    have hg1 : 1 ≤ x ^ g := Real.one_le_rpow (by linarith) hg.le
    have hP0 : P ≠ 0 := (primorial_squarefree _).ne_zero
    have hfilter : P.divisors.filter (fun d : ℕ => d ∣ k ∧ (d : ℝ) ≤ x ^ g) = {1} := by
      ext d
      simp only [Finset.mem_filter, Finset.mem_singleton]
      constructor
      · rintro ⟨hd, hdk, _⟩
        exact ((Nat.dvd_prime hp).mp hdk).resolve_right fun he => hno (he ▸ Nat.dvd_of_mem_divisors hd)
      · rintro rfl
        exact ⟨Nat.one_mem_divisors.mpr hP0, one_dvd _, by simpa using hg1⟩
    rw [Decomp528a.taper_one hx0 hklo (by linarith)]
    simp [Decomp132.primeWeight, hp, truncatedMobiusWeight, ← show P = Thm2.primorialBelow
      (Real.exp (Real.log x ^ (9 / 10 : ℝ))) from rfl, hfilter]
  · simp [Decomp132.primeWeight, hp]

end LeanLab.BHP1997.LowerSupply795
