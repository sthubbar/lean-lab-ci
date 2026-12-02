import LeanLab.ExceptionalSet.UpJ200.Decomp450c

/-!
Scale comparisons for the dyadic interval reduction of Brüdern and Perelli
Lemmas 9 and 10. See P0082 pages 368 to 371.
AI wrote the Lean code. Goldbach is open.
https://doi.org/10.5802/aif.1621
-/

namespace LeanLab.ExceptionalSet.DyadicScale745

open Real Filter
open LeanLab.ExceptionalSet.U1539 (calE)

/-- If m is above a power of N, the corresponding powers of their logarithms
compare with the same coefficient raised to that logarithm power. -/
theorem log_power_le_of_rpow_le (N m : ℝ) (p q : ℝ) (hN : 1 ≤ N) (hp : 0 ≤ p)
    (hq : 0 ≤ q) (hm : N ^ p ≤ m) :
    p ^ q * log N ^ q ≤ log m ^ q := by
  have hNpos : 0 < N := zero_lt_one.trans_le hN
  have hlog : p * log N ≤ log m := by
    have h := Real.log_le_log (Real.rpow_pos_of_pos hNpos p) hm
    rwa [Real.log_rpow hNpos] at h
  have hlogN : 0 ≤ log N := Real.log_nonneg hN
  rw [← Real.mul_rpow hp hlogN]
  exact Real.rpow_le_rpow (mul_nonneg hp hlogN) hlog hq

/-- The two omitted prefixes at scale N to the power one minus delta over eight
together use at most half of N times the target calE decay. -/
theorem cutoff_tail_budget (γ δ κ ρ : ℝ) (h1 : 1 < γ) (h2 : γ < 3 / 2)
    (hδ : 0 < δ) (hκ : 0 < κ) (hρ : 0 < ρ) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      2 * (⌊(N : ℝ) ^ (1 - δ / 8)⌋₊ : ℝ) ≤ (N : ℝ) * calE γ κ N ^ (-ρ) / 2 := by
  let p : ℝ := 1 - δ / 8
  let u : ℝ := δ / 16
  have hu : 0 < u := by dsimp [u]; positivity
  obtain ⟨N₄, hN₄⟩ := UpJ200.Decomp450c.exp_log_pow_le γ (κ * ρ / u) h1 h2
    (by positivity)
  obtain ⟨N₅, hN₅⟩ := Filter.eventually_atTop.mp
    (((tendsto_rpow_atTop hu).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 4)
  refine ⟨max 1 (max N₄ N₅), fun N hN => ?_⟩
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hE : 0 < calE γ κ N := Real.exp_pos _
  let w : ℝ := calE γ κ N ^ (-ρ)
  have hw : 0 ≤ w := Real.rpow_nonneg hE.le _
  let L : ℕ := ⌊(N : ℝ) ^ p⌋₊
  change 2 * (L : ℝ) ≤ (N : ℝ) * w / 2
  have hEu : calE γ κ N ^ ρ ≤ (N : ℝ) ^ u := by
    have h := Real.rpow_le_rpow (Real.exp_pos _).le (hN₄ N (by omega)) hu.le
    rw [← Real.exp_mul] at h
    rw [calE, ← Real.exp_mul]
    have heq : κ * ρ / u * Real.log (N : ℝ) ^ (3 - 2 * γ) * u =
        κ * Real.log (N : ℝ) ^ (3 - 2 * γ) * ρ := by
      calc
        _ = (κ * ρ / u * u) * Real.log (N : ℝ) ^ (3 - 2 * γ) := by ring
        _ = _ := by rw [div_mul_cancel₀ _ hu.ne']; ring
    simpa only [heq] using h
  have h4 := hN₅ N (by omega)
  change (4 : ℝ) ≤ (N : ℝ) ^ u at h4
  have hEs : 4 * calE γ κ N ^ ρ ≤ (N : ℝ) ^ (2 * u) := by
    calc
      _ ≤ (N : ℝ) ^ u * (N : ℝ) ^ u :=
        mul_le_mul h4 hEu (Real.rpow_nonneg hE.le _) (by positivity)
      _ = _ := by rw [← Real.rpow_add hNpos]; congr 1; ring
  have hcancel : calE γ κ N ^ ρ * w = 1 := by
    dsimp [w]
    rw [← Real.rpow_add hE]
    norm_num
  have hpow : (N : ℝ) ^ p * (N : ℝ) ^ (2 * u) = N := by
    rw [← Real.rpow_add hNpos, show p + 2 * u = 1 by dsimp [p, u]; ring, Real.rpow_one]
  have hmul := mul_le_mul_of_nonneg_right hEs
    (mul_nonneg (Real.rpow_nonneg hNpos.le p) hw)
  have hL : (L : ℝ) ≤ (N : ℝ) ^ p := Nat.floor_le (Real.rpow_nonneg hNpos.le p)
  calc
    2 * (L : ℝ) ≤ 2 * (N : ℝ) ^ p := by linarith
    _ ≤ (N : ℝ) * w / 2 := by
      have hmul' : 4 * (N : ℝ) ^ p * (calE γ κ N ^ ρ * w) ≤
          ((N : ℝ) ^ p * (N : ℝ) ^ (2 * u)) * w := by
        convert hmul using 1 <;> ring
      rw [hcancel, hpow, mul_one] at hmul'
      linarith

end LeanLab.ExceptionalSet.DyadicScale745
