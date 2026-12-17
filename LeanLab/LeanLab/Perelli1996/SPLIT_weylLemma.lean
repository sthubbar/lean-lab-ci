/-
Split of the statement `weylLemma` of `LeanLab.Perelli1996.StatementsA`:
`∀ F : ℤ[X], WeylLemma F`.

The statement is cut into four estimates: the degree-one case, the Weyl
differencing bound (equation 6), the heavy divisor contribution (equation 7)
and the light contribution with the rational approximation (equation 8).
`weylLemma_split` is assembled from these four leaves with no `sorry`.
-/
import LeanLab.Perelli1996.StatementsA

namespace LeanLab.Perelli1996.EncA
open Real Filter Topology ArithmeticFunction Polynomial
open LeanLab.ExceptionalSet.Pintz2021 (EPoly EPoly_le PolyLogPowerSaving)

attribute [local instance] Classical.propDecidable

/-- LEAF. The degree-one case: for a polynomial of degree one the exponential
sum is controlled directly by the reduced approximation, with root exponent
`2^(deg F - 1) = 1`. -/
theorem leaf_degree_one (F : ℤ[X]) (hF : Admissible F) (hdeg : F.natDegree = 1) :
    ∀ D : ℝ, 0 < D → ∃ C : ℝ, ∀ N H α : ℝ, 2 ≤ N → 1 ≤ H →
      H ≤ N ^ (1 / deg F) →
      ∀ a q : ℕ, 1 ≤ q → Nat.Coprime a q → |α - a / q| ≤ 1 / (q : ℝ) ^ 2 →
        ‖Kexp F N H α‖ ≤ C * H * (1 / q + 1 / H + q / H ^ deg F +
            Real.log N ^ (-2 * D + deg F ^ 2 - 2)) ^ (1 / (2 : ℝ) ^ (deg F - 1)) *
          Real.log N ^ ((D + 1) / (2 : ℝ) ^ (deg F - 1)) := by
  sorry

/-- LEAF. Weyl differencing in the form of equation 6: after the `k - 1` fold
difference, `|K(F,α)|^K` is at most a constant times `H^K` times
`1/H` plus the normalized sum over `1 ≤ h ≤ c H^(k-1)` of the divisor weight
`τ_k(h)` times one linear exponential sum of length at most `H + 1`. -/
theorem leaf_weyl_differencing (F : ℤ[X]) (hF : Admissible F)
    (hk : 2 ≤ F.natDegree) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ N H α : ℝ, 2 ≤ N → 1 ≤ H → H ≤ N ^ (1 / deg F) →
        ∃ start len : ℕ → ℕ, (∀ h, (len h : ℝ) ≤ H + 1) ∧
          ‖Kexp F N H α‖ ^ ((2 : ℝ) ^ (deg F - 1)) ≤
            C * H ^ ((2 : ℝ) ^ (deg F - 1)) *
              (1 / H +
                (∑ h ∈ Finset.Icc 1 ⌊c * H ^ (F.natDegree - 1)⌋₊,
                    ((ArithmeticFunction.zeta ^ F.natDegree) h : ℝ) *
                      ‖∑ n ∈ Finset.range (len h),
                        LeanLab.PerelliPintz1992.e
                          ((((start h + n : ℕ) : ℝ) * (α * h)))‖) /
                  H ^ F.natDegree) := by
  sorry

/-- LEAF. The heavy divisor contribution, equation 7: the part of the
normalized sum where `τ_k(h) > (log N)^D` is bounded by the divisor second
moment, giving the term `(log N)^(-2D + k² - 2) * (log N)^(D+1)`. -/
theorem leaf_heavy_cost (F : ℤ[X]) (hF : Admissible F)
    (hk : 2 ≤ F.natDegree) (c D : ℝ) (hc : 0 < c) (hD : 0 < D) :
    ∃ C : ℝ, 0 < C ∧
      ∀ N H α : ℝ, 2 ≤ N → 1 ≤ H → H ≤ N ^ (1 / deg F) →
        ∀ start len : ℕ → ℕ, (∀ h, (len h : ℝ) ≤ H + 1) →
          (∑ h ∈ (Finset.Icc 1 ⌊c * H ^ (F.natDegree - 1)⌋₊).filter
              (fun h => Real.log N ^ D <
                ((ArithmeticFunction.zeta ^ F.natDegree) h : ℝ)),
            ((ArithmeticFunction.zeta ^ F.natDegree) h : ℝ) *
              ‖∑ n ∈ Finset.range (len h),
                LeanLab.PerelliPintz1992.e
                  ((((start h + n : ℕ) : ℝ) * (α * h)))‖) /
            H ^ F.natDegree
          ≤ C * Real.log N ^ (-2 * D + deg F ^ 2 - 2) *
              Real.log N ^ (D + 1) := by
  sorry

/-- LEAF. The light divisor contribution, equation 8: on the part where
`τ_k(h) ≤ (log N)^D`, the rational approximation and the linear exponential
sum bound control `1/H` plus the normalized sum by
`(1/q + 1/H + q/H^k) * (log N)^(D+1)`. -/
theorem leaf_light_cost (F : ℤ[X]) (hF : Admissible F)
    (hk : 2 ≤ F.natDegree) (c D : ℝ) (hc : 0 < c) (hD : 0 < D) :
    ∃ C : ℝ, 0 < C ∧
      ∀ N H α : ℝ, 2 ≤ N → 1 ≤ H → H ≤ N ^ (1 / deg F) →
        ∀ a q : ℕ, 1 ≤ q → Nat.Coprime a q → |α - a / q| ≤ 1 / (q : ℝ) ^ 2 →
          ∀ start len : ℕ → ℕ, (∀ h, (len h : ℝ) ≤ H + 1) →
            1 / H +
              (∑ h ∈ (Finset.Icc 1 ⌊c * H ^ (F.natDegree - 1)⌋₊).filter
                  (fun h => ((ArithmeticFunction.zeta ^ F.natDegree) h : ℝ) ≤
                    Real.log N ^ D),
                ((ArithmeticFunction.zeta ^ F.natDegree) h : ℝ) *
                  ‖∑ n ∈ Finset.range (len h),
                    LeanLab.PerelliPintz1992.e
                      ((((start h + n : ℕ) : ℝ) * (α * h)))‖) /
                H ^ F.natDegree
            ≤ C * (1 / (q : ℝ) + 1 / H + (q : ℝ) / H ^ deg F) *
                Real.log N ^ (D + 1) := by
  sorry

/-- A single exponential sum of length `l` has norm at most `l`. -/
private theorem norm_exp_sum_le (r l : ℕ) (β : ℝ) :
    ‖∑ n ∈ Finset.range l,
        LeanLab.PerelliPintz1992.e ((((r + n : ℕ) : ℝ) * β))‖ ≤ (l : ℝ) := by
  calc ‖∑ n ∈ Finset.range l,
          LeanLab.PerelliPintz1992.e ((((r + n : ℕ) : ℝ) * β))‖
      ≤ ∑ n ∈ Finset.range l,
          ‖LeanLab.PerelliPintz1992.e ((((r + n : ℕ) : ℝ) * β))‖ := norm_sum_le _ _
    _ = (l : ℝ) := by
        simp [LeanLab.PerelliPintz1992.e, Complex.norm_exp]

/-- The `K`-th root of a nonnegative `K`-th power. -/
private theorem eq_rpow_pow (a K : ℝ) (ha : 0 ≤ a) (hK : 0 < K) :
    a = (a ^ K) ^ (1 / K) := by
  rw [← Real.rpow_mul ha, mul_one_div_cancel hK.ne', Real.rpow_one]

/-- Assembly of the Weyl bound from the four leaves. -/
theorem weylLemma_split (F : ℤ[X]) : WeylLemma F := by
  intro hF D hD
  by_cases hdeg : F.natDegree = 1
  · exact leaf_degree_one F hF hdeg D hD
  · have hk : 2 ≤ F.natDegree := by have := hF.1; omega
    obtain ⟨c, Cdiff, hc, hCdiff, hdiff⟩ := leaf_weyl_differencing F hF hk
    obtain ⟨Ch, hCh, hheavy⟩ := leaf_heavy_cost F hF hk c D hc hD
    obtain ⟨Cl, hCl, hlight⟩ := leaf_light_cost F hF hk c D hc hD
    let K : ℝ := (2 : ℝ) ^ (deg F - 1)
    have hKpos : 0 < K := by dsimp [K]; positivity
    refine ⟨(Cdiff * (Ch + Cl)) ^ (1 / K), ?_⟩
    intro N H α hN hH hHu a q hq hcop happ
    have hN0 : 0 < N := by linarith
    have hH0 : 0 < H := by linarith
    have hLpos : 0 < Real.log N := Real.log_pos (by linarith)
    obtain ⟨start, len, hlen, hdiffN⟩ := hdiff N H α hN hH hHu
    let L : ℝ := Real.log N
    let R : ℝ := 1 / (q : ℝ) + 1 / H + (q : ℝ) / H ^ deg F
    let T : ℝ := Real.log N ^ (-2 * D + deg F ^ 2 - 2)
    have hL0 : 0 ≤ L := hLpos.le
    have hR0 : 0 ≤ R := by
      dsimp [R]
      positivity
    have hT0 : 0 ≤ T := Real.rpow_nonneg hL0 _
    let τ : ℕ → ℝ := fun h => ((ArithmeticFunction.zeta ^ F.natDegree) h : ℝ)
    let lin : ℕ → ℂ := fun h => ∑ n ∈ Finset.range (len h),
      LeanLab.PerelliPintz1992.e ((((start h + n : ℕ) : ℝ) * (α * h)))
    let idx : Finset ℕ := Finset.Icc 1 ⌊c * H ^ (F.natDegree - 1)⌋₊
    let S_all : ℝ := ∑ h ∈ idx, τ h * ‖lin h‖
    let S_light : ℝ := ∑ h ∈ idx.filter (fun h => τ h ≤ Real.log N ^ D), τ h * ‖lin h‖
    let S_heavy : ℝ := ∑ h ∈ idx.filter (fun h => Real.log N ^ D < τ h), τ h * ‖lin h‖
    have hheavy' : S_heavy / H ^ F.natDegree ≤ Ch * T * L ^ (D + 1) := by
      have h := hheavy N H α hN hH hHu start len hlen
      simpa [S_heavy, τ, lin, idx, T, L] using h
    have hlight' : 1 / H + S_light / H ^ F.natDegree ≤ Cl * R * L ^ (D + 1) := by
      have h := hlight N H α hN hH hHu a q hq hcop happ start len hlen
      simpa [S_light, τ, lin, idx, R, L] using h
    have hpart : S_light + S_heavy = S_all := by
      have hsp := Finset.sum_filter_add_sum_filter_not idx
        (fun h => τ h ≤ Real.log N ^ D) (fun h => τ h * ‖lin h‖)
      have hfilt : idx.filter (fun h => ¬ τ h ≤ Real.log N ^ D) =
          idx.filter (fun h => Real.log N ^ D < τ h) := by
        apply Finset.filter_congr
        intro h _
        exact not_le
      rw [hfilt] at hsp
      simpa [S_light, S_heavy] using hsp
    have hcost : 1 / H + S_all / H ^ F.natDegree ≤
        (Ch + Cl) * (R + T) * L ^ (D + 1) := by
      have hdiv : S_all / H ^ F.natDegree =
          S_light / H ^ F.natDegree + S_heavy / H ^ F.natDegree := by
        rw [← add_div, hpart]
      rw [hdiv]
      have h1 : 1 / H + (S_light / H ^ F.natDegree + S_heavy / H ^ F.natDegree)
          = (1 / H + S_light / H ^ F.natDegree) + S_heavy / H ^ F.natDegree := by ring
      rw [h1]
      have hsum := add_le_add hlight' hheavy'
      refine hsum.trans ?_
      have hCh0 : 0 ≤ Ch := le_of_lt hCh
      have hCl0 : 0 ≤ Cl := le_of_lt hCl
      have hLpow : 0 ≤ L ^ (D + 1) := Real.rpow_nonneg hL0 _
      nlinarith [mul_nonneg hCh0 hR0, mul_nonneg hCl0 hT0,
        mul_nonneg (mul_nonneg hCh0 hR0) hLpow,
        mul_nonneg (mul_nonneg hCl0 hT0) hLpow]
    have hdiffK : ‖Kexp F N H α‖ ^ K ≤
        Cdiff * H ^ K * (1 / H + S_all / H ^ F.natDegree) := by
      have h := hdiffN
      simpa [K, S_all, τ, lin, idx] using h
    have hpow_le : ‖Kexp F N H α‖ ^ K ≤
        Cdiff * H ^ K * ((Ch + Cl) * (R + T) * L ^ (D + 1)) := by
      refine hdiffK.trans ?_
      have hHK : 0 ≤ H ^ K := Real.rpow_nonneg hH0.le K
      have hmul := mul_le_mul_of_nonneg_left hcost (mul_nonneg (le_of_lt hCdiff) hHK)
      simpa [mul_assoc] using hmul
    have hroot := eq_rpow_pow ‖Kexp F N H α‖ K (norm_nonneg _) hKpos
    have hstep : (‖Kexp F N H α‖ ^ K) ^ (1 / K) ≤
        (Cdiff * H ^ K * ((Ch + Cl) * (R + T) * L ^ (D + 1))) ^ (1 / K) := by
      apply Real.rpow_le_rpow (Real.rpow_nonneg (norm_nonneg _) K) hpow_le (by positivity)
    have heq : (Cdiff * H ^ K * ((Ch + Cl) * (R + T) * L ^ (D + 1))) ^ (1 / K) =
        (Cdiff * (Ch + Cl)) ^ (1 / K) * H * (R + T) ^ (1 / K) * L ^ ((D + 1) / K) := by
      have hC0 : 0 ≤ Cdiff := le_of_lt hCdiff
      have hChCl0 : 0 ≤ Ch + Cl := by linarith
      have hRT0 : 0 ≤ R + T := add_nonneg hR0 hT0
      have hHK0 : 0 ≤ H ^ K := Real.rpow_nonneg hH0.le K
      have hLpow0 : 0 ≤ L ^ (D + 1) := Real.rpow_nonneg hL0 _
      have hC0' : 0 ≤ (Ch + Cl) * (R + T) * L ^ (D + 1) := by positivity
      have hHroot : (H ^ K) ^ (1 / K) = H := by
        rw [← Real.rpow_mul hH0.le, mul_one_div_cancel hKpos.ne', Real.rpow_one]
      have hLroot : (L ^ (D + 1)) ^ (1 / K) = L ^ ((D + 1) / K) := by
        rw [← Real.rpow_mul hL0]
        congr 1
        rw [one_div, div_eq_mul_inv]
      calc (Cdiff * H ^ K * ((Ch + Cl) * (R + T) * L ^ (D + 1))) ^ (1 / K)
          = ((Cdiff * H ^ K) ^ (1 / K)) *
              (((Ch + Cl) * (R + T) * L ^ (D + 1)) ^ (1 / K)) := by
              rw [Real.mul_rpow (mul_nonneg hC0 hHK0) hC0']
        _ = (Cdiff ^ (1 / K) * (H ^ K) ^ (1 / K)) *
              ((((Ch + Cl) * (R + T)) ^ (1 / K)) * ((L ^ (D + 1)) ^ (1 / K))) := by
              rw [Real.mul_rpow hC0 hHK0,
                Real.mul_rpow (by positivity : 0 ≤ (Ch + Cl) * (R + T)) hLpow0]
        _ = (Cdiff ^ (1 / K) * (Ch + Cl) ^ (1 / K)) * (H ^ K) ^ (1 / K) *
              ((R + T) ^ (1 / K)) * ((L ^ (D + 1)) ^ (1 / K)) := by
              rw [Real.mul_rpow hChCl0 hRT0]; ring
        _ = (Cdiff * (Ch + Cl)) ^ (1 / K) * H * (R + T) ^ (1 / K) *
              L ^ ((D + 1) / K) := by
              rw [← Real.mul_rpow hC0 hChCl0, hHroot, hLroot]
    calc ‖Kexp F N H α‖ = (‖Kexp F N H α‖ ^ K) ^ (1 / K) := hroot
      _ ≤ (Cdiff * H ^ K * ((Ch + Cl) * (R + T) * L ^ (D + 1))) ^ (1 / K) := hstep
      _ = (Cdiff * (Ch + Cl)) ^ (1 / K) * H * (R + T) ^ (1 / K) *
            L ^ ((D + 1) / K) := heq
      _ = (Cdiff * (Ch + Cl)) ^ (1 / K) * H *
            (1 / q + 1 / H + q / H ^ deg F +
              Real.log N ^ (-2 * D + deg F ^ 2 - 2)) ^ (1 / (2 : ℝ) ^ (deg F - 1)) *
            Real.log N ^ ((D + 1) / (2 : ℝ) ^ (deg F - 1)) := by
          simp [R, T, L, K]

end LeanLab.Perelli1996.EncA
