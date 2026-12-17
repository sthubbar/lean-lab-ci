/-
Split of `theorem1` in `Perelli1996/StatementsA.lean` into smaller analytic
leaves: the polynomial cutoff on the window, the Fourier orthogonality
identity, the major-minor arc splitting inequality, the major arc bound, the
Weyl exponential sum estimate, and the minor arc bound.
`theorem1_split` is assembled from these leaves with no `sorry`.
-/
import LeanLab.Perelli1996.StatementsA
import LeanLab.Perelli1996.Decomp400d

namespace LeanLab.Perelli1996.EncA
open Real Filter Topology ArithmeticFunction Polynomial
open LeanLab.ExceptionalSet.Pintz2021 (EPoly EPoly_le PolyLogPowerSaving)

attribute [local instance] Classical.propDecidable

/-- LEAF. Polynomial cutoff on the central window: for an admissible
polynomial there are constants `c > 0` and `N0 >= 3` such that every natural
number in the window has `F(n)` at most `floor (c * N)`. This is the
elementary growth step that supplies the integer summation cutoff. -/
theorem leaf_poly_cutoff (F : ℤ[X]) (hF : Admissible F) :
    ∃ c N0 : ℝ, 0 < c ∧ 3 ≤ N0 ∧ ∀ N H : ℝ, N0 ≤ N → 0 ≤ H →
      H ≤ N ^ (1 / deg F) →
      ∀ n ∈ nRange (N ^ (1 / deg F)) H, Fn F n ≤ ⌊c * N⌋₊ := by
  obtain ⟨c, N₀, hc, hN₀, hcut⟩ := Decomp88.leaf_cutoff F hF
  refine ⟨c, N₀, hc, hN₀, ?_⟩
  intro N H hN hH₀ hHu n hn
  have hn' : n ∈ LeanLab.Perelli1996.win F N H := by
    simpa [nRange, deg, LeanLab.Perelli1996.win] using hn
  have h := hcut N H hN hH₀ hHu n hn'
  simpa [Fn, LeanLab.Perelli1996.Fv] using h.2

/-- LEAF. The Fourier orthogonality identity: for `m ≤ M`, the complex
integral over `[0,1]` of the squared prime sum times `e(-m α)` equals
`R m`, the diagonal representation sum. This is the exact identity that turns
each error into an integral. -/
theorem leaf_fourier_identity (M m : ℕ) (hm : m ≤ M) :
    (∫ α in Set.Icc (0 : ℝ) 1,
      ((∑ r ∈ Finset.range (M + 1),
              (ArithmeticFunction.vonMangoldt r : ℂ) *
                LeanLab.PerelliPintz1992.e ((r : ℝ) * α))) ^ 2 *
              LeanLab.PerelliPintz1992.e (-((m) : ℝ) * α)) = (R m : ℂ) := by
  have he (x : ℝ) : Kernel.e x = LeanLab.PerelliPintz1992.e x := by
    unfold Kernel.e LeanLab.PerelliPintz1992.e
    congr 1
    push_cast
    ring
  have hc (α : ℝ) :
      Decomp88.coefficientIntegrand M m α =
        ((∑ r ∈ Finset.range (M + 1),
                (ArithmeticFunction.vonMangoldt r : ℂ) *
                  LeanLab.PerelliPintz1992.e ((r : ℝ) * α)) ^ 2 *
          LeanLab.PerelliPintz1992.e (-((m) : ℝ) * α)) := by
    unfold Decomp88.coefficientIntegrand Decomp88.primeSum
    simp_rw [he]
  rw [hc]
  simpa [Decomp400a.R_eq_encA] using Decomp88.leaf_fourier M m hm

/-- LEAF. The major-minor arc splitting inequality: assuming every window
value is at most `M`, the sum of squared errors is at most twice the major
arc squared remainder plus twice the minor arc squared integral. This is the
triangle inequality for the two pieces of the Fourier integral. -/
theorem leaf_major_minor_split (F : ℤ[X]) (M : ℕ) (N H B : ℝ)
    (hcut : ∀ n ∈ nRange (N ^ (1 / deg F)) H, Fn F n ≤ M) :
    (∑ n ∈ nRange (N ^ (1 / deg F)) H, err F n ^ 2) ≤
      2 * (∑ n ∈ nRange (N ^ (1 / deg F)) H,
          ‖(∫ α in (Set.Icc (0 : ℝ) 1 ∩
              {α : ℝ | ∃ q : ℕ, 0 < q ∧ (q : ℝ) ≤ Real.log N ^ B ∧
                ∃ a : ℤ, Nat.Coprime a.natAbs q ∧
                  |α - (a : ℝ) / q| ≤ Real.log N ^ B / N}),
            ((∑ r ∈ Finset.range (M + 1),
              (ArithmeticFunction.vonMangoldt r : ℂ) *
                LeanLab.PerelliPintz1992.e ((r : ℝ) * α))) ^ 2 *
              LeanLab.PerelliPintz1992.e (-((Fn F n) : ℝ) * α)) -
            ((((Fn F n) : ℝ) * Sing (Fn F n) : ℝ) : ℂ)‖ ^ 2) +
      2 * (∑ n ∈ nRange (N ^ (1 / deg F)) H,
          ‖∫ α in (Set.Icc (0 : ℝ) 1 \
              {α : ℝ | ∃ q : ℕ, 0 < q ∧ (q : ℝ) ≤ Real.log N ^ B ∧
                ∃ a : ℤ, Nat.Coprime a.natAbs q ∧
                  |α - (a : ℝ) / q| ≤ Real.log N ^ B / N}),
            ((∑ r ∈ Finset.range (M + 1),
              (ArithmeticFunction.vonMangoldt r : ℂ) *
                LeanLab.PerelliPintz1992.e ((r : ℝ) * α))) ^ 2 *
              LeanLab.PerelliPintz1992.e (-((Fn F n) : ℝ) * α)‖ ^ 2) := by
  sorry

/-- LEAF. The major arc estimate: for an admissible polynomial and its
window cutoff, there is a nonnegative exponent `d` such that for all positive
`A`, `varepsilon` and `B`, the squared major arc remainder is at most a
constant times `H N^2` times the sum of the two logarithmic error terms
`(log N)^(-2B+d)` and `(log N)^(-A)`. This is the class group and singular
series estimate on the primary major arcs. -/
theorem leaf_major_bound (F : ℤ[X]) (hF : Admissible F) (c : ℝ) (hc : 0 < c) :
    ∃ d : ℝ, 0 ≤ d ∧ ∀ A ε B : ℝ, 0 < A → 0 < ε → 0 < B →
      ∃ C N0 : ℝ, 0 < C ∧ 3 ≤ N0 ∧ ∀ N H : ℝ, N0 ≤ N →
        N ^ (1 / (3 * deg F) + ε) ≤ H → H ≤ N ^ (1 / deg F) →
        (∀ n ∈ nRange (N ^ (1 / deg F)) H, Fn F n ≤ ⌊c * N⌋₊) →
        (∑ n ∈ nRange (N ^ (1 / deg F)) H,
          ‖(∫ α in (Set.Icc (0 : ℝ) 1 ∩
              {α : ℝ | ∃ q : ℕ, 0 < q ∧ (q : ℝ) ≤ Real.log N ^ B ∧
                ∃ a : ℤ, Nat.Coprime a.natAbs q ∧
                  |α - (a : ℝ) / q| ≤ Real.log N ^ B / N}),
            ((∑ r ∈ Finset.range (⌊c * N⌋₊ + 1),
              (ArithmeticFunction.vonMangoldt r : ℂ) *
                LeanLab.PerelliPintz1992.e ((r : ℝ) * α))) ^ 2 *
              LeanLab.PerelliPintz1992.e (-((Fn F n) : ℝ) * α)) -
            ((((Fn F n) : ℝ) * Sing (Fn F n) : ℝ) : ℂ)‖ ^ 2) ≤
          C * H * N ^ 2 * (Real.log N ^ (-2 * B + d) + Real.log N ^ (-A)) := by
  sorry

/-- LEAF. The Weyl exponential sum estimate on the polynomial window: for an
admissible polynomial and any positive `D`, the exponential sum is bounded
by the reduced rational approximation and the log power, with the standard
root exponent. This is the differencing estimate on the minor arcs. -/
theorem leaf_weyl (F : ℤ[X]) : WeylLemma F := by
  exact Decomp400d.weylLemma F

/-- LEAF. The minor arc estimate: given the Weyl exponential sum bound and a
nonnegative exponent `d`, for all positive `A` and `varepsilon` there are
positive `B`, `C` and `N0` with `B >= (d + A)/2` such that the squared minor
arc integral summed over the window is at most `C H N^2 (log N)^(-A)`.
This is the Weyl/differencing bound on the complementary arcs. -/
theorem leaf_minor_bound (F : ℤ[X]) (hF : Admissible F) (c : ℝ) (hc : 0 < c)
    (hW : WeylLemma F) (d : ℝ) (hd : 0 ≤ d) :
    ∀ A ε : ℝ, 0 < A → 0 < ε →
      ∃ B C N0 : ℝ, 0 < B ∧ (d + A) / 2 ≤ B ∧ 0 < C ∧ 3 ≤ N0 ∧
        ∀ N H : ℝ, N0 ≤ N →
        N ^ (1 / (3 * deg F) + ε) ≤ H → H ≤ N ^ (1 / deg F) →
        (∀ n ∈ nRange (N ^ (1 / deg F)) H, Fn F n ≤ ⌊c * N⌋₊) →
        (∑ n ∈ nRange (N ^ (1 / deg F)) H,
          ‖∫ α in (Set.Icc (0 : ℝ) 1 \
              {α : ℝ | ∃ q : ℕ, 0 < q ∧ (q : ℝ) ≤ Real.log N ^ B ∧
                ∃ a : ℤ, Nat.Coprime a.natAbs q ∧
                  |α - (a : ℝ) / q| ≤ Real.log N ^ B / N}),
            ((∑ r ∈ Finset.range (⌊c * N⌋₊ + 1),
              (ArithmeticFunction.vonMangoldt r : ℂ) *
                LeanLab.PerelliPintz1992.e ((r : ℝ) * α))) ^ 2 *
              LeanLab.PerelliPintz1992.e (-((Fn F n) : ℝ) * α)‖ ^ 2) ≤
          C * H * N ^ 2 / Real.log N ^ A := by
  sorry

/-- Assembly of the main mean square estimate from the six leaves. -/
theorem theorem1_split (F : ℤ[X]) : Theorem1 F := by
  intro hF A ε hA hε
  obtain ⟨c, Nc, hc, hNc, hcut⟩ := leaf_poly_cutoff F hF
  obtain ⟨d, hd, hmajor⟩ := leaf_major_bound F hF c hc
  obtain ⟨B, CR, NR, hB, hBdA, hCR, hNR, hminor⟩ :=
    leaf_minor_bound F hF c hc (leaf_weyl F) d hd A ε hA hε
  obtain ⟨CM, NM, hCM, hNM, hmaj⟩ := hmajor A ε B hA hε hB
  refine ⟨4 * CM + 2 * CR, max (Real.exp 1) (max Nc (max NM NR)), ?_⟩
  intro N H hN hH1 hH2
  have hexpN : Real.exp 1 ≤ N := le_trans (le_max_left _ _) hN
  have hNcN : Nc ≤ N :=
    le_trans (le_trans (le_max_left Nc (max NM NR))
      (le_max_right (Real.exp 1) (max Nc (max NM NR)))) hN
  have hNMN : NM ≤ N :=
    le_trans (le_trans (le_trans (le_max_left NM NR) (le_max_right Nc (max NM NR)))
      (le_max_right (Real.exp 1) (max Nc (max NM NR)))) hN
  have hNRN : NR ≤ N :=
    le_trans (le_trans (le_trans (le_max_right NM NR) (le_max_right Nc (max NM NR)))
      (le_max_right (Real.exp 1) (max Nc (max NM NR)))) hN
  have hN0 : 0 < N := lt_of_lt_of_le (Real.exp_pos 1) hexpN
  have hlog : 1 ≤ Real.log N := by
    have h := Real.log_le_log (Real.exp_pos 1) hexpN
    simpa using h
  have hlog0 : 0 < Real.log N := by linarith
  have hH0 : 0 ≤ H := le_trans (Real.rpow_nonneg hN0.le _) hH1
  have hcutN := hcut N H hNcN hH0 hH2
  have hmajN := hmaj N H hNMN hH1 hH2 hcutN
  have hminN := hminor N H hNRN hH1 hH2 hcutN
  have hsplit := leaf_major_minor_split F ⌊c * N⌋₊ N H B hcutN
  have hExpmaj : Real.log N ^ (-2 * B + d) ≤ Real.log N ^ (-A) :=
    Real.rpow_le_rpow_of_exponent_le hlog (by linarith)
  have hmajN' : (∑ n ∈ nRange (N ^ (1 / deg F)) H,
          ‖(∫ α in (Set.Icc (0 : ℝ) 1 ∩
              {α : ℝ | ∃ q : ℕ, 0 < q ∧ (q : ℝ) ≤ Real.log N ^ B ∧
                ∃ a : ℤ, Nat.Coprime a.natAbs q ∧
                  |α - (a : ℝ) / q| ≤ Real.log N ^ B / N}),
            ((∑ r ∈ Finset.range (⌊c * N⌋₊ + 1),
              (ArithmeticFunction.vonMangoldt r : ℂ) *
                LeanLab.PerelliPintz1992.e ((r : ℝ) * α))) ^ 2 *
              LeanLab.PerelliPintz1992.e (-((Fn F n) : ℝ) * α)) -
            ((((Fn F n) : ℝ) * Sing (Fn F n) : ℝ) : ℂ)‖ ^ 2) ≤
      2 * CM * H * N ^ 2 * Real.log N ^ (-A) := by
    calc (∑ n ∈ nRange (N ^ (1 / deg F)) H,
          ‖(∫ α in (Set.Icc (0 : ℝ) 1 ∩
              {α : ℝ | ∃ q : ℕ, 0 < q ∧ (q : ℝ) ≤ Real.log N ^ B ∧
                ∃ a : ℤ, Nat.Coprime a.natAbs q ∧
                  |α - (a : ℝ) / q| ≤ Real.log N ^ B / N}),
            ((∑ r ∈ Finset.range (⌊c * N⌋₊ + 1),
              (ArithmeticFunction.vonMangoldt r : ℂ) *
                LeanLab.PerelliPintz1992.e ((r : ℝ) * α))) ^ 2 *
              LeanLab.PerelliPintz1992.e (-((Fn F n) : ℝ) * α)) -
            ((((Fn F n) : ℝ) * Sing (Fn F n) : ℝ) : ℂ)‖ ^ 2)
        ≤ CM * H * N ^ 2 * (Real.log N ^ (-2 * B + d) + Real.log N ^ (-A)) := hmajN
      _ ≤ CM * H * N ^ 2 * (Real.log N ^ (-A) + Real.log N ^ (-A)) := by
          apply mul_le_mul_of_nonneg_left _ (mul_nonneg (mul_nonneg hCM.le hH0) (sq_nonneg N))
          exact add_le_add hExpmaj le_rfl
      _ = 2 * CM * H * N ^ 2 * Real.log N ^ (-A) := by ring
  have hminN' : (∑ n ∈ nRange (N ^ (1 / deg F)) H,
          ‖∫ α in (Set.Icc (0 : ℝ) 1 \
              {α : ℝ | ∃ q : ℕ, 0 < q ∧ (q : ℝ) ≤ Real.log N ^ B ∧
                ∃ a : ℤ, Nat.Coprime a.natAbs q ∧
                  |α - (a : ℝ) / q| ≤ Real.log N ^ B / N}),
            ((∑ r ∈ Finset.range (⌊c * N⌋₊ + 1),
              (ArithmeticFunction.vonMangoldt r : ℂ) *
                LeanLab.PerelliPintz1992.e ((r : ℝ) * α))) ^ 2 *
              LeanLab.PerelliPintz1992.e (-((Fn F n) : ℝ) * α)‖ ^ 2) ≤
      CR * H * N ^ 2 * Real.log N ^ (-A) := by
    rw [Real.rpow_neg hlog0.le]
    simpa [div_eq_mul_inv, mul_assoc] using hminN
  have hmaj2 : 2 * ((∑ n ∈ nRange (N ^ (1 / deg F)) H,
          ‖(∫ α in (Set.Icc (0 : ℝ) 1 ∩
              {α : ℝ | ∃ q : ℕ, 0 < q ∧ (q : ℝ) ≤ Real.log N ^ B ∧
                ∃ a : ℤ, Nat.Coprime a.natAbs q ∧
                  |α - (a : ℝ) / q| ≤ Real.log N ^ B / N}),
            ((∑ r ∈ Finset.range (⌊c * N⌋₊ + 1),
              (ArithmeticFunction.vonMangoldt r : ℂ) *
                LeanLab.PerelliPintz1992.e ((r : ℝ) * α))) ^ 2 *
              LeanLab.PerelliPintz1992.e (-((Fn F n) : ℝ) * α)) -
            ((((Fn F n) : ℝ) * Sing (Fn F n) : ℝ) : ℂ)‖ ^ 2)) ≤
      2 * (2 * CM * H * N ^ 2 * Real.log N ^ (-A)) :=
    mul_le_mul_of_nonneg_left hmajN' (by norm_num)
  have hmin2 : 2 * ((∑ n ∈ nRange (N ^ (1 / deg F)) H,
          ‖∫ α in (Set.Icc (0 : ℝ) 1 \
              {α : ℝ | ∃ q : ℕ, 0 < q ∧ (q : ℝ) ≤ Real.log N ^ B ∧
                ∃ a : ℤ, Nat.Coprime a.natAbs q ∧
                  |α - (a : ℝ) / q| ≤ Real.log N ^ B / N}),
            ((∑ r ∈ Finset.range (⌊c * N⌋₊ + 1),
              (ArithmeticFunction.vonMangoldt r : ℂ) *
                LeanLab.PerelliPintz1992.e ((r : ℝ) * α))) ^ 2 *
              LeanLab.PerelliPintz1992.e (-((Fn F n) : ℝ) * α)‖ ^ 2)) ≤
      2 * (CR * H * N ^ 2 * Real.log N ^ (-A)) :=
    mul_le_mul_of_nonneg_left hminN' (by norm_num)
  have hsum := add_le_add hmaj2 hmin2
  calc (∑ n ∈ nRange (N ^ (1 / deg F)) H, err F n ^ 2)
      ≤ 2 * ((∑ n ∈ nRange (N ^ (1 / deg F)) H,
          ‖(∫ α in (Set.Icc (0 : ℝ) 1 ∩
              {α : ℝ | ∃ q : ℕ, 0 < q ∧ (q : ℝ) ≤ Real.log N ^ B ∧
                ∃ a : ℤ, Nat.Coprime a.natAbs q ∧
                  |α - (a : ℝ) / q| ≤ Real.log N ^ B / N}),
            ((∑ r ∈ Finset.range (⌊c * N⌋₊ + 1),
              (ArithmeticFunction.vonMangoldt r : ℂ) *
                LeanLab.PerelliPintz1992.e ((r : ℝ) * α))) ^ 2 *
              LeanLab.PerelliPintz1992.e (-((Fn F n) : ℝ) * α)) -
            ((((Fn F n) : ℝ) * Sing (Fn F n) : ℝ) : ℂ)‖ ^ 2)) +
        2 * ((∑ n ∈ nRange (N ^ (1 / deg F)) H,
          ‖∫ α in (Set.Icc (0 : ℝ) 1 \
              {α : ℝ | ∃ q : ℕ, 0 < q ∧ (q : ℝ) ≤ Real.log N ^ B ∧
                ∃ a : ℤ, Nat.Coprime a.natAbs q ∧
                  |α - (a : ℝ) / q| ≤ Real.log N ^ B / N}),
            ((∑ r ∈ Finset.range (⌊c * N⌋₊ + 1),
              (ArithmeticFunction.vonMangoldt r : ℂ) *
                LeanLab.PerelliPintz1992.e ((r : ℝ) * α))) ^ 2 *
              LeanLab.PerelliPintz1992.e (-((Fn F n) : ℝ) * α)‖ ^ 2)) := hsplit
    _ ≤ 2 * (2 * CM * H * N ^ 2 * Real.log N ^ (-A)) +
        2 * (CR * H * N ^ 2 * Real.log N ^ (-A)) := hsum
    _ = (4 * CM + 2 * CR) * H * N ^ 2 / Real.log N ^ A := by
        rw [Real.rpow_neg hlog0.le, div_eq_mul_inv]
        ring

end LeanLab.Perelli1996.EncA
