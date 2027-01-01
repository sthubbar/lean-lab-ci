/-
Port of the Prove2Me accepted proof for `rieger_nontrivial_collision_bound`.

Original: Prove2Me theorem id 214ddba6-65b7-5597-b8b8-c6f388b3da20,
submission 261b35b6-b735-4eee-a5f8-e9f7c2708ac0, mission 5670f005-d30f-4f07-8e5e-f83af0c7f59f,
accepted 2026-12-23 by Nickrobbins95. Apache 2.0 per Prove2Me terms.
Original environment: Lean v4.33.1. Ported to Lean 4.35.0 / Mathlib v4.35.0.

This file does NOT import Decomp577d. It defines helpers (names ending in `_t13709`)
that are imported by Decomp577d.lean to close the open sorry.
-/

import Mathlib
import LeanLab.PNTSieve.Selberg
import LeanLab.Hathi2021.Decomp570a
import LeanLab.Hathi2021.Decomp577b

open Finset Real
open LeanLab.PNTSieve.SelbergSieve LeanLab.PNTSieve.SelbergSieve.UpperBoundSieve
open ArithmeticFunction
open Nat

set_option autoImplicit false

namespace PSQ_t13709

/-- Weighted sum over the subsets of `P` whose product is at most `B`. -/
noncomputable def H_t13709 (P : Finset ℕ) (h : ℕ → ℝ) (B : ℝ) : ℝ :=
  ∑ s ∈ P.powerset, if ((∏ p ∈ s, p : ℕ) : ℝ) ≤ B then ∏ p ∈ s, h p else 0

/-- `rr n = ∏_{p ∣ n} p / (p - 1) = n / φ(n)`. -/
noncomputable def rr_t13709 (n : ℕ) : ℝ := ∏ p ∈ n.primeFactors, ((p : ℝ) / ((p : ℝ) - 1))

/-- The constant of the `K`-th moment. -/
noncomputable def cK_t13709 (K : ℕ) : ℝ := 2 * (2 ^ K - 1)

noncomputable def CQ_t13709 (K : ℕ) : ℝ := 3 * Real.exp (8 * K + cK_t13709 K * 2) + 18 ^ K

noncomputable def CT_t13709 : ℝ := 10 * Real.exp (cK_t13709 20) + 2 * CQ_t13709 20 + 4

/-- `Rac a c = rr a * rr c * rr (a - c + (c - a)) * rr (a + c) * rr (a ^ 2 + c ^ 2)`. -/
noncomputable def Rac_t13709 (a c : ℕ) : ℝ :=
  rr_t13709 a * rr_t13709 c * rr_t13709 (a - c + (c - a)) * rr_t13709 (a + c) * rr_t13709 (a ^ 2 + c ^ 2)

/-- `Hs W = ∑_{m=1}^W 1/m`. -/
noncomputable def Hs_t13709 (W : ℕ) : ℝ := ∑ m ∈ Finset.Icc 1 W, 1 / (m : ℝ)

/-- `Es W = (W^8)^3 + 4*(2W+1)`. -/
noncomputable def Es_t13709 (W : ℕ) : ℝ := ((W : ℝ) ^ 8) ^ 3 + 4 * (2 * W + 1)

end PSQ_t13709
