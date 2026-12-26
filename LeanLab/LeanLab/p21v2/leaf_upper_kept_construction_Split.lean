/-
Job P21v2, piece 5 of 5. A split of
`T131DiscardedSplit1208.leaf_upper_kept_construction` into small named leaves.
P0069 Baker Harman Pintz 1997, pages 24, 41 and 42, displays 4.1, 4.2 and 4.25.
The parent reduces the whole construction to one mean value for the tapered sifted
family of the prime indicator plus the page 41 rough excess. This file splits that
mean value into additive pieces and keeps the packaging step as its own leaf.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.BHP1997.T131DiscardedSplit1208

namespace LeanLab.FX.P21.UpperKeptConstruction

open Classical Complex
open LeanLab.BHP1997 LeanLab.BHP1997.DecompC165b LeanLab.BHP1997.Decomp312a
open LeanLab.BHP1997.Decomp312c LeanLab.BHP1997.Decomp132
open LeanLab.BHP1997.MinorantDefs1208 LeanLab.BHP1997.T131DiscardedSplit1208
open scoped BigOperators

set_option maxHeartbeats 1000000
set_option quotPrecheck false

/- The page 24 taper of display 4.1, the Region42 set and the c5Cut map
are written out inline from the parent file because new definitions are not allowed here. -/

/-! ### Elementary leaves -/

/-- LEAF: elementary. The Section 4 sifted family is additive in the coefficient,
since it multiplies the coefficient by one fixed sifted indicator. -/
theorem leaf_sifted_add (c1 c2 : ℝ → ℕ → ℝ) (x : ℝ) (k : ℕ) :
    section4SiftedFamily (fun x k => c1 x k + c2 x k) x k =
      section4SiftedFamily c1 x k + section4SiftedFamily c2 x k := by
  simp only [section4SiftedFamily]
  ring

/-- LEAF: elementary. The tapered sifted family is additive in the coefficient, by
`leaf_sifted_add` and one distribution of the taper over the sum. -/
theorem leaf_tapered_sifted_add (c1 c2 : ℝ → ℕ → ℝ) (x : ℝ) (k : ℕ) :
    (⟨3 / 8, 1 / 2, by norm_num, by norm_num⟩ : ContDiffBump (9 / 8 : ℝ)) ((k : ℝ) / x) * section4SiftedFamily (fun x k => c1 x k + c2 x k) x k =
      (⟨3 / 8, 1 / 2, by norm_num, by norm_num⟩ : ContDiffBump (9 / 8 : ℝ)) ((k : ℝ) / x) * section4SiftedFamily c1 x k +
        (⟨3 / 8, 1 / 2, by norm_num, by norm_num⟩ : ContDiffBump (9 / 8 : ℝ)) ((k : ℝ) / x) * section4SiftedFamily c2 x k := by
  rw [leaf_sifted_add, mul_add]

/-- LEAF: given `Decomp312aSupplyAdd.meanValue41_add`. Display 4.1 is
additive over two tapered sifted families, for `ε` below the page 24 threshold. -/
theorem leaf_meanValue41_tapered_add {ε : ℝ} (hε : ε < 9 / 20) (c1 c2 : ℝ → ℕ → ℝ)
    (h1 : MeanValue41 ε (fun x k => (⟨3 / 8, 1 / 2, by norm_num, by norm_num⟩ : ContDiffBump (9 / 8 : ℝ)) ((k : ℝ) / x) * section4SiftedFamily c1 x k))
    (h2 : MeanValue41 ε (fun x k => (⟨3 / 8, 1 / 2, by norm_num, by norm_num⟩ : ContDiffBump (9 / 8 : ℝ)) ((k : ℝ) / x) * section4SiftedFamily c2 x k)) :
    MeanValue41 ε (fun x k =>
      (⟨3 / 8, 1 / 2, by norm_num, by norm_num⟩ : ContDiffBump (9 / 8 : ℝ)) ((k : ℝ) / x) *
        section4SiftedFamily (fun x k => c1 x k + c2 x k) x k) := by
  intro A hA
  obtain ⟨C1, X1, H1⟩ := h1 A hA
  obtain ⟨C2, X2, H2⟩ := h2 A hA
  have hd : (0.15 : ℝ) ≤ 0.45 - 2 * ε / 3 := by linarith
  refine ⟨C1 + C2, max (max X1 X2) (Real.exp 1000), fun x hx q hq hqx χ σ hσ => ?_⟩
  have hx1 : X1 ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hx
  have hx2 : X2 ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hx
  have hx3 : Real.exp 1000 ≤ x := le_trans (le_max_right _ _) hx
  have hxpos : 0 < x := lt_of_lt_of_le (Real.exp_pos _) hx3
  have hL : (1000 : ℝ) ≤ Real.log x := by
    have := Real.log_le_log (Real.exp_pos _) hx3
    simpa using this
  -- interval order
  have hab : Real.exp (Real.log x ^ (1 / 3 : ℝ)) ≤ x ^ (0.45 - 2 * ε / 3) := by
    rw [Real.rpow_def_of_pos hxpos]
    apply Real.exp_le_exp.mpr
    set L := Real.log x with hLdef
    set u := L ^ (1 / 3 : ℝ) with hu
    have hu0 : 0 ≤ u := Real.rpow_nonneg (by linarith) _
    have hu3 : u ^ 3 = L := by
      rw [hu, ← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
      norm_num
    have hu10 : 10 ≤ u := by
      by_contra hcon
      push Not at hcon
      nlinarith [sq_nonneg u, mul_nonneg hu0 hu0]
    nlinarith [mul_nonneg hu0 hu0]
  -- continuity of the integrands
  have hcont : ∀ c : ℝ → ℕ → ℝ, Continuous (fun t : ℝ =>
      ‖∑ k ∈ Finset.Ioc ⌊x / 2⌋₊ ⌊2 * x⌋₊,
        ((⟨3 / 8, 1 / 2, by norm_num, by norm_num⟩ : ContDiffBump (9 / 8 : ℝ)) ((k : ℝ) / x) * section4SiftedFamily c x k : ℝ) * χ (k : ZMod q) /
          (k : ℂ) ^ Thm4.half (σ * t)‖) := by
    intro c
    apply Continuous.norm
    apply continuous_finsetSum
    intro k hk
    have hk0 : (k : ℂ) ≠ 0 := by
      have := (Finset.mem_Ioc.mp hk).1
      exact_mod_cast (by omega : k ≠ 0)
    have hs : Continuous (fun t : ℝ => Thm4.half (σ * t)) := by
      unfold Thm4.half
      fun_prop
    have hp : Continuous (fun t : ℝ => (k : ℂ) ^ Thm4.half (σ * t)) :=
      hs.const_cpow (Or.inl hk0)
    exact continuous_const.div hp (fun t => by
      rw [Ne, Complex.cpow_eq_zero_iff]
      tauto)
  have hi1 := (hcont c1).intervalIntegrable (μ := MeasureTheory.volume) (Real.exp (Real.log x ^ (1 / 3 : ℝ))) (x ^ (0.45 - 2 * ε / 3))
  have hi2 := (hcont c2).intervalIntegrable (μ := MeasureTheory.volume) (Real.exp (Real.log x ^ (1 / 3 : ℝ))) (x ^ (0.45 - 2 * ε / 3))
  have hb1 := H1 x hx1 q hq hqx χ σ hσ
  have hb2 := H2 x hx2 q hq hqx χ σ hσ
  have hsum : (∫ t in (Real.exp (Real.log x ^ (1 / 3 : ℝ)))..(x ^ (0.45 - 2 * ε / 3)),
      ‖∑ k ∈ Finset.Ioc ⌊x / 2⌋₊ ⌊2 * x⌋₊,
        (((⟨3 / 8, 1 / 2, by norm_num, by norm_num⟩ : ContDiffBump (9 / 8 : ℝ)) ((k : ℝ) / x) *
          section4SiftedFamily (fun x k => c1 x k + c2 x k) x k : ℝ) : ℂ) * χ (k : ZMod q) /
          (k : ℂ) ^ Thm4.half (σ * t)‖) ≤
      (∫ t in (Real.exp (Real.log x ^ (1 / 3 : ℝ)))..(x ^ (0.45 - 2 * ε / 3)),
        ‖∑ k ∈ Finset.Ioc ⌊x / 2⌋₊ ⌊2 * x⌋₊,
          (((⟨3 / 8, 1 / 2, by norm_num, by norm_num⟩ : ContDiffBump (9 / 8 : ℝ)) ((k : ℝ) / x) * section4SiftedFamily c1 x k : ℝ) : ℂ) * χ (k : ZMod q) /
            (k : ℂ) ^ Thm4.half (σ * t)‖) +
      (∫ t in (Real.exp (Real.log x ^ (1 / 3 : ℝ)))..(x ^ (0.45 - 2 * ε / 3)),
        ‖∑ k ∈ Finset.Ioc ⌊x / 2⌋₊ ⌊2 * x⌋₊,
          (((⟨3 / 8, 1 / 2, by norm_num, by norm_num⟩ : ContDiffBump (9 / 8 : ℝ)) ((k : ℝ) / x) * section4SiftedFamily c2 x k : ℝ) : ℂ) * χ (k : ZMod q) /
            (k : ℂ) ^ Thm4.half (σ * t)‖) := by
    rw [← intervalIntegral.integral_add hi1 hi2]
    apply intervalIntegral.integral_mono_on hab
    · have : Continuous (fun t : ℝ =>
        ‖∑ k ∈ Finset.Ioc ⌊x / 2⌋₊ ⌊2 * x⌋₊,
          (((⟨3 / 8, 1 / 2, by norm_num, by norm_num⟩ : ContDiffBump (9 / 8 : ℝ)) ((k : ℝ) / x) * section4SiftedFamily (fun x k => c1 x k + c2 x k) x k : ℝ) : ℂ)
            * χ (k : ZMod q) / (k : ℂ) ^ Thm4.half (σ * t)‖) := hcont _
      exact this.intervalIntegrable (μ := MeasureTheory.volume) _ _
    · exact hi1.add hi2
    · intro t _
      have hk : ∀ k : ℕ, (((⟨3 / 8, 1 / 2, by norm_num, by norm_num⟩ : ContDiffBump (9 / 8 : ℝ)) ((k : ℝ) / x) *
          section4SiftedFamily (fun x k => c1 x k + c2 x k) x k : ℝ) : ℂ) * χ (k : ZMod q) /
            (k : ℂ) ^ Thm4.half (σ * t) =
          (((⟨3 / 8, 1 / 2, by norm_num, by norm_num⟩ : ContDiffBump (9 / 8 : ℝ)) ((k : ℝ) / x) * section4SiftedFamily c1 x k : ℝ) : ℂ) * χ (k : ZMod q) /
            (k : ℂ) ^ Thm4.half (σ * t) +
          (((⟨3 / 8, 1 / 2, by norm_num, by norm_num⟩ : ContDiffBump (9 / 8 : ℝ)) ((k : ℝ) / x) * section4SiftedFamily c2 x k : ℝ) : ℂ) * χ (k : ZMod q) /
            (k : ℂ) ^ Thm4.half (σ * t) := by
        intro k
        rw [leaf_tapered_sifted_add]
        push_cast
        ring
      simp only [hk, Finset.sum_add_distrib]
      exact norm_add_le _ _
  calc _ ≤ _ := hsum
    _ ≤ C1 * x ^ (1 / 2 : ℝ) * Real.log x ^ (-A) + C2 * x ^ (1 / 2 : ℝ) * Real.log x ^ (-A) :=
        add_le_add hb1 hb2
    _ = (C1 + C2) * x ^ (1 / 2 : ℝ) * Real.log x ^ (-A) := by ring

/-! ### The two analytic leaves of display 4.1 -/

/-- LEAF: analytic. P0069 page 24, display 4.1 for the tapered sifted family of the
prime indicator alone. This is the prime number theorem input of Lemmas 10 and 12 to 17
with the Perron contour of page 25, with no discarded region in it.
CONDITIONAL on the cited Theorem 4. -/
theorem leaf_meanValue41_tapered_prime (h4 : Thm4.Theorem4Paper) {ε : ℝ} (hε : 0 < ε)
    (hε10 : ε ≤ 1 / 10) :
    MeanValue41 ε (fun x k =>
      (⟨3 / 8, 1 / 2, by norm_num, by norm_num⟩ : ContDiffBump (9 / 8 : ℝ)) ((k : ℝ) / x) *
        section4SiftedFamily (fun _ k => primeWeight k) x k) := by
  sorry

/-- LEAF: analytic. P0069 page 41, display 4.1 for the tapered sifted family of the
page 41 rough excess, the part of rho of k that is not a prime. On the interval I1 this
excess is supported on numbers with a square factor or a small prime factor below the
page 41 cutoff, so it is the small term of the final identity.
CONDITIONAL on the cited Theorem 4. -/
theorem leaf_meanValue41_tapered_rough (h4 : Thm4.Theorem4Paper) {ε : ℝ} (hε : 0 < ε)
    (hε10 : ε ≤ 1 / 10) :
    MeanValue41 ε (fun x k =>
      (⟨3 / 8, 1 / 2, by norm_num, by norm_num⟩ : ContDiffBump (9 / 8 : ℝ)) ((k : ℝ) / x) *
        section4SiftedFamily
          (fun x k => if k = 0 then 0 else (1 - primeWeight k) * lowerRho x k) x k) := by
  sorry

/-- Private copy of the parent helper, used by the packaging leaf. -/
theorem t131_referenceDensity_zero_qz84 : ReferenceDensity 0 (fun _ _ => 0) := by
  intro A _
  refine ⟨0, 0, fun x _ q _ _ χ => ?_⟩
  simp [referenceAverage]

/-! ### The packaging leaf -/

/-- LEAF: packaging. P0069 pages 41 and 42. Given display 4.1 for the tapered sifted
family of the prime indicator plus the page 41 excess, the kept family of
`leaf_upper_kept_construction` exists with empty discarded C5 and C7 data, so the two
discarded sums vanish and the seven dimensional density is zero. The parent file proves
exactly this statement as its private `t131_kept_construction_of_prime_meanValue`, which
no other module can name, so it is restated here as a leaf. -/
theorem leaf_kept_construction_of_prime_meanValue (h4 : Thm4.Theorem4Paper) (ε : ℝ)
    (hε : 0 < ε) (hε10 : ε ≤ 1 / 10)
    (hmv : MeanValue41 ε (fun x k =>
      (⟨3 / 8, 1 / 2, by norm_num, by norm_num⟩ : ContDiffBump (9 / 8 : ℝ)) ((k : ℝ) / x) *
      section4SiftedFamily (fun x k => primeWeight k +
        (if k = 0 then 0 else (1 - primeWeight k) * lowerRho x k)) x k)) :
    ∃ (D5 : Fin 12 → (Fin 5 → ℝ) → Prop) (D7 : (Fin 7 → ℝ) → Prop)
      (z7 : (Fin 8 → ℕ) → Fin 8 → ℝ),
      (∀ r, (∀ α, D5 r α → α ∈ {α : Fin 5 → ℝ | α 0 ≤ α 1 ∧ α 1 ≤ α 2 ∧ α 2 ≤ α 3 ∧ α 3 ≤ α 4 ∧ α 4 ≤ 1 - ∑ i, α i ∧ 1 - ∑ i, α i < 0.18 ∧ 0.46 ≤ α 0 + α 1 + α 2 ∧ α 0 + α 1 + α 2 ≤ 0.5}) ∧
        ∃ (m : ℕ) (a : Fin m → Fin 5 → ℝ) (b : Fin m → ℝ),
          ∀ α, D5 r α ↔ ∀ l, ∑ i, a l i * α i ≤ b l) ∧
      (∃ C : ℝ, ∀ x k, |buchstabSum 7 D7 z7 x k| ≤ C * ((k.divisors.card : ℕ) : ℝ)) ∧
      (∃ v7 : ℝ, 0 ≤ v7 ∧ v7 < 7 / 10 ^ 5 ∧
        ReferenceDensity v7 (section4SiftedFamily (fun x k => -buchstabSum 7 D7 z7 x k))) ∧
      MeanValue41 ε (fun x k =>
        (⟨3 / 8, 1 / 2, by norm_num, by norm_num⟩ : ContDiffBump (9 / 8 : ℝ)) ((k : ℝ) / x) *
        section4SiftedFamily (fun x k => primeWeight k +
          ((if k = 0 then 0 else (1 - primeWeight k) * lowerRho x k) +
            ((∑ r, -buchstabSum 5 (D5 r) (fun (n : Fin 6 → ℕ) (i : Fin 6) => if i = Fin.last 5 then ((n 4 : ℕ) : ℝ) else ((n i : ℕ) : ℝ)) x k) + -buchstabSum 7 D7 z7 x k))) x k) := by
  let D5 : Fin 12 → (Fin 5 → ℝ) → Prop := fun _ α =>
    ∀ l : Fin 1, ∑ i, (fun _ _ => (0 : ℝ)) l i * α i ≤ (fun _ => (-1 : ℝ)) l
  let D7 : (Fin 7 → ℝ) → Prop := fun _ => False
  let z7 : (Fin 8 → ℕ) → Fin 8 → ℝ := fun _ _ => 0
  have h5zero : ∀ (r : Fin 12) (x : ℝ) (k : ℕ), buchstabSum 5 (D5 r) (fun (n : Fin 6 → ℕ) (i : Fin 6) => if i = Fin.last 5 then ((n 4 : ℕ) : ℝ) else ((n i : ℕ) : ℝ)) x k = 0 := by
    intro r x k
    unfold buchstabSum
    rw [Finset.sum_filter]
    apply Finset.sum_eq_zero
    intro n _
    rw [if_neg]
    intro h
    exact absurd (h.2 0) (by norm_num)
  have h7zero : ∀ (x : ℝ) (k : ℕ), buchstabSum 7 D7 z7 x k = 0 := by
    intro x k
    unfold buchstabSum
    rw [Finset.sum_filter]
    apply Finset.sum_eq_zero
    intro n _
    rw [if_neg]
    intro h
    exact h.2
  refine ⟨D5, D7, z7, ?_, ?_, ?_, ?_⟩
  · intro r
    refine ⟨?_, ⟨1, fun _ _ => (0 : ℝ), fun _ => (-1 : ℝ), fun α => Iff.rfl⟩⟩
    intro α hα
    exact absurd (hα 0) (by norm_num)
  · refine ⟨1, fun x k => ?_⟩
    rw [h7zero x k, abs_zero]
    have hnn : (0 : ℝ) ≤ ((k.divisors.card : ℕ) : ℝ) := Nat.cast_nonneg _
    linarith
  · refine ⟨0, le_rfl, by norm_num, ?_⟩
    have hfam : section4SiftedFamily (fun x k => -buchstabSum 7 D7 z7 x k) = fun _ _ => 0 := by
      funext x k
      simp only [section4SiftedFamily]
      rw [h7zero x k]
      ring
    rw [hfam]
    exact t131_referenceDensity_zero_qz84
  · have hsum0 : (fun x k => primeWeight k +
        ((if k = 0 then 0 else (1 - primeWeight k) * lowerRho x k) +
          ((∑ r, -buchstabSum 5 (D5 r) (fun (n : Fin 6 → ℕ) (i : Fin 6) => if i = Fin.last 5 then ((n 4 : ℕ) : ℝ) else ((n i : ℕ) : ℝ)) x k) + -buchstabSum 7 D7 z7 x k))) =
        (fun x k => primeWeight k +
          (if k = 0 then 0 else (1 - primeWeight k) * lowerRho x k)) := by
      funext x k
      have h1 : (∑ r : Fin 12, -buchstabSum 5 (D5 r) (fun (n : Fin 6 → ℕ) (i : Fin 6) => if i = Fin.last 5 then ((n 4 : ℕ) : ℝ) else ((n i : ℕ) : ℝ)) x k) = 0 := by
        apply Finset.sum_eq_zero
        intro r _
        rw [h5zero r x k]
        ring
      rw [h1, h7zero x k]
      ring
    simp only [hsum0]
    exact hmv

/-! ### Assembly, no sorry of its own -/

/-- The parent step `T131DiscardedSplit1208.leaf_upper_kept_construction`, assembled
from the leaves above.
CONDITIONAL on the open leaves above. -/
theorem leaf_upper_kept_construction (h4 : Thm4.Theorem4Paper) (ε : ℝ) (hε : 0 < ε)
    (hε10 : ε ≤ 1 / 10) :
    ∃ (D5 : Fin 12 → (Fin 5 → ℝ) → Prop) (D7 : (Fin 7 → ℝ) → Prop)
      (z7 : (Fin 8 → ℕ) → Fin 8 → ℝ),
      (∀ r, (∀ α, D5 r α → α ∈ {α : Fin 5 → ℝ | α 0 ≤ α 1 ∧ α 1 ≤ α 2 ∧ α 2 ≤ α 3 ∧ α 3 ≤ α 4 ∧ α 4 ≤ 1 - ∑ i, α i ∧ 1 - ∑ i, α i < 0.18 ∧ 0.46 ≤ α 0 + α 1 + α 2 ∧ α 0 + α 1 + α 2 ≤ 0.5}) ∧
        ∃ (m : ℕ) (a : Fin m → Fin 5 → ℝ) (b : Fin m → ℝ),
          ∀ α, D5 r α ↔ ∀ l, ∑ i, a l i * α i ≤ b l) ∧
      (∃ C : ℝ, ∀ x k, |buchstabSum 7 D7 z7 x k| ≤ C * ((k.divisors.card : ℕ) : ℝ)) ∧
      (∃ v7 : ℝ, 0 ≤ v7 ∧ v7 < 7 / 10 ^ 5 ∧
        ReferenceDensity v7 (section4SiftedFamily (fun x k => -buchstabSum 7 D7 z7 x k))) ∧
      MeanValue41 ε (fun x k =>
        (⟨3 / 8, 1 / 2, by norm_num, by norm_num⟩ : ContDiffBump (9 / 8 : ℝ)) ((k : ℝ) / x) *
        section4SiftedFamily (fun x k => primeWeight k +
          ((if k = 0 then 0 else (1 - primeWeight k) * lowerRho x k) +
            ((∑ r, -buchstabSum 5 (D5 r) (fun (n : Fin 6 → ℕ) (i : Fin 6) => if i = Fin.last 5 then ((n 4 : ℕ) : ℝ) else ((n i : ℕ) : ℝ)) x k) + -buchstabSum 7 D7 z7 x k))) x k) := by
  have hεsmall : ε < 9 / 20 := lt_of_le_of_lt hε10 (by norm_num)
  have hmv : MeanValue41 ε (fun x k =>
      (⟨3 / 8, 1 / 2, by norm_num, by norm_num⟩ : ContDiffBump (9 / 8 : ℝ)) ((k : ℝ) / x) *
        section4SiftedFamily (fun x k => primeWeight k +
          (if k = 0 then 0 else (1 - primeWeight k) * lowerRho x k)) x k) :=
    leaf_meanValue41_tapered_add hεsmall _ _
      (leaf_meanValue41_tapered_prime h4 hε hε10)
      (leaf_meanValue41_tapered_rough h4 hε hε10)
  exact leaf_kept_construction_of_prime_meanValue h4 ε hε hε10 hmv

/-- Statement check. The assembled theorem has exactly the statement of the parent
step, so it can replace it. -/
example : type_of% LeanLab.BHP1997.T131DiscardedSplit1208.leaf_upper_kept_construction :=
  @leaf_upper_kept_construction

end LeanLab.FX.P21.UpperKeptConstruction
