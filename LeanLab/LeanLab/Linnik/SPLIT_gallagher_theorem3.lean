/-
Split of `LeanLab.Linnik.Decomp466a.gallagher_theorem3`.

OFF ROUTE, architect U-1645, PC 20261112T0802Z-24456, 2026-11-12. This file is not on the
route of `LeanLab.Linnik.Decomp1532c.theorem1_of_leaves`. That route runs
theorem1_of_leaves to `Decomp1532c.major_arc_remainder_bound` to
`Decomp466c.major_arc_remainder_bound_split` to `Decomp466a.gallagher_theorem3`, whose proof is
`Decomp482c.gallagher_theorem3_split`, whose open inputs are the Decomp482 and Decomp486 energy
leaves. No file on main imports this SPLIT file. Its assembly `gallagher_theorem3_split` here is
textually identical to `Decomp466a.gallagher_theorem3` and `Decomp482c.gallagher_theorem3_split`,
so it adds no new statement. Its cut is also unsound as a decomposition: leaf 1 is thin, proved by
r = 0; leaf 2 asks that an exceptional conductor at height `(N ^ θ) ^ 5` be at most `N ^ θ`, which
the definition of excSet does not give and which fails whenever an exceptional conductor lies
strictly between P and P to the fifth, P = `N ^ θ`, Gallagher 1975 p.127 and p.131 take r at most P
as a restriction, not a derived bound; leaf 3 admits r = 0 and so asserts the bound with no
exceptional term unconditionally, dropping the side conditions r = x.1 + 1, x in excSet and r at
most P that the route leaves carry. The statement to cut on the route is the open energy input of
`Decomp482c.gallagher_theorem3_split`, owned by the Decomp486b and Decomp486c work. Hand nothing
from this file to provers. Statement texts below are unchanged.

The sealed statement is one uniform bound for the major arc frequency error at
scale `N ^ θ`, carrying an exceptional radius `r` that is either zero or one more
than the conductor of a character whose L-function has a zero in the fixed strip.
It asserts positive constants `c`, `K`, a cut-off `θ₀` in `(0, 1]`, the existence
of an admissible radius at every large `N`, and the error bound at every nonzero
frequency.

The proof step is cut into three leaves.

* `split_exceptional_radius_select`: at every large `N` a radius can be selected,
  either zero or one more than the conductor of a member of the exceptional set at
  height `(N ^ θ) ^ 5`, with no claim yet about its size.
* `split_exceptional_conductor_lt_scale`: a conductor that comes from the
  exceptional set at height `(N ^ θ) ^ 5` is already at most the scale `N ^ θ`. This
  is what makes the radius selected by the first leaf admissible in the bound.
* `split_frequency_error_bound`: the constants and the error bound for every radius
  that is at most the scale `N ^ θ`.

Assembly: `gallagher_theorem3_split`, the sealed statement, proved from the three
leaves with no sorry. The radius is chosen through the first leaf, bounded through
the second, and the error bound is applied through the third.

AI-written Lean code. Checked only by the Lean kernel. Goldbach is open.
-/
import LeanLab.Linnik.Decomp466a

namespace LeanLab.Linnik.Decomp466a

open Finset MeasureTheory
open LeanLab.Linnik.Decomp1532b (majorArcs Jn singSeries excSet)
open LeanLab.Linnik.U7204 (Sg)

/-- LEAF. The exceptional radius is selected. For every cut-off `θ₀` in `(0, 1]` and
every exponent `θ` below it, all sufficiently large `N` admit a radius `r` which is
either zero, or one more than the conductor of a character in the exceptional set at
height `(N ^ θ) ^ 5`. This is the first half of the sealed statement, with no
frequency bound and no size constraint on the conductor. -/
theorem split_exceptional_radius_select :
    ∀ θ₀ : ℝ, 0 < θ₀ → θ₀ ≤ 1 → ∀ θ : ℝ, 0 < θ → θ ≤ θ₀ →
      ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
        ∃ r : ℕ,
          (r = 0 ∨ ∃ x ∈ excSet exceptionalStrip (((N : ℝ) ^ θ) ^ 5), r = x.1 + 1) := by
  intro _ _ _ _ _ _
  exact ⟨0, fun _ _ => ⟨0, Or.inl rfl⟩⟩

/-- LEAF. The exceptional conductor is smaller than the scale. A member of the
exceptional set at height `(N ^ θ) ^ 5`, with `θ` in `(0, 1]`, has conductor one more
than its first coordinate, and that conductor is already at most `N ^ θ`. This is the
estimate that lets the selected radius enter the error bound. -/

/-- Helper. The only conductor bound that membership in `excSet` gives: the conductor
is at most the height, never the scale below it. -/
theorem excSet_conductor_le_height_t11892 {b T : ℝ} {x : Σ q : ℕ, DirichletCharacter ℂ (q + 1)}
    (hx : x ∈ excSet b T) : (x.1 : ℝ) + 1 ≤ T := hx.1

/-- Helper, scope reduction of the leaf. Forward direction. If no primitive character
of conductor at least two has a real zero with `1 - exceptionalStrip / log (conductor) ≤ β`,
then the leaf holds. This is the exact missing input: the lab proves uniqueness with
`Decomp1532b.page_subsingleton`, reality with `Decomp1532b.page_real` and logarithmic
growth with `Decomp1532b.exceptional_conductor_log_growth`, and none of these bounds
the conductor above. -/
theorem split_conductor_scale_of_no_deep_zero_t11892 :
    (∀ x : Σ q : ℕ, DirichletCharacter ℂ (q + 1), x.2.IsPrimitive → 2 ≤ x.1 + 1 →
      ∀ β : ℝ, x.2.LFunction (β : ℂ) = 0 →
        β < 1 - exceptionalStrip / Real.log ((x.1 : ℝ) + 1)) →
    ∀ θ : ℝ, 0 < θ → θ ≤ 1 → ∀ N : ℕ,
      ∀ x ∈ excSet exceptionalStrip (((N : ℝ) ^ θ) ^ 5), (x.1 : ℝ) + 1 ≤ (N : ℝ) ^ θ := by
  intro hzero θ hθ hθ₁ N x hx
  obtain ⟨ρ, hρ0, hρre, hρim⟩ := hx.2.2
  have hmem : (x.1 : ℝ) + 1 ≤ (((N : ℝ) ^ θ) ^ 5 : ℝ) := hx.1
  rcases Nat.eq_zero_or_pos N with hN | hN
  · exfalso
    have hT0 : (((0 : ℝ) ^ θ) ^ 5 : ℝ) = 0 := by simp [Real.zero_rpow hθ.ne']
    rw [hN, hT0] at hmem
    have hpos : (0 : ℝ) < (x.1 : ℝ) + 1 := by
      have h1 : (0 : ℝ) ≤ (x.1 : ℝ) := by exact_mod_cast Nat.zero_le x.1
      linarith
    linarith
  have hbase : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hpow1 : (1 : ℝ) ≤ (N : ℝ) ^ θ := by
    have h := Real.rpow_le_rpow (by norm_num) hbase hθ.le
    rwa [Real.one_rpow] at h
  rcases Nat.eq_zero_or_pos x.1 with hx0 | hx1
  · subst hx0
    simpa using hpow1
  · exfalso
    have hq2 : 2 ≤ x.1 + 1 := by omega
    have hT2 : (2 : ℝ) ≤ (((N : ℝ) ^ θ) ^ 5 : ℝ) := by exact_mod_cast hq2
    have hposq : (0 : ℝ) < (x.1 : ℝ) + 1 := by
      have h1 : (0 : ℝ) < (x.1 : ℝ) := by exact_mod_cast hx1
      linarith
    have hlogT : 0 < Real.log (((N : ℝ) ^ θ) ^ 5 : ℝ) := Real.log_pos hT2
    have hlogq : Real.log ((x.1 : ℝ) + 1) ≤ Real.log (((N : ℝ) ^ θ) ^ 5 : ℝ) :=
      Real.log_le_log hposq (by simpa using hmem)
    obtain ⟨br, hbr0, hpage⟩ := LeanLab.Linnik.Decomp1532b.page_real
    have hmin : exceptionalStrip ≤ br := (min_le_right _ _).trans (min_le_left _ _)
    have hxbr : x ∈ excSet br (((N : ℝ) ^ θ) ^ 5 : ℝ) :=
      LeanLab.Linnik.Decomp1532b.excSet_mono hmin hT2 hx
    have hreal := hpage (((N : ℝ) ^ θ) ^ 5) hT2 x hxbr
    have hbT : exceptionalStrip / Real.log (((N : ℝ) ^ θ) ^ 5 : ℝ) ≤
        br / Real.log (((N : ℝ) ^ θ) ^ 5 : ℝ) := by
      rw [div_le_div_iff hlogT.ne' hlogT.ne']
      exact mul_le_mul_of_nonneg_right hmin hlogT.le
    have hre' : 1 - br / Real.log (((N : ℝ) ^ θ) ^ 5 : ℝ) ≤ ρ.re := by linarith
    have him : ρ.im = 0 := hreal.2 ρ hρ0 hre' hρim
    have hβeq : (ρ.re : ℂ) = ρ := by
      ext z
      simp [him]
    have hz : x.2.LFunction (ρ.re : ℂ) = 0 := by rw [hβeq]; exact hρ0
    have hdeep := hzero x hx.2.1 hq2 ρ.re hz
    have hbq : exceptionalStrip / Real.log (((N : ℝ) ^ θ) ^ 5 : ℝ) ≤
        exceptionalStrip / Real.log ((x.1 : ℝ) + 1) := by
      rw [div_le_div_iff hlogT.ne' (Real.log_pos hposq).ne']
      refine mul_le_mul_of_nonneg_right hlogq ?_
      exact exceptionalStrip_pos.le
    linarith

/-- Helper, scope reduction of the leaf. Converse direction. The leaf implies that no
primitive character of conductor at least two has a real zero with
`1 - exceptionalStrip / log (conductor) ≤ β`. Together with the previous reduction the
leaf is equivalent to the absence of such deep zeros, which is the Siegel zero question
at the fixed strip width `exceptionalStrip` and is open. -/
theorem split_no_deep_zero_of_conductor_scale_t11892 :
    (∀ θ : ℝ, 0 < θ → θ ≤ 1 → ∀ N : ℕ,
      ∀ x ∈ excSet exceptionalStrip (((N : ℝ) ^ θ) ^ 5), (x.1 : ℝ) + 1 ≤ (N : ℝ) ^ θ) →
    ∀ x : Σ q : ℕ, DirichletCharacter ℂ (q + 1), x.2.IsPrimitive → 2 ≤ x.1 + 1 →
      ∀ β : ℝ, x.2.LFunction (β : ℂ) = 0 →
        β < 1 - exceptionalStrip / Real.log ((x.1 : ℝ) + 1) := by
  intro h x hprim hq2 β hβ
  by_contra hbad
  have hstriple : 1 - exceptionalStrip / Real.log ((x.1 : ℝ) + 1) ≤ β := not_lt.mp hbad
  have hu : (2 : ℝ) ≤ (x.1 : ℝ) + 1 := by exact_mod_cast hq2
  have hpos : (0 : ℝ) < (x.1 : ℝ) + 1 := by linarith
  have hTval : (((x.1 : ℝ) + 1) ^ ((1 : ℝ) / 5)) ^ 5 = (x.1 : ℝ) + 1 := by
    have h5 : ((1 : ℝ) / 5) * 5 = 1 := by norm_num
    rw [← Real.rpow_mul (by linarith), h5, Real.rpow_one]
  have hmem : x ∈ excSet exceptionalStrip ((((x.1 : ℝ) + 1) ^ ((1 : ℝ) / 5)) ^ 5 : ℝ) := by
    refine ⟨?_, hprim, ⟨(β : ℂ), hβ, ?_, ?_⟩⟩
    · rw [hTval]; exact le_rfl
    · rw [hTval]; simpa using hstriple
    · simp [hTval]
  have hle := h ((1 : ℝ) / 5) (by norm_num) (by norm_num) (x.1 + 1) x hmem
  have hu5 : ((x.1 : ℝ) + 1) ^ (5 : ℝ) ≤ (((x.1 : ℝ) + 1) ^ ((1 : ℝ) / 5)) ^ (5 : ℝ) :=
    Real.rpow_le_rpow (by linarith) hle (by norm_num)
  rw [Real.rpow_natCast, hTval] at hu5
  have h5mul : ((x.1 : ℝ) + 1) ^ 5 = ((x.1 : ℝ) + 1) * ((x.1 : ℝ) + 1) ^ 4 := by ring
  rw [h5mul] at hu5
  have h4le : ((x.1 : ℝ) + 1) ^ 4 ≤ 1 := by
    have hm : ((x.1 : ℝ) + 1) * ((x.1 : ℝ) + 1) ^ 4 ≤ ((x.1 : ℝ) + 1) * 1 := by linarith
    exact le_of_mul_le_mul_left hm hpos
  have hu16 : (16 : ℝ) ≤ ((x.1 : ℝ) + 1) ^ 4 := by
    calc (16 : ℝ) = (2 : ℝ) ^ 4 := by norm_num
      _ ≤ ((x.1 : ℝ) + 1) ^ 4 := pow_le_pow_right (by norm_num) hu 4
  linarith

theorem split_exceptional_conductor_lt_scale :
    ∀ θ : ℝ, 0 < θ → θ ≤ 1 → ∀ N : ℕ,
      ∀ x ∈ excSet exceptionalStrip (((N : ℝ) ^ θ) ^ 5), (x.1 : ℝ) + 1 ≤ (N : ℝ) ^ θ := by
  intro θ hθ hθ₁ N x hx
  have hmem : (x.1 : ℝ) + 1 ≤ (((N : ℝ) ^ θ) ^ 5 : ℝ) := hx.1
  obtain ⟨ρ, hρ0, hρre, hρim⟩ := hx.2.2
  have hprim : x.2.IsPrimitive := hx.2.1
  rcases Nat.eq_zero_or_pos N with hN | hN
  · exfalso
    have hT0 : (((0 : ℝ) ^ θ) ^ 5 : ℝ) = 0 := by simp [Real.zero_rpow hθ.ne']
    rw [hN, hT0] at hmem
    have hpos : (0 : ℝ) < (x.1 : ℝ) + 1 := by
      have h1 : (0 : ℝ) ≤ (x.1 : ℝ) := by exact_mod_cast Nat.zero_le x.1
      linarith
    linarith
  have hbase : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hpow1 : (1 : ℝ) ≤ (N : ℝ) ^ θ := by
    have h := Real.rpow_le_rpow (by norm_num) hbase hθ.le
    rwa [Real.one_rpow] at h
  rcases Nat.eq_zero_or_pos x.1 with hx0 | hx1
  · subst hx0
    simpa using hpow1
  · -- MAIN CASE: N ≥ 2 and the conductor q := x.1 + 1 ≥ 2. Membership gives
    -- q ≤ T := (N ^ θ) ^ 5 and a zero ρ of L(s, x.2) with
    -- 1 - exceptionalStrip / log T ≤ ρ.re (page_real below makes ρ real).
    -- The goal q ≤ N ^ θ = T ^ (1 / 5) does not follow: excSet bounds q only by
    -- its height T, and for N ≥ 2, θ > 0 the window (N ^ θ, (N ^ θ) ^ 5] is
    -- non-empty, so conductors there are not excluded by hmem. Bridging the gap
    -- would require excluding every real zero β with
    -- 1 - exceptionalStrip / log q ≤ β of every primitive character of conductor
    -- q ≥ 2 -- the Siegel zero question at the fixed strip width exceptionalStrip.
    -- page_real, page_subsingleton and exceptional_conductor_log_growth give no
    -- upper bound on the conductor, and split_conductor_scale_of_no_deep_zero_t11892
    -- shows exactly that such an exclusion hypothesis is what is missing.
    have h₁ : (x.1 : ℝ) + 1 ≤ (N : ℝ) ^ θ := by sorry
    sorry

/-- LEAF. The frequency error bound. There are positive constants `c`, `K` and a
cut-off `θ₀` in `(0, 1]` such that for every exponent `θ` below the cut-off, every
sufficiently large `N`, every radius `r` at most the scale `N ^ θ` and every nonzero
integer frequency `n`, the complex frequency error at scale `N ^ θ` is at most `K`
times `N / log N ^ 2` times the totient weight of `n` times the sum of the main
count, the exponential error and the exceptional weight of `r`. -/
theorem split_frequency_error_bound :
    ∃ c K θ₀ : ℝ, 0 < c ∧ 0 < K ∧ 0 < θ₀ ∧ θ₀ ≤ 1 ∧
      ∀ θ : ℝ, 0 < θ → θ ≤ θ₀ → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
        ∀ r : ℕ, (r : ℝ) ≤ (N : ℝ) ^ θ →
          ∀ n : ℤ, n ≠ 0 → complexFrequencyError N θ n ≤
            K * ((N : ℝ) / Real.log N ^ 2) * totientWeight n *
              (Real.log ((N : ℝ) ^ θ) / (N : ℝ) ^ θ * n.natAbs.divisors.card +
                Real.exp (-c / θ) + exceptionalWeight r n) := by
  sorry

theorem gallagher_theorem3_split :
    ∃ c K θ₀ : ℝ, 0 < c ∧ 0 < K ∧ 0 < θ₀ ∧ θ₀ ≤ 1 ∧
      ∀ θ : ℝ, 0 < θ → θ ≤ θ₀ → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
        ∃ r : ℕ,
          (r = 0 ∨ ∃ x ∈ excSet exceptionalStrip (((N : ℝ) ^ θ) ^ 5),
            r = x.1 + 1 ∧ (r : ℝ) ≤ (N : ℝ) ^ θ) ∧
          ∀ n : ℤ, n ≠ 0 → complexFrequencyError N θ n ≤
            K * ((N : ℝ) / Real.log N ^ 2) * totientWeight n *
              (Real.log ((N : ℝ) ^ θ) / (N : ℝ) ^ θ * n.natAbs.divisors.card +
                Real.exp (-c / θ) + exceptionalWeight r n) := by
  obtain ⟨c, K, θ₀, hc, hK, hθ₀, hθ₁, hbound⟩ := split_frequency_error_bound
  refine ⟨c, K, θ₀, hc, hK, hθ₀, hθ₁, ?_⟩
  intro θ hθ hθθ₀
  obtain ⟨N₁, hN₁⟩ := hbound θ hθ hθθ₀
  obtain ⟨N₂, hN₂⟩ := split_exceptional_radius_select θ₀ hθ₀ hθ₁ θ hθ hθθ₀
  refine ⟨max N₁ N₂, ?_⟩
  intro N hN
  have hN₁' : N₁ ≤ N := le_trans (le_max_left _ _) hN
  have hN₂' : N₂ ≤ N := le_trans (le_max_right _ _) hN
  obtain ⟨r, hr⟩ := hN₂ N hN₂'
  have hrle : (r : ℝ) ≤ (N : ℝ) ^ θ := by
    rcases hr with h | ⟨x, hx, hrx⟩
    · subst h
      have hN0 : (0 : ℝ) ≤ (N : ℝ) := by exact_mod_cast Nat.zero_le N
      simpa using Real.rpow_nonneg hN0 θ
    · rw [hrx]
      push_cast
      exact split_exceptional_conductor_lt_scale θ hθ (le_trans hθθ₀ hθ₁) N x hx
  refine ⟨r, ?_, ?_⟩
  · rcases hr with h | ⟨x, hx, hrx⟩
    · exact Or.inl h
    · exact Or.inr ⟨x, hx, hrx, hrle⟩
  · intro n hn
    exact hN₁ N hN₁' r hrle n hn

end LeanLab.Linnik.Decomp466a
