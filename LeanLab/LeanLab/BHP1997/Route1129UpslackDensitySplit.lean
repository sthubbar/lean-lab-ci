/-
P0069 Baker Harman Pintz 1997, Section 5, page 53. A split of the OPEN leaf
`upslack_raw_local_density` of Prep1121UpslackRoute along the four terms of the page 53 display
b1 = g - h + j - kept part of k. Each term gets its own local density profile from the prime number
theorem, four LEAF statements; two more LEAF statements say that ANY Lipschitz profile matching
the prefix sums of the raw weight is eventually at most v1 plus eta on J, the page 53 display for
v1, and eventually at least a positive constant on J, because b1 is at least the indicator of the
primes. The assembly adds the four profiles, applies the two limit leaves to the sum, and resets
the profile to the positive constant outside the range where the limit leaves speak, which gives
the lower bound for every x and m that the unit asks for.
New file, no new definition, the unit statement is untouched and not used.

CORRECTION 2026-11-29, after review. This is an ALTERNATIVE split, by the four terms g, h, j,
kept. The unit was already split on 2026-11-24, burst-20261124 unit S4-22, in the file
SPLIT_upslack_raw_local_density.lean, whose assembly is `upslack_raw_local_density_of_leaves`;
on main that split has ONE open leaf, `upslack_deleted_density`, its other leaf
`upslack_rough_c4_density` being proved. This file has six open leaves, so it does NOT reduce the
open leaf count of the unit. It is offered as an alternative route only and the gate may decline
it. Its assembly is named `upslack_raw_local_density_of_term_leaves` so that both files can be
imported together. The reviewer also found that the leaf `upslack_density_limit_lower` looks
provable now, from the four term identity `upper_rough_four_term` and the prime number theorem
in intervals; that proof is not done here.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.BHP1997.Prep1121UpslackRoute

namespace LeanLab.BHP1997.DecompC165d
open Classical Complex Decomp132 DecompC165b

/-- LEAF: P0069 page 53, "from the prime number theorem", for the first term g_m = psi(m, Y^c1)
of the four term display. The numbers in J with no prime factor below `Y^c1` have a local density
profile over `log Y` that varies by at most `K / Y` per unit step on J, with prefix sums matched up
to `O(Y L^-A)` for every `A`. Buchstab iteration of the prime number theorem with error term
`Y exp(-eps L^(1/2))`. MEDIUM. -/
theorem upslack_density_term_g {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) :
    ∃ (D : ℝ → ℕ → ℝ) (K : ℝ),
      (∀ x : ℝ, ∀ m ∈ rightInterval ε x, ∀ m' ∈ rightInterval ε x,
        |D x m - D x m'| ≤ K * |(m : ℝ) - m'| / x ^ (11 / 20 + ε)) ∧
      (∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ t : ℝ, t ≤ 2 * x ^ (11 / 20 + ε) →
        |∑ m ∈ (rightInterval ε x).filter (fun m : ℕ => (m : ℝ) ≤ t),
          (upperG ε (x ^ (11 / 20 + ε)) m - D x m / Real.log (x ^ (11 / 20 + ε)))| ≤
            C * x ^ (11 / 20 + ε) * Real.log x ^ (-A)) := by
  sorry

/-- LEAF: P0069 page 53, "from the prime number theorem", for the second term h_m, the sum over
p1 n2 = m with `Y^c1 <= p1 < Y^c4` of psi(n2, Y^c1). Same shape as the leaf for g: a local density
profile over `log Y`, Lipschitz with constant `K / Y` on J, prefix sums matched up to `O(Y L^-A)`.
HARD. -/
theorem upslack_density_term_h {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) :
    ∃ (D : ℝ → ℕ → ℝ) (K : ℝ),
      (∀ x : ℝ, ∀ m ∈ rightInterval ε x, ∀ m' ∈ rightInterval ε x,
        |D x m - D x m'| ≤ K * |(m : ℝ) - m'| / x ^ (11 / 20 + ε)) ∧
      (∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ t : ℝ, t ≤ 2 * x ^ (11 / 20 + ε) →
        |∑ m ∈ (rightInterval ε x).filter (fun m : ℕ => (m : ℝ) ≤ t),
          (upperH ε (x ^ (11 / 20 + ε)) m - D x m / Real.log (x ^ (11 / 20 + ε)))| ≤
            C * x ^ (11 / 20 + ε) * Real.log x ^ (-A)) := by
  sorry

/-- LEAF: P0069 page 53, "from the prime number theorem", for the third term j_m, the sum over
p1 p2 n3 = m with `Y^c1 <= p2 < p1 < Y^c4` of psi(n3, Y^c1). Same shape as the leaf for g. HARD. -/
theorem upslack_density_term_j {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) :
    ∃ (D : ℝ → ℕ → ℝ) (K : ℝ),
      (∀ x : ℝ, ∀ m ∈ rightInterval ε x, ∀ m' ∈ rightInterval ε x,
        |D x m - D x m'| ≤ K * |(m : ℝ) - m'| / x ^ (11 / 20 + ε)) ∧
      (∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ t : ℝ, t ≤ 2 * x ^ (11 / 20 + ε) →
        |∑ m ∈ (rightInterval ε x).filter (fun m : ℕ => (m : ℝ) ≤ t),
          (upperJ ε (x ^ (11 / 20 + ε)) m - D x m / Real.log (x ^ (11 / 20 + ε)))| ≤
            C * x ^ (11 / 20 + ε) * Real.log x ^ (-A)) := by
  sorry

/-- LEAF: P0069 page 53, "from the prime number theorem", for the kept part of the fourth term
k_m, the sum over p1 p2 p3 n4 = m with `Y^c1 <= p3 < p2 < p1 < Y^c4` and exponents in the region
where Lemma 33 applies, of psi(n4, p3). Same shape as the leaf for g; the region is cut out by
conditions on `log p_i / log Y` only, so the profile is still Lipschitz in m. HARD. -/
theorem upslack_density_term_kept {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) :
    ∃ (D : ℝ → ℕ → ℝ) (K : ℝ),
      (∀ x : ℝ, ∀ m ∈ rightInterval ε x, ∀ m' ∈ rightInterval ε x,
        |D x m - D x m'| ≤ K * |(m : ℝ) - m'| / x ^ (11 / 20 + ε)) ∧
      (∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ t : ℝ, t ≤ 2 * x ^ (11 / 20 + ε) →
        |∑ m ∈ (rightInterval ε x).filter (fun m : ℕ => (m : ℝ) ≤ t),
          (upperKept ε (x ^ (11 / 20 + ε)) m - D x m / Real.log (x ^ (11 / 20 + ε)))| ≤
            C * x ^ (11 / 20 + ε) * Real.log x ^ (-A)) := by
  sorry

/-- LEAF: P0069 page 53, the display for v1, with 5.17 on page 51 read for b1. Any profile `D`
that is Lipschitz with constant `K / Y` on J and matches the prefix sums of the raw weight up to
`O(Y L^-A)` is, uniformly on J and for large x, at most v1 = w(1/c4)/c4 plus the integral over E,
plus any `eta > 0`. The four term identity turns b1 into psi(m, Y^c4) plus the deleted part of k,
and the Buchstab integrals give their masses on subintervals of J of length a small multiple of Y;
the Lipschitz bound turns the mass statement into a pointwise one. HARD. -/
theorem upslack_density_limit_upper
    {ω : ℝ → ℝ}
    (hω : LeanLab.ChenDoubleSieve.Wu04Functional.IsBuchstab ω)
    (hz : LeanLab.ChenDoubleSieve.Wu04Functional.ZeroBelowOne ω)
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) {D : ℝ → ℕ → ℝ} {K : ℝ}
    (hDLip : ∀ x : ℝ, ∀ m ∈ rightInterval ε x, ∀ m' ∈ rightInterval ε x,
      |D x m - D x m'| ≤ K * |(m : ℝ) - m'| / x ^ (11 / 20 + ε))
    (hDpre : ∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ t : ℝ, t ≤ 2 * x ^ (11 / 20 + ε) →
      |∑ m ∈ (rightInterval ε x).filter (fun m : ℕ => (m : ℝ) ≤ t),
        (upperRawWeight ε (x ^ (11 / 20 + ε)) m - D x m / Real.log (x ^ (11 / 20 + ε)))| ≤
          C * x ^ (11 / 20 + ε) * Real.log x ^ (-A)) :
    ∀ η : ℝ, 0 < η → ∃ X : ℝ, ∀ x : ℝ, X ≤ x → ∀ m ∈ rightInterval ε x,
      D x m ≤ ω (1/(1/4+(2*(1/16-1/10^5))/8-ε)) / (1/4+(2*(1/16-1/10^5))/8-ε) +
        upperDeletedIntegral ω ε + η := by
  sorry

/-- LEAF: P0069 page 53, the four term identity with the deletion of nonnegative terms of k: the
raw weight b1 is at least psi(m, Y^c4), so at least the indicator of the primes in J. Hence any
profile `D` that is Lipschitz with constant `K / Y` on J and matches the prefix sums of the raw
weight up to `O(Y L^-A)` is, for large x and uniformly on J, at least a positive constant, by the
prime number theorem on subintervals of J of length a small multiple of Y. MEDIUM. -/
theorem upslack_density_limit_lower
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) {D : ℝ → ℕ → ℝ} {K : ℝ}
    (hDLip : ∀ x : ℝ, ∀ m ∈ rightInterval ε x, ∀ m' ∈ rightInterval ε x,
      |D x m - D x m'| ≤ K * |(m : ℝ) - m'| / x ^ (11 / 20 + ε))
    (hDpre : ∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ t : ℝ, t ≤ 2 * x ^ (11 / 20 + ε) →
      |∑ m ∈ (rightInterval ε x).filter (fun m : ℕ => (m : ℝ) ≤ t),
        (upperRawWeight ε (x ^ (11 / 20 + ε)) m - D x m / Real.log (x ^ (11 / 20 + ε)))| ≤
          C * x ^ (11 / 20 + ε) * Real.log x ^ (-A)) :
    ∃ (c X : ℝ), 0 < c ∧ ∀ x : ℝ, X ≤ x → ∀ m ∈ rightInterval ε x, c ≤ D x m := by
  sorry

/-- P0069 page 53, the four term display read for local densities: the profiles of g, h, j and
the kept part of k combine, with the signs of b1 = g - h + j - kept, to a Lipschitz profile that
matches the prefix sums of the raw weight. PROVED from the four term leaves. -/
theorem upslack_density_raw_profile {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) :
    ∃ (D : ℝ → ℕ → ℝ) (K : ℝ),
      (∀ x : ℝ, ∀ m ∈ rightInterval ε x, ∀ m' ∈ rightInterval ε x,
        |D x m - D x m'| ≤ K * |(m : ℝ) - m'| / x ^ (11 / 20 + ε)) ∧
      (∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ t : ℝ, t ≤ 2 * x ^ (11 / 20 + ε) →
        |∑ m ∈ (rightInterval ε x).filter (fun m : ℕ => (m : ℝ) ≤ t),
          (upperRawWeight ε (x ^ (11 / 20 + ε)) m - D x m / Real.log (x ^ (11 / 20 + ε)))| ≤
            C * x ^ (11 / 20 + ε) * Real.log x ^ (-A)) := by
  obtain ⟨Dg, Kg, hLg, hPg⟩ := upslack_density_term_g hε hε8
  obtain ⟨Dh, Kh, hLh, hPh⟩ := upslack_density_term_h hε hε8
  obtain ⟨Dj, Kj, hLj, hPj⟩ := upslack_density_term_j hε hε8
  obtain ⟨Dk, Kk, hLk, hPk⟩ := upslack_density_term_kept hε hε8
  refine ⟨fun x m => Dg x m - Dh x m + Dj x m - Dk x m, Kg + Kh + Kj + Kk, ?_, ?_⟩
  · intro x m hm m' hm'
    have h1 := hLg x m hm m' hm'
    have h2 := hLh x m hm m' hm'
    have h3 := hLj x m hm m' hm'
    have h4 := hLk x m hm m' hm'
    have e : (Kg + Kh + Kj + Kk) * |(m : ℝ) - m'| / x ^ (11 / 20 + ε) =
        Kg * |(m : ℝ) - m'| / x ^ (11 / 20 + ε) + Kh * |(m : ℝ) - m'| / x ^ (11 / 20 + ε) +
        Kj * |(m : ℝ) - m'| / x ^ (11 / 20 + ε) + Kk * |(m : ℝ) - m'| / x ^ (11 / 20 + ε) := by
      ring
    rw [e]
    have e2 : Dg x m - Dh x m + Dj x m - Dk x m - (Dg x m' - Dh x m' + Dj x m' - Dk x m') =
        (Dg x m - Dg x m') - (Dh x m - Dh x m') + (Dj x m - Dj x m') - (Dk x m - Dk x m') := by
      ring
    rw [e2]
    rw [abs_le] at h1 h2 h3 h4 ⊢
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2, h4.1, h4.2]
  · intro A hA
    obtain ⟨Cg, hg⟩ := hPg A hA
    obtain ⟨Ch, hh⟩ := hPh A hA
    obtain ⟨Cj, hj⟩ := hPj A hA
    obtain ⟨Ck, hk⟩ := hPk A hA
    set M := max (max (max Cg Ch) (max Cj Ck)) (max 1 (Cg + Ch + Cj + Ck)) with hM
    have hMg : Cg ≤ M := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_left _ _)
    have hMh : Ch ≤ M := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_left _ _)
    have hMj : Cj ≤ M := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_left _ _)
    have hMk : Ck ≤ M := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_left _ _)
    have hM1 : 1 ≤ M := le_trans (le_max_left _ _) (le_max_right _ _)
    have hMs : Cg + Ch + Cj + Ck ≤ M := le_trans (le_max_right _ _) (le_max_right _ _)
    refine ⟨M, fun x hx t ht => ?_⟩
    have hx1 : 1 ≤ x := le_trans hM1 hx
    have hR : 0 ≤ x ^ (11 / 20 + ε) * Real.log x ^ (-A) :=
      mul_nonneg (Real.rpow_nonneg (by linarith) _) (Real.rpow_nonneg (Real.log_nonneg hx1) _)
    have b1 := hg x (le_trans hMg hx) t ht
    have b2 := hh x (le_trans hMh hx) t ht
    have b3 := hj x (le_trans hMj hx) t ht
    have b4 := hk x (le_trans hMk hx) t ht
    have es : (∑ m ∈ (rightInterval ε x).filter (fun m : ℕ => (m : ℝ) ≤ t),
        (upperRawWeight ε (x ^ (11 / 20 + ε)) m -
          (Dg x m - Dh x m + Dj x m - Dk x m) / Real.log (x ^ (11 / 20 + ε)))) =
        (∑ m ∈ (rightInterval ε x).filter (fun m : ℕ => (m : ℝ) ≤ t),
          (upperG ε (x ^ (11 / 20 + ε)) m - Dg x m / Real.log (x ^ (11 / 20 + ε)))) -
        (∑ m ∈ (rightInterval ε x).filter (fun m : ℕ => (m : ℝ) ≤ t),
          (upperH ε (x ^ (11 / 20 + ε)) m - Dh x m / Real.log (x ^ (11 / 20 + ε)))) +
        (∑ m ∈ (rightInterval ε x).filter (fun m : ℕ => (m : ℝ) ≤ t),
          (upperJ ε (x ^ (11 / 20 + ε)) m - Dj x m / Real.log (x ^ (11 / 20 + ε)))) -
        (∑ m ∈ (rightInterval ε x).filter (fun m : ℕ => (m : ℝ) ≤ t),
          (upperKept ε (x ^ (11 / 20 + ε)) m - Dk x m / Real.log (x ^ (11 / 20 + ε)))) := by
      rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun m _ => ?_
      unfold upperRawWeight
      ring
    rw [es]
    have k := mul_le_mul_of_nonneg_right hMs hR
    have e : ∀ c' : ℝ, c' * x ^ (11 / 20 + ε) * Real.log x ^ (-A) =
        c' * (x ^ (11 / 20 + ε) * Real.log x ^ (-A)) := fun c' => by ring
    rw [e] at b1 b2 b3 b4 ⊢
    rw [abs_le] at b1 b2 b3 b4 ⊢
    constructor <;> nlinarith [b1.1, b1.2, b2.1, b2.2, b3.1, b3.2, b4.1, b4.2]

/-- The unit `upslack_raw_local_density` of Prep1121UpslackRoute, verbatim, from the six leaves
above. Take the combined profile of `upslack_density_raw_profile`, get the positive constant `c`
and the threshold `X0` from the lower limit leaf, and reset the profile to `c` wherever
`x < X0` or `m` is outside J; the Lipschitz bound, the upper limit and the prefix sums are not
disturbed, and `c <= D` now holds for every x and m. The unit declaration is not used. -/
theorem upslack_raw_local_density_of_term_leaves
    (h4 : Thm4.Theorem4Paper) (h9 : MeanValue132.Lemma9) {ω : ℝ → ℝ}
    (hω : LeanLab.ChenDoubleSieve.Wu04Functional.IsBuchstab ω)
    (hz : LeanLab.ChenDoubleSieve.Wu04Functional.ZeroBelowOne ω)
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) :
    ∃ (D : ℝ → ℕ → ℝ) (c K : ℝ), 0 < c ∧ (∀ x m, c ≤ D x m) ∧
      (∀ x : ℝ, ∀ m ∈ rightInterval ε x, ∀ m' ∈ rightInterval ε x,
        |D x m - D x m'| ≤ K * |(m : ℝ) - m'| / x ^ (11 / 20 + ε)) ∧
      (∀ η : ℝ, 0 < η → ∃ X : ℝ, ∀ x : ℝ, X ≤ x → ∀ m ∈ rightInterval ε x,
        D x m ≤ ω (1/(1/4+(2*(1/16-1/10^5))/8-ε)) / (1/4+(2*(1/16-1/10^5))/8-ε) +
          upperDeletedIntegral ω ε + η) ∧
      (∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ t : ℝ, t ≤ 2 * x ^ (11 / 20 + ε) →
        |∑ m ∈ (rightInterval ε x).filter (fun m : ℕ => (m : ℝ) ≤ t),
          (upperRawWeight ε (x ^ (11 / 20 + ε)) m - D x m / Real.log (x ^ (11 / 20 + ε)))| ≤
            C * x ^ (11 / 20 + ε) * Real.log x ^ (-A)) := by
  obtain ⟨D, K, hLip, hPre⟩ := upslack_density_raw_profile hε hε8
  obtain ⟨c, X0, hc, hlow⟩ := upslack_density_limit_lower hε hε8 hLip hPre
  have hup := upslack_density_limit_upper hω hz hε hε8 hLip hPre
  have hD' : ∀ x : ℝ, X0 ≤ x → ∀ m ∈ rightInterval ε x,
      (if X0 ≤ x ∧ m ∈ rightInterval ε x then D x m else c) = D x m := by
    intro x hx m hm
    rw [if_pos ⟨hx, hm⟩]
  refine ⟨fun x m => if X0 ≤ x ∧ m ∈ rightInterval ε x then D x m else c, c, K, hc, ?_, ?_, ?_, ?_⟩
  · intro x m
    dsimp only
    split_ifs with h
    · exact hlow x h.1 m h.2
    · exact le_rfl
  · intro x m hm m' hm'
    dsimp only
    by_cases hx : X0 ≤ x
    · rw [hD' x hx m hm, hD' x hx m' hm']
      exact hLip x m hm m' hm'
    · rw [if_neg (fun h => hx h.1), if_neg (fun h => hx h.1), sub_self, abs_zero]
      have h0 := hLip x m hm m' hm'
      exact le_trans (abs_nonneg _) h0
  · intro η hη
    obtain ⟨X, hX⟩ := hup η hη
    refine ⟨max X X0, fun x hx m hm => ?_⟩
    dsimp only
    rw [hD' x (le_trans (le_max_right _ _) hx) m hm]
    exact hX x (le_trans (le_max_left _ _) hx) m hm
  · intro A hA
    obtain ⟨C, hC⟩ := hPre A hA
    refine ⟨max (max C X0) 1, fun x hx t ht => ?_⟩
    have hx0 : X0 ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hx
    have hxC : C ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hx
    have hx1 : 1 ≤ x := le_trans (le_max_right _ _) hx
    have hR : 0 ≤ x ^ (11 / 20 + ε) * Real.log x ^ (-A) :=
      mul_nonneg (Real.rpow_nonneg (by linarith) _) (Real.rpow_nonneg (Real.log_nonneg hx1) _)
    have es : (∑ m ∈ (rightInterval ε x).filter (fun m : ℕ => (m : ℝ) ≤ t),
        (upperRawWeight ε (x ^ (11 / 20 + ε)) m -
          (if X0 ≤ x ∧ m ∈ rightInterval ε x then D x m else c) /
            Real.log (x ^ (11 / 20 + ε)))) =
        ∑ m ∈ (rightInterval ε x).filter (fun m : ℕ => (m : ℝ) ≤ t),
          (upperRawWeight ε (x ^ (11 / 20 + ε)) m - D x m / Real.log (x ^ (11 / 20 + ε))) := by
      refine Finset.sum_congr rfl fun m hm => ?_
      rw [hD' x hx0 m (Finset.mem_filter.mp hm).1]
    dsimp only
    rw [es]
    refine le_trans (hC x hxC t ht) ?_
    rw [mul_assoc, mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_trans (le_max_left _ _) (le_max_left _ _)) hR

end LeanLab.BHP1997.DecompC165d
