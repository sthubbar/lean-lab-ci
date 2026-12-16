/-
P0002 J.-R. Chen 1973, Sci. Sinica 16, 157-176. Unit U-1527, run 20261025T2003Z-426, type
DECOMPOSE, file c of three.

Chen's lower bound from the linear sieve, in the switching form of Bordignon-Johnston-
Starichkova (arXiv 2207.09452, Lemma 37, Theorems 44, 50, 51, Lemma 52; Nathanson, Additive
Number Theory: The Classical Bases, Theorem 10.2) with `z = N^{1/8}`, `y = N^{1/3}`, sieve
level `D = N^{1/2}/(log N)^B`, and the normalisation `M(N) = 2e^γ U_N N / log² N`, so that
`S(A,P(z)) ≈ 2 log 3 · M`, `½ Σ_q S(A_q,P(z)) ≈ log 6 · M`, `½ S(B,P(y)) ≈ c̄ · M`,
`c̄ = ∫_{1/8}^{1/3} log(2-3β)/(β(1-β)) dβ = 0.3630837`, margin `log(3/2) − c̄ = 0.0423814`.
Chen's own cut-off is `z = N^{1/10}` with sharper weights and gives `0.67`; the `N^{1/8}` form
is the shortest complete route and is what the existing lab file `Chen1973.lean` uses.

The level of distribution enters as two explicit hypotheses:
* `LevelBV`: the Bombieri-Vinogradov theorem for primes, level `x^{1/2}/(log x)^B`
  (Iwaniec-Kowalski Theorem 17.1; Halberstam-Richert ch. 3; Davenport ch. 28), with
  `π(y)/φ(q)` in place of `li(y)/φ(q)`, which changes the sum by `O(x e^{-c√log x} log x)`;
* `LevelBVTriples`: the Bombieri-Vinogradov theorem for the Chen sequence
  `m = p₁p₂p₃`, `N^{1/8} ≤ p₁ < N^{1/3} ≤ p₂ ≤ p₃`, `m < N`, `(m, N) = 1`, the input of the
  switching principle (Bombieri's theorem for convolutions, Motohashi 1976; Pan-Ding-Wang 1975;
  Halberstam-Richert ch. 11; Iwaniec-Kowalski Theorem 17.4).
The assemblies `chen_lower_conditional` and `chen_conditional` are CONDITIONAL ON both.

AI-written Lean code, Claude, 2026-10-25. Binary Goldbach is OPEN; nothing here is progress on it.
-/
import LeanLab.ChenExplicit.Bridge
import LeanLab.ChenExplicit.Reductions
import LeanLab.AlmostPrimeSums.Decomp1527b
import LeanLab.ChenExplicit.BJSCbar
import LeanLab.ChenExplicit.Assembly
import LeanLab.PNTPort.BV.Helpers
import LeanLab.AlmostPrimes.Decomp1528b
import LeanLab.ChenPrimeExceptional.Task101MertensLimit
import LeanLab.AlmostPrimeSums.S146PiBounds

namespace LeanLab.AlmostPrimeSums.Decomp1527c
open Finset Real Filter Topology LeanLab.ChenExplicit
open MeasureTheory
attribute [local instance] Classical.propDecidable

/-! ### Definitions -/

/-- `π(y; q, a)`: primes `p ≤ y` with `p ≡ a (mod q)`. -/
noncomputable def primesAP (y q a : ℕ) : ℕ :=
  #((range (y + 1)).filter fun p => p.Prime ∧ p % q = a % q)

/-- **Bombieri-Vinogradov, level `x^{1/2}/(log x)^B`**: for every `A > 0` there are `B, C` with
`Σ_{q ≤ √x/(log x)^B} max_{y ≤ x} max_{(a,q)=1} |π(y;q,a) − π(y)/φ(q)| ≤ C x/(log x)^A`
for all `x ≥ 2`; the maxima are written as arbitrary choices `y q ≤ x`, `(a q, q) = 1`.
Iwaniec-Kowalski Theorem 17.1; Davenport ch. 28. -/
def LevelBV : Prop :=
  ∀ A : ℝ, 0 < A → ∃ B C : ℝ, ∀ x : ℕ, 2 ≤ x → ∀ y a : ℕ → ℕ,
    (∀ q, y q ≤ x) → (∀ q, Nat.Coprime (a q) q) →
    ∑ q ∈ Icc 1 ⌊√(x : ℝ) / log x ^ B⌋₊,
      |(primesAP (y q) q (a q) : ℝ) - (Nat.primeCounting (y q) : ℝ) / (q.totient : ℝ)|
      ≤ C * x / log x ^ A

/-- Chen's switched sequence `T`: `m = p₁p₂p₃ < N`, `(m, N) = 1`, `z ≤ p₁ < y ≤ p₂ ≤ p₃`;
`B = {N − m : m ∈ T}` is the lab's `BSet`, BJS (108). -/
noncomputable def TSet (N : ℕ) (z y : ℝ) : Finset ℕ :=
  (range N).filter fun m => Nat.Coprime m N ∧ ∃ p₁ p₂ p₃ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₃.Prime ∧
    z ≤ p₁ ∧ (p₁ : ℝ) < y ∧ y ≤ p₂ ∧ p₂ ≤ p₃ ∧ m = p₁ * p₂ * p₃

/-- **Bombieri-Vinogradov for the Chen sequence `T` at `z = N^{1/8}`, `y = N^{1/3}`**: for every
`A > 0` there are `B, C` with
`Σ_{q ≤ √N/(log N)^B} max_{(a,q)=1} |#{m ∈ T : m ≡ a (q)} − #{m ∈ T : (m,q)=1}/φ(q)| ≤ C N/(log N)^A`.
Motohashi 1976; Iwaniec-Kowalski Theorem 17.4; Halberstam-Richert ch. 11. -/
def LevelBVTriples : Prop :=
  ∀ A : ℝ, 0 < A → ∃ B C : ℝ, ∀ N : ℕ, 2 ≤ N → ∀ a : ℕ → ℕ, (∀ q, Nat.Coprime (a q) q) →
    ∑ q ∈ Icc 1 ⌊√(N : ℝ) / log N ^ B⌋₊,
      |(#((TSet N ((N : ℝ) ^ ((1 : ℝ) / 8)) ((N : ℝ) ^ ((1 : ℝ) / 3))).filter
          fun m => m % q = a q % q) : ℝ)
        - (#((TSet N ((N : ℝ) ^ ((1 : ℝ) / 8)) ((N : ℝ) ^ ((1 : ℝ) / 3))).filter
          fun m => Nat.Coprime m q) : ℝ) / (q.totient : ℝ)|
      ≤ C * N / log N ^ A

/-- The normalisation `M(N) = 2 e^γ U_N N / log² N = 4 C_N N / log² N`. -/
noncomputable def Mchen (N : ℕ) : ℝ :=
  2 * exp eulerMascheroniConstant * U N * N / log N ^ 2

/-- `M(N) > 0` for `N ≥ 2`. -/
theorem Mchen_pos (N : ℕ) (hN : 2 ≤ N) : 0 < Mchen N := by
  unfold Mchen
  have hU := U_pos N
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hl : 0 < log (N : ℝ) := log_pos (by exact_mod_cast (show 1 < N by omega))
  positivity

/-! ### Switching bookkeeping -/

/-- LEAF. Switching: `B = {N − m : m ∈ T}` as finite sets, from the definitions of `BSet`,
`InB` and `TSet`, BJS (108). Nathanson Theorem 10.2 proof; Halberstam-Richert ch. 11, p. 338.
Unit U-1527. -/
theorem bset_eq_image (N : ℕ) (z y : ℝ) :
    BSet N z y = (TSet N z y).image (fun m => N - m) := by
  ext b
  simp only [BSet, InB, TSet, mem_image, mem_filter, mem_range]
  constructor
  · rintro ⟨hbN, ⟨p1, p2, p3, hp1, hp2, hp3, hz, hy1, hy2, hy3, hlt, hcop, rfl⟩⟩
    refine ⟨p1 * p2 * p3, ⟨hlt, hcop, p1, p2, p3, hp1, hp2, hp3, hz, hy1, hy2, hy3, rfl⟩, rfl⟩
  · rintro ⟨m, ⟨hmN, hcop, p1, p2, p3, hp1, hp2, hp3, hz, hy1, hy2, hy3, rfl⟩, rfl⟩
    have hpos : 0 < p1 * p2 * p3 := Nat.mul_pos (Nat.mul_pos hp1.pos hp2.pos) hp3.pos
    have h1 : N - p1 * p2 * p3 < N := Nat.sub_lt (by omega) hpos
    refine ⟨h1, p1, p2, p3, hp1, hp2, hp3, hz, hy1, hy2, hy3, hmN, hcop, rfl⟩

/-- LEAF. Switching: `|B| = |T|`, since `m ↦ N − m` is injective on `m < N`.
Halberstam-Richert ch. 11, p. 338. Unit U-1527. -/
theorem card_bset (N : ℕ) (z y : ℝ) : #(BSet N z y) = #(TSet N z y) := by
  rw [bset_eq_image N z y, card_image_of_injOn]
  intro a ha b hb hab
  dsimp only at hab
  have h1 : a < N := by
    have := (mem_filter.1 ha).1
    exact mem_range.1 this
  have h2 : b < N := by
    have := (mem_filter.1 hb).1
    exact mem_range.1 this
  omega

/-- LEAF. Switching of divisibility into congruence, the heart of Chen's switching principle:
`#{b ∈ B : d ∣ b} = #{m ∈ T : m ≡ N (mod d)}`, because `d ∣ N − m ↔ m ≡ N (mod d)` for `m ≤ N`.
Halberstam-Richert ch. 11, p. 338 bookkeeping. Unit U-1527. -/
theorem card_bset_dvd (N : ℕ) (z y : ℝ) (d : ℕ) :
    #((BSet N z y).filter (d ∣ ·)) = #((TSet N z y).filter fun m => m % d = N % d) := by
  rw [bset_eq_image N z y]
  rw [filter_image]
  have H : ((TSet N z y).filter fun x => d ∣ N - x) = (TSet N z y).filter fun m => m % d = N % d := by
    apply filter_congr
    intro x hx
    have h1 : x ≤ N := by
      have := (mem_filter.1 hx).1
      exact le_of_lt (mem_range.1 this)
    have hdvd : d ∣ N - x ↔ x ≡ N [MOD d] := (Nat.modEq_iff_dvd' h1).symm
    have hmodeq : x ≡ N [MOD d] ↔ x % d = N % d := Iff.rfl
    rw [hdvd, hmodeq]
  rw [H]
  apply card_image_of_injOn
  intro a ha b hb hab
  dsimp only at hab
  have h1 : a < N := by
    have := (mem_filter.1 (mem_filter.1 ha).1).1
    exact mem_range.1 this
  have h2 : b < N := by
    have := (mem_filter.1 (mem_filter.1 hb).1).1
    exact mem_range.1 this
  omega

/-- LEAF. On `B`, sifting by the primes `r < y` with `r ∤ N` is the same as sifting by all
primes `r < y`: if `r ∣ N` and `r ∣ N − m` then `r ∣ m`, against `(m, N) = 1`. BJS (109).
Unit U-1527. -/
theorem siftedBy_iff_of_mem_bset {N : ℕ} {z y : ℝ} {b : ℕ} (hb : b ∈ BSet N z y) :
    SiftedBy N y b ↔ ∀ r : ℕ, r.Prime → (r : ℝ) < y → ¬ r ∣ b := by
  unfold SiftedBy
  constructor
  · intro h r hr hy hrb
    by_cases hN : r ∣ N
    · have hInB : InB N z y b := (mem_filter.1 hb).2
      obtain ⟨p1, p2, p3, hp1, hp2, hp3, hz1, hz2, hy2, hy3, hlt, hcop, rfl⟩ := hInB
      have h1 : r ∣ N - p1 * p2 * p3 := hrb
      have h2 : r ∣ p1 * p2 * p3 := by
        have h3 : p1 * p2 * p3 + (N - p1 * p2 * p3) = N := by omega
        have h4 : r ∣ p1 * p2 * p3 + (N - p1 * p2 * p3) := by
          rw [h3]
          exact hN
        exact (Nat.dvd_add_left h1).mp h4
      have h3 : r ∣ Nat.gcd (p1 * p2 * p3) N := Nat.dvd_gcd h2 hN
      have h4 : Nat.gcd (p1 * p2 * p3) N = 1 := hcop
      rw [h4] at h3
      exact hr.not_dvd_one h3
    · exact h r hr hy hN hrb
  · intro h r hr hy hN hrb
    exact h r hr hy hrb

/-- LEAF. Sieve setup for `A = {N − p}`: `|A_d| = #{p < N : p ∤ N, d ∣ N − p}` equals
`π(N−1; d, N)` up to at most `ω(N)` primes `p ∣ N`. BJS (105), (107); Halberstam-Richert
ch. 11, p. 338. Unit U-1527. -/
theorem card_A_dvd (N d : ℕ) :
    #((range N).filter fun p => p.Prime ∧ ¬ p ∣ N ∧ d ∣ N - p) ≤ primesAP (N - 1) d N ∧
    primesAP (N - 1) d N ≤
      #((range N).filter fun p => p.Prime ∧ ¬ p ∣ N ∧ d ∣ N - p) + N.primeFactors.card := by
  by_cases hN0 : N = 0
  · subst hN0; unfold primesAP;
    have h1 : ((range 0).filter fun p => p.Prime ∧ ¬p ∣ 0 ∧ d ∣ 0 - p) = ∅ := filter_false_of_mem (by intro x hx; simp at hx)
    have h2 : ((range 1).filter fun p => p.Prime ∧ p % d = 0 % d) = ∅ := by
      apply filter_false_of_mem
      intro x hx
      simp only [mem_range] at hx
      have : x = 0 := by omega
      subst this
      intro h
      have : Nat.Prime 0 := h.1
      exact Nat.not_prime_zero this
    rw [h1, h2]; simp
  have hN_pos : 0 < N := Nat.pos_of_ne_zero hN0
  unfold primesAP
  have hr : range (N - 1 + 1) = range N := by
    ext x
    simp only [mem_range]
    omega
  rw [hr]

  set S := (range N).filter fun p => p.Prime ∧ p % d = N % d
  set S1 := (range N).filter fun p => p.Prime ∧ ¬ p ∣ N ∧ d ∣ N - p

  have H1 : S1 ⊆ S := by
    intro p hp
    rw [mem_filter] at hp ⊢
    refine ⟨hp.1, hp.2.1, ?_⟩
    have h1 : p ≤ N := le_of_lt (mem_range.1 hp.1)
    have h2 : p ≡ N [MOD d] := (Nat.modEq_iff_dvd' h1).mpr hp.2.2.2
    exact h2

  have H2 : S \ S1 ⊆ N.primeFactors := by
    intro p hp
    rw [Finset.mem_sdiff] at hp
    rw [Nat.mem_primeFactors]
    obtain ⟨hp_in_S, hp_not_S1⟩ := hp
    rw [mem_filter] at hp_in_S
    obtain ⟨hp1, hp2, hp3⟩ := hp_in_S
    have h1 : p ≤ N := le_of_lt (mem_range.1 hp1)
    have h2 : p ≡ N [MOD d] := hp3
    have h3 : d ∣ N - p := (Nat.modEq_iff_dvd' h1).mp h2
    have h4 : p ∣ N := by
      by_contra hn
      have : p ∈ S1 := by
        rw [mem_filter]
        exact ⟨hp1, hp2, hn, h3⟩
      exact hp_not_S1 this
    exact ⟨hp2, h4, hN_pos.ne.symm⟩

  constructor
  · exact card_mono H1
  · have H3 : S ⊆ S1 ∪ N.primeFactors := by
      intro p hp
      by_cases h : p ∈ S1
      · rw [mem_union]
        left
        exact h
      · rw [mem_union]
        right
        have : p ∈ S \ S1 := by
          rw [Finset.mem_sdiff]
          exact ⟨hp, h⟩
        exact H2 this
    calc
      #S ≤ #(S1 ∪ N.primeFactors) := card_mono H3
      _ ≤ #S1 + #N.primeFactors := card_union_le _ _

/-- LEAF. The remainder of the sieve on `A` is controlled by `LevelBV`: for every `A > 0`
there are `B, C` with `Σ_{d ≤ √N/(log N)^B, (d,N)=1} |π(N−1; d, N) − π(N−1)/φ(d)| ≤ C N/(log N)^A`.
Take `y q = N − 1`, `a q = N` when `(N, q) = 1`. Iwaniec-Kowalski Theorem 17.1;
Halberstam-Richert ch. 11. Unit U-1527. -/
theorem remainder_of_levelBV (h : LevelBV) :
    ∀ A : ℝ, 0 < A → ∃ B C : ℝ, ∀ N : ℕ, 2 ≤ N →
      ∑ d ∈ (Icc 1 ⌊√(N : ℝ) / log N ^ B⌋₊).filter (fun d => Nat.Coprime d N),
        |(primesAP (N - 1) d N : ℝ) - (Nat.primeCounting (N - 1) : ℝ) / (d.totient : ℝ)|
        ≤ C * N / log N ^ A := by
  intro A hA
  unfold LevelBV at h
  obtain ⟨B, C, hBC⟩ := h A hA
  use B, C
  intro N hN
  have h1 : ∀ d : ℕ, N - 1 ≤ N := fun d => by omega

  set a : ℕ → ℕ := fun q => if Nat.Coprime q N then N else 1
  have ha : ∀ q, Nat.Coprime (a q) q := by
    intro q
    unfold a
    split_ifs with h_cop
    · exact h_cop.symm
    · exact Nat.coprime_one_left q

  have h3 := hBC N hN (fun d => N - 1) a h1 ha

  have h4 : ∑ d ∈ (Icc 1 ⌊√(N : ℝ) / log N ^ B⌋₊).filter (fun d => Nat.Coprime d N),
        |(primesAP (N - 1) d N : ℝ) - (Nat.primeCounting (N - 1) : ℝ) / (d.totient : ℝ)|
      ≤ ∑ d ∈ (Icc 1 ⌊√(N : ℝ) / log N ^ B⌋₊),
        |(primesAP (N - 1) d (a d) : ℝ) - (Nat.primeCounting (N - 1) : ℝ) / (d.totient : ℝ)| := by
    have H : ∑ d ∈ (Icc 1 ⌊√(N : ℝ) / log N ^ B⌋₊).filter (fun d => Nat.Coprime d N),
        |(primesAP (N - 1) d N : ℝ) - (Nat.primeCounting (N - 1) : ℝ) / (d.totient : ℝ)|
      = ∑ d ∈ (Icc 1 ⌊√(N : ℝ) / log N ^ B⌋₊).filter (fun d => Nat.Coprime d N),
        |(primesAP (N - 1) d (a d) : ℝ) - (Nat.primeCounting (N - 1) : ℝ) / (d.totient : ℝ)| := by
      apply sum_congr rfl
      intro i hi
      have h_cop : Nat.Coprime i N := (mem_filter.1 hi).2
      have ha_eq : a i = N := by
        unfold a
        split_ifs
        · rfl
      rw [ha_eq]
    rw [H]
    apply sum_le_sum_of_subset_of_nonneg
    · intro x hx
      exact (mem_filter.1 hx).1
    · intro i _ _
      exact abs_nonneg _
  exact le_trans h4 h3

/-- For a finite set and terms between zero and one, the product of one minus each term is at least one minus their sum. Derived elementary product estimate for BJS p. 37 equation 117. Instance set 3 and 5 with both terms equal to one half. -/
theorem chen_product_union_bound (s : Finset ℕ) (f : ℕ → ℝ)
    (h0 : ∀ i ∈ s, 0 ≤ f i) (h1 : ∀ i ∈ s, f i ≤ 1) :
    1 - ∑ i ∈ s, f i ≤ ∏ i ∈ s, (1 - f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have ha0 := h0 a (mem_insert_self _ _)
    have ha1 := h1 a (mem_insert_self _ _)
    have hs0 : ∀ i ∈ s, 0 ≤ f i := fun i hi => h0 i (mem_insert_of_mem hi)
    have hs1 : ∀ i ∈ s, f i ≤ 1 := fun i hi => h1 i (mem_insert_of_mem hi)
    have hprod0 : 0 ≤ ∏ i ∈ s, (1 - f i) := prod_nonneg fun i hi => by linarith [hs1 i hi]
    have hprod1 : ∏ i ∈ s, (1 - f i) ≤ 1 :=
      prod_le_one₀ (fun i hi => by linarith [hs1 i hi]) (fun i hi => by linarith [hs0 i hi])
    rw [sum_insert ha, prod_insert ha]
    have hh := ih hs0 hs1
    nlinarith

/-- For every positive natural N, the number of distinct prime factors is at most log N divided by log 2. BJS p. 37 in the proof of equation 118 and Lemma 22. Instance N equal to 30. -/
theorem chen_primeFactors_card_log (N : ℕ) (hN : 1 ≤ N) :
    (N.primeFactors.card : ℝ) ≤ log N / log 2 := by
  exact (le_div_iff₀ (log_pos (by norm_num : (1 : ℝ) < 2))).mpr
    (LeanLab.PNTPort.BV.card_primeFactors_mul_log_two_le hN)


/-- For z greater than two, the product of one minus the reciprocal of p minus one over odd prime divisors of N at least z is between one minus the prime factor count divided by z minus one and one. Derived bound for BJS p. 37 equations 116 to 118. Instance N equal to 30 and z equal to 4. -/
theorem chen_large_prime_correction_bounds (N : ℕ) (z : ℝ) (hz : 2 < z) :
    1 - (N.primeFactors.card : ℝ) / (z - 1) ≤
      ∏ p ∈ N.primeFactors.filter (fun p : ℕ => 2 < p ∧ z ≤ p),
        (1 - 1 / ((p : ℝ) - 1)) ∧
    (∏ p ∈ N.primeFactors.filter (fun p : ℕ => 2 < p ∧ z ≤ p),
        (1 - 1 / ((p : ℝ) - 1))) ≤ 1 := by
  let s := N.primeFactors.filter (fun p : ℕ => 2 < p ∧ z ≤ p)
  have h0 : ∀ p ∈ s, 0 ≤ (1 : ℝ) / ((p : ℝ) - 1) := by
    intro p hp
    have hh := (mem_filter.mp hp).2.2
    exact div_nonneg (by norm_num) (by linarith)
  have h1 : ∀ p ∈ s, (1 : ℝ) / ((p : ℝ) - 1) ≤ 1 := by
    intro p hp
    have hh := (mem_filter.mp hp).2.2
    exact (div_le_one (by linarith)).mpr (by linarith)
  have hs : ∑ p ∈ s, (1 : ℝ) / ((p : ℝ) - 1) ≤ (N.primeFactors.card : ℝ) / (z - 1) := by
    calc
      _ ≤ ∑ p ∈ s, (1 : ℝ) / (z - 1) := by
        apply sum_le_sum
        intro p hp
        exact one_div_le_one_div_of_le (by linarith) (by have := (mem_filter.mp hp).2.2; linarith)
      _ = (s.card : ℝ) / (z - 1) := by simp [div_eq_mul_inv]
      _ ≤ _ := by
        apply div_le_div_of_nonneg_right _ (by linarith)
        exact_mod_cast card_le_card (filter_subset _ _)
  constructor
  · exact (sub_le_sub_left hs 1).trans (chen_product_union_bound s _ h0 h1)
  · exact prod_le_one₀ (fun p hp => by linarith [h1 p hp]) (fun p hp => by linarith [h0 p hp])

/-- For every positive theta, the product of the odd prime divisor correction factors above N to the power theta tends to one as N tends to infinity. BJS p. 37 equation 118 in limit form. Instance theta equal to one eighth. -/
theorem chen_large_prime_correction_tendsto (θ : ℝ) (hθ : 0 < θ) :
    Tendsto (fun N : ℕ =>
      ∏ p ∈ N.primeFactors.filter (fun p : ℕ => 2 < p ∧ (N : ℝ) ^ θ ≤ p),
        (1 - 1 / ((p : ℝ) - 1))) atTop (𝓝 1) := by
  have hpow : Tendsto (fun N : ℕ => (N : ℝ) ^ θ) atTop atTop :=
    (tendsto_rpow_atTop hθ).comp tendsto_natCast_atTop_atTop
  have hlog : Tendsto (fun N : ℕ => log (N : ℝ) / (N : ℝ) ^ θ) atTop (𝓝 0) :=
    (isLittleO_log_rpow_atTop hθ).tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop
  have he : Tendsto (fun N : ℕ => 2 / log 2 * (log (N : ℝ) / (N : ℝ) ^ θ))
      atTop (𝓝 0) := by simpa using hlog.const_mul (2 / log 2)
  have hl : Tendsto (fun N : ℕ => 1 - 2 / log 2 * (log (N : ℝ) / (N : ℝ) ^ θ))
      atTop (𝓝 1) := by simpa using tendsto_const_nhds.sub he
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hl tendsto_const_nhds
  · filter_upwards [hpow.eventually_gt_atTop 2, eventually_ge_atTop (1 : ℕ)] with N hNθ hN
    have hb := (chen_large_prime_correction_bounds N _ hNθ).1
    apply le_trans _ hb
    have hcard := chen_primeFactors_card_log N hN
    have hden : 0 < (N : ℝ) ^ θ - 1 := by linarith
    have hpowpos : 0 < (N : ℝ) ^ θ := by linarith
    have hh : (N.primeFactors.card : ℝ) / ((N : ℝ) ^ θ - 1) ≤
        2 / log 2 * (log (N : ℝ) / (N : ℝ) ^ θ) := by
      calc
        _ ≤ (log N / log 2) / ((N : ℝ) ^ θ - 1) := div_le_div_of_nonneg_right hcard hden.le
        _ ≤ 2 / log 2 * (log (N : ℝ) / (N : ℝ) ^ θ) := by
          have hl0 := Real.log_natCast_nonneg N
          have hl2 : 0 < log (2 : ℝ) := log_pos (by norm_num)
          apply (div_le_iff₀ hden).mpr
          field_simp
          nlinarith
    linarith
  · filter_upwards [hpow.eventually_gt_atTop 2] with N hNθ
    exact (chen_large_prime_correction_bounds N _ hNθ).2

/-- The normalized sifted twin product equals the full odd prime product divided by twice exp of minus Euler constant times twinC, multiplied by the large prime divisor correction. This holds for positive N and z at most N. BJS p. 37 equation 116. Instance N equal to 30 and z equal to 6. -/
theorem chen_twin_product_factorization (N : ℕ) (hN : 0 < N) (z : ℝ) (hzN : z ≤ N) :
    (∏ p ∈ (range N).filter (fun p : ℕ => p.Prime ∧ 2 < p ∧ (p : ℝ) < z ∧ ¬ p ∣ N),
      (1 - 1 / ((p : ℝ) - 1))) / U N =
    ((∏ p ∈ (range N).filter (fun p : ℕ => p.Prime ∧ 2 < p ∧ (p : ℝ) < z),
      (1 - 1 / ((p : ℝ) - 1))) /
      (2 * exp (-eulerMascheroniConstant) * twinC)) *
    ∏ p ∈ N.primeFactors.filter (fun p : ℕ => 2 < p ∧ z ≤ p),
      (1 - 1 / ((p : ℝ) - 1)) := by
  classical
  let f : ℕ → ℝ := fun p => 1 - 1 / ((p : ℝ) - 1)
  let S := (range N).filter (fun p : ℕ => p.Prime ∧ 2 < p ∧ (p : ℝ) < z)
  let D := N.primeFactors.filter (2 < ·)
  have hpos : ∀ p ∈ D, 0 < f p := by
    intro p hp
    have hp2 : (2 : ℝ) < p := by exact_mod_cast (mem_filter.mp hp).2
    dsimp [f]
    exact sub_pos.mpr ((div_lt_one (by linarith)).mpr (by linarith))
  have hsmall : D.filter (fun p : ℕ => (p : ℝ) < z) = S.filter (fun p => p ∣ N) := by
    ext p
    simp only [D, S, mem_filter, mem_range, Nat.mem_primeFactors]
    constructor
    · rintro ⟨⟨⟨hp, hd, _⟩, hp2⟩, hpz⟩
      have hpN : p < N := by exact_mod_cast (lt_of_lt_of_le hpz hzN)
      exact ⟨⟨hpN, hp, hp2, hpz⟩, hd⟩
    · rintro ⟨⟨hpN, hp, hp2, hpz⟩, hd⟩
      exact ⟨⟨⟨hp, hd, hN.ne'⟩, hp2⟩, hpz⟩
  have hsplitD : (∏ p ∈ D, f p) =
      (∏ p ∈ S.filter (fun p => p ∣ N), f p) *
        ∏ p ∈ N.primeFactors.filter (fun p : ℕ => 2 < p ∧ z ≤ p), f p := by
    have hh := prod_filter_mul_prod_filter_not D (fun p : ℕ => (p : ℝ) < z) f
    rw [hsmall] at hh
    have htail : D.filter (fun p : ℕ => ¬ (p : ℝ) < z) =
        N.primeFactors.filter (fun p : ℕ => 2 < p ∧ z ≤ p) := by
      ext p
      simp only [D, mem_filter, not_lt, and_assoc]
    rw [htail] at hh
    exact hh.symm
  have hsplitS : (∏ p ∈ S.filter (fun p => ¬ p ∣ N), f p) *
      (∏ p ∈ S.filter (fun p => p ∣ N), f p) = ∏ p ∈ S, f p := by
    rw [mul_comm]
    exact prod_filter_mul_prod_filter_not S (fun p => p ∣ N) f
  have hexcluded : S.filter (fun p => ¬ p ∣ N) =
      (range N).filter (fun p : ℕ => p.Prime ∧ 2 < p ∧ (p : ℝ) < z ∧ ¬ p ∣ N) := by
    ext p
    simp only [S, mem_filter, and_assoc]
  have hU : U N = (2 * exp (-eulerMascheroniConstant) * twinC) / (∏ p ∈ D, f p) := by
    unfold U
    rw [div_eq_mul_inv, ← prod_inv_distrib]
    congr 1
    apply prod_congr rfl
    intro p hp
    have hp2 : (2 : ℝ) < p := by exact_mod_cast (mem_filter.mp hp).2
    dsimp [f]
    have hf : 1 - 1 / ((p : ℝ) - 1) = ((p : ℝ) - 2) / ((p : ℝ) - 1) := by
      field_simp [show (p : ℝ) - 1 ≠ 0 by linarith]
      ring
    rw [hf, inv_div]
  change (∏ p ∈ _, f p) / U N = ((∏ p ∈ S, f p) / _) * ∏ p ∈ _, f p
  rw [← hexcluded, hU, div_div_eq_mul_div, hsplitD]
  rw [← mul_assoc, hsplitS]
  ring

/-- The finite product of one minus the reciprocal square of p minus one over odd primes below z tends to twinC as z tends to infinity. BJS p. 38 before equation 119. Instance any real cutoff sequence tending to infinity, including z equal to N. -/
theorem chen_twin_truncation_tendsto :
    Tendsto (fun z : ℝ => ∏ p ∈ (range ⌈z⌉₊).filter (fun p : ℕ => p.Prime ∧ 2 < p),
      (1 - 1 / ((p : ℝ) - 1) ^ 2)) atTop (𝓝 twinC) := by
  let s : Set ℕ := {p | p.Prime ∧ 2 < p}
  let f : ℕ → ℝ := fun p => 1 - 1 / ((p : ℝ) - 1) ^ 2
  have hh : HasProd (s.mulIndicator f) twinC :=
    hasProd_subtype_iff_mulIndicator.mp twinC_multipliable.hasProd
  have ht := hh.tendsto_prod_nat.comp (tendsto_nat_ceil_atTop (α := ℝ))
  simpa only [s, f, Set.mulIndicator, prod_filter, Function.comp_def, Set.mem_ofPred_eq] using ht

/-- For z greater than two, the odd twin sieve product below z equals twice the ordinary Euler prime product below z times the truncated twin constant product. BJS p. 38 before equation 119. Instance z equal to 4 gives both sides equal to one half. -/
theorem chen_odd_product_factorization (z : ℝ) (hz : 2 < z) :
    (∏ p ∈ (range ⌈z⌉₊).filter (fun p : ℕ => p.Prime ∧ 2 < p),
      (1 - 1 / ((p : ℝ) - 1))) =
    2 * (∏ p ∈ (range ⌈z⌉₊).filter Nat.Prime, (1 - 1 / (p : ℝ))) *
      ∏ p ∈ (range ⌈z⌉₊).filter (fun p : ℕ => p.Prime ∧ 2 < p),
        (1 - 1 / ((p : ℝ) - 1) ^ 2) := by
  classical
  let P := (range ⌈z⌉₊).filter Nat.Prime
  let O := (range ⌈z⌉₊).filter (fun p : ℕ => p.Prime ∧ 2 < p)
  have htwo : 2 ∈ P := mem_filter.mpr ⟨mem_range.mpr (Nat.lt_ceil.mpr hz), by decide⟩
  have herase : P.erase 2 = O := by
    ext p
    simp only [P, O, mem_erase, mem_filter, mem_range]
    constructor
    · rintro ⟨hne, hpz, hp⟩
      exact ⟨hpz, hp, by have := hp.two_le; omega⟩
    · rintro ⟨hpz, hp, hp2⟩
      exact ⟨by omega, hpz, hp⟩
  have hsplit : (∏ p ∈ O, (1 - 1 / (p : ℝ))) =
      2 * ∏ p ∈ P, (1 - 1 / (p : ℝ)) := by
    have hh := prod_erase_mul (s := P) (f := fun p : ℕ => (1 - 1 / (p : ℝ))) htwo
    rw [herase] at hh
    norm_num at hh
    simpa only [one_div] using (show (∏ p ∈ O, (1 - (p : ℝ)⁻¹)) = 2 * ∏ p ∈ P, (1 - (p : ℝ)⁻¹) by linarith)
  change (∏ p ∈ O, _) = 2 * (∏ p ∈ P, _) * ∏ p ∈ O, _
  rw [← hsplit, ← prod_mul_distrib]
  apply prod_congr rfl
  intro p hp
  have hp2 : (2 : ℝ) < p := by exact_mod_cast (mem_filter.mp hp).2.2
  field_simp [show (p : ℝ) ≠ 0 by linarith, show (p : ℝ) - 1 ≠ 0 by linarith]
  ring

/-- CONDITIONAL ON the ordinary Mertens product limit: the full odd twin sieve product times log of its cutoff divided by twice exp of minus Euler constant times twinC tends to one. BJS p. 38 equation 119. The finite cutoff 4 identity is checked separately. The cited global limit is not an unconditional instance. -/
theorem chen_odd_product_limit_of_mertens
    (hM : Tendsto (fun z : ℝ =>
      (∏ p ∈ (range ⌈z⌉₊).filter Nat.Prime, (1 - 1 / (p : ℝ))) * log z)
      atTop (𝓝 (exp (-eulerMascheroniConstant)))) :
    Tendsto (fun z : ℝ =>
      (∏ p ∈ (range ⌈z⌉₊).filter (fun p : ℕ => p.Prime ∧ 2 < p),
        (1 - 1 / ((p : ℝ) - 1))) * log z /
        (2 * exp (-eulerMascheroniConstant) * twinC)) atTop (𝓝 1) := by
  have hc : 2 * exp (-eulerMascheroniConstant) * twinC ≠ 0 := by
    have := twinC_pos
    positivity
  have ht := ((hM.const_mul 2).mul chen_twin_truncation_tendsto).div_const
    (2 * exp (-eulerMascheroniConstant) * twinC)
  rw [div_self hc] at ht
  apply ht.congr'
  filter_upwards [eventually_gt_atTop (2 : ℝ)] with z hz
  rw [chen_odd_product_factorization z hz]
  ring

/-- CONDITIONAL ON the ordinary Mertens product limit: for every theta greater than zero and at most one, the normalized product over odd primes below N to the power theta not dividing N tends to one. This is the sealed mertens_twin conclusion. BJS pp. 37 to 38 equations 116 to 119. Instance theta equal to one eighth meets both elementary hypotheses. The cited global input remains open. -/
theorem mertens_twin_of_euler_product (θ : ℝ) (h0 : 0 < θ) (h1 : θ ≤ 1)
    (hM : Tendsto (fun z : ℝ =>
      (∏ p ∈ (range ⌈z⌉₊).filter Nat.Prime, (1 - 1 / (p : ℝ))) * log z)
      atTop (𝓝 (exp (-eulerMascheroniConstant)))) :
    Tendsto (fun N : ℕ =>
      (∏ p ∈ (range N).filter (fun p : ℕ => p.Prime ∧ 2 < p ∧ (p : ℝ) < (N : ℝ) ^ θ ∧ ¬ p ∣ N),
        (1 - 1 / ((p : ℝ) - 1))) * log ((N : ℝ) ^ θ) / U N) atTop (𝓝 1) := by
  have hpow : Tendsto (fun N : ℕ => (N : ℝ) ^ θ) atTop atTop :=
    (tendsto_rpow_atTop h0).comp tendsto_natCast_atTop_atTop
  have ht := ((chen_odd_product_limit_of_mertens hM).comp hpow).mul
    (chen_large_prime_correction_tendsto θ h0)
  rw [mul_one] at ht
  apply ht.congr'
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with N hN
  have hNp : 0 < N := by omega
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hzN : (N : ℝ) ^ θ ≤ N := by
    calc
      _ ≤ (N : ℝ) ^ (1 : ℝ) := rpow_le_rpow_of_exponent_le hN1 h1
      _ = N := rpow_one _
  have hs : (range N).filter (fun p : ℕ => p.Prime ∧ 2 < p ∧ (p : ℝ) < (N : ℝ) ^ θ) =
      (range ⌈(N : ℝ) ^ θ⌉₊).filter (fun p : ℕ => p.Prime ∧ 2 < p) := by
    ext p
    simp only [mem_filter, mem_range, Nat.lt_ceil]
    constructor
    · rintro ⟨hpN, hp, hp2, hpz⟩
      exact ⟨hpz, hp, hp2⟩
    · rintro ⟨hpz, hp, hp2⟩
      exact ⟨by exact_mod_cast lt_of_lt_of_le hpz hzN, hp, hp2, hpz⟩
  have hf := chen_twin_product_factorization N hNp _ hzN
  rw [hs] at hf
  dsimp only [Function.comp_apply]
  have hh := congrArg (fun x : ℝ => x * log ((N : ℝ) ^ θ)) hf
  convert hh.symm using 1 <;> ring


/-- CONDITIONAL ON LevelBVTriples: the total absolute error for divisibility counts in B over moduli coprime to N has the stated BV bound. The main term counts members of T coprime to each modulus and divides by its totient. Switching identity BJS p. 35 equation 108 and the distribution hypothesis in the Theorem 51 argument on pp. 56 to 60. At N equal to 98 and d equal to 2 the finite switching set contains 75 and B contains 23. The global distribution input remains a hypothesis. -/
theorem remainder_bset_of_levelBVTriples (h : LevelBVTriples) :
    ∀ A : ℝ, 0 < A → ∃ B C : ℝ, ∀ N : ℕ, 2 ≤ N →
      ∑ d ∈ (Icc 1 ⌊√(N : ℝ) / log N ^ B⌋₊).filter (fun d => Nat.Coprime d N),
        |(#((BSet N ((N : ℝ) ^ ((1 : ℝ) / 8)) ((N : ℝ) ^ ((1 : ℝ) / 3))).filter (d ∣ ·)) : ℝ)
          - (#((TSet N ((N : ℝ) ^ ((1 : ℝ) / 8)) ((N : ℝ) ^ ((1 : ℝ) / 3))).filter
            fun m => Nat.Coprime m d) : ℝ) / (d.totient : ℝ)|
        ≤ C * N / log N ^ A := by
  intro A hA
  obtain ⟨B, C, hBC⟩ := h A hA
  refine ⟨B, C, fun N hN => ?_⟩
  let a : ℕ → ℕ := fun q => if Nat.Coprime q N then N else 1
  have ha : ∀ q, Nat.Coprime (a q) q := by
    intro q
    dsimp [a]
    split_ifs with hq
    · exact hq.symm
    · exact Nat.coprime_one_left q
  have hh := hBC N hN a ha
  apply le_trans _ hh
  calc
    _ = ∑ d ∈ (Icc 1 ⌊√(N : ℝ) / log N ^ B⌋₊).filter (fun d => Nat.Coprime d N),
        |(#((TSet N ((N : ℝ) ^ ((1 : ℝ) / 8)) ((N : ℝ) ^ ((1 : ℝ) / 3))).filter
            fun m => m % d = a d % d) : ℝ)
          - (#((TSet N ((N : ℝ) ^ ((1 : ℝ) / 8)) ((N : ℝ) ^ ((1 : ℝ) / 3))).filter
            fun m => Nat.Coprime m d) : ℝ) / (d.totient : ℝ)| := by
      apply sum_congr rfl
      intro d hd
      rw [card_bset_dvd]
      have had : a d = N := ite_eq_left (mem_filter.mp hd).2
      rw [had]
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => abs_nonneg _)

/-- Every prime divisor of a member of T is at least z when z is at most y. BJS p. 35 equation 108 and p. 56 before equation 179. Instance N equal to 98, z equal to 3, y equal to 5 and m equal to 75 with prime divisor 5. -/
theorem TSet_rough {N m : ℕ} {z y : ℝ} (hzy : z ≤ y) (hm : m ∈ TSet N z y)
    {p : ℕ} (hp : p.Prime) (hpm : p ∣ m) : z ≤ (p : ℝ) := by
  classical
  obtain ⟨hmN, hcop, p1, p2, p3, hp1, hp2, hp3, hz1, hy1, hy2, h23, rfl⟩ := mem_filter.mp hm
  rcases hp.dvd_mul.mp hpm with h12 | h3
  · rcases hp.dvd_mul.mp h12 with h1 | h2
    · have he : p = p1 := (Nat.prime_dvd_prime_iff_eq hp hp1).mp h1
      simpa [he] using hz1
    · have he : p = p2 := (Nat.prime_dvd_prime_iff_eq hp hp2).mp h2
      simpa [he] using hzy.trans hy2
  · have he : p = p3 := (Nat.prime_dvd_prime_iff_eq hp hp3).mp h3
    have h23R : (p2 : ℝ) ≤ p3 := by exact_mod_cast h23
    simpa [he] using (hzy.trans hy2).trans h23R

/-- If d is positive and every prime factor of d is below z, every member of T is coprime to d, so filtering T by coprimality to d changes nothing. Assume z at most y. BJS p. 35 equation 108. Instance N equal to 98, z equal to 3, y equal to 5 and d equal to 2. -/
theorem TSet_coprime_of_small_primeFactors {N d : ℕ} {z y : ℝ} (hzy : z ≤ y)
    (hd : d ≠ 0) (hsmall : ∀ p ∈ d.primeFactors, (p : ℝ) < z) :
    (TSet N z y).filter (fun m => Nat.Coprime m d) = TSet N z y := by
  classical
  apply filter_eq_self.mpr
  intro m hm
  apply Nat.coprime_of_dvd' (fun p hp hpm hpd => ?_)
  have hmem : p ∈ d.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpd, hd⟩
  exact False.elim ((not_lt_of_ge (TSet_rough hzy hm hp hpm)) (hsmall p hmem))

/-- For every positive theta and every real B, the logarithmic sieve parameter with level square root N divided by log N to the power B and cutoff N to the power theta tends to one divided by twice theta. Derived substitution into BJS p. 5 equation 6. Instance theta equal to one eighth and B equal to zero gives limit four. -/
theorem chen_sieve_parameter_tendsto (θ B : ℝ) (hθ : 0 < θ) :
    Tendsto (fun N : ℕ => log (√(N : ℝ) / log N ^ B) / log ((N : ℝ) ^ θ))
      atTop (𝓝 (1 / (2 * θ))) := by
  have hlog : Tendsto (fun N : ℕ => log (N : ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hsmall : Tendsto (fun N : ℕ => log (log (N : ℝ)) / log N) atTop (𝓝 0) :=
    isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp hlog
  have hh := ((tendsto_const_nhds.sub (hsmall.const_mul B)).div_const θ :
    Tendsto (fun N : ℕ => ((1 / 2 : ℝ) - B * (log (log (N : ℝ)) / log N)) / θ)
      atTop (𝓝 (((1 / 2 : ℝ) - B * 0) / θ)))
  have hvalue : (((1 / 2 : ℝ) - B * 0) / θ) = 1 / (2 * θ) := by
    rw [mul_zero, sub_zero, div_mul_eq_div_div]
  rw [hvalue] at hh
  apply hh.congr'
  filter_upwards [eventually_ge_atTop (2 : ℕ)] with N hN
  have hNp : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hLp : 0 < log (N : ℝ) := log_pos (by exact_mod_cast (show 1 < N by omega))
  rw [log_div (sqrt_pos_of_pos hNp).ne' (rpow_pos_of_pos hLp B).ne',
    log_sqrt hNp.le, log_rpow hLp, log_rpow hNp]
  field_simp

/-- For every positive modulus p, the number of members of T divisible by p is at most the floor of N divided by p. Derived elementary count for BJS p. 35 equation 108 and the p. 56 switching setup. Instance N equal to 98, p equal to 3, z equal to 3 and y equal to 5 contains the triple 75. -/
theorem card_TSet_multiples_le (N p : ℕ) (hp : 0 < p) (z y : ℝ) :
    #((TSet N z y).filter (p ∣ ·)) ≤ N / p := by
  classical
  have hmpos : ∀ m ∈ TSet N z y, 0 < m := by
    intro m hm
    obtain ⟨_, _, p1, p2, p3, hp1, hp2, hp3, _, _, _, _, rfl⟩ := mem_filter.mp hm
    exact Nat.mul_pos (Nat.mul_pos hp1.pos hp2.pos) hp3.pos
  have hh : #((TSet N z y).filter (p ∣ ·)) ≤ #(Icc 1 (N / p)) := by
    apply card_le_card_of_injOn (fun m => m / p)
    · intro m hm
      obtain ⟨hmT, hpm⟩ := mem_filter.mp hm
      have hmN : m ≤ N := (mem_range.mp (mem_filter.mp hmT).1).le
      have hple : p ≤ m := Nat.le_of_dvd (hmpos m hmT) hpm
      exact mem_Icc.mpr ⟨Nat.div_pos hple hp, Nat.div_le_div_right hmN⟩
    · intro a ha b hb hab
      dsimp only at hab
      have hpa := (mem_filter.mp ha).2
      have hpb := (mem_filter.mp hb).2
      calc
        a = a / p * p := (Nat.div_mul_cancel hpa).symm
        _ = b / p * p := by rw [hab]
        _ = b := Nat.div_mul_cancel hpb
  simpa using hh

/-- For positive d and z at most y, the number of members of T not coprime to d is at most the sum of floor N divided by p over prime factors p of d at least z. Derived finite correction for BJS p. 56 switching setup. Instance N equal to 98, d equal to 15, z equal to 3 and y equal to 5 contains the excluded triple 75. -/
theorem card_TSet_not_coprime_le (N d : ℕ) (hd : d ≠ 0) (z y : ℝ) (hzy : z ≤ y) :
    #((TSet N z y).filter (fun m => ¬ Nat.Coprime m d)) ≤
      ∑ p ∈ d.primeFactors.filter (fun p : ℕ => z ≤ p), N / p := by
  classical
  let P := d.primeFactors.filter (fun p : ℕ => z ≤ p)
  have hcover : (TSet N z y).filter (fun m => ¬ Nat.Coprime m d) ⊆
      P.biUnion (fun p => (TSet N z y).filter (p ∣ ·)) := by
    intro m hm
    obtain ⟨hmT, hbad⟩ := mem_filter.mp hm
    obtain ⟨p, hp, hpm, hpd⟩ := Nat.Prime.not_coprime_iff_dvd.mp hbad
    refine mem_biUnion.mpr ⟨p, ?_, mem_filter.mpr ⟨hmT, hpm⟩⟩
    exact mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hp, hpd, hd⟩, TSet_rough hzy hmT hp hpm⟩
  apply (card_le_card hcover).trans (card_biUnion_le.trans ?_)
  apply sum_le_sum
  intro p hp
  exact card_TSet_multiples_le N p (Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1).pos z y

/-- For every real B, the lower sieve function at level square root N divided by log N to the power B and cutoff N to the power one eighth tends to exp of Euler constant times log 3 divided by two. Derived from BJS p. 5 equation 6 and the f of four value used in Theorem 44. Instance B equal to zero. -/
theorem chen_lower_sieve_coefficient_tendsto (B : ℝ) :
    Tendsto (fun N : ℕ => LeanLab.AlmostPrimeSums.Decomp1527a.fsieve (log (√(N : ℝ) / log N ^ B) /
      log ((N : ℝ) ^ ((1 : ℝ) / 8)))) atTop
      (𝓝 (exp eulerMascheroniConstant * log 3 / 2)) := by
  have hp := chen_sieve_parameter_tendsto ((1 : ℝ) / 8) B (by norm_num)
  norm_num at hp
  have hc : ContinuousAt LeanLab.AlmostPrimeSums.Decomp1527a.fsieve (4 : ℝ) :=
    LeanLab.AlmostPrimeSums.Decomp1527a.fsieve_continuousOn.continuousAt (isOpen_Ioi.mem_nhds (by norm_num))
  have hh := hc.tendsto.comp hp
  rwa [LeanLab.AlmostPrimeSums.Decomp1527a.fsieve_four] at hh

/-- For every real B, the upper sieve function at level square root N divided by log N to the power B and cutoff N to the power one third tends to four times exp of Euler constant divided by three. Derived from BJS p. 5 equation 6 and the F of three halves value used in Theorem 51. Instance B equal to zero. -/
theorem chen_switched_sieve_coefficient_tendsto (B : ℝ) :
    Tendsto (fun N : ℕ => LeanLab.AlmostPrimeSums.Decomp1527a.Fsieve (log (√(N : ℝ) / log N ^ B) /
      log ((N : ℝ) ^ ((1 : ℝ) / 3)))) atTop
      (𝓝 (4 * exp eulerMascheroniConstant / 3)) := by
  have hp := chen_sieve_parameter_tendsto ((1 : ℝ) / 3) B (by norm_num)
  norm_num at hp
  have hc : ContinuousAt LeanLab.AlmostPrimeSums.Decomp1527a.Fsieve (3 / 2 : ℝ) :=
    LeanLab.AlmostPrimeSums.Decomp1527a.Fsieve_continuousOn.continuousAt (isOpen_Ioi.mem_nhds (by norm_num))
  have hh := hc.tendsto.comp hp
  have hv : LeanLab.AlmostPrimeSums.Decomp1527a.Fsieve (3 / 2 : ℝ) = 4 * exp eulerMascheroniConstant / 3 := by
    rw [LeanLab.AlmostPrimeSums.Decomp1527a.Fsieve, ite_eq_left (by norm_num)]
    ring
  rwa [hv] at hh

/-- For positive d and positive z at most y, the real cardinality of triples not coprime to d is at most log d divided by log 2 times N divided by z. Derived from BJS p. 35 equation 108 and the p. 56 switching setup. Instance N equal to 98, d equal to 15, z equal to 3 and y equal to 5. -/
theorem card_TSet_not_coprime_real_le (N d : ℕ) (hd : 1 ≤ d) (z y : ℝ)
    (hz : 0 < z) (hzy : z ≤ y) :
    (#((TSet N z y).filter (fun m => ¬ Nat.Coprime m d)) : ℝ) ≤
      (log d / log 2) * ((N : ℝ) / z) := by
  classical
  have hh := card_TSet_not_coprime_le N d (by omega) z y hzy
  have hsum : ((∑ p ∈ d.primeFactors.filter (fun p : ℕ => z ≤ p), N / p : ℕ) : ℝ) ≤
      (∑ p ∈ d.primeFactors.filter (fun p : ℕ => z ≤ p), (N : ℝ) / p : ℝ) := by
    push_cast
    apply sum_le_sum
    intro p hp
    have hp0 : 0 < p := (Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1).pos
    apply (le_div_iff₀ (by exact_mod_cast hp0 : (0 : ℝ) < p)).mpr
    exact_mod_cast Nat.div_mul_le_self N p
  calc
    _ ≤ ((∑ p ∈ d.primeFactors.filter (fun p : ℕ => z ≤ p), N / p : ℕ) : ℝ) := by exact_mod_cast hh
    _ ≤ ∑ p ∈ d.primeFactors.filter (fun p : ℕ => z ≤ p), (N : ℝ) / p := hsum
    _ ≤ ∑ _p ∈ d.primeFactors.filter (fun p : ℕ => z ≤ p), (N : ℝ) / z := by
      apply sum_le_sum
      intro p hp
      exact div_le_div_of_nonneg_left (by positivity) hz (mem_filter.mp hp).2
    _ = (#(d.primeFactors.filter (fun p : ℕ => z ≤ p)) : ℝ) * ((N : ℝ) / z) := by simp
    _ ≤ (d.primeFactors.card : ℝ) * ((N : ℝ) / z) := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact_mod_cast card_le_card (filter_subset _ _)
    _ ≤ _ := mul_le_mul_of_nonneg_right (chen_primeFactors_card_log d hd) (by positivity)

/-- There is an absolute positive C such that the sum over moduli d from one to D of the number of triples not coprime to d divided by phi of d is at most C times N divided by z times one plus log D squared, whenever zero is less than z and z is at most y. Derived finite correction for BJS p. 56 switching setup. Instance N equal to 98, D equal to 10, z equal to 3 and y equal to 5. -/
theorem sum_TSet_coprime_loss_le :
    ∃ C : ℝ, 0 < C ∧ ∀ N D : ℕ, ∀ z y : ℝ, 0 < z → z ≤ y →
      ∑ d ∈ Icc 1 D,
        (#((TSet N z y).filter (fun m => ¬ Nat.Coprime m d)) : ℝ) / (d.totient : ℝ) ≤
      C * ((N : ℝ) / z) * (1 + log D) ^ 2 := by
  obtain ⟨C, hC, hsum⟩ := LeanLab.PNTPort.BV.sum_inv_totient_le
  have hlog2 : 0 < log (2 : ℝ) := log_pos (by norm_num)
  refine ⟨C / log 2, div_pos hC hlog2, fun N D z y hz hzy => ?_⟩
  by_cases hD : D = 0
  · subst D
    simp only [Icc_eq_empty_of_lt (by norm_num : (0 : ℕ) < 1), sum_empty, Nat.cast_zero, log_zero, add_zero, one_pow, mul_one]
    positivity
  have hD1 : 1 ≤ D := by omega
  have hLD : 0 ≤ log (D : ℝ) := log_nonneg (by exact_mod_cast hD1)
  let K : ℝ := (1 + log D) / log 2 * ((N : ℝ) / z)
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hterm : ∀ d ∈ Icc 1 D,
      (#((TSet N z y).filter (fun m => ¬ Nat.Coprime m d)) : ℝ) ≤ K := by
    intro d hd
    have hd1 := (mem_Icc.mp hd).1
    have hdD := (mem_Icc.mp hd).2
    have hh := card_TSet_not_coprime_real_le N d hd1 z y hz hzy
    apply hh.trans
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    apply div_le_div_of_nonneg_right _ hlog2.le
    have hlog := log_le_log (by exact_mod_cast (show 0 < d by omega))
      (by exact_mod_cast hdD : (d : ℝ) ≤ D)
    linarith
  calc
    _ ≤ ∑ d ∈ Icc 1 D, K / (d.totient : ℝ) := by
      apply sum_le_sum
      intro d hd
      exact div_le_div_of_nonneg_right (hterm d hd) (by positivity)
    _ = K * ∑ d ∈ Icc 1 D, 1 / (d.totient : ℝ) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro d hd
      ring
    _ ≤ K * (C * (1 + log D)) := mul_le_mul_of_nonneg_left (hsum D) hK
    _ = _ := by dsimp [K]; ring

/-- The sum of absolute B remainder errors against full T mass is at most the sum against the coprime T mass plus the total coprimality loss divided by phi. This holds for every finite set of moduli. Derived triangle inequality for BJS p. 56 switching setup and the LevelBVTriples normalization. Instance N equal to 98, z equal to 3, y equal to 5 and modulus set consisting of 2. -/
theorem bset_full_mass_remainder_le (N : ℕ) (z y : ℝ) (s : Finset ℕ) :
    ∑ d ∈ s,
      |(#((BSet N z y).filter (d ∣ ·)) : ℝ) - (#(TSet N z y) : ℝ) / (d.totient : ℝ)| ≤
    (∑ d ∈ s,
      |(#((BSet N z y).filter (d ∣ ·)) : ℝ) -
        (#((TSet N z y).filter (fun m => Nat.Coprime m d)) : ℝ) / (d.totient : ℝ)|) +
    ∑ d ∈ s,
      (#((TSet N z y).filter (fun m => ¬ Nat.Coprime m d)) : ℝ) / (d.totient : ℝ) := by
  classical
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro d hd
  have hc := card_filter_add_card_filter_not (s := TSet N z y) (fun m => Nat.Coprime m d)
  have hcr : (#(TSet N z y) : ℝ) =
      (#((TSet N z y).filter (fun m => Nat.Coprime m d)) : ℝ) +
      (#((TSet N z y).filter (fun m => ¬ Nat.Coprime m d)) : ℝ) := by
    exact_mod_cast hc.symm
  rw [hcr, add_div, sub_add_eq_sub_sub]
  have hh := abs_sub ((#((BSet N z y).filter (d ∣ ·)) : ℝ) -
    (#((TSet N z y).filter (fun m => Nat.Coprime m d)) : ℝ) / (d.totient : ℝ))
    ((#((TSet N z y).filter (fun m => ¬ Nat.Coprime m d)) : ℝ) / (d.totient : ℝ))
  rwa [abs_of_nonneg (by positivity :
    0 ≤ (#((TSet N z y).filter (fun m => ¬ Nat.Coprime m d)) : ℝ) / (d.totient : ℝ))] at hh

/-- CONDITIONAL ON LevelBVTriples: there is a positive absolute K such that every positive distribution exponent A admits B and C with the full T mass B remainder bounded by C times N divided by log N to the power A plus K times N divided by z times one plus log D squared. Here z is N to the power one eighth, y is N to the power one third and D is the natural floor of the BV level. Derived from BJS p. 56 switching setup and the cited triple distribution input. Finite instance N equal to 98 has the triple 75. The global distribution input remains a hypothesis. -/
theorem remainder_bset_full_mass_of_levelBVTriples (h : LevelBVTriples) :
    ∃ K : ℝ, 0 < K ∧ ∀ A : ℝ, 0 < A → ∃ B C : ℝ, ∀ N : ℕ, 2 ≤ N →
      let z := (N : ℝ) ^ ((1 : ℝ) / 8)
      let y := (N : ℝ) ^ ((1 : ℝ) / 3)
      let D := ⌊√(N : ℝ) / log N ^ B⌋₊
      ∑ d ∈ (Icc 1 D).filter (fun d => Nat.Coprime d N),
        |(#((BSet N z y).filter (d ∣ ·)) : ℝ) - (#(TSet N z y) : ℝ) / (d.totient : ℝ)| ≤
      C * N / log N ^ A + K * ((N : ℝ) / z) * (1 + log D) ^ 2 := by
  classical
  obtain ⟨K, hK, hLoss⟩ := sum_TSet_coprime_loss_le
  refine ⟨K, hK, fun A hA => ?_⟩
  obtain ⟨B, C, hBC⟩ := remainder_bset_of_levelBVTriples h A hA
  refine ⟨B, C, fun N hN => ?_⟩
  let z := (N : ℝ) ^ ((1 : ℝ) / 8)
  let y := (N : ℝ) ^ ((1 : ℝ) / 3)
  let D := ⌊√(N : ℝ) / log N ^ B⌋₊
  let s := (Icc 1 D).filter (fun d => Nat.Coprime d N)
  have hz : 0 < z := rpow_pos_of_pos (by exact_mod_cast (show 0 < N by omega)) _
  have hzy : z ≤ y := rpow_le_rpow_of_exponent_le
    (by exact_mod_cast (show 1 ≤ N by omega)) (by norm_num)
  have hsmall : (∑ d ∈ s,
      (#((TSet N z y).filter (fun m => ¬ Nat.Coprime m d)) : ℝ) / (d.totient : ℝ)) ≤
      K * ((N : ℝ) / z) * (1 + log D) ^ 2 := by
    apply le_trans _ (hLoss N D z y hz hzy)
    exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => by positivity)
  exact (bset_full_mass_remainder_le N z y s).trans (add_le_add (hBC N hN) hsmall)

/-- There exists a positive real c such that the ordinary Euler prime product through floor x times log x tends to c. This proves the existence part used in BJS p. 38 equation 119 from the proved Mertens block bounds. It does not identify c as exp of minus Euler constant. The theorem has no hypotheses. The cutoff x equal to 4 gives product one third and a positive logarithmic factor. -/
theorem exists_positive_euler_product_limit :
    ∃ c : ℝ, 0 < c ∧
      Tendsto (fun x : ℝ => LeanLab.ChenPrimeExceptional.Task101.eulerProduct ⌊x⌋₊ * log x) atTop (𝓝 c) := by
  let F : ℝ → ℝ := fun x => log (LeanLab.ChenPrimeExceptional.Task101.eulerProduct ⌊x⌋₊) + log (log x)
  let g : ℝ → ℝ := fun x => 4 / log x + (1 / 2 : ℝ) / (⌊x⌋₊ : ℝ)
  have hg1 : Tendsto (fun x : ℝ => 4 / log x) atTop (𝓝 0) :=
    tendsto_log_atTop.const_div_atTop 4
  have hf : Tendsto (fun x : ℝ => (⌊x⌋₊ : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp tendsto_nat_floor_atTop
  have hg2 := hf.const_div_atTop (1 / 2 : ℝ)
  have hg : Tendsto g atTop (𝓝 0) := by simpa [g] using hg1.add hg2
  have hmod : ∀ x y : ℝ, 2 ≤ y → y ≤ x → |F x - F y| ≤ g y := by
    intro x y hy hyx
    have hmy : 2 ≤ ⌊y⌋₊ := Nat.le_floor hy
    have hsplit := LeanLab.ChenPrimeExceptional.Task101.eulerProduct_split (Nat.floor_mono hyx)
    have hpos1 := LeanLab.ChenPrimeExceptional.Task101.eulerProduct_pos ⌊y⌋₊
    have hpos2 := LeanLab.ChenPrimeExceptional.Task101.eulerBlock_pos (w := ⌊x⌋₊) hmy
    calc
      _ = |log (LeanLab.ChenPrimeExceptional.Task101.eulerBlock ⌊y⌋₊ ⌊x⌋₊) + (log (log x) - log (log y))| := by
        dsimp only [F]
        rw [hsplit, log_mul hpos1.ne' hpos2.ne']
        congr 1
        ring
      _ ≤ _ := by
        have hh := LeanLab.AlmostPrimes.Decomp1528b.mertens3_block hy hyx
        simpa only [LeanLab.ChenPrimeExceptional.Task101.eulerBlock, g, div_mul_eq_div_div] using hh
  obtain ⟨B, hB⟩ := LeanLab.AlmostPrimes.Decomp1528b.exists_limit_of_modulus F g 2 hg hmod
  have hl : Tendsto F atTop (𝓝 B) := by
    have hlow : Tendsto (fun x => B - g x) atTop (𝓝 B) := by
      simpa using tendsto_const_nhds.sub hg
    have hupp : Tendsto (fun x => B + g x) atTop (𝓝 B) := by
      simpa using tendsto_const_nhds.add hg
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hupp
    · filter_upwards [eventually_ge_atTop (2 : ℝ)] with x hx
      have hh := (abs_le.mp (hB x hx)).1
      linarith
    · filter_upwards [eventually_ge_atTop (2 : ℝ)] with x hx
      have hh := (abs_le.mp (hB x hx)).2
      linarith
  refine ⟨exp B, exp_pos _, ?_⟩
  have ht := continuous_exp.continuousAt.tendsto.comp hl
  apply ht.congr'
  filter_upwards [eventually_ge_atTop (2 : ℝ)] with x hx
  dsimp only [F, Function.comp_apply]
  rw [exp_add, exp_log (LeanLab.ChenPrimeExceptional.Task101.eulerProduct_pos _), exp_log (log_pos (by linarith))]

/-- For every real cutoff x, the ordinary Euler prime product through floor x is at most the product over primes strictly below x. That strict product is at most the Euler product through floor of x minus one. Derived cutoff comparison for the Mertens input in BJS p. 38. Instance x equal to 4 gives the same product one third in all three places. -/
theorem strict_euler_product_bounds (x : ℝ) :
    LeanLab.ChenPrimeExceptional.Task101.eulerProduct ⌊x⌋₊ ≤ (∏ p ∈ (range ⌈x⌉₊).filter Nat.Prime, (1 - 1 / (p : ℝ))) ∧
    (∏ p ∈ (range ⌈x⌉₊).filter Nat.Prime, (1 - 1 / (p : ℝ))) ≤ LeanLab.ChenPrimeExceptional.Task101.eulerProduct ⌊x - 1⌋₊ := by
  classical
  let S := (range ⌈x⌉₊).filter Nat.Prime
  let P := (Icc 1 ⌊x⌋₊).filter Nat.Prime
  let Q := (Icc 1 ⌊x - 1⌋₊).filter Nat.Prime
  have hSP : S ⊆ P := by
    intro p hp
    obtain ⟨hpR, hpP⟩ := mem_filter.mp hp
    have hpx : (p : ℝ) < x := Nat.lt_ceil.mp (mem_range.mp hpR)
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hpP.pos, Nat.le_floor hpx.le⟩, hpP⟩
  have hQS : Q ⊆ S := by
    intro p hp
    obtain ⟨hpI, hpP⟩ := mem_filter.mp hp
    have hpx : (p : ℝ) < x := by
      have hh := (Nat.le_floor_iff' hpP.ne_zero).mp (mem_Icc.mp hpI).2
      linarith
    exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_ceil.mpr hpx), hpP⟩
  have hpos : ∀ p : ℕ, p.Prime → 0 ≤ 1 - 1 / (p : ℝ) := by
    intro p hp
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
    have hh : (1 : ℝ) / p ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
    linarith
  have hle : ∀ p : ℕ, (1 - 1 / (p : ℝ)) ≤ 1 := fun p => sub_le_self _ (by positivity)
  constructor
  · exact prod_le_prod_of_subset_of_le_one₀ hSP
      (fun p hp => hpos p (mem_filter.mp hp).2) (fun p _ _ => hle p)
  · exact prod_le_prod_of_subset_of_le_one₀ hQS
      (fun p hp => hpos p (mem_filter.mp hp).2) (fun p _ _ => hle p)

/-- There exists a positive c such that the ordinary Euler prime product over primes strictly below x times log x tends to c. This proves the strict cutoff existence part of the Mertens input in BJS p. 38 equation 119. The value of c is not identified here. The theorem has no hypotheses and supplies its own positive witness. -/
theorem exists_positive_strict_euler_product_limit :
    ∃ c : ℝ, 0 < c ∧ Tendsto (fun x : ℝ =>
      (∏ p ∈ (range ⌈x⌉₊).filter Nat.Prime, (1 - 1 / (p : ℝ))) * log x) atTop (𝓝 c) := by
  obtain ⟨c, hc, hlim⟩ := exists_positive_euler_product_limit
  have hshift : Tendsto (fun x : ℝ => x - 1) atTop atTop := by
    simpa only [sub_eq_add_neg, id_eq] using
      (tendsto_atTop_add_const_right atTop (-1 : ℝ) tendsto_id)
  have hratio : Tendsto (fun x : ℝ => x / (x - 1)) atTop (𝓝 1) := by
    have hh : Tendsto (fun x : ℝ => 1 + 1 / (x - 1)) atTop (𝓝 (1 + 0)) :=
      tendsto_const_nhds.add (hshift.const_div_atTop (1 : ℝ))
    rw [add_zero] at hh
    apply hh.congr'
    filter_upwards [eventually_ge_atTop (2 : ℝ)] with x hx
    have hn : x - 1 ≠ 0 := by linarith
    field_simp
    ring
  have heq : Asymptotics.IsEquivalent atTop (fun x : ℝ => x) (fun x => x - 1) :=
    Asymptotics.isEquivalent_of_tendsto_one hratio
  have hlogeq := heq.log hshift
  have hlogne := (tendsto_log_atTop.comp hshift).eventually_ne_atTop 0
  have hlogratio : Tendsto (fun x : ℝ => log x / log (x - 1)) atTop (𝓝 1) :=
    (Asymptotics.isEquivalent_iff_tendsto_one hlogne).mp hlogeq
  have hupper0 := (hlim.comp hshift).mul hlogratio
  rw [mul_one] at hupper0
  have hupper : Tendsto (fun x : ℝ => LeanLab.ChenPrimeExceptional.Task101.eulerProduct ⌊x - 1⌋₊ * log x) atTop (𝓝 c) := by
    apply hupper0.congr'
    filter_upwards [eventually_ge_atTop (3 : ℝ)] with x hx
    have hn : log (x - 1) ≠ 0 := (log_pos (by linarith)).ne'
    dsimp only [Function.comp_apply]
    field_simp
  refine ⟨c, hc, ?_⟩
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hlim hupper
  · filter_upwards [eventually_ge_atTop (3 : ℝ)] with x hx
    exact mul_le_mul_of_nonneg_right (strict_euler_product_bounds x).1 (log_nonneg (by linarith))
  · filter_upwards [eventually_ge_atTop (3 : ℝ)] with x hx
    exact mul_le_mul_of_nonneg_right (strict_euler_product_bounds x).2 (log_nonneg (by linarith))

/-!
Mertens' third theorem with its exact constant, ported privately.

The block below is a verbatim copy (namespace `Port1527c`) of
`LeanLab/BS2022GRH/PortedMertens.lean` in this repository, itself an adaptation for CODEX
task224 of `prove2me/TaoFivePrimes_reciprocal_prime_mertens_limit.lean` (Prove2Me id
415d7119-0292-4cbd-9e1f-bc7d99cde221, accepted author xuanji), whose underlying development
is by the PrimeNumberTheoremAnd contributors, Apache License 2.0,
revision 55270df807213fc3584523d09e0311d7dc073ff5.
Copyright the PrimeNumberTheoremAnd contributors.

It is reproduced here because `LeanLab.AlmostPrimeSums.Decomp1527c.lean` has frozen imports and
cannot import that module, but its leaf `mertens_constant_identification` closes from it.
The only edits are the namespace wrapper and the three `simp only [mem_Ioi]` steps, which had to
be written `Set.mem_Ioi` because this file opens `Finset` at the top level.
-/

namespace Port1527c

open _root_.Real
open Filter Asymptotics

theorem inv_log_eq_o_one : (fun x ↦ 1 / log x) =o[atTop] (fun _ ↦ (1:ℝ)) := by
    rw [isLittleO_one_iff]
    convert tendsto_log_atTop.inv_tendsto_atTop using 1
    ext; simp

section Issue1584
open MeasureTheory Set Filter Topology

/-- The integrand `log v * exp (-v)` is integrable on `Ioi 0`. -/
private lemma integrableOn_log_mul_exp_neg :
    IntegrableOn (fun v : ℝ => Real.log v * Real.exp (-v)) (Ioi 0) := by
  rw [← Set.Ioc_union_Ioi_eq_Ioi (zero_le_one' ℝ), integrableOn_union]
  constructor
  · -- On `Ioc 0 1`: dominate by `|log v|`, which is integrable.
    have hlog : IntegrableOn (fun v : ℝ => Real.log v) (Ioc 0 1) volume := by
      have := (intervalIntegral.intervalIntegrable_log' (a := 0) (b := 1))
      rwa [intervalIntegrable_iff_integrableOn_Ioc_of_le (zero_le_one' ℝ)] at this
    apply Integrable.mono' hlog.norm
    · apply (Measurable.aestronglyMeasurable ?_)
      exact (Real.measurable_log.mul (Real.measurable_exp.comp measurable_neg))
    · filter_upwards [self_mem_ae_restrict measurableSet_Ioc] with v hv
      rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
      have h1 : |Real.exp (-v)| = Real.exp (-v) := abs_of_pos (Real.exp_pos _)
      have h2 : Real.exp (-v) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [hv.1])
      rw [h1]
      nlinarith [abs_nonneg (Real.log v), Real.exp_pos (-v)]
  · -- On `Ioi 1`: dominate by `2 * exp (-v/2)`, integrable.
    have hexp : IntegrableOn (fun v : ℝ => (2 : ℝ) * Real.exp ((-1/2) * v)) (Ioi 1) volume := by
      exact (integrableOn_exp_mul_Ioi (by norm_num : (-1/2 : ℝ) < 0) 1).const_mul 2
    apply Integrable.mono' hexp
    · apply (Measurable.aestronglyMeasurable ?_)
      exact (Real.measurable_log.mul (Real.measurable_exp.comp measurable_neg))
    · filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with v hv
      have hv1 : (1 : ℝ) ≤ v := le_of_lt hv
      have hvpos : (0 : ℝ) < v := by linarith
      rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
      have hlogabs : |Real.log v| = Real.log v :=
        abs_of_nonneg (Real.log_nonneg hv1)
      have hexpabs : |Real.exp (-v)| = Real.exp (-v) := abs_of_pos (Real.exp_pos _)
      rw [hlogabs, hexpabs]
      -- `log v ≤ v`
      have hlogv : Real.log v ≤ v := (Real.log_le_sub_one_of_pos hvpos).trans (by linarith)
      -- `v ≤ 2 * exp (v/2)`
      have hvexp : v ≤ 2 * Real.exp (v/2) := by
        have := Real.add_one_le_exp (v/2)
        nlinarith [Real.exp_pos (v/2)]
      -- combine: log v * exp(-v) ≤ v * exp(-v) ≤ 2 exp(v/2) exp(-v) = 2 exp(-v/2)
      have hstep : Real.log v * Real.exp (-v) ≤ 2 * Real.exp (v/2) * Real.exp (-v) := by
        apply mul_le_mul_of_nonneg_right (hlogv.trans hvexp) (le_of_lt (Real.exp_pos _))
      have heq : 2 * Real.exp (v/2) * Real.exp (-v) = 2 * Real.exp ((-1/2) * v) := by
        rw [mul_assoc, ← Real.exp_add]
        ring_nf
      rw [heq] at hstep
      exact hstep

/-- Helper: `∫_0^∞ log t · e^{-t} dt = Γ'(1)` (real). -/
private lemma integral_log_mul_exp_neg_eq_deriv_Gamma :
    ∫ t in Ioi (0:ℝ), Real.log t * Real.exp (-t) = deriv Real.Gamma 1 := by
  set I : ℝ := ∫ t in Ioi (0:ℝ), Real.log t * Real.exp (-t) with hI
  -- Step 1: derivative of GammaIntegral at 1.
  have h1 := Complex.hasDerivAt_GammaIntegral (s := (1 : ℂ)) (by norm_num)
  -- Step 2: simplify the integrand to `↑(log t * exp (-t))` and pull out `ofReal`.
  have hval : (∫ t : ℝ in Ioi 0, (↑t : ℂ) ^ ((1 : ℂ) - 1) * (↑(Real.log t) * ↑(Real.exp (-t))))
      = (I : ℂ) := by
    have key : ∀ t : ℝ, (↑t : ℂ) ^ ((1 : ℂ) - 1) * (↑(Real.log t) * ↑(Real.exp (-t)))
        = ((Real.log t * Real.exp (-t) : ℝ) : ℂ) := by
      intro t
      rw [sub_self, Complex.cpow_zero, one_mul, Complex.ofReal_mul]
    simp_rw [key]
    rw [integral_complex_ofReal, hI]
  rw [hval] at h1
  -- Step 3: transfer to Complex.Gamma (agrees with GammaIntegral on `{re > 0}`).
  have h2 : HasDerivAt Complex.Gamma (I : ℂ) 1 := by
    apply h1.congr_of_eventuallyEq
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds
      (show (0:ℝ) < (1:ℂ).re by norm_num)] with z hz
    exact Complex.Gamma_eq_integral hz
  -- Step 4: transfer ℂ → ℝ.
  have h3 := h2.real_of_complex
  have h4 : HasDerivAt Real.Gamma I 1 := by
    have hcongr : (fun x : ℝ => (Complex.Gamma ↑x).re) = Real.Gamma := by
      funext x
      rw [Complex.Gamma_ofReal, Complex.ofReal_re]
    rw [hcongr, Complex.ofReal_re] at h3
    exact h3
  rw [← h4.deriv]

/-- Core of #1584, stated with explicit qualifiers (outside `namespace Mertens`,
where `Finset` is open and would clash with `Set.Ioi`). -/
private theorem mul_integ_log_log_eq_aux (s : ℝ) (hs : 1 < s) :
    (s - 1) * ∫ x in Ioi (1:ℝ), Real.log (Real.log x) * x ^ (-s) =
      - Real.log (s - 1) + deriv Real.Gamma 1 := by
  have hs0 : 0 < s - 1 := by linarith
  set f : ℝ → ℝ := fun x => (s - 1) * Real.log x with hf_def
  set f' : ℝ → ℝ := fun x => (s - 1) / x with hf'_def
  set g : ℝ → ℝ := fun u => (Real.log u - Real.log (s - 1)) * Real.exp (-u) with hg_def
  -- f 1 = 0
  have hf1 : f 1 = 0 := by simp [hf_def]
  -- ContinuousOn f (Ici 1)
  have hf_cont : ContinuousOn f (Ici 1) := by
    apply ContinuousOn.mul continuousOn_const
    apply Real.continuousOn_log.mono
    intro x hx
    simp only [Set.mem_Ici] at hx
    simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
    linarith
  -- Tendsto f atTop atTop
  have hft : Tendsto f atTop atTop := by
    apply Filter.Tendsto.const_mul_atTop hs0
    exact Real.tendsto_log_atTop
  -- HasDerivWithinAt f (f' x) (Ioi x) x for x ∈ Ioi 1
  have hff' : ∀ x ∈ Ioi (1:ℝ), HasDerivWithinAt f (f' x) (Ioi x) x := by
    intro x hx
    simp only [Set.mem_Ioi] at hx
    have hxne : x ≠ 0 := by linarith
    have := (Real.hasDerivAt_log hxne).const_mul (s - 1)
    have h2 : HasDerivAt f ((s - 1) * x⁻¹) x := this
    have : (s - 1) * x⁻¹ = f' x := by rw [hf'_def]; field_simp
    rw [this] at h2
    exact h2.hasDerivWithinAt
  -- image facts: f strictly mono on Ici 1
  have hmono : StrictMonoOn f (Ici 1) := by
    intro a ha b hb hab
    simp only [Set.mem_Ici] at ha hb
    apply mul_lt_mul_of_pos_left _ hs0
    exact Real.log_lt_log (by linarith) hab
  have himg_Ioi : f '' Set.Ioi 1 = Set.Ioi 0 := by
    ext y
    simp only [Set.mem_image, Set.mem_Ioi]
    constructor
    · rintro ⟨x, hx, rfl⟩
      have : 0 < Real.log x := Real.log_pos hx
      positivity
    · intro hy
      refine ⟨Real.exp (y / (s - 1)), ?_, ?_⟩
      · exact Real.one_lt_exp_iff.mpr (div_pos hy hs0)
      · rw [hf_def]
        simp only [Real.log_exp]
        field_simp
  have himg_Ici : f '' Set.Ici 1 = Set.Ici 0 := by
    ext y
    simp only [Set.mem_image, Set.mem_Ici]
    constructor
    · rintro ⟨x, hx, rfl⟩
      have : 0 ≤ Real.log x := Real.log_nonneg hx
      rw [hf_def]; positivity
    · intro hy
      refine ⟨Real.exp (y / (s - 1)), ?_, ?_⟩
      · exact Real.one_le_exp_iff.mpr (div_nonneg hy hs0.le)
      · rw [hf_def]
        simp only [Real.log_exp]
        field_simp
  -- ContinuousOn g (f '' Ioi 1) = ContinuousOn g (Ioi 0)
  have hg_cont : ContinuousOn g (f '' Ioi 1) := by
    rw [himg_Ioi]
    apply ContinuousOn.mul
    · apply ContinuousOn.sub _ continuousOn_const
      apply Real.continuousOn_log.mono
      intro u hu
      simp only [Set.mem_Ioi] at hu
      simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
      linarith
    · exact (Real.continuous_exp.comp continuous_neg).continuousOn
  -- IntegrableOn g (f '' Ici 1) = IntegrableOn g (Ici 0)
  have hg1 : IntegrableOn g (f '' Ici 1) := by
    rw [himg_Ici, integrableOn_Ici_iff_integrableOn_Ioi]
    have e1 : IntegrableOn (fun u => Real.log u * Real.exp (-u)) (Ioi 0) :=
      integrableOn_log_mul_exp_neg
    have e2 : IntegrableOn (fun u => Real.log (s - 1) * Real.exp (-u)) (Ioi 0) :=
      (integrableOn_exp_neg_Ioi 0).const_mul _
    have : g = fun u => Real.log u * Real.exp (-u) - Real.log (s - 1) * Real.exp (-u) := by
      funext u; rw [hg_def]; ring
    rw [this]
    exact e1.sub e2
  -- IntegrableOn (fun x => (g ∘ f) x * f' x) (Ici 1)
  have hg2 : IntegrableOn (fun x => (g ∘ f) x * f' x) (Ici 1) := by
    -- HasDerivWithinAt f (f' x) (Ici 1) x for x ∈ Ici 1.
    have hff'_Ici : ∀ x ∈ Ici (1:ℝ), HasDerivWithinAt f (f' x) (Ici 1) x := by
      intro x hx
      simp only [Set.mem_Ici] at hx
      have hxne : x ≠ 0 := by linarith
      have hd : HasDerivAt f ((s - 1) * x⁻¹) x := (Real.hasDerivAt_log hxne).const_mul (s - 1)
      have heq : (s - 1) * x⁻¹ = f' x := by rw [hf'_def]; field_simp
      rw [heq] at hd
      exact hd.hasDerivWithinAt
    -- f injective on Ici 1.
    have hinj : InjOn f (Ici 1) := hmono.injOn
    -- transfer hg1 through the integrability change of variables.
    have hiff := integrableOn_image_iff_integrableOn_abs_deriv_smul
      (s := Ici (1:ℝ)) (f := f) (f' := f') measurableSet_Ici hff'_Ici hinj g
    rw [hiff] at hg1
    -- relate to our integrand on Ici 1.
    apply hg1.congr
    filter_upwards [self_mem_ae_restrict measurableSet_Ici] with x hx
    simp only [Set.mem_Ici] at hx
    have hxpos : (0:ℝ) < x := by linarith
    have hf'pos : 0 < f' x := by rw [hf'_def]; positivity
    simp only [smul_eq_mul, Function.comp, abs_of_pos hf'pos]
    ring
  -- Apply change of variables.
  have hcov := integral_comp_mul_deriv_Ioi hf_cont hft hff' hg_cont hg1 hg2
  rw [hf1] at hcov
  -- RHS: ∫ u in Ioi 0, g u = deriv Gamma 1 - log (s-1)
  have hrhs : ∫ u in Ioi (0:ℝ), g u = deriv Real.Gamma 1 - Real.log (s - 1) := by
    have e1 : IntegrableOn (fun u => Real.log u * Real.exp (-u)) (Ioi 0) :=
      integrableOn_log_mul_exp_neg
    have e2 : IntegrableOn (fun u => Real.log (s - 1) * Real.exp (-u)) (Ioi 0) :=
      (integrableOn_exp_neg_Ioi 0).const_mul _
    have hsplit : (fun u => g u)
        = fun u => Real.log u * Real.exp (-u) - Real.log (s - 1) * Real.exp (-u) := by
      funext u; rw [hg_def]; ring
    rw [show (∫ u in Ioi (0:ℝ), g u)
        = ∫ u in Ioi (0:ℝ), (Real.log u * Real.exp (-u) - Real.log (s - 1) * Real.exp (-u))
        from by rw [hsplit]]
    rw [integral_sub e1 e2, integral_log_mul_exp_neg_eq_deriv_Gamma]
    rw [integral_const_mul, integral_exp_neg_Ioi_zero, mul_one]
  -- LHS: ∫ x in Ioi 1, (g∘f) x * f' x = (s-1) * ∫ x in Ioi 1, log(log x) * x^(-s)
  have hlhs : ∫ x in Ioi (1:ℝ), (g ∘ f) x * f' x
      = (s - 1) * ∫ x in Ioi (1:ℝ), Real.log (Real.log x) * x ^ (-s) := by
    have hpt : ∀ x ∈ Ioi (1:ℝ), (g ∘ f) x * f' x
        = (s - 1) * (Real.log (Real.log x) * x ^ (-s)) := by
      intro x hx
      simp only [Set.mem_Ioi] at hx
      have hxpos : (0:ℝ) < x := by linarith
      have hlogpos : 0 < Real.log x := Real.log_pos hx
      have hlogne : Real.log x ≠ 0 := ne_of_gt hlogpos
      have hs1ne : s - 1 ≠ 0 := ne_of_gt hs0
      simp only [Function.comp, hf_def, hg_def, hf'_def]
      -- log ((s-1) * log x) - log (s-1) = log (log x)
      rw [Real.log_mul hs1ne hlogne]
      -- exp (-((s-1) * log x)) = x ^ (-(s-1))
      have hexp : Real.exp (-((s - 1) * Real.log x)) = x ^ (-(s - 1)) := by
        rw [Real.rpow_def_of_pos hxpos]
        ring_nf
      rw [hexp]
      -- x ^ (-(s-1)) * ((s-1)/x) = (s-1) * x^(-s)
      have hx1 : x ^ (-(s - 1)) * ((s - 1) / x) = (s - 1) * x ^ (-s) := by
        rw [div_eq_mul_inv, ← Real.rpow_neg_one x]
        rw [show x ^ (-(s - 1)) * ((s - 1) * x ^ (-1 : ℝ))
            = (s - 1) * (x ^ (-(s - 1)) * x ^ (-1 : ℝ)) by ring]
        rw [← Real.rpow_add hxpos]
        ring_nf
      rw [show (Real.log (s - 1) + Real.log (Real.log x) - Real.log (s - 1))
          = Real.log (Real.log x) by ring]
      linear_combination Real.log (Real.log x) * hx1
    rw [setIntegral_congr_fun measurableSet_Ioi hpt, integral_const_mul]
  rw [hlhs, hrhs] at hcov
  rw [hcov]
  ring

end Issue1584

namespace Mertens

/-
\section{Mertens' theorems}

In this section we give explicit versions of Mertens' theorems:
\begin{itemize}
\item Mertens' first theorem (von Mangoldt form): $\sum_{n \leq x} \frac{\Lambda(n)}{n} = \log x + O(1)$.
\item Mertens' first theorem (prime form): $\sum_{p \leq x} \frac{\log p}{p} = \log x + O(1)$.
\item Mertens' second theorem (von Mangoldt form): $\sum_{n \leq x} \frac{\Lambda(n)}{n \log n} = \log \log x + \gamma + O(1/\log x)$.
\item Mertens' second theorem (prime form): $\sum_{p \leq x} \frac{1}{p} = \log \log x + M + O(1/\log x)$, where $M$ is the Meissel-Mertens constant.
\item Mertens' third theorem: $\prod_{p \leq x} (1 - \frac{1}{p}) = e^{-\gamma}/\log x + O(1/\log^2 x)$.
\end{itemize}
We aim to upstreaming these results to Mathlib.  In particular, the arguments here should be self-contained and written for efficiency, coherency, and clarity.  As such, extensive use of AI tools is \emph{strongly discouraged} in this section.

The arguments here are drawn from Leo Goldmakher's ``A quick proof of Mertens' theorem'' from https://web.williams.edu/Mathematics/lg5/mertens.pdf

The unfinished formalization of Mertens' theorems by Arend Mellendijk in https://github.com/FLDutchmann/Analytic/blob/main/Analytic/Mertens.lean may also be relevant here.
-/


open Real Finset Filter Asymptotics Topology
open ArithmeticFunction hiding log

lemma sum_Ioc_one_eq_sum_Ioc_zero {f : ℕ → ℝ} {x : ℕ} (hx : 1 ≤ x) (hf : f 1 = 0) :
    ∑ n ∈ Ioc 1 x, f n = ∑ n ∈ Ioc 0 x, f n := by
  rw [(by rfl : Ioc 0 x = Icc 1 x), ← add_sum_Ioc_eq_sum_Icc hx]
  simpa


theorem sum_log_le {x : ℝ} (hx : 1 ≤ x) :
    ∑ n ∈ Ioc 0 ⌊ x ⌋₊, log n ≤ x * log x := by
  calc
  _ ≤ ∑ n ∈ Ioc 0 ⌊ x ⌋₊, log x := by
    refine sum_le_sum fun n hn ↦ ?_
    simp only [mem_Ioc] at hn
    exact log_le_log (by exact_mod_cast hn.1) (Nat.le_floor_iff (by linarith)|>.mp hn.2)
  _ = ⌊x⌋₊ * log x := by simp
  _ ≤ _ := by
    gcongr
    · exact log_nonneg hx
    · exact Nat.floor_le (by linarith)


lemma integral_log_le {a b : ℝ} (ha : 1 ≤ a) (hab : a ≤ b) :
    ∫ t in a..b, log t ≤ log b * (b - a) := by
  apply le_of_abs_le
  have : ∀ t ∈ Set.uIoc a b, ‖log t‖ ≤ log b := by
    intro t ht
    rw [Set.uIoc_of_le hab, Set.mem_Ioc] at ht
    rw [norm_of_nonneg <| log_nonneg (by linarith)]
    gcongr <;> linarith
  grw [← norm_eq_abs, intervalIntegral.norm_integral_le_of_norm_le_const this,
    abs_of_nonneg (by linarith)]


theorem sum_log_ge {x : ℝ} (hx : 1 ≤ x) :
    ∑ n ∈ Ioc 0 ⌊ x ⌋₊, log n ≥ x * log x - 2 * x := by
  have one_le_floor : 1 ≤ ⌊x⌋₊ := by simpa
  calc
  _ = ∑ n ∈ Icc 1 ⌊ x ⌋₊, log n := by rfl
  _ = ∑ n ∈ Ico (1 + 1) (⌊ x ⌋₊ + 1), log n := by
    rw [← add_sum_Ioc_eq_sum_Icc one_le_floor]
    simp
    rfl
  _ = ∑ n ∈ Ico 1 ⌊ x ⌋₊, log ((n + 1 : ℕ)) := by
    rw [← Finset.sum_Ico_add']
  _ ≥ ∫ t in 1..⌊x⌋₊, log t := by
    convert MonotoneOn.integral_le_sum_Ico one_le_floor ?_|>.ge
    · norm_cast
    · exact StrictMonoOn.monotoneOn (strictMonoOn_log.mono fun y hy ↦ (by simp_all; linarith))
  _ = (∫ t in 1..x, log t) - ∫ t in ⌊x⌋₊..x, log t := by
    nth_rw 3 [intervalIntegral.integral_symm]
    rw [sub_neg_eq_add, intervalIntegral.integral_add_adjacent_intervals] <;> exact intervalIntegral.intervalIntegrable_log'
  _ ≥ (∫ t in 1..x, log t) - log x := by
    gcongr
    grw [integral_log_le (by simpa) (Nat.floor_le (by linarith))]
    nth_rw 2 [← mul_one (log x)]
    gcongr
    · exact log_nonneg hx
    · linarith [Nat.lt_floor_add_one x]
  _ ≥ x * log x - x - log x := by simp only [integral_log, log_one, mul_zero, sub_zero, ge_iff_le,
    tsub_le_iff_right, sub_add_cancel, le_add_iff_nonneg_right, zero_le_one]
  _ ≥ _ := by linarith [log_le_self (by linarith : 0 ≤ x)]


theorem sum_log_eq_sum_mangoldt {x : ℝ} :
    ∑ n ∈ Ioc 0 ⌊x⌋₊, log n = ∑ d ∈ Ioc 0 ⌊x⌋₊, Λ d * ⌊x / d⌋₊ := by
  have : ∀ n : ℕ, log n = (Λ * zeta) n := by simp [vonMangoldt_mul_zeta]
  simp_rw [this, sum_Ioc_mul_zeta_eq_sum, ← Nat.floor_div_natCast]


noncomputable abbrev E₁Λ (x : ℝ) : ℝ := ∑ d ∈ Ioc 0 ⌊ x ⌋₊, (Λ d) / d - log x

theorem sum_mangoldt_div_eq (x : ℝ) : ∑ d ∈ Ioc 0 ⌊ x ⌋₊, (Λ d) / d = log x + E₁Λ x := by
    grind


theorem E₁Λ.ge {x : ℝ} (hx : 1 ≤ x) :
    E₁Λ x  ≥ -2 := by
  unfold E₁Λ
  suffices x * ∑ d ∈ Ioc 0 ⌊x⌋₊, Λ d / d  ≥ x * (log x - 2) by
    linarith [le_of_mul_le_mul_left this (by linarith)]
  calc
  _ = ∑ d ∈ Ioc 0 ⌊x⌋₊, Λ d * (x / d) := by
    rw [Finset.mul_sum]
    ring_nf
  _ ≥ ∑ d ∈ Ioc 0 ⌊x⌋₊, Λ d * ⌊x / d⌋₊ := by
    gcongr
    exact Nat.floor_le <| div_nonneg (by linarith) (by linarith)
  _ ≥ x * log x - 2 * x :=
    sum_log_eq_sum_mangoldt ▸ sum_log_ge hx
  _ = _ := by ring




theorem E₁Λ.le {x : ℝ} (hx : 1 ≤ x) :
    E₁Λ x ≤ log 4 + 4 := by
  unfold E₁Λ
  suffices x * ∑ d ∈ Ioc 0 ⌊x⌋₊, Λ d / d ≤ x * (log x + log 4 + 4) by
    linarith [le_of_mul_le_mul_left this (by linarith)]
  calc
  _ = ∑ d ∈ Ioc 0 ⌊x⌋₊, Λ d * (x / d) := by
    rw [Finset.mul_sum]
    ring_nf
  _ ≤ ∑ d ∈ Ioc 0 ⌊x⌋₊, Λ d * (⌊x / d⌋₊ + 1) := by
    gcongr
    exact Nat.lt_floor_add_one _|>.le
  _ = (∑ d ∈ Ioc 0 ⌊x⌋₊, log d) + ∑ d ∈ Ioc 0 ⌊x⌋₊, Λ d := by
    simp_rw [mul_add, mul_one]
    rw [Finset.sum_add_distrib, sum_log_eq_sum_mangoldt]
  _ ≤ x * log x + (log 4 + 4) * x := by
    gcongr
    · exact sum_log_le hx
    · exact Chebyshev.psi_le_const_mul_self (by linarith)
  _ = _ := by ring


theorem sum_mangoldt_div_eq_log {x : ℝ} (hx : 1 ≤ x) :
    |∑ d ∈ Ioc 0 ⌊ x ⌋₊, (Λ d) / d - log x| ≤ log 4 + 4 := by
  grind [E₁Λ.le hx, E₁Λ.ge hx, log_nonneg]

theorem E₁Λ.bounded' : ∃ c > 0, ∀ x ≥ 1, |E₁Λ x| ≤ c := by
  exact ⟨log 4 + 4, (by positivity), fun x hx ↦ sum_mangoldt_div_eq_log hx⟩




noncomputable abbrev E₁p (x : ℝ) : ℝ := ∑ p ∈ Ioc 0 ⌊ x ⌋₊ with p.Prime, (log p) / p - log x

theorem sum_log_prime_div_eq (x : ℝ) : ∑ p ∈ Ioc 0 ⌊ x ⌋₊ with p.Prime, (log p) / p = log x + E₁p x := by
    grind


theorem E₁p.le_E₁Λ (x : ℝ) :
    E₁p x ≤ E₁Λ x := by
    unfold E₁p E₁Λ; rw [sum_filter]
    gcongr with p _
    split_ifs with hp
    · simp [vonMangoldt_apply_prime hp]
    have : 0 ≤ Λ p := vonMangoldt_nonneg
    positivity


theorem E₁p.le {x : ℝ} (hx : 1 ≤ x) :
    E₁p x ≤ log 4 + 4 := by
    linarith [E₁Λ.le hx, E₁p.le_E₁Λ x]

noncomputable abbrev E₁ : ℝ := ∑' p : ℕ, if p.Prime then (log p) / (p*(p-1)) else 0

lemma E₁.summand_nonneg (p : ℕ) : 0 ≤ if p.Prime then (log p) / (p*(p-1)) else 0 := by
  split_ifs with h
  · refine div_nonneg (log_natCast_nonneg _) (mul_nonneg (Nat.cast_nonneg _) ?_)
    suffices 1 ≤ (p : ℝ) by linarith
    exact_mod_cast h.one_le
  · rfl


theorem E₁.summable : Summable (fun p : ℕ ↦ if p.Prime then (log p) / (p*(p-1)) else 0) := by
  refine (Real.summable_one_div_nat_rpow.mpr (by norm_num: 1 < (3 : ℝ) / 2)|>.const_div
    4).of_nonneg_of_le E₁.summand_nonneg fun n ↦ ?_
  split_ifs with h
  · grw [Real.log_le_rpow_div (Nat.cast_nonneg _) (by norm_num : 0 < (1 : ℝ) / 2)]
    · have denom : (n : ℝ) * ((n : ℝ) - 1) ≥ n ^ 2/ 2 := by
        rw [sq, mul_div_assoc]
        gcongr
        suffices (n : ℝ) ≥ 2 by linarith
        exact_mod_cast h.two_le
      grw [denom]
      · apply le_of_eq
        rw [← Real.rpow_natCast]
        field_simp
        rw [mul_div_assoc, ← Real.rpow_sub (mod_cast h.pos)]
        norm_num
        rw [Real.rpow_neg (Nat.cast_nonneg _)]
        field
      · exact div_pos (pow_pos (mod_cast h.pos) _) (by norm_num)
    · apply mul_nonneg (Nat.cast_nonneg _)
      suffices 1 ≤ (n : ℝ) by linarith
      exact_mod_cast h.one_le
  · positivity

private lemma antitoneOn_log_div_sq :
    AntitoneOn (fun t ↦ log (t + 2) / (t + 2) ^ 2) (Set.Ici 0) := by
  apply antitoneOn_of_deriv_nonpos (convex_Ici 0)
  · refine fun t ht ↦ ContinuousAt.continuousWithinAt ?_
    simp at ht
    have : (t + 2) ≠ 0 := by simp; linarith
    fun_prop (disch := grind)
  · refine fun t ht ↦ DifferentiableAt.differentiableWithinAt ?_
    simp at ht
    have : (t + 2) ^ 2 ≠ 0 := by simp; grind
    fun_prop (disch := grind)
  · intro t ht
    simp at ht
    rw [deriv_fun_div (by fun_prop (disch := grind)) (by fun_prop) (by simp; grind), deriv_comp_add_const, deriv_log]
    simp
    field_simp
    simp only [mul_zero, tsub_le_iff_right, zero_add]
    rw [← log_rpow (by linarith), ← log_exp 1, rpow_ofNat]
    gcongr
    nlinarith [exp_one_lt_three]

private lemma log_div_sq_nonneg :
    ∀ t ∈ Set.Ioi 0, 0 ≤ log (t + 2) / (t + 2) ^ 2 := by
  exact fun t ht ↦  div_nonneg (log_nonneg (by simp_all; linarith)) (by positivity)

private lemma log_div_sq_is_deriv :
    ∀ x ∈ Set.Ici 0, HasDerivAt (fun t ↦ (-log (t + 2) - 1) / (t + 2)) (log (x + 2) / (x + 2) ^ 2) x := by
  intro t ht
  simp at ht
  apply HasDerivAt.comp_add_const (f := (fun t ↦ (-log t - 1)/ t)) t 2
  convert! HasDerivAt.fun_div (c' := -1 / (t + 2)) (d' := (1 : ℝ)) _ _  _ using 1
  · field
  · apply HasDerivAt.sub_const
    convert! (hasDerivAt_log (by linarith : t + 2 ≠ 0)).neg using 1
    ring_nf
  · exact hasDerivAt_id _
  · linarith

private lemma tendsto_antideriv_log_div_sq :
    Tendsto (fun t ↦ (-log (t + 2) - 1) / (t + 2)) atTop (nhds 0) := by
  have : Tendsto (fun (t : ℝ) ↦ t + 2) atTop atTop := by exact tendsto_atTop_add_const_right atTop 2 tendsto_id
  apply Tendsto.comp (g := (fun t ↦ (-log t - 1) / t)) _ this
  convert! Tendsto.sub (f := (fun t ↦ -log t / t)) (a := 0) _ tendsto_inv_atTop_zero using 1
  · ring_nf
  · ring_nf
  · convert! (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 (by linarith)).neg using 1
    · ext; ring
    · simp

private lemma integrableOn_log_div_sq :
    MeasureTheory.IntegrableOn (fun t ↦ log (t + 2) / (t + 2) ^ 2) (Set.Ioi 0) := by
  exact MeasureTheory.integrableOn_Ioi_deriv_of_nonneg' log_div_sq_is_deriv log_div_sq_nonneg tendsto_antideriv_log_div_sq

private lemma integral_log_div_sq :
    ∫ t in Set.Ioi 0, log (t + 2) / (t + 2) ^ 2 = (log 2 + 1) / 2 := by
  rw [MeasureTheory.integral_Ioi_of_hasDerivAt_of_nonneg' log_div_sq_is_deriv log_div_sq_nonneg tendsto_antideriv_log_div_sq]
  ring_nf

private lemma summable_log_div_sq :
    Summable (fun (n : ℕ)↦ log (n + 3) / (n + 3) ^ 2) := by
  let g : ℝ → ℝ := (fun n ↦ log (n + 2) / (n + 2) ^ 2)
  suffices Summable (fun (n : ℕ) ↦ g n ) by
    convert! summable_nat_add_iff 1|>.mpr this using 2
    unfold g
    push_cast
    ring_nf
  exact antitoneOn_log_div_sq.summable_of_integrableOn_Ioi_zero integrableOn_log_div_sq log_div_sq_nonneg

private lemma sum_log_div_sq_le :
    ∑' (n : ℕ), log (n + 3) / (n + 3) ^2 ≤ (log 2 + 1) / 2 := by
  let g : ℝ → ℝ := (fun n ↦ log (n + 2) / (n + 2) ^ 2)
  calc
  _ = ∑' (n : ℕ), g (n + 1 : ℕ):= by
    unfold g
    congr
    push_cast
    ring_nf
  _ ≤ ∫ x in Set.Ioi 0, g x := by
    exact antitoneOn_log_div_sq.tsum_add_one_le_integral integrableOn_log_div_sq log_div_sq_nonneg
  _ = _ := by
    exact integral_log_div_sq


theorem E₁.le : E₁ ≤ (5 * log 2 + 3) / 4 := by
  unfold E₁
  calc
  _ = log 2 / 2 + ∑' (n : ℕ), if (n + 3).Prime then log (n + 3) / ((n + 3) * (n + 2)) else 0 := by
    rw [← E₁.summable.sum_add_tsum_nat_add 3, (by rfl : range 3 = {0, 1, 2})]
    simp [Nat.prime_two]
    ring_nf
  _ ≤ log 2 / 2 + ∑' (n : ℕ), (3 / 2) * (log (n + 3) / (n + 3) ^ 2) := by
    gcongr with n
    · convert! summable_nat_add_iff 3|>.mpr E₁.summable using 4
      · norm_cast
      · push_cast; ring
    · exact summable_log_div_sq.mul_left _
    · split_ifs with h
      · grw [(by linarith : (n + 2 : ℝ) ≥ 2 * (n + 3) / 3)]
        · field_simp
          rfl
        · exact log_nonneg (by grind)
      · exact mul_nonneg (by norm_num) (div_nonneg (log_nonneg (by grind)) (by positivity))
  _ = log 2 / 2 + (3 / 2) * ∑' (n : ℕ), log (n + 3) / (n + 3) ^ 2 := by
    rw [tsum_mul_left]
  _ ≤ _ := by
    grw [sum_log_div_sq_le]
    ring_nf
    rfl

theorem E₁Λ.le_E₁p_add_E₁ {x : ℝ} (hx : 1 ≤ x) :
    E₁Λ x ≤ E₁p x + E₁ := by
  unfold E₁Λ E₁p
  suffices ∑ d ∈ Ioc 0 ⌊x⌋₊, Λ d / d ≤ ∑ p ∈ Ioc 0 ⌊x⌋₊ with Nat.Prime p, log p / p + E₁ by linarith
  simp_rw [vonMangoldt_apply, ite_div, zero_div, ← sum_filter, Chebyshev.sum_PrimePow_eq_sum_sum _ (by linarith)]
  calc
  _ = ∑ k ∈ Icc 1 ⌊log x / log 2⌋₊, ∑ p ∈ Ioc 0 ⌊x ^ (1 / (k : ℝ))⌋₊ with Nat.Prime p, log p / (p ^ k : ℕ) := by
    refine sum_congr rfl fun k hk ↦ sum_congr rfl fun p hp ↦ ?_
    rw [Nat.Prime.pow_minFac (by simp_all) (by simp_all; linarith)]
  _ ≤ ∑ k ∈ Icc 1 ⌊log x / log 2⌋₊, ∑ p ∈ Ioc 0 ⌊x⌋₊ with Nat.Prime p, log p / (p ^ k : ℕ) := by
    gcongr with k hk
    apply rpow_le_self_of_one_le hx
    simp only [mem_Icc] at hk
    exact div_le_one₀ (by norm_cast; linarith)|>.mpr (mod_cast hk.1)
  _ ≤ ∑ k ∈ Icc 1 (max 1 ⌊log x / log 2⌋₊), ∑ p ∈ Ioc 0 ⌊x⌋₊ with Nat.Prime p, log p / (p ^ k : ℕ) := by
    apply sum_le_sum_of_subset_of_nonneg
    · gcongr
      exact le_max_right ..
    · exact fun _ _ _ ↦ sum_nonneg fun _ _ ↦ (by positivity)
  _ = ∑ p ∈ Ioc 0 ⌊x⌋₊ with Nat.Prime p, (log p / p) + ∑ k ∈ Ioc 1 (max 1 ⌊log x / log 2⌋₊), ∑ p ∈ Ioc 0 ⌊x⌋₊ with Nat.Prime p, log p / (p ^ k : ℕ) := by
    rw [← add_sum_Ioc_eq_sum_Icc (le_max_left ..)]
    simp
  _ ≤ _ := by
    gcongr
    rw [sum_comm]
    conv => lhs; arg 2; ext p; arg 2; ext k; rw [← mul_one_div, Nat.cast_pow, ← one_div_pow]
    simp_rw [← mul_sum]
    calc
    _ ≤ ∑ p ∈ Ioc 0 ⌊x⌋₊ with Nat.Prime p, log p / (p * (p - 1)) := by
      gcongr with p hp
      simp only [mem_filter, mem_Ioc] at hp
      conv => rhs; rw [← mul_one_div]
      gcongr
      rw [(by rfl : Ioc 1 (max 1 ⌊log x / log 2⌋₊) = Ico 2 (max 1 ⌊log x / log 2⌋₊  + 1))]
      grw [geom_sum_Ico_le_of_lt_one (by simp)]
      · apply le_of_eq
        have : (p : ℝ) ≠ 0 := by exact_mod_cast hp.1.1.ne.symm
        field
      · simpa using inv_lt_one_of_one_lt₀ (mod_cast hp.2.one_lt)
    _ ≤ _ := by
      rw [sum_filter]
      exact E₁.summable.sum_le_tsum _ fun p hp ↦ E₁.summand_nonneg p

theorem E₁p.ge {x : ℝ} (hx : 1 ≤ x) :
    E₁p x ≥ -2 - E₁ := by
    linarith [E₁Λ.le_E₁p_add_E₁ hx, E₁Λ.ge hx]



theorem sum_log_prime_div_eq_log {x : ℝ} (hx : 1 ≤ x) :
    |∑ p ∈ Ioc 0 ⌊ x ⌋₊ with p.Prime, (log p) / p - log x| ≤ log 4 + 4 := by
    rw [abs_le']
    refine ⟨ E₁p.le hx, ?_ ⟩
    have : log 2 > 0 := by apply log_pos; norm_num
    have : log 4 = 2 * log 2 := by rw [←Real.log_rpow (by norm_num)]; norm_num
    grind [E₁p.ge hx, E₁.le]

theorem E₁p.bounded : ∃ c > 0, ∀ x ≥ 1, |E₁p x| ≤ c := by
  exact ⟨log 4 + 4, (by positivity), fun _ hx ↦ sum_log_prime_div_eq_log  hx⟩


noncomputable abbrev γ : ℝ := (∫ t in Set.Ioi 2, E₁Λ t / (t * log t^2)) + 1 - log (log 2)


noncomputable abbrev E₂Λ (x : ℝ) : ℝ := ∑ d ∈ Ioc 0 ⌊ x ⌋₊, (Λ d) / (d * log d) - log (log x) - γ

lemma sum_Ioc_one_eq_sum_Icc_zero {f : ℕ → ℝ} {x : ℕ} (hx : 1 ≤ x) (hf1 : f 1 = 0) (hf0 : f 0 = 0) :
    ∑ n ∈ Ioc 1 x, f n = ∑ n ∈ Icc 0 x, f n := by
  rw [sum_Ioc_one_eq_sum_Ioc_zero hx hf1, ← add_sum_Ioc_eq_sum_Icc (by linarith)]
  simpa


private theorem sum_div_log_eq {x : ℝ} (hx : 2 ≤ x) (f : ℕ → ℝ) :
    ∑ n ∈ Ioc 1 ⌊ x ⌋₊, f n / log n =
      (∑ n ∈ Ioc 1 ⌊ x ⌋₊, f n) / log x + ∫ t in 2..x, (∑ n ∈ Ioc 1 ⌊ t ⌋₊, f n) / (t * log t^2) := by
  let g : ℕ → ℝ := (fun n ↦ if n < 2 then 0 else f n)
  trans ∑ n ∈ Icc 0 ⌊ x ⌋₊, (log n)⁻¹ * g n
  · rw [← sum_Ioc_one_eq_sum_Icc_zero (Nat.le_floor (by grind)) (by simp) (by simp)]
    refine sum_congr rfl fun n hn ↦ ?_
    have : ¬(n ≤ 1) := by simp_all
    simp [g, this]
    field
  rw [sum_mul_eq_sub_integral_mul₁ g (f := (fun n ↦ (log n)⁻¹)) (by simp [g]) (by simp [g])]
  · rw [intervalIntegral.integral_of_le hx, mul_comm, ← div_eq_mul_inv, ← sub_neg_eq_add]
    simp_rw [deriv_inv_log]
    congr 1
    · rw [← sum_Ioc_one_eq_sum_Icc_zero (Nat.le_floor (by grind)) (by simp [g]) (by simp [g])]
      congr 1
      refine sum_congr rfl fun n hn ↦ ?_
      simp only [mem_Ioc] at hn
      have : ¬(n ≤ 1) := by linarith
      simp [g, this]
    · rw [← MeasureTheory.integral_neg]
      refine  MeasureTheory.setIntegral_congr_fun (by measurability) fun t ht ↦ ?_
      simp only [Set.mem_Ioc] at ht
      rw [← sum_Ioc_one_eq_sum_Icc_zero (Nat.le_floor (by grind)) (by simp [g]) (by simp [g])]
      field_simp
      congr 2
      refine sum_congr rfl fun n hn ↦ ?_
      simp only [mem_Ioc] at hn
      have : ¬(n ≤ 1) := by linarith
      simp [g, this]
  · intro t ht
    simp only [Set.mem_Icc] at ht
    have : log t ≠ 0 := by simp; grind
    fun_prop (disch := grind)
  · refine ContinuousOn.integrableOn_Icc fun t ht ↦ ContinuousAt.continuousWithinAt ?_
    simp only [Set.mem_Icc] at ht
    conv => arg 1; ext x; rw [deriv_inv_log]
    have : log t ^2 ≠ 0 := by simp; grind
    fun_prop (disch := grind)

private theorem integrable_const_div_mul_log_sq {x : ℝ} (c : ℝ) (hx : 2 ≤ x) :
    MeasureTheory.IntegrableOn (fun x ↦ c / (x * log x ^ 2)) (Set.Ioi x) MeasureTheory.volume := by
  conv => arg 1; ext t; rw [← mul_one_div]
  apply MeasureTheory.Integrable.const_mul
  refine MeasureTheory.integrableOn_Ioi_deriv_of_nonneg' ?_ ?_ tendsto_log_atTop.inv_tendsto_atTop.neg
  · intro t ht
    simp only [Set.mem_Ici] at ht
    have : log t ≠ 0 := by simp; grind
    have : DifferentiableAt ℝ (fun t ↦ -(log t)⁻¹) t := by
      fun_prop (disch := grind)
    convert! this.hasDerivAt using 1
    simp [deriv_inv_log]
    field
  · intro t ht
    simp only [Set.mem_Ioi] at ht
    exact one_div_nonneg.mpr <| mul_nonneg (by linarith) (sq_nonneg _)

attribute [local fun_prop] measurable_from_top

private theorem integrable_E₁Λ_div_mul_log_sq {x : ℝ} (hx : 2 ≤ x) :
    MeasureTheory.IntegrableOn (fun x ↦ E₁Λ x / (x * log x ^ 2)) (Set.Ioi x) MeasureTheory.volume := by
  obtain ⟨c, hc1, hc2⟩ := E₁Λ.bounded'
  apply MeasureTheory.Integrable.mono (integrable_const_div_mul_log_sq c hx)
  · exact Measurable.aestronglyMeasurable (by fun_prop)
  · filter_upwards [MeasureTheory.ae_restrict_mem (by measurability)] with t ht
    simp only [Set.mem_Ioi] at ht
    simp only [norm_div, norm_eq_abs, norm_mul, norm_pow, sq_abs, abs_of_pos hc1]
    gcongr
    exact hc2 t (by linarith)

private theorem integrable_E₁p_div_mul_log_sq {x : ℝ} (hx : 2 ≤ x) :
    MeasureTheory.IntegrableOn (fun x ↦ E₁p x / (x * log x ^ 2)) (Set.Ioi x) MeasureTheory.volume := by
  obtain ⟨c, hc1, hc2⟩ := E₁p.bounded
  apply MeasureTheory.Integrable.mono (integrable_const_div_mul_log_sq c hx)
  · exact Measurable.aestronglyMeasurable (by fun_prop)
  · filter_upwards [MeasureTheory.ae_restrict_mem (by measurability)] with t ht
    simp only [Set.mem_Ioi] at ht
    simp only [norm_div, norm_eq_abs, norm_mul, norm_pow, sq_abs, abs_of_pos hc1]
    gcongr
    exact hc2 t (by linarith)

lemma deriv_log_log {x : ℝ} (hx : 1 < x) :
    deriv (fun t ↦ log (log t)) x = 1 / (x * log x) := by
  rw [deriv.log (differentiableAt_log (by linarith)) (by simp; grind), deriv_log]
  field

lemma integral_one_div_mul_log {x : ℝ} (hx : 2 ≤ x) :
    ∫ t in 2..x, 1 / (t * log t) = log (log x) - log (log 2) := by
  rw [← intervalIntegral.integral_deriv_eq_sub (f := fun t ↦ log (log t))]
  · refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [deriv_log_log]
    rw [Set.uIcc_of_le hx, Set.mem_Icc] at ht
    linarith
  · intro t ht
    rw [Set.uIcc_of_le hx, Set.mem_Icc] at ht
    have : log t ≠ 0 := by simp; grind
    fun_prop (disch := grind)
  · refine ContinuousOn.intervalIntegrable ?_
    apply ContinuousOn.congr (f := (fun t ↦ 1 / (t * log t)))
    · refine fun t ht ↦ ContinuousAt.continuousWithinAt ?_
      rw [Set.uIcc_of_le hx, Set.mem_Icc] at ht
      have : log t ≠ 0 := by simp; grind
      fun_prop (disch := grind)
    · intro t ht
      rw [Set.uIcc_of_le hx, Set.mem_Icc] at ht
      exact deriv_log_log (by linarith)

lemma intervalIntegrable_one_div_mul_log {x : ℝ} (hx : 2 ≤ x) :
    IntervalIntegrable (fun t ↦ 1 / (t * log t)) MeasureTheory.volume 2 x := by
  refine ContinuousOn.intervalIntegrable fun t ht ↦ ContinuousAt.continuousWithinAt ?_
  rw [Set.uIcc_of_le hx, Set.mem_Icc] at ht
  have : log t ≠ 0 := by simp; grind
  fun_prop (disch := grind)


theorem E₂Λ.eq {x : ℝ} (hx : 2 ≤ x) :
    E₂Λ x = E₁Λ x / log x - ∫ t in Set.Ioi x, E₁Λ t / (t * log t^2) := by
  unfold E₂Λ
  rw [← sum_Ioc_one_eq_sum_Ioc_zero (Nat.le_floor (by grind)) (by simp)]
  conv => lhs; arg 1; arg 1; arg 2; ext n; rw [(by field : Λ n / (n * log n) = (Λ n / n) / log n)]
  rw [sum_div_log_eq hx]
  rw [sum_Ioc_one_eq_sum_Ioc_zero (Nat.le_floor (by grind)) (by simp), sum_mangoldt_div_eq]
  have : ∫ t in 2..x, (∑ n ∈ Ioc 1 ⌊t⌋₊, Λ n / n) / (t * log t ^ 2) = ∫ t in 2..x, (1 / (t * log t) + E₁Λ t / (t * log t ^ 2)) := by
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [Set.uIcc_of_le hx, Set.mem_Icc] at ht
    rw [sum_Ioc_one_eq_sum_Ioc_zero (Nat.le_floor (by grind)) (by simp), sum_mangoldt_div_eq]
    field
  rw [this, intervalIntegral.integral_add]
  · rw [integral_one_div_mul_log hx, add_div, div_self (by simp; grind)]
    unfold γ
    calc
    _ = E₁Λ x / log x + (∫ (x : ℝ) in 2..x, E₁Λ x / (x * log x ^ 2)) -
      ((∫ (t : ℝ) in Set.Ioi 2, E₁Λ t / (t * log t ^ 2))) := by ring
    _ = _ := by
      rw [← intervalIntegral.integral_interval_add_Ioi (integrable_E₁Λ_div_mul_log_sq (by rfl)) (integrable_E₁Λ_div_mul_log_sq hx)]
      ring
  · exact intervalIntegrable_one_div_mul_log hx
  · rw [intervalIntegrable_iff, Set.uIoc_of_le hx]
    exact integrable_E₁Λ_div_mul_log_sq (x := 2) (by rfl)|>.mono (by grind) (by rfl)

private theorem integ_div_mul_log_sq {x : ℝ} (c : ℝ) (hx : 2 ≤ x) :
    ∫ t in Set.Ioi x, c / (t * log t^2) = c / log x := by
    convert! MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto' (m := 0) (f := fun x ↦ - c / log x) ?_
      (integrable_const_div_mul_log_sq c hx) ?_ using 1
    · grind
    · intro t ht; simp at ht
      convert! HasDerivAt.fun_div (hasDerivAt_const _ (-c)) (hasDerivAt_log (by linarith)) ?_ using 1
      · grind
      simp; grind
    convert! tendsto_log_atTop.inv_tendsto_atTop.const_mul (-c) using 1
    simp


theorem E₂Λ.abs_le {x : ℝ} (hx : 2 ≤ x) :
    |E₂Λ x| ≤ (log 4 + 6) / log x := by
    have : 0 < log x := by apply log_pos; linarith
    rw [E₂Λ.eq hx, abs_le']
    constructor
    · grw [E₁Λ.le (by linarith)]
      have : ∫ t in Set.Ioi x, E₁Λ t / (t * log t^2) ≥ - 2 / log x := calc
        _ ≥ ∫ t in Set.Ioi x, (-2) / (t * log t^2) := by
          apply MeasureTheory.setIntegral_mono_on (integrable_const_div_mul_log_sq (-2) hx)
            (integrable_E₁Λ_div_mul_log_sq hx) (by measurability)
          intro y hy; simp at hy
          have : 1 < y := by linarith
          have : 0 < log y := log_pos this
          gcongr; exact E₁Λ.ge (by linarith)
        _ = _ := integ_div_mul_log_sq (-2) hx
      grw [this]
      grind
    grw [E₁Λ.ge (by linarith)]
    have : ∫ t in Set.Ioi x, E₁Λ t / (t * log t^2) ≤ (log 4 + 4) / log x := calc
        _ ≤ ∫ t in Set.Ioi x, (log 4 + 4) / (t * log t^2) := by
          apply MeasureTheory.setIntegral_mono_on (integrable_E₁Λ_div_mul_log_sq hx)
            (integrable_const_div_mul_log_sq (log 4 + 4) hx) (by measurability)
          intro y hy; simp at hy
          have : 1 < y := by linarith
          have : 0 < log y := log_pos this
          gcongr; exact E₁Λ.le (by linarith)
        _ = _ := integ_div_mul_log_sq (log 4 + 4) hx
    grw [this]
    grind



theorem E₂Λ.bound : E₂Λ =O[atTop] (fun x ↦ 1 / log x) := by
    simp only [one_div, isBigO_iff, norm_eq_abs, norm_inv, eventually_atTop]
    use log 4 + 6, 2
    intro x hx
    convert E₂Λ.abs_le hx using 1
    have : 0 < log x := by apply log_pos; linarith
    grind [abs_of_pos this]


theorem E₂Λ.bound' : E₂Λ =o[atTop] (fun _ ↦ (1:ℝ)) := E₂Λ.bound.trans_isLittleO inv_log_eq_o_one


theorem log_zeta_eq_sum (s : ℝ) (hs : 1 < s) :
    log (riemannZeta (s:ℂ)).re = ∑' n, Λ n / (n^s * log n) := by
  have hsc : (1 : ℝ) < ((s : ℂ)).re := by simpa using hs
  -- (II) Euler log product
  have hep := riemannZeta_eulerProduct_exp_log (s := (s : ℂ)) hsc
  set S : ℂ := ∑' p : Nat.Primes, -Complex.log (1 - (p : ℂ) ^ (-(s : ℂ))) with hS
  -- bridge: prime cpow equals real rpow
  have hcpow : ∀ p : Nat.Primes, (p : ℂ) ^ (-(s : ℂ)) = (((p : ℝ) ^ (-s) : ℝ) : ℂ) := by
    intro p
    rw [Complex.ofReal_cpow (by positivity)]
    push_cast; ring_nf
  -- the real value of each prime term
  set z : Nat.Primes → ℝ := fun p => (p : ℝ) ^ (-s) with hz
  -- z p ∈ (0,1)
  have hz_pos : ∀ p : Nat.Primes, 0 < z p := fun p => by
    have : (0 : ℝ) < (p : ℝ) := by exact_mod_cast p.prop.pos
    positivity
  have hz_lt_one : ∀ p : Nat.Primes, z p < 1 := by
    intro p
    have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast p.prop.one_lt
    change (p : ℝ) ^ (-s) < 1
    rw [Real.rpow_neg (by positivity), inv_lt_one_iff₀]
    right
    exact (Real.one_lt_rpow_iff_of_pos (by positivity)).mpr (Or.inl ⟨hp1, by linarith⟩)
  -- each summand is the ofReal of a real number
  have hterm : ∀ p : Nat.Primes,
      -Complex.log (1 - (p : ℂ) ^ (-(s : ℂ))) = ((-Real.log (1 - z p) : ℝ) : ℂ) := by
    intro p
    rw [hcpow p]
    have h1z : (0 : ℝ) < 1 - z p := by have := hz_lt_one p; linarith
    rw [show (1 : ℂ) - ((z p : ℝ) : ℂ) = (((1 - z p : ℝ)) : ℂ) by push_cast; ring]
    rw [← Complex.ofReal_log h1z.le]
    push_cast; ring
  -- (III) S is real: S = (Sr : ℂ) with Sr the real sum
  set Sr : ℝ := ∑' p : Nat.Primes, -Real.log (1 - z p) with hSr
  have hSeq : S = (Sr : ℂ) := by
    rw [hS, hSr, Complex.ofReal_tsum]
    exact tsum_congr hterm
  have hSim : S.im = 0 := by rw [hSeq]; exact Complex.ofReal_im _
  have hSre : S.re = Sr := by rw [hSeq]; exact Complex.ofReal_re _
  -- (IV) invert exp: log ζ = S
  have hlog_zeta : Complex.log (riemannZeta (s : ℂ)) = S := by
    rw [← hep, Complex.log_exp (by rw [hSim]; exact neg_lt_zero.mpr Real.pi_pos)
      (by rw [hSim]; exact Real.pi_pos.le)]
  -- relate Real.log ζ.re to S.re = Sr
  have hkey : Real.log (riemannZeta (s : ℂ)).re = Sr := by
    have hζim : (riemannZeta (s : ℂ)).im = 0 := riemannZeta_im_eq_zero_of_one_lt hs
    have hζeq : riemannZeta (s : ℂ) = ((riemannZeta (s : ℂ)).re : ℂ) := by
      apply Complex.ext <;> simp [hζim]
    have : Real.log (riemannZeta (s : ℂ)).re
        = (Complex.log (riemannZeta (s : ℂ))).re := by
      conv_rhs => rw [hζeq]
      rw [Complex.log_ofReal_re]
    rw [this, hlog_zeta, hSre]
  rw [hkey]
  -- now goal: Sr = ∑' n, Λ n / (n^s * log n)
  -- (V) expand each prime term via real Taylor series
  have habs : ∀ p : Nat.Primes, |z p| < 1 := by
    intro p
    rw [abs_of_pos (hz_pos p)]; exact hz_lt_one p
  have htaylor : ∀ p : Nat.Primes,
      HasSum (fun n : ℕ => (z p) ^ (n + 1) / (n + 1)) (-Real.log (1 - z p)) :=
    fun p => hasSum_pow_div_log_of_abs_lt_one (habs p)
  have hSr_double : Sr = ∑' (p : Nat.Primes) (n : ℕ), (z p) ^ (n + 1) / (n + 1) := by
    rw [hSr]
    exact tsum_congr fun p => ((htaylor p).tsum_eq).symm
  -- summability of the prime sum ∑ z p
  have hsummable_z : Summable z := Nat.Primes.summable_rpow.mpr (by linarith)
  -- summability of ∑ p, -log(1 - z p)
  have hsummable_prime : Summable (fun p : Nat.Primes => -Real.log (1 - z p)) := by
    have := Real.summable_log_one_add_of_summable hsummable_z.neg
    convert! this.neg using 1
  -- summability of g over the product
  have hg_nonneg : ∀ pk : Nat.Primes × ℕ, 0 ≤ (z pk.1) ^ (pk.2 + 1) / (pk.2 + 1) := by
    intro pk; positivity [hz_pos pk.1]
  have hsummable_g : Summable (fun pk : Nat.Primes × ℕ => (z pk.1) ^ (pk.2 + 1) / (pk.2 + 1)) := by
    rw [summable_prod_of_nonneg hg_nonneg]
    refine ⟨fun p => (htaylor p).summable, ?_⟩
    refine hsummable_prime.congr (fun p => ?_)
    exact ((htaylor p).tsum_eq).symm
  -- pointwise: F (p^(n+1)) = g (p, n)
  have hpoint : ∀ (p : Nat.Primes) (n : ℕ),
      Λ ((p : ℕ) ^ (n + 1)) /
        ((((p : ℕ) ^ (n + 1) : ℕ) : ℝ) ^ s * Real.log (((p : ℕ) ^ (n + 1) : ℕ) : ℝ))
      = (z p) ^ (n + 1) / (n + 1) := by
    intro p n
    have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast p.prop.one_lt
    have hlogp : 0 < Real.log (p : ℝ) := Real.log_pos hp1
    rw [vonMangoldt_apply_pow (Nat.succ_ne_zero n), vonMangoldt_apply_prime p.prop]
    have hcast : (((p : ℕ) ^ (n + 1) : ℕ) : ℝ) = (p : ℝ) ^ (n + 1) := by push_cast; ring
    rw [hcast, Real.log_pow]
    rw [show (z p) ^ (n + 1) = ((p : ℝ) ^ (n + 1)) ^ (-s) by
      rw [hz]; rw [← Real.rpow_natCast ((p : ℝ) ^ (-s)) (n + 1),
        ← Real.rpow_natCast ((p : ℝ)) (n + 1), ← Real.rpow_mul (by positivity),
        ← Real.rpow_mul (by positivity)]; ring_nf]
    rw [Real.rpow_neg (by positivity)]
    field_simp
    push_cast
    ring
  -- (VI) reindex via the prime-power equivalence
  set F : ℕ → ℝ := fun n => Λ n / ((n : ℝ) ^ s * Real.log n) with hF
  -- support of F is contained in prime powers
  have hsupp : Function.support F ⊆ {n : ℕ | IsPrimePow n} := by
    intro n hn
    rw [Function.mem_support] at hn
    simp only [Set.mem_setOf_eq]
    by_contra hpp
    apply hn
    simp only [hF, vonMangoldt_eq_zero_iff.mpr hpp, zero_div]
  -- the product sum equals the subtype sum
  have hprod_eq : (∑' pk : Nat.Primes × ℕ, (z pk.1) ^ (pk.2 + 1) / (pk.2 + 1))
      = ∑' m : {n : ℕ // IsPrimePow n}, F m.val := by
    rw [← Equiv.tsum_eq Nat.Primes.prodNatEquiv (fun m : {n : ℕ // IsPrimePow n} => F m.val)]
    apply tsum_congr
    intro pk
    rw [Nat.Primes.coe_prodNatEquiv_apply, hF]
    exact (hpoint pk.1 pk.2).symm
  -- assemble
  rw [hSr_double, ← hsummable_g.tsum_prod' (fun p => (htaylor p).summable), hprod_eq]
  exact tsum_subtype_eq_of_support_subset hsupp

section
open MeasureTheory Set

-- Helpers for `log_zeta_eq_integ` (#1583): Abel summation / sum-integral interchange.
namespace LogZetaInteg

/-- The summatory coefficient `Λ d / (d log d)`. -/
private noncomputable def c (d : ℕ) : ℝ := Λ d / (d * Real.log d)

/-- The per-index integrand: `c d` times the rpow restricted to `Ici (d:ℝ)`. -/
private noncomputable def f (s : ℝ) (d : ℕ) (x : ℝ) : ℝ :=
    c d * (Set.Ici (d:ℝ)).indicator (fun x => x ^ (-s)) x

@[simp]
private lemma c_zero : c 0 = 0 := by simp [c]
@[simp]
private lemma c_one : c 1 = 0 := by simp [c, vonMangoldt_apply_one]

/-- `c d ≥ 0` for all `d`. -/
private lemma c_nonneg (d : ℕ) : 0 ≤ c d := by
  unfold c
  rcases Nat.eq_zero_or_pos d with hd | hd
  · subst hd; simp
  · apply div_nonneg vonMangoldt_nonneg
    have : (0:ℝ) ≤ (d:ℝ) := Nat.cast_nonneg d
    have hlog : 0 ≤ Real.log d := Real.log_natCast_nonneg d
    positivity

/-- General comparison majorant: `(log n)^a / n^s` is summable for any real `a` and `s > 1`,
since `(log x)^a = o(x^ε)` for every `ε > 0`. All the summability conditions below reduce to
this by domination. -/
private lemma summable_log_rpow_div_rpow (a : ℝ) {s : ℝ} (hs : 1 < s) :
    Summable (fun n : ℕ => (Real.log n) ^ a / (n:ℝ) ^ s) := by
  have hε : (0:ℝ) < (s - 1) / 2 := by linarith
  refine summable_of_isBigO_nat (g := fun n : ℕ => (n:ℝ) ^ ((s - 1) / 2 - s)) ?_ ?_
  · rw [Real.summable_nat_rpow]; linarith
  · have ho : (fun x : ℝ => (Real.log x) ^ a) =O[atTop] (fun x : ℝ => x ^ ((s - 1) / 2)) :=
      (isLittleO_log_rpow_rpow_atTop a hε).isBigO
    have hmul : (fun x : ℝ => (Real.log x) ^ a / x ^ s)
        =O[atTop] (fun x : ℝ => x ^ ((s - 1) / 2) / x ^ s) := by
      simpa only [div_eq_mul_inv] using ho.mul (isBigO_refl (fun x : ℝ => (x ^ s)⁻¹) atTop)
    have heq : (fun x : ℝ => x ^ ((s - 1) / 2) / x ^ s)
        =ᶠ[atTop] (fun x : ℝ => x ^ ((s - 1) / 2 - s)) := by
      filter_upwards [eventually_gt_atTop 0] with x hx
      rw [← Real.rpow_sub hx]
    exact (hmul.trans_eventuallyEq heq).natCast_atTop

/-- Real summability of `Λ n / n^s` for `s > 1`: dominated by `log n / n^s` via `Λ n ≤ log n`. -/
private lemma summable_vonMangoldt_div_rpow (s : ℝ) (hs : 1 < s) :
    Summable (fun n : ℕ => (Λ n : ℝ) / (n:ℝ) ^ s) := by
  refine Summable.of_nonneg_of_le (fun n => div_nonneg vonMangoldt_nonneg (by positivity)) ?_
    (summable_log_rpow_div_rpow 1 hs)
  intro n
  rw [Real.rpow_one]
  gcongr
  exact vonMangoldt_le_log

/-- Real summability of `Λ n / (n^s * log n)` for `s > 1` (compare with the previous lemma). -/
private lemma summable_c_term (s : ℝ) (hs : 1 < s) :
    Summable (fun d : ℕ => c d * ((d:ℝ) ^ (1 - s) / (s - 1))) := by
  have hs1 : (0:ℝ) < s - 1 := by linarith
  have hlog2 : (0:ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  -- Majorise by `(1/(log 2·(s-1)))·(Λ d/d^s)`, summable by `summable_vonMangoldt_div_rpow`.
  refine Summable.of_nonneg_of_le (fun d => ?_) (fun d => ?_)
    ((summable_vonMangoldt_div_rpow s hs).mul_left (1 / (Real.log 2 * (s - 1))))
  · -- `0 ≤ c d * (d^(1-s)/(s-1))`
    refine mul_nonneg (c_nonneg d) (div_nonneg ?_ hs1.le)
    rcases eq_or_ne (d:ℝ) 0 with hd | hd
    · rw [hd, Real.zero_rpow (by linarith : (1 - s) ≠ 0)]
    · positivity
  · -- `c d * (d^(1-s)/(s-1)) ≤ (1/(log 2·(s-1)))·(Λ d/d^s)`
    rcases lt_or_ge d 2 with hd | hd
    · have hc : c d = 0 := by interval_cases d <;> simp
      rw [hc, zero_mul]
      exact mul_nonneg (by positivity) (div_nonneg vonMangoldt_nonneg (by positivity))
    · have hd2 : (2:ℝ) ≤ (d:ℝ) := by exact_mod_cast hd
      have hd0 : (0:ℝ) < (d:ℝ) := by linarith
      have hlogge : Real.log 2 ≤ Real.log d := Real.log_le_log (by norm_num) hd2
      have hds : (0:ℝ) < (d:ℝ) ^ s := Real.rpow_pos_of_pos hd0 s
      have hkey : c d * ((d:ℝ) ^ (1 - s) / (s - 1)) = Λ d / ((d:ℝ) ^ s * Real.log d * (s - 1)) := by
        unfold c
        rw [show (1 - s : ℝ) = -s + 1 by ring, Real.rpow_add hd0, Real.rpow_one, Real.rpow_neg hd0.le]
        field_simp
      -- `Λ d / (d^s·log d·(s-1)) ≤ Λ d / (d^s·log 2·(s-1))` since `log 2 ≤ log d`.
      have hcb : (d:ℝ) ^ s * Real.log 2 * (s - 1) ≤ (d:ℝ) ^ s * Real.log d * (s - 1) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlogge hds.le) hs1.le
      rw [hkey, show (1 / (Real.log 2 * (s - 1))) * ((Λ d : ℝ) / (d:ℝ) ^ s)
          = Λ d / ((d:ℝ) ^ s * Real.log 2 * (s - 1)) from by field_simp]
      exact div_le_div_of_nonneg_left vonMangoldt_nonneg (by positivity) hcb

/-- The integration-by-parts identity (#1583), with explicit qualifiers. -/
theorem log_zeta_eq_integ_aux (s : ℝ) (hs : 1 < s) :
    Real.log (riemannZeta (s:ℂ)).re =
      (s - 1) * ∫ x in Set.Ioi 1, (Real.log (Real.log x) + γ + E₂Λ x) * x ^ (-s) := by
  rw [Mertens.log_zeta_eq_sum s hs]
  symm
  have hstep1 : ∀ x ∈ Set.Ioi (1:ℝ),
      (Real.log (Real.log x) + γ + E₂Λ x) * x ^ (-s)
        = (∑ d ∈ Finset.Ioc 0 ⌊x⌋₊, c d) * x ^ (-s) := by
    intro x hx
    simp only [Mertens.E₂Λ, c]
    ring
  have hstep2 : ∀ x ∈ Set.Ioi (1:ℝ),
      (Real.log (Real.log x) + γ + E₂Λ x) * x ^ (-s) = ∑' d : ℕ, f s d x := by
    intro x hx
    rw [hstep1 x hx]
    simp only [f]
    rw [Finset.sum_mul]
    have hx0 : (0:ℝ) ≤ x := by have := hx; simp only [Set.mem_Ioi] at this; linarith
    rw [tsum_eq_sum (s := Finset.Ioc 0 ⌊x⌋₊) ?_]
    · apply Finset.sum_congr rfl
      intro d hd
      simp only [Finset.mem_Ioc] at hd
      have hdx : (d:ℝ) ≤ x := by
        rw [← Nat.le_floor_iff hx0]; exact hd.2
      rw [Set.indicator_of_mem (by simpa using hdx)]
    · intro d hd
      simp only [Finset.mem_Ioc, not_and, not_le] at hd
      rcases Nat.eq_zero_or_pos d with hd0 | hd0
      · subst hd0; simp
      · have hfloor : ⌊x⌋₊ < d := hd hd0
        have hdx : x < (d:ℝ) := by
          rw [← Nat.floor_lt hx0]; exact hfloor
        rw [Set.indicator_of_notMem (by simpa using not_le.mpr hdx)]
        ring
  rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioi hstep2]
  have hperterm : ∀ d : ℕ, ∫ x in Set.Ioi (1:ℝ), f s d x = c d * ((d:ℝ) ^ (1 - s) / (s - 1)) := by
    intro d
    rcases Nat.eq_zero_or_pos d with hd0 | hd0
    · subst hd0; simp [f]
    simp only [f]
    rw [MeasureTheory.integral_const_mul, MeasureTheory.setIntegral_indicator measurableSet_Ici]
    congr 1
    have hdR : (1:ℝ) ≤ (d:ℝ) := by exact_mod_cast hd0
    have hdR0 : (0:ℝ) < (d:ℝ) := by exact_mod_cast hd0
    set A : Set ℝ := Set.Ioi (1:ℝ) ∩ Set.Ici (d:ℝ) with hA
    have hae : A =ᵐ[volume] Set.Ioi (d:ℝ) := by
      have h1 : A =ᵐ[volume] (Set.Ici (1:ℝ) ∩ Set.Ici (d:ℝ) : Set ℝ) :=
        MeasureTheory.ae_eq_set_inter MeasureTheory.Ioi_ae_eq_Ici (ae_eq_refl _)
      rw [Set.Ici_inter_Ici, max_eq_right hdR] at h1
      exact h1.trans MeasureTheory.Ioi_ae_eq_Ici.symm
    rw [MeasureTheory.setIntegral_congr_set hae]
    rw [integral_Ioi_rpow_of_lt (by linarith : (-s:ℝ) < -1) hdR0,
      show (-s + 1 : ℝ) = 1 - s by ring]
    have hs1 : (1 - s) ≠ 0 := by linarith
    have hs2 : (s - 1) ≠ 0 := by linarith
    field_simp
    ring
  have hint : ∀ d : ℕ, MeasureTheory.IntegrableOn (f s d) (Set.Ioi (1:ℝ)) := by
    intro d
    unfold f
    apply MeasureTheory.Integrable.const_mul
    rw [show MeasureTheory.Integrable ((Set.Ici (d:ℝ)).indicator fun x => x ^ (-s))
        (volume.restrict (Set.Ioi (1:ℝ)))
      ↔ MeasureTheory.IntegrableOn ((Set.Ici (d:ℝ)).indicator fun x => x ^ (-s))
          (Set.Ioi (1:ℝ)) volume from Iff.rfl,
      MeasureTheory.integrableOn_indicator_iff measurableSet_Ici.nullMeasurableSet]
    apply MeasureTheory.IntegrableOn.mono_set
      (integrableOn_Ioi_rpow_of_lt (by linarith : (-s:ℝ) < -1) (by norm_num : (0:ℝ) < 1/2))
    intro x hx
    simp only [Set.mem_inter_iff, Set.mem_Ici, Set.mem_Ioi] at hx ⊢
    linarith [hx.2]
  have hnorm_int : ∀ d : ℕ,
      ∫ x in Set.Ioi (1:ℝ), ‖f s d x‖ = c d * ((d:ℝ) ^ (1 - s) / (s - 1)) := by
    intro d
    rw [← hperterm d]
    apply MeasureTheory.setIntegral_congr_fun measurableSet_Ioi
    intro x hx
    simp only [Set.mem_Ioi] at hx
    have hfnn : 0 ≤ f s d x := by
      simp only [f]
      apply mul_nonneg (c_nonneg d)
      by_cases hxd : (d:ℝ) ≤ x
      · rw [Set.indicator_of_mem (by simpa using hxd)]
        exact le_of_lt (Real.rpow_pos_of_pos (by linarith) _)
      · rw [Set.indicator_of_notMem (by simpa using hxd)]
    change ‖f s d x‖ = f s d x
    rw [Real.norm_eq_abs, abs_of_nonneg hfnn]
  have hinterchange : ∫ x in Set.Ioi (1:ℝ), ∑' d : ℕ, f s d x
      = ∑' d : ℕ, ∫ x in Set.Ioi (1:ℝ), f s d x := by
    refine (MeasureTheory.integral_tsum_of_summable_integral_norm hint ?_).symm
    apply (summable_c_term s hs).congr
    intro d
    exact (hnorm_int d).symm
  rw [hinterchange]
  simp_rw [hperterm]
  rw [← tsum_mul_left]
  apply tsum_congr
  intro d
  rcases Nat.eq_zero_or_pos d with hd0 | hd0
  · subst hd0; simp
  · have hdR : (0:ℝ) < (d:ℝ) := by exact_mod_cast hd0
    have hsub : (d:ℝ) ^ (1 - s) = (d:ℝ) ^ (-s) * (d:ℝ) := by
      rw [show (1 - s : ℝ) = -s + 1 by ring, Real.rpow_add hdR, Real.rpow_one]
    have hs1 : s - 1 ≠ 0 := by linarith
    have hneg : (d:ℝ) ^ (-s) = ((d:ℝ) ^ s)⁻¹ := by
      rw [Real.rpow_neg (le_of_lt hdR)]
    unfold c
    rw [hsub, hneg]
    field_simp

end LogZetaInteg
end


private theorem log_zeta_eq_integ (s : ℝ) (hs : 1 < s) :
    log (riemannZeta (s:ℂ)).re = (s - 1) * ∫ x in .Ioi 1, (log (log x) + γ + E₂Λ x) * x^(-s) :=
  LogZetaInteg.log_zeta_eq_integ_aux s hs


private theorem mul_integ_log_log_eq (s : ℝ) (hs : 1 < s) :
    (s - 1) * ∫ x in .Ioi 1, log (log x) * x^(-s) = - log (s - 1) + deriv Gamma 1 :=
  mul_integ_log_log_eq_aux s hs


private theorem mul_integ_gamma_eq (s) (hs : 1 < s) : (s - 1) * ∫ x in .Ioi 1, γ * x^(-s) = γ := by
  rw [MeasureTheory.integral_const_mul γ (· ^ (-s)), @integral_Ioi_rpow_of_lt (-s), one_rpow] <;>
    grind

-- Integrability helpers for the integral splitting in `log_zeta_eq` (#1319).
-- Each summand of `(log (log x) + γ + E₂Λ x) * x^(-s)` is separately integrable on `Ioi 1`.

/-- Comparison test for `x ^ (-s)` decay: if `f` is measurable and dominated by `B * x ^ a` on
`Set.Ioi c` (with `0 < c` and `a + 1 < s`), then `fun x ↦ f x * x ^ (-s)` is integrable there.
This is the integral analogue of the summability of `O(x ^ a / x ^ s)` series and packages the
decay estimate reused for each tail in `log_zeta_eq`. -/
private theorem integrableOn_Ioi_mul_rpow_neg_of_abs_le
    {c B a s : ℝ} (hc : 0 < c) (has : a + 1 < s) {f : ℝ → ℝ} (hf : Measurable f)
    (hbound : ∀ x ∈ Set.Ioi c, |f x| ≤ B * x ^ a) :
    MeasureTheory.IntegrableOn (fun x => f x * x ^ (-s)) (Set.Ioi c) := by
  have hg : MeasureTheory.IntegrableOn (fun x => B * x ^ (a - s)) (Set.Ioi c) :=
    (integrableOn_Ioi_rpow_of_lt (by linarith : a - s < -1) hc).const_mul B
  refine MeasureTheory.Integrable.mono' hg
    (hf.mul (measurable_id.pow_const (-s))).aestronglyMeasurable ?_
  filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with x hx
  have hxpos : (0:ℝ) < x := hc.trans hx
  have hxs : (0:ℝ) < x ^ (-s) := Real.rpow_pos_of_pos hxpos _
  rw [norm_mul, norm_eq_abs, norm_eq_abs, abs_of_pos hxs]
  calc |f x| * x ^ (-s) ≤ B * x ^ a * x ^ (-s) :=
        mul_le_mul_of_nonneg_right (hbound x hx) hxs.le
    _ = B * x ^ (a - s) := by rw [mul_assoc, ← Real.rpow_add hxpos, sub_eq_add_neg]

/-- `log (log x) * x ^ (-s)` is integrable on `Ioi 1` for `s > 1`
(log-log singularity at `1` is integrable; `x^(-s)` gives decay). -/
private theorem integrableOn_log_log_mul_rpow (s : ℝ) (hs : 1 < s) :
    MeasureTheory.IntegrableOn (fun x => log (log x) * x ^ (-s)) (Set.Ioi 1) := by
  rw [← Set.Ioc_union_Ioi_eq_Ioi (by norm_num : (1:ℝ) ≤ 2)]
  apply MeasureTheory.IntegrableOn.union
  · -- Near `1`: `log (log x)` is integrable (log-log singularity) and `x^(-s) ≤ 1`.
    have hll : MeasureTheory.IntegrableOn (fun x => log (log x)) (Set.Ioc 1 2) := by
      have h : IntervalIntegrable (log ∘ log) MeasureTheory.volume 1 2 := by
        apply MeromorphicOn.intervalIntegrable_log
        intro x hx
        rw [Set.uIcc_of_le (by norm_num : (1:ℝ) ≤ 2)] at hx
        exact (analyticAt_log (by linarith [hx.1] : 0 < x)).meromorphicAt
      exact (intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)).mp h
    have hmul : MeasureTheory.IntegrableOn (fun x => x ^ (-s) * log (log x)) (Set.Ioc 1 2) := by
      apply hll.bdd_mul (c := 1)
      · fun_prop
      · filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioc] with x hx
        rw [norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (by linarith [hx.1] : (0:ℝ) ≤ x) _)]
        calc x ^ (-s) ≤ (1:ℝ) ^ (-s) :=
              Real.rpow_le_rpow_of_nonpos (by norm_num) hx.1.le (by linarith)
          _ = 1 := Real.one_rpow _
    simpa [mul_comm] using hmul
  · -- Tail (`Ioi 2`): `|log (log x)| ≤ (1/ε + |log (log 2)|)·x^ε` with `ε = (s-1)/2`, `ε + 1 < s`.
    set ε := (s - 1) / 2 with hε
    have hεpos : 0 < ε := by rw [hε]; linarith
    refine integrableOn_Ioi_mul_rpow_neg_of_abs_le (a := ε) (B := 1 / ε + |log (log 2)|)
      (by norm_num) (by rw [hε]; linarith) (Real.measurable_log.comp Real.measurable_log) ?_
    intro x hx
    simp only [Set.mem_Ioi] at hx
    have hx1 : (1:ℝ) ≤ x ^ ε := Real.one_le_rpow (by linarith) hεpos.le
    have hlogx : 0 < log x := Real.log_pos (by linarith)
    have hlog2 : 0 < log 2 := Real.log_pos (by norm_num)
    have hmono : log 2 ≤ log x := Real.log_le_log (by norm_num) (by linarith)
    have hub : log (log x) ≤ x ^ ε / ε :=
      calc log (log x) ≤ log x := (Real.log_le_sub_one_of_pos hlogx).trans (by linarith)
        _ ≤ x ^ ε / ε := Real.log_le_rpow_div (by linarith) hεpos
    have hlb : log (log 2) ≤ log (log x) := Real.log_le_log hlog2 hmono
    have hxε : 0 ≤ x ^ ε / ε := by positivity
    calc |log (log x)| ≤ x ^ ε / ε + |log (log 2)| := by
          rw [abs_le]
          exact ⟨by linarith [neg_abs_le (log (log 2))],
            by linarith [abs_nonneg (log (log 2))]⟩
      _ ≤ (1 / ε + |log (log 2)|) * x ^ ε := by
          have h2 : |log (log 2)| ≤ |log (log 2)| * x ^ ε := le_mul_of_one_le_right (abs_nonneg _) hx1
          have h1 : x ^ ε / ε = 1 / ε * x ^ ε := by ring
          rw [add_mul]; linarith

/-- `γ * x ^ (-s)` is integrable on `Ioi 1` for `s > 1`. -/
private theorem integrableOn_γ_mul_rpow (s : ℝ) (hs : 1 < s) :
    MeasureTheory.IntegrableOn (fun x => γ * x ^ (-s)) (Set.Ioi 1) := by
  exact (integrableOn_Ioi_rpow_of_lt (by linarith : -s < -1) one_pos).const_mul γ

/-- `E₂Λ x * x ^ (-s)` is integrable on `Ioi 1` for `s > 1`
(`E₂Λ ~ -log(log x)` near `1`, and `E₂Λ = O(1/log x)` at `∞`). -/
private theorem integrableOn_E₂Λ_mul_rpow (s : ℝ) (hs : 1 < s) :
    MeasureTheory.IntegrableOn (fun x => E₂Λ x * x ^ (-s)) (Set.Ioi 1) := by
  rw [← Set.Ioo_union_Ici_eq_Ioi (by norm_num : (1:ℝ) < 2)]
  apply MeasureTheory.IntegrableOn.union
  · -- Near `1`: `⌊x⌋₊ = 1`, the sum is `0`, so `E₂Λ x = -log (log x) - γ`.
    have hsub : Set.Ioo (1:ℝ) 2 ⊆ Set.Ioi 1 := fun x hx => hx.1
    have h1 := (integrableOn_γ_mul_rpow s hs).mono_set hsub
    have h2 := (integrableOn_log_log_mul_rpow s hs).mono_set hsub
    have hb : MeasureTheory.IntegrableOn
        (fun x => -(log (log x) * x ^ (-s)) - γ * x ^ (-s)) (Set.Ioo 1 2) :=
      h2.neg.sub h1
    apply hb.congr_fun _ measurableSet_Ioo
    intro x hx
    simp only [Set.mem_Ioo] at hx
    have hfloor : ⌊ x ⌋₊ = 1 := by
      rw [Nat.floor_eq_iff (by linarith)]
      exact ⟨by push_cast; linarith [hx.1], by push_cast; linarith [hx.2]⟩
    have hsum : (∑ d ∈ Ioc 0 ⌊ x ⌋₊, (Λ d) / ((d:ℝ) * log d)) = 0 := by rw [hfloor]; norm_num
    change -(log (log x) * x ^ (-s)) - γ * x ^ (-s)
        = (∑ d ∈ Ioc 0 ⌊ x ⌋₊, (Λ d) / (d * log d) - log (log x) - γ) * x ^ (-s)
    rw [hsum]; ring
  · -- Tail: `|E₂Λ x| ≤ (log 4 + 6)/log x ≤ (log 4 + 6)/log 2` is bounded (`a = 0`), times decay.
    rw [integrableOn_Ici_iff_integrableOn_Ioi]
    refine integrableOn_Ioi_mul_rpow_neg_of_abs_le (a := 0) (B := (log 4 + 6) / log 2)
      (by norm_num) (by linarith) (by fun_prop) ?_
    intro x hx
    simp only [Set.mem_Ioi] at hx
    have hlog2 : 0 < log 2 := Real.log_pos (by norm_num)
    have hc : 0 ≤ log 4 + 6 := by positivity
    rw [Real.rpow_zero, mul_one]
    have hb2 : (log 4 + 6) / log x ≤ (log 4 + 6) / log 2 :=
      div_le_div_of_nonneg_left hc hlog2 (Real.log_le_log (by norm_num) (le_of_lt hx))
    exact (E₂Λ.abs_le (le_of_lt hx)).trans hb2


private theorem log_zeta_eq (s : ℝ) (hs : 1 < s) :
    log (riemannZeta (s:ℂ)).re = - log (s - 1) + deriv Gamma 1 + γ + (s - 1) * ∫ x in Set.Ioi 1, E₂Λ x * x^(-s) := by
  -- Start from the integration-by-parts identity (#1583).
  rw [log_zeta_eq_integ s hs]
  -- Linearity of the integral: split into the three summands (uses the integrability helpers).
  have key : (∫ x in Set.Ioi 1, (log (log x) + γ + E₂Λ x) * x ^ (-s))
      = (∫ x in Set.Ioi 1, log (log x) * x ^ (-s))
        + (∫ x in Set.Ioi 1, γ * x ^ (-s))
        + (∫ x in Set.Ioi 1, E₂Λ x * x ^ (-s)) := by
    rw [← MeasureTheory.integral_add (integrableOn_log_log_mul_rpow s hs)
      (integrableOn_γ_mul_rpow s hs)]
    rw [← MeasureTheory.integral_add (f := fun x => log (log x) * x ^ (-s) + γ * x ^ (-s))
      (g := fun x => E₂Λ x * x ^ (-s))
      ((integrableOn_log_log_mul_rpow s hs).add (integrableOn_γ_mul_rpow s hs))
      (integrableOn_E₂Λ_mul_rpow s hs)]
    apply MeasureTheory.setIntegral_congr_fun measurableSet_Ioi
    intro x _
    ring
  -- Apply sublemmas #1584 and #1585, then finish algebraically.
  rw [key, mul_add, mul_add, mul_integ_log_log_eq s hs, mul_integ_gamma_eq s hs]

private lemma zeta_pole_mul_re_tendsto_one :
    Filter.Tendsto (fun s : ℝ => (s - 1) * (riemannZeta (s : ℂ)).re)
      (nhdsWithin 1 (Set.Ioi 1)) (nhds 1) := by
  have hofReal :
      Filter.Tendsto (fun s : ℝ => (s : ℂ)) (nhdsWithin 1 (Set.Ioi 1))
        (nhdsWithin (1 : ℂ) ({1} : Set ℂ)ᶜ) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · exact (Complex.continuous_ofReal.tendsto 1).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with s hs
      exact Set.mem_compl_singleton_iff.mpr (by
        norm_num
        exact ne_of_gt (Set.mem_Ioi.mp hs))
  have hcomplex :
      Filter.Tendsto (fun s : ℝ => ((s : ℂ) - 1) * riemannZeta (s : ℂ))
        (nhdsWithin 1 (Set.Ioi 1)) (nhds 1) :=
    riemannZeta_residue_one.comp hofReal
  have hreal :
      Filter.Tendsto
        (fun s : ℝ => (((s : ℂ) - 1) * riemannZeta (s : ℂ)).re)
        (nhdsWithin 1 (Set.Ioi 1)) (nhds (1 : ℝ)) :=
    (Complex.continuous_re.tendsto (1 : ℂ)).comp hcomplex
  simpa [Complex.ofReal_sub, Complex.ofReal_mul] using hreal


private theorem log_zeta_limit :
    Filter.Tendsto
      (fun s : ℝ => Real.log (riemannZeta (s : ℂ)).re + Real.log (s - 1))
      (nhdsWithin 1 (Set.Ioi 1)) (nhds 0) := by
  have hlog :
      Filter.Tendsto
        (fun s : ℝ => Real.log ((s - 1) * (riemannZeta (s : ℂ)).re))
        (nhdsWithin 1 (Set.Ioi 1)) (nhds (Real.log 1)) :=
    (Real.continuousAt_log (by norm_num : (1 : ℝ) ≠ 0)).tendsto.comp
      zeta_pole_mul_re_tendsto_one
  have hEq :
      (fun s : ℝ => Real.log (riemannZeta (s : ℂ)).re + Real.log (s - 1))
        =ᶠ[nhdsWithin 1 (Set.Ioi 1)]
      fun s : ℝ => Real.log ((s - 1) * (riemannZeta (s : ℂ)).re) := by
    filter_upwards [self_mem_nhdsWithin] with s hs
    have hspos : 0 < s - 1 := sub_pos.mpr (Set.mem_Ioi.mp hs)
    have hzpos : 0 < (riemannZeta (s : ℂ)).re :=
      riemannZeta_re_pos_of_one_lt (Set.mem_Ioi.mp hs)
    rw [Real.log_mul hspos.ne' hzpos.ne']
    ring
  simpa using hlog.congr' (hEq.mono fun s hs => hs.symm)

-- Helpers for `deriv_gamma_add_γ_eq_zero` (#1320): take `s → 1⁺` in `log_zeta_eq`.
section
open MeasureTheory Set

/-- `E₂Λ` is measurable: its Mangoldt-sum part factors through `⌊·⌋₊` and the rest is
continuous/measurable. -/
private lemma measurable_E₂Λ : Measurable E₂Λ := by fun_prop

/-- On `(1,2)` the Mangoldt sum is empty (`⌊x⌋₊ = 1`), so `E₂Λ x = - log (log x) - γ`. -/
private lemma E₂Λ_eq_on_Ioo {x : ℝ} (hx : x ∈ Set.Ioo (1 : ℝ) 2) :
    E₂Λ x = - log (log x) - γ := by
  obtain ⟨h1, h2⟩ := hx
  have hf : ⌊x⌋₊ = 1 := by
    rw [Nat.floor_eq_iff (by linarith)]
    exact ⟨by exact_mod_cast h1.le, by exact_mod_cast h2⟩
  unfold E₂Λ
  rw [hf]
  simp

/-- Domination of `|E₂Λ|` near `1`: for `x ∈ (1,2)`, `|E₂Λ x| ≤ |log (x-1)| + log 2 + |γ|`,
the RHS being integrable on `(1,2)` (the `log (x-1)` is integrable across the singularity at `1`). -/
private lemma abs_E₂Λ_le_on_Ioo {x : ℝ} (hx : x ∈ Set.Ioo (1 : ℝ) 2) :
    |E₂Λ x| ≤ |log (x - 1)| + log 2 + |γ| := by
  obtain ⟨hx1, hx2⟩ := hx
  have hloglog : |log (log x)| ≤ |log (x - 1)| + log 2 := by
    have hxpos : (0:ℝ) < x := by linarith
    have hlogx_pos : 0 < log x := Real.log_pos hx1
    have hxm1 : 0 < x - 1 := by linarith
    have hub : log x ≤ x - 1 := by have := Real.log_le_sub_one_of_pos hxpos; linarith
    have hlb2 : (x - 1) / 2 ≤ log x := by
      have h := Real.log_le_sub_one_of_pos (x := 1 / x) (by positivity)
      rw [Real.log_div one_ne_zero (by positivity), Real.log_one] at h
      simp only [zero_sub] at h
      have h12 : (x - 1) / 2 ≤ 1 - 1 / x := by
        rw [← sub_nonneg]
        have e : (1 - 1 / x) - (x - 1) / 2 = (3 * x - 2 - x ^ 2) / (2 * x) := by field_simp; ring
        rw [e]; exact div_nonneg (by nlinarith [hx1, hx2]) (by positivity)
      linarith
    have hupper : log (log x) ≤ log (x - 1) := Real.log_le_log hlogx_pos hub
    have hlower : log (x - 1) - log 2 ≤ log (log x) := by
      have := Real.log_le_log (show (0:ℝ) < (x - 1) / 2 by positivity) hlb2
      rwa [Real.log_div (by linarith) (by norm_num)] at this
    have h2 : (0:ℝ) ≤ log 2 := Real.log_nonneg (by norm_num)
    rw [abs_le]
    exact ⟨by have := neg_abs_le (log (x - 1)); linarith,
          by have := le_abs_self (log (x - 1)); linarith⟩
  rw [E₂Λ_eq_on_Ioo ⟨hx1, hx2⟩]
  have htri : |(- log (log x) - γ)| ≤ |log (log x)| + |γ| := by
    have h := abs_sub (-log (log x)) γ
    rwa [abs_neg] at h
  linarith

/-- Constant bound on `|E₂Λ|` for `2 ≤ x`, sharpening `E₂Λ.abs_le` via `log 2 ≤ log x`. -/
private lemma abs_E₂Λ_le_const {x : ℝ} (hx : 2 ≤ x) :
    |E₂Λ x| ≤ (log 4 + 6) / log 2 :=
  (E₂Λ.abs_le hx).trans <| div_le_div_of_nonneg_left (by positivity)
    (Real.log_pos (by norm_num)) (Real.log_le_log (by norm_num) hx)

/-- The near-1 dominating function `|log (x-1)| + log 2 + |γ|` is integrable on `(1,2)`
(it dominates `|E₂Λ|` there, handling the log-log singularity at `1`). -/
private lemma integrableOn_log_sub_one_bound :
    IntegrableOn (fun x => |log (x - 1)| + log 2 + |γ|) (Set.Ioo 1 2) volume := by
  have hlog : IntegrableOn (fun x => |log (x - 1)|) (Set.Ioo 1 2) volume := by
    have h0 : IntervalIntegrable (fun x => log x) volume 0 1 :=
      intervalIntegral.intervalIntegrable_log'
    have h1 : IntervalIntegrable (fun x => log (x - 1)) volume (0 + 1) (1 + 1) :=
      h0.comp_sub_right 1
    norm_num at h1
    exact (h1.1.mono_set Set.Ioo_subset_Ioc_self).abs
  have hc : IntegrableOn (fun _ : ℝ => log 2 + |γ|) (Set.Ioo (1 : ℝ) 2) volume :=
    integrableOn_const (measure_Ioo_lt_top).ne (by finiteness)
  have hsum : IntegrableOn (fun x => |log (x - 1)| + (log 2 + |γ|)) (Set.Ioo 1 2) volume :=
    hlog.add hc
  exact hsum.congr_fun (fun x _ => by ring) measurableSet_Ioo

/-- `E₂Λ` is integrable on every bounded interval `(1, X)` (`X ≥ 2`): log-log singularity near
`1` plus boundedness on `[2, X]`. -/
private lemma integrableOn_E₂Λ_Ioo {X : ℝ} (_hX : 2 ≤ X) :
    IntegrableOn E₂Λ (Set.Ioo 1 X) volume := by
  have hsub : Set.Ioo (1 : ℝ) X ⊆ Set.Ioo 1 2 ∪ Set.Icc 2 X := by
    intro x hx; simp only [Set.mem_Ioo, Set.mem_union, Set.mem_Icc] at *
    rcases lt_or_ge x 2 with h | h
    · exact Or.inl ⟨hx.1, h⟩
    · exact Or.inr ⟨h, hx.2.le⟩
  apply IntegrableOn.mono_set _ hsub
  apply IntegrableOn.union
  · have hg := integrableOn_log_sub_one_bound
    refine Integrable.mono' hg measurable_E₂Λ.aestronglyMeasurable ?_
    filter_upwards [self_mem_ae_restrict measurableSet_Ioo] with x hx
    rw [Real.norm_eq_abs]; exact abs_E₂Λ_le_on_Ioo hx
  · refine Integrable.mono' (g := fun _ => (log 4 + 6) / log 2) ?_
      measurable_E₂Λ.aestronglyMeasurable ?_
    · exact integrableOn_const (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top) (by finiteness)
    · filter_upwards [self_mem_ae_restrict measurableSet_Icc] with x hx
      rw [Real.norm_eq_abs]; exact abs_E₂Λ_le_const hx.1

/-- The error integral, scaled by `(s-1)`, vanishes as `s → 1⁺` (uses `E₂Λ =o(1)`). -/
private lemma sub_one_mul_integral_E₂Λ_tendsto :
    Filter.Tendsto (fun s : ℝ => (s - 1) * ∫ x in Set.Ioi 1, E₂Λ x * x ^ (-s))
      (nhdsWithin 1 (Set.Ioi 1)) (nhds 0) := by
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  -- Choose `X ≥ 2` so that `|E₂Λ x| ≤ ε/2` for `x ≥ X` (from `E₂Λ =o(1)`).
  obtain ⟨X₀, hX₀⟩ : ∃ X, ∀ x ≥ X, |E₂Λ x| ≤ ε / 2 := by
    have := E₂Λ.bound'.def (by positivity : (0:ℝ) < ε / 2)
    simp only [Real.norm_eq_abs, abs_one, mul_one] at this
    rw [Filter.eventually_atTop] at this; exact this
  set X := max X₀ 2 with hXdef
  have hX2 : 2 ≤ X := le_max_right _ _
  have hXge : ∀ x ≥ X, |E₂Λ x| ≤ ε / 2 := fun x hx => hX₀ x (le_trans (le_max_left _ _) hx)
  -- `B` is the (finite) mass of `|E₂Λ|` on `(1, X)`.
  set B := ∫ x in Set.Ioo 1 X, |E₂Λ x| with hBdef
  have hB0 : 0 ≤ B := setIntegral_nonneg measurableSet_Ioo (fun x _ => abs_nonneg _)
  refine ⟨min 1 (ε / 2 / (B + 1)), by positivity, ?_⟩
  intro s hs hdist
  simp only [Set.mem_Ioi] at hs
  rw [Real.dist_eq] at hdist
  have hs1 : s - 1 < min 1 (ε / 2 / (B + 1)) := by
    rw [abs_of_pos (by linarith)] at hdist; exact hdist
  have hsm1 : 0 < s - 1 := by linarith
  -- `|E₂Λ|·x^(-s)` is integrable on `(1,∞)` and its subintervals.
  have hintAbs : IntegrableOn (fun x => |E₂Λ x| * x ^ (-s)) (Set.Ioi 1) volume := by
    have h2 : IntegrableOn (fun x => |E₂Λ x * x ^ (-s)|) (Set.Ioi 1) volume :=
      (integrableOn_E₂Λ_mul_rpow s hs).abs
    refine h2.congr_fun ?_ measurableSet_Ioi
    intro x hx; simp only [Set.mem_Ioi] at hx
    change |E₂Λ x * x ^ (-s)| = |E₂Λ x| * x ^ (-s)
    rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg (by linarith) _)]
  have hintAbsIoc : IntegrableOn (fun x => |E₂Λ x| * x ^ (-s)) (Set.Ioc 1 X) volume :=
    hintAbs.mono_set Set.Ioc_subset_Ioi_self
  have hintAbsIoiX : IntegrableOn (fun x => |E₂Λ x| * x ^ (-s)) (Set.Ioi X) volume :=
    hintAbs.mono_set (Set.Ioi_subset_Ioi (by linarith))
  -- Split `∫_{(1,∞)} = ∫_{(1,X]} + ∫_{(X,∞)}`.
  have hsplit : ∫ x in Set.Ioi 1, |E₂Λ x| * x ^ (-s) =
      (∫ x in Set.Ioc 1 X, |E₂Λ x| * x ^ (-s)) + ∫ x in Set.Ioi X, |E₂Λ x| * x ^ (-s) := by
    have hu : Set.Ioi (1:ℝ) = Set.Ioc 1 X ∪ Set.Ioi X :=
      (Set.Ioc_union_Ioi_eq_Ioi (by linarith)).symm
    rw [hu, setIntegral_union (Set.Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
      (hintAbs.mono_set (by rw [hu]; exact Set.subset_union_left))
      (hintAbs.mono_set (by rw [hu]; exact Set.subset_union_right))]
  -- Piece 1: on `(1,X]`, `x^(-s) ≤ 1`, so the integral is `≤ B`.
  have hp1 : ∫ x in Set.Ioc 1 X, |E₂Λ x| * x ^ (-s) ≤ B := by
    rw [hBdef]
    have ha : IntegrableOn (fun x => |E₂Λ x|) (Set.Ioo 1 X) volume := (integrableOn_E₂Λ_Ioo hX2).abs
    have habsIoc : IntegrableOn (fun x => |E₂Λ x|) (Set.Ioc 1 X) volume :=
      ha.congr_set_ae (Ioo_ae_eq_Ioc).symm
    rw [← integral_Ioc_eq_integral_Ioo]
    apply setIntegral_mono_on hintAbsIoc habsIoc measurableSet_Ioc
    intro x hx
    have hx1 : (1:ℝ) ≤ x := by have := hx.1; linarith
    have hle1 : x ^ (-s) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hx1 (by linarith)
    calc |E₂Λ x| * x ^ (-s) ≤ |E₂Λ x| * 1 := by gcongr
      _ = |E₂Λ x| := mul_one _
  -- Piece 2: on `(X,∞)`, `|E₂Λ| ≤ ε/2`, and `∫_{(X,∞)} x^(-s) = X^(1-s)/(s-1)`.
  have hp2 : ∫ x in Set.Ioi X, |E₂Λ x| * x ^ (-s) ≤ (ε / 2) * (X ^ (1 - s) / (s - 1)) := by
    have hrpow_int : IntegrableOn (fun x : ℝ => x ^ (-s)) (Set.Ioi X) volume :=
      integrableOn_Ioi_rpow_of_lt (by linarith) (by linarith : (0:ℝ) < X)
    have hval : ∫ x in Set.Ioi X, x ^ (-s) = X ^ (1 - s) / (s - 1) := by
      rw [integral_Ioi_rpow_of_lt (by linarith) (by linarith : (0:ℝ) < X),
        show -s + 1 = 1 - s by ring, show (1:ℝ) - s = -(s - 1) by ring]
      rw [div_neg, neg_div, neg_neg]
    rw [← hval, ← integral_const_mul]
    apply setIntegral_mono_on hintAbsIoiX (hrpow_int.const_mul (ε / 2)) measurableSet_Ioi
    intro x hx
    have hxpos : (0:ℝ) < x := by simp only [Set.mem_Ioi] at hx; linarith
    have hnn : 0 ≤ x ^ (-s) := Real.rpow_nonneg hxpos.le _
    have hb : |E₂Λ x| ≤ ε / 2 := hXge x (by simp only [Set.mem_Ioi] at hx; linarith)
    gcongr
  have hXpow : X ^ (1 - s) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by linarith)
  -- Assemble: `(s-1)·∫|E₂Λ|·x^(-s) ≤ (s-1)·B + ε/2`.
  have hbound : (s - 1) * ∫ x in Set.Ioi 1, |E₂Λ x| * x ^ (-s) ≤ (s - 1) * B + ε / 2 := by
    rw [hsplit, mul_add]
    have ht2 : (s - 1) * ∫ x in Set.Ioi X, |E₂Λ x| * x ^ (-s) ≤ ε / 2 := by
      calc (s - 1) * ∫ x in Set.Ioi X, |E₂Λ x| * x ^ (-s)
          ≤ (s - 1) * ((ε / 2) * (X ^ (1 - s) / (s - 1))) :=
            mul_le_mul_of_nonneg_left hp2 hsm1.le
        _ = (ε / 2) * X ^ (1 - s) := by
              have hne : s - 1 ≠ 0 := by linarith
              field_simp
        _ ≤ (ε / 2) * 1 := by gcongr
        _ = ε / 2 := mul_one _
    have ht1 : (s - 1) * ∫ x in Set.Ioc 1 X, |E₂Λ x| * x ^ (-s) ≤ (s - 1) * B :=
      mul_le_mul_of_nonneg_left hp1 hsm1.le
    linarith
  -- `|(s-1)·∫ E₂Λ·x^(-s)| ≤ (s-1)·∫|E₂Λ|·x^(-s)`.
  have habs_le : |(s - 1) * ∫ x in Set.Ioi 1, E₂Λ x * x ^ (-s)|
      ≤ (s - 1) * ∫ x in Set.Ioi 1, |E₂Λ x| * x ^ (-s) := by
    rw [abs_mul, abs_of_pos hsm1]
    gcongr
    rw [← Real.norm_eq_abs]
    refine (norm_integral_le_integral_norm _).trans_eq ?_
    refine setIntegral_congr_fun measurableSet_Ioi (fun x hx => ?_)
    simp only [Set.mem_Ioi] at hx
    change ‖E₂Λ x * x ^ (-s)‖ = |E₂Λ x| * x ^ (-s)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg (by linarith) _)]
  rw [Real.dist_eq, sub_zero]
  -- `(s-1)·B + ε/2 < ε` since `s - 1 < ε/2/(B+1)`.
  have hfin : (s - 1) * B + ε / 2 < ε := by
    have hlt : s - 1 < ε / 2 / (B + 1) := lt_of_lt_of_le hs1 (min_le_right _ _)
    have hBp : 0 < B + 1 := by linarith
    have h1 : (s - 1) * B ≤ (s - 1) * (B + 1) := by nlinarith
    have h2 : (s - 1) * (B + 1) < (ε / 2 / (B + 1)) * (B + 1) := mul_lt_mul_of_pos_right hlt hBp
    have h3 : (ε / 2 / (B + 1)) * (B + 1) = ε / 2 := by field_simp
    linarith
  calc |(s - 1) * ∫ x in Set.Ioi 1, E₂Λ x * x ^ (-s)|
      ≤ (s - 1) * ∫ x in Set.Ioi 1, |E₂Λ x| * x ^ (-s) := habs_le
    _ ≤ (s - 1) * B + ε / 2 := hbound
    _ < ε := hfin

end


theorem deriv_gamma_add_γ_eq_zero : deriv Gamma 1 + γ = 0 := by
  -- For `s > 1`, `log_zeta_eq` rearranges to a constant identity.
  have key : ∀ s : ℝ, 1 < s →
      (Real.log (riemannZeta (s:ℂ)).re + Real.log (s - 1))
        - (s - 1) * ∫ x in Set.Ioi 1, E₂Λ x * x ^ (-s) = deriv Gamma 1 + γ := by
    intro s hs
    have h := log_zeta_eq s hs
    linarith
  -- The LHS is eventually constant, so its limit is that constant.
  have hconst : Filter.Tendsto
      (fun s : ℝ => (Real.log (riemannZeta (s:ℂ)).re + Real.log (s - 1))
        - (s - 1) * ∫ x in Set.Ioi 1, E₂Λ x * x ^ (-s))
      (nhdsWithin 1 (Set.Ioi 1)) (nhds (deriv Gamma 1 + γ)) := by
    refine Filter.Tendsto.congr' ?_ tendsto_const_nhds
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact (key s hs).symm
  -- But the same function tends to `0 - 0` by the two limit lemmas.
  have hlim := log_zeta_limit.sub sub_one_mul_integral_E₂Λ_tendsto
  rw [sub_zero] at hlim
  exact tendsto_nhds_unique hconst hlim

theorem γ.eq_eulerMascheroni : γ = eulerMascheroniConstant := by
  linarith [Real.eulerMascheroniConstant_eq_neg_deriv, deriv_gamma_add_γ_eq_zero]

noncomputable def M : ℝ := (∫ t in Set.Ioi 2, E₁p t / (t * log t^2)) + 1 - log (log 2)


noncomputable abbrev E₂p (x : ℝ) : ℝ := ∑ p ∈ Ioc 0 ⌊ x ⌋₊ with p.Prime, (1:ℝ) / p - log (log x) - M

theorem E₂p.eq {x : ℝ} (hx : 2 ≤ x) :
    E₂p x = E₁p x / log x - ∫ t in Set.Ioi x, E₁p t / (t * log t^2) := by
  unfold E₂p
  rw [sum_filter, ← sum_Ioc_one_eq_sum_Ioc_zero (Nat.le_floor (by grind)) (by simp [Nat.not_prime_one])]
  have (n : ℕ) : (if Nat.Prime n then (1 : ℝ) / n else 0) = (if Nat.Prime n then log n / n else 0) / log n := by
    split_ifs with h
    · have : log n ≠ 0 := by simp; grind [h.two_le]
      field
    · simp
  simp_rw [this]
  rw [sum_div_log_eq hx, sum_Ioc_one_eq_sum_Ioc_zero (Nat.le_floor (by grind)) (by simp), ← sum_filter]
  rw [sum_log_prime_div_eq]
  have : ∫ t in 2..x, (∑ n ∈ Ioc 1 ⌊t⌋₊, if Nat.Prime n then log ↑n / ↑n else 0) / (t * log t ^ 2) = ∫ t in 2..x, (1 / (t * log t) + E₁p t / (t * log t ^2)) := by
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [Set.uIcc_of_le hx, Set.mem_Icc] at ht
    rw [sum_Ioc_one_eq_sum_Ioc_zero (Nat.le_floor (by grind)) (by simp), ← sum_filter, sum_log_prime_div_eq]
    field
  rw [this, intervalIntegral.integral_add]
  · rw [integral_one_div_mul_log hx, add_div, div_self (by simp; grind)]
    unfold M
    calc
    _ = E₁p x / log x + (∫ (x : ℝ) in 2..x, E₁p x / (x * log x ^ 2)) -
      ((∫ (t : ℝ) in Set.Ioi 2, E₁p t / (t * log t ^ 2))) := by ring
    _ = _ := by
      rw [← intervalIntegral.integral_interval_add_Ioi (integrable_E₁p_div_mul_log_sq (by rfl)) (integrable_E₁p_div_mul_log_sq hx)]
      ring
  · exact intervalIntegrable_one_div_mul_log hx
  · rw [intervalIntegrable_iff, Set.uIoc_of_le hx]
    exact integrable_E₁p_div_mul_log_sq (x := 2) (by rfl)|>.mono (by grind) (by rfl)


theorem E₂p.abs_le {x : ℝ} (hx : 2 ≤ x) :
    |E₂p x| ≤ (log 4 + 6 + E₁) / log x := by
    have : 0 < log x := by apply log_pos; linarith
    rw [E₂p.eq hx, abs_le']
    constructor
    · grw [E₁p.le (by linarith)]
      have : ∫ t in Set.Ioi x, E₁p t / (t * log t^2) ≥ (- 2 - E₁) / log x := calc
        _ ≥ ∫ t in Set.Ioi x, (-2 - E₁) / (t * log t^2) := by
          apply MeasureTheory.setIntegral_mono_on (integrable_const_div_mul_log_sq (-2 - E₁) hx)
            (integrable_E₁p_div_mul_log_sq hx) (by measurability)
          intro y hy; simp at hy
          have : 1 < y := by linarith
          have : 0 < log y := log_pos this
          gcongr; exact E₁p.ge (by linarith)
        _ = _ := integ_div_mul_log_sq (-2 - E₁) hx
      grw [this]
      grind
    grw [E₁p.ge (by linarith)]
    have : ∫ t in Set.Ioi x, E₁p t / (t * log t^2) ≤ (log 4 + 4) / log x := calc
        _ ≤ ∫ t in Set.Ioi x, (log 4 + 4) / (t * log t^2) := by
          apply MeasureTheory.setIntegral_mono_on (integrable_E₁p_div_mul_log_sq hx)
            (integrable_const_div_mul_log_sq (log 4 + 4) hx) (by measurability)
          intro y hy; simp at hy
          have : 1 < y := by linarith
          have : 0 < log y := log_pos this
          gcongr; exact E₁p.le (by linarith)
        _ = _ := integ_div_mul_log_sq (log 4 + 4) hx
    grw [this]
    grind


theorem E₂p.bound : E₂p =O[atTop] (fun x ↦ 1 / log x) := by
    simp only [one_div, isBigO_iff, norm_eq_abs, norm_inv, eventually_atTop]
    use log 4 + 6 + E₁, 2
    intro x hx
    convert E₂p.abs_le hx using 1
    have : 0 < log x := by apply log_pos; linarith
    grind [abs_of_pos this]


theorem E₂p.bound' : E₂p =o[atTop] (fun _ ↦ (1:ℝ)) := E₂p.bound.trans_isLittleO inv_log_eq_o_one


lemma HasSum_log_one_sub_one_div_prime {p : ℕ} (hp : p.Prime) :
    HasSum (fun n : ℕ ↦ (-1 : ℝ) / (( n + 1) * p ^ (n + 1))) (log (1 - 1 / p)) := by
  convert! Real.hasSum_pow_div_log_of_abs_lt_one (x := 1 / p) _|>.neg using 1
  · ext
    rw [div_pow, one_pow, div_div]
    ring
  · ring
  · simp only [one_div, abs_inv, Nat.abs_cast]
    exact inv_lt_one_of_one_lt₀ (mod_cast hp.one_lt)

lemma E₂Λ_sub_E₂p_tendsto :
    Tendsto (E₂Λ - E₂p) atTop (nhds 0) := by
  exact isLittleO_one_iff ℝ|>.mp <| E₂Λ.bound'.sub E₂p.bound'

/-- Function used in the proof of `M.eq`, `Λ n / n * log n` restricted to not primes. -/
noncomputable abbrev M_eq_f (n : ℕ) :=
    if ¬n.Prime then Λ n /(n * log n) else 0

lemma E₂Λ_sub_E₂p_eq (x : ℝ) :
    E₂Λ x - E₂p x = ∑ n ∈ Ioc 0 ⌊x⌋₊, M_eq_f n - (γ - M) := by
  calc
  _ = ∑ n ∈ Ioc 0 ⌊x⌋₊, Λ n / (n * log n) - ∑ p ∈ Ioc 0 ⌊x⌋₊ with p.Prime, (1 : ℝ) / p - (γ - M) := by ring
  _ = _ := by
    rw [sum_filter, ← sum_sub_distrib]
    congr
    ext n
    split_ifs with hn
    · rw [vonMangoldt_apply_prime hn]
      have : log n ≠ 0 := by simp; grind [hn.two_le]
      field
    · ring

lemma M_eq_f.sum_tendsto :
    Tendsto (fun (x : ℝ) ↦ ∑ n ∈ Ioc 0 ⌊x⌋₊, M_eq_f n) atTop (nhds (γ - M)) := by
  apply tendsto_sub_nhds_zero_iff.mp
  convert E₂Λ_sub_E₂p_tendsto using 1
  ext
  rw [← E₂Λ_sub_E₂p_eq]
  simp

lemma M_eq_f.sum_tendsto' :
    Tendsto (fun (N : ℕ) ↦ ∑ n ∈ range N, M_eq_f n) atTop (nhds (γ - M)) := by
  have : Tendsto (fun (N : ℕ) ↦ (∑ n ∈ Ioc 0 ⌊(N : ℝ)⌋₊, M_eq_f n)) atTop (nhds (γ - M)) := M_eq_f.sum_tendsto.comp tendsto_natCast_atTop_atTop
  simp_rw [Nat.floor_natCast] at this
  apply (this.comp (tendsto_sub_atTop_nat 1)).congr'
  filter_upwards [eventually_ge_atTop 1] with N hn
  rw [Nat.range_eq_Icc_zero_sub_one, ← add_sum_Ioc_eq_sum_Icc] <;> grind

lemma M_eq_f.HasSum :
    HasSum M_eq_f (γ - M) := by
  refine hasSum_iff_tendsto_nat_of_nonneg (fun n ↦ ?_) _|>.mpr M_eq_f.sum_tendsto'
  unfold M_eq_f
  split_ifs with hn
  · rfl
  · exact div_nonneg vonMangoldt_nonneg (by positivity)

lemma M_eq_f.sum_primes :
    ∑' (p : Nat.Primes), M_eq_f p = 0 := by
  convert! tsum_zero with p
  grind

lemma tsum_primes_eq_tsum_ite (f : ℕ → ℝ) :
    ∑' (n : Nat.Primes), f n = ∑' (n : ℕ), if n.Prime then f n else 0 := by
  convert! _root_.tsum_subtype Nat.Prime f using 2
  ext
  simp [Set.indicator]
  congr

lemma tsum_M_eq_f_eq_tsum :
    -∑' (n : ℕ), M_eq_f n = ∑' p : ℕ, if p.Prime then log (1 - 1 / p) + 1 / p else 0 := by
  rw [tsum_eq_tsum_primes_add_tsum_primes_of_support_subset_prime_powers M_eq_f.HasSum.summable
    (fun n hn ↦ (by simp_all [vonMangoldt_ne_zero_iff])), M_eq_f.sum_primes, zero_add,
    tsum_primes_eq_tsum_ite (fun p ↦ ∑' (k : ℕ), M_eq_f (p ^ (k + 2))), ← tsum_neg]
  refine tsum_congr fun n ↦ ?_
  split_ifs with hn
  · rw [← HasSum_log_one_sub_one_div_prime hn|>.tsum_eq, HasSum_log_one_sub_one_div_prime hn|>.summable.tsum_eq_zero_add]
    simp only [ite_not, Nat.cast_pow, log_pow, Nat.cast_add, Nat.cast_ofNat, CharP.cast_eq_zero,
      zero_add, pow_one, one_mul, Nat.cast_one, one_div]
    trans -∑' (k : ℕ), (1 : ℝ) / ((k + 2) * n ^ (k + 2))
    · congr
      ext k
      have : ¬(Nat.Prime (n ^ (k + 2))) := by exact Nat.Prime.not_prime_pow (by grind)
      simp only [this, ↓reduceIte, one_div, mul_inv_rev]
      rw [vonMangoldt_apply_pow (by grind), vonMangoldt_apply_prime hn]
      have : log n ≠ 0 := by simp; grind [hn.two_le]
      field
    · rw [← tsum_neg]
      ring_nf
      congr
      ext
      ring_nf
  · ring


theorem M.eq : M = γ + ∑' p : ℕ, if p.Prime then log (1 - 1 / p) + 1 / p else 0 := by
  rw [← tsum_M_eq_f_eq_tsum, M_eq_f.HasSum.tsum_eq]
  ring

end Mertens

open Filter Topology

theorem solution :
    Tendsto (fun x : ℝ =>
      (∑ p ∈ Nat.primesLE ⌊x⌋₊, 1 / (p : ℝ)) - Real.log (Real.log x))
      atTop (nhds (Real.eulerMascheroniConstant +
        ∑' p : Nat.Primes, (Real.log (1 - 1 / (p : ℝ)) + 1 / (p : ℝ)))) := by
  have hfin (n : ℕ) : Nat.primesLE n = (Finset.Ioc 0 n).filter Nat.Prime := by
    rw [Nat.primesLE_eq_filter_Icc_one] <;> rfl
  have hc : Mertens.M = Real.eulerMascheroniConstant +
      ∑' p : Nat.Primes, (Real.log (1 - 1 / (p : ℝ)) + 1 / (p : ℝ)) := by
    rw [Mertens.M.eq, Mertens.γ.eq_eulerMascheroni]
    congr 1
    exact (Mertens.tsum_primes_eq_tsum_ite
      (fun n : ℕ => Real.log (1 - 1 / (n : ℝ)) + 1 / (n : ℝ))).symm
  have hzero : Tendsto Mertens.E₂p atTop (nhds 0) :=
    (Asymptotics.isLittleO_one_iff ℝ).mp Mertens.E₂p.bound'
  have h := hzero.add_const Mertens.M
  rw [zero_add, hc] at h
  convert h using 1
  funext x
  simp only [Mertens.E₂p, hfin, hc]
  ring

open _root_.Real Filter Asymptotics Topology

/-- The prime correction term `log (1 - 1/p) + 1/p`, extended by zero off the primes. -/
noncomputable def g (n : ℕ) : ℝ :=
  if n.Prime then Real.log (1 - 1 / (n : ℝ)) + 1 / (n : ℝ) else 0

theorem summable_two_div_sq : Summable (fun n : ℕ => 2 / (n : ℝ) ^ 2) := by
  have h : Summable (fun n : ℕ => 1 / (n : ℝ) ^ 2) :=
    (summable_one_div_nat_pow (p := 2)).mpr (by norm_num)
  refine (h.add h).congr (fun n => ?_)
  show 1 / (n : ℝ) ^ 2 + 1 / (n : ℝ) ^ 2 = 2 / (n : ℝ) ^ 2
  ring

theorem norm_g_le (n : ℕ) : ‖g n‖ ≤ 2 / (n : ℝ) ^ 2 := by
  have hg : g n = if n.Prime then Real.log (1 - 1 / (n : ℝ)) + 1 / (n : ℝ) else 0 := rfl
  rw [hg]
  by_cases hn : n.Prime
  · rw [if_pos hn]
    have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn.two_le
    have ht1 : 1 / (n : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hn2
    have h1m : 0 < 1 - 1 / (n : ℝ) := by linarith
    have hu : Real.log (1 - 1 / (n : ℝ)) ≤ -(1 / (n : ℝ)) := by
      have h := Real.log_le_sub_one_of_pos h1m
      linarith
    have hl : -(1 / (n : ℝ)) - 2 * (1 / (n : ℝ)) ^ 2 ≤ Real.log (1 - 1 / (n : ℝ)) := by
      have hq : Real.log (1 / (1 - 1 / (n : ℝ))) = -Real.log (1 - 1 / (n : ℝ)) := by
        rw [Real.log_div one_ne_zero h1m.ne', Real.log_one]
        ring
      have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1 / (1 - 1 / (n : ℝ)) by positivity)
      rw [hq] at h
      have hR : 1 / (1 - 1 / (n : ℝ)) - 1 = (1 / (n : ℝ)) / (1 - 1 / (n : ℝ)) := by
        rw [div_sub_one h1m.ne']
        congr 1
        ring
      rw [hR] at h
      have hle : (1 / (n : ℝ)) / (1 - 1 / (n : ℝ)) ≤ 1 / (n : ℝ) + 2 * (1 / (n : ℝ)) ^ 2 := by
        rw [div_le_iff₀ h1m]
        nlinarith
      linarith
    have hn0 : (n : ℝ) ≠ 0 := by positivity
    have h2 : 2 / (n : ℝ) ^ 2 = 2 * (1 / (n : ℝ)) ^ 2 := by
      field_simp
    have hkey : |Real.log (1 - 1 / (n : ℝ)) + 1 / (n : ℝ)| ≤ 2 / (n : ℝ) ^ 2 := by
      rw [abs_le, h2]
      constructor <;> linarith
    rw [Real.norm_eq_abs]
    exact hkey
  · rw [if_neg hn, norm_zero]
    positivity

theorem summable_g : Summable g :=
  summable_two_div_sq.of_norm_bounded (fun n => norm_g_le n)

theorem tsum_g : (∑' n : ℕ, g n) = Mertens.M - Mertens.γ := by
  have h := Mertens.M.eq
  simp only [g]
  linarith

theorem tendsto_sum_primesLE_g :
    Tendsto (fun x : ℝ => ∑ p ∈ Nat.primesLE ⌊x⌋₊, (Real.log (1 - 1 / (p : ℝ)) + 1 / (p : ℝ)))
      atTop (𝓝 (Mertens.M - Mertens.γ)) := by
  have hsum : Tendsto (fun N : ℕ => ∑ n ∈ Finset.range N, g n) atTop
      (𝓝 (Mertens.M - Mertens.γ)) := by
    rw [← tsum_g]
    exact summable_g.hasSum.tendsto_sum_nat
  have heq : ∀ M : ℕ, (∑ p ∈ Nat.primesLE M, (Real.log (1 - 1 / (p : ℝ)) + 1 / (p : ℝ)))
      = ∑ n ∈ Finset.range (M + 1), g n := by
    intro M
    rw [Nat.primesLE_eq_filter_range, Finset.sum_filter]
    exact Finset.sum_congr rfl (fun n _ => by simp only [g])
  have hcomp : Tendsto (fun x : ℝ => ⌊x⌋₊ + 1) atTop atTop :=
    tendsto_add_atTop_nat 1 |>.comp tendsto_nat_floor_atTop
  refine (hsum.comp hcomp).congr' ?_
  filter_upwards with x
  simp only [Function.comp_apply]
  exact (heq ⌊x⌋₊).symm

theorem tendsto_sum_log_one_sub_inv_prime :
    Tendsto (fun x : ℝ =>
        (∑ p ∈ Nat.primesLE ⌊x⌋₊, Real.log (1 - 1 / (p : ℝ))) + Real.log (Real.log x))
      atTop (𝓝 (- Real.eulerMascheroniConstant)) := by
  have hSp : (∑' p : Nat.Primes, (Real.log (1 - 1 / (p : ℝ)) + 1 / (p : ℝ)))
      = Mertens.M - Mertens.γ := by
    have hsplit := Mertens.tsum_primes_eq_tsum_ite
      (fun t : ℕ => Real.log (1 - 1 / (t : ℝ)) + 1 / (t : ℝ))
    have h2 := tsum_g
    simp only [g] at h2
    rw [h2] at hsplit
    simpa only using hsplit
  have hlim : -(Real.eulerMascheroniConstant +
      (∑' p : Nat.Primes, (Real.log (1 - 1 / (p : ℝ)) + 1 / (p : ℝ))))
      + (Mertens.M - Mertens.γ) = -Real.eulerMascheroniConstant := by
    rw [hSp]
    ring
  have h := solution.neg.add tendsto_sum_primesLE_g
  rw [hlim] at h
  refine h.congr' ?_
  filter_upwards with x
  rw [Finset.sum_add_distrib]
  ring

theorem tendsto_eulerProduct_primesLE_mul_log :
    Tendsto (fun x : ℝ => (∏ p ∈ Nat.primesLE ⌊x⌋₊, (1 - 1 / (p : ℝ))) * Real.log x)
      atTop (𝓝 (Real.exp (- Real.eulerMascheroniConstant))) := by
  have hexp : Tendsto (fun x : ℝ => Real.exp ((∑ p ∈ Nat.primesLE ⌊x⌋₊,
      Real.log (1 - 1 / (p : ℝ))) + Real.log (Real.log x)))
      atTop (𝓝 (Real.exp (- Real.eulerMascheroniConstant))) :=
    (Real.continuous_exp.tendsto _).comp tendsto_sum_log_one_sub_inv_prime
  refine hexp.congr' ?_
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
  have hlog : 0 < Real.log x := Real.log_pos hx
  have hpos : ∀ p ∈ Nat.primesLE ⌊x⌋₊, (0 : ℝ) < 1 - 1 / (p : ℝ) := by
    intro p hp
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by
      have := (Nat.mem_primesLE.mp hp).2
      exact_mod_cast this.two_le
    have hle : 1 / (p : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hp2
    linarith
  have hprod : (∏ p ∈ Nat.primesLE ⌊x⌋₊, (1 - 1 / (p : ℝ)))
      = Real.exp (∑ p ∈ Nat.primesLE ⌊x⌋₊, Real.log (1 - 1 / (p : ℝ))) := by
    rw [Real.exp_sum]
    refine Finset.prod_congr rfl (fun p hp => ?_)
    exact (Real.exp_log (hpos p hp)).symm
  symm
  calc (∏ p ∈ Nat.primesLE ⌊x⌋₊, (1 - 1 / (p : ℝ))) * Real.log x
      = Real.exp (∑ p ∈ Nat.primesLE ⌊x⌋₊, Real.log (1 - 1 / (p : ℝ))) * Real.log x := by
        rw [hprod]
    _ = Real.exp (∑ p ∈ Nat.primesLE ⌊x⌋₊, Real.log (1 - 1 / (p : ℝ))) *
        Real.exp (Real.log (Real.log x)) := by rw [Real.exp_log hlog]
    _ = Real.exp ((∑ p ∈ Nat.primesLE ⌊x⌋₊, Real.log (1 - 1 / (p : ℝ))) +
        Real.log (Real.log x)) := by rw [Real.exp_add]
end Port1527c

/-- LEAF. Identify the positive constant in Mertens third theorem.
If the strict ordinary Euler product times log of the cutoff has limit c,
then c equals exp of minus Euler constant. The existence of such a positive c
is proved above, so this hypothesis has a proved instance.
Rosser and Schoenfeld 1962 Theorem 7, as applied in BJS arXiv 2207.09452
p. 38 equation 119. DOI https://doi.org/10.1215/ijm/1255631807. -/
theorem mertens_constant_identification (c : ℝ)
    (hlim : Tendsto (fun x : ℝ =>
      (∏ p ∈ (range ⌈x⌉₊).filter Nat.Prime, (1 - 1 / (p : ℝ))) * log x) atTop (𝓝 c)) :
    c = exp (-eulerMascheroniConstant) := by
  have hfloor : Tendsto (fun x : ℝ => (∏ p ∈ Nat.primesLE ⌊x⌋₊, (1 - 1 / (p : ℝ))) * log x)
      atTop (𝓝 (exp (-eulerMascheroniConstant))) :=
    Port1527c.tendsto_eulerProduct_primesLE_mul_log
  have hEp : ∀ z : ℕ, LeanLab.ChenPrimeExceptional.Task101.eulerProduct z
      = ∏ p ∈ Nat.primesLE z, (1 - 1 / (p : ℝ)) := by
    intro z
    unfold LeanLab.ChenPrimeExceptional.Task101.eulerProduct
    rw [Nat.primesLE_eq_filter_Icc_one]
  have hshift : Tendsto (fun x : ℝ => x - 1) atTop atTop := by
    simpa only [sub_eq_add_neg, id_eq] using
      (tendsto_atTop_add_const_right atTop (-1 : ℝ) tendsto_id)
  have hratio0 : Tendsto (fun x : ℝ => x / (x - 1)) atTop (𝓝 1) := by
    have hh : Tendsto (fun x : ℝ => 1 + 1 / (x - 1)) atTop (𝓝 (1 + 0)) :=
      tendsto_const_nhds.add (hshift.const_div_atTop (1 : ℝ))
    rw [add_zero] at hh
    apply hh.congr'
    filter_upwards [eventually_ge_atTop (2 : ℝ)] with x hx
    have hn : x - 1 ≠ 0 := by linarith
    field_simp
    ring
  have heq : Asymptotics.IsEquivalent atTop (fun x : ℝ => x) (fun x => x - 1) :=
    Asymptotics.isEquivalent_of_tendsto_one hratio0
  have hlogeq := heq.log hshift
  have hlogne := (tendsto_log_atTop.comp hshift).eventually_ne_atTop 0
  have hratio : Tendsto (fun x : ℝ => log x / log (x - 1)) atTop (𝓝 1) :=
    (Asymptotics.isEquivalent_iff_tendsto_one hlogne).mp hlogeq
  have hfloor' : Tendsto (fun x : ℝ => (∏ p ∈ Nat.primesLE ⌊x - 1⌋₊, (1 - 1 / (p : ℝ))) * log x)
      atTop (𝓝 (exp (-eulerMascheroniConstant))) := by
    have h := (hfloor.comp hshift).mul hratio
    rw [mul_one] at h
    refine h.congr' ?_
    filter_upwards [eventually_ge_atTop (3 : ℝ)] with x hx
    have hn : log (x - 1) ≠ 0 := (log_pos (by linarith)).ne'
    dsimp only [Function.comp_apply]
    field_simp
  refine tendsto_nhds_unique hlim ?_
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hfloor hfloor' ?_ ?_
  · filter_upwards [eventually_ge_atTop (3 : ℝ)] with x hx
    have hlog : 0 ≤ log x := (log_pos (by linarith)).le
    rw [← hEp ⌊x⌋₊]
    exact mul_le_mul_of_nonneg_right (strict_euler_product_bounds x).1 hlog
  · filter_upwards [eventually_ge_atTop (3 : ℝ)] with x hx
    have hlog : 0 ≤ log x := (log_pos (by linarith)).le
    rw [← hEp ⌊x - 1⌋₊]
    exact mul_le_mul_of_nonneg_right (strict_euler_product_bounds x).2 hlog

/-- LEAF. Ordinary Mertens third theorem in limit form, with strict prime cutoff.
Rosser and Schoenfeld 1962 Theorem 7, cited and applied in BJS arXiv 2207.09452
p. 38 in the proof of Lemma 38, equation 119. DOI https://doi.org/10.1215/ijm/1255631807.
The exact constant exp of minus Euler constant remains the analytic input.
The twin constant truncation and the uniform prime divisor correction are proved above. -/
theorem mertens_euler_product :
    Tendsto (fun z : ℝ =>
      (∏ p ∈ (range ⌈z⌉₊).filter Nat.Prime, (1 - 1 / (p : ℝ))) * log z)
      atTop (𝓝 (exp (-eulerMascheroniConstant))) := by
  obtain ⟨c, hc, hlim⟩ := exists_positive_strict_euler_product_limit
  rw [mertens_constant_identification c hlim] at hlim
  exact hlim


/-- The integral from one eighth to one third of one divided by beta times four minus eight beta equals log 6 divided by four. This is the zero alpha limit of BJS p. 54 equation 173 and the kernel in sumSAq_upper. The closed interval has positive length and stays below one half, so both denominator factors are positive. There are no hypotheses. -/
theorem chen_upper_prime_integral :
    (∫ t in (1 / 8 : ℝ)..(1 / 3), 1 / (t * (4 - 8 * t))) = log 6 / 4 := by
  have hF : ∀ t ∈ Set.uIcc (1 / 8 : ℝ) (1 / 3),
      HasDerivAt (fun t : ℝ => (log t - log (1 - 2 * t)) / 4)
        (1 / (t * (4 - 8 * t))) t := by
    intro t ht
    rw [Set.uIcc_of_le (by norm_num)] at ht
    have ht0 : t ≠ 0 := by linarith [ht.1]
    have h10 : 1 - 2 * t ≠ 0 := by linarith [ht.2]
    have hh := ((hasDerivAt_log ht0).sub
      (((hasDerivAt_const t (1 : ℝ)).sub ((hasDerivAt_id t).const_mul 2)).log h10)).div_const 4
    simp only [Pi.sub_apply, id_eq, mul_one, zero_sub] at hh
    have hcoef : 1 / (t * (4 - 8 * t)) = (t⁻¹ - -2 / (1 - 2 * t)) / 4 := by
      rw [show (4 : ℝ) - 8 * t = 4 * (1 - 2 * t) by ring]
      field_simp
      ring_nf
      field_simp [show (1 : ℝ) - t * 2 ≠ 0 by simpa only [mul_comm] using h10]
      ring
    rw [← hcoef] at hh
    exact hh
  have hcont : ContinuousOn (fun t : ℝ => 1 / (t * (4 - 8 * t)))
      (Set.uIcc (1 / 8) (1 / 3)) := by
    rw [Set.uIcc_of_le (by norm_num)]
    apply continuousOn_const.div (continuousOn_id.mul
      (continuousOn_const.sub (continuousOn_const.mul continuousOn_id)))
    intro t ht
    change t * (4 - 8 * t) ≠ 0
    apply mul_ne_zero
    · linarith [ht.1]
    · linarith [ht.2]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF hcont.intervalIntegrable]
  have hlog : log (3 / 4 : ℝ) - log (1 / 8 : ℝ) = log 6 := by
    rw [← log_div (by norm_num) (by norm_num)]
    norm_num
  norm_num only [show (1 : ℝ) - 2 * (1 / 3) = 1 / 3 by norm_num,
    show (1 : ℝ) - 2 * (1 / 8) = 3 / 4 by norm_num]
  linarith

/-- If the ordinary Euler product through floor x times log x tends to c, then one divided by 1500 is at most c and c is at most one. This is a proved weak interval for the Mertens constant, using the lab elementary product bounds in place of the exact value needed in BJS p. 38 equation 119. exists_positive_euler_product_limit supplies a limit satisfying the hypothesis. The concrete value c equal to one satisfies the interval but differs from exp of minus Euler constant, so this route does not identify the required constant. -/
theorem euler_product_limit_bounds (c : ℝ)
    (hlim : Tendsto (fun x : ℝ => LeanLab.ChenPrimeExceptional.Task101.eulerProduct ⌊x⌋₊ * log x) atTop (𝓝 c)) :
    (1 / 1500 : ℝ) ≤ c ∧ c ≤ 1 := by
  have hevent : ∀ᶠ x : ℝ in atTop,
      LeanLab.ChenPrimeExceptional.Task101.eulerProduct ⌊x⌋₊ * log x ∈ Set.Icc (1 / 1500 : ℝ) 1 := by
    filter_upwards [eventually_ge_atTop (2 : ℝ)] with x hx
    have hs : (Icc 1 ⌊x⌋₊).filter Nat.Prime = Nat.primesLE ⌊x⌋₊ := by
      ext p
      simp only [mem_filter, mem_Icc, Nat.mem_primesLE]
      constructor
      · rintro ⟨⟨h1, h2⟩, hp⟩
        exact ⟨h2, hp⟩
      · rintro ⟨h2, hp⟩
        exact ⟨⟨hp.pos, h2⟩, hp⟩
    have hLp : 0 < log x := log_pos (by linarith)
    have hl := LeanLab.AlmostPrimes.Decomp1528b.mertens_prod_lower hx
    have hu := LeanLab.AlmostPrimes.Decomp1528b.mertens_prod_upper hx
    rw [le_div_iff₀ hLp] at hu
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < 1500 * log x)] at hl
    unfold LeanLab.ChenPrimeExceptional.Task101.eulerProduct
    rw [hs]
    exact ⟨by nlinarith, hu⟩
  exact isClosed_Icc.mem_of_tendsto hlim hevent

/-- LEAF. Mertens' product for the twin density: for `0 < θ ≤ 1`, as `N → ∞`,
`∏_{2<p<N^θ, p∤N} (1 − 1/(p−1)) · log N^θ / U_N → 1`; from Mertens' third theorem
`∏_{p<z}(1−1/p) ~ e^{-γ}/log z`, `(p−2)/(p−1) = (1−1/p)(1−1/(p−1)²)`, and at most `1/θ` primes
`p ∣ N` with `p ≥ N^θ`. Halberstam-Richert ch. 2 and ch. 11 p. 339; Iwaniec-Kowalski Section 2.2.
Unit U-1527. -/
theorem mertens_twin (θ : ℝ) (h0 : 0 < θ) (h1 : θ ≤ 1) :
    Tendsto (fun N : ℕ =>
      (∏ p ∈ (range N).filter (fun p : ℕ => p.Prime ∧ 2 < p ∧ (p : ℝ) < (N : ℝ) ^ θ ∧ ¬ p ∣ N),
        (1 - 1 / ((p : ℝ) - 1))) * log ((N : ℝ) ^ θ) / U N) atTop (𝓝 1) := by
  exact mertens_twin_of_euler_product θ h0 h1 mertens_euler_product

/-! ### The three sieve estimates, from the linear sieve and the level of distribution -/

private theorem p_pi_upper_real (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ x : ℝ in atTop, (Nat.primeCounting ⌊x⌋₊ : ℝ) ≤ (1 + ε) * x / log x := by
  obtain ⟨N0, hN0⟩ := LeanLab.AlmostPrimeSums.S146PiBounds.pi_upper_nat
  have hnat : ∀ᶠ n : ℕ in atTop,
      (Nat.primeCounting n : ℝ) ≤ (1 + ε / 2) * n / log n := by
    filter_upwards [eventually_ge_atTop (max (max N0 2) ⌈exp (4 / ε)⌉₊)] with n hn
    have hnN : N0 ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn
    have hn2 : 2 ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn
    have hne : ⌈exp (4 / ε)⌉₊ ≤ n := le_trans (le_max_right _ _) hn
    have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn2
    have hn0 : (0 : ℝ) < n := by linarith
    have hl2 : 0 < log (n : ℝ) := log_pos (by linarith)
    have hle : exp (4 / ε) ≤ (n : ℝ) := le_trans (Nat.le_ceil _) (by exact_mod_cast hne)
    have hlog : 4 / ε ≤ log (n : ℝ) := by
      have := Real.log_le_log (Real.exp_pos _) hle
      rwa [Real.log_exp] at this
    have h4 : (4 : ℝ) ≤ ε * log (n : ℝ) := by
      rw [mul_comm]
      exact (div_le_iff₀ hε).mp hlog
    have hpi := hN0 n hnN
    have hmul : 2 * (n : ℝ) / log (n : ℝ) ^ 2 ≤ (ε / 2) * ((n : ℝ) / log (n : ℝ)) := by
      have e1 : 2 * (n : ℝ) / log (n : ℝ) ^ 2 = (2 / log (n : ℝ)) * ((n : ℝ) / log (n : ℝ)) := by
        field_simp
      rw [e1]
      apply mul_le_mul_of_nonneg_right _ (by positivity : 0 ≤ (n : ℝ) / log (n : ℝ))
      rw [div_le_iff₀ hl2]
      linarith
    have hsplit : (1 + ε / 2) * (n : ℝ) / log (n : ℝ) =
        (n : ℝ) / log (n : ℝ) + (ε / 2) * ((n : ℝ) / log (n : ℝ)) := by ring
    linarith
  have hfloor := (tendsto_nat_floor_atTop :
    Tendsto (fun x : ℝ => ⌊x⌋₊) atTop atTop).eventually hnat
  have hlog := tendsto_log_atTop.eventually_ge_atTop (2 * (1 + ε) * log 2 / ε)
  filter_upwards [hfloor, hlog, eventually_ge_atTop (4 : ℝ)] with x hπ hthreshold hx4
  have hx : 0 < x := by linarith
  have hxlog : 0 < log x := log_pos (by linarith)
  have hfl : x / 2 ≤ (⌊x⌋₊ : ℝ) := by
    have hh := Nat.lt_floor_add_one x
    linarith
  have hflpos : 0 < (⌊x⌋₊ : ℝ) := (div_pos hx (by norm_num)).trans_le hfl
  have hlogfl : 0 < log (⌊x⌋₊ : ℝ) := log_pos (by linarith)
  have hden : 0 < log x - log 2 := sub_pos.mpr (log_lt_log (by norm_num) (by linarith))
  have hloglo : log x - log 2 ≤ log (⌊x⌋₊ : ℝ) := by
    have hh := log_le_log (div_pos hx (by norm_num)) hfl
    rwa [log_div hx.ne' (by norm_num)] at hh
  have hcoef : (1 + ε / 2) / (log x - log 2) ≤ (1 + ε) / log x := by
    rw [div_le_div_iff₀ hden hxlog]
    have hh := (div_le_iff₀ hε).mp hthreshold
    nlinarith
  calc
    (Nat.primeCounting ⌊x⌋₊ : ℝ) ≤ (1 + ε / 2) * (⌊x⌋₊ : ℝ) / log (⌊x⌋₊ : ℝ) := hπ
    _ ≤ (1 + ε / 2) * x / log (⌊x⌋₊ : ℝ) := by
      apply div_le_div_of_nonneg_right _ hlogfl.le
      exact mul_le_mul_of_nonneg_left (Nat.floor_le hx.le) (by positivity)
    _ ≤ (1 + ε / 2) * x / (log x - log 2) := by
      exact div_le_div_of_nonneg_left (by positivity) hden hloglo
    _ = x * ((1 + ε / 2) / (log x - log 2)) := by ring
    _ ≤ x * ((1 + ε) / log x) := mul_le_mul_of_nonneg_left hcoef hx.le
    _ = (1 + ε) * x / log x := by ring

private theorem eventually_bounds_of_tendsto {θ : ℝ} (h0 : 0 < θ) {f : ℕ → ℝ}
    (hf : Tendsto (fun N : ℕ => f N * log ((N : ℝ) ^ θ) / U N) atTop (𝓝 1))
    (ε : ℝ) (hε : 0 < ε) : ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      (1 - ε) * U N / (θ * log N) ≤ f N ∧ f N ≤ (1 + ε) * U N / (θ * log N) := by
  obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp hf ε hε
  refine ⟨max N₁ 2, fun N hN => ?_⟩
  have h := hN₁ N (le_trans (le_max_left _ _) hN)
  rw [Real.dist_eq, abs_lt] at h
  have hN2 : 2 ≤ N := le_trans (le_max_right _ _) hN
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hlog : 0 < log (N : ℝ) := log_pos (by exact_mod_cast (show 1 < N by omega))
  have hu : 0 < U N := lt_of_lt_of_le (by norm_num) (U_ge N)
  rw [Real.log_rpow hNpos] at h
  have hL : 0 < θ * log N := mul_pos h0 hlog
  constructor
  · rw [div_le_iff₀ hL]
    have h' : 1 - ε < f N * (θ * log N) / U N := by linarith [h.1]
    have := (lt_div_iff₀ hu).mp h'
    linarith
  · rw [le_div_iff₀ hL]
    have h' : f N * (θ * log N) / U N < 1 + ε := by linarith [h.2]
    have := (div_lt_iff₀ hu).mp h'
    linarith

/-- `V_θ(N)` is eventually within a factor `1 ± ε` of `U_N / (θ log N)`; from the PROVED
`Decomp1527c.mertens_twin`. -/
private theorem twinV_bounds (θ : ℝ) (h0 : 0 < θ) (h1 : θ ≤ 1) (ε : ℝ) (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      (1 - ε) * U N / (θ * log N) ≤
        ∏ p ∈ (range N).filter (fun p : ℕ => p.Prime ∧ 2 < p ∧ (p : ℝ) < (N : ℝ) ^ θ ∧ ¬ p ∣ N),
          (1 - 1 / ((p : ℝ) - 1)) ∧
      ∏ p ∈ (range N).filter (fun p : ℕ => p.Prime ∧ 2 < p ∧ (p : ℝ) < (N : ℝ) ^ θ ∧ ¬ p ∣ N),
          (1 - 1 / ((p : ℝ) - 1)) ≤ (1 + ε) * U N / (θ * log N) :=
  eventually_bounds_of_tendsto h0 (mertens_twin θ h0 h1) ε hε

/-- `F(3/2) = 4 e^γ / 3`, from the closed form of `Decomp1527a.Fsieve` on `s ≤ 3`. -/
private theorem Fsieve_three_halves :
    Decomp1527a.Fsieve (3 / 2) = 4 * exp eulerMascheroniConstant / 3 := by
  unfold Decomp1527a.Fsieve
  rw [if_pos (show (3 / 2 : ℝ) ≤ 3 by norm_num)]
  ring

private theorem one_le_exp_gamma : 1 ≤ exp eulerMascheroniConstant :=
  Real.one_le_exp (by linarith [Real.one_half_lt_eulerMascheroniConstant])

/-! ### Private helpers for the sieve leaves (this chat) -/

/-- `exp (-c (log x)^(1/10)) → 0` at infinity. -/
private theorem s1_exp_neg_log_rpow_tendsto_zero (c : ℝ) (hc : 0 < c) :
    Tendsto (fun x : ℝ => exp (-c * log x ^ ((1 : ℝ) / 10))) atTop (𝓝 0) := by
  have h1 : Tendsto (fun x : ℝ => log x ^ ((1 : ℝ) / 10)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 10)).comp tendsto_log_atTop
  have h2 : Tendsto (fun x : ℝ => c * log x ^ ((1 : ℝ) / 10)) atTop atTop :=
    h1.const_mul_atTop hc
  refine (Real.tendsto_exp_neg_atTop_nhds_zero.comp h2).congr (fun x => ?_)
  simp only [Function.comp_apply, neg_mul]

/-- The medium prime number theorem `ψ ~ x` gives `ψ x ≥ (1 - δ) x` eventually. -/
private theorem s1_psi_eventually_ge (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ x : ℝ in atTop, (1 - δ) * x ≤ Chebyshev.psi x := by
  obtain ⟨c, hc, hO⟩ := MediumPNT
  rw [Asymptotics.isBigO_iff] at hO
  obtain ⟨C, hC⟩ := hO
  have hD : (0 : ℝ) < δ / (|C| + 1) := by positivity
  have hev : ∀ᶠ x : ℝ in atTop, exp (-c * log x ^ ((1 : ℝ) / 10)) ≤ δ / (|C| + 1) :=
    (s1_exp_neg_log_rpow_tendsto_zero c hc).eventually (eventually_le_nhds hD)
  filter_upwards [hC, hev, eventually_ge_atTop (2 : ℝ)] with x hx hxe hx2
  simp only [Pi.sub_apply, id_eq] at hx
  have hx0 : (0 : ℝ) ≤ x := by linarith
  have hgn : ‖x * exp (-c * log x ^ ((1 : ℝ) / 10))‖ =
      x * exp (-c * log x ^ ((1 : ℝ) / 10)) := by
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  rw [hgn, Real.norm_eq_abs] at hx
  have hCe : (|C| + 1) * exp (-c * log x ^ ((1 : ℝ) / 10)) ≤ δ := by
    have hm := mul_le_mul_of_nonneg_left hxe (by positivity : (0 : ℝ) ≤ |C| + 1)
    have hne : (|C| + 1) ≠ 0 := by positivity
    rwa [mul_div_cancel₀ _ hne] at hm
  have hCnn : C ≤ |C| + 1 := by linarith [le_abs_self C]
  have hbx : C * (x * exp (-c * log x ^ ((1 : ℝ) / 10))) ≤ δ * x := by
    have h1 : C * (x * exp (-c * log x ^ ((1 : ℝ) / 10))) ≤
        (|C| + 1) * (x * exp (-c * log x ^ ((1 : ℝ) / 10))) :=
      mul_le_mul_of_nonneg_right hCnn (by positivity)
    have h2 : (|C| + 1) * (x * exp (-c * log x ^ ((1 : ℝ) / 10))) =
        ((|C| + 1) * exp (-c * log x ^ ((1 : ℝ) / 10))) * x := by ring
    rw [h2] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right hCe hx0)
  have hlow : -(C * (x * exp (-c * log x ^ ((1 : ℝ) / 10)))) ≤
      Chebyshev.psi x - x := (abs_le.mp hx).1
  linarith

/-- `θ x ≥ (1 - δ) x` eventually, since `ψ - θ ≤ 2 √x log x`. -/
private theorem s1_theta_eventually_ge (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ x : ℝ in atTop, (1 - δ) * x ≤ Chebyshev.theta x := by
  obtain ⟨K, hK, hlog⟩ := LeanLab.PNTPort.BV.log_rpow_le_rpow (1 : ℝ) (1 / 4) (by norm_num)
  have hψ := s1_psi_eventually_ge (δ / 2) (by linarith)
  have hbig : ∀ᶠ x : ℝ in atTop, 2 * √x * log x ≤ δ / 2 * x := by
    filter_upwards [eventually_ge_atTop ((4 * K / δ) ^ (4 : ℝ)), eventually_ge_atTop (2 : ℝ)]
      with x hx hx2
    have hx0 : (0 : ℝ) < x := by linarith
    have hl : log x ≤ K * x ^ ((1 : ℝ) / 4) := by
      have := hlog x hx2
      simpa using this
    have h4K : (0 : ℝ) < 4 * K / δ := by positivity
    have hxq : 4 * K / δ ≤ x ^ ((1 : ℝ) / 4) := by
      have hroot : ((4 * K / δ) ^ (4 : ℝ)) ^ ((1 : ℝ) / 4) = 4 * K / δ := by
        rw [← Real.rpow_mul h4K.le, show (4 : ℝ) * (1 / 4) = 1 by norm_num, Real.rpow_one]
      rw [← hroot]
      exact Real.rpow_le_rpow (by positivity) hx (by norm_num)
    have hd : 2 * K ≤ δ / 2 * x ^ ((1 : ℝ) / 4) := by
      have hm := mul_le_mul_of_nonneg_left hxq (by positivity : (0 : ℝ) ≤ δ / 2)
      have he : δ / 2 * (4 * K / δ) = 2 * K := by
        field_simp
        norm_num
      rwa [he] at hm
    have hsx : √x = x ^ ((1 : ℝ) / 2) := Real.sqrt_eq_rpow x
    have hswap : x ^ ((1 : ℝ) / 2) * x ^ ((1 : ℝ) / 4) =
        x ^ ((1 : ℝ) / 4) * x ^ ((1 : ℝ) / 2) := by ring
    have h34 : x ^ ((1 : ℝ) / 4) * x ^ ((1 : ℝ) / 2) = x ^ ((3 : ℝ) / 4) := by
      rw [← Real.rpow_add hx0]; norm_num
    have h1 : 2 * √x * log x ≤ (2 * K) * (x ^ ((1 : ℝ) / 4) * x ^ ((1 : ℝ) / 2)) := by
      rw [hsx]
      calc 2 * x ^ ((1 : ℝ) / 2) * log x
          ≤ 2 * x ^ ((1 : ℝ) / 2) * (K * x ^ ((1 : ℝ) / 4)) :=
            mul_le_mul_of_nonneg_left hl (by positivity)
        _ = (2 * K) * (x ^ ((1 : ℝ) / 2) * x ^ ((1 : ℝ) / 4)) := by ring
        _ = (2 * K) * (x ^ ((1 : ℝ) / 4) * x ^ ((1 : ℝ) / 2)) := by rw [hswap]
    have hx14 : (1 : ℝ) ≤ x ^ ((1 : ℝ) / 4) := Real.one_le_rpow (by linarith) (by norm_num)
    have h2 : (2 * K) * x ^ ((1 : ℝ) / 4) ≤
        (δ / 2 * x ^ ((1 : ℝ) / 4)) * x ^ ((1 : ℝ) / 4) := by
      exact mul_le_mul_of_nonneg_right hd (le_of_lt (Real.rpow_pos_of_pos hx0 _))
    have hx1 : x ^ ((1 : ℝ) / 4) * x ^ ((3 : ℝ) / 4) = x := by
      rw [← Real.rpow_add hx0, show (1 : ℝ) / 4 + 3 / 4 = 1 by norm_num, Real.rpow_one]
    have h3 : (2 * K) * (x ^ ((1 : ℝ) / 4) * x ^ ((1 : ℝ) / 2)) ≤ δ / 2 * x := by
      have hmul : (2 * K) * (x ^ ((1 : ℝ) / 4) * x ^ ((1 : ℝ) / 2)) =
          ((2 * K) * x ^ ((1 : ℝ) / 4)) * x ^ ((1 : ℝ) / 2) := by ring
      rw [hmul]
      calc ((2 * K) * x ^ ((1 : ℝ) / 4)) * x ^ ((1 : ℝ) / 2)
          ≤ ((δ / 2 * x ^ ((1 : ℝ) / 4)) * x ^ ((1 : ℝ) / 4)) * x ^ ((1 : ℝ) / 2) :=
            mul_le_mul_of_nonneg_right h2 (by positivity)
        _ = δ / 2 * (x ^ ((1 : ℝ) / 4) * (x ^ ((1 : ℝ) / 4) * x ^ ((1 : ℝ) / 2))) := by ring
        _ = δ / 2 * (x ^ ((1 : ℝ) / 4) * x ^ ((3 : ℝ) / 4)) := by rw [h34]
        _ = δ / 2 * x := by rw [hx1]
    exact h1.trans h3
  filter_upwards [hψ, hbig, eventually_ge_atTop (1 : ℝ)] with x h1 h2 hx1
  have hstr := Chebyshev.psi_sub_theta_le hx1
  linarith

/-- `π N ≥ (1 - ε) N / log N` eventually, from the medium prime number theorem. -/
private theorem s1_pi_lower (ε : ℝ) (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      (1 - ε) * (N : ℝ) / log N ≤ (Nat.primeCounting N : ℝ) := by
  obtain ⟨X, hX⟩ := eventually_atTop.mp (s1_theta_eventually_ge (ε / 2) (by linarith))
  have hlog : Tendsto (fun x : ℝ => log x) atTop atTop := tendsto_log_atTop
  obtain ⟨Y, hY⟩ := eventually_atTop.mp (hlog.eventually_ge_atTop (max 1 (Real.log 4)))
  refine ⟨max (max ⌈X⌉₊ ⌈Y⌉₊) 4, fun N hN => ?_⟩
  have hAX : ⌈X⌉₊ ≤ N := (le_trans (le_max_left _ _) (le_max_left _ _)).trans hN
  have hAY : ⌈Y⌉₊ ≤ N := (le_trans (le_max_right _ _) (le_max_left _ _)).trans hN
  have hA4 : 4 ≤ N := (le_max_right _ _).trans hN
  have hNX : X ≤ (N : ℝ) := by
    have h1 := Nat.ceil_le.mp hAX
    have h2 : (⌈X⌉₊ : ℝ) ≤ (N : ℝ) := by exact_mod_cast hAX
    linarith
  have hNY : max 1 (Real.log 4) ≤ log (N : ℝ) := hY (N : ℝ) (Nat.ceil_le.mp hAY)
  have hlogN : 0 < log (N : ℝ) := by
    have := le_max_left (1 : ℝ) (Real.log 4)
    linarith
  have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast (by omega : 2 ≤ N)
  have hθ := hX (N : ℝ) hNX
  have hpi := Chebyshev.primeCounting_eq_theta_div_log_add_integral hN2
  simp only [Nat.floor_natCast] at hpi
  have hint : 0 ≤ ∫ t in (2 : ℝ)..(N : ℝ), Chebyshev.theta t / (t * log t ^ 2) := by
    apply intervalIntegral.integral_nonneg hN2
    intro t ht
    exact div_nonneg (Chebyshev.theta_nonneg t)
      (mul_nonneg (by linarith [ht.1]) (sq_nonneg _))
  have hdiv : (1 - ε / 2) * (N : ℝ) / log N ≤ Chebyshev.theta (N : ℝ) / log N :=
    div_le_div_of_nonneg_right hθ hlogN.le
  rw [hpi]
  have hfin : (1 - ε) * (N : ℝ) / log N ≤ (1 - ε / 2) * (N : ℝ) / log N := by
    apply div_le_div_of_nonneg_right _ hlogN.le
    have hN0 : (0 : ℝ) ≤ N := by positivity
    nlinarith
  linarith
private theorem s2_sieve_instance (N : ℕ) (hN : Even N) (P : ℕ)
    (hP : P = ∏ p ∈ (range N).filter (fun p : ℕ => p.Prime ∧ 2 < p ∧
      (p : ℝ) < (N : ℝ) ^ ((1 : ℝ) / 8) ∧ ¬ p ∣ N), p) :
    ∃ s : BoundingSieve, s.prodPrimes = P ∧
      s.totalMass = (Nat.primeCounting N : ℝ) ∧
      (∀ p ∈ s.prodPrimes.primeFactors, s.nu p = 1 / ((p : ℝ) - 1)) ∧
      s.siftedSum = (SA N ((N : ℝ) ^ ((1 : ℝ) / 8)) : ℝ) ∧
      ∀ d ∈ s.prodPrimes.divisors, s.rem d =
        (#((range N).filter (fun p => p.Prime ∧ ¬ p ∣ N ∧ d ∣ N - p)) : ℝ)
          - (Nat.primeCounting N : ℝ) / (d.totient : ℝ) := by
  classical
  have hpf : P.primeFactors = (range N).filter (fun p : ℕ => p.Prime ∧ 2 < p ∧
      (p : ℝ) < (N : ℝ) ^ ((1 : ℝ) / 8) ∧ ¬ p ∣ N) := by
    rw [hP]
    exact Nat.primeFactors_prod (fun p hp => (mem_filter.mp hp).2.1)
  have hsq : Squarefree P := by
    rw [hP]
    apply Finset.squarefree_prod_of_pairwise_isCoprime
    · intro p hp q hq hpq
      exact Nat.coprime_iff_isRelPrime.mp
        ((Nat.coprime_primes (mem_filter.mp hp).2.1 (mem_filter.mp hq).2.1).mpr hpq)
    · intro p hp; exact (mem_filter.mp hp).2.1.squarefree
  let nu : ArithmeticFunction ℝ := ⟨fun d => 1 / (d.totient : ℝ), by simp⟩
  have hnu : ∀ d, nu d = 1 / (d.totient : ℝ) := fun d => rfl
  have hnu_mult : nu.IsMultiplicative := by
    refine ⟨by rw [hnu]; simp, fun {m n} hmn => ?_⟩
    rw [hnu, hnu, hnu, Nat.totient_mul hmn]; push_cast; rw [one_div_mul_one_div]
  have hmemP : ∀ p, p.Prime → p ∣ P → 2 < p := by
    intro p hp hd
    have : p ∈ (P).primeFactors :=
      Nat.mem_primeFactors.mpr ⟨hp, hd, hsq.ne_zero⟩
    rw [hpf] at this
    exact (mem_filter.mp this).2.2.1
  set Q := (range N).filter (fun p => p.Prime ∧ ¬ p ∣ N) with hQ
  have hinj : Set.InjOn (fun p => N - p) (Q : Set ℕ) := by
    intro p hp q hq h
    have h1 := mem_range.mp (mem_filter.mp hp).1
    have h2 := mem_range.mp (mem_filter.mp hq).1
    simp only at h; omega
  refine ⟨BoundingSieve.mk (Q.image (fun p => N - p)) (P) hsq
      (fun _ => 1) (fun _ => zero_le_one) (Nat.primeCounting N : ℝ) nu hnu_mult ?_ ?_, rfl, rfl, ?_, ?_, ?_⟩
  · intro p hp _
    rw [hnu]; have := Nat.totient_pos.mpr hp.pos; positivity
  · intro p hp hd
    have h2 := hmemP p hp hd
    rw [hnu, Nat.totient_prime hp]
    have : (2 : ℝ) ≤ ((p - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ p - 1)
    rw [div_lt_one (by linarith)]; linarith
  · intro p hp
    have hp' := Nat.prime_of_mem_primeFactors hp
    show nu p = _
    rw [hnu, Nat.totient_prime hp', Nat.cast_sub hp'.one_le, Nat.cast_one]
  · show (∑ d ∈ Q.image (fun p => N - p),
        if Nat.Coprime (P) d then (1 : ℝ) else 0) = _
    rw [sum_image hinj, sum_boole, SA, idxA, hQ, filter_filter]
    congr 2
    apply filter_congr
    intro p hp
    have hpN := mem_range.mp hp
    have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
    have hzN : (N : ℝ) ^ ((1 : ℝ) / 8) ≤ N := by
      calc (N : ℝ) ^ ((1 : ℝ) / 8) ≤ (N : ℝ) ^ (1 : ℝ) :=
            rpow_le_rpow_of_exponent_le hN1 (by norm_num)
        _ = N := rpow_one _
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      refine ⟨h1, h2, fun r hr hrz hrN hdvd => ?_⟩
      have hrT : r ∈ (range N).filter (fun p : ℕ => p.Prime ∧ 2 < p ∧
          (p : ℝ) < (N : ℝ) ^ ((1 : ℝ) / 8) ∧ ¬ p ∣ N) := by
        refine mem_filter.mpr ⟨mem_range.mpr ?_, hr, ?_, hrz, hrN⟩
        · have : (r : ℝ) < N := lt_of_lt_of_le hrz hzN
          exact_mod_cast this
        · have h2r := hr.two_le
          rcases Nat.lt_or_ge 2 r with h | h
          · exact h
          · exfalso; have : r = 2 := by omega
            subst this; exact hrN (even_iff_two_dvd.mp hN)
      rw [hP] at h3
      have := Nat.coprime_prod_left_iff.mp h3 r hrT
      exact (Nat.Prime.coprime_iff_not_dvd hr).mp this hdvd
    · rintro ⟨h1, h2, h3⟩
      refine ⟨⟨h1, h2⟩, ?_⟩
      rw [hP]
      apply Nat.coprime_prod_left_iff.mpr
      intro r hr
      obtain ⟨-, hr1, -, hr3, hr4⟩ := mem_filter.mp hr
      exact (Nat.Prime.coprime_iff_not_dvd hr1).mpr (h3 r hr1 hr3 hr4)
  · intro d _
    show (∑ n ∈ Q.image (fun p => N - p), if d ∣ n then (1 : ℝ) else 0) -
        nu d * (Nat.primeCounting N : ℝ) = _
    rw [sum_image hinj, sum_boole, hQ, filter_filter, hnu]
    simp only [and_assoc]
    ring
/-- Helper, AI wrote it in S146: a local Mertens factor at a prime is at least one. -/
private lemma s146_fac_ge_one {p : ℝ} (hp : 2 ≤ p) : 1 ≤ (1 - 1 / p)⁻¹ := by
  have h1 : 0 < 1 - 1 / p := by
    have : 1 / p ≤ 1 / 2 := by gcongr
    linarith
  have h2 : 1 - 1 / p ≤ 1 := by
    have : 0 ≤ 1 / p := by positivity
    linarith
  exact one_le_inv₀ h1 |>.mpr h2

/-- Helper, AI wrote it in S146: `(1 - 1/q)⁻¹ ≤ exp(2/log w)` for `2 ≤ w ≤ q`. -/
private lemma s146_fac_le_exp {q w : ℝ} (hw : 2 ≤ w) (hq : w ≤ q) : (1 - 1 / q)⁻¹ ≤ exp (2 / log w) := by
  have hq2 : 2 ≤ q := le_trans hw hq
  have hqp : 0 < q - 1 := by linarith
  have heq : (1 - 1 / q)⁻¹ = 1 + 1 / (q - 1) := by
    field_simp
    ring
  rw [heq]
  have hx := add_one_le_exp (1 / (q - 1))
  refine le_trans (by rw [add_comm]; exact hx) (exp_le_exp.mpr ?_)
  have hlw : 0 < log w := log_pos (by linarith)
  have hlw2 : log w ≤ w - 1 := by
    have := log_le_sub_one_of_pos (show 0 < w by linarith); linarith
  rw [div_le_div_iff₀ hqp hlw]
  nlinarith

/-- Helper, AI wrote it in S146: `exp t ≤ 1 + exp c * t` for `0 ≤ t ≤ c`. -/
private lemma s146_exp_le_one_add {t c : ℝ} (ht : 0 ≤ t) (htc : t ≤ c) : exp t ≤ 1 + exp c * t := by
  have h1 := add_one_le_exp (-t)
  have h2 : exp (-t) * exp t = 1 := by rw [← exp_add]; simp
  have h3 : exp t ≤ exp c := exp_le_exp.mpr htc
  have h4 : 0 < exp t := exp_pos t
  nlinarith

/-- LEAF: Mertens' third theorem in block form, Iwaniec Kowalski equation 6.34 with
`g(p) = 1/p`, Mertens 1874, restricted to any finite set of primes in `[w, w')`; the local
factors are at least `1`, so it follows from the full block, compare the PROVED
`LeanLab.AlmostPrimes.Decomp1528b.mertens3_block` up to endpoint conventions and the bound
`exp(c/log w) ≤ 1 + K/log w`. Class MEDIUM. -/
private theorem s3_mertens_block_subset :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (S : Finset ℕ) (w w' : ℝ), 2 ≤ w → w < w' →
      (∀ p ∈ S, p.Prime ∧ w ≤ (p : ℝ) ∧ (p : ℝ) < w') →
      ∏ p ∈ S, (1 - 1 / (p : ℝ))⁻¹ ≤ log w' / log w * (1 + K / log w) := by
  have hL2 : 0 < log 2 := log_pos (by norm_num)
  refine ⟨exp (7 / log 2) * 7, by positivity, fun S w w' hw hww' hS => ?_⟩
  have hw0 : 0 < w := by linarith
  have hlw : 0 < log w := log_pos (by linarith)
  have hlw' : 0 < log w' := log_pos (by linarith)
  set T := (Ioc ⌊w⌋₊ ⌊w'⌋₊).filter Nat.Prime with hT
  set q : ℕ := ⌈w⌉₊ with hq
  have hwq : w ≤ (q : ℝ) := Nat.le_ceil w
  have hq2 : (2 : ℝ) ≤ q := le_trans hw hwq
  -- S ⊆ insert q T
  have hsub : S ⊆ insert q T := by
    intro p hp
    obtain ⟨hpp, hwp, hpw'⟩ := hS p hp
    rcases eq_or_ne p q with h | h
    · rw [h]; exact mem_insert_self _ _
    · apply mem_insert_of_mem
      refine mem_filter.mpr ⟨mem_Ioc.mpr ⟨?_, ?_⟩, hpp⟩
      · have hqp : q ≤ p := Nat.ceil_le.mpr hwp
        have hqp' : q < p := lt_of_le_of_ne hqp (Ne.symm h)
        have : ⌊w⌋₊ ≤ q := Nat.floor_le_ceil w
        omega
      · exact Nat.le_floor hpw'.le
  have hge : ∀ p ∈ insert q T, 1 ≤ (1 - 1 / (p : ℝ))⁻¹ := by
    intro p hp
    rcases mem_insert.mp hp with h | h
    · rw [h]; exact s146_fac_ge_one hq2
    · exact s146_fac_ge_one (by exact_mod_cast (mem_filter.mp h).2.two_le)
  have h1 : ∏ p ∈ S, (1 - 1 / (p : ℝ))⁻¹ ≤ ∏ p ∈ insert q T, (1 - 1 / (p : ℝ))⁻¹ :=
    prod_le_prod_of_subset_of_one_le₀ hsub
      (fun p hp => le_trans zero_le_one (hge p (hsub hp))) (fun p hp _ => hge p hp)
  have hTnn : 0 ≤ ∏ p ∈ T, (1 - 1 / (p : ℝ))⁻¹ :=
    prod_nonneg fun p hp => le_trans zero_le_one (hge p (mem_insert_of_mem hp))
  have h2 : ∏ p ∈ insert q T, (1 - 1 / (p : ℝ))⁻¹ ≤
      (1 - 1 / (q : ℝ))⁻¹ * ∏ p ∈ T, (1 - 1 / (p : ℝ))⁻¹ := by
    by_cases hqT : q ∈ T
    · rw [insert_eq_of_mem hqT]
      exact le_mul_of_one_le_left hTnn (s146_fac_ge_one hq2)
    · rw [prod_insert hqT]
  -- Mertens block
  have hM := LeanLab.AlmostPrimes.Decomp1528b.mertens3_block hw hww'.le
  set A := ∏ p ∈ T, (1 - (1 : ℝ) / p) with hA
  have hApos : 0 < A := prod_pos fun p hp => by
    have : (2 : ℝ) ≤ p := by exact_mod_cast (mem_filter.mp hp).2.two_le
    have : 1 / (p : ℝ) ≤ 1 / 2 := by gcongr
    linarith
  have hfl : (w / 2) ≤ (⌊w⌋₊ : ℝ) := by
    have h := Nat.lt_floor_add_one w
    have : (1 : ℝ) ≤ ⌊w⌋₊ := by exact_mod_cast Nat.le_floor (by norm_num; linarith)
    linarith
  have hE : 4 / log w + 1 / (2 * (⌊w⌋₊ : ℝ)) ≤ 5 / log w := by
    have hlw2 : log w ≤ w - 1 := by
      have := log_le_sub_one_of_pos hw0; linarith
    have : 1 / (2 * (⌊w⌋₊ : ℝ)) ≤ 1 / log w := by
      apply one_div_le_one_div_of_le hlw; linarith
    have e : 5 / log w = 4 / log w + 1 / log w := by ring
    linarith
  have hlogA : -(log (log w') - log (log w)) - 5 / log w ≤ log A := by
    have := (abs_le.mp hM).1; linarith
  have hTinv : ∏ p ∈ T, (1 - 1 / (p : ℝ))⁻¹ = A⁻¹ := by
    rw [hA, prod_inv_distrib]
  have h3 : A⁻¹ ≤ log w' / log w * exp (5 / log w) := by
    rw [← exp_log hApos, ← exp_neg]
    calc exp (-log A) ≤ exp (log (log w') - log (log w) + 5 / log w) := exp_le_exp.mpr (by linarith)
      _ = log w' / log w * exp (5 / log w) := by
        rw [exp_add, exp_sub, exp_log hlw', exp_log hlw]
  have hq3 := s146_fac_le_exp hw hwq
  have ht0 : 0 ≤ 7 / log w := by positivity
  have htc : 7 / log w ≤ 7 / log 2 := by
    gcongr
  have h4 := s146_exp_le_one_add ht0 htc
  have hratio : 0 ≤ log w' / log w := by positivity
  calc ∏ p ∈ S, (1 - 1 / (p : ℝ))⁻¹ ≤ (1 - 1 / (q : ℝ))⁻¹ * ∏ p ∈ T, (1 - 1 / (p : ℝ))⁻¹ :=
        h1.trans h2
    _ ≤ exp (2 / log w) * (log w' / log w * exp (5 / log w)) := by
        rw [hTinv]
        exact mul_le_mul hq3 h3 (inv_nonneg.mpr hApos.le) (exp_pos _).le
    _ = log w' / log w * exp (7 / log w) := by
        rw [mul_left_comm, ← exp_add]; congr 2; ring
    _ ≤ log w' / log w * (1 + exp (7 / log 2) * 7 / log w) := by
        apply mul_le_mul_of_nonneg_left _ hratio
        calc exp (7 / log w) ≤ 1 + exp (7 / log 2) * (7 / log w) := h4
          _ = 1 + exp (7 / log 2) * 7 / log w := by ring

/-- LEAF: the tail of the convergent product `∏_{p ≥ w, p > 2} (1 + 1/(p(p-2)))` is
`1 + O(1/w)`, hence `1 + O(1/log w)`, Halberstam Richert p. 142 remark on `Ω₂(1)`, for any
finite set of odd primes at least `w`. Class EASY. -/
private theorem s3_extra_factor_tail :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (S : Finset ℕ) (w : ℝ), 2 ≤ w →
      (∀ p ∈ S, p.Prime ∧ 2 < p ∧ w ≤ (p : ℝ)) →
      ∏ p ∈ S, (1 + 1 / ((p : ℝ) * ((p : ℝ) - 2))) ≤ 1 + K / log w := by
  refine ⟨6, by norm_num, fun S w hw hS => ?_⟩
  set a : ℕ := max 3 ⌈w⌉₊ with ha
  have ha3 : 3 ≤ a := le_max_left _ _
  have hwa : w ≤ (a : ℝ) := le_trans (Nat.le_ceil w) (by exact_mod_cast le_max_right _ _)
  set b : ℕ := S.sup id + 1 with hb
  -- each element lies in Ico a (a + b)
  have hsub : S ⊆ Finset.image (fun i => a + i) (range b) := by
    intro p hp
    obtain ⟨hpp, h2p, hwp⟩ := hS p hp
    have hap : a ≤ p := by
      apply max_le (by omega)
      exact Nat.ceil_le.mpr hwp
    have hpb : p ≤ S.sup id := Finset.le_sup (f := id) hp
    simp only [Finset.mem_image, Finset.mem_range]
    exact ⟨p - a, by omega, by omega⟩
  set g : ℕ → ℝ := fun n => 1 / ((n : ℝ) - 2) with hg
  have hterm : ∀ n : ℕ, 3 ≤ n → 1 / ((n : ℝ) * ((n : ℝ) - 2)) ≤ g n - g (n + 1) := by
    intro n hn
    have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
    simp only [hg]; push_cast
    have h1 : (0 : ℝ) < (n : ℝ) - 2 := by linarith
    have h2 : (0 : ℝ) < (n : ℝ) + 1 - 2 := by linarith
    rw [div_sub_div _ _ h1.ne' h2.ne', div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have hnn : ∀ p ∈ S, 0 ≤ 1 / ((p : ℝ) * ((p : ℝ) - 2)) := by
    intro p hp
    have h3 : (3 : ℝ) ≤ p := by exact_mod_cast (hS p hp).2.1
    have : (0 : ℝ) < (p : ℝ) - 2 := by linarith
    positivity
  set T := ∑ p ∈ S, 1 / ((p : ℝ) * ((p : ℝ) - 2)) with hT
  have hT0 : 0 ≤ T := Finset.sum_nonneg hnn
  have hTle : T ≤ g a := by
    have e1 : T ≤ ∑ n ∈ Finset.image (fun i => a + i) (range b), 1 / ((n : ℝ) * ((n : ℝ) - 2)) := by
      apply Finset.sum_le_sum_of_subset_of_nonneg hsub
      intro n hn _
      simp only [Finset.mem_image, Finset.mem_range] at hn
      obtain ⟨i, _, rfl⟩ := hn
      have h3 : (3 : ℝ) ≤ ((a + i : ℕ) : ℝ) := by exact_mod_cast (by omega : 3 ≤ a + i)
      have : (0 : ℝ) < ((a + i : ℕ) : ℝ) - 2 := by linarith
      positivity
    rw [Finset.sum_image (fun x _ y _ h => by simpa using h)] at e1
    have e2 : ∑ i ∈ range b, 1 / (((a + i : ℕ) : ℝ) * (((a + i : ℕ) : ℝ) - 2)) ≤
        ∑ i ∈ range b, (g (a + i) - g (a + (i + 1))) :=
      Finset.sum_le_sum fun i _ => by
        have := hterm (a + i) (by omega); simpa [add_assoc] using this
    rw [Finset.sum_range_sub' (fun i => g (a + i))] at e2
    have hgpos : 0 ≤ g (a + b) := by
      simp only [hg]
      have : (3 : ℝ) ≤ ((a + b : ℕ) : ℝ) := by exact_mod_cast (by omega : 3 ≤ a + b)
      apply div_nonneg zero_le_one; linarith
    simp only [add_zero] at e2
    linarith
  have ha' : (3 : ℝ) ≤ a := by exact_mod_cast ha3
  have hga1 : g a ≤ 1 := by
    simp only [hg]; rw [div_le_one (by linarith)]; linarith
  have hga3 : g a ≤ 3 / w := by
    simp only [hg]
    have hw0 : 0 < w := by linarith
    rw [div_le_div_iff₀ (by linarith) hw0]; nlinarith
  have hlog : 0 < log w := log_pos (by linarith)
  have hlogw : log w ≤ w := le_trans (log_le_sub_one_of_pos (by linarith)) (by linarith)
  have h3w : 3 / w ≤ 3 / log w := div_le_div_of_nonneg_left (by norm_num) hlog hlogw
  have hprod : ∏ p ∈ S, (1 + 1 / ((p : ℝ) * ((p : ℝ) - 2))) ≤ exp T := by
    rw [hT, Real.exp_sum]
    exact Finset.prod_le_prod₀ (fun p hp => by linarith [hnn p hp])
      (fun p _ => by rw [add_comm]; exact Real.add_one_le_exp _)
  have hexp : exp T ≤ 1 + 2 * T := by
    have h := Real.abs_exp_sub_one_le (x := T) (by rw [abs_of_nonneg hT0]; linarith)
    rw [abs_of_nonneg hT0] at h
    linarith [le_abs_self (exp T - 1)]
  have : 2 * T ≤ 6 / log w := by
    have : T ≤ 3 / log w := by linarith
    calc 2 * T ≤ 2 * (3 / log w) := by linarith
      _ = 6 / log w := by ring
  linarith

/-- The local identity `(1 - 1/(p-1))⁻¹ = (1 - 1/p)⁻¹ (1 + 1/(p(p-2)))` for `p ≥ 3`. -/
private theorem s3_local_factor_split {p : ℝ} (hp : 3 ≤ p) :
    (1 - 1 / (p - 1))⁻¹ = (1 - 1 / p)⁻¹ * (1 + 1 / (p * (p - 2))) := by
  have h1 : p - 1 ≠ 0 := by intro h; linarith
  have h2 : p - 2 ≠ 0 := by intro h; linarith
  have h0 : p ≠ 0 := by intro h; linarith
  have h3 : 1 - 1 / (p - 1) = (p - 2) / (p - 1) := by field_simp; ring
  have h4 : 1 - 1 / p = (p - 1) / p := by field_simp
  rw [h3, h4, inv_div, inv_div]
  field_simp
  ring

/-- Every prime factor of the sifting primorial is odd. -/
private theorem s3_two_lt_of_mem_primeFactors {N P p : ℕ}
    (hP : P = ∏ q ∈ (range N).filter (fun q : ℕ => q.Prime ∧ 2 < q ∧
      (q : ℝ) < (N : ℝ) ^ ((1 : ℝ) / 8) ∧ ¬ q ∣ N), q)
    (hp : p ∈ P.primeFactors) : 2 < p := by
  have hpp := Nat.prime_of_mem_primeFactors hp
  have hd := Nat.dvd_of_mem_primeFactors hp
  rw [hP] at hd
  obtain ⟨q, hq, hpq⟩ := (Prime.dvd_finset_prod_iff hpp.prime _).mp hd
  obtain ⟨-, hq1, hq2, -⟩ := mem_filter.mp hq
  rw [(Nat.prime_dvd_prime_iff_eq hpp hq1).mp hpq]
  exact hq2

/-- `leaf_linearDensity_totient` with the same statement, from the two leaves. -/
private theorem s3_linearDensity :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (N P : ℕ),
      P = ∏ q ∈ (range N).filter (fun q : ℕ => q.Prime ∧ 2 < q ∧
        (q : ℝ) < (N : ℝ) ^ ((1 : ℝ) / 8) ∧ ¬ q ∣ N), q →
      ∀ (w w' : ℝ), 2 ≤ w → w < w' →
      ∏ p ∈ P.primeFactors.filter
          (fun p : ℕ => w ≤ (p : ℝ) ∧ (p : ℝ) < w'),
        (1 - 1 / ((p : ℝ) - 1))⁻¹ ≤ log w' / log w * (1 + K / log w) := by
  obtain ⟨K1, hK1, hM⟩ := s3_mertens_block_subset
  obtain ⟨K2, hK2, hE⟩ := s3_extra_factor_tail
  refine ⟨K1 + K2 + K1 * K2 / log 2, by positivity, fun N P hP w w' hw hww' => ?_⟩
  set S := P.primeFactors.filter
    (fun p : ℕ => w ≤ (p : ℝ) ∧ (p : ℝ) < w')
  have hmem : ∀ p ∈ S, p.Prime ∧ 2 < p ∧ w ≤ (p : ℝ) ∧ (p : ℝ) < w' := by
    intro p hp
    obtain ⟨hp1, hp2, hp3⟩ := mem_filter.mp hp
    exact ⟨Nat.prime_of_mem_primeFactors hp1, s3_two_lt_of_mem_primeFactors hP hp1, hp2, hp3⟩
  have hsplit : ∏ p ∈ S, (1 - 1 / ((p : ℝ) - 1))⁻¹ =
      (∏ p ∈ S, (1 - 1 / (p : ℝ))⁻¹) * ∏ p ∈ S, (1 + 1 / ((p : ℝ) * ((p : ℝ) - 2))) := by
    rw [← prod_mul_distrib]
    refine prod_congr rfl fun p hp => ?_
    have h3 : (3 : ℝ) ≤ p := by
      have := (hmem p hp).2.1; exact_mod_cast this
    exact s3_local_factor_split h3
  have hA := hM S w w' hw hww' (fun p hp => ⟨(hmem p hp).1, (hmem p hp).2.2⟩)
  have hB := hE S w hw (fun p hp => ⟨(hmem p hp).1, (hmem p hp).2.1, (hmem p hp).2.2.1⟩)
  have hBnn : 0 ≤ ∏ p ∈ S, (1 + 1 / ((p : ℝ) * ((p : ℝ) - 2))) := by
    refine prod_nonneg fun p hp => ?_
    have h3 : (3 : ℝ) ≤ p := by
      have := (hmem p hp).2.1; exact_mod_cast this
    have : 0 ≤ 1 / ((p : ℝ) * ((p : ℝ) - 2)) := by
      apply div_nonneg zero_le_one; nlinarith
    linarith
  have hL2 : 0 < log 2 := log_pos (by norm_num)
  have hLw : log 2 ≤ log w := log_le_log (by norm_num) hw
  have hL : 0 < log w := lt_of_lt_of_le hL2 hLw
  have hL' : 0 < log w' := log_pos (by linarith)
  have hR1 : 0 ≤ log w' / log w * (1 + K1 / log w) := by positivity
  rw [hsplit]
  calc (∏ p ∈ S, (1 - 1 / (p : ℝ))⁻¹) * ∏ p ∈ S, (1 + 1 / ((p : ℝ) * ((p : ℝ) - 2)))
      ≤ (log w' / log w * (1 + K1 / log w)) * (1 + K2 / log w) :=
        mul_le_mul hA hB hBnn hR1
    _ ≤ log w' / log w * (1 + (K1 + K2 + K1 * K2 / log 2) / log w) := by
        rw [mul_assoc]
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        have hq : K1 * K2 / log w / log w ≤ K1 * K2 / log 2 / log w := by
          apply div_le_div_of_nonneg_right _ hL.le
          exact div_le_div_of_nonneg_left (by positivity) hL2 hLw
        have : (1 + K1 / log w) * (1 + K2 / log w) =
            1 + (K1 + K2) / log w + K1 * K2 / log w / log w := by
          field_simp; ring
        rw [this]
        have : 1 + (K1 + K2 + K1 * K2 / log 2) / log w =
            1 + (K1 + K2) / log w + K1 * K2 / log 2 / log w := by
          field_simp; ring
        rw [this]; linarith

/-- `#(N.primeFactors) ≤ 2 log N`, by `2 ^ ω(N) ≤ N`. -/
private theorem s4_primeFactors_card_le (N : ℕ) (hN : 1 ≤ N) :
    (#N.primeFactors : ℝ) ≤ 2 * log N := by
  have h2 : 2 ^ #N.primeFactors ≤ N := by
    calc 2 ^ #N.primeFactors = ∏ _p ∈ N.primeFactors, 2 := by simp
      _ ≤ ∏ p ∈ N.primeFactors, p :=
          Finset.prod_le_prod (fun p _ => (Nat.prime_of_mem_primeFactors ‹p ∈ N.primeFactors›).two_le)
      _ ≤ N := Nat.le_of_dvd (by omega) (Nat.prod_primeFactors_dvd N)
  have h2r : (2 : ℝ) ^ #N.primeFactors ≤ N := by exact_mod_cast h2
  have hlog : (#N.primeFactors : ℝ) * log 2 ≤ log N := by
    rw [← Real.log_pow]; exact log_le_log (by positivity) h2r
  have hl2 : (1 : ℝ) / 2 < log 2 := by have := Real.log_two_gt_d9; linarith
  nlinarith

/-- `|π N - π (N-1)| ≤ 1`. -/
private theorem s4_primeCounting_step (N : ℕ) (hN : 1 ≤ N) :
    |(Nat.primeCounting N : ℝ) - (Nat.primeCounting (N - 1) : ℝ)| ≤ 1 := by
  have hmono : Nat.primeCounting (N - 1) ≤ Nat.primeCounting N := by
    rw [← Nat.primesLE_card_eq_primeCounting, ← Nat.primesLE_card_eq_primeCounting]
    exact Finset.card_le_card (Nat.primesLE_mono (by omega))
  have hstep : Nat.primeCounting N ≤ Nat.primeCounting (N - 1) + 1 := by
    rw [← Nat.primesLE_card_eq_primeCounting, ← Nat.primesLE_card_eq_primeCounting]
    have hs : Nat.primesLE N = Nat.primesLE ((N - 1) + 1) := by rw [Nat.sub_add_cancel hN]
    rw [hs, Nat.primesLE_succ]
    split_ifs with hp
    · rw [Nat.sub_add_cancel hN]
      exact Finset.card_insert_le _ _
    · exact Nat.le_succ _
  rw [abs_le]
  constructor
  · have : (0 : ℝ) ≤ (Nat.primeCounting N : ℝ) - (Nat.primeCounting (N - 1) : ℝ) := by
      have : Nat.primeCounting (N - 1) ≤ Nat.primeCounting N := hmono
      have : (Nat.primeCounting (N - 1) : ℝ) ≤ (Nat.primeCounting N : ℝ) := by exact_mod_cast hmono
      linarith
    linarith
  · have : (Nat.primeCounting N : ℝ) ≤ (Nat.primeCounting (N - 1) : ℝ) + 1 := by
      have : (Nat.primeCounting N : ℝ) ≤ ((Nat.primeCounting (N - 1) + 1 : ℕ) : ℝ) := by
        exact_mod_cast hstep
      push_cast at this
      linarith
    linarith

/-- Remainder bound for the `A`-sieve: `Σ_{d ∣ P(z), d < D} |#A_d - π(N)/φ(d)| ≤ C N / log³ N`,
from `LevelBV` via the proved `Decomp1527c.remainder_of_levelBV`. -/
private theorem s4_remainder (h : LevelBV) :
    ∃ B C : ℝ, 0 < B ∧ 0 < C ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      ∑ d ∈ (∏ p ∈ (range N).filter (fun p : ℕ => p.Prime ∧ 2 < p ∧
            (p : ℝ) < (N : ℝ) ^ ((1 : ℝ) / 8) ∧ ¬ p ∣ N), p).divisors.filter
          (fun d : ℕ => (d : ℝ) < √(N : ℝ) / log N ^ B),
        |(#((range N).filter (fun p => p.Prime ∧ ¬ p ∣ N ∧ d ∣ N - p)) : ℝ)
          - (Nat.primeCounting N : ℝ) / (d.totient : ℝ)| ≤ C * N / log N ^ 3 := by
  obtain ⟨B0, C0, hBV⟩ := remainder_of_levelBV h 3 (by norm_num)
  refine ⟨max B0 4, |C0| + 2, by positivity, by positivity, 16, fun N hN => ?_⟩
  have hNr : (3 : ℝ) ≤ N := by
    have : (3 : ℕ) ≤ N := by omega
    exact_mod_cast this
  have hNpos : (0 : ℝ) < N := by linarith
  have hL1 : 1 ≤ log (N : ℝ) := by
    rw [← log_exp 1]
    exact log_le_log (exp_pos 1) (by have := exp_one_lt_d9; linarith)
  have hLpos : 0 < log (N : ℝ) := by linarith
  set L := log (N : ℝ) with hL
  have hL3pos : (0 : ℝ) < L ^ 3 := by positivity
  set B : ℝ := max B0 4 with hBdef
  set D : ℝ := √(N : ℝ) / L ^ B with hDdef
  set P : ℕ := ∏ p ∈ (range N).filter (fun p : ℕ => p.Prime ∧ 2 < p ∧
      (p : ℝ) < (N : ℝ) ^ ((1 : ℝ) / 8) ∧ ¬ p ∣ N), p with hPdef
  have hcop : Nat.Coprime P N := by
    rw [hPdef]
    apply Nat.Coprime.prod_left
    intro p hp
    exact (Nat.Prime.coprime_iff_not_dvd (mem_filter.mp hp).2.1).mpr (mem_filter.mp hp).2.2.2.2
  have hLB : L ^ B0 ≤ L ^ B := rpow_le_rpow_of_exponent_le hL1 (le_max_left _ _)
  have hLBpos : 0 < L ^ B := rpow_pos_of_pos hLpos _
  have hDle : D ≤ √(N : ℝ) / L ^ B0 :=
    div_le_div_of_nonneg_left (Real.sqrt_nonneg _) (rpow_pos_of_pos hLpos _) hLB
  -- the divisor set is contained in the BV range
  have hsub : P.divisors.filter (fun d : ℕ => (d : ℝ) < D) ⊆
      (Icc 1 ⌊√(N : ℝ) / L ^ B0⌋₊).filter (fun d => Nat.Coprime d N) := by
    intro d hd
    obtain ⟨hd1, hd2⟩ := mem_filter.mp hd
    have hdpos : 0 < d := Nat.pos_of_mem_divisors hd1
    refine mem_filter.mpr ⟨mem_Icc.mpr ⟨hdpos, Nat.le_floor ?_⟩, ?_⟩
    · linarith
    · exact Nat.Coprime.coprime_dvd_left (Nat.dvd_of_mem_divisors hd1) hcop
  -- cardinality of the divisor set
  have hScard : (#(P.divisors.filter (fun d : ℕ => (d : ℝ) < D)) : ℝ) ≤ D := by
    have hsub' : P.divisors.filter (fun d : ℕ => (d : ℝ) < D) ⊆ Icc 1 ⌊D⌋₊ := by
      intro d hd
      obtain ⟨hd1, hd2⟩ := mem_filter.mp hd
      exact mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hd1, Nat.le_floor (by linarith)⟩
    have hcard : #(P.divisors.filter (fun d : ℕ => (d : ℝ) < D)) ≤ ⌊D⌋₊ := by
      have := Finset.card_le_card hsub'
      simpa using this
    have hcard' : (#(P.divisors.filter (fun d : ℕ => (d : ℝ) < D)) : ℝ) ≤ (⌊D⌋₊ : ℝ) := by
      exact_mod_cast hcard
    have hD0 : (0 : ℝ) ≤ D := by
      apply div_nonneg (Real.sqrt_nonneg _) (rpow_pos_of_pos hLpos _).le
    linarith [Nat.floor_le hD0]
  -- per-term comparison
  have hterm : ∀ d ∈ P.divisors.filter (fun d : ℕ => (d : ℝ) < D),
      |(#((range N).filter (fun p => p.Prime ∧ ¬ p ∣ N ∧ d ∣ N - p)) : ℝ)
          - (Nat.primeCounting N : ℝ) / (d.totient : ℝ)| ≤
      |(primesAP (N - 1) d N : ℝ) - (Nat.primeCounting (N - 1) : ℝ) / (d.totient : ℝ)|
        + ((#N.primeFactors : ℝ) + 1) := by
    intro d hd
    obtain ⟨hd1, hd2⟩ := mem_filter.mp hd
    have hdpos : 0 < d := Nat.pos_of_mem_divisors hd1
    obtain ⟨hA1, hA2⟩ := card_A_dvd N d
    have hphi1 : (1 : ℝ) ≤ (d.totient : ℝ) := by
      have := Nat.totient_pos.mpr hdpos
      exact_mod_cast this
    have hXY : |(Nat.primeCounting N : ℝ) / (d.totient : ℝ) -
        (Nat.primeCounting (N - 1) : ℝ) / (d.totient : ℝ)| ≤ 1 := by
      have hstep := s4_primeCounting_step N (by omega)
      rw [div_sub_div_same, abs_div, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (d.totient : ℝ))]
      rw [div_le_one (by linarith)]
      linarith [abs_nonneg ((Nat.primeCounting N : ℝ) - (Nat.primeCounting (N - 1) : ℝ))]
    have htri1 : |(#((range N).filter (fun p => p.Prime ∧ ¬ p ∣ N ∧ d ∣ N - p)) : ℝ)
        - (primesAP (N - 1) d N : ℝ)| ≤ (#N.primeFactors : ℝ) := by
      have h1 : (#((range N).filter (fun p => p.Prime ∧ ¬ p ∣ N ∧ d ∣ N - p)) : ℝ) ≤
          (primesAP (N - 1) d N : ℝ) := by exact_mod_cast hA1
      have h2 : (primesAP (N - 1) d N : ℝ) ≤
          (#((range N).filter (fun p => p.Prime ∧ ¬ p ∣ N ∧ d ∣ N - p)) : ℝ) +
            (#N.primeFactors : ℝ) := by
        have := hA2
        have h3 : (primesAP (N - 1) d N : ℝ) ≤
            ((#((range N).filter (fun p => p.Prime ∧ ¬ p ∣ N ∧ d ∣ N - p)) +
              N.primeFactors.card : ℕ) : ℝ) := by exact_mod_cast this
        push_cast at h3
        linarith
      rw [abs_sub_comm, abs_of_nonneg (by linarith)]
      linarith
    calc |(#((range N).filter (fun p => p.Prime ∧ ¬ p ∣ N ∧ d ∣ N - p)) : ℝ)
            - (Nat.primeCounting N : ℝ) / (d.totient : ℝ)|
        ≤ |(#((range N).filter (fun p => p.Prime ∧ ¬ p ∣ N ∧ d ∣ N - p)) : ℝ)
            - (primesAP (N - 1) d N : ℝ)| +
          |(primesAP (N - 1) d N : ℝ) - (Nat.primeCounting N : ℝ) / (d.totient : ℝ)| := by
          have h := abs_add_le
            ((#((range N).filter (fun p => p.Prime ∧ ¬ p ∣ N ∧ d ∣ N - p)) : ℝ)
              - (primesAP (N - 1) d N : ℝ))
            ((primesAP (N - 1) d N : ℝ) - (Nat.primeCounting N : ℝ) / (d.totient : ℝ))
          simpa only [sub_add_sub_cancel] using h
      _ ≤ (#N.primeFactors : ℝ) +
          (|(primesAP (N - 1) d N : ℝ) - (Nat.primeCounting (N - 1) : ℝ) / (d.totient : ℝ)| + 1) := by
          have h := abs_add_le
            ((primesAP (N - 1) d N : ℝ) - (Nat.primeCounting N : ℝ) / (d.totient : ℝ))
            ((Nat.primeCounting N : ℝ) / (d.totient : ℝ) -
              (Nat.primeCounting (N - 1) : ℝ) / (d.totient : ℝ))
          have h4 : |(primesAP (N - 1) d N : ℝ) - (Nat.primeCounting N : ℝ) / (d.totient : ℝ)|
              ≤ |(primesAP (N - 1) d N : ℝ) - (Nat.primeCounting (N - 1) : ℝ) / (d.totient : ℝ)| + 1 := by
            have h5 : ((primesAP (N - 1) d N : ℝ) - (Nat.primeCounting N : ℝ) / (d.totient : ℝ)) =
                ((primesAP (N - 1) d N : ℝ) - (Nat.primeCounting (N - 1) : ℝ) / (d.totient : ℝ)) +
                ((Nat.primeCounting (N - 1) : ℝ) / (d.totient : ℝ) - (Nat.primeCounting N : ℝ) / (d.totient : ℝ)) := by
              ring
            rw [h5]
            have habs : |(Nat.primeCounting (N - 1) : ℝ) / (d.totient : ℝ) -
                (Nat.primeCounting N : ℝ) / (d.totient : ℝ)| ≤ 1 := by
              rw [abs_sub_comm]; exact hXY
            linarith [abs_add_le ((primesAP (N - 1) d N : ℝ) -
              (Nat.primeCounting (N - 1) : ℝ) / (d.totient : ℝ))
              ((Nat.primeCounting (N - 1) : ℝ) / (d.totient : ℝ) -
                (Nat.primeCounting N : ℝ) / (d.totient : ℝ))]
          linarith
      _ = |(primesAP (N - 1) d N : ℝ) - (Nat.primeCounting (N - 1) : ℝ) / (d.totient : ℝ)|
          + ((#N.primeFactors : ℝ) + 1) := by ring
  -- sum
  have hsum1 : ∑ d ∈ P.divisors.filter (fun d : ℕ => (d : ℝ) < D),
      |(#((range N).filter (fun p => p.Prime ∧ ¬ p ∣ N ∧ d ∣ N - p)) : ℝ)
          - (Nat.primeCounting N : ℝ) / (d.totient : ℝ)| ≤
      ∑ d ∈ P.divisors.filter (fun d : ℕ => (d : ℝ) < D),
        (|(primesAP (N - 1) d N : ℝ) - (Nat.primeCounting (N - 1) : ℝ) / (d.totient : ℝ)|
          + ((#N.primeFactors : ℝ) + 1)) := Finset.sum_le_sum hterm
  have hsum2 : ∑ d ∈ P.divisors.filter (fun d : ℕ => (d : ℝ) < D),
      |(primesAP (N - 1) d N : ℝ) - (Nat.primeCounting (N - 1) : ℝ) / (d.totient : ℝ)|
      ≤ C0 * N / L ^ 3 := by
    have hB0 := hBV N (by omega)
    have h3 : L ^ (3 : ℝ) = L ^ 3 := by exact_mod_cast Real.rpow_natCast L 3
    rw [h3] at hB0
    exact (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => abs_nonneg _)).trans hB0
  have h3 : L ^ (3 : ℝ) = L ^ 3 := by exact_mod_cast Real.rpow_natCast L 3
  have hC0le : C0 * N / L ^ 3 ≤ |C0| * N / L ^ 3 := by
    gcongr
    exact le_abs_self C0
  have h4B : L ^ (4 : ℕ) ≤ L ^ B := by
    rw [← Real.rpow_natCast L 4]
    exact rpow_le_rpow_of_exponent_le hL1 (by
      rw [hBdef]
      exact le_trans (by norm_num) (le_max_right _ _))
  have hD4 : D ≤ √(N : ℝ) / L ^ (4 : ℕ) := by
    calc D = √(N : ℝ) / L ^ B := hDdef
      _ ≤ √(N : ℝ) / L ^ (4 : ℕ) :=
          div_le_div_of_nonneg_left (Real.sqrt_nonneg _) (by positivity) h4B
  have hrest : (#(P.divisors.filter (fun d : ℕ => (d : ℝ) < D)) : ℝ) *
      ((#N.primeFactors : ℝ) + 1) ≤ N / L ^ 3 := by
    have hpf := s4_primeFactors_card_le N (by omega)
    have hbnn : (0 : ℝ) ≤ (#N.primeFactors : ℝ) + 1 := by positivity
    have hD0 : (0 : ℝ) ≤ D :=
      div_nonneg (Real.sqrt_nonneg _) (rpow_pos_of_pos hLpos _).le
    have hmul : (#(P.divisors.filter (fun d : ℕ => (d : ℝ) < D)) : ℝ) *
        ((#N.primeFactors : ℝ) + 1) ≤ D * (2 * L + 1) :=
      mul_le_mul hScard (by linarith) hbnn hD0
    have hstep1 : D * (2 * L + 1) ≤ (√(N : ℝ) / L ^ (4 : ℕ)) * (2 * L + 1) :=
      mul_le_mul_of_nonneg_right hD4 (by linarith)
    have hstep2 : (√(N : ℝ) / L ^ (4 : ℕ)) * (2 * L + 1) =
        (2 + 1 / L) * (√(N : ℝ) / L ^ 3) := by
      field_simp
    have hstep3 : (2 + 1 / L) * (√(N : ℝ) / L ^ 3) ≤ 1 * (√(N : ℝ) * √(N : ℝ) / L ^ 3) := by
      have hN9 : (9 : ℝ) ≤ N := by
        have : (9 : ℕ) ≤ N := by omega
        exact_mod_cast this
      have hsqrt3 : (3 : ℝ) ≤ √(N : ℝ) := by
        have h := Real.sqrt_le_sqrt hN9
        rwa [show Real.sqrt (9 : ℝ) = 3 by
          rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]] at h
      have h1 : 1 / L ≤ 1 := by
        rw [div_le_one (by linarith)]
        linarith
      have htwo : (2 + 1 / L) ≤ √(N : ℝ) := by linarith
      calc (2 + 1 / L) * (√(N : ℝ) / L ^ 3) ≤ √(N : ℝ) * (√(N : ℝ) / L ^ 3) :=
            mul_le_mul_of_nonneg_right htwo (by positivity)
        _ = 1 * (√(N : ℝ) * √(N : ℝ) / L ^ 3) := by ring
    have hstep4 : (1 : ℝ) * (√(N : ℝ) * √(N : ℝ) / L ^ 3) = N / L ^ 3 := by
      rw [Real.mul_self_sqrt hNpos.le]
      ring
    calc (#(P.divisors.filter (fun d : ℕ => (d : ℝ) < D)) : ℝ) *
          ((#N.primeFactors : ℝ) + 1) ≤ D * (2 * L + 1) := hmul
      _ ≤ (√(N : ℝ) / L ^ (4 : ℕ)) * (2 * L + 1) := hstep1
      _ = (2 + 1 / L) * (√(N : ℝ) / L ^ 3) := hstep2
      _ ≤ 1 * (√(N : ℝ) * √(N : ℝ) / L ^ 3) := hstep3
      _ = N / L ^ 3 := hstep4
  have hsum3 : ∑ d ∈ P.divisors.filter (fun d : ℕ => (d : ℝ) < D),
        (|(primesAP (N - 1) d N : ℝ) - (Nat.primeCounting (N - 1) : ℝ) / (d.totient : ℝ)|
          + ((#N.primeFactors : ℝ) + 1)) =
      (∑ d ∈ P.divisors.filter (fun d : ℕ => (d : ℝ) < D),
        |(primesAP (N - 1) d N : ℝ) - (Nat.primeCounting (N - 1) : ℝ) / (d.totient : ℝ)|) +
      (#(P.divisors.filter (fun d : ℕ => (d : ℝ) < D)) : ℝ) * ((#N.primeFactors : ℝ) + 1) := by
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
  calc ∑ d ∈ P.divisors.filter (fun d : ℕ => (d : ℝ) < D),
        |(#((range N).filter (fun p => p.Prime ∧ ¬ p ∣ N ∧ d ∣ N - p)) : ℝ)
          - (Nat.primeCounting N : ℝ) / (d.totient : ℝ)|
      ≤ ∑ d ∈ P.divisors.filter (fun d : ℕ => (d : ℝ) < D),
        (|(primesAP (N - 1) d N : ℝ) - (Nat.primeCounting (N - 1) : ℝ) / (d.totient : ℝ)|
          + ((#N.primeFactors : ℝ) + 1)) := hsum1
    _ = _ := hsum3
    _ ≤ C0 * N / L ^ 3 + N / L ^ 3 := by
        have := hsum2
        nlinarith [hrest, hsum2]
    _ ≤ (|C0| + 2) * N / L ^ 3 := by
        have heq : C0 * N / L ^ 3 + N / L ^ 3 = (C0 + 1) * N / L ^ 3 := by
          rw [← add_div]
          congr 1
          ring
        rw [heq]
        apply div_le_div_of_nonneg_right _ hL3pos.le
        apply mul_le_mul_of_nonneg_right _ hNpos.le
        have hle := le_abs_self C0
        linarith

/-- If `z^2 ≤ D` with `z = N^{1/8}` then `(log D)^{-1/3} ≤ 2 (log N)^{-1/3}`. -/
private theorem s5_logD_rpow_le (N : ℕ) (D : ℝ) (hN : 1 < N)
    (hD : ((N : ℝ) ^ ((1 : ℝ) / 8)) ^ 2 ≤ D) :
    log D ^ (-(1 / 3 : ℝ)) ≤ 2 / log N ^ ((1 : ℝ) / 3) := by
  have hNr : (1 : ℝ) < N := by exact_mod_cast hN
  have hL : 0 < log (N : ℝ) := log_pos hNr
  have hz2 : ((N : ℝ) ^ ((1 : ℝ) / 8)) ^ 2 = (N : ℝ) ^ ((1 : ℝ) / 4) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]; norm_num
  rw [hz2] at hD
  have hpos : 0 < (N : ℝ) ^ ((1 : ℝ) / 4) := by positivity
  have hlog : log N / 8 ≤ log D := by
    have h := log_le_log hpos hD
    rw [Real.log_rpow (by linarith)] at h
    linarith
  have h8 : 0 < log (N : ℝ) / 8 := by positivity
  have h1 : (log N / 8) ^ ((1 : ℝ) / 3) ≤ log D ^ ((1 : ℝ) / 3) :=
    rpow_le_rpow h8.le hlog (by norm_num)
  have h2 : (log N / 8) ^ ((1 : ℝ) / 3) = log N ^ ((1 : ℝ) / 3) / 2 := by
    rw [div_rpow hL.le (by norm_num)]
    congr 1
    rw [show (8 : ℝ) = 2 ^ (3 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
    norm_num
  have hLD : 0 < log D := lt_of_lt_of_le h8 hlog
  have hA : 0 < log N ^ ((1 : ℝ) / 3) := by positivity
  rw [Real.rpow_neg hLD.le, ← one_div]
  rw [h2] at h1
  rw [div_le_div_iff₀ (by positivity) hA]
  nlinarith

/-- BJS p. 43 equation 142: the lower linear sieve applied to `A = {N - p}`, with the
statement's own product, level and remainder, at a fixed level exponent `B`. -/
private theorem s5_lower_application (B : ℝ) (hB : 0 < B) :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ N : ℕ, Even N → N₀ ≤ N →
      (Nat.primeCounting N : ℝ) *
          (∏ p ∈ (range N).filter (fun p : ℕ => p.Prime ∧ 2 < p ∧
            (p : ℝ) < (N : ℝ) ^ ((1 : ℝ) / 8) ∧ ¬ p ∣ N), (1 - 1 / ((p : ℝ) - 1))) *
          Decomp1527a.fsieve (log (√(N : ℝ) / log N ^ B) / log ((N : ℝ) ^ ((1 : ℝ) / 8)))
        - C * ((Nat.primeCounting N : ℝ) *
            (∏ p ∈ (range N).filter (fun p : ℕ => p.Prime ∧ 2 < p ∧
              (p : ℝ) < (N : ℝ) ^ ((1 : ℝ) / 8) ∧ ¬ p ∣ N),
                (1 - 1 / ((p : ℝ) - 1)))) / log N ^ ((1 : ℝ) / 3)
        - (∑ d ∈ (∏ p ∈ (range N).filter (fun p : ℕ => p.Prime ∧ 2 < p ∧
              (p : ℝ) < (N : ℝ) ^ ((1 : ℝ) / 8) ∧ ¬ p ∣ N), p).divisors.filter
            (fun d : ℕ => (d : ℝ) < √(N : ℝ) / log N ^ B),
            |(#((range N).filter (fun p => p.Prime ∧ ¬ p ∣ N ∧ d ∣ N - p)) : ℝ)
              - (Nat.primeCounting N : ℝ) / (d.totient : ℝ)|)
        ≤ (SA N ((N : ℝ) ^ ((1 : ℝ) / 8)) : ℝ) := by
  obtain ⟨K, hK, hden⟩ := s3_linearDensity
  obtain ⟨C, hC, hjr⟩ := Decomp1527b.jr_lower K hK
  obtain ⟨K2, hK2, hlog⟩ := LeanLab.PNTPort.BV.log_rpow_le_rpow B (1 / 8) (by norm_num)
  refine ⟨2 * C, by positivity, max (max ⌈K2 ^ (8 : ℕ)⌉₊ 2) 256, fun N hEven hN => ?_⟩
  simp only [max_le_iff] at hN
  obtain ⟨⟨hNK, hN2⟩, hN256⟩ := hN
  have hNr : (256 : ℝ) ≤ N := by exact_mod_cast hN256
  have hN0 : (0 : ℝ) < N := by linarith
  have hL1 : 1 ≤ log (N : ℝ) := by
    rw [← log_exp 1]
    exact log_le_log (exp_pos 1) (by have := exp_one_lt_d9; linarith)
  have hLpos : 0 < log (N : ℝ) := by linarith
  set z : ℝ := (N : ℝ) ^ ((1 : ℝ) / 8) with hz
  set D : ℝ := √(N : ℝ) / log N ^ B with hDdef
  set V : ℝ := ∏ p ∈ (range N).filter (fun p : ℕ => p.Prime ∧ 2 < p ∧
      (p : ℝ) < (N : ℝ) ^ ((1 : ℝ) / 8) ∧ ¬ p ∣ N), (1 - 1 / ((p : ℝ) - 1)) with hVdef
  set P : ℕ := ∏ p ∈ (range N).filter (fun p : ℕ => p.Prime ∧ 2 < p ∧
      (p : ℝ) < (N : ℝ) ^ ((1 : ℝ) / 8) ∧ ¬ p ∣ N), p with hPdef
  set R : ℝ := ∑ d ∈ P.divisors.filter (fun d : ℕ => (d : ℝ) < D),
      |(#((range N).filter (fun p => p.Prime ∧ ¬ p ∣ N ∧ d ∣ N - p)) : ℝ)
        - (Nat.primeCounting N : ℝ) / (d.totient : ℝ)| with hRdef
  have hz2 : 2 ≤ z := by
    rw [hz, show (2 : ℝ) = (256 : ℝ) ^ ((1 : ℝ) / 8) by
      rw [show (256 : ℝ) = 2 ^ (8 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
      norm_num]
    exact rpow_le_rpow (by norm_num) hNr (by norm_num)
  have hzsq : z ^ 2 = (N : ℝ) ^ ((1 : ℝ) / 4) := by
    rw [hz, ← Real.rpow_natCast, ← Real.rpow_mul hN0.le]; norm_num
  have hz4 : z ^ 4 = √(N : ℝ) := by
    rw [hz, ← Real.rpow_natCast, ← Real.rpow_mul hN0.le, Real.sqrt_eq_rpow]; norm_num
  have hLB1 : 1 ≤ log (N : ℝ) ^ B := Real.one_le_rpow hL1 hB.le
  have hLBpos : 0 < log (N : ℝ) ^ B := by linarith
  have hbound : log (N : ℝ) ^ B ≤ (N : ℝ) ^ ((1 : ℝ) / 4) := by
    have h1 : log (N : ℝ) ^ B ≤ K2 * (N : ℝ) ^ ((1 : ℝ) / 8) := hlog (N : ℝ) (by linarith)
    have hK8 : K2 ^ (8 : ℕ) ≤ N := by
      have := Nat.ceil_le.mp hNK
      exact le_trans this (by exact_mod_cast (le_refl N))
    have hK8r : K2 ^ (8 : ℕ) ≤ (N : ℝ) := by exact_mod_cast hK8
    have hK0 : 0 ≤ K2 := hK2.le
    have hKle : K2 ≤ (N : ℝ) ^ ((1 : ℝ) / 8) := by
      have hroot : ((K2 ^ (8 : ℕ) : ℝ)) ^ ((1 : ℝ) / 8) = K2 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hK0]
        norm_num
      rw [← hroot]
      exact Real.rpow_le_rpow (by positivity) hK8r (by norm_num)
    have h2 : K2 * (N : ℝ) ^ ((1 : ℝ) / 8) ≤ (N : ℝ) ^ ((1 : ℝ) / 8) * (N : ℝ) ^ ((1 : ℝ) / 8) :=
      mul_le_mul_of_nonneg_right hKle (by positivity)
    have h3 : (N : ℝ) ^ ((1 : ℝ) / 8) * (N : ℝ) ^ ((1 : ℝ) / 8) = (N : ℝ) ^ ((1 : ℝ) / 4) := by
      rw [← Real.rpow_add hN0]; norm_num
    linarith
  have hzD : z ^ 2 ≤ D := by
    rw [hzsq, hDdef, le_div_iff₀ hLBpos]
    have hsq : √(N : ℝ) = (N : ℝ) ^ ((1 : ℝ) / 4) * (N : ℝ) ^ ((1 : ℝ) / 4) := by
      rw [← Real.rpow_add hN0, Real.sqrt_eq_rpow]; norm_num
    rw [hsq]
    exact mul_le_mul_of_nonneg_left hbound (by positivity)
  have hDz : D ≤ z ^ 4 := by
    rw [hz4, hDdef]
    exact div_le_self (Real.sqrt_nonneg _) hLB1
  -- the sieve instance
  obtain ⟨s, hsP, hsX, hsnu, hsS, hsrem⟩ := s2_sieve_instance N hEven P hPdef
  have hprime : P.primeFactors = (range N).filter (fun p : ℕ => p.Prime ∧ 2 < p ∧
      (p : ℝ) < (N : ℝ) ^ ((1 : ℝ) / 8) ∧ ¬ p ∣ N) := by
    rw [hPdef]
    exact Nat.primeFactors_prod (fun p hp => (mem_filter.mp hp).2.1)
  have hPsmall : ∀ p ∈ s.prodPrimes.primeFactors, (p : ℝ) < z := by
    intro p hp
    rw [hsP, hprime] at hp
    exact (mem_filter.mp hp).2.2.2.1
  have hLD : Decomp1527b.LinearDensity s K := by
    intro w w' hw hww'
    have h := hden N P hPdef w w' hw hww'
    have hprod : ∏ p ∈ s.prodPrimes.primeFactors.filter
          (fun p : ℕ => w ≤ (p : ℝ) ∧ (p : ℝ) < w'), (1 - s.nu p)⁻¹ =
        ∏ p ∈ P.primeFactors.filter
          (fun p : ℕ => w ≤ (p : ℝ) ∧ (p : ℝ) < w'), (1 - 1 / ((p : ℝ) - 1))⁻¹ := by
      rw [hsP]
      apply Finset.prod_congr rfl
      intro p hp
      have hp' : p ∈ P.primeFactors := (mem_filter.mp hp).1
      have hp'' : p ∈ s.prodPrimes.primeFactors := by rw [hsP]; exact hp'
      rw [hsnu p hp'']
    rw [hprod]
    exact h
  have hX : 0 ≤ s.totalMass := by rw [hsX]; positivity
  have hmain := hjr s z D hz2 hzD hDz hPsmall hLD hX
  have hVs : (∏ p ∈ s.prodPrimes.primeFactors, (1 - s.nu p)) = V := by
    have hsp : s.prodPrimes.primeFactors = (range N).filter (fun p : ℕ => p.Prime ∧ 2 < p ∧
        (p : ℝ) < (N : ℝ) ^ ((1 : ℝ) / 8) ∧ ¬ p ∣ N) := by
      rw [hsP]; exact hprime
    rw [hsp, hVdef]
    apply Finset.prod_congr rfl
    intro p hp
    have hp' : p ∈ s.prodPrimes.primeFactors := by rw [hsp]; exact hp
    rw [hsnu p hp']
  have hRs : ∑ d ∈ s.prodPrimes.divisors.filter (fun d : ℕ => (d : ℝ) < D), |s.rem d| = R := by
    rw [hRdef, ← hsP]
    apply sum_congr rfl
    intro d hd
    rw [hsrem d (mem_filter.mp hd).1]
  rw [hVs, hRs, hsX, hsS] at hmain
  have herr := s5_logD_rpow_le N D (by omega) (by rw [← hz]; exact hzD)
  have hXV : 0 ≤ (Nat.primeCounting N : ℝ) * V :=
    mul_nonneg (by positivity) (by
      rw [hVdef]
      exact (prod_pos (fun p hp => by
        have hp2 : (2 : ℝ) < p := by exact_mod_cast (mem_filter.mp hp).2.2.1
        exact sub_pos.mpr ((div_lt_one (by linarith)).mpr (by linarith)))).le)
  have hL13 : 0 < log (N : ℝ) ^ ((1 : ℝ) / 3) := by positivity
  have key : C * ((Nat.primeCounting N : ℝ) * V) * log D ^ (-(1 / 3 : ℝ)) ≤
      2 * C * ((Nat.primeCounting N : ℝ) * V) / log N ^ ((1 : ℝ) / 3) := by
    calc C * ((Nat.primeCounting N : ℝ) * V) * log D ^ (-(1 / 3 : ℝ))
        ≤ C * ((Nat.primeCounting N : ℝ) * V) * (2 / log N ^ ((1 : ℝ) / 3)) :=
          mul_le_mul_of_nonneg_left herr (mul_nonneg hC.le hXV)
      _ = 2 * C * ((Nat.primeCounting N : ℝ) * V) / log N ^ ((1 : ℝ) / 3) := by ring
  have hfs : Decomp1527a.fsieve (log D / log z) = Decomp1527a.fsieve (log D / log ((N : ℝ) ^ ((1 : ℝ) / 8))) := by
    rw [hz]
  have hexp : (Nat.primeCounting N : ℝ) * (V *
      (Decomp1527a.fsieve (log D / log z) - C * log D ^ (-(1 / 3 : ℝ)))) =
      (Nat.primeCounting N : ℝ) * V * Decomp1527a.fsieve (log D / log z)
        - C * ((Nat.primeCounting N : ℝ) * V) * log D ^ (-(1 / 3 : ℝ)) := by ring
  rw [hexp] at hmain
  rw [hfs]
  linarith

/-- `f` is continuous at `4` from the left, from its closed form there. -/
private theorem s6_fsieve_cont :
    Tendsto Decomp1527a.fsieve (𝓝 4) (𝓝 (Decomp1527a.fsieve 4)) := by
  have hev : Decomp1527a.fsieve =ᶠ[𝓝 (4 : ℝ)]
      (fun s => 2 * exp eulerMascheroniConstant * log (s - 1) / s) := by
    filter_upwards [isOpen_Ioi.mem_nhds (show (2 : ℝ) < 4 by norm_num)] with s hs
    rw [Decomp1527a.fsieve, if_neg (not_le.mpr hs)]
  have hval : Decomp1527a.fsieve 4 =
      2 * exp eulerMascheroniConstant * log 3 / 4 := by
    rw [Decomp1527a.fsieve_four]; norm_num; ring
  rw [hval]
  refine Tendsto.congr' hev.symm ?_
  have h1 : Tendsto (fun s : ℝ => s - 1) (𝓝 4) (𝓝 3) := by
    have h := (tendsto_id.sub tendsto_const_nhds :
      Tendsto (fun s : ℝ => s - 1) (𝓝 (4 : ℝ)) (𝓝 (4 - 1)))
    have h3 : (4 : ℝ) - 1 = 3 := by norm_num
    rwa [h3] at h
  have h2 : Tendsto (fun s : ℝ => log (s - 1)) (𝓝 4) (𝓝 (log 3)) :=
    (Real.continuousAt_log (by norm_num : (3 : ℝ) ≠ 0)).tendsto.comp h1
  have h3 : Tendsto (fun s : ℝ => s) (𝓝 4) (𝓝 4) := tendsto_id
  have h4 := (h2.const_mul (2 * exp eulerMascheroniConstant)).div h3 (by norm_num)
  have h5 : (fun s : ℝ => 2 * exp eulerMascheroniConstant * log (s - 1) / s) =
      ((fun x : ℝ => 2 * exp eulerMascheroniConstant * log (x - 1)) / fun s => s) := by
    funext s
    simp [Pi.div_apply]
  rw [h5]
  exact h4

/-- `log D / log (N^{1/8})` in closed form. -/
private theorem s6_sN_eq (N : ℕ) (hN : 1 < N) (B' : ℝ) :
    log (√(N : ℝ) / log N ^ B') / log ((N : ℝ) ^ ((1 : ℝ) / 8)) =
      4 - 8 * B' * log (log (N : ℝ)) / log N := by
  have hN1 : (1 : ℝ) < N := by exact_mod_cast hN
  have hN0 : (0 : ℝ) < N := by linarith
  have hL : 0 < log (N : ℝ) := log_pos hN1
  have hsqrt : (0 : ℝ) < √(N : ℝ) := Real.sqrt_pos.mpr hN0
  have hLB : (0 : ℝ) < log (N : ℝ) ^ B' := rpow_pos_of_pos hL _
  rw [Real.log_div hsqrt.ne' hLB.ne', Real.log_sqrt hN0.le, Real.log_rpow hL,
    Real.log_rpow hN0]
  field_simp
  ring

private theorem SA_sieve_lower (h : LevelBV) :
    ∀ η : ℝ, 0 < η → ∃ N₀ : ℕ, ∀ N : ℕ, Even N → N₀ ≤ N →
      (Decomp1527a.fsieve 4 - η) * ((N : ℝ) / log N) *
        ∏ p ∈ (range N).filter (fun p : ℕ => p.Prime ∧ 2 < p ∧
            (p : ℝ) < (N : ℝ) ^ ((1 : ℝ) / 8) ∧ ¬ p ∣ N), (1 - 1 / ((p : ℝ) - 1))
      ≤ (SA N ((N : ℝ) ^ ((1 : ℝ) / 8)) : ℝ) := by
  intro η hη
  obtain ⟨B, C, hB, hC, N1, h1⟩ := s4_remainder h
  obtain ⟨C2, hC2, N2, h2⟩ := s5_lower_application (max B 4) (by positivity)
  obtain ⟨N3, h3⟩ := s1_pi_lower (η / 8) (by linarith)
  obtain ⟨N4, h4⟩ := twinV_bounds (1 / 8) (by norm_num) (by norm_num) (1 / 2) (by norm_num)
  obtain ⟨X0, hX0⟩ := eventually_atTop.mp
    (p_pi_upper_real 1 (by norm_num))
  obtain ⟨ε, hεpos, hε⟩ := Metric.eventually_nhds_iff.mp
    (s6_fsieve_cont.eventually (isOpen_Ioi.mem_nhds
      (show Decomp1527a.fsieve 4 - η / 8 < Decomp1527a.fsieve 4 by linarith)))
  have hlogdiv : Tendsto (fun N : ℕ => log (log (N : ℝ)) / log (N : ℝ)) atTop (𝓝 0) :=
    (Real.isLittleO_log_id_atTop.comp_tendsto Real.tendsto_log_atTop).tendsto_div_nhds_zero.comp
      tendsto_natCast_atTop_atTop
  have a1 : ∀ᶠ N : ℕ in atTop,
      (1 - η / 8) * (N : ℝ) / log N ≤ (Nat.primeCounting N : ℝ) := eventually_atTop.2 ⟨N3, h3⟩
  have a2 : ∀ᶠ N : ℕ in atTop,
      (Nat.primeCounting N : ℝ) ≤ 2 * (N : ℝ) / log N := by
    refine eventually_atTop.2 ⟨⌈X0⌉₊, fun N hN => ?_⟩
    have hx : X0 ≤ (N : ℝ) := by
      have h1 := Nat.ceil_le.mp hN
      have h2 : (⌈X0⌉₊ : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
      linarith
    have h := hX0 (N : ℝ) hx
    simpa only [Nat.floor_natCast, one_add_one_eq_two] using h
  have a3 : ∀ᶠ N : ℕ in atTop, (16 * C2 / η) ^ 3 ≤ log (N : ℝ) :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop _
  have a4 : ∀ᶠ N : ℕ in atTop, 2000 * C / η ≤ log (N : ℝ) :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop _
  have a5 : ∀ᶠ N : ℕ in atTop,
      log (log (N : ℝ)) / log (N : ℝ) < ε / (8 * |max B 4| + 1) :=
    hlogdiv.eventually (eventually_lt_nhds (by positivity))
  have a6 : ∀ᶠ N : ℕ in atTop, (256 : ℕ) ≤ N := eventually_ge_atTop _
  have a7 : ∀ᶠ N : ℕ in atTop,
      (∑ d ∈ (∏ p ∈ (range N).filter (fun p : ℕ => p.Prime ∧ 2 < p ∧
            (p : ℝ) < (N : ℝ) ^ ((1 : ℝ) / 8) ∧ ¬ p ∣ N), p).divisors.filter
          (fun d : ℕ => (d : ℝ) < √(N : ℝ) / log N ^ B),
        |(#((range N).filter (fun p => p.Prime ∧ ¬ p ∣ N ∧ d ∣ N - p)) : ℝ)
          - (Nat.primeCounting N : ℝ) / (d.totient : ℝ)|) ≤ C * N / log N ^ 3 :=
    eventually_atTop.2 ⟨N1, h1⟩
  have a8 : ∀ᶠ N : ℕ in atTop,
      (1 : ℝ) / (250 * log N) ≤
        ∏ p ∈ (range N).filter (fun p : ℕ => p.Prime ∧ 2 < p ∧
            (p : ℝ) < (N : ℝ) ^ ((1 : ℝ) / 8) ∧ ¬ p ∣ N), (1 - 1 / ((p : ℝ) - 1)) := by
    refine eventually_atTop.2 ⟨max N4 3, fun N hN => ?_⟩
    have hN4 : N4 ≤ N := le_trans (le_max_left _ _) hN
    have hN3 : 3 ≤ N := le_trans (le_max_right _ _) hN
    have hlow := (h4 N hN4).1
    have hN3r : (3 : ℝ) ≤ N := by exact_mod_cast hN3
    have hL1 : 1 ≤ log (N : ℝ) := by
      rw [← log_exp 1]
      exact log_le_log (exp_pos 1) (by have := exp_one_lt_d9; linarith)
    have hLpos : 0 < log (N : ℝ) := by linarith
    have hu := U_ge N
    have e : (1 - 1 / 2) * U N / (1 / 8 * log N) = 4 * U N / log N := by
      field_simp
      ring
    rw [e] at hlow
    have hthis : (1 : ℝ) / (250 * log N) = 4 * (1 / 1000 : ℝ) / log N := by
      field_simp
      ring
    rw [hthis]
    have h8 : 4 * (1 / 1000 : ℝ) ≤ 4 * U N := by linarith
    exact le_trans (div_le_div_of_nonneg_right h8 hLpos.le) hlow
  have a9 : ∀ᶠ N : ℕ in atTop,
      Even N → (Nat.primeCounting N : ℝ) *
          (∏ p ∈ (range N).filter (fun p : ℕ => p.Prime ∧ 2 < p ∧
            (p : ℝ) < (N : ℝ) ^ ((1 : ℝ) / 8) ∧ ¬ p ∣ N), (1 - 1 / ((p : ℝ) - 1))) *
          Decomp1527a.fsieve (log (√(N : ℝ) / log N ^ (max B 4)) / log ((N : ℝ) ^ ((1 : ℝ) / 8)))
        - C2 * ((Nat.primeCounting N : ℝ) *
            (∏ p ∈ (range N).filter (fun p : ℕ => p.Prime ∧ 2 < p ∧
              (p : ℝ) < (N : ℝ) ^ ((1 : ℝ) / 8) ∧ ¬ p ∣ N),
                (1 - 1 / ((p : ℝ) - 1)))) / log N ^ ((1 : ℝ) / 3)
        - (∑ d ∈ (∏ p ∈ (range N).filter (fun p : ℕ => p.Prime ∧ 2 < p ∧
              (p : ℝ) < (N : ℝ) ^ ((1 : ℝ) / 8) ∧ ¬ p ∣ N), p).divisors.filter
            (fun d : ℕ => (d : ℝ) < √(N : ℝ) / log N ^ (max B 4)),
            |(#((range N).filter (fun p => p.Prime ∧ ¬ p ∣ N ∧ d ∣ N - p)) : ℝ)
              - (Nat.primeCounting N : ℝ) / (d.totient : ℝ)|)
        ≤ (SA N ((N : ℝ) ^ ((1 : ℝ) / 8)) : ℝ) :=
    eventually_atTop.2 ⟨N2, fun N hN hEven => h2 N hEven hN⟩
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp
    (a1.and (a2.and (a3.and (a4.and (a5.and (a6.and (a7.and (a8.and a9))))))))
  refine ⟨N₀, fun N hEven hN => ?_⟩
  obtain ⟨hPlow, hPup, hL3, hL2, hlogd, hN256, hR, hVlow, hS⟩ := hN₀ N hN
  have hSb := hS hEven
  have hN0 : (0 : ℝ) < N := by
    have : (1 : ℕ) ≤ N := by omega
    exact_mod_cast this
  have hN256r : (256 : ℝ) ≤ N := by exact_mod_cast hN256
  have hL1 : 1 ≤ log (N : ℝ) := by
    rw [← log_exp 1]
    exact log_le_log (exp_pos 1) (by have := exp_one_lt_d9; linarith)
  have hLpos : 0 < log (N : ℝ) := by linarith
  have hL13pos : 0 < log (N : ℝ) ^ ((1 : ℝ) / 3) := by positivity
  have hL2pos : 0 < log (N : ℝ) ^ 2 := by positivity
  have hL3pos : 0 < log (N : ℝ) ^ 3 := by positivity
  set f4 : ℝ := Decomp1527a.fsieve 4 with hf4
  set V : ℝ := ∏ p ∈ (range N).filter (fun p : ℕ => p.Prime ∧ 2 < p ∧
      (p : ℝ) < (N : ℝ) ^ ((1 : ℝ) / 8) ∧ ¬ p ∣ N), (1 - 1 / ((p : ℝ) - 1)) with hVdef
  have hVpos : 0 < V := by
    rw [hVdef]
    exact prod_pos (fun p hp => by
      have hp2 : (2 : ℝ) < p := by exact_mod_cast (mem_filter.mp hp).2.2.1
      exact sub_pos.mpr ((div_lt_one (by linarith)).mpr (by linarith)))
  have hf4one : f4 < 1 := by rw [hf4]; exact Decomp1527a.fsieve_four_lt_one
  set B' : ℝ := max B 4 with hB'def
  have hB'pos : 0 < B' := by rw [hB'def]; positivity
  have hBB' : B ≤ B' := by rw [hB'def]; exact le_max_left _ _
  -- the remainder at the raised level
  have hR' : (∑ d ∈ (∏ p ∈ (range N).filter (fun p : ℕ => p.Prime ∧ 2 < p ∧
            (p : ℝ) < (N : ℝ) ^ ((1 : ℝ) / 8) ∧ ¬ p ∣ N), p).divisors.filter
          (fun d : ℕ => (d : ℝ) < √(N : ℝ) / log N ^ B'),
        |(#((range N).filter (fun p => p.Prime ∧ ¬ p ∣ N ∧ d ∣ N - p)) : ℝ)
          - (Nat.primeCounting N : ℝ) / (d.totient : ℝ)|) ≤ C * N / log N ^ 3 := by
    have hsub : (∏ p ∈ (range N).filter (fun p : ℕ => p.Prime ∧ 2 < p ∧
          (p : ℝ) < (N : ℝ) ^ ((1 : ℝ) / 8) ∧ ¬ p ∣ N), p).divisors.filter
          (fun d : ℕ => (d : ℝ) < √(N : ℝ) / log N ^ B') ⊆
        (∏ p ∈ (range N).filter (fun p : ℕ => p.Prime ∧ 2 < p ∧
          (p : ℝ) < (N : ℝ) ^ ((1 : ℝ) / 8) ∧ ¬ p ∣ N), p).divisors.filter
          (fun d : ℕ => (d : ℝ) < √(N : ℝ) / log N ^ B) := by
      intro d hd
      obtain ⟨hd1, hd2⟩ := mem_filter.mp hd
      refine mem_filter.mpr ⟨hd1, ?_⟩
      have hLB : log (N : ℝ) ^ B ≤ log (N : ℝ) ^ B' :=
        rpow_le_rpow_of_exponent_le hL1 hBB'
      have := div_le_div_of_nonneg_left (Real.sqrt_nonneg (N : ℝ))
        (rpow_pos_of_pos hLpos _) hLB
      linarith
    exact (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => abs_nonneg _)).trans hR
  -- the lower sieve function at s_N
  have hsNdist : |log (√(N : ℝ) / log N ^ B') / log ((N : ℝ) ^ ((1 : ℝ) / 8)) - 4| < ε := by
    rw [s6_sN_eq N (by omega) B']
    have hlogLn : 0 ≤ log (log (N : ℝ)) := log_nonneg hL1
    have hkey : log (log (N : ℝ)) / log (N : ℝ) < ε / (8 * |B'| + 1) := by
      have := hlogd
      rw [hB'def] at this
      exact this
    have hcoef : 0 ≤ 8 * B' * log (log (N : ℝ)) / log (N : ℝ) := by positivity
    rw [show (4 - 8 * B' * log (log (N : ℝ)) / log (N : ℝ)) - 4 =
      -(8 * B' * log (log (N : ℝ)) / log (N : ℝ)) by ring, abs_neg, abs_of_nonneg hcoef]
    have hB'le : B' ≤ |B'| := le_abs_self B'
    have hB'nn : 0 ≤ B' := hB'pos.le
    have hstep : 8 * B' * (log (log (N : ℝ)) / log (N : ℝ)) <
        8 * |B'| * (ε / (8 * |B'| + 1)) := by
      have ht : 0 ≤ log (log (N : ℝ)) / log (N : ℝ) := by positivity
      have h1 : 8 * B' ≤ 8 * |B'| := by linarith [le_abs_self B']
      calc 8 * B' * (log (log (N : ℝ)) / log (N : ℝ))
          ≤ 8 * |B'| * (log (log (N : ℝ)) / log (N : ℝ)) :=
            mul_le_mul_of_nonneg_right h1 ht
        _ < 8 * |B'| * (ε / (8 * |B'| + 1)) :=
            mul_lt_mul_of_pos_left hkey (by positivity)
    have hden : (0 : ℝ) < 8 * |B'| + 1 := by positivity
    have hfin : 8 * |B'| * (ε / (8 * |B'| + 1)) ≤ ε := by
      rw [mul_div_assoc', div_le_iff₀ hden]
      nlinarith [abs_nonneg B', hεpos]
    have he : 8 * B' * log (log (N : ℝ)) / log (N : ℝ) =
        8 * B' * (log (log (N : ℝ)) / log (N : ℝ)) := by ring
    rw [he]
    linarith
  have hfs : f4 - η / 8 ≤ Decomp1527a.fsieve
      (log (√(N : ℝ) / log N ^ B') / log ((N : ℝ) ^ ((1 : ℝ) / 8))) :=
    le_of_lt (hε hsNdist)
  -- error estimates
  have hL13 : 16 * C2 / η ≤ log (N : ℝ) ^ ((1 : ℝ) / 3) := by
    have hc : 0 < 16 * C2 / η := by positivity
    calc 16 * C2 / η = ((16 * C2 / η) ^ (3 : ℕ) : ℝ) ^ ((1 : ℝ) / 3) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hc.le,
            show (((3 : ℕ) : ℝ) * (1 / 3)) = 1 by norm_num, Real.rpow_one]
      _ ≤ (log (N : ℝ)) ^ ((1 : ℝ) / 3) := Real.rpow_le_rpow (by positivity) hL3 (by norm_num)
  have herr1 : C2 * ((Nat.primeCounting N : ℝ) * V) / log N ^ ((1 : ℝ) / 3) ≤
      η / 8 * ((N : ℝ) / log N) * V := by
    have h1 : C2 * ((Nat.primeCounting N : ℝ) * V) / log N ^ ((1 : ℝ) / 3) ≤
        C2 * (2 * (N : ℝ) / log N * V) / log N ^ ((1 : ℝ) / 3) := by
      apply div_le_div_of_nonneg_right _ hL13pos.le
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hPup hVpos.le) hC2.le
    have hcoef : 2 * C2 ≤ η / 8 * log N ^ ((1 : ℝ) / 3) := by
      have hm := mul_le_mul_of_nonneg_left hL13 (by positivity : (0 : ℝ) ≤ η / 8)
      have he : η / 8 * (16 * C2 / η) = 2 * C2 := by
        field_simp
        norm_num
      rwa [he] at hm
    have h2 : C2 * (2 * (N : ℝ) / log N * V) / log N ^ ((1 : ℝ) / 3) ≤
        η / 8 * ((N : ℝ) / log N) * V := by
      rw [div_le_iff₀ hL13pos]
      have hnn : 0 ≤ (N : ℝ) / log N * V := by positivity
      have hA : C2 * (2 * (N : ℝ) / log N * V) = 2 * C2 * ((N : ℝ) / log N * V) := by ring
      have hB : η / 8 * ((N : ℝ) / log N) * V * log N ^ ((1 : ℝ) / 3) =
          (η / 8 * log N ^ ((1 : ℝ) / 3)) * ((N : ℝ) / log N * V) := by ring
      rw [hA, hB]
      exact mul_le_mul_of_nonneg_right hcoef hnn
    linarith
  have herr2 : (∑ d ∈ (∏ p ∈ (range N).filter (fun p : ℕ => p.Prime ∧ 2 < p ∧
            (p : ℝ) < (N : ℝ) ^ ((1 : ℝ) / 8) ∧ ¬ p ∣ N), p).divisors.filter
          (fun d : ℕ => (d : ℝ) < √(N : ℝ) / log N ^ B'),
        |(#((range N).filter (fun p => p.Prime ∧ ¬ p ∣ N ∧ d ∣ N - p)) : ℝ)
          - (Nat.primeCounting N : ℝ) / (d.totient : ℝ)|) ≤
      η / 8 * ((N : ℝ) / log N) * V := by
    have hCpos : 0 < C := hC
    have hCL : C / log N ^ 2 ≤ η / 8 * (1 / (250 * log N)) := by
      rw [div_le_iff₀ hL2pos]
      have heq : η / 8 * (1 / (250 * log N)) * log N ^ 2 = η / 2000 * log N := by
        field_simp
        ring
      have h2000 : 2000 * C ≤ log N * η := by
        have h := (div_le_iff₀ (by positivity : (0 : ℝ) < η)).mp hL2
        linarith
      have hgoal : C ≤ η / 8 * (1 / (250 * log N)) * log N ^ 2 := by
        rw [heq]
        nlinarith [h2000, hη]
      exact hgoal
    have hstep1 : C * N / log N ^ 3 = (C / log N ^ 2) * ((N : ℝ) / log N) := by
      field_simp
    have hstep2 : (C / log N ^ 2) * ((N : ℝ) / log N) ≤
        (η / 8 * (1 / (250 * log N))) * ((N : ℝ) / log N) :=
      mul_le_mul_of_nonneg_right hCL (by positivity)
    have hstep3 : (η / 8 * (1 / (250 * log N))) * ((N : ℝ) / log N) ≤
        η / 8 * ((N : ℝ) / log N) * V := by
      have hn : 0 ≤ η / 8 * ((N : ℝ) / log N) := by positivity
      have := mul_le_mul_of_nonneg_left hVlow hn
      calc (η / 8 * (1 / (250 * log N))) * ((N : ℝ) / log N)
          = (η / 8 * ((N : ℝ) / log N)) * (1 / (250 * log N)) := by ring
        _ ≤ (η / 8 * ((N : ℝ) / log N)) * V := this
    linarith
  have hPlow' : (1 - η / 8) * ((N : ℝ) / log N) ≤ (Nat.primeCounting N : ℝ) := by
    have h := hPlow
    rwa [mul_div_assoc] at h
  -- coefficient bookkeeping and the final assembly
  have hcoef2 : f4 - η / 4 ≤ (1 - η / 8) * (f4 - η / 8) := by
    nlinarith [mul_pos hη hη, hf4one, sq_nonneg η]
  have hchain : f4 - η ≤ f4 - η / 4 := by linarith
  have hposN : (0 : ℝ) ≤ (N : ℝ) / log N := by positivity
  have hfin1 : (f4 - η) * ((N : ℝ) / log N) * V ≤
      (f4 - η / 4) * ((N : ℝ) / log N) * V := by
    have h := mul_le_mul_of_nonneg_right hchain hposN
    exact mul_le_mul_of_nonneg_right h hVpos.le
  have hfin2 : (f4 - η / 4) * ((N : ℝ) / log N) * V ≤
      (1 - η / 8) * ((N : ℝ) / log N) * V * (f4 - η / 8) := by
    have hnn : (0 : ℝ) ≤ (N : ℝ) / log N * V := by positivity
    have e1 : (f4 - η / 4) * ((N : ℝ) / log N) * V =
        (f4 - η / 4) * ((N : ℝ) / log N * V) := by ring
    have e2 : (1 - η / 8) * ((N : ℝ) / log N) * V * (f4 - η / 8) =
        ((1 - η / 8) * (f4 - η / 8)) * ((N : ℝ) / log N * V) := by ring
    rw [e1, e2]
    exact mul_le_mul_of_nonneg_right hcoef2 hnn
  rcases lt_or_ge η (8 * f4) with hsmall | hbig
  · have hfnn : (0 : ℝ) ≤ f4 - η / 8 := by linarith
    have h1 : (1 - η / 8) * ((N : ℝ) / log N) * V ≤ (Nat.primeCounting N : ℝ) * V :=
      mul_le_mul_of_nonneg_right hPlow' hVpos.le
    have hmain1 : (1 - η / 8) * ((N : ℝ) / log N) * V * (f4 - η / 8) ≤
        (Nat.primeCounting N : ℝ) * V * Decomp1527a.fsieve
          (log (√(N : ℝ) / log N ^ B') / log ((N : ℝ) ^ ((1 : ℝ) / 8))) :=
      mul_le_mul h1 hfs hfnn (by positivity)
    linarith [hfin1, hfin2, hmain1, herr1, herr2, hSb]
  · have hle : f4 - η ≤ 0 := by linarith [hf4one]
    have hzero : (f4 - η) * ((N : ℝ) / log N) * V ≤ 0 := by
      have h := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hle hposN) hVpos.le
      simpa using h
    exact hzero.trans (Nat.cast_nonneg _)

/-- LEAF. Lower bound for `S(A, P(z))`, `z = N^{1/8}`: CONDITIONAL ON `LevelBV`, for every
`η > 0` and large even `N`, `S(A,P(z)) ≥ (2 log 3 − η) M(N)`. Apply `Decomp1527b.jr_lower` with
`X = π(N)`, `g(d) = 1/φ(d)` on `d ∣ P(z)`, `D = N^{1/2}/(log N)^B`, `s → 4`,
`f(4) = e^γ log 3/2` (`Decomp1527a.fsieve_four`, continuity), `mertens_twin 1/8`,
`card_A_dvd`, `remainder_of_levelBV`. BJS Theorem 44; Halberstam-Richert Theorem 11.1 proof.
Unit U-1527. -/
theorem SA_lower (h : LevelBV) :
    ∀ η : ℝ, 0 < η → ∃ N₀ : ℕ, ∀ N : ℕ, Even N → N₀ ≤ N →
      (2 * log 3 - η) * Mchen N ≤ SA N ((N : ℝ) ^ ((1 : ℝ) / 8)) := by
  intro η hη
  set δ : ℝ := min (1 / 40) (η / 40) with hδ
  have hδ0 : 0 < δ := lt_min (by norm_num) (by linarith)
  have hδ1 : δ ≤ 1 / 40 := min_le_left _ _
  have hδη : δ ≤ η / 40 := min_le_right _ _
  obtain ⟨N₁, hS⟩ := SA_sieve_lower h δ hδ0
  obtain ⟨N₂, hV⟩ := twinV_bounds (1 / 8) (by norm_num) (by norm_num) δ hδ0
  refine ⟨max (max N₁ N₂) 2, fun N he hN => ?_⟩
  have hN1 : N₁ ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hN
  have hN2 : N₂ ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hN
  have hN3 : 2 ≤ N := le_trans (le_max_right _ _) hN
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hlog : 0 < log (N : ℝ) := log_pos (by exact_mod_cast (show 1 < N by omega))
  have hu : 0 < U N := lt_of_lt_of_le (by norm_num) (U_ge N)
  have hs := hS N he hN1
  have hv := (hV N hN2).1
  set V := ∏ p ∈ (range N).filter (fun p : ℕ => p.Prime ∧ 2 < p ∧
            (p : ℝ) < (N : ℝ) ^ ((1 : ℝ) / 8) ∧ ¬ p ∣ N), (1 - 1 / ((p : ℝ) - 1))
  set E := exp eulerMascheroniConstant with hE
  have hE1 : 1 ≤ E := one_le_exp_gamma
  have hl3 : 1 < log (3 : ℝ) := by
    have := Real.log_two_gt_d9; have := Real.log_three_gt_d9; norm_num at *; linarith
  have hl3' : log (3 : ℝ) < 2 := by
    have := Real.log_three_lt_d9; norm_num at *; linarith
  have hf4 : Decomp1527a.fsieve 4 = E * log 3 / 2 := Decomp1527a.fsieve_four
  have hcoef : 0 ≤ (Decomp1527a.fsieve 4 - δ) * ((N : ℝ) / log N) := by
    apply mul_nonneg _ (div_nonneg hNpos.le hlog.le)
    rw [hf4]; nlinarith
  have h1 := mul_le_mul_of_nonneg_left hv hcoef
  set W : ℝ := U N * N / log N ^ 2 with hW
  have hWpos : 0 < W := by positivity
  have hrhs : (Decomp1527a.fsieve 4 - δ) * ((N : ℝ) / log N) *
      ((1 - δ) * U N / (1 / 8 * log N)) = 8 * (Decomp1527a.fsieve 4 - δ) * (1 - δ) * W := by
    rw [hW]; field_simp
  have hM : Mchen N = 2 * E * W := by
    unfold Mchen; rw [hW]; try ring
  have hc : (2 * log 3 - η) * (2 * E) ≤ 8 * (Decomp1527a.fsieve 4 - δ) * (1 - δ) := by
    rw [hf4]; nlinarith [mul_le_mul_of_nonneg_left hE1 hδ0.le, mul_le_mul_of_nonneg_left hδη (by linarith : (0:ℝ) ≤ E)]
  rw [hM]
  calc (2 * log 3 - η) * (2 * E * W) = ((2 * log 3 - η) * (2 * E)) * W := by ring
    _ ≤ (8 * (Decomp1527a.fsieve 4 - δ) * (1 - δ)) * W := mul_le_mul_of_nonneg_right hc hWpos.le
    _ = _ := hrhs.symm
    _ ≤ _ := h1
    _ ≤ _ := hs

private theorem s7_coprime_iff_sifted (N : ℕ) (hN : Even N) (hN1 : 1 ≤ N) (P : ℕ)
    (hP : P = ∏ p ∈ (range N).filter (fun p : ℕ => p.Prime ∧ 2 < p ∧
      (p : ℝ) < (N : ℝ) ^ ((1 : ℝ) / 8) ∧ ¬ p ∣ N), p) (p : ℕ) :
    Nat.Coprime P (N - p) ↔ SiftedBy N ((N : ℝ) ^ ((1 : ℝ) / 8)) (N - p) := by
  have hN1r : (1 : ℝ) ≤ N := by exact_mod_cast hN1
  have hzN : (N : ℝ) ^ ((1 : ℝ) / 8) ≤ N := by
    calc (N : ℝ) ^ ((1 : ℝ) / 8) ≤ (N : ℝ) ^ (1 : ℝ) :=
          rpow_le_rpow_of_exponent_le hN1r (by norm_num)
      _ = N := rpow_one _
  constructor
  · rintro h3 r hr hrz hrN hdvd
    have hrT : r ∈ (range N).filter (fun p : ℕ => p.Prime ∧ 2 < p ∧
        (p : ℝ) < (N : ℝ) ^ ((1 : ℝ) / 8) ∧ ¬ p ∣ N) := by
      refine mem_filter.mpr ⟨mem_range.mpr ?_, hr, ?_, hrz, hrN⟩
      · have : (r : ℝ) < N := lt_of_lt_of_le hrz hzN
        exact_mod_cast this
      · have h2r := hr.two_le
        rcases Nat.lt_or_ge 2 r with h | h
        · exact h
        · exfalso
          have hr2 : r = 2 := by omega
          subst hr2
          exact hrN (even_iff_two_dvd.mp hN)
    rw [hP] at h3
    have h4 := Nat.coprime_prod_left_iff.mp h3 r hrT
    exact (Nat.Prime.coprime_iff_not_dvd hr).mp h4 hdvd
  · intro h3
    rw [hP]
    apply Nat.coprime_prod_left_iff.mpr
    intro r hr
    obtain ⟨-, hr1, -, hr3, hr4⟩ := mem_filter.mp hr
    exact (Nat.Prime.coprime_iff_not_dvd hr1).mpr (h3 r hr1 hr3 hr4)

/-- The sieve problem for `A_q = {N - p : p < N prime, q ∤ N, q ∣ N - p}`, with mass
`X_q = π(N)/φ(q)`, density `g(d) = 1/φ(d)` and remainders
`r_d = #A_{q,d} - π(N)/(φ(q)φ(d))`. BJS p. 44 equations 146 and 147. -/
private theorem s7_aq_instance (N : ℕ) (hN : Even N) (hN1 : 1 ≤ N) (q : ℕ)
    (hq : q.Prime) (hqN : ¬ q ∣ N) (P : ℕ)
    (hP : P = ∏ p ∈ (range N).filter (fun p : ℕ => p.Prime ∧ 2 < p ∧
      (p : ℝ) < (N : ℝ) ^ ((1 : ℝ) / 8) ∧ ¬ p ∣ N), p) :
    ∃ s : BoundingSieve, s.prodPrimes = P ∧
      s.totalMass = (Nat.primeCounting N : ℝ) / (q.totient : ℝ) ∧
      (∀ p ∈ s.prodPrimes.primeFactors, s.nu p = 1 / ((p : ℝ) - 1)) ∧
      s.siftedSum = (SAq N ((N : ℝ) ^ ((1 : ℝ) / 8)) q : ℝ) ∧
      ∀ d ∈ s.prodPrimes.divisors, s.rem d =
        (#((range N).filter (fun p => p.Prime ∧ ¬ p ∣ N ∧ q ∣ N - p ∧ d ∣ N - p)) : ℝ)
          - (Nat.primeCounting N : ℝ) / (q.totient : ℝ) / (d.totient : ℝ) := by
  classical
  have hpf : P.primeFactors = (range N).filter (fun p : ℕ => p.Prime ∧ 2 < p ∧
      (p : ℝ) < (N : ℝ) ^ ((1 : ℝ) / 8) ∧ ¬ p ∣ N) := by
    rw [hP]
    exact Nat.primeFactors_prod (fun p hp => (mem_filter.mp hp).2.1)
  have hsq : Squarefree P := by
    rw [hP]
    apply Finset.squarefree_prod_of_pairwise_isCoprime
    · intro p hp q' hq' hpq
      exact Nat.coprime_iff_isRelPrime.mp
        ((Nat.coprime_primes (mem_filter.mp hp).2.1 (mem_filter.mp hq').2.1).mpr hpq)
    · intro p hp; exact (mem_filter.mp hp).2.1.squarefree
  let nu : ArithmeticFunction ℝ := ⟨fun d => 1 / (d.totient : ℝ), by simp⟩
  have hnu : ∀ d, nu d = 1 / (d.totient : ℝ) := fun d => rfl
  have hnu_mult : nu.IsMultiplicative := by
    refine ⟨by rw [hnu]; simp, fun {m n} hmn => ?_⟩
    rw [hnu, hnu, hnu, Nat.totient_mul hmn]; push_cast; rw [one_div_mul_one_div]
  have hmemP : ∀ p, p.Prime → p ∣ P → 2 < p := by
    intro p hp hd
    have hmem : p ∈ P.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hd, hsq.ne_zero⟩
    rw [hpf] at hmem
    exact (mem_filter.mp hmem).2.2.1
  set Q := (range N).filter (fun p => p.Prime ∧ ¬ p ∣ N ∧ q ∣ N - p) with hQ
  have hinj : Set.InjOn (fun p => N - p) (Q : Set ℕ) := by
    intro p hp q' hq' h
    have h1 := mem_range.mp (mem_filter.mp hp).1
    have h2 := mem_range.mp (mem_filter.mp hq').1
    simp only at h
    omega
  have hqpos : (0 : ℝ) < (q.totient : ℝ) := by
    have := Nat.totient_pos.mpr hq.pos
    exact_mod_cast this
  refine ⟨BoundingSieve.mk (Q.image (fun p => N - p)) P hsq
      (fun _ => 1) (fun _ => zero_le_one) ((Nat.primeCounting N : ℝ) / (q.totient : ℝ))
      nu hnu_mult ?_ ?_, rfl, rfl, ?_, ?_, ?_⟩
  · intro p hp _
    rw [hnu]; have := Nat.totient_pos.mpr hp.pos; positivity
  · intro p hp hd
    have h2 := hmemP p hp hd
    rw [hnu, Nat.totient_prime hp]
    have h3 : (2 : ℝ) ≤ ((p - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ p - 1)
    rw [div_lt_one (by linarith)]; linarith
  · intro p hp
    have hp' := Nat.prime_of_mem_primeFactors hp
    show nu p = _
    rw [hnu, Nat.totient_prime hp', Nat.cast_sub hp'.one_le, Nat.cast_one]
  · show (∑ d ∈ Q.image (fun p => N - p), if Nat.Coprime P d then (1 : ℝ) else 0) = _
    rw [sum_image hinj, sum_boole, SAq]
    have hS : Q.filter (fun p => Nat.Coprime P (N - p)) =
        (idxA N ((N : ℝ) ^ ((1 : ℝ) / 8))).filter (fun p => q ∣ N - p) := by
      rw [hQ, idxA, filter_filter, filter_filter]
      apply Finset.filter_congr
      intro p _
      constructor
      · rintro ⟨⟨h1, h2, h3⟩, h4⟩
        exact ⟨⟨h1, h2, (s7_coprime_iff_sifted N hN hN1 P hP p).mp h4⟩, h3⟩
      · rintro ⟨⟨h1, h2, h3⟩, h4⟩
        exact ⟨⟨h1, h2, h4⟩, (s7_coprime_iff_sifted N hN hN1 P hP p).mpr h3⟩
    rw [hS]
  · intro d _
    show (∑ n ∈ Q.image (fun p => N - p), if d ∣ n then (1 : ℝ) else 0) -
        nu d * ((Nat.primeCounting N : ℝ) / (q.totient : ℝ)) = _
    rw [sum_image hinj, sum_boole, hnu, hQ, filter_filter]
    simp only [and_assoc]
    ring

/-- BJS p. 53 equation 171 for the middle-prime sieves: the remainder of the `A_q` sieve,
summed over the middle primes `q` and over the sieve divisors `d < D/q`, is `O(N / log³ N)` for
some level exponent `B`. Every modulus `q * d < D` is squarefree and coprime to `N`, and is
counted at most `ω(q d)` times, which `LevelBV` at `A = 3` absorbs. -/
private theorem s7_remainder_sum (h : LevelBV) :
    ∃ B C : ℝ, 0 < B ∧ 0 < C ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      (∑ q ∈ qSet N ((N : ℝ) ^ ((1 : ℝ) / 8)) ((N : ℝ) ^ ((1 : ℝ) / 3)),
        ∑ d ∈ (∏ p ∈ (range N).filter (fun p : ℕ => p.Prime ∧ 2 < p ∧
            (p : ℝ) < (N : ℝ) ^ ((1 : ℝ) / 8) ∧ ¬ p ∣ N), p).divisors.filter
            (fun d : ℕ => (d : ℝ) < √(N : ℝ) / log N ^ B / q),
          |(#((range N).filter (fun p => p.Prime ∧ ¬ p ∣ N ∧ q * d ∣ N - p)) : ℝ)
            - (Nat.primeCounting N : ℝ) / ((q * d).totient : ℝ)|)
        ≤ C * N / log N ^ 3 := by
  obtain ⟨B0, C0, hBV⟩ := h 3 (by norm_num)
  refine ⟨max B0 4, |C0| + 2, by positivity, by positivity, 3, fun N hN => ?_⟩
  have hNr : (3 : ℝ) ≤ N := by exact_mod_cast hN
  have hNpos : (0 : ℝ) < N := by linarith
  have hL1 : 1 ≤ log (N : ℝ) := by
    rw [← log_exp 1]
    exact log_le_log (exp_pos 1) (by have := exp_one_lt_d9; linarith)
  set L := log (N : ℝ) with hL
  have hLpos : 0 < L := by linarith
  set B : ℝ := max B0 4 with hBdef
  let a : ℕ → ℕ := fun q => if Nat.Coprime N q then N else 1
  have ha : ∀ q, Nat.Coprime (a q) q := by
    intro q; simp only [a]; split_ifs with hq
    · exact hq
    · exact Nat.coprime_one_left q
  have hBV' := hBV N (by omega) (fun _ => N) a (fun _ => le_rfl) ha
  have h3 : L ^ (3 : ℝ) = L ^ 3 := by exact_mod_cast Real.rpow_natCast L 3
  rw [h3] at hBV'
  set P : ℕ := ∏ p ∈ (range N).filter (fun p : ℕ => p.Prime ∧ 2 < p ∧
      (p : ℝ) < (N : ℝ) ^ ((1 : ℝ) / 8) ∧ ¬ p ∣ N), p with hPdef
  have hcop : Nat.Coprime P N := by
    rw [hPdef]
    apply Nat.Coprime.prod_left
    intro p hp
    have hp' := (mem_filter.mp hp).2
    exact (Nat.Prime.coprime_iff_not_dvd hp'.1).mpr hp'.2.2.2
  set z : ℝ := (N : ℝ) ^ ((1 : ℝ) / 8) with hz
  have hsmall : ∀ p : ℕ, p.Prime → p ∣ P → (p : ℝ) < z := by
    intro p hp hpd
    rw [hPdef] at hpd
    obtain ⟨r, hr, hpr⟩ := (Nat.Prime.prime hp).dvd_finset_prod_iff _ |>.mp hpd
    have hr' := (mem_filter.mp hr).2
    have : p = r := (Nat.prime_dvd_prime_iff_eq hp hr'.1).mp hpr
    subst this; exact hr'.2.2.1
  set D : ℝ := √(N : ℝ) / L ^ B with hDdef
  set S := ((qSet N z ((N : ℝ) ^ ((1 : ℝ) / 3))).sigma (fun q => P.divisors.filter
      (fun d : ℕ => (d : ℝ) < D / q))).image (fun x => x.1 * x.2) with hS
  have hrw : (∑ q ∈ qSet N ((N : ℝ) ^ ((1 : ℝ) / 8)) ((N : ℝ) ^ ((1 : ℝ) / 3)),
        ∑ d ∈ (∏ p ∈ (range N).filter (fun p : ℕ => p.Prime ∧ 2 < p ∧
            (p : ℝ) < (N : ℝ) ^ ((1 : ℝ) / 8) ∧ ¬ p ∣ N), p).divisors.filter
            (fun d : ℕ => (d : ℝ) < √(N : ℝ) / log N ^ B / q),
          |(#((range N).filter (fun p => p.Prime ∧ ¬ p ∣ N ∧ q * d ∣ N - p)) : ℝ)
            - (Nat.primeCounting N : ℝ) / ((q * d).totient : ℝ)|)
      = ∑ m ∈ S,
      |(#((range N).filter (fun p => p.Prime ∧ ¬ p ∣ N ∧ m ∣ N - p)) : ℝ)
        - (Nat.primeCounting N : ℝ) / (m.totient : ℝ)| := by
    rw [← hz, ← hPdef, ← hDdef, hS, Finset.sum_sigma', Finset.sum_image]
    intro x hx y hy hxy
    have hx' := mem_sigma.mp hx
    have hy' := mem_sigma.mp hy
    have hq1 := (mem_filter.mp hx'.1).2
    have hq2 := (mem_filter.mp hy'.1).2
    have hd2 := Nat.dvd_of_mem_divisors (mem_filter.mp hy'.2).1
    have hxy' : x.1 * x.2 = y.1 * y.2 := hxy
    have hdv : x.1 ∣ y.1 * y.2 := hxy' ▸ dvd_mul_right _ _
    have h1 : x.1 = y.1 := by
      rcases (Nat.Prime.dvd_mul hq1.1).mp hdv with h | h
      · exact (Nat.prime_dvd_prime_iff_eq hq1.1 hq2.1).mp h
      · exfalso
        have := hsmall _ hq1.1 (h.trans hd2)
        linarith [hq1.2.1]
    have h2 : x.2 = y.2 := by
      rw [h1] at hxy'
      exact Nat.eq_of_mul_eq_mul_left hq2.1.pos hxy'
    exact Sigma.ext h1 (heq_of_eq h2)
  have hmem : ∀ m ∈ S, 0 < m ∧ (m : ℝ) < D ∧ Nat.Coprime N m := by
    intro m hm
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hm
    have hx' := mem_sigma.mp hx
    have hq1 := (mem_filter.mp hx'.1).2
    obtain ⟨hd1, hd2⟩ := mem_filter.mp hx'.2
    have hdpos : 0 < x.2 := Nat.pos_of_mem_divisors hd1
    have hqpos : (0 : ℝ) < x.1 := by exact_mod_cast hq1.1.pos
    refine ⟨Nat.mul_pos hq1.1.pos hdpos, ?_, ?_⟩
    · push_cast
      have := (lt_div_iff₀ hqpos).mp hd2
      linarith
    · apply Nat.Coprime.mul_right
      · exact Nat.coprime_comm.mp ((Nat.Prime.coprime_iff_not_dvd hq1.1).mpr hq1.2.2)
      · exact Nat.Coprime.coprime_dvd_left (Nat.dvd_of_mem_divisors hd1) hcop
          |> Nat.coprime_comm.mp
  have hLB : L ^ B0 ≤ L ^ B := rpow_le_rpow_of_exponent_le hL1 (le_max_left _ _)
  have hsqrt : 0 ≤ √(N : ℝ) := Real.sqrt_nonneg _
  have hDle : D ≤ √(N : ℝ) / L ^ B0 :=
    div_le_div_of_nonneg_left hsqrt (rpow_pos_of_pos hLpos _) hLB
  have hSsub : S ⊆ Icc 1 ⌊√(N : ℝ) / L ^ B0⌋₊ := by
    intro d hd
    obtain ⟨hdpos, hd2, -⟩ := hmem d hd
    refine mem_Icc.mpr ⟨hdpos, Nat.le_floor ?_⟩
    linarith
  have hScard : (#S : ℝ) ≤ D := by
    have h1 : #S ≤ ⌊D⌋₊ := by
      have : S ⊆ Icc 1 ⌊D⌋₊ := by
        intro d hd
        obtain ⟨hdpos, hd2, -⟩ := hmem d hd
        exact mem_Icc.mpr ⟨hdpos, Nat.le_floor hd2.le⟩
      simpa using card_le_card this
    have hD0 : 0 ≤ D := by
      rw [hDdef]; exact div_nonneg (Real.sqrt_nonneg _) (rpow_pos_of_pos hLpos _).le
    calc (#S : ℝ) ≤ (⌊D⌋₊ : ℝ) := by exact_mod_cast h1
      _ ≤ _ := Nat.floor_le hD0
  -- prime divisors of `N`
  set E := (range (N + 1)).filter (fun p => p.Prime ∧ p ∣ N) with hE
  have hEsub : E ⊆ N.primeFactors := by
    intro p hp
    obtain ⟨-, hp1, hp2⟩ := mem_filter.mp hp
    exact Nat.mem_primeFactors.mpr ⟨hp1, hp2, by omega⟩
  have hEcard : (#E : ℝ) ≤ 2 * L := by
    have h2 : 2 ^ #N.primeFactors ≤ N := by
      calc 2 ^ #N.primeFactors = ∏ _p ∈ N.primeFactors, 2 := by simp
        _ ≤ ∏ p ∈ N.primeFactors, p :=
            Finset.prod_le_prod (fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le)
        _ ≤ N := Nat.le_of_dvd (by omega) (Nat.prod_primeFactors_dvd N)
    have h2r : (2 : ℝ) ^ #N.primeFactors ≤ N := by exact_mod_cast h2
    have hlog : (#N.primeFactors : ℝ) * log 2 ≤ L := by
      rw [← Real.log_pow]; exact log_le_log (by positivity) h2r
    have hl2 : (1 : ℝ) / 2 < log 2 := by have := Real.log_two_gt_d9; linarith
    have hc : (#E : ℝ) ≤ #N.primeFactors := by exact_mod_cast card_le_card hEsub
    nlinarith
  -- termwise comparison with the arithmetic-progression count
  have hterm : ∀ d ∈ S,
      |(#((range N).filter (fun p => p.Prime ∧ ¬ p ∣ N ∧ d ∣ N - p)) : ℝ)
        - (Nat.primeCounting N : ℝ) / (d.totient : ℝ)| ≤
      |(primesAP N d (a d) : ℝ) - (Nat.primeCounting N : ℝ) / (d.totient : ℝ)| + 2 * L := by
    intro d hd
    have hdcop : Nat.Coprime N d := (hmem d hd).2.2
    have had : a d = N := by
      show (if N.Coprime d then N else 1) = N
      exact if_pos hdcop
    rw [had]
    set Ad := (range N).filter (fun p => p.Prime ∧ ¬ p ∣ N ∧ d ∣ N - p)
    set AP := (range (N + 1)).filter (fun p => p.Prime ∧ p % d = N % d)
    have hAP : primesAP N d N = #AP := rfl
    have hsub1 : Ad ⊆ AP := by
      intro p hp
      obtain ⟨hp0, hp1, -, hp3⟩ := mem_filter.mp hp
      have hpN : p < N := mem_range.mp hp0
      refine mem_filter.mpr ⟨mem_range.mpr (by omega), hp1, ?_⟩
      exact ((Nat.modEq_iff_dvd' hpN.le).mpr hp3)
    have hsub2 : AP ⊆ Ad ∪ E := by
      intro p hp
      obtain ⟨hp0, hp1, hp3⟩ := mem_filter.mp hp
      have hpN : p ≤ N := Nat.lt_succ_iff.mp (mem_range.mp hp0)
      by_cases hpd : p ∣ N
      · exact mem_union_right _ (mem_filter.mpr ⟨hp0, hp1, hpd⟩)
      · have hpN' : p < N := lt_of_le_of_ne hpN (fun h => hpd (h ▸ dvd_rfl))
        exact mem_union_left _ (mem_filter.mpr ⟨mem_range.mpr hpN', hp1, hpd,
          (Nat.modEq_iff_dvd' hpN).mp hp3⟩)
    have c1 : (#Ad : ℝ) ≤ #AP := by exact_mod_cast card_le_card hsub1
    have c2 : (#AP : ℝ) ≤ #Ad + #E := by
      exact_mod_cast (card_le_card hsub2).trans (card_union_le _ _)
    rw [hAP]
    have hdiff : |(#Ad : ℝ) - #AP| ≤ #E := by
      rw [abs_sub_le_iff]; constructor <;> linarith [(Nat.cast_nonneg (#E) : (0:ℝ) ≤ #E)]
    have := abs_sub_le (#Ad : ℝ) (#AP) ((Nat.primeCounting N : ℝ) / (d.totient : ℝ))
    linarith
  have hsum1 : (∑ q ∈ qSet N ((N : ℝ) ^ ((1 : ℝ) / 8)) ((N : ℝ) ^ ((1 : ℝ) / 3)),
        ∑ d ∈ (∏ p ∈ (range N).filter (fun p : ℕ => p.Prime ∧ 2 < p ∧
            (p : ℝ) < (N : ℝ) ^ ((1 : ℝ) / 8) ∧ ¬ p ∣ N), p).divisors.filter
            (fun d : ℕ => (d : ℝ) < √(N : ℝ) / log N ^ B / q),
          |(#((range N).filter (fun p => p.Prime ∧ ¬ p ∣ N ∧ q * d ∣ N - p)) : ℝ)
            - (Nat.primeCounting N : ℝ) / ((q * d).totient : ℝ)|) ≤
      ∑ d ∈ S, (|(primesAP N d (a d) : ℝ) - (Nat.primeCounting N : ℝ) / (d.totient : ℝ)|
        + 2 * L) := by
    rw [hrw]; exact sum_le_sum hterm
  rw [sum_add_distrib, sum_const, nsmul_eq_mul] at hsum1
  have hsum2 : ∑ d ∈ S, |(primesAP N d (a d) : ℝ) - (Nat.primeCounting N : ℝ) / (d.totient : ℝ)|
      ≤ C0 * N / L ^ 3 :=
    (sum_le_sum_of_subset_of_nonneg hSsub (fun _ _ _ => abs_nonneg _)).trans hBV'
  have hL3 : 0 < L ^ 3 := by positivity
  have hD2 : D * (2 * L) ≤ 2 * N / L ^ 3 := by
    have hLBpos : 0 < L ^ B := rpow_pos_of_pos hLpos _
    have hsq : √(N : ℝ) ≤ N := Real.sqrt_le_iff.mpr ⟨hNpos.le, by nlinarith⟩
    rw [hDdef, div_mul_eq_mul_div, div_le_div_iff₀ hLBpos hL3]
    have h4B : L ^ (4 : ℕ) ≤ L ^ B := by
      rw [← Real.rpow_natCast]; exact rpow_le_rpow_of_exponent_le hL1 (by simp [hBdef])
    calc √(N : ℝ) * (2 * L) * L ^ 3 = 2 * √(N : ℝ) * L ^ 4 := by ring
      _ ≤ 2 * N * L ^ B := by
          have h1 : (2 : ℝ) * √(N : ℝ) ≤ 2 * N := by linarith
          have h2 : (0 : ℝ) ≤ 2 * √(N : ℝ) := by positivity
          calc 2 * √(N : ℝ) * L ^ 4 ≤ 2 * √(N : ℝ) * L ^ B :=
                mul_le_mul_of_nonneg_left h4B h2
            _ ≤ 2 * N * L ^ B := by
                have := mul_le_mul_of_nonneg_right h1 (rpow_pos_of_pos hLpos B).le
                linarith
  have hSL : (#S : ℝ) * (2 * L) ≤ D * (2 * L) :=
    mul_le_mul_of_nonneg_right hScard (by linarith)
  calc (∑ q ∈ qSet N ((N : ℝ) ^ ((1 : ℝ) / 8)) ((N : ℝ) ^ ((1 : ℝ) / 3)),
        ∑ d ∈ (∏ p ∈ (range N).filter (fun p : ℕ => p.Prime ∧ 2 < p ∧
            (p : ℝ) < (N : ℝ) ^ ((1 : ℝ) / 8) ∧ ¬ p ∣ N), p).divisors.filter
            (fun d : ℕ => (d : ℝ) < √(N : ℝ) / log N ^ B / q),
          |(#((range N).filter (fun p => p.Prime ∧ ¬ p ∣ N ∧ q * d ∣ N - p)) : ℝ)
            - (Nat.primeCounting N : ℝ) / ((q * d).totient : ℝ)|)
      ≤ (∑ d ∈ S, |(primesAP N d (a d) : ℝ) - (Nat.primeCounting N : ℝ) / (d.totient : ℝ)|)
        + (#S : ℝ) * (2 * L) := by linarith
    _ ≤ C0 * N / L ^ 3 + 2 * N / L ^ 3 := by linarith
    _ ≤ (|C0| + 2) * N / L ^ 3 := by
        have heq : C0 * N / L ^ 3 + 2 * N / L ^ 3 = (C0 + 2) * N / L ^ 3 := by
          rw [← add_div]; congr 1; ring
        rw [heq]
        apply div_le_div_of_nonneg_right _ hL3.le
        apply mul_le_mul_of_nonneg_right _ hNpos.le
        linarith [le_abs_self C0]

/-- BJS pp. 52 to 53 equations 164 to 170 for one middle prime `q`: the upper linear sieve
(BJS Theorem 50) applied to `A_q` at `z = N^{1/8}`, level `D/q`, mass `π(N)/φ(q)` and density
`1/φ`, before the Mertens step. From `Decomp1527b.jr_upper` through `s7_aq_instance`. -/
private theorem s7_upper_application (B : ℝ) (hB : 0 < B) :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ N : ℕ, Even N → N₀ ≤ N → ∀ q : ℕ, q.Prime → ¬ q ∣ N →
      (N : ℝ) ^ ((1 : ℝ) / 8) ≤ (q : ℝ) → (q : ℝ) < (N : ℝ) ^ ((1 : ℝ) / 3) →
      (SAq N ((N : ℝ) ^ ((1 : ℝ) / 8)) q : ℝ)
        ≤ (Nat.primeCounting N : ℝ) / (q.totient : ℝ) *
          (∏ p ∈ (range N).filter (fun p : ℕ => p.Prime ∧ 2 < p ∧
              (p : ℝ) < (N : ℝ) ^ ((1 : ℝ) / 8) ∧ ¬ p ∣ N), (1 - 1 / ((p : ℝ) - 1))) *
          (Decomp1527a.Fsieve (log (√(N : ℝ) / log N ^ B / q) / log ((N : ℝ) ^ ((1 : ℝ) / 8)))
            + C * log (√(N : ℝ) / log N ^ B / q) ^ (-(1 / 3 : ℝ)))
        + ∑ d ∈ (∏ p ∈ (range N).filter (fun p : ℕ => p.Prime ∧ 2 < p ∧
              (p : ℝ) < (N : ℝ) ^ ((1 : ℝ) / 8) ∧ ¬ p ∣ N), p).divisors.filter
              (fun d : ℕ => (d : ℝ) < √(N : ℝ) / log N ^ B / q),
            |(#((range N).filter (fun p => p.Prime ∧ ¬ p ∣ N ∧ q * d ∣ N - p)) : ℝ)
              - (Nat.primeCounting N : ℝ) / ((q * d).totient : ℝ)| := by
  obtain ⟨K, hK, hden⟩ := s3_linearDensity
  obtain ⟨C, hC, hjr⟩ := Decomp1527b.jr_upper K hK
  obtain ⟨K2, hK2, hlog⟩ := LeanLab.PNTPort.BV.log_rpow_le_rpow B (1 / 48) (by norm_num)
  refine ⟨C, hC, max (max ⌈K2 ^ (48 : ℕ)⌉₊ 4096) 3,
    fun N hEven hN q hq hqN hzq hqy => ?_⟩
  simp only [max_le_iff] at hN
  obtain ⟨⟨hNK, hN4096⟩, hN3⟩ := hN
  have hNr : (4096 : ℝ) ≤ N := by exact_mod_cast hN4096
  have hN0 : (0 : ℝ) < N := by linarith
  have hL1 : 1 ≤ log (N : ℝ) := by
    rw [← log_exp 1]
    exact log_le_log (exp_pos 1) (by have := exp_one_lt_d9; linarith)
  have hLpos : 0 < log (N : ℝ) := by linarith
  set z : ℝ := (N : ℝ) ^ ((1 : ℝ) / 8) with hz
  set D : ℝ := √(N : ℝ) / log N ^ B with hDdef
  set Dq : ℝ := D / q with hDq
  set P : ℕ := ∏ p ∈ (range N).filter (fun p : ℕ => p.Prime ∧ 2 < p ∧
      (p : ℝ) < (N : ℝ) ^ ((1 : ℝ) / 8) ∧ ¬ p ∣ N), p with hPdef
  set V : ℝ := ∏ p ∈ (range N).filter (fun p : ℕ => p.Prime ∧ 2 < p ∧
      (p : ℝ) < (N : ℝ) ^ ((1 : ℝ) / 8) ∧ ¬ p ∣ N), (1 - 1 / ((p : ℝ) - 1)) with hVdef
  have hz2 : 2 ≤ z := by
    rw [hz, show (2 : ℝ) = (256 : ℝ) ^ ((1 : ℝ) / 8) by
      rw [show (256 : ℝ) = 2 ^ (8 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
      norm_num]
    exact Real.rpow_le_rpow (by norm_num) (by linarith) (by norm_num)
  have hzpos : 0 < z := Real.rpow_pos_of_pos hN0 _
  have hqpos : (0 : ℝ) < q := by exact_mod_cast hq.pos
  have hLBpos : 0 < log (N : ℝ) ^ B := Real.rpow_pos_of_pos hLpos B
  have hLB1 : 1 ≤ log (N : ℝ) ^ B := Real.one_le_rpow hL1 hB.le
  have hK48 : K2 ^ (48 : ℕ) ≤ (N : ℝ) := by
    have := Nat.ceil_le.mp hNK
    exact le_trans this (by exact_mod_cast le_rfl)
  have hKle : K2 ≤ (N : ℝ) ^ ((1 : ℝ) / 48) := by
    have hroot : ((K2 ^ (48 : ℕ) : ℝ)) ^ ((1 : ℝ) / 48) = K2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hK2.le]
      norm_num
    rw [← hroot]
    exact Real.rpow_le_rpow (by positivity) hK48 (by norm_num)
  have hlogB : log (N : ℝ) ^ B ≤ (N : ℝ) ^ ((1 : ℝ) / 24) := by
    have h1 : log (N : ℝ) ^ B ≤ K2 * (N : ℝ) ^ ((1 : ℝ) / 48) := hlog (N : ℝ) (by linarith)
    have h2 : K2 * (N : ℝ) ^ ((1 : ℝ) / 48) ≤
        (N : ℝ) ^ ((1 : ℝ) / 48) * (N : ℝ) ^ ((1 : ℝ) / 48) :=
      mul_le_mul_of_nonneg_right hKle (by positivity)
    have h3 : (N : ℝ) ^ ((1 : ℝ) / 48) * (N : ℝ) ^ ((1 : ℝ) / 48) =
        (N : ℝ) ^ ((1 : ℝ) / 24) := by
      rw [← Real.rpow_add hN0]
      norm_num
    rw [h3] at h2
    linarith
  have hDpos : 0 < D := by
    rw [hDdef]
    exact div_pos (Real.sqrt_pos.mpr hN0) hLBpos
  have hDqpos : 0 < Dq := by
    rw [hDq]
    exact div_pos hDpos hqpos
  -- `z ≤ D/q`
  have hzDq : z ≤ Dq := by
    rw [hz, hDq, hDdef, div_div]
    rw [le_div_iff₀ (by positivity : (0 : ℝ) < log N ^ B * q)]
    have hqle : (q : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 3) := le_of_lt hqy
    have hstep : (N : ℝ) ^ ((1 : ℝ) / 8) * (log (N : ℝ) ^ B * q) ≤
        (N : ℝ) ^ ((1 : ℝ) / 8) * ((N : ℝ) ^ ((1 : ℝ) / 24) * (N : ℝ) ^ ((1 : ℝ) / 3)) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact mul_le_mul hlogB hqle (by positivity) (by positivity)
    have he : (N : ℝ) ^ ((1 : ℝ) / 8) * ((N : ℝ) ^ ((1 : ℝ) / 24) * (N : ℝ) ^ ((1 : ℝ) / 3)) =
        (N : ℝ) ^ ((1 : ℝ) / 2) := by
      rw [← Real.rpow_add hN0, ← Real.rpow_add hN0]
      norm_num
    have hsq : (N : ℝ) ^ ((1 : ℝ) / 2) = √(N : ℝ) := (Real.sqrt_eq_rpow N).symm
    rw [he, hsq] at hstep
    exact hstep
  -- `D/q ≤ z^5`
  have hDqz : Dq ≤ z ^ 5 := by
    have h1 : Dq ≤ √(N : ℝ) := by
      rw [hDq, hDdef, div_div]
      rw [div_le_iff₀ (by positivity : (0 : ℝ) < log N ^ B * q)]
      have hone : (1 : ℝ) ≤ log (N : ℝ) ^ B * q := by
        have h := mul_le_mul hLB1 (show (1 : ℝ) ≤ (q : ℝ) by exact_mod_cast hq.one_le)
          (by norm_num) (by linarith)
        simpa using h
      calc √(N : ℝ) = √(N : ℝ) * 1 := by ring
        _ ≤ √(N : ℝ) * (log (N : ℝ) ^ B * q) :=
            mul_le_mul_of_nonneg_left hone (Real.sqrt_nonneg N)
    have h2 : √(N : ℝ) ≤ z ^ 5 := by
      have h5 : ((N : ℝ) ^ ((1 : ℝ) / 8)) ^ (5 : ℕ) = (N : ℝ) ^ ((5 : ℝ) / 8) := by
        rw [← Real.rpow_natCast ((N : ℝ) ^ ((1 : ℝ) / 8)) 5, ← Real.rpow_mul hN0.le]
        norm_num
      rw [hz, h5, Real.sqrt_eq_rpow]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
    exact h1.trans h2
  -- the sieve instance for `A_q`
  obtain ⟨s, hsP, hsX, hsnu, hsS, hsrem⟩ :=
    s7_aq_instance N hEven (by omega : 1 ≤ N) q hq hqN P hPdef
  have hprime : P.primeFactors = (range N).filter (fun p : ℕ => p.Prime ∧ 2 < p ∧
      (p : ℝ) < (N : ℝ) ^ ((1 : ℝ) / 8) ∧ ¬ p ∣ N) := by
    rw [hPdef]
    exact Nat.primeFactors_prod (fun p hp => (mem_filter.mp hp).2.1)
  have hPsmall : ∀ p ∈ s.prodPrimes.primeFactors, (p : ℝ) < z := by
    intro p hp
    rw [hsP, hprime] at hp
    exact (mem_filter.mp hp).2.2.2.1
  have hLD : Decomp1527b.LinearDensity s K := by
    intro w w' hw hww'
    have h := hden N P hPdef w w' hw hww'
    have hprod : ∏ p ∈ s.prodPrimes.primeFactors.filter
          (fun p : ℕ => w ≤ (p : ℝ) ∧ (p : ℝ) < w'), (1 - s.nu p)⁻¹ =
        ∏ p ∈ P.primeFactors.filter
          (fun p : ℕ => w ≤ (p : ℝ) ∧ (p : ℝ) < w'), (1 - 1 / ((p : ℝ) - 1))⁻¹ := by
      rw [hsP]
      apply Finset.prod_congr rfl
      intro p hp
      have hp' : p ∈ P.primeFactors := (mem_filter.mp hp).1
      have hp'' : p ∈ s.prodPrimes.primeFactors := by rw [hsP]; exact hp'
      rw [hsnu p hp'']
    rw [hprod]
    exact h
  have hXt : 0 ≤ s.totalMass := by
    rw [hsX]
    have : 0 < (q.totient : ℝ) := by
      have := Nat.totient_pos.mpr hq.pos
      exact_mod_cast this
    positivity
  have hmain := hjr s z Dq hz2 hzDq hDqz hPsmall hLD hXt
  have hVs : (∏ p ∈ s.prodPrimes.primeFactors, (1 - s.nu p)) = V := by
    have hsp : s.prodPrimes.primeFactors = (range N).filter (fun p : ℕ => p.Prime ∧ 2 < p ∧
        (p : ℝ) < (N : ℝ) ^ ((1 : ℝ) / 8) ∧ ¬ p ∣ N) := by
      rw [hsP]; exact hprime
    rw [hsp, hVdef]
    apply Finset.prod_congr rfl
    intro p hp
    have hp' : p ∈ s.prodPrimes.primeFactors := by rw [hsp]; exact hp
    rw [hsnu p hp']
  -- the remainder in the `q * d` form
  have hsmallP : ∀ p : ℕ, p.Prime → p ∣ P → (p : ℝ) < z := by
    intro p hp hpd
    rw [hPdef] at hpd
    obtain ⟨r, hr, hpr⟩ := (Nat.Prime.prime hp).dvd_finset_prod_iff _ |>.mp hpd
    have hr' := (mem_filter.mp hr).2
    have hpr' : p = r := (Nat.prime_dvd_prime_iff_eq hp hr'.1).mp hpr
    subst hpr'; exact hr'.2.2.1
  have hpq : ∀ d ∈ P.divisors.filter (fun d : ℕ => (d : ℝ) < Dq), Nat.Coprime q d := by
    intro d hd
    have hdP : d ∣ P := Nat.dvd_of_mem_divisors (mem_filter.mp hd).1
    refine (Nat.Prime.coprime_iff_not_dvd hq).mpr (fun hqd => ?_)
    exact absurd (hsmallP q hq (hqd.trans hdP)) (not_lt.mpr hzq)
  have hremc : (∑ d ∈ s.prodPrimes.divisors.filter (fun d : ℕ => (d : ℝ) < Dq),
        |s.rem d|)
      = ∑ d ∈ P.divisors.filter (fun d : ℕ => (d : ℝ) < Dq),
          |(#((range N).filter (fun p => p.Prime ∧ ¬ p ∣ N ∧ q * d ∣ N - p)) : ℝ)
            - (Nat.primeCounting N : ℝ) / ((q * d).totient : ℝ)| := by
    rw [← hsP]
    apply Finset.sum_congr rfl
    intro d hd
    rw [hsrem d (mem_filter.mp hd).1]
    have hpqd := hpq d (by rw [← hsP]; exact hd)
    have hsets : ((range N).filter (fun p => p.Prime ∧ ¬ p ∣ N ∧ q ∣ N - p ∧ d ∣ N - p))
        = ((range N).filter (fun p => p.Prime ∧ ¬ p ∣ N ∧ q * d ∣ N - p)) := by
      apply filter_congr
      intro p _
      constructor
      · rintro ⟨h1, h2, h3, h4⟩
        have h5 := hpqd.symm.mul_dvd_of_dvd_of_dvd h4 h3
        exact ⟨h1, h2, by simpa [mul_comm] using h5⟩
      · rintro ⟨h1, h2, h3⟩
        exact ⟨h1, h2, dvd_trans (dvd_mul_right q d) h3, dvd_trans (dvd_mul_left d q) h3⟩
    have hphi : (Nat.primeCounting N : ℝ) / (q.totient : ℝ) / (d.totient : ℝ)
        = (Nat.primeCounting N : ℝ) / ((q * d).totient : ℝ) := by
      have hdpos : 0 < d := Nat.pos_of_mem_divisors (mem_filter.mp hd).1
      have hqT : (0 : ℝ) < (q.totient : ℝ) := by
        have := Nat.totient_pos.mpr hq.pos
        exact_mod_cast this
      have hdT : (0 : ℝ) < (d.totient : ℝ) := by
        have := Nat.totient_pos.mpr hdpos
        exact_mod_cast this
      rw [Nat.totient_mul hpqd, Nat.cast_mul]
      field_simp
    rw [hsets, hphi]
  rw [hVs, hsX, hsS, hremc] at hmain
  rw [hVdef, hPdef, hDq, hDdef, hz] at hmain
  have hassoc : (Nat.primeCounting N : ℝ) / (q.totient : ℝ) *
      ((∏ p ∈ (range N).filter (fun p : ℕ => p.Prime ∧ 2 < p ∧
            (p : ℝ) < (N : ℝ) ^ ((1 : ℝ) / 8) ∧ ¬ p ∣ N), (1 - 1 / ((p : ℝ) - 1))) *
        (Decomp1527a.Fsieve (log (√(N : ℝ) / log N ^ B / q) / log ((N : ℝ) ^ ((1 : ℝ) / 8)))
          + C * log (√(N : ℝ) / log N ^ B / q) ^ (-(1 / 3 : ℝ)))) =
      (Nat.primeCounting N : ℝ) / (q.totient : ℝ) *
        (∏ p ∈ (range N).filter (fun p : ℕ => p.Prime ∧ 2 < p ∧
            (p : ℝ) < (N : ℝ) ^ ((1 : ℝ) / 8) ∧ ¬ p ∣ N), (1 - 1 / ((p : ℝ) - 1))) *
        (Decomp1527a.Fsieve (log (√(N : ℝ) / log N ^ B / q) / log ((N : ℝ) ^ ((1 : ℝ) / 8)))
          + C * log (√(N : ℝ) / log N ^ B / q) ^ (-(1 / 3 : ℝ))) := by ring
  linarith [hmain, hassoc]

/-- `π(N) ≤ (1 + δ) N / log N` eventually, from the PROVED `PrimeCount243`. -/
private theorem s7_pi_upper (δ : ℝ) (hδ : 0 < δ) : ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
    (Nat.primeCounting N : ℝ) ≤ (1 + δ) * (N : ℝ) / log N := by
  obtain ⟨X, hX⟩ := eventually_atTop.mp
    (p_pi_upper_real δ hδ)
  refine ⟨max ⌈X⌉₊ 4, fun N hN => ?_⟩
  have h1 : ⌈X⌉₊ ≤ N := le_trans (le_max_left _ _) hN
  have hNX : X ≤ (N : ℝ) := Nat.ceil_le.mp h1
  have h := hX (N : ℝ) hNX
  simpa using h

/-- `V_z(N) ≥ 1 / log N` eventually, from the PROVED two-sided `twinV_bounds` and `U_ge`. -/
private theorem s7_V_lower (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      (1 / 1000 : ℝ) / log N ≤
        ∏ p ∈ (range N).filter (fun p : ℕ => p.Prime ∧ 2 < p ∧
            (p : ℝ) < (N : ℝ) ^ ((1 : ℝ) / 8) ∧ ¬ p ∣ N), (1 - 1 / ((p : ℝ) - 1)) := by
  obtain ⟨N₁, hV⟩ := twinV_bounds (1 / 8) (by norm_num) (by norm_num) δ hδ0
  refine ⟨max N₁ 2, fun N hN => ?_⟩
  have hN2 : 2 ≤ N := le_trans (le_max_right _ _) hN
  have hN1r : (1 : ℝ) < N := by exact_mod_cast (by omega : 1 < N)
  have hlog : 0 < log (N : ℝ) := log_pos hN1r
  have h1 := (hV N (le_trans (le_max_left _ _) hN)).1
  have h2 : (1 / 1000 : ℝ) ≤ U N := U_ge N
  have h3 : (1 / 2 : ℝ) * (1 / 1000) ≤ (1 - δ) * U N := by
    have h4 : (1 / 2 : ℝ) ≤ 1 - δ := by linarith
    have h5 := mul_le_mul h4 h2 (by norm_num) (by linarith)
    norm_num at h5 ⊢
    linarith
  have h4 : (1 - δ) * U N / (1 / 8 * log N) =
      8 * ((1 - δ) * U N) / log N := by
    field_simp
  rw [h4] at h1
  have h5 : (1 / 250 : ℝ) / log (N : ℝ) ≤ 8 * ((1 - δ) * U N) / log (N : ℝ) := by
    apply div_le_div_of_nonneg_right _ hlog.le
    linarith
  have h6 : (1 / 1000 : ℝ) / log (N : ℝ) ≤ (1 / 250 : ℝ) / log (N : ℝ) :=
    div_le_div_of_nonneg_right (by norm_num) hlog.le
  linarith

/-- The middle-prime reciprocal sum over `[N^{1/8}, N^{1/3})` weighted by `1/(4 - 8 log q/log N)`
is bounded below by an absolute constant, from the PROVED two-sided `mertens2_block`. -/
private theorem s7_S_lower :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      (1 / 8 : ℝ) ≤
        ∑ q ∈ (range N).filter (fun q : ℕ => q.Prime ∧
            (N : ℝ) ^ ((1 : ℝ) / 8) ≤ (q : ℝ) ∧ (q : ℝ) < (N : ℝ) ^ ((1 : ℝ) / 3)),
          1 / (((q : ℝ) - 1) * (4 - 8 * log q / log N)) := by
  obtain ⟨X0, hX0⟩ := eventually_atTop.mp (tendsto_log_atTop.eventually_ge_atTop (1000 : ℝ))
  refine ⟨max ⌈X0⌉₊ 1000, fun N hN => ?_⟩
  have hN1000 : 1000 ≤ N := le_trans (le_max_right _ _) hN
  have hNr : (1000 : ℝ) ≤ N := by exact_mod_cast hN1000
  have hN0 : (0 : ℝ) < N := by linarith
  have hN1 : (1 : ℝ) ≤ N := by linarith
  have hNX0 : X0 ≤ (N : ℝ) := Nat.ceil_le.mp (le_trans (le_max_left _ _) hN)
  have hL1000 : 1000 ≤ log (N : ℝ) := hX0 (N : ℝ) hNX0
  have hLpos : 0 < log (N : ℝ) := by linarith
  set z : ℝ := (N : ℝ) ^ ((1 : ℝ) / 8) with hz
  set y : ℝ := (N : ℝ) ^ ((1 : ℝ) / 3) with hy
  have hzy : z ≤ y := by
    rw [hz, hy]
    exact Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)
  have hz2 : 2 ≤ z := by
    rw [hz, show (2 : ℝ) = (256 : ℝ) ^ ((1 : ℝ) / 8) by
      rw [show (256 : ℝ) = 2 ^ (8 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
      norm_num]
    exact Real.rpow_le_rpow (by norm_num) (by linarith) (by norm_num)
  have hlogz : log z = log (N : ℝ) / 8 := by
    rw [hz, Real.log_rpow hN0]
    ring
  have hlogy : log y = log (N : ℝ) / 3 := by
    rw [hy, Real.log_rpow hN0]
    ring
  have hlogpos_z : 0 < log z := by rw [hlogz]; positivity
  have hlogpos_y : 0 < log y := by rw [hlogy]; positivity
  -- `log log y - log log z = log (8/3) ≥ 0.97`
  have hkey : log (log y) - log (log z) = log (8 / 3) := by
    have h := Real.log_div hlogpos_y.ne' hlogpos_z.ne'
    rw [← h, hlogy, hlogz]
    congr 1
    field_simp
  have h97 : (0.97 : ℝ) ≤ log (log y) - log (log z) := by
    rw [hkey]
    have h2 := Real.log_two_gt_d9
    have h3 := Real.log_three_lt_d9
    have e : log (8 / 3) = 3 * log 2 - log 3 := by
      rw [Real.log_div (by norm_num) (by norm_num), show (8 : ℝ) = 2 ^ 3 by norm_num,
        Real.log_pow]
      push_cast
      ring
    rw [e]
    linarith
  have h4small : 4 / log z ≤ 0.032 := by
    rw [div_le_iff₀ hlogpos_z, hlogz]
    nlinarith [hL1000]
  -- the Mertens block estimate on `(z, y]`
  set J := (Ioc ⌊z⌋₊ ⌊y⌋₊).filter Nat.Prime with hJdef
  have hm := LeanLab.AlmostPrimes.Decomp1528b.mertens2_block (y := z) (x := y) hz2 hzy
  have hm' := (abs_le.mp hm).1
  have hJsum : (0.6 : ℝ) ≤ ∑ p ∈ J, (1 : ℝ) / p := by linarith
  set FY := (range N).filter (fun q : ℕ => q.Prime ∧
      (N : ℝ) ^ ((1 : ℝ) / 8) ≤ (q : ℝ) ∧ (q : ℝ) < (N : ℝ) ^ ((1 : ℝ) / 3)) with hFY
  -- the primes of `J` below `y` lie in `FY`
  have hsubJ : ∀ p ∈ J.filter (fun p : ℕ => (p : ℝ) < y), p ∈ FY := by
    intro p hp
    obtain ⟨hp1, hp2⟩ := mem_filter.mp hp
    obtain ⟨hpJ, hpp⟩ := mem_filter.mp hp1
    obtain ⟨hpzlo, hpyhi⟩ := mem_Ioc.mp hpJ
    have hpz : z ≤ (p : ℝ) := by
      have h1 : z < (⌊z⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one z
      have h2 : ((⌊z⌋₊ : ℝ) + 1) ≤ (p : ℝ) := by
        have h3 : ⌊z⌋₊ + 1 ≤ p := hpzlo
        exact_mod_cast h3
      linarith
    have hpN : p < N := by
      have h1 : (p : ℝ) ≤ (⌊y⌋₊ : ℝ) := by exact_mod_cast hpyhi
      have h1' : (p : ℝ) ≤ y := le_trans h1 (Nat.floor_le (by linarith))
      have h2 : y ≤ (N : ℝ) := by
        rw [hy]
        calc (N : ℝ) ^ ((1 : ℝ) / 3) ≤ (N : ℝ) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)
          _ = N := Real.rpow_one _
      have hlt : (p : ℝ) < (N : ℝ) := lt_of_lt_of_le hp2 h2
      exact_mod_cast hlt
    exact mem_filter.mpr ⟨mem_range.mpr hpN, hpp, hpz, hp2⟩
  -- the primes of `J` below `y` include `Ioc (⌊z⌋) (⌊y⌋ - 1)`
  have hsubJ' : ∀ p ∈ (Ioc ⌊z⌋₊ (⌊y⌋₊ - 1)).filter Nat.Prime, (p : ℝ) < y := by
    intro p hp
    obtain ⟨hpJ, hpp⟩ := mem_filter.mp hp
    obtain ⟨-, hpyhi⟩ := mem_Ioc.mp hpJ
    have h3 : ((p : ℝ)) ≤ ((⌊y⌋₊ : ℝ) - 1) := by
      have h4 : p ≤ ⌊y⌋₊ - 1 := hpyhi
      have h5 : (1 : ℕ) ≤ ⌊y⌋₊ := by
        have h6 : (2 : ℝ) ≤ y := le_trans hz2 hzy
        exact Nat.le_floor (α := ℝ) (show ((1 : ℕ) : ℝ) ≤ y by push_cast; linarith)
      calc ((p : ℝ)) ≤ ((⌊y⌋₊ - 1 : ℕ) : ℝ) := by exact_mod_cast h4
        _ = ((⌊y⌋₊ : ℝ) - 1) := by push_cast [h5]; ring
    have h7 : ((⌊y⌋₊ : ℝ)) ≤ y := Nat.floor_le (by linarith)
    linarith
  have hsub' : ∀ p ∈ (Ioc ⌊z⌋₊ (⌊y⌋₊ - 1)).filter Nat.Prime, p ∈ FY := by
    intro p hp
    obtain ⟨hpJ, hpp⟩ := mem_filter.mp hp
    obtain ⟨hpzlo, hpyhi⟩ := mem_Ioc.mp hpJ
    have hpz : z ≤ (p : ℝ) := by
      have h1 : z < (⌊z⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one z
      have h2 : ((⌊z⌋₊ : ℝ) + 1) ≤ (p : ℝ) := by
        have h3 : ⌊z⌋₊ + 1 ≤ p := hpzlo
        exact_mod_cast h3
      linarith
    have hpy : (p : ℝ) < y := hsubJ' p hp
    have hpN : p < N := by
      have h2 : y ≤ (N : ℝ) := by
        rw [hy]
        calc (N : ℝ) ^ ((1 : ℝ) / 3) ≤ (N : ℝ) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)
          _ = N := Real.rpow_one _
      have hlt : (p : ℝ) < (N : ℝ) := lt_of_lt_of_le hpy h2
      exact_mod_cast hlt
    exact mem_filter.mpr ⟨mem_range.mpr hpN, hpp, hpz, hpy⟩
  -- dropping the single endpoint `⌊y⌋` from `J`
  have hy1 : (1 : ℕ) ≤ ⌊y⌋₊ := by
    have h6 : (2 : ℝ) ≤ y := le_trans hz2 hzy
    exact Nat.le_floor (α := ℝ) (show ((1 : ℕ) : ℝ) ≤ y by push_cast; linarith)
  have hsubIns : ∀ p ∈ J, p ∈ insert ⌊y⌋₊ ((Ioc ⌊z⌋₊ (⌊y⌋₊ - 1)).filter Nat.Prime) := by
    intro p hp
    obtain ⟨hpJ, hpp⟩ := mem_filter.mp hp
    obtain ⟨hpzlo, hpyhi⟩ := mem_Ioc.mp hpJ
    rw [mem_insert]
    by_cases hpe : p = ⌊y⌋₊
    · exact Or.inl hpe
    · refine Or.inr (mem_filter.mpr ⟨mem_Ioc.mpr ⟨hpzlo, ?_⟩, hpp⟩)
      omega
  have hnotmem : ⌊y⌋₊ ∉ (Ioc ⌊z⌋₊ (⌊y⌋₊ - 1)).filter Nat.Prime := by
    intro hmem
    have h4 : ⌊y⌋₊ ≤ ⌊y⌋₊ - 1 := (mem_Ioc.mp (mem_filter.mp hmem).1).2
    omega
  have hJle : ∑ p ∈ J, (1 : ℝ) / p ≤
      (1 : ℝ) / (⌊y⌋₊ : ℝ) + ∑ p ∈ (Ioc ⌊z⌋₊ (⌊y⌋₊ - 1)).filter Nat.Prime, (1 : ℝ) / p := by
    calc ∑ p ∈ J, (1 : ℝ) / p
        ≤ ∑ p ∈ insert ⌊y⌋₊ ((Ioc ⌊z⌋₊ (⌊y⌋₊ - 1)).filter Nat.Prime), (1 : ℝ) / p :=
          Finset.sum_le_sum_of_subset_of_nonneg hsubIns (fun _ _ _ => by positivity)
      _ = (1 : ℝ) / (⌊y⌋₊ : ℝ) +
            ∑ p ∈ (Ioc ⌊z⌋₊ (⌊y⌋₊ - 1)).filter Nat.Prime, (1 : ℝ) / p := by
          rw [sum_insert hnotmem]
  have hfloorInv : (1 : ℝ) / (⌊y⌋₊ : ℝ) ≤ 0.1 := by
    have h1 : (10 : ℝ) ≤ y := by
      rw [hy, show (10 : ℝ) = (1000 : ℝ) ^ ((1 : ℝ) / 3) by
        rw [show (1000 : ℝ) = 10 ^ (3 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
        norm_num]
      exact Real.rpow_le_rpow (by norm_num) hNr (by norm_num)
    have h10 : (10 : ℝ) ≤ (⌊y⌋₊ : ℝ) := by
      have h11 : (10 : ℕ) ≤ ⌊y⌋₊ := Nat.le_floor (α := ℝ) (show ((10 : ℕ) : ℝ) ≤ y by push_cast; exact h1)
      exact_mod_cast h11
    rw [div_le_iff₀ (by linarith)]
    linarith
  have hwithin : ∑ p ∈ (Ioc ⌊z⌋₊ (⌊y⌋₊ - 1)).filter Nat.Prime, (1 : ℝ) / p ≤
      ∑ q ∈ FY, (1 : ℝ) / q :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub' (fun _ _ _ => by positivity)
  have hFYsum : (0.6 : ℝ) ≤ ∑ q ∈ FY, (1 : ℝ) / q := by linarith
  -- the weighted sum is at least a quarter of the reciprocal sum
  have hpt : ∀ q ∈ FY, (1 / 4 : ℝ) * (1 / (q : ℝ)) ≤
      1 / (((q : ℝ) - 1) * (4 - 8 * log q / log N)) := by
    intro q hq
    obtain ⟨-, hqp, hzq, hqy⟩ := mem_filter.mp hq
    have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hqp.one_le
    have hq2 : (1 : ℝ) < (q : ℝ) := by
      have h3 := hqp.two_le
      exact_mod_cast (by omega : 1 < q)
    have hqm1 : (0 : ℝ) < (q : ℝ) - 1 := by linarith
    have hlq : log (q : ℝ) < log y := Real.log_lt_log (by linarith) hqy
    rw [hlogy] at hlq
    have hbeta_pos : 0 < 4 - 8 * log (q : ℝ) / log (N : ℝ) := by
      have h8 : 8 * log (q : ℝ) / log (N : ℝ) < 8 / 3 := by
        rw [div_lt_iff₀ hLpos]
        nlinarith
      linarith
    have hbeta_le : 4 - 8 * log (q : ℝ) / log (N : ℝ) ≤ 4 := by
      have h8 : 0 ≤ 8 * log (q : ℝ) / log (N : ℝ) :=
        div_nonneg (by positivity) hLpos.le
      linarith
    have h1 : (1 : ℝ) / (q : ℝ) ≤ 1 / ((q : ℝ) - 1) :=
      one_div_le_one_div_of_le (a := (q : ℝ) - 1) (b := (q : ℝ)) hqm1 (by linarith)
    have h2 : (1 / 4 : ℝ) ≤ 1 / (4 - 8 * log (q : ℝ) / log (N : ℝ)) := by
      rw [div_le_div_iff₀ (by norm_num) hbeta_pos]
      linarith
    have h3 : (1 / (q : ℝ)) * (1 / 4) ≤
        (1 / ((q : ℝ) - 1)) * (1 / (4 - 8 * log (q : ℝ) / log (N : ℝ))) :=
      mul_le_mul h1 h2 (by norm_num) (by positivity)
    have e : (1 / ((q : ℝ) - 1)) * (1 / (4 - 8 * log (q : ℝ) / log (N : ℝ))) =
        1 / (((q : ℝ) - 1) * (4 - 8 * log (q : ℝ) / log (N : ℝ))) :=
      one_div_mul_one_div _ _
    rw [e] at h3
    calc (1 / 4 : ℝ) * (1 / (q : ℝ)) = (1 / (q : ℝ)) * (1 / 4) := by ring
      _ ≤ _ := h3
  have hsum_pt := Finset.sum_le_sum hpt
  rw [← Finset.mul_sum] at hsum_pt
  have hfin : (1 / 8 : ℝ) ≤ (1 / 4 : ℝ) * ∑ q ∈ FY, (1 : ℝ) / (q : ℝ) := by
    have h := mul_le_mul_of_nonneg_left hFYsum (by norm_num : (0:ℝ) ≤ 1/4)
    linarith
  exact hfin.trans hsum_pt


/-- `8 B log log N / log N ≤ 2 δ / 3` eventually. -/
private theorem s7_loglog_small (B : ℝ) (hB : 0 < B) (δ : ℝ) (hδ : 0 < δ) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      8 * B * log (log (N : ℝ)) / log (N : ℝ) ≤ 2 * δ / 3 := by
  obtain ⟨KL, hKL, hlogK⟩ := LeanLab.PNTPort.BV.log_rpow_le_rpow (1 : ℝ) (1 / 2) (by norm_num)
  have hc : (0 : ℝ) < 12 * B * KL / δ := by positivity
  have hthr : Tendsto (fun N : ℕ => log (N : ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp
    (hthr.eventually_ge_atTop (max 16 ((12 * B * KL / δ) ^ 2)))
  refine ⟨N₀, fun N hN => ?_⟩
  have h1 := hN₀ N hN
  have hL16 : (16 : ℝ) ≤ log (N : ℝ) := le_trans (le_max_left _ _) h1
  have hLpos : 0 < log (N : ℝ) := by linarith
  have hlogl : log (log (N : ℝ)) ≤ KL * log (N : ℝ) ^ ((1 : ℝ) / 2) := by
    have h4 := hlogK (log (N : ℝ)) (by linarith)
    rwa [Real.rpow_one] at h4
  have hsq : (12 * B * KL / δ) ≤ log (N : ℝ) ^ ((1 : ℝ) / 2) := by
    have h5 : (12 * B * KL / δ) ^ 2 ≤ log (N : ℝ) := le_trans (le_max_right _ _) h1
    calc (12 * B * KL / δ) = ((12 * B * KL / δ) ^ 2) ^ ((1 : ℝ) / 2) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hc.le]
          norm_num
      _ ≤ log (N : ℝ) ^ ((1 : ℝ) / 2) := Real.rpow_le_rpow (by positivity) h5 (by norm_num)
  have h6 : log (log (N : ℝ)) / log (N : ℝ) ≤ KL / log (N : ℝ) ^ ((1 : ℝ) / 2) := by
    have h7 : KL * log (N : ℝ) ^ ((1 : ℝ) / 2) / log (N : ℝ) =
        KL / log (N : ℝ) ^ ((1 : ℝ) / 2) := by
      have h8 : log (N : ℝ) ^ ((1 : ℝ) / 2) * log (N : ℝ) ^ ((1 : ℝ) / 2) = log (N : ℝ) := by
        rw [← Real.rpow_add hLpos]
        norm_num
      rw [div_eq_div_iff (ne_of_gt hLpos) (ne_of_gt (Real.rpow_pos_of_pos hLpos _)),
        mul_assoc, h8]
    calc log (log (N : ℝ)) / log (N : ℝ)
        ≤ KL * log (N : ℝ) ^ ((1 : ℝ) / 2) / log (N : ℝ) :=
          div_le_div_of_nonneg_right hlogl hLpos.le
      _ = KL / log (N : ℝ) ^ ((1 : ℝ) / 2) := h7
  have h9 : KL / log (N : ℝ) ^ ((1 : ℝ) / 2) ≤ KL / (12 * B * KL / δ) :=
    div_le_div_of_nonneg_left hKL.le hc hsq
  have h10 : KL / (12 * B * KL / δ) = δ / (12 * B) := by
    field_simp
  have h11 : 8 * B * (δ / (12 * B)) = 2 * δ / 3 := by
    field_simp
    ring
  calc 8 * B * log (log (N : ℝ)) / log (N : ℝ)
      = 8 * B * (log (log (N : ℝ)) / log (N : ℝ)) := by ring
    _ ≤ 8 * B * (KL / log (N : ℝ) ^ ((1 : ℝ) / 2)) := by
        apply mul_le_mul_of_nonneg_left h6 (by positivity)
    _ ≤ 8 * B * (KL / (12 * B * KL / δ)) := by
        apply mul_le_mul_of_nonneg_left h9 (by positivity)
    _ = 8 * B * (δ / (12 * B)) := by rw [h10]
    _ = 2 * δ / 3 := h11


/-- `B log log N ≤ log N / 24` eventually. -/
private theorem s7_BlogL_le (B : ℝ) (hB : 0 < B) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → B * log (log (N : ℝ)) ≤ log (N : ℝ) / 24 := by
  obtain ⟨KL, hKL, hlogK⟩ := LeanLab.PNTPort.BV.log_rpow_le_rpow (1 : ℝ) (1 / 2) (by norm_num)
  have hc : (0 : ℝ) < 24 * B * KL := by positivity
  have hthr : Tendsto (fun N : ℕ => log (N : ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp
    (hthr.eventually_ge_atTop (max 16 ((24 * B * KL) ^ 2)))
  refine ⟨N₀, fun N hN => ?_⟩
  have h1 := hN₀ N hN
  have hL16 : (16 : ℝ) ≤ log (N : ℝ) := le_trans (le_max_left _ _) h1
  have hLpos : 0 < log (N : ℝ) := by linarith
  have hlogl : log (log (N : ℝ)) ≤ KL * log (N : ℝ) ^ ((1 : ℝ) / 2) := by
    have h4 := hlogK (log (N : ℝ)) (by linarith)
    rwa [Real.rpow_one] at h4
  have hsq : (24 * B * KL) ≤ log (N : ℝ) ^ ((1 : ℝ) / 2) := by
    have h5 : (24 * B * KL) ^ 2 ≤ log (N : ℝ) := le_trans (le_max_right _ _) h1
    calc (24 * B * KL) = ((24 * B * KL) ^ 2) ^ ((1 : ℝ) / 2) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hc.le]
          norm_num
      _ ≤ log (N : ℝ) ^ ((1 : ℝ) / 2) := Real.rpow_le_rpow (by positivity) h5 (by norm_num)
  have hs2 : log (N : ℝ) ^ ((1 : ℝ) / 2) * log (N : ℝ) ^ ((1 : ℝ) / 2) = log (N : ℝ) := by
    rw [← Real.rpow_add hLpos]
    norm_num
  have h6 : KL * log (N : ℝ) ^ ((1 : ℝ) / 2) ≤ log (N : ℝ) / (24 * B) := by
    rw [le_div_iff₀ (by positivity : (0 : ℝ) < 24 * B)]
    have h7 : (24 * B * KL) * log (N : ℝ) ^ ((1 : ℝ) / 2) ≤ log (N : ℝ) := by
      calc (24 * B * KL) * log (N : ℝ) ^ ((1 : ℝ) / 2)
          ≤ log (N : ℝ) ^ ((1 : ℝ) / 2) * log (N : ℝ) ^ ((1 : ℝ) / 2) :=
            mul_le_mul_of_nonneg_right hsq (by positivity)
        _ = log (N : ℝ) := hs2
    nlinarith
  calc B * log (log (N : ℝ)) ≤ B * (KL * log (N : ℝ) ^ ((1 : ℝ) / 2)) :=
        mul_le_mul_of_nonneg_left hlogl hB.le
    _ = B * (KL * log (N : ℝ) ^ ((1 : ℝ) / 2)) := rfl
    _ ≤ B * (log (N : ℝ) / (24 * B)) := mul_le_mul_of_nonneg_left h6 hB.le
    _ = log (N : ℝ) / 24 := by field_simp

set_option maxHeartbeats 2000000

/-- LEAF: BJS Theorem 50, the upper linear sieve applied to each `A_q`, before the Mertens
step and before the prime sum is evaluated. Class HARD. CONDITIONAL ON `LevelBV`: for every
`η > 0` and large even `N`, `Σ_{z≤q<y, q∤N} S(A_q, P(z)) ≤ (2e^γ + η)(N / log N) V_{1/8}(N)
Σ_{N^{1/8}≤q<N^{1/3}} 1/((q - 1)(4 - 8 log q / log N))`, `z = N^{1/8}`, `y = N^{1/3}`.
Ingredients: `Decomp1527b.jr_upper` for `A_q` at level `D/q`, `X_q = π(N)/φ(q)`,
`s_q = log(D/q)/log z ∈ (4/3 - o(1), 3]` so `F(s_q) = 2e^γ/s_q`; the remainders summed over
`q` by `LevelBV` and Cauchy-Schwarz; the prime number theorem. -/
private theorem sumSAq_sieve_upper (h : LevelBV) :
    ∀ η : ℝ, 0 < η → ∃ N₀ : ℕ, ∀ N : ℕ, Even N → N₀ ≤ N →
      (sumSAq N ((N : ℝ) ^ ((1 : ℝ) / 8)) ((N : ℝ) ^ ((1 : ℝ) / 3)) : ℝ)
      ≤ (2 * exp eulerMascheroniConstant + η) * ((N : ℝ) / log N) *
        (∏ p ∈ (range N).filter (fun p : ℕ => p.Prime ∧ 2 < p ∧
            (p : ℝ) < (N : ℝ) ^ ((1 : ℝ) / 8) ∧ ¬ p ∣ N), (1 - 1 / ((p : ℝ) - 1))) *
        ∑ q ∈ (range N).filter (fun q : ℕ => q.Prime ∧ (N : ℝ) ^ ((1 : ℝ) / 8) ≤ q ∧
            (q : ℝ) < (N : ℝ) ^ ((1 : ℝ) / 3)),
          1 / (((q : ℝ) - 1) * (4 - 8 * log q / log N)) := by
  intro η hη
  set E : ℝ := exp eulerMascheroniConstant with hEdef
  have hEpos : 0 < E := by rw [hEdef]; positivity
  have hE1 : 1 ≤ E := by rw [hEdef]; exact one_le_exp_gamma
  set δ : ℝ := min (min (η / (100 * (E + 1))) (1 / 100)) (1 / 2) with hδdef
  have hδ0 : 0 < δ := by
    rw [hδdef]; exact lt_min (lt_min (by positivity) (by norm_num)) (by norm_num)
  have hδ1 : δ ≤ 1 / 2 := le_trans (min_le_right _ _) le_rfl
  have hδ2 : δ ≤ 1 / 100 := le_trans (min_le_left _ _) (min_le_right _ _)
  have hδη : δ ≤ η / (100 * (E + 1)) := le_trans (min_le_left _ _) (min_le_left _ _)
  obtain ⟨B, C2, hB, hC2, NR, hrem⟩ := s7_remainder_sum h
  obtain ⟨C1, hC1, NA, happ⟩ := s7_upper_application B hB
  obtain ⟨NP, hPi⟩ := s7_pi_upper δ hδ0
  obtain ⟨NV, hVlow⟩ := s7_V_lower δ hδ0 hδ1
  obtain ⟨NS, hSlow⟩ := s7_S_lower
  obtain ⟨NLg, hNLg⟩ := s7_loglog_small B hB δ hδ0
  obtain ⟨NBL, hNBL⟩ := s7_BlogL_le B hB
  have hexists : ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      (1000 : ℝ) ≤ log (N : ℝ) ∧ 24000 * C2 / η ≤ log (N : ℝ) ∧
      (24 * C1 * (1 + δ) / η) ^ 3 ≤ log (N : ℝ) := by
    have hthr : Tendsto (fun N : ℕ => log (N : ℝ)) atTop atTop :=
      tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
    obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (hthr.eventually_ge_atTop
      (max 1000 (max (24000 * C2 / η) ((24 * C1 * (1 + δ) / η) ^ 3))))
    refine ⟨N₀, fun N hN => ?_⟩
    have h := hN₀ N hN
    exact ⟨le_trans (le_max_left _ _) h,
      le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) h,
      le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) h⟩
  obtain ⟨NB, hNB⟩ := hexists
  refine ⟨NR + NA + NP + NV + NS + NLg + NBL + NB + 1000, fun N hEven hN => ?_⟩
  have hNR' : NR ≤ N := by omega
  have hNA' : NA ≤ N := by omega
  have hNP' : NP ≤ N := by omega
  have hNV' : NV ≤ N := by omega
  have hNS' : NS ≤ N := by omega
  have hNLg' : NLg ≤ N := by omega
  have hNBL' : NBL ≤ N := by omega
  have hNB' : NB ≤ N := by omega
  have hN1000 : 1000 ≤ N := by omega
  obtain ⟨hL1000, hLC2, hLC1⟩ := hNB N hNB'
  have hNr : (1000 : ℝ) ≤ N := by exact_mod_cast hN1000
  have hN0 : (0 : ℝ) < N := by linarith
  have hN1 : (1 : ℝ) ≤ N := by linarith
  have hLpos : 0 < log (N : ℝ) := by linarith
  set L : ℝ := log (N : ℝ) with hL
  have hLp : 0 < L := by rw [hL]; linarith
  have hL1 : 1 ≤ L := by rw [hL]; linarith
  set z : ℝ := (N : ℝ) ^ ((1 : ℝ) / 8) with hz
  set Y : ℝ := (N : ℝ) ^ ((1 : ℝ) / 3) with hY
  set V : ℝ := ∏ p ∈ (range N).filter (fun p : ℕ => p.Prime ∧ 2 < p ∧
      (p : ℝ) < (N : ℝ) ^ ((1 : ℝ) / 8) ∧ ¬ p ∣ N), (1 - 1 / ((p : ℝ) - 1)) with hVdef
  set Pb : ℕ := ∏ p ∈ (range N).filter (fun p : ℕ => p.Prime ∧ 2 < p ∧
      (p : ℝ) < (N : ℝ) ^ ((1 : ℝ) / 8) ∧ ¬ p ∣ N), p with hPbdef
  set FY : Finset ℕ := (range N).filter (fun q : ℕ => q.Prime ∧
      (N : ℝ) ^ ((1 : ℝ) / 8) ≤ (q : ℝ) ∧ (q : ℝ) < (N : ℝ) ^ ((1 : ℝ) / 3)) with hFY
  set S : ℝ := ∑ q ∈ FY, 1 / (((q : ℝ) - 1) * (4 - 8 * log q / log N)) with hS
  have hS8 : (1 / 8 : ℝ) ≤ S := hSlow N hNS'
  have hVpos : 0 < V := by
    rw [hVdef]
    apply prod_pos
    intro p hp
    obtain ⟨-, hp1, hp2, -⟩ := mem_filter.mp hp
    have h3 : (2 : ℝ) < (p : ℝ) := by exact_mod_cast hp2
    have h4 : (1 : ℝ) < (p : ℝ) - 1 := by linarith
    exact sub_pos.mpr ((div_lt_one (by linarith)).mpr (by linarith))
  have hV1 : (1 / 1000 : ℝ) / L ≤ V := by
    rw [hL]; exact hVlow N hNV'
  -- the sieve parameter
  have hsform : ∀ q : ℕ, 0 < (q : ℝ) →
      log (√(N : ℝ) / L ^ B / q) / log z =
        4 - 8 * log q / L - 8 * B * log L / L := by
    intro q hq
    have hlogz : log z = L / 8 := by
      rw [hz, hL, Real.log_rpow hN0]; ring
    have hLD : log (L ^ B) = B * log L := Real.log_rpow hLp B
    have hlogsqrt : log (√(N : ℝ)) = L / 2 := Real.log_sqrt hN0.le
    have hkey : log (√(N : ℝ) / L ^ B / q) = L / 2 - B * log L - log q := by
      rw [div_div, Real.log_div (by positivity) (by positivity),
        Real.log_mul (ne_of_gt (Real.rpow_pos_of_pos hLp B)) (ne_of_gt hq),
        hlogsqrt, hLD]
      ring
    rw [hkey, hlogz]
    field_simp
    try ring
  -- bounds on the sieve parameter `beta_q = 4 - 8 log q / L`
  have hbq : ∀ q : ℕ, q.Prime → z ≤ (q : ℝ) → (q : ℝ) < Y →
      (4 / 3 : ℝ) ≤ 4 - 8 * log q / L ∧ 4 - 8 * log q / L ≤ 4 := by
    intro q hq hzq hqy
    have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq.pos
    have hlq : log (q : ℝ) < L / 3 := by
      have h1 : log (q : ℝ) < log Y := Real.log_lt_log hqpos hqy
      rw [hY, Real.log_rpow hN0] at h1
      linarith
    have hlq2 : L / 8 ≤ log (q : ℝ) := by
      have h1 : log z ≤ log (q : ℝ) := Real.log_le_log (Real.rpow_pos_of_pos hN0 _) hzq
      rw [hz, Real.log_rpow hN0] at h1
      linarith
    have hlq0 : (0 : ℝ) ≤ log (q : ℝ) := by
      apply log_nonneg
      have h2 : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq.two_le
      linarith
    constructor
    · have h8 : 8 * log (q : ℝ) / L ≤ 8 / 3 := by
        rw [div_le_iff₀ hLp]; linarith
      linarith
    · have h8 : 0 ≤ 8 * log (q : ℝ) / L := div_nonneg (by positivity) hLp.le
      linarith
  -- `F(s_q) = 2 e^γ / beta_q`
  have hFq : ∀ q : ℕ, q.Prime → z ≤ (q : ℝ) → (q : ℝ) < Y →
      Decomp1527a.Fsieve (log (√(N : ℝ) / L ^ B / q) / log z) =
        2 * E / (4 - 8 * log q / L - 8 * B * log L / L) := by
    intro q hq hzq hqy
    obtain ⟨hb1, hb2⟩ := hbq q hq hzq hqy
    have hsform' := hsform q (by exact_mod_cast hq.pos)
    have hs3 : log (√(N : ℝ) / L ^ B / q) / log z ≤ 3 := by
      have hlq2 : L / 8 ≤ log (q : ℝ) := by
        have h1 : log z ≤ log (q : ℝ) := Real.log_le_log (Real.rpow_pos_of_pos hN0 _) hzq
        rw [hz, Real.log_rpow hN0] at h1
        linarith
      have h4 : 1 ≤ 8 * log (q : ℝ) / L := by
        rw [le_div_iff₀ hLp]
        linarith
      have h2 : (0 : ℝ) ≤ 8 * B * log L / L := by
        apply div_nonneg _ hLp.le
        exact mul_nonneg (mul_nonneg (by norm_num) hB.le) (log_nonneg hL1)
      rw [hsform']
      linarith
    rw [Decomp1527a.Fsieve, if_pos hs3, hsform', ← hEdef]
  -- the per-`q` upper bound
  have hper : ∀ q ∈ qSet N z Y, (SAq N z q : ℝ) ≤
      (Nat.primeCounting N : ℝ) / (q.totient : ℝ) * V *
          (Decomp1527a.Fsieve (log (√(N : ℝ) / L ^ B / q) / log z)
            + C1 * log (√(N : ℝ) / L ^ B / q) ^ (-(1 / 3 : ℝ)))
        + ∑ d ∈ Pb.divisors.filter (fun d : ℕ => (d : ℝ) < √(N : ℝ) / L ^ B / q),
            |(#((range N).filter (fun p => p.Prime ∧ ¬ p ∣ N ∧ q * d ∣ N - p)) : ℝ)
              - (Nat.primeCounting N : ℝ) / ((q * d).totient : ℝ)| := by
    intro q hq
    obtain ⟨hqmem, hqp, hzq, hqN⟩ := mem_filter.mp hq
    have hqy : (q : ℝ) < Y := Nat.lt_ceil.mp (mem_range.mp hqmem)
    exact happ N hEven hNA' q hqp hqN hzq hqy
  -- per-`q` main-term comparison
  have hperF : ∀ q ∈ qSet N z Y,
      (Nat.primeCounting N : ℝ) / (q.totient : ℝ) * V *
          Decomp1527a.Fsieve (log (√(N : ℝ) / L ^ B / q) / log z)
        ≤ (2 * E + η / 3) * ((N : ℝ) / L) * V *
            (1 / (((q : ℝ) - 1) * (4 - 8 * log q / L))) := by
    intro q hq
    obtain ⟨hqmem, hqp, hzq, hqN⟩ := mem_filter.mp hq
    have hqy : (q : ℝ) < Y := Nat.lt_ceil.mp (mem_range.mp hqmem)
    obtain ⟨hb1, hb2⟩ := hbq q hqp hzq hqy
    have hbeta : 0 < 4 - 8 * log q / L := by linarith
    have hqm1 : (0 : ℝ) < (q : ℝ) - 1 := by
      have h2 : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hqp.two_le
      linarith
    have hphiq : ((q.totient : ℕ) : ℝ) = (q : ℝ) - 1 := by
      rw [Nat.totient_prime hqp, Nat.cast_sub hqp.one_le, Nat.cast_one]
    have hF' := hFq q hqp hzq hqy
    rw [hF', hphiq]
    have hγ : 8 * B * log L / L ≤ 2 * δ / 3 := hNLg N hNLg'
    have hpos : 0 < 4 - 8 * log q / L - 8 * B * log L / L := by linarith
    have hsinv : (4 - 8 * log q / L - 8 * B * log L / L)⁻¹ ≤
        (1 + δ) * (4 - 8 * log q / L)⁻¹ := by
      have hlow : (4 - 8 * log q / L) / (1 + δ) ≤
          4 - 8 * log q / L - 8 * B * log L / L := by
        rw [div_le_iff₀ (by linarith : (0 : ℝ) < 1 + δ)]
        nlinarith
      calc (4 - 8 * log q / L - 8 * B * log L / L)⁻¹
          ≤ ((4 - 8 * log q / L) / (1 + δ))⁻¹ :=
            (inv_le_inv₀ hpos (by positivity)).mpr hlow
        _ = (1 + δ) * (4 - 8 * log q / L)⁻¹ := by
            rw [inv_div, div_eq_mul_inv]
    have hpi' : (Nat.primeCounting N : ℝ) ≤ (1 + δ) * ((N : ℝ) / L) := by
      have h9 := hPi N hNP'
      rw [← hL, mul_div_assoc] at h9
      exact h9
    have hcoef : 2 * E * ((1 + δ) * (1 + δ)) ≤ 2 * E + η / 3 := by
      have h3 : 0 ≤ δ * E := mul_nonneg hδ0.le hEpos.le
      have h4 : (0 : ℝ) < E + 1 := by linarith
      have h9 : δ * (E + 1) ≤ η / 100 := by
        have h10 := mul_le_mul_of_nonneg_right hδη (le_of_lt h4)
        have h11 : η / (100 * (E + 1)) * (E + 1) = η / 100 := by field_simp
        rw [h11] at h10
        exact h10
      have h12 : δ * E ≤ δ * (E + 1) := by nlinarith
      have h13 : 0 ≤ δ * δ := mul_nonneg hδ0.le hδ0.le
      nlinarith
    have hcan : (Nat.primeCounting N : ℝ) * (2 * E * (1 + δ)) ≤
        (2 * E + η / 3) * ((N : ℝ) / L) := by
      calc (Nat.primeCounting N : ℝ) * (2 * E * (1 + δ))
          ≤ ((1 + δ) * ((N : ℝ) / L)) * (2 * E * (1 + δ)) := by
              apply mul_le_mul_of_nonneg_right hpi' (by positivity)
        _ = ((N : ℝ) / L) * (2 * E * ((1 + δ) * (1 + δ))) := by ring
        _ ≤ ((N : ℝ) / L) * (2 * E + η / 3) := by
              apply mul_le_mul_of_nonneg_left hcoef (by positivity)
        _ = (2 * E + η / 3) * ((N : ℝ) / L) := by ring
    have hstep1 : (Nat.primeCounting N : ℝ) / ((q : ℝ) - 1) * V *
          (2 * E / (4 - 8 * log q / L - 8 * B * log L / L))
        ≤ (Nat.primeCounting N : ℝ) / ((q : ℝ) - 1) * V *
          (2 * E * ((1 + δ) * (4 - 8 * log q / L)⁻¹)) := by
      have hE2 : (0 : ℝ) ≤ (Nat.primeCounting N : ℝ) / ((q : ℝ) - 1) * V := by positivity
      refine mul_le_mul_of_nonneg_left ?_ hE2
      rw [div_eq_mul_inv, div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_left hsinv (by positivity)
    calc (Nat.primeCounting N : ℝ) / ((q : ℝ) - 1) * V *
          (2 * E / (4 - 8 * log q / L - 8 * B * log L / L))
        ≤ (Nat.primeCounting N : ℝ) / ((q : ℝ) - 1) * V *
          (2 * E * ((1 + δ) * (4 - 8 * log q / L)⁻¹)) := hstep1
      _ = (V / ((q : ℝ) - 1) / (4 - 8 * log q / L)) *
            ((Nat.primeCounting N : ℝ) * (2 * E * (1 + δ))) := by ring
      _ ≤ (V / ((q : ℝ) - 1) / (4 - 8 * log q / L)) *
            ((2 * E + η / 3) * ((N : ℝ) / L)) := by
          apply mul_le_mul_of_nonneg_left hcan
          positivity
      _ = (2 * E + η / 3) * ((N : ℝ) / L) * V *
            (1 / (((q : ℝ) - 1) * (4 - 8 * log q / L))) := by
          have hq1 : ((q : ℝ) - 1) ≠ 0 := ne_of_gt hqm1
          have hq2 : (4 - 8 * log q / L) ≠ 0 := ne_of_gt hbeta
          field_simp [hq1, hq2]
  -- per-`q` error-term comparison
  have hperE : ∀ q ∈ qSet N z Y,
      (Nat.primeCounting N : ℝ) / (q.totient : ℝ) * V *
          (C1 * log (√(N : ℝ) / L ^ B / q) ^ (-(1 / 3 : ℝ)))
        ≤ (η / 3) * ((N : ℝ) / L) * V *
            (1 / (((q : ℝ) - 1) * (4 - 8 * log q / L))) := by
    intro q hq
    obtain ⟨hqmem, hqp, hzq, hqN⟩ := mem_filter.mp hq
    have hqy : (q : ℝ) < Y := Nat.lt_ceil.mp (mem_range.mp hqmem)
    obtain ⟨hb1, hb2⟩ := hbq q hqp hzq hqy
    have hbeta : 0 < 4 - 8 * log q / L := by linarith
    have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hqp.pos
    have hlogDq : L / 8 ≤ log (√(N : ℝ) / L ^ B / q) := by
      have hBL : B * log L ≤ L / 24 := hNBL N hNBL'
      have hlq : log (q : ℝ) < L / 3 := by
        have h1 : log (q : ℝ) < log Y := Real.log_lt_log hqpos hqy
        rw [hY, Real.log_rpow hN0] at h1
        linarith
      have hkey : log (√(N : ℝ) / L ^ B / q) = L / 2 - B * log L - log q := by
        rw [div_div, Real.log_div (by positivity) (by positivity),
          Real.log_mul (ne_of_gt (Real.rpow_pos_of_pos hLp B)) (ne_of_gt hqpos),
          Real.log_sqrt hN0.le, Real.log_rpow hLp B]
        ring
      rw [hkey]
      linarith
    have hDqpos : 0 < log (√(N : ℝ) / L ^ B / q) := by linarith
    have hℓ : log (√(N : ℝ) / L ^ B / q) ^ (-(1 / 3 : ℝ)) ≤ 2 / L ^ ((1 : ℝ) / 3) := by
      have hmono : log (√(N : ℝ) / L ^ B / q) ^ (-(1 / 3 : ℝ)) ≤
          (L / 8) ^ (-(1 / 3 : ℝ)) := by
        rw [Real.rpow_neg hDqpos.le, Real.rpow_neg (by positivity : (0 : ℝ) ≤ L / 8)]
        exact (inv_le_inv₀ (by positivity) (by positivity)).mpr
          (Real.rpow_le_rpow (by positivity) hlogDq (by norm_num))
      have h8 : ((8 : ℝ)) ^ ((1 : ℝ) / 3) = 2 := by
        rw [show (8 : ℝ) = 2 ^ (3 : ℕ) by norm_num, ← Real.rpow_natCast (2 : ℝ) 3,
          ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
        norm_num
      have hval : (L / 8) ^ (-(1 / 3 : ℝ)) = 2 / L ^ ((1 : ℝ) / 3) := by
        have hL8 : L / 8 = L * (8 : ℝ)⁻¹ := by ring
        rw [hL8, Real.mul_rpow hLp.le (by norm_num : (0 : ℝ) ≤ (8 : ℝ)⁻¹)]
        have h8' : ((8 : ℝ)⁻¹) ^ (-(1 / 3 : ℝ)) = 2 := by
          rw [Real.inv_rpow (by norm_num : (0 : ℝ) ≤ 8),
            Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 8), h8]
          norm_num
        rw [h8', Real.rpow_neg hLp.le]
        ring
      linarith
    have hL13 : (24 * C1 * (1 + δ) / η) ≤ L ^ ((1 : ℝ) / 3) := by
      have h2 : ((24 * C1 * (1 + δ) / η) ^ 3) ≤ L := hLC1
      calc (24 * C1 * (1 + δ) / η) = (((24 * C1 * (1 + δ) / η) ^ 3)) ^ ((1 : ℝ) / 3) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
            norm_num
        _ ≤ L ^ ((1 : ℝ) / 3) := Real.rpow_le_rpow (by positivity) h2 (by norm_num)
    have hL3pos : (0 : ℝ) < L ^ ((1 : ℝ) / 3) := Real.rpow_pos_of_pos hLp _
    have hkey : C1 * (Nat.primeCounting N : ℝ) *
          log (√(N : ℝ) / L ^ B / q) ^ (-(1 / 3 : ℝ))
        ≤ (η / 3) * ((N : ℝ) / L) / (4 - 8 * log q / L) := by
      have hpi' : (Nat.primeCounting N : ℝ) ≤ (1 + δ) * ((N : ℝ) / L) := by
        have h9 := hPi N hNP'
        rw [← hL, mul_div_assoc] at h9
        exact h9
      have h2 : C1 * (Nat.primeCounting N : ℝ) *
            log (√(N : ℝ) / L ^ B / q) ^ (-(1 / 3 : ℝ))
          ≤ C1 * ((1 + δ) * ((N : ℝ) / L)) * (2 / L ^ ((1 : ℝ) / 3)) := by
        calc C1 * (Nat.primeCounting N : ℝ) *
              log (√(N : ℝ) / L ^ B / q) ^ (-(1 / 3 : ℝ))
            ≤ C1 * ((1 + δ) * ((N : ℝ) / L)) *
              log (√(N : ℝ) / L ^ B / q) ^ (-(1 / 3 : ℝ)) := by
              apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hDqpos.le _)
              apply mul_le_mul_of_nonneg_left hpi' hC1.le
          _ ≤ C1 * ((1 + δ) * ((N : ℝ) / L)) * (2 / L ^ ((1 : ℝ) / 3)) := by
              apply mul_le_mul_of_nonneg_left hℓ (by positivity)
      have h4 : C1 * ((1 + δ) * ((N : ℝ) / L)) * (2 / L ^ ((1 : ℝ) / 3))
          ≤ (η / 3) * ((N : ℝ) / L) / (4 - 8 * log q / L) := by
        have h5 : 2 * (C1 * (1 + δ)) / L ^ ((1 : ℝ) / 3) ≤ η / 12 := by
          rw [div_le_iff₀ hL3pos]
          have h6 : (24 * C1 * (1 + δ) / η) * (η / 12) ≤
              L ^ ((1 : ℝ) / 3) * (η / 12) :=
            mul_le_mul_of_nonneg_right hL13 (by positivity)
          have h6' : (24 * C1 * (1 + δ) / η) * (η / 12) = 2 * (C1 * (1 + δ)) := by
            field_simp
            ring
          rw [h6'] at h6
          linarith
        have h7 : ((N : ℝ) / L) * (2 * (C1 * (1 + δ)) / L ^ ((1 : ℝ) / 3)) ≤
            ((N : ℝ) / L) * (η / 12) :=
          mul_le_mul_of_nonneg_left h5 (by positivity)
        have h8 : ((N : ℝ) / L) * (η / 12) ≤
            (η / 3) * ((N : ℝ) / L) / (4 - 8 * log q / L) := by
          rw [le_div_iff₀ hbeta]
          calc ((N : ℝ) / L) * (η / 12) * (4 - 8 * log q / L)
              ≤ ((N : ℝ) / L) * (η / 12) * 4 := by
                apply mul_le_mul_of_nonneg_left hb2
                positivity
            _ = (η / 3) * ((N : ℝ) / L) := by ring
        calc C1 * ((1 + δ) * ((N : ℝ) / L)) * (2 / L ^ ((1 : ℝ) / 3))
            = ((N : ℝ) / L) * (2 * (C1 * (1 + δ)) / L ^ ((1 : ℝ) / 3)) := by ring
          _ ≤ ((N : ℝ) / L) * (η / 12) := h7
          _ ≤ (η / 3) * ((N : ℝ) / L) / (4 - 8 * log q / L) := h8
      linarith
    have hqm1 : (0 : ℝ) < (q : ℝ) - 1 := by
      have h2 : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hqp.two_le
      linarith
    have hphiq : ((q.totient : ℕ) : ℝ) = (q : ℝ) - 1 := by
      rw [Nat.totient_prime hqp, Nat.cast_sub hqp.one_le, Nat.cast_one]
    rw [hphiq]
    have hfac : (0 : ℝ) ≤ V / ((q : ℝ) - 1) := by positivity
    calc (Nat.primeCounting N : ℝ) / ((q : ℝ) - 1) * V *
          (C1 * log (√(N : ℝ) / L ^ B / q) ^ (-(1 / 3 : ℝ)))
        = (V / ((q : ℝ) - 1)) * (C1 * (Nat.primeCounting N : ℝ) *
            log (√(N : ℝ) / L ^ B / q) ^ (-(1 / 3 : ℝ))) := by ring
      _ ≤ (V / ((q : ℝ) - 1)) * ((η / 3) * ((N : ℝ) / L) / (4 - 8 * log q / L)) :=
          mul_le_mul_of_nonneg_left hkey hfac
      _ = (η / 3) * ((N : ℝ) / L) * V *
            (1 / (((q : ℝ) - 1) * (4 - 8 * log q / L))) := by
          field_simp [hqm1.ne', hbeta.ne']
  -- `qSet ⊆ FY`
  have hqsub : ∀ q ∈ qSet N z Y, q ∈ FY := by
    intro q hq
    obtain ⟨hqmem, hqp, hzq, hqN⟩ := mem_filter.mp hq
    have hqy : (q : ℝ) < Y := Nat.lt_ceil.mp (mem_range.mp hqmem)
    have hqN' : q < N := by
      have h1 : (q : ℝ) < Y := hqy
      have h2 : Y ≤ (N : ℝ) := by
        rw [hY]
        calc (N : ℝ) ^ ((1 : ℝ) / 3) ≤ (N : ℝ) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)
          _ = N := Real.rpow_one _
      have h3 : (q : ℝ) < (N : ℝ) := lt_of_lt_of_le h1 h2
      exact_mod_cast h3
    exact mem_filter.mpr ⟨mem_range.mpr hqN', hqp, hzq, hqy⟩
  -- the summand is nonnegative on `FY`
  have hnonneg : ∀ x ∈ FY, (0 : ℝ) ≤ (2 * E + η / 3) * ((N : ℝ) / L) * V *
      (1 / (((x : ℝ) - 1) * (4 - 8 * log x / L))) := by
    intro x hx
    obtain ⟨-, hxp, hzx, hxy⟩ := mem_filter.mp hx
    have hx2 : (2 : ℝ) ≤ (x : ℝ) := by exact_mod_cast hxp.two_le
    have hl : log (x : ℝ) < L / 3 := by
      have h1 : log (x : ℝ) < log Y := Real.log_lt_log (by linarith) hxy
      rw [hY, Real.log_rpow hN0] at h1
      linarith
    have hb : 0 < 4 - 8 * log (x : ℝ) / L := by
      have hl2 : 8 * log (x : ℝ) / L < 8 / 3 := by
        rw [div_lt_iff₀ hLp]
        linarith
      linarith
    have h1 : (0 : ℝ) < (x : ℝ) - 1 := by linarith
    have h2 : (0 : ℝ) < 4 - 8 * log (x : ℝ) / L := hb
    positivity
  -- the three summed bounds
  have hm : (∑ q ∈ qSet N z Y, (Nat.primeCounting N : ℝ) / (q.totient : ℝ) * V *
        Decomp1527a.Fsieve (log (√(N : ℝ) / L ^ B / q) / log z))
      ≤ (2 * E + η / 3) * ((N : ℝ) / L) * V * S := by
    have h1 := Finset.sum_le_sum hperF
    have h2 : (∑ q ∈ qSet N z Y, (2 * E + η / 3) * ((N : ℝ) / L) * V *
          (1 / (((q : ℝ) - 1) * (4 - 8 * log q / L))))
        ≤ ∑ q ∈ FY, (2 * E + η / 3) * ((N : ℝ) / L) * V *
          (1 / (((q : ℝ) - 1) * (4 - 8 * log q / L))) :=
      Finset.sum_le_sum_of_subset_of_nonneg hqsub (fun x hx _ => hnonneg x hx)
    have h3 : (∑ q ∈ FY, (2 * E + η / 3) * ((N : ℝ) / L) * V *
          (1 / (((q : ℝ) - 1) * (4 - 8 * log q / L))))
        = (2 * E + η / 3) * ((N : ℝ) / L) * V * S := by
      rw [hS, Finset.mul_sum]
    linarith
  have he : (∑ q ∈ qSet N z Y, (Nat.primeCounting N : ℝ) / (q.totient : ℝ) * V *
        (C1 * log (√(N : ℝ) / L ^ B / q) ^ (-(1 / 3 : ℝ))))
      ≤ (η / 3) * ((N : ℝ) / L) * V * S := by
    have h1 := Finset.sum_le_sum hperE
    have h2 : (∑ q ∈ qSet N z Y, (η / 3) * ((N : ℝ) / L) * V *
          (1 / (((q : ℝ) - 1) * (4 - 8 * log q / L))))
        ≤ ∑ q ∈ FY, (η / 3) * ((N : ℝ) / L) * V *
          (1 / (((q : ℝ) - 1) * (4 - 8 * log q / L))) :=
      Finset.sum_le_sum_of_subset_of_nonneg hqsub (fun x hx _ => by
        have := hnonneg x hx
        nlinarith [this, hη, show (0 : ℝ) < 2 * E + η / 3 by positivity])
    have h3 : (∑ q ∈ FY, (η / 3) * ((N : ℝ) / L) * V *
          (1 / (((q : ℝ) - 1) * (4 - 8 * log q / L))))
        = (η / 3) * ((N : ℝ) / L) * V * S := by
      rw [hS, Finset.mul_sum]
    linarith
  have hr : (∑ q ∈ qSet N z Y, ∑ d ∈ Pb.divisors.filter
        (fun d : ℕ => (d : ℝ) < √(N : ℝ) / L ^ B / q),
        |(#((range N).filter (fun p => p.Prime ∧ ¬ p ∣ N ∧ q * d ∣ N - p)) : ℝ)
          - (Nat.primeCounting N : ℝ) / ((q * d).totient : ℝ)|) ≤ C2 * N / L ^ 3 := by
    have h := hrem N hNR'
    simpa [hz, hY, hPbdef, hL] using h
  have hr2 : C2 * N / L ^ 3 ≤ (η / 3) * ((N : ℝ) / L) * V * S := by
    have hkey : 24000 * C2 ≤ η * L := by
      rw [div_le_iff₀ hη] at hLC2
      linarith
    have hVS : (1 / 8000 : ℝ) / L ≤ V * S := by
      have h3 := mul_le_mul hV1 hS8 (by norm_num) hVpos.le
      calc (1 / 8000 : ℝ) / L = ((1 / 1000 : ℝ) / L) * (1 / 8) := by ring
        _ ≤ V * S := h3
    have hb1 : C2 * N / L ^ 3 ≤ η * N / (24000 * L ^ 2) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have h := mul_le_mul_of_nonneg_right hkey (by positivity : (0 : ℝ) ≤ (N : ℝ) * L ^ 2)
      calc C2 * N * (24000 * L ^ 2) = (24000 * C2) * (N * L ^ 2) := by ring
        _ ≤ (η * L) * (N * L ^ 2) := h
        _ = η * N * L ^ 3 := by ring
    have hb2 : η * N / (24000 * L ^ 2) ≤ (η / 3) * ((N : ℝ) / L) * V * S := by
      have h3 : (η / 3) * ((N : ℝ) / L) * ((1 / 8000 : ℝ) / L) ≤
          (η / 3) * ((N : ℝ) / L) * (V * S) :=
        mul_le_mul_of_nonneg_left hVS (by positivity)
      have h4 : (η / 3) * ((N : ℝ) / L) * ((1 / 8000 : ℝ) / L) =
          η * N / (24000 * L ^ 2) := by
        field_simp
        ring
      rw [← h4]
      simpa [mul_assoc] using h3
    linarith
  -- assemble
  have hs1 : (sumSAq N z Y : ℝ) ≤
      (∑ q ∈ qSet N z Y, (Nat.primeCounting N : ℝ) / (q.totient : ℝ) * V *
          Decomp1527a.Fsieve (log (√(N : ℝ) / L ^ B / q) / log z))
        + (∑ q ∈ qSet N z Y, (Nat.primeCounting N : ℝ) / (q.totient : ℝ) * V *
          (C1 * log (√(N : ℝ) / L ^ B / q) ^ (-(1 / 3 : ℝ))))
        + (∑ q ∈ qSet N z Y, ∑ d ∈ Pb.divisors.filter
            (fun d : ℕ => (d : ℝ) < √(N : ℝ) / L ^ B / q),
            |(#((range N).filter (fun p => p.Prime ∧ ¬ p ∣ N ∧ q * d ∣ N - p)) : ℝ)
              - (Nat.primeCounting N : ℝ) / ((q * d).totient : ℝ)|) := by
    have h1 := Finset.sum_le_sum hper
    have hsum : (sumSAq N z Y : ℝ) = ∑ q ∈ qSet N z Y, (SAq N z q : ℝ) := by
      rw [sumSAq]; push_cast; rfl
    have hid : (∑ q ∈ qSet N z Y, (Nat.primeCounting N : ℝ) / (q.totient : ℝ) * V *
          Decomp1527a.Fsieve (log (√(N : ℝ) / L ^ B / q) / log z))
        + (∑ q ∈ qSet N z Y, (Nat.primeCounting N : ℝ) / (q.totient : ℝ) * V *
          (C1 * log (√(N : ℝ) / L ^ B / q) ^ (-(1 / 3 : ℝ))))
        + (∑ q ∈ qSet N z Y, ∑ d ∈ Pb.divisors.filter
            (fun d : ℕ => (d : ℝ) < √(N : ℝ) / L ^ B / q),
            |(#((range N).filter (fun p => p.Prime ∧ ¬ p ∣ N ∧ q * d ∣ N - p)) : ℝ)
              - (Nat.primeCounting N : ℝ) / ((q * d).totient : ℝ)|)
        = ∑ q ∈ qSet N z Y, ((Nat.primeCounting N : ℝ) / (q.totient : ℝ) * V *
            (Decomp1527a.Fsieve (log (√(N : ℝ) / L ^ B / q) / log z)
              + C1 * log (√(N : ℝ) / L ^ B / q) ^ (-(1 / 3 : ℝ)))
          + ∑ d ∈ Pb.divisors.filter
              (fun d : ℕ => (d : ℝ) < √(N : ℝ) / L ^ B / q),
              |(#((range N).filter (fun p => p.Prime ∧ ¬ p ∣ N ∧ q * d ∣ N - p)) : ℝ)
                - (Nat.primeCounting N : ℝ) / ((q * d).totient : ℝ)|) := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro q hq
      ring
    refine le_trans (le_of_eq hsum) (h1.trans (le_of_eq hid.symm))
  have hfin : (sumSAq N z Y : ℝ) ≤ (2 * E + η) * ((N : ℝ) / L) * V * S := by
    linarith
  simpa [hVdef, hS, hL, hEdef, hz, hY] using hfin

/-- Helper for `prime_sum_sAq_le`, BJS Theorem 50: the reciprocal prime sum over a block
`y ≤ q < x`, from the PROVED explicit Mertens second theorem `Decomp1528b.mertens2_block`,
at most `1/y + log log x - log log y + 4/log y`. -/
private theorem prime_sum_block_recip {y x : ℝ} (hy : 2 ≤ y) (hyx : y ≤ x) (T : Finset ℕ)
    (hT : ∀ q ∈ T, q.Prime ∧ y ≤ (q : ℝ) ∧ (q : ℝ) < x) :
    ∑ q ∈ T, (1 : ℝ) / q ≤ 1 / y + (log (log x) - log (log y)) + 4 / log y := by
  rw [← Finset.sum_filter_add_sum_filter_not T (fun q => q ≤ ⌊y⌋₊)]
  have h1 : ∑ q ∈ T.filter (fun q => q ≤ ⌊y⌋₊), (1 : ℝ) / q ≤ 1 / y := by
    have hsub : T.filter (fun q => q ≤ ⌊y⌋₊) ⊆ {⌊y⌋₊} := by
      intro q hq
      rw [Finset.mem_filter] at hq
      obtain ⟨_, hyq, _⟩ := hT q hq.1
      have : ⌊y⌋₊ ≤ q := Nat.floor_le_of_le hyq
      rw [Finset.mem_singleton]; omega
    have hc : (T.filter (fun q => q ≤ ⌊y⌋₊)).card ≤ 1 := by
      simpa using Finset.card_le_card hsub
    calc ∑ q ∈ T.filter (fun q => q ≤ ⌊y⌋₊), (1 : ℝ) / q
        ≤ (T.filter (fun q => q ≤ ⌊y⌋₊)).card • (1 / y) := by
          apply Finset.sum_le_card_nsmul
          intro q hq
          rw [Finset.mem_filter] at hq
          obtain ⟨_, hyq, _⟩ := hT q hq.1
          exact one_div_le_one_div_of_le (by linarith) hyq
      _ ≤ 1 • (1 / y) := by
          apply nsmul_le_nsmul_left (by positivity) hc
      _ = 1 / y := one_smul _ _
  have h2 : ∑ q ∈ T.filter (fun q => ¬ q ≤ ⌊y⌋₊), (1 : ℝ) / q ≤
      (log (log x) - log (log y)) + 4 / log y := by
    have hsub : T.filter (fun q => ¬ q ≤ ⌊y⌋₊) ⊆ (Ioc ⌊y⌋₊ ⌊x⌋₊).filter Nat.Prime := by
      intro q hq
      rw [Finset.mem_filter] at hq
      obtain ⟨hp, _, hqx⟩ := hT q hq.1
      rw [Finset.mem_filter, Finset.mem_Ioc]
      exact ⟨⟨by omega, Nat.le_floor hqx.le⟩, hp⟩
    have hm := (abs_le.mp (LeanLab.AlmostPrimes.Decomp1528b.mertens2_block hy hyx)).2
    calc _ ≤ ∑ q ∈ (Ioc ⌊y⌋₊ ⌊x⌋₊).filter Nat.Prime, (1 : ℝ) / q :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
      _ ≤ _ := by linarith
  linarith

/-- Helper for `prime_sum_sAq_le`: one step of the lower Riemann sum for
`∫ dα/(α(4-8α)) = F(b) - F(a)`, `F(α) = (log α - log(1-2α))/4`, on `1/8 ≤ a ≤ b ≤ 1/3`. -/
private theorem prime_sum_step_F {a b : ℝ} (ha : 1 / 8 ≤ a) (hab : a ≤ b) (hb : b ≤ 1 / 3) :
    1 / (4 - 8 * a) * (log b - log a) ≤
      (log b - log (1 - 2 * b)) / 4 - (log a - log (1 - 2 * a)) / 4 := by
  have ha0 : 0 < a := by linarith
  have hb0 : 0 < b := by linarith
  have h1a : 0 < 1 - 2 * a := by linarith
  have h1b : 0 < 1 - 2 * b := by linarith
  have hl1 : log b - log a ≤ (b - a) / a := by
    rw [← Real.log_div hb0.ne' ha0.ne']
    have := Real.log_le_sub_one_of_pos (div_pos hb0 ha0)
    have e : b / a - 1 = (b - a) / a := by field_simp
    linarith
  have hl2 : 2 * (b - a) / (1 - 2 * a) ≤ log (1 - 2 * a) - log (1 - 2 * b) := by
    have := Real.log_le_sub_one_of_pos (div_pos h1b h1a)
    rw [Real.log_div h1b.ne' h1a.ne'] at this
    have e : (1 - 2 * b) / (1 - 2 * a) - 1 = - (2 * (b - a) / (1 - 2 * a)) := by
      field_simp; ring
    linarith
  have hd0 : 0 ≤ log b - log a := by
    have := Real.log_le_log ha0 hab; linarith
  -- (log b - log a) * 2a/(1-2a) ≤ 2(b-a)/(1-2a)
  have hk : (log b - log a) * (2 * a / (1 - 2 * a)) ≤ 2 * (b - a) / (1 - 2 * a) := by
    have hc : 0 ≤ 2 * a / (1 - 2 * a) := by positivity
    calc (log b - log a) * (2 * a / (1 - 2 * a)) ≤ (b - a) / a * (2 * a / (1 - 2 * a)) :=
          mul_le_mul_of_nonneg_right hl1 hc
      _ = 2 * (b - a) / (1 - 2 * a) := by field_simp
  have e : 1 / (4 - 8 * a) * (log b - log a) =
      ((log b - log a) + (log b - log a) * (2 * a / (1 - 2 * a))) / 4 := by
    have : (4 - 8 * a) = 4 * (1 - 2 * a) := by ring
    rw [this]; field_simp; ring
  rw [e]
  linarith


/-- Helper for `prime_sum_sAq_le`: the upper Riemann sum on `K` equal steps of `[1/8, 1/3]` is at
most `(log 6)/4 + (5/12)(8h)`, `h = (5/24)/K`, by telescoping `F` and `1/(4-8α)`. -/
private theorem prime_sum_riemann_upper (K : ℕ) (hK : 1 ≤ K) :
    ∑ k ∈ range K, 1 / (4 - 8 * (1 / 8 + ((k : ℝ) + 1) * (5 / 24 / K))) *
      (log (1 / 8 + ((k : ℝ) + 1) * (5 / 24 / K)) - log (1 / 8 + (k : ℝ) * (5 / 24 / K)))
      ≤ log 6 / 4 + 5 / 12 * (8 * (5 / 24 / K)) := by
  set h : ℝ := 5 / 24 / K with hh
  have hKr : (1 : ℝ) ≤ K := by exact_mod_cast hK
  have hh0 : 0 < h := by positivity
  set a : ℕ → ℝ := fun k => 1 / 8 + (k : ℝ) * h with ha
  have haK : a K = 1 / 3 := by
    simp only [ha, hh]; field_simp; ring
  have ha0 : a 0 = 1 / 8 := by simp [ha]
  have hmono : ∀ k : ℕ, a k ≤ a (k + 1) := by
    intro k; simp only [ha]; push_cast; nlinarith
  have hlo : ∀ k : ℕ, 1 / 8 ≤ a k := by
    intro k; simp only [ha]; have : (0:ℝ) ≤ k := k.cast_nonneg; nlinarith
  have hhi : ∀ k ∈ range K, a (k + 1) ≤ 1 / 3 := by
    intro k hk
    rw [Finset.mem_range] at hk
    rw [← haK]; simp only [ha]
    have : ((k : ℝ) + 1) ≤ K := by exact_mod_cast hk
    push_cast; nlinarith
  set g : ℝ → ℝ := fun x => 1 / (4 - 8 * x) with hg
  set F : ℝ → ℝ := fun x => (log x - log (1 - 2 * x)) / 4 with hF
  have hterm : ∀ k ∈ range K, g (a (k + 1)) * (log (a (k + 1)) - log (a k)) ≤
      (F (a (k + 1)) - F (a k)) + (g (a (k + 1)) - g (a k)) * (8 * h) := by
    intro k hk
    have hb := hhi k hk
    have h1 := prime_sum_step_F (hlo k) (hmono k) hb
    have hak : 0 < a k := by linarith [hlo k]
    have hd0 : 0 ≤ log (a (k + 1)) - log (a k) := by
      have := Real.log_le_log hak (hmono k); linarith
    have hd : log (a (k + 1)) - log (a k) ≤ 8 * h := by
      have hak1 : 0 < a (k + 1) := by linarith [hlo (k+1)]
      rw [← Real.log_div hak1.ne' hak.ne']
      have := Real.log_le_sub_one_of_pos (div_pos hak1 hak)
      have e : a (k + 1) / a k - 1 = h / a k := by
        simp only [ha]; push_cast; field_simp; ring
      have : h / a k ≤ 8 * h := by
        rw [div_le_iff₀ hak]; nlinarith [hlo k]
      linarith
    have hgm : 0 ≤ g (a (k + 1)) - g (a k) := by
      simp only [hg]
      have h4 : 0 < 4 - 8 * a (k + 1) := by linarith
      have : 4 - 8 * a (k + 1) ≤ 4 - 8 * a k := by linarith [hmono k]
      have := one_div_le_one_div_of_le h4 this
      linarith
    have e : g (a (k + 1)) * (log (a (k + 1)) - log (a k)) =
        g (a k) * (log (a (k + 1)) - log (a k)) +
          (g (a (k + 1)) - g (a k)) * (log (a (k + 1)) - log (a k)) := by ring
    rw [e]
    have := mul_le_mul_of_nonneg_left hd hgm
    simp only [hF, hg] at h1 ⊢
    linarith
  have hs := Finset.sum_le_sum hterm
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_range_sub (fun k => F (a k)),
    Finset.sum_range_sub (fun k => g (a k))] at hs
  have hF1 : F (a K) - F (a 0) = log 6 / 4 := by
    rw [haK, ha0]; simp only [hF]
    have e1 : (1 : ℝ) - 2 * (1 / 3) = 1 / 3 := by norm_num
    have e2 : (1 : ℝ) - 2 * (1 / 8) = 3 / 4 := by norm_num
    rw [e1, e2]
    have : log (1 / 8 : ℝ) - log (3 / 4) = - log 6 := by
      rw [← Real.log_div (by norm_num) (by norm_num), ← Real.log_inv]; norm_num
    linarith
  have hg1 : g (a K) - g (a 0) = 5 / 12 := by
    rw [haK, ha0]; simp only [hg]; norm_num
  rw [hF1, hg1] at hs
  simpa only [ha, hg, Nat.cast_add, Nat.cast_one] using hs

set_option maxHeartbeats 1000000 in
/-- LEAF: BJS Theorem 50, evaluation of the prime sum by Mertens' second theorem and partial
summation: `Σ_{N^{1/8}≤q<N^{1/3}} 1/((q-1)(4 - 8 log q/log N)) → ∫_{1/8}^{1/3} dα/(α(4-8α))
= (log 6)/4`. Class MEDIUM. Upper half: for every `η > 0`, eventually the sum is at most
`(log 6)/4 + η`. -/
private theorem prime_sum_sAq_le :
    ∀ η : ℝ, 0 < η → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      ∑ q ∈ (range N).filter (fun q : ℕ => q.Prime ∧ (N : ℝ) ^ ((1 : ℝ) / 8) ≤ q ∧
            (q : ℝ) < (N : ℝ) ^ ((1 : ℝ) / 3)),
          1 / (((q : ℝ) - 1) * (4 - 8 * log q / log N)) ≤ log 6 / 4 + η := by
  intro η hη
  set e : ℝ := min η 1 with he
  have he0 : 0 < e := lt_min hη one_pos
  have he1 : e ≤ 1 := min_le_right _ _
  have heη : e ≤ η := min_le_left _ _
  set K : ℕ := ⌈25 / (9 * e)⌉₊ + 1 with hKdef
  have hK1 : 1 ≤ K := by omega
  have hKr : (1 : ℝ) ≤ K := by exact_mod_cast hK1
  have hKe : 5 / 12 * (8 * (5 / 24 / (K : ℝ))) ≤ e / 4 := by
    have h1 : 25 / (9 * e) ≤ (K : ℝ) := by
      have := Nat.le_ceil (25 / (9 * e))
      have : ((⌈25 / (9 * e)⌉₊ : ℕ) : ℝ) ≤ K := by exact_mod_cast (by omega : ⌈25 / (9 * e)⌉₊ ≤ K)
      linarith
    rw [div_le_iff₀ (by positivity)] at h1
    have e2 : 5 / 12 * (8 * (5 / 24 / (K : ℝ))) = 25 / 36 / K := by field_simp; ring
    rw [e2, div_le_iff₀ (by positivity)]
    nlinarith
  set M1 : ℝ := max 2 (8 * K / e) with hM1
  have hM1_2 : 2 ≤ M1 := le_max_left _ _
  have hM1_K : 8 * K / e ≤ M1 := le_max_right _ _
  have hM1_e : 8 / e ≤ M1 := by
    refine le_trans ?_ hM1_K
    exact div_le_div_of_nonneg_right (by nlinarith) he0.le
  have hev : ∀ᶠ N : ℕ in atTop, 2 ≤ N ∧ max (8 * log M1) (256 * K / e) ≤ log (N : ℝ) := by
    have h1 : ∀ᶠ N : ℕ in atTop, 2 ≤ N := eventually_ge_atTop 2
    have h2 := (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop
      (max (8 * log M1) (256 * K / e))
    exact h1.and h2
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hev
  refine ⟨N₀, fun N hN => ?_⟩
  obtain ⟨hN2, hL⟩ := hN₀ N hN
  set L : ℝ := log (N : ℝ) with hLdef
  have hNr : (2 : ℝ) ≤ N := by exact_mod_cast hN2
  have hN0 : (0 : ℝ) < N := by linarith
  have hLpos : 0 < L := Real.log_pos (by linarith)
  have hL1 : 8 * log M1 ≤ L := le_trans (le_max_left _ _) hL
  have hL2 : 256 * K / e ≤ L := le_trans (le_max_right _ _) hL
  set y0 : ℝ := exp (L / 8) with hy0
  have hy0M : M1 ≤ y0 := by
    rw [hy0, ← Real.exp_log (by linarith : (0:ℝ) < M1)]
    exact Real.exp_le_exp.mpr (by linarith)
  have hy02 : 2 ≤ y0 := le_trans hM1_2 hy0M
  have hy0pos : 0 < y0 := by linarith
  set ε0 : ℝ := 2 / y0 with hε0
  have hε0e : ε0 ≤ e / 4 := by
    rw [hε0, div_le_iff₀ hy0pos]
    have : 8 / e ≤ y0 := le_trans hM1_e hy0M
    rw [div_le_iff₀ he0] at this; nlinarith
  have hε00 : 0 ≤ ε0 := by positivity
  set E : ℝ := 1 / y0 + 32 / L with hE
  have hKE : (K : ℝ) * E ≤ e / 4 := by
    have a1 : (K : ℝ) * (1 / y0) ≤ e / 8 := by
      have : 8 * K / e ≤ y0 := le_trans hM1_K hy0M
      rw [div_le_iff₀ he0] at this
      rw [mul_one_div, div_le_iff₀ hy0pos]; nlinarith
    have a2 : (K : ℝ) * (32 / L) ≤ e / 8 := by
      rw [div_le_iff₀ he0] at hL2
      rw [mul_div_assoc', div_le_iff₀ hLpos]; nlinarith
    rw [hE, mul_add]; linarith
  have hE0 : 0 ≤ E := by positivity
  set h : ℝ := 5 / 24 / K with hh
  have hh0 : 0 < h := by positivity
  set a : ℕ → ℝ := fun k => 1 / 8 + (k : ℝ) * h with ha
  set S := (range N).filter (fun q : ℕ => q.Prime ∧ (N : ℝ) ^ ((1 : ℝ) / 8) ≤ q ∧
            (q : ℝ) < (N : ℝ) ^ ((1 : ℝ) / 3)) with hS
  have hmemS : ∀ q ∈ S, q.Prime ∧ 1 / 8 ≤ log q / L ∧ log q / L < 1 / 3 := by
    intro q hq
    rw [hS, Finset.mem_filter] at hq
    obtain ⟨_, hp, hlo, hhi⟩ := hq
    have hq0 : (0 : ℝ) < q := by exact_mod_cast hp.pos
    rw [Real.rpow_def_of_pos hN0] at hlo hhi
    refine ⟨hp, ?_, ?_⟩
    · rw [le_div_iff₀ hLpos]
      have := Real.log_le_log (Real.exp_pos _) hlo
      rw [Real.log_exp] at this; linarith
    · rw [div_lt_iff₀ hLpos]
      have := Real.log_lt_log hq0 hhi
      rw [Real.log_exp] at this; linarith
  set φ : ℕ → ℕ := fun q => ⌊(log q / L - 1 / 8) / h⌋₊ with hφ
  have hmaps : ∀ q ∈ S, φ q ∈ range K := by
    intro q hq
    obtain ⟨_, h1, h2⟩ := hmemS q hq
    rw [Finset.mem_range, hφ]
    apply (Nat.floor_lt (div_nonneg (by linarith) hh0.le)).mpr
    rw [div_lt_iff₀ hh0, hh]
    have : (K : ℝ) * (5 / 24 / K) = 5 / 24 := by field_simp
    rw [this]; linarith
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  -- fiber bound
  have hfib : ∀ k ∈ range K, ∑ q ∈ S.filter (fun q => φ q = k),
      1 / (((q : ℝ) - 1) * (4 - 8 * log q / L)) ≤
      (1 + ε0) * (1 / (4 - 8 * a (k + 1)) * (log (a (k + 1)) - log (a k)) + E) := by
    intro k hk
    have hkK : ((k : ℝ) + 1) ≤ K := by exact_mod_cast (Finset.mem_range.mp hk)
    have hak_lo : 1 / 8 ≤ a k := by
      simp only [ha]; have : (0:ℝ) ≤ k := k.cast_nonneg; nlinarith
    have hak1_hi : a (k + 1) ≤ 1 / 3 := by
      simp only [ha, hh]; push_cast
      have : ((k : ℝ) + 1) * (5 / 24 / K) ≤ 5 / 24 := by
        rw [mul_div_assoc', div_le_iff₀ (by positivity)]; nlinarith
      linarith
    have hmono : a k ≤ a (k + 1) := by simp only [ha]; push_cast; nlinarith
    have hak0 : 0 < a k := by linarith
    have hD0 : 0 < 4 - 8 * a (k + 1) := by linarith
    have hin : ∀ q ∈ S.filter (fun q => φ q = k),
        q.Prime ∧ a k * L ≤ log q ∧ log q < a (k + 1) * L := by
      intro q hq
      rw [Finset.mem_filter] at hq
      obtain ⟨hp, h1, h2⟩ := hmemS q hq.1
      have hφk := hq.2
      have ht0 : 0 ≤ (log q / L - 1 / 8) / h := div_nonneg (by linarith) hh0.le
      refine ⟨hp, ?_, ?_⟩
      · have := Nat.floor_le ht0
        rw [show (⌊(log q / L - 1 / 8) / h⌋₊ : ℝ) = k by rw [← hφk]] at this
        rw [le_div_iff₀ hh0] at this
        have : a k ≤ log q / L := by simp only [ha]; linarith
        rwa [le_div_iff₀ hLpos] at this
      · have := Nat.lt_floor_add_one ((log q / L - 1 / 8) / h)
        rw [show (⌊(log q / L - 1 / 8) / h⌋₊ : ℝ) = k by rw [← hφk]] at this
        rw [div_lt_iff₀ hh0] at this
        have : log q / L < a (k + 1) := by simp only [ha]; push_cast; linarith
        rwa [div_lt_iff₀ hLpos] at this
    set y : ℝ := exp (a k * L) with hy
    set x : ℝ := exp (a (k + 1) * L) with hx
    have hyy0 : y0 ≤ y := by
      have := mul_le_mul_of_nonneg_right hak_lo hLpos.le
      rw [hy, hy0]; exact Real.exp_le_exp.mpr (by linarith)
    have hy2 : 2 ≤ y := le_trans hy02 hyy0
    have hyx : y ≤ x := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hmono hLpos.le)
    have hT : ∀ q ∈ S.filter (fun q => φ q = k), q.Prime ∧ y ≤ (q : ℝ) ∧ (q : ℝ) < x := by
      intro q hq
      obtain ⟨hp, h1, h2⟩ := hin q hq
      have hq0 : (0 : ℝ) < q := by exact_mod_cast hp.pos
      refine ⟨hp, ?_, ?_⟩
      · rw [hy, ← Real.exp_log hq0]; exact Real.exp_le_exp.mpr h1
      · rw [hx, ← Real.exp_log hq0]; exact Real.exp_lt_exp.mpr h2
    have hrec := prime_sum_block_recip hy2 hyx _ hT
    have hlogs : log (log x) - log (log y) = log (a (k + 1)) - log (a k) := by
      rw [hx, hy, Real.log_exp, Real.log_exp, Real.log_mul (by linarith : (0:ℝ) < a (k + 1)).ne' hLpos.ne',
        Real.log_mul hak0.ne' hLpos.ne']; ring
    have hly : 4 / log y ≤ 32 / L := by
      have := mul_le_mul_of_nonneg_right hak_lo hLpos.le
      rw [hy, Real.log_exp, div_le_div_iff₀ (by positivity) hLpos]; nlinarith
    have hy1 : 1 / y ≤ 1 / y0 := one_div_le_one_div_of_le hy0pos hyy0
    rw [hlogs] at hrec
    set g : ℝ := 1 / (4 - 8 * a (k + 1)) with hg
    have hg0 : 0 ≤ g := by positivity
    have hg1 : g ≤ 1 := by
      rw [hg, div_le_one hD0]; linarith
    have hpt : ∀ q ∈ S.filter (fun q => φ q = k),
        1 / (((q : ℝ) - 1) * (4 - 8 * log q / L)) ≤ (1 + ε0) * g * (1 / (q : ℝ)) := by
      intro q hq
      obtain ⟨hp, h1, h2⟩ := hin q hq
      obtain ⟨_, hyq, _⟩ := hT q hq
      have hq2 : (2 : ℝ) ≤ q := le_trans hy2 hyq
      have hq1 : 0 < (q : ℝ) - 1 := by linarith
      have hDD : 4 - 8 * a (k + 1) ≤ 4 - 8 * log q / L := by
        have : log q / L < a (k + 1) := by rw [div_lt_iff₀ hLpos]; linarith
        have e3 : 8 * log q / L = 8 * (log q / L) := by ring
        rw [e3]; linarith
      calc 1 / (((q : ℝ) - 1) * (4 - 8 * log q / L))
          ≤ 1 / (((q : ℝ) - 1) * (4 - 8 * a (k + 1))) :=
            one_div_le_one_div_of_le (by positivity) (mul_le_mul_of_nonneg_left hDD hq1.le)
        _ = g * (1 / ((q : ℝ) - 1)) := by rw [hg]; field_simp
        _ ≤ g * ((1 + ε0) * (1 / (q : ℝ))) := by
            apply mul_le_mul_of_nonneg_left _ hg0
            have hq0 : (0:ℝ) < q := by linarith
            rw [mul_one_div, div_le_div_iff₀ hq1 hq0]
            have : 1 ≤ ε0 * ((q : ℝ) - 1) := by
              rw [hε0, div_mul_eq_mul_div, le_div_iff₀ hy0pos]; linarith
            nlinarith
        _ = (1 + ε0) * g * (1 / (q : ℝ)) := by ring
    calc _ ≤ ∑ q ∈ S.filter (fun q => φ q = k), (1 + ε0) * g * (1 / (q : ℝ)) :=
          Finset.sum_le_sum hpt
      _ = (1 + ε0) * g * ∑ q ∈ S.filter (fun q => φ q = k), (1 : ℝ) / q := by
          rw [Finset.mul_sum]
      _ ≤ (1 + ε0) * g * (1 / y + (log (a (k + 1)) - log (a k)) + 4 / log y) :=
          mul_le_mul_of_nonneg_left hrec (by positivity)
      _ ≤ (1 + ε0) * (g * (log (a (k + 1)) - log (a k)) + E) := by
          rw [mul_assoc]
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          have hE' : 1 / y + 4 / log y ≤ E := by rw [hE]; linarith
          have : g * (1 / y + 4 / log y) ≤ E := by
            have hnn : 0 ≤ 1 / y + 4 / log y := by
              have : 0 < log y := by rw [hy, Real.log_exp]; positivity
              positivity
            nlinarith
          nlinarith
  calc _ ≤ ∑ k ∈ range K,
        (1 + ε0) * (1 / (4 - 8 * a (k + 1)) * (log (a (k + 1)) - log (a k)) + E) :=
        Finset.sum_le_sum hfib
    _ = (1 + ε0) * (∑ k ∈ range K, 1 / (4 - 8 * a (k + 1)) * (log (a (k + 1)) - log (a k))
          + K * E) := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range,
          nsmul_eq_mul]
    _ ≤ (1 + ε0) * (log 6 / 4 + e / 4 + e / 4) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        have hR := prime_sum_riemann_upper K hK1
        simp only [ha, hh, Nat.cast_add, Nat.cast_one] at hR ⊢
        linarith
    _ ≤ log 6 / 4 + η := by
        have hl6 : log 6 < 2 := by
          rw [Real.log_lt_iff_lt_exp (by norm_num)]
          have := Real.exp_one_gt_d9
          have h2 : exp 2 = exp 1 * exp 1 := by rw [← Real.exp_add]; norm_num
          rw [h2]; nlinarith
        have hl60 : 0 < log 6 := Real.log_pos (by norm_num)
        nlinarith

/-- Coefficient algebra for `sumSAq_upper_of_leaves`. -/
private theorem coef_sumSAq {E δ L η : ℝ} (hE1 : 1 ≤ E) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 40)
    (hδη : δ ≤ η / 40) (hL0 : 0 < L) (hL1 : L ≤ 1 / 2) (hη : 0 < η) :
    8 * (2 * E + δ) * (1 + δ) * (L + δ) / 2 ≤ (4 * L + η) * (2 * E) := by
  have hA : (1 + δ) * (L + δ) ≤ L + 2 * δ := by
    nlinarith [mul_le_mul_of_nonneg_left hL1 hδ0.le, mul_le_mul_of_nonneg_left hδ1 hδ0.le]
  have hB : (2 * E + δ) * ((1 + δ) * (L + δ)) ≤ (2 * E + δ) * (L + 2 * δ) :=
    mul_le_mul_of_nonneg_left hA (by positivity)
  have hC : (2 * E + δ) * (L + 2 * δ) ≤ 2 * E * L + 5 * E * δ := by
    nlinarith [mul_le_mul_of_nonneg_left hL1 hδ0.le, mul_le_mul_of_nonneg_left hδ1 hδ0.le,
      mul_le_mul_of_nonneg_left hE1 hδ0.le]
  have hD : δ * E ≤ η / 40 * E := mul_le_mul_of_nonneg_right hδη (by linarith)
  have hEη : 0 ≤ η * E := by positivity
  have hX : 8 * (2 * E + δ) * (1 + δ) * (L + δ) / 2 = 4 * ((2 * E + δ) * ((1 + δ) * (L + δ))) := by
    ring
  rw [hX]
  nlinarith [hB, hC, hD, hEη]

/-- LEAF. Upper bound for `½ Σ_{z≤q<y, q∤N} S(A_q, P(z))`: CONDITIONAL ON `LevelBV`, for every
`η > 0` and large even `N`, `≤ (log 6 + η) M(N)`. Apply `Decomp1527b.jr_upper` to each `A_q`
at level `D/q`, `s_q = 4 − 8 log q/log N ∈ (4/3, 3]`, `F(s_q) = 2e^γ/s_q`, and
`Σ_q 1/(q s_q) → ∫_{1/8}^{1/3} dα/(α(4−8α)) = (log 6)/4`. BJS Theorem 50.
Unit U-1527. -/
theorem sumSAq_upper (h : LevelBV) :
    ∀ η : ℝ, 0 < η → ∃ N₀ : ℕ, ∀ N : ℕ, Even N → N₀ ≤ N →
      (sumSAq N ((N : ℝ) ^ ((1 : ℝ) / 8)) ((N : ℝ) ^ ((1 : ℝ) / 3)) : ℝ) / 2
        ≤ (log 6 + η) * Mchen N := by
  intro η hη
  set δ : ℝ := min (1 / 40) (η / 40) with hδ
  have hδ0 : 0 < δ := lt_min (by norm_num) (by linarith)
  have hδ1 : δ ≤ 1 / 40 := min_le_left _ _
  have hδη : δ ≤ η / 40 := min_le_right _ _
  obtain ⟨N₁, hS⟩ := sumSAq_sieve_upper h δ hδ0
  obtain ⟨N₂, hV⟩ := twinV_bounds (1 / 8) (by norm_num) (by norm_num) δ hδ0
  obtain ⟨N₃, hQ⟩ := prime_sum_sAq_le δ hδ0
  refine ⟨max (max N₁ N₂) (max N₃ 2), fun N he hN => ?_⟩
  have hN1 : N₁ ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hN
  have hN2 : N₂ ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hN
  have hN3 : N₃ ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hN
  have hN4 : 2 ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hN
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hlog : 0 < log (N : ℝ) := log_pos (by exact_mod_cast (show 1 < N by omega))
  have hu : 0 < U N := lt_of_lt_of_le (by norm_num) (U_ge N)
  have hs := hS N he hN1
  have hv := hV N hN2
  have hq := hQ N hN3
  set V := ∏ p ∈ (range N).filter (fun p : ℕ => p.Prime ∧ 2 < p ∧
            (p : ℝ) < (N : ℝ) ^ ((1 : ℝ) / 8) ∧ ¬ p ∣ N), (1 - 1 / ((p : ℝ) - 1))
  set Q := ∑ q ∈ (range N).filter (fun q : ℕ => q.Prime ∧ (N : ℝ) ^ ((1 : ℝ) / 8) ≤ q ∧
            (q : ℝ) < (N : ℝ) ^ ((1 : ℝ) / 3)),
          1 / (((q : ℝ) - 1) * (4 - 8 * log q / log N))
  set E := exp eulerMascheroniConstant with hE
  have hE1 : 1 ≤ E := one_le_exp_gamma
  set S := (sumSAq N ((N : ℝ) ^ ((1 : ℝ) / 8)) ((N : ℝ) ^ ((1 : ℝ) / 3)) : ℝ)
  have hS0 : 0 ≤ S := Nat.cast_nonneg _
  have hVpos : 0 < V := lt_of_lt_of_le (by
    apply div_pos (mul_pos (by linarith) hu) (mul_pos (by norm_num) hlog)) hv.1
  have hcpos : 0 < (2 * E + δ) * ((N : ℝ) / log N) * V := by positivity
  have hQ0 : 0 ≤ Q := by
    by_contra hneg
    push Not at hneg
    have : (2 * E + δ) * ((N : ℝ) / log N) * V * Q < 0 := mul_neg_of_pos_of_neg hcpos hneg
    linarith
  have hl6 : log (6 : ℝ) < 2 := by
    rw [show (6 : ℝ) = 2 * 3 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
    have := Real.log_two_lt_d9; have := Real.log_three_lt_d9; norm_num at *; linarith
  have hl6' : 0 < log (6 : ℝ) := log_pos (by norm_num)
  set L := log (6 : ℝ) / 4 with hL
  have hL0 : 0 < L := by positivity
  have hL1 : L ≤ 1 / 2 := by rw [hL]; linarith
  have h1 : S ≤ (2 * E + δ) * ((N : ℝ) / log N) * V * (L + δ) :=
    hs.trans (mul_le_mul_of_nonneg_left hq hcpos.le)
  have hc2 : 0 ≤ (2 * E + δ) * ((N : ℝ) / log N) * (L + δ) := by positivity
  have h2 : (2 * E + δ) * ((N : ℝ) / log N) * V * (L + δ) ≤
      (2 * E + δ) * ((N : ℝ) / log N) * ((1 + δ) * U N / (1 / 8 * log N)) * (L + δ) := by
    have := mul_le_mul_of_nonneg_left hv.2 hc2
    nlinarith [this]
  set W : ℝ := U N * N / log N ^ 2 with hW
  have hWpos : 0 < W := by positivity
  have hrhs : (2 * E + δ) * ((N : ℝ) / log N) * ((1 + δ) * U N / (1 / 8 * log N)) * (L + δ)
      = 8 * (2 * E + δ) * (1 + δ) * (L + δ) * W := by
    rw [hW]; field_simp
  have hM : Mchen N = 2 * E * W := by
    unfold Mchen; rw [hW]; try ring
  have hc : 8 * (2 * E + δ) * (1 + δ) * (L + δ) / 2 ≤ (log 6 + η) * (2 * E) := by
    have h6 : log (6 : ℝ) = 4 * L := by rw [hL]; ring
    rw [h6]
    exact coef_sumSAq hE1 hδ0 hδ1 hδη hL0 hL1 hη
  rw [hM]
  calc S / 2 ≤ (8 * (2 * E + δ) * (1 + δ) * (L + δ) * W) / 2 := by
        rw [← hrhs]; linarith
    _ = (8 * (2 * E + δ) * (1 + δ) * (L + δ) / 2) * W := by ring
    _ ≤ ((log 6 + η) * (2 * E)) * W := mul_le_mul_of_nonneg_right hc hWpos.le
    _ = (log 6 + η) * (2 * E * W) := by ring

/-- Twin product eventual bounds from the PROVED `mertens_twin`. FREE-cursor task9577. -/
theorem twinV_bounds_SB9577 (θ : ℝ) (h0 : 0 < θ) (h1 : θ ≤ 1) (ε : ℝ) (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      (1 - ε) * U N / (θ * log N) ≤
        ∏ p ∈ (range N).filter (fun p : ℕ => p.Prime ∧ 2 < p ∧ (p : ℝ) < (N : ℝ) ^ θ ∧ ¬ p ∣ N),
          (1 - 1 / ((p : ℝ) - 1)) ∧
      ∏ p ∈ (range N).filter (fun p : ℕ => p.Prime ∧ 2 < p ∧ (p : ℝ) < (N : ℝ) ^ θ ∧ ¬ p ∣ N),
          (1 - 1 / ((p : ℝ) - 1)) ≤ (1 + ε) * U N / (θ * log N) := by
  obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp (mertens_twin θ h0 h1) ε hε
  refine ⟨max N₁ 2, fun N hN => ?_⟩
  have h := hN₁ N (le_trans (le_max_left _ _) hN)
  rw [Real.dist_eq, abs_lt] at h
  have hN2 : 2 ≤ N := le_trans (le_max_right _ _) hN
  have hN1r : (1 : ℝ) < N := by exact_mod_cast (by omega : 1 < N)
  have hL : 0 < log (N : ℝ) := log_pos hN1r
  have hu : 0 < U N := U_pos N
  have hθL : 0 < θ * log N := mul_pos h0 hL
  set f := ∏ p ∈ (range N).filter (fun p : ℕ => p.Prime ∧ 2 < p ∧ (p : ℝ) < (N : ℝ) ^ θ ∧ ¬ p ∣ N),
      (1 - 1 / ((p : ℝ) - 1))
  have hlogθ : log ((N : ℝ) ^ θ) = θ * log N := log_rpow (by exact_mod_cast (show 0 < N by omega)) θ
  constructor
  · have : 1 - ε < f * log ((N : ℝ) ^ θ) / U N := by linarith [h.1]
    rw [hlogθ] at this
    have := (lt_div_iff₀ hu).mp this
    rw [div_le_iff₀ hθL]
    nlinarith
  · have : f * log ((N : ℝ) ^ θ) / U N < 1 + ε := by linarith [h.2]
    rw [hlogθ] at this
    have := (div_lt_iff₀ hu).mp this
    rw [le_div_iff₀ hθL]
    nlinarith

/-- `F(3/2) = 4 e^γ / 3`. FREE-cursor task9577. -/
theorem Fsieve_three_halves_SB9577 :
    Decomp1527a.Fsieve (3 / 2) = 4 * exp eulerMascheroniConstant / 3 := by
  unfold Decomp1527a.Fsieve
  rw [if_pos (show (3 / 2 : ℝ) ≤ 3 by norm_num)]
  ring

theorem one_le_exp_gamma_SB9577 : 1 ≤ exp eulerMascheroniConstant :=
  Real.one_le_exp (by linarith [Real.one_half_lt_eulerMascheroniConstant])

/-- Coefficient algebra for the switched upper assembly. FREE-cursor task9577. -/
theorem coef_SB9577 {E δ c η : ℝ} (hE1 : 1 ≤ E) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 40)
    (hδη : δ ≤ η / 40) (hcδ : 0 ≤ c + δ) (hc1 : c < 0.3631) (hη : 0 < η) :
    3 * (4 * E / 3 + δ) * (c + δ) * (1 + δ) / 2 ≤ (c + η) * (2 * E) := by
  have hY : (4 * E / 3 + δ) * (1 + δ) ≤ 4 * E / 3 + 3 * E * δ := by
    nlinarith [mul_le_mul_of_nonneg_left hE1 hδ0.le, mul_le_mul_of_nonneg_left hδ1 hδ0.le]
  have hZ := mul_le_mul_of_nonneg_right hY hcδ
  have hW2 : E * δ * (c + δ) ≤ E * δ * (2 / 5) :=
    mul_le_mul_of_nonneg_left (by norm_num at hc1; linarith) (by positivity)
  have hD : δ * E ≤ η / 40 * E := mul_le_mul_of_nonneg_right hδη (by linarith)
  have hEη : 0 ≤ η * E := by positivity
  have hX : 3 * (4 * E / 3 + δ) * (c + δ) * (1 + δ) / 2 =
      3 / 2 * ((4 * E / 3 + δ) * (1 + δ) * (c + δ)) := by ring
  rw [hX]
  nlinarith [hZ, hW2, hD, hEη]

private theorem p_cbar_lt' :
    (∫ β in (1 / 8 : ℝ)..(1 / 3), log (2 - 3 * β) / (β * (1 - β))) < 0.3631 := by
  have hc := BJS.cbar_lt
  unfold BJS.cbar at hc
  linarith
private theorem sieveProduct_pos (N : ℕ) (θ : ℝ) :
    0 < (∏ p ∈ (range N).filter (fun p : ℕ => p.Prime ∧ 2 < p ∧
      (p : ℝ) < (N : ℝ) ^ θ ∧ ¬ p ∣ N), (1 - 1 / ((p : ℝ) - 1))) := by
  apply prod_pos
  intro p hp
  have hp2 : (2 : ℝ) < p := by exact_mod_cast (mem_filter.mp hp).2.2.1
  exact sub_pos.mpr ((div_lt_one (by linarith)).mpr (by linarith))

private theorem finite_abel_identity {ι : Type*} (s : Finset ι) (v c : ι → ℝ)
    (a b : ℝ) (hab : a ≤ b) (hv : ∀ i ∈ s, v i ∈ Set.Icc a b)
    (f f' : ℝ → ℝ) (hf : ∀ t ∈ Set.Icc a b, HasDerivAt f (f' t) t)
    (hc : ContinuousOn f' (Set.Icc a b)) :
    ∑ i ∈ s, c i * f (v i) = f b * ∑ i ∈ s, c i -
      ∫ t in a..b, f' t * ∑ i ∈ s.filter (fun i => v i < t), c i := by
  have hint : IntervalIntegrable f' volume a b := by
    apply ContinuousOn.intervalIntegrable
    rwa [Set.uIcc_of_le hab]
  have hinti (i : ι) : IntervalIntegrable
      (fun t => if v i < t then f' t else 0) volume a b := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
    exact hint.1.indicator measurableSet_Ioi
  have hi (i : ι) (his : i ∈ s) :
      (∫ t in a..b, if v i < t then f' t else 0) = f b - f (v i) := by
    have hp := hv i his
    have hset : Set.Ioi (v i) ∩ Set.Ioc a b = Set.Ioc (v i) b := by
      ext t
      simp only [Set.mem_inter_iff, Set.mem_Ioi, Set.mem_Ioc]
      constructor
      · tauto
      · rintro ⟨ht, htb⟩
        exact ⟨ht, lt_of_le_of_lt hp.1 ht, htb⟩
    have heq : (∫ t in a..b, if v i < t then f' t else 0) = ∫ t in v i..b, f' t := by
      rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hp.2]
      change (∫ t in Set.Ioc a b, (Set.Ioi (v i)).indicator f' t) = _
      rw [integral_indicator measurableSet_Ioi, Measure.restrict_restrict measurableSet_Ioi, hset]
    rw [heq]
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt
    · intro t ht
      rw [Set.uIcc_of_le hp.2] at ht
      exact hf t ⟨hp.1.trans ht.1, ht.2⟩
    · apply hint.mono_set
      rw [Set.uIcc_of_le hab, Set.uIcc_of_le hp.2]
      exact Set.Icc_subset_Icc hp.1 le_rfl
  have hs : (∫ t in a..b, f' t * ∑ i ∈ s.filter (fun i => v i < t), c i) =
      ∑ i ∈ s, c i * (f b - f (v i)) := by
    calc
      _ = ∫ t in a..b, ∑ i ∈ s, c i * (if v i < t then f' t else 0) := by
        apply intervalIntegral.integral_congr
        intro t ht
        dsimp only
        rw [sum_filter, mul_sum]
        apply sum_congr rfl
        intro i hi
        split_ifs <;> ring
      _ = ∑ i ∈ s, ∫ t in a..b, c i * (if v i < t then f' t else 0) :=
        intervalIntegral.integral_finsetSum (fun i hi => (hinti i).const_mul _)
      _ = _ := by
        apply sum_congr rfl
        intro i his
        rw [intervalIntegral.integral_const_mul, hi i his]
  rw [hs]
  simp_rw [mul_sub]
  rw [sum_sub_distrib, ← sum_mul]
  ring
/-- A prefix error transfers to a decreasing nonnegative smooth weight without enlarging the error. -/

private theorem finite_abel_antitone {ι : Type*} (s : Finset ι) (v c : ι → ℝ)
    (a b E : ℝ) (hab : a ≤ b) (hv : ∀ i ∈ s, v i ∈ Set.Ico a b)
    (f f' g g' : ℝ → ℝ)
    (hf : ∀ t ∈ Set.Icc a b, HasDerivAt f (f' t) t)
    (hg : ∀ t ∈ Set.Icc a b, HasDerivAt g (g' t) t)
    (hfc : ContinuousOn f' (Set.Icc a b)) (hgc : ContinuousOn g' (Set.Icc a b))
    (hfb : 0 ≤ f b) (hf' : ∀ t ∈ Set.Icc a b, f' t ≤ 0)
    (hprefix : ∀ t ∈ Set.Icc a b,
      ∑ i ∈ s.filter (fun i => v i < t), c i ≤ g t - g a + E) :
    ∑ i ∈ s, c i * f (v i) ≤ (∫ t in a..b, f t * g' t) + E * f a := by
  have hu (t : ℝ) (ht : t ∈ Set.uIcc a b) : t ∈ Set.Icc a b := by
    rwa [Set.uIcc_of_le hab] at ht
  have hfi : IntervalIntegrable f' volume a b := by
    apply ContinuousOn.intervalIntegrable
    rwa [Set.uIcc_of_le hab]
  have hgi : IntervalIntegrable g' volume a b := by
    apply ContinuousOn.intervalIntegrable
    rwa [Set.uIcc_of_le hab]
  have hcontf : ContinuousOn f (Set.Icc a b) :=
    fun t ht => (hf t ht).continuousAt.continuousWithinAt
  have hcontg : ContinuousOn g (Set.Icc a b) :=
    fun t ht => (hg t ht).continuousAt.continuousWithinAt
  have hstep (i : ι) : IntervalIntegrable
      (fun t => c i * (if v i < t then f' t else 0)) volume a b := by
    apply IntervalIntegrable.const_mul
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
    exact hfi.1.indicator measurableSet_Ioi
  have hpi : IntervalIntegrable
      (fun t => f' t * ∑ i ∈ s.filter (fun i => v i < t), c i) volume a b := by
    have hh := IntervalIntegrable.sum s (fun i hi => hstep i)
    apply hh.congr
    intro t ht
    simp only [Finset.sum_apply]
    rw [sum_filter, mul_sum]
    apply sum_congr rfl
    intro i hi
    split_ifs <;> ring
  have hbi : IntervalIntegrable (fun t => f' t * (g t - g a + E)) volume a b := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le hab]
    exact hfc.mul ((hcontg.sub continuousOn_const).add continuousOn_const)
  have hi := intervalIntegral.integral_mono_on hab hbi hpi (fun t ht =>
    mul_le_mul_of_nonpos_left (hprefix t ht) (hf' t ht))
  have htotal : ∑ i ∈ s, c i ≤ g b - g a + E := by
    have hh := hprefix b ⟨hab, le_rfl⟩
    have he : s.filter (fun i => v i < b) = s := filter_eq_self.mpr (fun i hi => (hv i hi).2)
    rwa [he] at hh
  have hid := finite_abel_identity s v c a b hab
    (fun i hi => ⟨(hv i hi).1, (hv i hi).2.le⟩) f f' hf hfc
  have hmain := mul_le_mul_of_nonneg_left htotal hfb
  have hparts := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (fun t ht => hf t (hu t ht))
    (fun t ht => (hg t (hu t ht)).sub_const (g a - E)) hfi hgi
  have heq : (∫ t in a..b, f' t * (g t - g a + E)) =
      f b * (g b - g a + E) - f a * E - ∫ t in a..b, f t * g' t := by
    have hgeq : (fun t => f' t * (g t - (g a - E))) = (fun t => f' t * (g t - g a + E)) := by
      funext t
      ring
    rw [hgeq] at hparts
    linarith
  rw [heq] at hi
  linarith

/-- A suffix error transfers to an increasing nonnegative smooth weight. -/

private theorem finite_abel_monotone {ι : Type*} (s : Finset ι) (v c : ι → ℝ)
    (a b E : ℝ) (hab : a ≤ b) (hv : ∀ i ∈ s, v i ∈ Set.Ico a b)
    (f f' g g' : ℝ → ℝ)
    (hf : ∀ t ∈ Set.Icc a b, HasDerivAt f (f' t) t)
    (hg : ∀ t ∈ Set.Icc a b, HasDerivAt g (g' t) t)
    (hfc : ContinuousOn f' (Set.Icc a b)) (hgc : ContinuousOn g' (Set.Icc a b))
    (hfa : 0 ≤ f a) (hf' : ∀ t ∈ Set.Icc a b, 0 ≤ f' t)
    (hsuffix : ∀ t ∈ Set.Icc a b,
      ∑ i ∈ s.filter (fun i => t ≤ v i), c i ≤ g b - g t + E) :
    ∑ i ∈ s, c i * f (v i) ≤ (∫ t in a..b, f t * g' t) + E * f b := by
  have hu (t : ℝ) (ht : t ∈ Set.uIcc a b) : t ∈ Set.Icc a b := by
    rwa [Set.uIcc_of_le hab] at ht
  have hfi : IntervalIntegrable f' volume a b := by
    apply ContinuousOn.intervalIntegrable
    rwa [Set.uIcc_of_le hab]
  have hgi : IntervalIntegrable g' volume a b := by
    apply ContinuousOn.intervalIntegrable
    rwa [Set.uIcc_of_le hab]
  have hcontg : ContinuousOn g (Set.Icc a b) :=
    fun t ht => (hg t ht).continuousAt.continuousWithinAt
  have hstep (i : ι) : IntervalIntegrable
      (fun t => c i * (if t ≤ v i then f' t else 0)) volume a b := by
    apply IntervalIntegrable.const_mul
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
    exact hfi.1.indicator measurableSet_Iic
  have hsi : IntervalIntegrable
      (fun t => f' t * ∑ i ∈ s.filter (fun i => t ≤ v i), c i) volume a b := by
    have hh := IntervalIntegrable.sum s (fun i hi => hstep i)
    apply hh.congr
    intro t ht
    simp only [Finset.sum_apply]
    rw [sum_filter, mul_sum]
    apply sum_congr rfl
    intro i hi
    split_ifs <;> ring
  have hbi : IntervalIntegrable (fun t => f' t * (g b - g t + E)) volume a b := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le hab]
    exact hfc.mul ((continuousOn_const.sub hcontg).add continuousOn_const)
  have hi := intervalIntegral.integral_mono_on hab hsi hbi (fun t ht =>
    mul_le_mul_of_nonneg_left (hsuffix t ht) (hf' t ht))
  have htotal : ∑ i ∈ s, c i ≤ g b - g a + E := by
    have hh := hsuffix a ⟨le_rfl, hab⟩
    have he : s.filter (fun i => a ≤ v i) = s := filter_eq_self.mpr (fun i hi => (hv i hi).1)
    rwa [he] at hh
  have hid := finite_abel_identity s v c a b hab
    (fun i hi => ⟨(hv i hi).1, (hv i hi).2.le⟩) f f' hf hfc
  have hsplit (t : ℝ) :
      f' t * ∑ i ∈ s.filter (fun i => v i < t), c i =
        f' t * ∑ i ∈ s, c i - f' t * ∑ i ∈ s.filter (fun i => t ≤ v i), c i := by
    rw [sum_filter, sum_filter, mul_sum, mul_sum, mul_sum, ← sum_sub_distrib]
    apply sum_congr rfl
    intro i hi
    by_cases h : v i < t
    · simp [h, not_le.mpr h]
    · simp [h, le_of_not_gt h]
  have hft := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t ht => hf t (hu t ht)) hfi
  have hidentity : ∑ i ∈ s, c i * f (v i) = f a * ∑ i ∈ s, c i +
      ∫ t in a..b, f' t * ∑ i ∈ s.filter (fun i => t ≤ v i), c i := by
    simp_rw [hsplit] at hid
    rw [intervalIntegral.integral_sub (hfi.mul_const _) hsi,
      intervalIntegral.integral_mul_const, hft] at hid
    linarith
  have hparts := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (fun t ht => hf t (hu t ht))
    (fun t ht => ((hg t (hu t ht)).const_sub (g b + E))) hfi hgi.neg
  have heq : (∫ t in a..b, f' t * (g b - g t + E)) =
      (∫ t in a..b, f t * g' t) + f b * E - f a * (g b - g a + E) := by
    have hgeq : (fun t => f' t * (g b + E - g t)) =
        (fun t => f' t * (g b - g t + E)) := by funext t; ring
    rw [hgeq] at hparts
    rw [show (fun t => f t * -g' t) = (fun t => -(f t * g' t)) by funext t; ring,
      intervalIntegral.integral_neg] at hparts
    linarith
  have hmain := mul_le_mul_of_nonneg_left htotal hfa
  rw [heq] at hi
  linarith

/-- Prime Abel comparison for a decreasing smooth weight, conditional on an interval estimate. -/

private theorem prime_abel_antitone (a b E : ℝ) (ha : 1 < a) (hab : a ≤ b)
    (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime ∧ a ≤ (p : ℝ) ∧ (p : ℝ) < b)
    (f f' : ℝ → ℝ) (hf : ∀ t ∈ Set.Icc a b, HasDerivAt f (f' t) t)
    (hfc : ContinuousOn f' (Set.Icc a b))
    (hfb : 0 ≤ f b) (hf' : ∀ t ∈ Set.Icc a b, f' t ≤ 0)
    (hM : ∀ x y : ℝ, a ≤ x → x ≤ y → y ≤ b →
      ∑ p ∈ (((range ⌈y⌉₊).filter fun p : ℕ => p.Prime ∧ x ≤ (p : ℝ))), (1 : ℝ) / p ≤ log (log y) - log (log x) + E) :
    ∑ p ∈ s, f p / p ≤ (∫ t in a..b, f t / (t * log t)) + E * f a := by
  have hg : ∀ t ∈ Set.Icc a b,
      HasDerivAt (fun t => log (log t)) (1 / (t * log t)) t := by
    intro t ht
    have ht1 : 1 < t := ha.trans_le ht.1
    convert ((hasDerivAt_log (by linarith : t ≠ 0)).log (log_pos ht1).ne') using 1 <;> field_simp
  have hgc : ContinuousOn (fun t => 1 / (t * log t)) (Set.Icc a b) := by
    apply continuousOn_const.div (continuousOn_id.mul (continuousOn_log.mono ?_))
    · intro t ht
      have : 1 < t := ha.trans_le ht.1
      exact mul_ne_zero (ne_of_gt (by linarith : 0 < t)) (log_pos this).ne'
    · intro t ht
      have : 1 < t := ha.trans_le ht.1
      exact ne_of_gt (by linarith)
  have hh := finite_abel_antitone s (fun p => (p : ℝ)) (fun p => (1 : ℝ) / p)
    a b E hab (fun p hp => ⟨(hs p hp).2.1, (hs p hp).2.2⟩)
    f f' (fun t => log (log t)) (fun t => 1 / (t * log t)) hf hg hfc hgc hfb hf' ?_
  · simpa only [div_eq_mul_inv, one_mul, mul_one, mul_comm] using hh
  · intro t ht
    refine le_trans (sum_le_sum_of_subset_of_nonneg ?_ (fun p hp hn => by positivity))
      (hM a t le_rfl ht.1 ht.2)
    intro p hp
    obtain ⟨hps, hpt⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_ceil.mpr hpt), (hs p hps).1, (hs p hps).2.1⟩

/-- Prime Abel comparison for an increasing smooth weight, conditional on an interval estimate. -/

private theorem prime_abel_monotone (a b E : ℝ) (ha : 1 < a) (hab : a ≤ b)
    (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime ∧ a ≤ (p : ℝ) ∧ (p : ℝ) < b)
    (f f' : ℝ → ℝ) (hf : ∀ t ∈ Set.Icc a b, HasDerivAt f (f' t) t)
    (hfc : ContinuousOn f' (Set.Icc a b))
    (hfa : 0 ≤ f a) (hf' : ∀ t ∈ Set.Icc a b, 0 ≤ f' t)
    (hM : ∀ x y : ℝ, a ≤ x → x ≤ y → y ≤ b →
      ∑ p ∈ (((range ⌈y⌉₊).filter fun p : ℕ => p.Prime ∧ x ≤ (p : ℝ))), (1 : ℝ) / p ≤ log (log y) - log (log x) + E) :
    ∑ p ∈ s, f p / p ≤ (∫ t in a..b, f t / (t * log t)) + E * f b := by
  have hg : ∀ t ∈ Set.Icc a b,
      HasDerivAt (fun t => log (log t)) (1 / (t * log t)) t := by
    intro t ht
    have ht1 : 1 < t := ha.trans_le ht.1
    convert ((hasDerivAt_log (by linarith : t ≠ 0)).log (log_pos ht1).ne') using 1 <;> field_simp
  have hgc : ContinuousOn (fun t => 1 / (t * log t)) (Set.Icc a b) := by
    apply continuousOn_const.div (continuousOn_id.mul (continuousOn_log.mono ?_))
    · intro t ht
      have : 1 < t := ha.trans_le ht.1
      exact mul_ne_zero (ne_of_gt (by linarith : 0 < t)) (log_pos this).ne'
    · intro t ht
      have : 1 < t := ha.trans_le ht.1
      exact ne_of_gt (by linarith)
  have hh := finite_abel_monotone s (fun p => (p : ℝ)) (fun p => (1 : ℝ) / p)
    a b E hab (fun p hp => ⟨(hs p hp).2.1, (hs p hp).2.2⟩)
    f f' (fun t => log (log t)) (fun t => 1 / (t * log t)) hf hg hfc hgc hfa hf' ?_
  · simpa only [div_eq_mul_inv, one_mul, mul_one, mul_comm] using hh
  · intro t ht
    refine le_trans (sum_le_sum_of_subset_of_nonneg ?_ (fun p hp hn => by positivity))
      (hM t b ht.1 ht.2 le_rfl)
    intro p hp
    obtain ⟨hps, hpt⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_ceil.mpr (hs p hps).2.2), (hs p hps).1, hpt⟩

/-- LEAF. Yamada 2015 page 3 Lemma 2.2 display 7, from Dusart 2010 Theorem 6.10.
Source https://arxiv.org/abs/1511.03409v2 and https://arxiv.org/abs/1002.0442.
This is the single cited prime distribution input for the three Section 7 Abel applications. -/

private theorem H_rpow_eq (N : ℕ) (hN : (1 : ℝ) < N) (α : ℝ) (hα : α ≤ 1 / 3) :
    ((∫ t in ((N : ℝ) ^ ((1 : ℝ) / 3))..((N : ℝ) / (((N : ℝ) ^ α))) ^ ((1 : ℝ) / 2), 1 / (t * log t * log (N / ((((N : ℝ) ^ α)) * t))))) = log (2 - 3 * α) / ((1 - α) * log N) := by
  have hNp : (0 : ℝ) < N := by linarith
  set L := log (N : ℝ) with hLdef
  have hL : 0 < L := log_pos hN
  set c := (1 - α) * L with hc
  have hcpos : 0 < c := by dsimp [c]; exact mul_pos (by linarith) hL
  have hcmin : 2 * L / 3 ≤ c := by dsimp [c]; nlinarith
  have hy : (((N : ℝ) ^ ((1 : ℝ) / 3))) = exp (L / 3) := by
    rw [rpow_def_of_pos hNp, ← hLdef]; congr 1; ring
  have hu : (N : ℝ) ^ α = exp (α * L) := by
    rw [rpow_def_of_pos hNp, ← hLdef]; congr 1; ring
  have htop : ((N : ℝ) / (N : ℝ) ^ α) ^ ((1 : ℝ) / 2) = exp (c / 2) := by
    rw [hu, show (N : ℝ) = exp L by exact (exp_log hNp).symm,
      ← exp_sub, rpow_def_of_pos (exp_pos _), log_exp]
    congr 1
    dsimp [c]
    ring
  rw [hy, htop, hu]
  set a := exp (L / 3) with ha
  set b := exp (c / 2) with hb
  have hab : a ≤ b := exp_le_exp.mpr (by linarith)
  have hI : ∀ t ∈ Set.uIcc a b, 0 < t ∧ 0 < log t ∧ 0 < c - log t := by
    intro t ht
    rw [Set.uIcc_of_le hab] at ht
    have ht0 := (exp_pos (L / 3)).trans_le ht.1
    have hlo : L / 3 ≤ log t := by
      simpa only [log_exp] using log_le_log (exp_pos _) ht.1
    have hhi : log t ≤ c / 2 := by
      simpa only [hb, log_exp] using log_le_log ht0 ht.2
    exact ⟨ht0, by linarith, by linarith⟩
  have hlogarg (t : ℝ) (ht : 0 < t) :
      log (N / (exp (α * L) * t)) = c - log t := by
    rw [log_div hNp.ne' (by positivity), log_mul (exp_pos _).ne' ht.ne', log_exp]
    dsimp [c, L]
    ring
  have hd : ∀ t ∈ Set.uIcc a b,
      HasDerivAt (fun t => (log (log t) - log (c - log t)) / c)
        (1 / (t * log t * (c - log t))) t := by
    intro t ht
    obtain ⟨ht0, hlt, hct⟩ := hI t ht
    have d := (((hasDerivAt_log ht0.ne').log hlt.ne').sub
      (((hasDerivAt_log ht0.ne').const_sub c).log hct.ne')).div_const c
    convert d using 1
    field_simp
    ring
  have hcont : ContinuousOn (fun t => 1 / (t * log t * (c - log t))) (Set.uIcc a b) := by
    apply ContinuousOn.div continuousOn_const
    · exact (continuousOn_id.mul (continuousOn_log.mono fun t ht => (hI t ht).1.ne')).mul
        (continuousOn_const.sub (continuousOn_log.mono fun t ht => (hI t ht).1.ne'))
    · intro t ht
      obtain ⟨ht0, hlt, hct⟩ := hI t ht
      positivity
  rw [intervalIntegral.integral_congr (fun t ht => by rw [hlogarg t (hI t ht).1]),
    intervalIntegral.integral_eq_sub_of_hasDerivAt hd hcont.intervalIntegrable]
  have hla : log a = L / 3 := by rw [ha, log_exp]
  have hlb : log b = c / 2 := by rw [hb, log_exp]
  rw [hla, hlb, show c - c / 2 = c / 2 by ring, sub_self, zero_div, zero_sub]
  have hp : 0 < 2 - 3 * α := by linarith
  have he : c - L / 3 = (2 - 3 * α) * (L / 3) := by dsimp [c]; ring
  rw [he, log_mul hp.ne' (by positivity)]
  dsimp [c]
  ring

open LeanLab.PNTSieve.Mertens in
/-- A reciprocal prime block estimate from elementary Mertens bounds, for page 26 eq 115. -/

private theorem eq116_integral (N : ℕ) (hN : exp (exp 36) < N) :
    (∫ u in (((N : ℝ) ^ ((1 : ℝ) / 8)))..(((N : ℝ) ^ ((1 : ℝ) / 3))), ((∫ t in ((N : ℝ) ^ ((1 : ℝ) / 3))..((N : ℝ) / (u)) ^ ((1 : ℝ) / 2), 1 / (t * log t * log (N / ((u) * t))))) / (u * log u)) = (∫ β in (1 / 8 : ℝ)..(1 / 3), log (2 - 3 * β) / (β * (1 - β))) / log N := by
  have hNp : (0 : ℝ) < N := (exp_pos _).trans hN
  have hL : exp 36 < log N := by simpa using log_lt_log (exp_pos _) hN
  have hLp : 0 < log N := (exp_pos _).trans hL
  have hN1 : (1 : ℝ) < N := by
    have := add_one_le_exp (exp 36)
    have := exp_pos (36 : ℝ)
    linarith
  set L := log (N : ℝ) with hLdef
  have hz : log ((((N : ℝ) ^ ((1 : ℝ) / 8)))) = L / 8 := by rw [log_rpow hNp]; ring
  have hy : log ((((N : ℝ) ^ ((1 : ℝ) / 3)))) = L / 3 := by rw [log_rpow hNp]; ring
  have hzpos : 0 < (((N : ℝ) ^ ((1 : ℝ) / 8))) := rpow_pos_of_pos hNp _
  have hzy : (((N : ℝ) ^ ((1 : ℝ) / 8))) ≤ (((N : ℝ) ^ ((1 : ℝ) / 3))) := rpow_le_rpow_of_exponent_le hN1.le (by norm_num)
  have hfacts : ∀ u ∈ Set.uIcc ((((N : ℝ) ^ ((1 : ℝ) / 8)))) ((((N : ℝ) ^ ((1 : ℝ) / 3)))),
      0 < u ∧ 1 / 8 ≤ log u / L ∧ log u / L ≤ 1 / 3 := by
    intro u hu
    rw [Set.uIcc_of_le hzy] at hu
    have hu0 := hzpos.trans_le hu.1
    have hlo := log_le_log hzpos hu.1
    have hhi := log_le_log hu0 hu.2
    rw [hz] at hlo
    rw [hy] at hhi
    exact ⟨hu0, (le_div_iff₀ hLp).2 (by linarith), (div_le_iff₀ hLp).2 (by linarith)⟩
  let g : ℝ → ℝ := fun β => log (2 - 3 * β) / (β * (1 - β))
  have hg : ContinuousOn g (Set.Icc (1 / 8) (1 / 3)) := by
    apply ContinuousOn.div
    · apply ContinuousOn.log
      · fun_prop
      · intro β hβ
        have : 0 < 2 - 3 * β := by obtain ⟨_, h⟩ := hβ; linarith
        exact this.ne'
    · fun_prop
    · intro β hβ
      obtain ⟨hlo, hhi⟩ := hβ
      have : 0 < β := by linarith
      have : 0 < 1 - β := by linarith
      positivity
  have hsub := intervalIntegral.integral_comp_mul_deriv'
    (f := fun u : ℝ => log u / L) (f' := fun u : ℝ => u⁻¹ / L) (g := g)
    (a := (((N : ℝ) ^ ((1 : ℝ) / 8)))) (b := (((N : ℝ) ^ ((1 : ℝ) / 3))))
    (fun u hu => (hasDerivAt_log (hfacts u hu).1.ne').div_const L)
    ((continuousOn_inv₀.mono fun u hu => (hfacts u hu).1.ne').div_const L)
    (hg.mono (by
      rintro β ⟨u, hu, rfl⟩
      exact ⟨(hfacts u hu).2.1, (hfacts u hu).2.2⟩))
  have hze : log ((((N : ℝ) ^ ((1 : ℝ) / 8)))) / L = (1 / 8 : ℝ) := by rw [hz]; field_simp
  have hye : log ((((N : ℝ) ^ ((1 : ℝ) / 3)))) / L = (1 / 3 : ℝ) := by rw [hy]; field_simp
  rw [hze, hye] at hsub
  calc
    _ = ∫ u in (((N : ℝ) ^ ((1 : ℝ) / 8)))..(((N : ℝ) ^ ((1 : ℝ) / 3))), (1 / L) * ((g ∘ (fun u : ℝ => log u / L)) u * (u⁻¹ / L)) := by
      apply intervalIntegral.integral_congr
      intro u hu
      obtain ⟨hu0, hlo, hhi⟩ := hfacts u hu
      have he : (N : ℝ) ^ (log u / L) = u := by
        rw [rpow_def_of_pos hNp]
        have : log (N : ℝ) * (log u / L) = log u := by rw [← hLdef]; field_simp
        rw [this, exp_log hu0]
      have hH := H_rpow_eq N hN1 (log u / L) hhi
      rw [he, ← hLdef] at hH
      dsimp only
      rw [hH]
      dsimp [g, Function.comp_def]
      field_simp
    _ = (1 / L) * (∫ β in (1 / 8 : ℝ)..(1 / 3), log (2 - 3 * β) / (β * (1 - β))) := by rw [intervalIntegral.integral_const_mul, hsub]
    _ = _ := by dsimp [L]; ring

/-- LEAF. Unit U-1552. Yamada 2015, (111) at `α = 1/8`, CORRECTED value, finding F-0014:
for `N > exp exp 36`, `((∫ t in (((z) : ℝ) ^ ((1 : ℝ) / 3))..(((z) : ℝ) / (=)) ^ ((1 : ℝ) / 2), 1 / (t * log t * log ((z) / ((=) * t))))) (8/7) log(13/8) / log N`. The printed `log(26/21)/log N` is wrong;
the lab PROVED `((∫ t in (((z) : ℝ) ^ ((1 : ℝ) / 3))..(((z) : ℝ) / (≥)) ^ ((1 : ℝ) / 2), 1 / (t * log t * log ((z) / ((≥) * t))))) (16/7) log(26/21) / log N` in Eq111.lean, `Hz_gt`. -/

private theorem Hz_eq (N : ℕ) (hN : exp (exp 36) < N) :
    ((∫ t in ((N : ℝ) ^ ((1 : ℝ) / 3))..((N : ℝ) / (((((N : ℝ) ^ ((1 : ℝ) / 8)))))) ^ ((1 : ℝ) / 2), 1 / (t * log t * log (N / ((((((N : ℝ) ^ ((1 : ℝ) / 8))))) * t))))) = 8 / 7 * log (13 / 8) / log N := by
  have hN1 : (1 : ℝ) < N := by
    have := add_one_le_exp (exp 36)
    have := exp_pos (36 : ℝ)
    linarith
  have hh := H_rpow_eq N hN1 (1 / 8) (by norm_num)
  rw [hh]
  norm_num
  ring

private theorem prime_endpoint_error (a b : ℝ) (ha : 0 < a) (hab : a ≤ b) :
    |(∑ p ∈ (((range ⌈b⌉₊).filter fun p : ℕ => p.Prime ∧ a ≤ (p : ℝ))), (1 : ℝ) / p) -
      ∑ p ∈ (Ioc ⌊a⌋₊ ⌊b⌋₊).filter Nat.Prime, (1 : ℝ) / p| ≤ 2 / a := by
  classical
  let S := (((range ⌈b⌉₊).filter fun p : ℕ => p.Prime ∧ a ≤ (p : ℝ)))
  let T := (Ioc ⌊a⌋₊ ⌊b⌋₊).filter Nat.Prime
  have hb : 0 < b := ha.trans_le hab
  have hS (p : ℕ) : p ∈ S ↔ p.Prime ∧ a ≤ (p : ℝ) ∧ (p : ℝ) < b := by
    simp only [S, mem_filter, mem_range, Nat.lt_ceil]
    tauto
  have hT (p : ℕ) : p ∈ T ↔ p.Prime ∧ a < (p : ℝ) ∧ (p : ℝ) ≤ b := by
    simp only [T, mem_filter, mem_Ioc, Nat.floor_lt ha.le, Nat.le_floor_iff hb.le]
    tauto
  have hleft : ∀ p ∈ S \ T, (p : ℝ) = a := by
    intro p hp
    obtain ⟨hpS, hpT⟩ := mem_sdiff.mp hp
    obtain ⟨hpr, hpa, hpb⟩ := (hS p).mp hpS
    have hn : ¬ a < (p : ℝ) := by
      intro h
      exact hpT ((hT p).mpr ⟨hpr, h, hpb.le⟩)
    linarith
  have hright : ∀ p ∈ T \ S, (p : ℝ) = b := by
    intro p hp
    obtain ⟨hpT, hpS⟩ := mem_sdiff.mp hp
    obtain ⟨hpr, hpa, hpb⟩ := (hT p).mp hpT
    have hn : ¬ (p : ℝ) < b := by
      intro h
      exact hpS ((hS p).mpr ⟨hpr, hpa.le, h⟩)
    linarith
  have hcardL : #(S \ T) ≤ 1 := card_le_one.mpr (by
    intro p hp q hq
    exact_mod_cast (hleft p hp).trans (hleft q hq).symm)
  have hcardR : #(T \ S) ≤ 1 := card_le_one.mpr (by
    intro p hp q hq
    exact_mod_cast (hright p hp).trans (hright q hq).symm)
  have hsmall (E : Finset ℕ) (hcard : #E ≤ 1) (hmin : ∀ p ∈ E, a ≤ (p : ℝ)) :
      (∑ p ∈ E, (1 : ℝ) / p) ≤ 1 / a := by
    calc
      _ ≤ ∑ _p ∈ E, (1 : ℝ) / a := sum_le_sum (fun p hp =>
        one_div_le_one_div_of_le ha (hmin p hp))
      _ = (#E : ℝ) * (1 / a) := by simp
      _ ≤ 1 * (1 / a) := mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
      _ = _ := one_mul _
  have hL := hsmall (S \ T) hcardL (fun p hp => by rw [hleft p hp])
  have hR := hsmall (T \ S) hcardR (fun p hp => by rw [hright p hp]; exact hab)
  have heq : (∑ p ∈ S, (1 : ℝ) / p) - ∑ p ∈ T, (1 : ℝ) / p =
      (∑ p ∈ S \ T, (1 : ℝ) / p) - ∑ p ∈ T \ S, (1 : ℝ) / p :=
    sum_sdiff_sub_sum_sdiff.symm
  change |(∑ p ∈ S, (1 : ℝ) / p) - ∑ p ∈ T, (1 : ℝ) / p| ≤ _
  rw [heq]
  have hnL : 0 ≤ ∑ p ∈ S \ T, (1 : ℝ) / p := sum_nonneg (fun _ _ => by positivity)
  have hnR : 0 ≤ ∑ p ∈ T \ S, (1 : ℝ) / p := sum_nonneg (fun _ _ => by positivity)
  rw [show (2 : ℝ) / a = 2 * (1 / a) by ring, abs_le]
  constructor <;> linarith

/-- A fully proved reciprocal prime interval estimate for strict upper endpoints.
Derived weaker error for the Mertens input in BJS p. 54 equation 173. -/

private theorem prime_interval_error (a b : ℝ) (ha : 2 ≤ a) (hab : a ≤ b) :
    |(∑ p ∈ (((range ⌈b⌉₊).filter fun p : ℕ => p.Prime ∧ a ≤ (p : ℝ))), (1 : ℝ) / p) - (log (log b) - log (log a))| ≤ 6 / log a := by
  have ha0 : 0 < a := by linarith
  have hla : 0 < log a := log_pos (by linarith)
  have hM := LeanLab.AlmostPrimes.Decomp1528b.mertens2_block ha hab
  have hE := prime_endpoint_error a b ha0 hab
  have htotal : |(∑ p ∈ (((range ⌈b⌉₊).filter fun p : ℕ => p.Prime ∧ a ≤ (p : ℝ))), (1 : ℝ) / p) - (log (log b) - log (log a))| ≤
      2 / a + 4 / log a := by
    calc
      _ ≤ |(∑ p ∈ (((range ⌈b⌉₊).filter fun p : ℕ => p.Prime ∧ a ≤ (p : ℝ))), (1 : ℝ) / p) -
          ∑ p ∈ (Ioc ⌊a⌋₊ ⌊b⌋₊).filter Nat.Prime, (1 : ℝ) / p| +
        |(∑ p ∈ (Ioc ⌊a⌋₊ ⌊b⌋₊).filter Nat.Prime, (1 : ℝ) / p) -
          (log (log b) - log (log a))| := by
        convert abs_add_le
          ((∑ p ∈ (((range ⌈b⌉₊).filter fun p : ℕ => p.Prime ∧ a ≤ (p : ℝ))), (1 : ℝ) / p) -
            ∑ p ∈ (Ioc ⌊a⌋₊ ⌊b⌋₊).filter Nat.Prime, (1 : ℝ) / p)
          ((∑ p ∈ (Ioc ⌊a⌋₊ ⌊b⌋₊).filter Nat.Prime, (1 : ℝ) / p) -
            (log (log b) - log (log a))) using 1 <;> ring
      _ ≤ _ := add_le_add hE hM
  have hinv : 1 / a ≤ 1 / log a := one_div_le_one_div_of_le hla
    (by have := log_le_sub_one_of_pos ha0; linarith)
  simp only [div_eq_mul_inv, one_mul] at htotal hinv ⊢
  linarith only [htotal, hinv]

/-- A uniform qualitative Abel input on every sufficiently far out interval.
The interval may have any length. Derived from the Mertens input used at
BJS p. 54 equation 173. -/

private theorem prime_abel_monotone_bound (a b : ℝ) (ha : 2 ≤ a) (hab : a ≤ b)
    (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime ∧ a ≤ (p : ℝ) ∧ (p : ℝ) < b)
    (f f' : ℝ → ℝ) (hf : ∀ t ∈ Set.Icc a b, HasDerivAt f (f' t) t)
    (hfc : ContinuousOn f' (Set.Icc a b))
    (hfa : 0 ≤ f a) (hf' : ∀ t ∈ Set.Icc a b, 0 ≤ f' t) :
    ∑ p ∈ s, f p / p ≤ (∫ t in a..b, f t / (t * log t)) + 6 / log a * f b := by
  apply prime_abel_monotone a b (6 / log a) (by linarith) hab s hs f f' hf hfc hfa hf'
  intro x y hax hxy _hyb
  have hx2 : 2 ≤ x := ha.trans hax
  have h := (le_abs_self _).trans (prime_interval_error x y hx2 hxy)
  have hlog : 0 < log a := log_pos (by linarith)
  have hle : 6 / log x ≤ 6 / log a := by
    apply div_le_div_of_nonneg_left (by norm_num) hlog
    exact log_le_log (by linarith) hax
  linarith

/-- Explicit increasing logarithmic kernel bound with a proved reciprocal
prime error. This is the prime Abel calculation in BJS p. 54 equation 173,
for a general level logarithm L above log of the upper endpoint. -/

private theorem prime_abel_antitone_bound (a b : ℝ) (ha : 2 ≤ a) (hab : a ≤ b)
    (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime ∧ a ≤ (p : ℝ) ∧ (p : ℝ) < b)
    (f f' : ℝ → ℝ) (hf : ∀ t ∈ Set.Icc a b, HasDerivAt f (f' t) t)
    (hfc : ContinuousOn f' (Set.Icc a b))
    (hfb : 0 ≤ f b) (hf' : ∀ t ∈ Set.Icc a b, f' t ≤ 0) :
    ∑ p ∈ s, f p / p ≤ (∫ t in a..b, f t / (t * log t)) + 6 / log a * f a := by
  apply prime_abel_antitone a b (6 / log a) (by linarith) hab s hs f f' hf hfc hfb hf'
  intro x y hax hxy _hyb
  have hx2 : 2 ≤ x := ha.trans hax
  have h := (le_abs_self _).trans (prime_interval_error x y hx2 hxy)
  have hlog : 0 < log a := log_pos (by linarith)
  have hle : 6 / log x ≤ 6 / log a := by
    apply div_le_div_of_nonneg_left (by norm_num) hlog
    exact log_le_log (by linarith) hax
  linarith

/-- The inner Chen logarithmic weight has a fully proved coarse Abel error.
BJS p. 58 equation 188, using the proved Mertens interval estimate. -/

private theorem hP_prime_sum_coarse (N p : ℕ) (hN : (0 : ℝ) < N) (hp : (0 : ℝ) < p)
    (a b : ℝ) (ha : 2 ≤ a) (hab : a ≤ b)
    (hb : 0 < log (N / (p * b))) (s : Finset ℕ)
    (hs : ∀ q ∈ s, q.Prime ∧ a ≤ (q : ℝ) ∧ (q : ℝ) < b) :
    ∑ q ∈ s, 1 / ((q : ℝ) * log (N / (p * q))) ≤
      (∫ t in a..b, 1 / (t * log t * log (N / (p * t)))) +
        6 / log a * ((1 / log (N / (p * b)))) := by
  have ha0 : 0 < a := by linarith
  have ha1 : 1 < a := by linarith
  have htpos : ∀ t ∈ Set.Icc a b, 0 < t := fun t ht => ha0.trans_le ht.1
  have hlpos : ∀ t ∈ Set.Icc a b, 0 < log (N / (p * t)) := by
    intro t ht
    apply hb.trans_le
    apply log_le_log (div_pos hN (mul_pos hp (ha0.trans_le hab)))
    apply div_le_div_of_nonneg_left hN.le (mul_pos hp (htpos t ht))
    exact mul_le_mul_of_nonneg_left ht.2 hp.le
  let f' : ℝ → ℝ := fun t => 1 / (t * log (N / (p * t)) ^ 2)
  have hf : ∀ t ∈ Set.Icc a b, HasDerivAt (((fun t : ℝ => 1 / log (N / (p * t))))) (f' t) t := by
    intro t ht
    have ht0 := htpos t ht
    have harg := div_pos hN (mul_pos hp ht0)
    have hd := (((hasDerivAt_const t (N : ℝ)).div
      ((hasDerivAt_id t).const_mul (p : ℝ)) (mul_pos hp ht0).ne').log harg.ne').inv
      (hlpos t ht).ne'
    convert hd using 1
    · funext u
      simp [one_div]
    · dsimp [f']
      field_simp
      <;> ring
  have hfc : ContinuousOn f' (Set.Icc a b) := by
    intro t ht
    have ht0 := htpos t ht
    have hl0 := hlpos t ht
    have hp0 := hp.ne'
    have hpt : (p : ℝ) * t ≠ 0 := (mul_pos hp ht0).ne'
    have harg := (div_pos hN (mul_pos hp ht0)).ne'
    have hd : t * log (N / (p * t)) ^ 2 ≠ 0 := mul_ne_zero ht0.ne' (pow_ne_zero 2 hl0.ne')
    apply ContinuousAt.continuousWithinAt
    dsimp [f']
    fun_prop (disch := assumption)
  have hh := prime_abel_monotone_bound a b ha hab s hs
    (((fun t : ℝ => 1 / log (N / (p * t))))) f' hf hfc (by exact (one_div_pos.mpr (hlpos a ⟨le_rfl, hab⟩)).le)
    (fun t ht => by have ht0 := htpos t ht; dsimp [f']; positivity)
  convert hh using 1
  · apply sum_congr rfl
    intro q hq
    ring
  · congr 1
    · apply intervalIntegral.integral_congr
      intro t ht
      ring

/-- The outer Chen logarithmic weight has a fully proved coarse Abel error.
BJS p. 58 equation 189. No cited reciprocal prime error is assumed. -/

private theorem chen_weight_sum_coarse (L a b : ℝ) (hL : 0 < L) (ha : 2 ≤ a)
    (hab : a ≤ b) (hb : log b ≤ L / 3) (s : Finset ℕ)
    (hs : ∀ p ∈ s, p.Prime ∧ a ≤ (p : ℝ) ∧ (p : ℝ) < b)
    (f : ℝ → ℝ)
    (hformula : ∀ t ∈ Set.Icc a b,
      f t = log (2 - 3 * (log t / L)) / ((1 - log t / L) * L)) :
    ∑ p ∈ s, f p / p ≤ (∫ t in a..b, f t / (t * log t)) + 6 / log a * f a := by
  have ha0 : 0 < a := by linarith
  have ha1 : 1 < a := by linarith
  have hfacts : ∀ t ∈ Set.Icc a b,
      0 < t ∧ log t / L ∈ Set.Icc (0 : ℝ) (1 / 3) := by
    intro t ht
    have ht0 := ha0.trans_le ht.1
    have htl : 0 < log t := log_pos (ha1.trans_le ht.1)
    have hhi := (log_le_log ht0 ht.2).trans hb
    exact ⟨ht0, (div_pos htl hL).le, (div_le_iff₀ hL).2 (by linarith)⟩
  let F : ℝ → ℝ := fun α => log (2 - 3 * α) / (1 - α)
  let F' : ℝ → ℝ := fun α =>
    ((-3 / (2 - 3 * α)) * (1 - α) + log (2 - 3 * α)) / (1 - α) ^ 2
  have hderiv : ∀ α ∈ Set.Icc (0 : ℝ) (1 / 3), HasDerivAt F (F' α) α := by
    intro α hα
    have hp : 0 < 2 - 3 * α := by have := hα.2; linarith
    have hd : 0 < 1 - α := by have := hα.2; linarith
    have d1 := (((hasDerivAt_id α).const_mul 3).const_sub 2).log hp.ne'
    have d2 := (hasDerivAt_id α).const_sub 1
    convert d1.div d2 hd.ne' using 1
    · rfl
    · dsimp [F']; ring
  have hnonpos : ∀ α ∈ Set.Icc (0 : ℝ) (1 / 3), F' α ≤ 0 := by
    intro α hα
    have hp : 0 < 2 - 3 * α := by have := hα.2; linarith
    have hl := log_le_sub_one_of_pos hp
    have hlg : log (2 - 3 * α) ≤ 1 := by have := hα.1; linarith
    have hr : (-3 / (2 - 3 * α)) * (1 - α) ≤ -1 := by
      rw [div_mul_eq_mul_div]
      apply (div_le_iff₀ hp).2
      linarith
    exact div_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg _)
  let G : ℝ → ℝ := fun t => F (log t / L) / L
  let G' : ℝ → ℝ := fun t => (F' (log t / L) * (t⁻¹ / L)) / L
  have hG : ∀ t ∈ Set.Icc a b, HasDerivAt G (G' t) t := by
    intro t ht
    exact ((hderiv (log t / L) (hfacts t ht).2).comp t
      ((hasDerivAt_log (hfacts t ht).1.ne').div_const L)).div_const L
  have hGc : ContinuousOn G' (Set.Icc a b) := by
    intro t ht
    obtain ⟨ht0, hαlo, hαhi⟩ := hfacts t ht
    have hp : 2 - 3 * (log t / L) ≠ 0 := by linarith
    have hd : 1 - log t / L ≠ 0 := by linarith
    have hd2 : (1 - log t / L) ^ 2 ≠ 0 := pow_ne_zero 2 hd
    have htne := ht0.ne'
    have hF : ContinuousAt F' ((fun u : ℝ => log u / L) t) := by
      dsimp [F']
      fun_prop (disch := assumption)
    have hti : ContinuousAt (fun t : ℝ => t⁻¹) t := by fun_prop (disch := assumption)
    exact (((hF.comp (f := fun u : ℝ => log u / L) ((continuousAt_log htne).div_const L)).mul
      (hti.div_const L)).div_const L).continuousWithinAt
  have heq : ∀ t ∈ Set.Icc a b, G t = f t := by
    intro t ht
    rw [hformula t ht]
    dsimp [G, F]
    rw [div_div]
  have hGb : 0 ≤ G b := by
    obtain ⟨hαlo, hαhi⟩ := (hfacts b ⟨hab, le_rfl⟩).2
    dsimp [G, F]
    apply div_nonneg _ hL.le
    apply div_nonneg _ (by linarith)
    exact log_nonneg (by linarith)
  have hh := prime_abel_antitone_bound a b ha hab s hs G G'
    hG hGc hGb (fun t ht => div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (hnonpos _ (hfacts t ht).2)
        (div_nonneg (inv_nonneg.mpr (hfacts t ht).1.le) hL.le)) hL.le)
  convert hh using 1
  · apply sum_congr rfl
    intro p hp
    rw [heq p ⟨(hs p hp).2.1, (hs p hp).2.2.le⟩]
  · congr 1
    · apply intervalIntegral.integral_congr
      intro t ht
      rw [Set.uIcc_of_le hab] at ht
      dsimp only
      rw [heq t ht]
    · rw [heq a ⟨le_rfl, hab⟩]

private theorem triple_count_le_prime_majorant (N : ℕ) :
    (#(TSet N ((N : ℝ) ^ ((1 : ℝ) / 8)) ((N : ℝ) ^ ((1 : ℝ) / 3))) : ℝ) ≤
      ((∑ p₁ ∈ ((range ⌈((N : ℝ) ^ ((1 : ℝ) / 3))⌉₊).filter (fun q : ℕ => q.Prime ∧ (N : ℝ) ^ ((1 : ℝ) / 8) ≤ (q : ℝ))), ∑ p₂ ∈ ((range ⌈(√((N : ℝ) / p₁))⌉₊).filter fun p : ℕ => p.Prime ∧ ((N : ℝ) ^ ((1 : ℝ) / 3)) ≤ (p : ℝ)), (Nat.primeCounting ⌊(N : ℝ) / (p₁ * p₂)⌋₊ : ℝ))) := by
  classical
  let S := TSet N ((N : ℝ) ^ ((1 : ℝ) / 8)) ((N : ℝ) ^ ((1 : ℝ) / 3))
  let T := ((((range ⌈((N : ℝ) ^ ((1 : ℝ) / 3))⌉₊).filter (fun q : ℕ => q.Prime ∧ (N : ℝ) ^ ((1 : ℝ) / 8) ≤ (q : ℝ))))).sigma fun p₁ =>
    ((((range ⌈(√((N : ℝ) / p₁))⌉₊).filter fun p : ℕ => p.Prime ∧ ((N : ℝ) ^ ((1 : ℝ) / 3)) ≤ (p : ℝ)))).sigma fun p₂ =>
      Nat.primesLE ⌊(N : ℝ) / (p₁ * p₂)⌋₊
  have hwit : ∀ m ∈ S, ∃ p₁ p₂ p₃ : ℕ,
      p₁.Prime ∧ p₂.Prime ∧ p₃.Prime ∧ (N : ℝ) ^ ((1 : ℝ) / 8) ≤ p₁ ∧
      (p₁ : ℝ) < (N : ℝ) ^ ((1 : ℝ) / 3) ∧ (N : ℝ) ^ ((1 : ℝ) / 3) ≤ p₂ ∧
      p₂ ≤ p₃ ∧ m = p₁ * p₂ * p₃ := by
    intro m hm
    exact (mem_filter.mp hm).2.2
  choose p q r hp hq hr hzp hpy hyq hqr he using hwit
  let f : S → T := fun x => ⟨⟨p x.1 x.2, ⟨q x.1 x.2, r x.1 x.2⟩⟩, by
    have hpp : (0 : ℝ) < p x.1 x.2 := by exact_mod_cast (hp x.1 x.2).pos
    have hqp : (0 : ℝ) < q x.1 x.2 := by exact_mod_cast (hq x.1 x.2).pos
    have hprodNat : p x.1 x.2 * q x.1 x.2 * r x.1 x.2 < N := by
      rw [← he x.1 x.2]
      exact mem_range.mp (mem_filter.mp x.2).1
    have hprod : (p x.1 x.2 : ℝ) * q x.1 x.2 * r x.1 x.2 < N := by
      exact_mod_cast hprodNat
    have hqrR : (q x.1 x.2 : ℝ) ≤ r x.1 x.2 := by exact_mod_cast hqr x.1 x.2
    have hqb : (q x.1 x.2 : ℝ) < √((N : ℝ) / p x.1 x.2) := by
      apply (lt_sqrt (by positivity)).2
      apply (lt_div_iff₀ hpp).2
      have hh := mul_le_mul_of_nonneg_left hqrR (mul_nonneg hpp.le hqp.le)
      nlinarith
    have hrb : r x.1 x.2 ≤ ⌊(N : ℝ) / (p x.1 x.2 * q x.1 x.2)⌋₊ := by
      apply Nat.le_floor
      apply (le_div_iff₀ (mul_pos hpp hqp)).2
      nlinarith
    exact mem_sigma.mpr ⟨mem_filter.mpr
      ⟨mem_range.mpr (Nat.lt_ceil.mpr (hpy x.1 x.2)), hp x.1 x.2, hzp x.1 x.2⟩,
      mem_sigma.mpr ⟨mem_filter.mpr
        ⟨mem_range.mpr (Nat.lt_ceil.mpr hqb), hq x.1 x.2, hyq x.1 x.2⟩,
        Nat.mem_primesLE.mpr ⟨hrb, hr x.1 x.2⟩⟩⟩⟩
  have hinj : Function.Injective f := by
    intro x y hxy
    have hpq : p x.1 x.2 = p y.1 y.2 := congrArg (fun z : T => z.1.1) hxy
    have hqq : q x.1 x.2 = q y.1 y.2 := congrArg (fun z : T => z.1.2.1) hxy
    have hrq : r x.1 x.2 = r y.1 y.2 := congrArg (fun z : T => z.1.2.2) hxy
    apply Subtype.ext
    rw [he x.1 x.2, he y.1 y.2, hpq, hqq, hrq]
  have hc := Finset.card_le_card_of_injective hinj
  have hcR : (S.card : ℝ) ≤ T.card := by exact_mod_cast hc
  simpa only [S, T, card_sigma,
    Nat.primesLE_card_eq_primeCounting, Nat.cast_sum] using hcR


private theorem primeCounting_triple_uniform (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop,
      ∀ p₁ ∈ (((range ⌈((N : ℝ) ^ ((1 : ℝ) / 3))⌉₊).filter (fun q : ℕ => q.Prime ∧ (N : ℝ) ^ ((1 : ℝ) / 8) ≤ (q : ℝ)))),
      ∀ p₂ ∈ (((range ⌈(√((N : ℝ) / p₁))⌉₊).filter fun p : ℕ => p.Prime ∧ ((N : ℝ) ^ ((1 : ℝ) / 3)) ≤ (p : ℝ))),
      (Nat.primeCounting ⌊(N : ℝ) / (p₁ * p₂)⌋₊ : ℝ) ≤
        (1 + ε) * N * (1 / (p₁ : ℝ)) *
          (1 / ((p₂ : ℝ) * log ((N : ℝ) / (p₁ * p₂)))) := by
  obtain ⟨X, hX⟩ := eventually_atTop.mp (p_pi_upper_real ε hε)
  have hy : Tendsto (fun N : ℕ => (N : ℝ) ^ ((1 : ℝ) / 3)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 3)).comp tendsto_natCast_atTop_atTop
  filter_upwards [hy.eventually_ge_atTop X] with N hN
  intro p₁ hp₁ p₂ hp₂
  have hp1 : p₁.Prime := (mem_filter.mp hp₁).2.1
  have hp2 : p₂.Prime := (mem_filter.mp hp₂).2.1
  have hp1R : (0 : ℝ) < p₁ := by exact_mod_cast hp1.pos
  have hp2R : (0 : ℝ) < p₂ := by exact_mod_cast hp2.pos
  have hlow : (N : ℝ) ^ ((1 : ℝ) / 3) ≤ p₂ := (mem_filter.mp hp₂).2.2
  have hupp : (p₂ : ℝ) < √((N : ℝ) / p₁) :=
    Nat.lt_ceil.mp (mem_range.mp (mem_filter.mp hp₂).1)
  have hsquare : (p₂ : ℝ) ^ 2 < (N : ℝ) / p₁ := (lt_sqrt hp2R.le).mp hupp
  rw [lt_div_iff₀ hp1R] at hsquare
  have hquot : (p₂ : ℝ) < (N : ℝ) / (p₁ * p₂) := by
    apply (lt_div_iff₀ (mul_pos hp1R hp2R)).mpr
    nlinarith only [hsquare]
  have hh := hX ((N : ℝ) / (p₁ * p₂)) (hN.trans (hlow.trans hquot.le))
  convert hh using 1 <;> simp only [div_eq_mul_inv, mul_inv_rev, one_mul] <;> ring

private theorem triple_count_le_double_kernel (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop,
      (#(TSet N ((N : ℝ) ^ ((1 : ℝ) / 8)) ((N : ℝ) ^ ((1 : ℝ) / 3))) : ℝ) ≤
        (1 + ε) * N * ((∑ p₁ ∈ ((range ⌈((N : ℝ) ^ ((1 : ℝ) / 3))⌉₊).filter (fun q : ℕ => q.Prime ∧ (N : ℝ) ^ ((1 : ℝ) / 8) ≤ (q : ℝ))), (1 / (p₁ : ℝ)) * ∑ p₂ ∈ ((range ⌈(√((N : ℝ) / p₁))⌉₊).filter fun p : ℕ => p.Prime ∧ ((N : ℝ) ^ ((1 : ℝ) / 3)) ≤ (p : ℝ)), 1 / ((p₂ : ℝ) * log ((N : ℝ) / (p₁ * p₂))))) := by
  filter_upwards [primeCounting_triple_uniform ε hε] with N hπ
  refine (triple_count_le_prime_majorant N).trans ?_
  rw [mul_sum]
  apply sum_le_sum
  intro p₁ hp₁
  have hh := sum_le_sum (fun p₂ hp₂ => hπ p₁ hp₁ p₂ hp₂)
  simpa only [mul_sum, mul_assoc] using hh

/-- The normalized double kernel limit supplies the exact unsifted triple
mass leaf. CONDITIONAL ON that explicitly stated double kernel limit.
BJS pp. 57 to 58 equations 186 to 189. No distribution input is required. -/

private theorem large_log (N : ℕ) (hN : exp (exp 36) < N) : 144 < log (N : ℝ) := by
  have hNp : (0 : ℝ) < N := (exp_pos _).trans hN
  have hL : exp 36 < log (N : ℝ) := by simpa using log_lt_log (exp_pos _) hN
  have hh := quadratic_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 36)
  norm_num at hh
  linarith

/-- The inner prime sum is at most ((∫ t in ((of : ℝ) ^ ((1 : ℝ) / 3))..((of : ℝ) / (the)) ^ ((1 : ℝ) / 2), 1 / (t * log t * log (of / ((the) * t))))) first prime plus 54 over log
squared N. This is a coarse unconditional form of BJS p. 58 equation 188. -/

private theorem inner_kernel_upper (N : ℕ) (hN : exp (exp 36) < N) (p : ℕ)
    (hp : p ∈ (((range ⌈((N : ℝ) ^ ((1 : ℝ) / 3))⌉₊).filter (fun q : ℕ => q.Prime ∧ (N : ℝ) ^ ((1 : ℝ) / 8) ≤ (q : ℝ))))) :
    (∑ q ∈ (((range ⌈(√((N : ℝ) / p))⌉₊).filter fun p : ℕ => p.Prime ∧ ((((N : ℝ) ^ ((1 : ℝ) / 3)))) ≤ (p : ℝ))),
      1 / ((q : ℝ) * log ((N : ℝ) / (p * q)))) ≤ ((∫ t in ((N : ℝ) ^ ((1 : ℝ) / 3))..((N : ℝ) / (p)) ^ ((1 : ℝ) / 2), 1 / (t * log t * log (N / ((p) * t))))) + 54 / log N ^ 2 := by
  have hNp : (0 : ℝ) < N := (exp_pos _).trans hN
  have hLbig := large_log N hN
  have hLp : 0 < log (N : ℝ) := by linarith
  have hpp : (0 : ℝ) < p := by exact_mod_cast (mem_filter.mp hp).2.1.pos
  have hpy : (p : ℝ) < (((N : ℝ) ^ ((1 : ℝ) / 3))) := Nat.lt_ceil.mp (mem_range.mp (mem_filter.mp hp).1)
  have hy0 : 0 < (((N : ℝ) ^ ((1 : ℝ) / 3))) := rpow_pos_of_pos hNp _
  have hly : log ((((N : ℝ) ^ ((1 : ℝ) / 3)))) = log N / 3 := by rw [log_rpow hNp]; ring
  have hlp : log (p : ℝ) < log N / 3 := by
    have hh := log_lt_log hpp hpy
    rwa [hly] at hh
  have hy2 : 2 ≤ (((N : ℝ) ^ ((1 : ℝ) / 3))) := by
    have hh := add_one_le_exp (log ((((N : ℝ) ^ ((1 : ℝ) / 3)))))
    rw [exp_log hy0, hly] at hh
    linarith
  have hq : 0 < (N : ℝ) / p := div_pos hNp hpp
  have hs0 : 0 < √((N : ℝ) / p) := sqrt_pos_of_pos hq
  have hls : log (√((N : ℝ) / p)) = (log N - log p) / 2 := by
    rw [log_sqrt hq.le, log_div hNp.ne' hpp.ne']
  have hys : (((N : ℝ) ^ ((1 : ℝ) / 3))) ≤ √((N : ℝ) / p) := by
    apply (log_le_log_iff hy0 hs0).mp
    rw [hly, hls]
    linarith
  have hlog : 0 < log (N / (p * √(N / p))) := by
    rw [log_div hNp.ne' (mul_pos hpp hs0).ne', log_mul hpp.ne' hs0.ne', hls]
    linarith
  have hh := hP_prime_sum_coarse N p hNp hpp ((((N : ℝ) ^ ((1 : ℝ) / 3)))) (√((N : ℝ) / p)) hy2 hys hlog
    ((((range ⌈(√((N : ℝ) / p))⌉₊).filter fun p : ℕ => p.Prime ∧ ((((N : ℝ) ^ ((1 : ℝ) / 3)))) ≤ (p : ℝ))))
    (by
      intro q hq
      exact ⟨(mem_filter.mp hq).2.1, (mem_filter.mp hq).2.2,
        Nat.lt_ceil.mp (mem_range.mp (mem_filter.mp hq).1)⟩)
  have hH : (∫ t in (((N : ℝ) ^ ((1 : ℝ) / 3)))..√((N : ℝ) / p), 1 / (t * log t * log (N / (p * t)))) = ((∫ t in ((N : ℝ) ^ ((1 : ℝ) / 3))..((N : ℝ) / (p)) ^ ((1 : ℝ) / 2), 1 / (t * log t * log (N / ((p) * t))))) := by
    simp only [sqrt_eq_rpow]
  rw [hH] at hh
  have hweight : ((1 / log (N / (p * (√((N : ℝ) / p)))))) ≤ 3 / log N := by
    have hg : log (N : ℝ) / 3 ≤ log (N / (p * √(N / p))) := by
      rw [log_div hNp.ne' (mul_pos hpp hs0).ne', log_mul hpp.ne' hs0.ne', hls]
      linarith
    have hr := one_div_le_one_div_of_le (by positivity : 0 < log (N : ℝ) / 3) hg
    convert hr using 1 <;> field_simp <;> ring
  have herr : 6 / log ((((N : ℝ) ^ ((1 : ℝ) / 3)))) * ((1 / log (N / (p * (√((N : ℝ) / p)))))) ≤ 54 / log N ^ 2 := by
    calc
      _ ≤ 6 / log ((((N : ℝ) ^ ((1 : ℝ) / 3)))) * (3 / log N) := mul_le_mul_of_nonneg_left hweight
        (by rw [hly]; positivity)
      _ = _ := by rw [hly]; field_simp; ring
  exact hh.trans (by linarith [herr])

/-- The outer ((∫ t in ((prime : ℝ) ^ ((1 : ℝ) / 3))..((prime : ℝ) / (sum)) ^ ((1 : ℝ) / 2), 1 / (t * log t * log (prime / ((sum) * t))))) has coefficient cbar and a coarse logarithmic
error. This is the unconditional Abel step in BJS p. 58 equation 189. -/

private theorem outer_kernel_upper (N : ℕ) (hN : exp (exp 36) < N) :
    (∑ p ∈ (((range ⌈((N : ℝ) ^ ((1 : ℝ) / 3))⌉₊).filter (fun q : ℕ => q.Prime ∧ (N : ℝ) ^ ((1 : ℝ) / 8) ≤ (q : ℝ)))), ((∫ t in ((N : ℝ) ^ ((1 : ℝ) / 3))..((N : ℝ) / (p)) ^ ((1 : ℝ) / 2), 1 / (t * log t * log (N / ((p) * t))))) / p) ≤ (∫ β in (1 / 8 : ℝ)..(1 / 3), log (2 - 3 * β) / (β * (1 - β))) / log N +
      (384 / 7 * log (13 / 8 : ℝ)) / log N ^ 2 := by
  have hNp : (0 : ℝ) < N := (exp_pos _).trans hN
  have hLbig := large_log N hN
  have hLp : 0 < log (N : ℝ) := by linarith
  have hN1 : (1 : ℝ) < N := (one_lt_exp_iff.mpr (exp_pos 36)).trans hN
  have hz : log ((((N : ℝ) ^ ((1 : ℝ) / 8)))) = log N / 8 := by rw [log_rpow hNp]; ring
  have hy : log ((((N : ℝ) ^ ((1 : ℝ) / 3)))) = log N / 3 := by rw [log_rpow hNp]; ring
  have hz0 : 0 < (((N : ℝ) ^ ((1 : ℝ) / 8))) := rpow_pos_of_pos hNp _
  have hzy : (((N : ℝ) ^ ((1 : ℝ) / 8))) ≤ (((N : ℝ) ^ ((1 : ℝ) / 3))) := rpow_le_rpow_of_exponent_le hN1.le (by norm_num)
  have hz2 : 2 ≤ (((N : ℝ) ^ ((1 : ℝ) / 8))) := by
    have hh := add_one_le_exp (log ((((N : ℝ) ^ ((1 : ℝ) / 8)))))
    rw [exp_log hz0, hz] at hh
    linarith
  have hs := chen_weight_sum_coarse (log N) ((((N : ℝ) ^ ((1 : ℝ) / 8)))) ((((N : ℝ) ^ ((1 : ℝ) / 3)))) hLp hz2 hzy hy.le
    ((((range ⌈((N : ℝ) ^ ((1 : ℝ) / 3))⌉₊).filter (fun q : ℕ => q.Prime ∧ (N : ℝ) ^ ((1 : ℝ) / 8) ≤ (q : ℝ)))))
    (by
      intro p hp
      exact ⟨(mem_filter.mp hp).2.1, (mem_filter.mp hp).2.2,
        Nat.lt_ceil.mp (mem_range.mp (mem_filter.mp hp).1)⟩) (((fun u : ℝ => ∫ t in ((N : ℝ) ^ ((1 : ℝ) / 3))..((N : ℝ) / u) ^ ((1 : ℝ) / 2), 1 / (t * log t * log (N / (u * t))))))
    (by
      intro u hu
      have hu0 := hz0.trans_le hu.1
      have hlogu : log u / log N ≤ 1 / 3 := by
        apply (div_le_iff₀ hLp).2
        have hh := log_le_log hu0 hu.2
        rw [hy] at hh
        linarith
      have he : (N : ℝ) ^ (log u / log N) = u := by
        rw [rpow_def_of_pos hNp]
        have hh : log (N : ℝ) * (log u / log N) = log u := by field_simp
        rw [hh, exp_log hu0]
      have hh := H_rpow_eq N hN1 (log u / log N) hlogu
      rwa [he] at hh)
  rw [eq116_integral N hN, Hz_eq N hN, hz] at hs
  convert hs using 1 <;> field_simp <;> ring

/-- The reciprocal mass of the middle prime interval is at most two in the
large N domain. Derived coarse input for BJS p. 58 equation 188. -/

private theorem middle_reciprocal_le_two (N : ℕ) (hN : exp (exp 36) < N) :
    (∑ p ∈ (((range ⌈((N : ℝ) ^ ((1 : ℝ) / 3))⌉₊).filter (fun q : ℕ => q.Prime ∧ (N : ℝ) ^ ((1 : ℝ) / 8) ≤ (q : ℝ)))), (1 : ℝ) / p) ≤ 2 := by
  have hNp : (0 : ℝ) < N := (exp_pos _).trans hN
  have hLbig := large_log N hN
  have hLp : 0 < log (N : ℝ) := by linarith
  have hN1 : (1 : ℝ) < N := (one_lt_exp_iff.mpr (exp_pos 36)).trans hN
  have hz : log ((((N : ℝ) ^ ((1 : ℝ) / 8)))) = log N / 8 := by rw [log_rpow hNp]; ring
  have hy : log ((((N : ℝ) ^ ((1 : ℝ) / 3)))) = log N / 3 := by rw [log_rpow hNp]; ring
  have hz0 : 0 < (((N : ℝ) ^ ((1 : ℝ) / 8))) := rpow_pos_of_pos hNp _
  have hzy : (((N : ℝ) ^ ((1 : ℝ) / 8))) ≤ (((N : ℝ) ^ ((1 : ℝ) / 3))) := rpow_le_rpow_of_exponent_le hN1.le (by norm_num)
  have hz2 : 2 ≤ (((N : ℝ) ^ ((1 : ℝ) / 8))) := by
    have hh := add_one_le_exp (log ((((N : ℝ) ^ ((1 : ℝ) / 8)))))
    rw [exp_log hz0, hz] at hh
    linarith
  have hsum := (le_abs_self _).trans (prime_interval_error ((((N : ℝ) ^ ((1 : ℝ) / 8)))) ((((N : ℝ) ^ ((1 : ℝ) / 3)))) hz2 hzy)
  have hmain : log (log ((((N : ℝ) ^ ((1 : ℝ) / 3))))) - log (log ((((N : ℝ) ^ ((1 : ℝ) / 8))))) = log (8 / 3 : ℝ) := by
    rw [hz, hy, log_div hLp.ne' (by norm_num), log_div hLp.ne' (by norm_num),
      log_div (by norm_num : (8 : ℝ) ≠ 0) (by norm_num)]
    ring
  rw [hmain, hz] at hsum
  have he : 6 / (log (N : ℝ) / 8) = 48 / log N := by field_simp; ring
  rw [he] at hsum
  have h48 : 48 / log (N : ℝ) ≤ 1 / 3 := by
    rw [div_le_iff₀ hLp]
    linarith
  have hlog := log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 8 / 3)
  change (∑ p ∈ (((range ⌈((((N : ℝ) ^ ((1 : ℝ) / 3))))⌉₊).filter fun p : ℕ => p.Prime ∧ ((((N : ℝ) ^ ((1 : ℝ) / 8)))) ≤ (p : ℝ))), (1 : ℝ) / p) ≤ 2
  linarith

/-- The actual double kernel is at most cbar divided by log N plus an explicit
constant over log squared N. BJS pp. 57 to 58 equations 186 to 189. -/

private theorem double_kernel_upper (N : ℕ) (hN : exp (exp 36) < N) :
    ((∑ p₁ ∈ ((range ⌈((N : ℝ) ^ ((1 : ℝ) / 3))⌉₊).filter (fun q : ℕ => q.Prime ∧ (N : ℝ) ^ ((1 : ℝ) / 8) ≤ (q : ℝ))), (1 / (p₁ : ℝ)) * ∑ p₂ ∈ ((range ⌈(√((N : ℝ) / p₁))⌉₊).filter fun p : ℕ => p.Prime ∧ ((N : ℝ) ^ ((1 : ℝ) / 3)) ≤ (p : ℝ)), 1 / ((p₂ : ℝ) * log ((N : ℝ) / (p₁ * p₂))))) ≤ (∫ β in (1 / 8 : ℝ)..(1 / 3), log (2 - 3 * β) / (β * (1 - β))) / log N +
      (384 / 7 * log (13 / 8 : ℝ) + 108) / log N ^ 2 := by
  have houter := outer_kernel_upper N hN
  have hrecip := middle_reciprocal_le_two N hN
  have hstep : ((∑ p₁ ∈ ((range ⌈((N : ℝ) ^ ((1 : ℝ) / 3))⌉₊).filter (fun q : ℕ => q.Prime ∧ (N : ℝ) ^ ((1 : ℝ) / 8) ≤ (q : ℝ))), (1 / (p₁ : ℝ)) * ∑ p₂ ∈ ((range ⌈(√((N : ℝ) / p₁))⌉₊).filter fun p : ℕ => p.Prime ∧ ((N : ℝ) ^ ((1 : ℝ) / 3)) ≤ (p : ℝ)), 1 / ((p₂ : ℝ) * log ((N : ℝ) / (p₁ * p₂))))) ≤ (∑ p ∈ (((range ⌈((N : ℝ) ^ ((1 : ℝ) / 3))⌉₊).filter (fun q : ℕ => q.Prime ∧ (N : ℝ) ^ ((1 : ℝ) / 8) ≤ (q : ℝ)))), ((∫ t in ((N : ℝ) ^ ((1 : ℝ) / 3))..((N : ℝ) / (p)) ^ ((1 : ℝ) / 2), 1 / (t * log t * log (N / ((p) * t))))) / p) +
      (54 / log N ^ 2) * ∑ p ∈ (((range ⌈((N : ℝ) ^ ((1 : ℝ) / 3))⌉₊).filter (fun q : ℕ => q.Prime ∧ (N : ℝ) ^ ((1 : ℝ) / 8) ≤ (q : ℝ)))), (1 : ℝ) / p := by
    have hh := sum_le_sum (fun p hp => mul_le_mul_of_nonneg_left
      (inner_kernel_upper N hN p hp) (by positivity : 0 ≤ 1 / (p : ℝ)))
    convert hh using 1
    rw [mul_sum, ← sum_add_distrib]
    apply sum_congr rfl
    intro p hp
    ring
  calc
    ((∑ p₁ ∈ ((range ⌈((N : ℝ) ^ ((1 : ℝ) / 3))⌉₊).filter (fun q : ℕ => q.Prime ∧ (N : ℝ) ^ ((1 : ℝ) / 8) ≤ (q : ℝ))), (1 / (p₁ : ℝ)) * ∑ p₂ ∈ ((range ⌈(√((N : ℝ) / p₁))⌉₊).filter fun p : ℕ => p.Prime ∧ ((N : ℝ) ^ ((1 : ℝ) / 3)) ≤ (p : ℝ)), 1 / ((p₂ : ℝ) * log ((N : ℝ) / (p₁ * p₂))))) ≤ _ := hstep
    _ ≤ ((∫ β in (1 / 8 : ℝ)..(1 / 3), log (2 - 3 * β) / (β * (1 - β))) / log N + (384 / 7 * log (13 / 8 : ℝ)) / log N ^ 2) +
        (54 / log N ^ 2) * 2 := add_le_add houter
          (mul_le_mul_of_nonneg_left hrecip (by positivity))
    _ = _ := by ring

/-- The upper normalized double kernel coefficient is cbar with arbitrary
positive error. This is the qualitative content of BJS p. 58 equation 189. -/

private theorem double_kernel_upper_eventual (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, log N * ((∑ p₁ ∈ ((range ⌈((N : ℝ) ^ ((1 : ℝ) / 3))⌉₊).filter (fun q : ℕ => q.Prime ∧ (N : ℝ) ^ ((1 : ℝ) / 8) ≤ (q : ℝ))), (1 / (p₁ : ℝ)) * ∑ p₂ ∈ ((range ⌈(√((N : ℝ) / p₁))⌉₊).filter fun p : ℕ => p.Prime ∧ ((N : ℝ) ^ ((1 : ℝ) / 3)) ≤ (p : ℝ)), 1 / ((p₂ : ℝ) * log ((N : ℝ) / (p₁ * p₂))))) ≤ (∫ β in (1 / 8 : ℝ)..(1 / 3), log (2 - 3 * β) / (β * (1 - β))) + ε := by
  have hlog : Tendsto (fun N : ℕ => log (N : ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have herr := hlog.const_div_atTop (384 / 7 * log (13 / 8 : ℝ) + 108)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_gt_atTop (exp (exp (36 : ℝ))),
    herr.eventually (gt_mem_nhds hε)] with N hN hsmall
  have hLp : 0 < log (N : ℝ) := by have := large_log N hN; linarith
  have hh := mul_le_mul_of_nonneg_left (double_kernel_upper N hN) hLp.le
  have he : log (N : ℝ) * ((∫ β in (1 / 8 : ℝ)..(1 / 3), log (2 - 3 * β) / (β * (1 - β))) / log N +
      (384 / 7 * log (13 / 8 : ℝ) + 108) / log N ^ 2) =
      (∫ β in (1 / 8 : ℝ)..(1 / 3), log (2 - 3 * β) / (β * (1 - β))) + (384 / 7 * log (13 / 8 : ℝ) + 108) / log N := by field_simp
  rw [he] at hh
  exact hh.trans (by linarith)

/-- The exact unsifted triple mass leaf, with the two Abel upper estimates
and qualitative prime counting supplied by proofs. BJS Lemma 52. -/

private theorem triple_mass_upper :
    ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      (#(TSet N ((N : ℝ) ^ ((1 : ℝ) / 8)) ((N : ℝ) ^ ((1 : ℝ) / 3))) : ℝ)
        ≤ ((∫ β in (1 / 8 : ℝ)..(1 / 3), log (2 - 3 * β) / (β * (1 - β))) + ε) *
          ((N : ℝ) / log N) := by
  intro ε hε
  let δ := min 1 (ε / 4)
  have hδ : 0 < δ := by dsimp [δ]; exact lt_min (by norm_num) (by positivity)
  have hδ1 : δ ≤ 1 := min_le_left _ _
  have hδε : δ ≤ ε / 4 := min_le_right _ _
  have hcb : (∫ β in (1 / 8 : ℝ)..(1 / 3), log (2 - 3 * β) / (β * (1 - β))) < 1 := by
    have hh := p_cbar_lt'
    linarith
  have hδ2 : δ ^ 2 ≤ δ := by nlinarith
  have hprod := mul_le_mul_of_nonneg_left hcb.le hδ.le
  have hcoeff : (1 + δ) * ((∫ β in (1 / 8 : ℝ)..(1 / 3), log (2 - 3 * β) / (β * (1 - β))) + δ) ≤ (∫ β in (1 / 8 : ℝ)..(1 / 3), log (2 - 3 * β) / (β * (1 - β))) + ε := by nlinarith [hprod]
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp
    ((triple_count_le_double_kernel δ hδ).and
      ((double_kernel_upper_eventual δ hδ).and (eventually_ge_atTop (2 : ℕ))))
  refine ⟨N₀, fun N hN => ?_⟩
  obtain ⟨hcount, hker, hN2⟩ := hN₀ N hN
  have hNp : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hLp : 0 < log (N : ℝ) := log_pos (by exact_mod_cast (show 1 < N by omega))
  have hmain : (1 + δ) * N * ((∑ p₁ ∈ ((range ⌈((N : ℝ) ^ ((1 : ℝ) / 3))⌉₊).filter (fun q : ℕ => q.Prime ∧ (N : ℝ) ^ ((1 : ℝ) / 8) ≤ (q : ℝ))), (1 / (p₁ : ℝ)) * ∑ p₂ ∈ ((range ⌈(√((N : ℝ) / p₁))⌉₊).filter fun p : ℕ => p.Prime ∧ ((N : ℝ) ^ ((1 : ℝ) / 3)) ≤ (p : ℝ)), 1 / ((p₂ : ℝ) * log ((N : ℝ) / (p₁ * p₂))))) ≤ (1 + δ) * ((∫ β in (1 / 8 : ℝ)..(1 / 3), log (2 - 3 * β) / (β * (1 - β))) + δ) * (N / log N) := by
    have hh := mul_le_mul_of_nonneg_left hker (show 0 ≤ (1 + δ) * N / log N by positivity)
    convert hh using 1 <;> field_simp <;> ring
  exact hcount.trans (hmain.trans (mul_le_mul_of_nonneg_right hcoeff (div_nonneg hNp.le hLp.le)))
private theorem card_TSet_le :
    ∀ η : ℝ, 0 < η → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      (#(TSet N ((N : ℝ) ^ ((1 : ℝ) / 8)) ((N : ℝ) ^ ((1 : ℝ) / 3))) : ℝ)
        ≤ ((∫ β in (1 / 8 : ℝ)..(1 / 3), log (2 - 3 * β) / (β * (1 - β))) + η) * (N / log N) :=
  triple_mass_upper
private theorem card_primeFactors_le_two_log (n : ℕ) (hn : 0 < n) :
    (n.primeFactors.card : ℝ) ≤ 2 * log (n : ℝ) := by
  have hprod : ∏ p ∈ n.primeFactors, (2 : ℕ) ≤ ∏ p ∈ n.primeFactors, p :=
    Finset.prod_le_prod (fun p hp => (Nat.mem_primeFactors.mp hp).1.two_le)
  have h2 : 2 ^ n.primeFactors.card ≤ n := by
    rw [Finset.prod_const] at hprod
    exact hprod.trans (Nat.le_of_dvd hn (Nat.prod_primeFactors_dvd n))
  have hlog2 : (0.6 : ℝ) < log 2 := by linarith [Real.log_two_gt_d9]
  have h3 : ((n.primeFactors.card : ℕ) : ℝ) * log 2 ≤ log (n : ℝ) := by
    have h4 : ((2 : ℝ) ^ n.primeFactors.card) ≤ (n : ℝ) := by exact_mod_cast h2
    have h5 := Real.log_le_log (by positivity : (0 : ℝ) < (2 : ℝ) ^ n.primeFactors.card) h4
    rwa [Real.log_pow] at h5
  have h6 : (0 : ℝ) ≤ log (n : ℝ) := log_nonneg (by exact_mod_cast hn)
  nlinarith [h3, hlog2, h6]

/-- A set of primes dividing `0 < n` has at most `2 log n` elements. -/

private theorem card_primes_dvd_le_two_log (n : ℕ) (hn : 0 < n) (t : Finset ℕ)
    (ht : ∀ p ∈ t, p.Prime ∧ p ∣ n) : (t.card : ℝ) ≤ 2 * log (n : ℝ) := by
  have hsub : t ⊆ n.primeFactors := fun p hp =>
    Nat.mem_primeFactors.mpr ⟨(ht p hp).1, (ht p hp).2, hn.ne'⟩
  calc (t.card : ℝ) ≤ (n.primeFactors.card : ℝ) := by exact_mod_cast Finset.card_le_card hsub
    _ ≤ 2 * log (n : ℝ) := card_primeFactors_le_two_log n hn

private theorem log_two_le_one : log 2 ≤ 1 := by
  rw [show (1 : ℝ) = log (exp 1) from (Real.log_exp 1).symm]
  exact Real.log_le_log (by norm_num) (by linarith [Real.exp_one_gt_d9])

/-- Arithmetic core of the narrow prime window count. -/

private theorem window_arith_narrow {a ℓ : ℝ} (ha : 20 ≤ a) (h : 10000 ≤ ℓ) :
    (1 / 4 : ℝ) * a / ℓ ≤ (2 * a - 1) / (ℓ + 5) - a / (ℓ - 1) - 2 * a / (ℓ - 1) ^ 2 := by
  have h1 : 0 < ℓ - 1 := by linarith
  have h2 : 0 < ℓ + 5 := by linarith
  have h3 : 0 < ℓ := by linarith
  have hLHS : (2 * a - 1) / (ℓ + 5) - a / (ℓ - 1) =
      a * (ℓ - 7) / ((ℓ + 5) * (ℓ - 1)) - 1 / (ℓ + 5) := by
    field_simp
    ring
  have hA1 : (3 / 5 : ℝ) * a / ℓ ≤ a * (ℓ - 7) / ((ℓ + 5) * (ℓ - 1)) := by
    rw [div_le_div_iff₀ h3 (by positivity)]
    have hpoly : (0 : ℝ) ≤ 0.4 * ℓ ^ 2 - 9.4 * ℓ + 3 := by nlinarith [h]
    nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ a) hpoly, ha, h]
  have hA2 : 1 / (ℓ + 5) ≤ (1 / 10 : ℝ) * a / ℓ := by
    rw [div_le_div_iff₀ h2 h3]
    nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ a) h3.le, h]
  have hB : 2 * a / (ℓ - 1) ^ 2 ≤ (1 / 4 : ℝ) * a / ℓ := by
    rw [div_le_div_iff₀ (by positivity) h3]
    have hkey : 8 * ℓ ≤ (ℓ - 1) ^ 2 := by nlinarith [h]
    have h8 := mul_le_mul_of_nonneg_left hkey (by linarith : (0:ℝ) ≤ a)
    nlinarith [h8]
  rw [hLHS]
  have hcomb : (3 / 5 : ℝ) * a / ℓ - (1 / 10) * a / ℓ - (1 / 4) * a / ℓ = (1 / 4 : ℝ) * a / ℓ := by
    ring
  linarith [hA1, hA2, hB, hcomb]

/-- The number of primes in `(a, b]` is at least `a / (2000 log b)` when `2a ≤ b ≤ 100 a`. -/

private theorem prime_window_narrow {a b : ℝ} (ha : 20 ≤ a) (hab : 2 * a ≤ b) (_hba : b ≤ 100 * a)
    (hla : 10000 ≤ log a) (hlab : log b ≤ log a + 5)
    (hpl : ((⌊b⌋₊ : ℕ) : ℝ) / log ((⌊b⌋₊ : ℕ) : ℝ) ≤ (Nat.primeCounting ⌊b⌋₊ : ℝ))
    (hpu : (Nat.primeCounting ⌊a⌋₊ : ℝ) ≤
      ((⌊a⌋₊ : ℕ) : ℝ) / log ((⌊a⌋₊ : ℕ) : ℝ) +
        2 * (((⌊a⌋₊ : ℕ) : ℝ) / log ((⌊a⌋₊ : ℕ) : ℝ) ^ 2)) :
    a / (2000 * log b) ≤ ((Ioc ⌊a⌋₊ ⌊b⌋₊).filter Nat.Prime).card := by
  have ha0 : 0 < a := by linarith
  have hb0 : 0 < b := by linarith
  have hset : Nat.primesLE ⌊b⌋₊ \ Nat.primesLE ⌊a⌋₊ = (Ioc ⌊a⌋₊ ⌊b⌋₊).filter Nat.Prime := by
    ext p
    simp only [Finset.mem_sdiff, Nat.mem_primesLE, Finset.mem_filter, Finset.mem_Ioc]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      have hlt : ⌊a⌋₊ < p := by
        by_contra hc
        exact h3 (And.intro (by omega) h2)
      exact And.intro (And.intro hlt h1) h2
    · rintro ⟨⟨h1, h2⟩, h3⟩
      exact And.intro (And.intro h2 h3) (by rintro ⟨h4, -⟩; omega)
  have hsub : Nat.primesLE ⌊a⌋₊ ⊆ Nat.primesLE ⌊b⌋₊ :=
    Nat.primesLE_mono (Nat.floor_mono (by linarith))
  have hcast : (((Ioc ⌊a⌋₊ ⌊b⌋₊).filter Nat.Prime).card : ℝ) =
      (Nat.primeCounting ⌊b⌋₊ : ℝ) - (Nat.primeCounting ⌊a⌋₊ : ℝ) := by
    rw [← hset]
    have hcc : (((Nat.primesLE ⌊b⌋₊ \ Nat.primesLE ⌊a⌋₊).card : ℕ) : ℝ) +
        ((Nat.primesLE ⌊a⌋₊).card : ℝ) = ((Nat.primesLE ⌊b⌋₊).card : ℝ) := by
      exact_mod_cast Finset.card_sdiff_add_card_eq_card hsub
    rw [Nat.primesLE_card_eq_primeCounting, Nat.primesLE_card_eq_primeCounting] at hcc
    linarith
  rw [hcast]
  have hc1a : ((⌊a⌋₊ : ℕ) : ℝ) ≤ a := Nat.floor_le ha0.le
  have hc1lo : a - 1 ≤ ((⌊a⌋₊ : ℕ) : ℝ) := by
    have := Nat.lt_floor_add_one a; linarith
  have hc2lo : b - 1 ≤ ((⌊b⌋₊ : ℕ) : ℝ) := by
    have := Nat.lt_floor_add_one b; linarith
  have hc2hi : ((⌊b⌋₊ : ℕ) : ℝ) ≤ b := Nat.floor_le hb0.le
  have hfa : 1 ≤ ⌊a⌋₊ := Nat.floor_pos.mpr (by linarith)
  have hfb : 1 ≤ ⌊b⌋₊ := Nat.floor_pos.mpr (by linarith)
  have hc1pos : (0 : ℝ) < ((⌊a⌋₊ : ℕ) : ℝ) := by exact_mod_cast (show 0 < ⌊a⌋₊ by omega)
  have hc2pos : (0 : ℝ) < ((⌊b⌋₊ : ℕ) : ℝ) := by exact_mod_cast (show 0 < ⌊b⌋₊ by omega)
  have hlogc1pos : 0 < log ((⌊a⌋₊ : ℕ) : ℝ) := by
    apply log_pos
    have h5 : (1 : ℝ) ≤ ((⌊a⌋₊ : ℕ) : ℝ) := by exact_mod_cast hfa
    linarith
  have hlogc2pos : 0 < log ((⌊b⌋₊ : ℕ) : ℝ) := by
    apply log_pos
    have h5 : (1 : ℝ) ≤ ((⌊b⌋₊ : ℕ) : ℝ) := by exact_mod_cast hfb
    linarith
  have hlogc1lo : log a - 1 ≤ log ((⌊a⌋₊ : ℕ) : ℝ) := by
    have h1 : 0 < a / 2 := by linarith
    have h2 : a / 2 ≤ ((⌊a⌋₊ : ℕ) : ℝ) := by linarith
    have h3 := Real.log_le_log h1 h2
    rw [Real.log_div (by linarith) (by norm_num)] at h3
    linarith [log_two_le_one]
  have hlogc1hi : log ((⌊a⌋₊ : ℕ) : ℝ) ≤ log a := Real.log_le_log hc1pos hc1a
  have hlogc2hi : log ((⌊b⌋₊ : ℕ) : ℝ) ≤ log a + 5 := by
    have h4 : log ((⌊b⌋₊ : ℕ) : ℝ) ≤ log b := Real.log_le_log hc2pos hc2hi
    linarith
  have hkey : (1 / 4 : ℝ) * a / log a ≤
      ((⌊b⌋₊ : ℕ) : ℝ) / log ((⌊b⌋₊ : ℕ) : ℝ) -
        ((⌊a⌋₊ : ℕ) : ℝ) / log ((⌊a⌋₊ : ℕ) : ℝ) -
        2 * (((⌊a⌋₊ : ℕ) : ℝ) / log ((⌊a⌋₊ : ℕ) : ℝ) ^ 2) := by
    have e1 : (2 * a - 1) / (log a + 5) ≤ ((⌊b⌋₊ : ℕ) : ℝ) / log ((⌊b⌋₊ : ℕ) : ℝ) := by
      have hnum : 2 * a - 1 ≤ ((⌊b⌋₊ : ℕ) : ℝ) := by linarith
      calc (2 * a - 1) / (log a + 5) ≤ (2 * a - 1) / log ((⌊b⌋₊ : ℕ) : ℝ) :=
            div_le_div_of_nonneg_left (by linarith) hlogc2pos hlogc2hi
        _ ≤ ((⌊b⌋₊ : ℕ) : ℝ) / log ((⌊b⌋₊ : ℕ) : ℝ) :=
            div_le_div_of_nonneg_right hnum hlogc2pos.le
    have hp : 0 < log a - 1 := by linarith
    have e2 : ((⌊a⌋₊ : ℕ) : ℝ) / log ((⌊a⌋₊ : ℕ) : ℝ) ≤ a / (log a - 1) := by
      calc ((⌊a⌋₊ : ℕ) : ℝ) / log ((⌊a⌋₊ : ℕ) : ℝ) ≤ a / log ((⌊a⌋₊ : ℕ) : ℝ) :=
            div_le_div_of_nonneg_right hc1a hlogc1pos.le
        _ ≤ a / (log a - 1) := div_le_div_of_nonneg_left ha0.le hp hlogc1lo
    have e3 : 2 * (((⌊a⌋₊ : ℕ) : ℝ) / log ((⌊a⌋₊ : ℕ) : ℝ) ^ 2) ≤
        2 * a / (log a - 1) ^ 2 := by
      have hsq : (log a - 1) ^ 2 ≤ log ((⌊a⌋₊ : ℕ) : ℝ) ^ 2 :=
        pow_le_pow_left₀ (by linarith) hlogc1lo 2
      have h2 : 2 * ((⌊a⌋₊ : ℕ) : ℝ) ≤ 2 * a := by linarith
      calc 2 * (((⌊a⌋₊ : ℕ) : ℝ) / log ((⌊a⌋₊ : ℕ) : ℝ) ^ 2)
          = 2 * ((⌊a⌋₊ : ℕ) : ℝ) / log ((⌊a⌋₊ : ℕ) : ℝ) ^ 2 := by ring
        _ ≤ 2 * a / log ((⌊a⌋₊ : ℕ) : ℝ) ^ 2 :=
            div_le_div_of_nonneg_right h2 (pow_pos hlogc1pos 2).le
        _ ≤ 2 * a / (log a - 1) ^ 2 :=
            div_le_div_of_nonneg_left (by linarith) (pow_pos hp 2) hsq
    have harith := window_arith_narrow ha hla
    linarith
  have hlogab : log a ≤ log b := Real.log_le_log ha0 (by linarith)
  have hlogbpos : 0 < log b := lt_of_lt_of_le (by linarith) hlogab
  have htarget : a / (2000 * log b) ≤ (1 / 4 : ℝ) * a / log a := by
    rw [div_le_div_iff₀ (by positivity : (0 : ℝ) < 2000 * log b) (by linarith : (0 : ℝ) < log a)]
    nlinarith [hla, hlogab, ha0.le, log_pos (by norm_num : (1:ℝ) < 2)]
  linarith

/-- Arithmetic core of the deep prime window count. -/

private theorem window_arith_deep {a b ℓa ℓb : ℝ} (ha : 20 ≤ a) (hab : 100 * a ≤ b)
    (hla : 10000 ≤ ℓa) (hlab : ℓb ≤ 2 * ℓa) (hlb : 2 ≤ ℓb) :
    (1 / 4 : ℝ) * b / ℓb ≤ (b - 1) / (ℓb + 1) - a / (ℓa - 1) - 2 * a / (ℓa - 1) ^ 2 := by
  have hb0 : 0 < b := by linarith
  have hlb0 : 0 < ℓb := by linarith
  have hla1 : 0 < ℓa - 1 := by linarith
  have hlp : 0 < ℓb + 1 := by linarith
  have e1 : (1 / 3 : ℝ) * b / ℓb ≤ (b - 1) / (ℓb + 1) := by
    rw [div_le_div_iff₀ hlb0 hlp]
    nlinarith [hab, ha, hlb, hlab, hb0]
  have e2 : a / (ℓa - 1) ≤ (1 / 40 : ℝ) * b / ℓb := by
    rw [div_le_div_iff₀ hla1 hlb0]
    nlinarith [hab, ha, hla, hlab, hlb]
  have e3 : 2 * a / (ℓa - 1) ^ 2 ≤ (1 / 40 : ℝ) * b / ℓb := by
    have h2a : 2 * a ≤ b / 50 := by linarith
    have hsq : 4 * ℓb ≤ (ℓa - 1) ^ 2 := by nlinarith [hla, hlab]
    rw [div_le_div_iff₀ (by positivity) hlb0]
    have h3 : 2 * a * ℓb ≤ (b / 50) * ℓb := by nlinarith [h2a, hlb0]
    have h4 : (b / 50) * ℓb ≤ (1 / 40) * b * (ℓa - 1) ^ 2 := by nlinarith [hsq, hb0]
    linarith [h3, h4]
  have hdiff : (1 / 3 : ℝ) * b / ℓb - (1 / 40) * b / ℓb - (1 / 40) * b / ℓb =
      (17 / 60 : ℝ) * b / ℓb := by ring
  have hge : (1 / 4 : ℝ) * b / ℓb ≤ (17 / 60 : ℝ) * b / ℓb := by
    rw [div_le_div_iff₀ hlb0 hlb0]; nlinarith [hb0]
  linarith [e1, e2, e3, hdiff, hge]

/-- The number of primes in `(a, b]` is at least `b / (2000 log b)` when `100 a ≤ b`. -/

private theorem prime_window_deep {a b : ℝ} (ha : 20 ≤ a) (hab : 100 * a ≤ b)
    (hla : 10000 ≤ log a) (hlab : log b ≤ 2 * log a)
    (hpl : ((⌊b⌋₊ : ℕ) : ℝ) / log ((⌊b⌋₊ : ℕ) : ℝ) ≤ (Nat.primeCounting ⌊b⌋₊ : ℝ))
    (hpu : (Nat.primeCounting ⌊a⌋₊ : ℝ) ≤
      ((⌊a⌋₊ : ℕ) : ℝ) / log ((⌊a⌋₊ : ℕ) : ℝ) +
        2 * (((⌊a⌋₊ : ℕ) : ℝ) / log ((⌊a⌋₊ : ℕ) : ℝ) ^ 2)) :
    b / (2000 * log b) ≤ ((Ioc ⌊a⌋₊ ⌊b⌋₊).filter Nat.Prime).card := by
  have ha0 : 0 < a := by linarith
  have hb0 : 0 < b := by linarith
  have hset : Nat.primesLE ⌊b⌋₊ \ Nat.primesLE ⌊a⌋₊ = (Ioc ⌊a⌋₊ ⌊b⌋₊).filter Nat.Prime := by
    ext p
    simp only [Finset.mem_sdiff, Nat.mem_primesLE, Finset.mem_filter, Finset.mem_Ioc]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      have hlt : ⌊a⌋₊ < p := by
        by_contra hc
        exact h3 (And.intro (by omega) h2)
      exact And.intro (And.intro hlt h1) h2
    · rintro ⟨⟨h1, h2⟩, h3⟩
      exact And.intro (And.intro h2 h3) (by rintro ⟨h4, -⟩; omega)
  have hsub : Nat.primesLE ⌊a⌋₊ ⊆ Nat.primesLE ⌊b⌋₊ :=
    Nat.primesLE_mono (Nat.floor_mono (by linarith))
  have hcast : (((Ioc ⌊a⌋₊ ⌊b⌋₊).filter Nat.Prime).card : ℝ) =
      (Nat.primeCounting ⌊b⌋₊ : ℝ) - (Nat.primeCounting ⌊a⌋₊ : ℝ) := by
    rw [← hset]
    have hcc : (((Nat.primesLE ⌊b⌋₊ \ Nat.primesLE ⌊a⌋₊).card : ℕ) : ℝ) +
        ((Nat.primesLE ⌊a⌋₊).card : ℝ) = ((Nat.primesLE ⌊b⌋₊).card : ℝ) := by
      exact_mod_cast Finset.card_sdiff_add_card_eq_card hsub
    rw [Nat.primesLE_card_eq_primeCounting, Nat.primesLE_card_eq_primeCounting] at hcc
    linarith
  rw [hcast]
  have hc1a : ((⌊a⌋₊ : ℕ) : ℝ) ≤ a := Nat.floor_le ha0.le
  have hc1lo : a - 1 ≤ ((⌊a⌋₊ : ℕ) : ℝ) := by
    have := Nat.lt_floor_add_one a; linarith
  have hc2lo : b - 1 ≤ ((⌊b⌋₊ : ℕ) : ℝ) := by
    have := Nat.lt_floor_add_one b; linarith
  have hc2hi : ((⌊b⌋₊ : ℕ) : ℝ) ≤ b := Nat.floor_le hb0.le
  have hfa : 1 ≤ ⌊a⌋₊ := Nat.floor_pos.mpr (by linarith)
  have hfb : 1 ≤ ⌊b⌋₊ := Nat.floor_pos.mpr (by linarith)
  have hc1pos : (0 : ℝ) < ((⌊a⌋₊ : ℕ) : ℝ) := by exact_mod_cast (show 0 < ⌊a⌋₊ by omega)
  have hc2pos : (0 : ℝ) < ((⌊b⌋₊ : ℕ) : ℝ) := by exact_mod_cast (show 0 < ⌊b⌋₊ by omega)
  have hlogc1pos : 0 < log ((⌊a⌋₊ : ℕ) : ℝ) := by
    apply log_pos
    have h5 : (1 : ℝ) ≤ ((⌊a⌋₊ : ℕ) : ℝ) := by exact_mod_cast hfa
    linarith
  have hlogc2pos : 0 < log ((⌊b⌋₊ : ℕ) : ℝ) := by
    apply log_pos
    have h5 : (1 : ℝ) ≤ ((⌊b⌋₊ : ℕ) : ℝ) := by exact_mod_cast hfb
    linarith
  have hlogc1lo : log a - 1 ≤ log ((⌊a⌋₊ : ℕ) : ℝ) := by
    have h1 : 0 < a / 2 := by linarith
    have h2 : a / 2 ≤ ((⌊a⌋₊ : ℕ) : ℝ) := by linarith
    have h3 := Real.log_le_log h1 h2
    rw [Real.log_div (by linarith) (by norm_num)] at h3
    linarith [log_two_le_one]
  have hlogc1hi : log ((⌊a⌋₊ : ℕ) : ℝ) ≤ log a := Real.log_le_log hc1pos hc1a
  have hlogc2hi : log ((⌊b⌋₊ : ℕ) : ℝ) ≤ log b + 1 := by
    have h4 : log ((⌊b⌋₊ : ℕ) : ℝ) ≤ log b := Real.log_le_log hc2pos hc2hi
    linarith [log_two_le_one]
  have hlogb2 : 2 ≤ log b := by
    have hb2000 : (2000 : ℝ) ≤ b := by linarith
    have hexp : exp 2 < b := by
      have h1 : exp 2 = exp 1 * exp 1 := by rw [← Real.exp_add]; norm_num
      rw [h1]; nlinarith [Real.exp_pos 1, Real.exp_one_lt_d9, hb2000]
    have h2 := Real.log_le_log (Real.exp_pos 2) hexp.le
    rwa [Real.log_exp] at h2
  have hkey : (1 / 4 : ℝ) * b / log b ≤
      ((⌊b⌋₊ : ℕ) : ℝ) / log ((⌊b⌋₊ : ℕ) : ℝ) -
        ((⌊a⌋₊ : ℕ) : ℝ) / log ((⌊a⌋₊ : ℕ) : ℝ) -
        2 * (((⌊a⌋₊ : ℕ) : ℝ) / log ((⌊a⌋₊ : ℕ) : ℝ) ^ 2) := by
    have hp : 0 < log a - 1 := by linarith
    have hlb4 : 2 ≤ log b := hlogb2
    have e1 : (b - 1) / (log b + 1) ≤ ((⌊b⌋₊ : ℕ) : ℝ) / log ((⌊b⌋₊ : ℕ) : ℝ) := by
      have hnum : b - 1 ≤ ((⌊b⌋₊ : ℕ) : ℝ) := by linarith
      calc (b - 1) / (log b + 1) ≤ (b - 1) / log ((⌊b⌋₊ : ℕ) : ℝ) :=
            div_le_div_of_nonneg_left (by linarith) hlogc2pos hlogc2hi
        _ ≤ ((⌊b⌋₊ : ℕ) : ℝ) / log ((⌊b⌋₊ : ℕ) : ℝ) :=
            div_le_div_of_nonneg_right hnum hlogc2pos.le
    have e2 : ((⌊a⌋₊ : ℕ) : ℝ) / log ((⌊a⌋₊ : ℕ) : ℝ) ≤ a / (log a - 1) := by
      calc ((⌊a⌋₊ : ℕ) : ℝ) / log ((⌊a⌋₊ : ℕ) : ℝ) ≤ a / log ((⌊a⌋₊ : ℕ) : ℝ) :=
            div_le_div_of_nonneg_right hc1a hlogc1pos.le
        _ ≤ a / (log a - 1) := div_le_div_of_nonneg_left ha0.le hp hlogc1lo
    have e3 : 2 * (((⌊a⌋₊ : ℕ) : ℝ) / log ((⌊a⌋₊ : ℕ) : ℝ) ^ 2) ≤
        2 * a / (log a - 1) ^ 2 := by
      have hsq : (log a - 1) ^ 2 ≤ log ((⌊a⌋₊ : ℕ) : ℝ) ^ 2 :=
        pow_le_pow_left₀ (by linarith) hlogc1lo 2
      have h2 : 2 * ((⌊a⌋₊ : ℕ) : ℝ) ≤ 2 * a := by linarith
      calc 2 * (((⌊a⌋₊ : ℕ) : ℝ) / log ((⌊a⌋₊ : ℕ) : ℝ) ^ 2)
          = 2 * ((⌊a⌋₊ : ℕ) : ℝ) / log ((⌊a⌋₊ : ℕ) : ℝ) ^ 2 := by ring
        _ ≤ 2 * a / log ((⌊a⌋₊ : ℕ) : ℝ) ^ 2 :=
            div_le_div_of_nonneg_right h2 (pow_pos hlogc1pos 2).le
        _ ≤ 2 * a / (log a - 1) ^ 2 :=
            div_le_div_of_nonneg_left (by linarith) (pow_pos hp 2) hsq
    have harith := window_arith_deep ha hab hla hlab hlb4
    linarith
  have hlbpos : 0 < log b := by linarith [hlogb2]
  have hfin : b / (2000 * log b) ≤ (1 / 4 : ℝ) * b / log b := by
    rw [div_le_div_iff₀ (by positivity) hlbpos]
    nlinarith [hb0, hlbpos]
  linarith


/-- Any set of primes is cut down by at most `2 log N` when the primes dividing `N ≠ 0` are
removed. -/

private theorem card_filter_not_dvd_ge (N : ℕ) (hN : 0 < N) (w : Finset ℕ)
    (hw : ∀ p ∈ w, p.Prime) :
    (w.card : ℝ) - 2 * log (N : ℝ) ≤ ((w.filter (fun p => ¬ p ∣ N)).card : ℝ) := by
  have hset : w \ w.filter (fun p => ¬ p ∣ N) = w.filter (fun p => p ∣ N) := by
    ext p
    simp only [Finset.mem_sdiff, Finset.mem_filter]
    constructor
    · rintro ⟨h1, h2⟩
      exact And.intro h1 (by by_contra h3; exact h2 (And.intro h1 h3))
    · rintro ⟨h1, h2⟩
      exact And.intro h1 (by rintro ⟨-, h3⟩; exact h3 h2)
  have hb : (((w \ w.filter (fun p => ¬ p ∣ N)).card : ℕ) : ℝ) ≤ 2 * log (N : ℝ) := by
    rw [hset]
    exact card_primes_dvd_le_two_log N hN _ (fun p hp => ⟨hw p (mem_filter.mp hp).1,
      (mem_filter.mp hp).2⟩)
  have hcard := Finset.card_sdiff_add_card_eq_card (filter_subset (fun p => ¬ p ∣ N) w)
  have hcc : (((w \ w.filter (fun p => ¬ p ∣ N)).card : ℕ) : ℝ) +
      ((w.filter (fun p => ¬ p ∣ N)).card : ℝ) = (w.card : ℝ) := by
    exact_mod_cast hcard
  linarith

set_option maxHeartbeats 1600000

/-- Uniqueness of the triple decomposition `p₁ p₂ p₃` with `p₁ < q₂, q₃` and `p₂ < q₃`. -/

private theorem triple_cancel {p1 p2 p3 q1 q2 q3 : ℕ} (hp1 : p1.Prime) (hp2 : p2.Prime)
    (hq1 : q1.Prime) (hq2 : q2.Prime) (hq3 : q3.Prime)
    (h12 : p1 < q2) (h13 : p1 < q3) (h23 : p2 < q3)
    (heq : p1 * p2 * p3 = q1 * q2 * q3) : p1 = q1 ∧ p2 = q2 ∧ p3 = q3 := by
  have e1 : p1 = q1 := by
    have hdvd : p1 ∣ q1 * q2 * q3 := by
      rw [← heq]
      simpa only [mul_assoc] using dvd_mul_right p1 (p2 * p3)
    rcases hp1.dvd_mul.mp hdvd with h | h
    · rcases hp1.dvd_mul.mp h with h' | h'
      · exact (Nat.prime_dvd_prime_iff_eq hp1 hq1).mp h'
      · exact absurd ((Nat.prime_dvd_prime_iff_eq hp1 hq2).mp h') (by omega)
    · exact absurd ((Nat.prime_dvd_prime_iff_eq hp1 hq3).mp h) (by omega)
  have heq' : p1 * (p2 * p3) = q1 * (q2 * q3) := by
    rw [← mul_assoc, ← mul_assoc]
    exact heq
  rw [← e1] at heq'
  have hpp : p2 * p3 = q2 * q3 := Nat.mul_left_cancel hp1.pos heq'
  have e2 : p2 = q2 := by
    have hdvd : p2 ∣ q2 * q3 := by
      rw [← hpp]
      simpa only [mul_assoc] using dvd_mul_right p2 p3
    rcases hp2.dvd_mul.mp hdvd with h | h
    · exact (Nat.prime_dvd_prime_iff_eq hp2 hq2).mp h
    · exact absurd ((Nat.prime_dvd_prime_iff_eq hp2 hq3).mp h) (by omega)
  rw [← e2] at hpp
  have e3 : p3 = q3 := Nat.mul_left_cancel hp2.pos hpp
  exact ⟨e1, e2, e3⟩

/-- `#(TSet N N^{1/8} N^{1/3}) ≫ N / (log N)^3`: the triples with `p₁ ∈ (N^{1/8}, 2N^{1/8}]`,
`p₂ ∈ (N^{1/3}, 2N^{1/3}]`, `p₃ ∈ (2N^{1/3}, N/(8 N^{1/8} N^{1/3})]`, all avoiding the primes of
`N`, inject into `TSet N N^{1/8} N^{1/3}`. -/

private theorem card_TSet_lower :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      (N : ℝ) / (10 ^ 13 * log (N : ℝ) ^ 3) ≤
        (#(TSet N ((N : ℝ) ^ ((1 : ℝ) / 8)) ((N : ℝ) ^ ((1 : ℝ) / 3))) : ℝ) := by
  classical
  obtain ⟨N₁, hN₁⟩ : ∃ N₁ : ℕ, ∀ n : ℕ, N₁ ≤ n →
      (n : ℝ) / log (n : ℝ) ≤ (Nat.primeCounting n : ℝ) ∧
      (Nat.primeCounting n : ℝ) ≤ (n : ℝ) / log (n : ℝ) + 2 * (n : ℝ) / log (n : ℝ) ^ 2 := by
    obtain ⟨Nl, hl⟩ := LeanLab.AlmostPrimeSums.S146PiBounds.pi_lower_nat
    obtain ⟨Nu, hu⟩ := LeanLab.AlmostPrimeSums.S146PiBounds.pi_upper_nat
    exact ⟨max Nl Nu, fun n hn =>
      ⟨hl n (le_trans (le_max_left _ _) hn), hu n (le_trans (le_max_right _ _) hn)⟩⟩
  obtain ⟨x0, hx0⟩ := eventually_atTop.mp
    ((isLittleO_log_rpow_rpow_atTop (32 : ℝ) (by norm_num : (0 : ℝ) < 1 / 8)).bound one_pos)
  refine ⟨max (max (N₁ ^ 8) ⌈x0⌉₊) ⌈exp (10 ^ 6)⌉₊, fun N hN => ?_⟩
  have hNa : N₁ ^ 8 ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hN
  have hNb : ⌈x0⌉₊ ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hN
  have hNc : ⌈exp (10 ^ 6)⌉₊ ≤ N := le_trans (le_max_right _ _) hN
  have hNbig : (exp (10 ^ 6) : ℝ) ≤ (N : ℝ) := by
    have h1 : (exp (10 ^ 6) : ℝ) ≤ (⌈exp (10 ^ 6)⌉₊ : ℝ) := Nat.le_ceil _
    exact le_trans h1 (by exact_mod_cast hNc)
  have hNpos : (0 : ℝ) < N := lt_of_lt_of_le (Real.exp_pos _) hNbig
  have hN1r : (1 : ℝ) ≤ N := by
    have h1 : (1 : ℕ) ≤ N := by
      have h0 : 0 < N := by exact_mod_cast hNpos
      omega
    exact_mod_cast h1
  have hNx : x0 ≤ (N : ℝ) := Nat.ceil_le.mp hNb
  set L : ℝ := log (N : ℝ) with hLdef
  have hLbig : (10 ^ 6 : ℝ) ≤ L := by
    rw [hLdef]
    calc (10 ^ 6 : ℝ) = log (exp (10 ^ 6)) := (Real.log_exp (10 ^ 6)).symm
      _ ≤ log (N : ℝ) := Real.log_le_log (Real.exp_pos _) hNbig
  have hLpos : 0 < L := by linarith
  set Z : ℝ := (N : ℝ) ^ ((1 : ℝ) / 8) with hZdef
  set Y : ℝ := (N : ℝ) ^ ((1 : ℝ) / 3) with hYdef
  set U : ℝ := (N : ℝ) / (8 * Z * Y) with hUdef
  have hZpos : 0 < Z := Real.rpow_pos_of_pos hNpos _
  have hYpos : 0 < Y := Real.rpow_pos_of_pos hNpos _
  have hUpos : 0 < U := by rw [hUdef]; positivity
  have hlogZ : log Z = L / 8 := by rw [hZdef, hLdef, Real.log_rpow hNpos]; ring
  have hlogY : log Y = L / 3 := by rw [hYdef, hLdef, Real.log_rpow hNpos]; ring
  have hlogNnonneg : (0 : ℝ) ≤ log (N : ℝ) := by rw [← hLdef]; exact hLpos.le
  have hZfuel : L ^ (32 : ℝ) ≤ Z := by
    have h := hx0 (N : ℝ) hNx
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hlogNnonneg 32),
      abs_of_nonneg (Real.rpow_nonneg hNpos.le _), one_mul, ← hLdef, ← hZdef] at h
    exact h
  have hZbig : (10 ^ 6 : ℝ) ≤ Z := by
    have h2 : ((10 ^ 6 : ℝ)) ^ (32 : ℝ) ≤ L ^ (32 : ℝ) :=
      Real.rpow_le_rpow (by norm_num) hLbig (by norm_num)
    have h3 : (10 ^ 6 : ℝ) ≤ ((10 ^ 6 : ℝ)) ^ (32 : ℝ) := by
      rw [show ((10 : ℝ)) ^ 6 = 10 ^ (6 : ℕ) by norm_num,
        ← Real.rpow_natCast (10 : ℝ) 6, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 10)]
      norm_num
    linarith [hZfuel, h2, h3]
  have hYZ : Y = Z ^ ((8 : ℝ) / 3) := by
    rw [hYdef, hZdef, ← Real.rpow_mul hNpos.le]; norm_num
  have h2ZYs : 2 * Z < Y := by
    rw [hYZ]
    have hsplit : Z ^ ((8 : ℝ) / 3) = Z ^ (2 : ℕ) * Z ^ ((2 : ℝ) / 3) := by
      rw [← Real.rpow_natCast, ← Real.rpow_add hZpos]; norm_num
    rw [hsplit]
    have h23 : (2 : ℝ) < Z ^ ((2 : ℝ) / 3) := by
      have h1 : ((8 : ℝ)) ^ ((2 : ℝ) / 3) ≤ Z ^ ((2 : ℝ) / 3) :=
        Real.rpow_le_rpow (by norm_num) (by linarith) (by norm_num)
      have h2 : ((8 : ℝ)) ^ ((2 : ℝ) / 3) = 4 := by
        rw [show (8 : ℝ) = 2 ^ (3 : ℝ) by norm_num,
          ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
        norm_num
      linarith
    have hsq : Z ≤ Z ^ (2 : ℕ) := by nlinarith [hZbig]
    have h3 : 2 * Z < Z * Z ^ ((2 : ℝ) / 3) := by
      have := mul_lt_mul_of_pos_right h23 hZpos
      linarith
    have h4 : Z * Z ^ ((2 : ℝ) / 3) ≤ Z ^ (2 : ℕ) * Z ^ ((2 : ℝ) / 3) := by
      apply mul_le_mul_of_nonneg_right hsq (by positivity)
    linarith
  have h2ZY : 2 * Z ≤ Y := le_of_lt h2ZYs
  have hN524 : 1600 ≤ (N : ℝ) ^ ((5 : ℝ) / 24) := by
    have h1 : (exp (10 ^ 6) : ℝ) ^ ((5 : ℝ) / 24) ≤ (N : ℝ) ^ ((5 : ℝ) / 24) :=
      Real.rpow_le_rpow (Real.exp_pos _).le hNbig (by norm_num)
    have h2 : (1600 : ℝ) ≤ (exp (10 ^ 6) : ℝ) ^ ((5 : ℝ) / 24) := by
      have h3 : (exp (10 ^ 6) : ℝ) ^ ((5 : ℝ) / 24) = exp (10 ^ 6 * (5 / 24)) := by
        rw [Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp]
      rw [h3]
      have h5 : (10 : ℝ) ^ 6 * (5 / 24) + 1 ≤ exp ((10 : ℝ) ^ 6 * (5 / 24)) :=
        Real.add_one_le_exp _
      have h6 : (1600 : ℝ) ≤ (10 : ℝ) ^ 6 * (5 / 24) + 1 := by norm_num
      linarith
    linarith
  have hZY2 : Z * Y ^ 2 = (N : ℝ) ^ ((19 : ℝ) / 24) := by
    have hY2 : Y ^ 2 = (N : ℝ) ^ ((2 : ℝ) / 3) := by
      rw [hYdef, ← Real.rpow_natCast, ← Real.rpow_mul hNpos.le]
      norm_num
    rw [hZdef, hY2, ← Real.rpow_add hNpos]
    norm_num
  have h1600 : 1600 * (Z * Y ^ 2) ≤ (N : ℝ) := by
    have h1 : (N : ℝ) ^ ((19 : ℝ) / 24) * (N : ℝ) ^ ((5 : ℝ) / 24) = (N : ℝ) := by
      rw [← Real.rpow_add hNpos, show ((19:ℝ)/24 + 5/24) = 1 by norm_num, Real.rpow_one]
    have h2 : 1600 * (N : ℝ) ^ ((19 : ℝ) / 24) ≤
        (N : ℝ) ^ ((5 : ℝ) / 24) * (N : ℝ) ^ ((19 : ℝ) / 24) := by
      apply mul_le_mul_of_nonneg_right hN524 (Real.rpow_nonneg hNpos.le _)
    rw [mul_comm ((N:ℝ) ^ ((5:ℝ)/24)), h1] at h2
    rw [hZY2]
    exact h2
  have hYU : 200 * Y ≤ U := by
    rw [hUdef, le_div_iff₀ (by positivity)]
    nlinarith [h1600, hZpos, hYpos]
  -- log bounds
  have hlog2Z : log (2 * Z) = log 2 + L / 8 := by
    rw [Real.log_mul (by norm_num) hZpos.ne', hlogZ]
  have hlog2Y : log (2 * Y) = log 2 + L / 3 := by
    rw [Real.log_mul (by norm_num) hYpos.ne', hlogY]
  have hlogU : log U ≤ 2 * log (2 * Y) := by
    have h8 : log (8 : ℝ) = 3 * log 2 := by
      rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]; push_cast; ring
    have hden : log (8 * Z * Y) = log 8 + log Z + log Y := by
      rw [Real.log_mul (by positivity : (8 : ℝ) * Z ≠ 0) hYpos.ne',
        Real.log_mul (by norm_num : (8 : ℝ) ≠ 0) hZpos.ne']
    have hU' : log U = L - log 8 - L / 8 - L / 3 := by
      rw [hUdef, Real.log_div hNpos.ne' (by positivity), hden, hlogZ, hlogY, hLdef, h8]
      ring
    rw [hU', hlog2Y]
    have hlog2pos : (0 : ℝ) < log 2 := Real.log_pos (by norm_num)
    linarith
  -- the prime counting facts
  have hpi_low : ∀ m : ℕ, N₁ ≤ m → (m : ℝ) / log (m : ℝ) ≤ (Nat.primeCounting m : ℝ) :=
    fun m hm => (hN₁ m hm).1
  have hpi_up : ∀ m : ℕ, N₁ ≤ m → (Nat.primeCounting m : ℝ) ≤
      (m : ℝ) / log (m : ℝ) + 2 * (m : ℝ) / log (m : ℝ) ^ 2 := fun m hm => (hN₁ m hm).2
  have hN1Z : N₁ ≤ ⌊Z⌋₊ := by
    apply Nat.le_floor
    have h1 : ((N₁ : ℝ)) ^ 8 ≤ (N : ℝ) := by exact_mod_cast hNa
    calc (N₁ : ℝ) = ((N₁ : ℝ) ^ 8) ^ ((1 : ℝ) / 8) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
      _ ≤ (N : ℝ) ^ ((1 : ℝ) / 8) := Real.rpow_le_rpow (by positivity) h1 (by norm_num)
      _ = Z := rfl
  have hN1Z2 : N₁ ≤ ⌊2 * Z⌋₊ := le_trans hN1Z (Nat.floor_mono (by linarith))
  have hN1Y : N₁ ≤ ⌊Y⌋₊ := le_trans hN1Z (Nat.floor_mono (by linarith))
  have hN1Y2 : N₁ ≤ ⌊2 * Y⌋₊ := le_trans hN1Y (Nat.floor_mono (by linarith))
  -- the three window counts
  have hW1 : Z / (2000 * log (2 * Z)) ≤ ((Ioc ⌊Z⌋₊ ⌊2 * Z⌋₊).filter Nat.Prime).card := by
    apply prime_window_narrow (ha := by linarith) (hab := le_rfl)
      (_hba := by linarith) (hla := by rw [hlogZ]; linarith)
      (hlab := by rw [hlog2Z]; linarith [log_two_le_one, Real.log_pos (by norm_num : (1:ℝ) < 2)])
      (hpl := hpi_low _ hN1Z2) (hpu := by have h := hpi_up _ hN1Z; convert h using 2 <;> ring)
  have hW2 : Y / (2000 * log (2 * Y)) ≤ ((Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊).filter Nat.Prime).card := by
    apply prime_window_narrow (ha := by linarith) (hab := le_rfl)
      (_hba := by linarith) (hla := by rw [hlogY]; linarith)
      (hlab := by rw [hlog2Y]; linarith [log_two_le_one, Real.log_pos (by norm_num : (1:ℝ) < 2)])
      (hpl := hpi_low _ hN1Y2) (hpu := by have h := hpi_up _ hN1Y; convert h using 2 <;> ring)
  have hW3 : U / (2000 * log U) ≤ ((Ioc ⌊2 * Y⌋₊ ⌊U⌋₊).filter Nat.Prime).card := by
    apply prime_window_deep (ha := by linarith) (hab := by linarith)
      (hla := by rw [hlog2Y]; linarith [Real.log_pos (by norm_num : (1:ℝ) < 2)]) (hlab := hlogU)
      (hpl := hpi_low _ (le_trans hN1Y2 (Nat.floor_mono (by linarith : 2 * Y ≤ U))))
      (hpu := by have h := hpi_up _ hN1Y2; convert h using 2 <;> ring)
  -- remove the primes dividing `N`
  set A1 : Finset ℕ := (Ioc ⌊Z⌋₊ ⌊2 * Z⌋₊).filter (fun p => p.Prime ∧ ¬ p ∣ N) with hA1
  set A2 : Finset ℕ := (Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊).filter (fun p => p.Prime ∧ ¬ p ∣ N) with hA2
  set A3 : Finset ℕ := (Ioc ⌊2 * Y⌋₊ ⌊U⌋₊).filter (fun p => p.Prime ∧ ¬ p ∣ N) with hA3
  have hA1' : A1 = ((Ioc ⌊Z⌋₊ ⌊2 * Z⌋₊).filter Nat.Prime).filter (fun p => ¬ p ∣ N) := by
    rw [hA1, Finset.filter_filter]
  have hA2' : A2 = ((Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊).filter Nat.Prime).filter (fun p => ¬ p ∣ N) := by
    rw [hA2, Finset.filter_filter]
  have hA3' : A3 = ((Ioc ⌊2 * Y⌋₊ ⌊U⌋₊).filter Nat.Prime).filter (fun p => ¬ p ∣ N) := by
    rw [hA3, Finset.filter_filter]
  have h2L : (2 : ℝ) * log (N : ℝ) = 2 * L := by rw [hLdef]
  have hN0 : 0 < N := by exact_mod_cast hNpos
  have hstep1 : Z / (2000 * log (2 * Z)) - 2 * L ≤
      (((Ioc ⌊Z⌋₊ ⌊2 * Z⌋₊).filter Nat.Prime).card : ℝ) - 2 * log (N : ℝ) := by
    rw [h2L]; exact sub_le_sub_right hW1 _
  have hclean1 : Z / (2000 * log (2 * Z)) - 2 * L ≤ (A1.card : ℝ) := by
    rw [hA1']
    exact le_trans hstep1 (card_filter_not_dvd_ge N hN0 _ (fun p hp => (mem_filter.mp hp).2))
  have hstep2 : Y / (2000 * log (2 * Y)) - 2 * L ≤
      (((Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊).filter Nat.Prime).card : ℝ) - 2 * log (N : ℝ) := by
    rw [h2L]; exact sub_le_sub_right hW2 _
  have hclean2 : Y / (2000 * log (2 * Y)) - 2 * L ≤ (A2.card : ℝ) := by
    rw [hA2']
    exact le_trans hstep2 (card_filter_not_dvd_ge N hN0 _ (fun p hp => (mem_filter.mp hp).2))
  have hstep3 : U / (2000 * log U) - 2 * L ≤
      (((Ioc ⌊2 * Y⌋₊ ⌊U⌋₊).filter Nat.Prime).card : ℝ) - 2 * log (N : ℝ) := by
    rw [h2L]; exact sub_le_sub_right hW3 _
  have hclean3 : U / (2000 * log U) - 2 * L ≤ (A3.card : ℝ) := by
    rw [hA3']
    exact le_trans hstep3 (card_filter_not_dvd_ge N hN0 _ (fun p hp => (mem_filter.mp hp).2))

  -- `T` contains the products of the three windows
  have hmem : ∀ x ∈ (A1.product A2).product A3,
      x.1.1 * x.1.2 * x.2 ∈ TSet N Z Y := by
    rintro ⟨⟨p1, p2⟩, p3⟩ hx
    change p1 * p2 * p3 ∈ TSet N Z Y
    obtain ⟨hx1, hp3⟩ := Finset.mem_product.mp hx
    obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hx1
    obtain ⟨hi1, hP1, hD1⟩ := mem_filter.mp hp1
    obtain ⟨hi2, hP2, hD2⟩ := mem_filter.mp hp2
    obtain ⟨hi3, hP3, hD3⟩ := mem_filter.mp hp3
    obtain ⟨hl1, hu1⟩ := mem_Ioc.mp hi1
    obtain ⟨hl2, hu2⟩ := mem_Ioc.mp hi2
    obtain ⟨hl3, hu3⟩ := mem_Ioc.mp hi3
    have f1 : Z ≤ (p1 : ℝ) := by
      have h1 : (((⌊Z⌋₊ + 1 : ℕ)) : ℝ) ≤ (p1 : ℝ) := by
        exact_mod_cast Nat.succ_le_of_lt hl1
      push_cast at h1
      have h2 : Z < ((⌊Z⌋₊ : ℕ) : ℝ) + 1 := Nat.lt_floor_add_one Z
      linarith
    have f2 : (p1 : ℝ) < Y := by
      have h1 : (p1 : ℝ) ≤ ((⌊2 * Z⌋₊ : ℕ) : ℝ) := by exact_mod_cast hu1
      have h2 : ((⌊2 * Z⌋₊ : ℕ) : ℝ) ≤ 2 * Z := Nat.floor_le (by positivity)
      linarith [h2ZYs]
    have f3 : Y ≤ (p2 : ℝ) := by
      have h1 : (((⌊Y⌋₊ + 1 : ℕ)) : ℝ) ≤ (p2 : ℝ) := by
        exact_mod_cast Nat.succ_le_of_lt hl2
      push_cast at h1
      have h2 : Y < ((⌊Y⌋₊ : ℕ) : ℝ) + 1 := Nat.lt_floor_add_one Y
      linarith
    have f4 : p2 ≤ p3 := le_trans hu2 (le_of_lt hl3)
    have f5 : p1 * p2 * p3 < N := by
      have g1 : (p1 : ℝ) ≤ 2 * Z := by
        have h1 : (p1 : ℝ) ≤ ((⌊2 * Z⌋₊ : ℕ) : ℝ) := by exact_mod_cast hu1
        have h2 : ((⌊2 * Z⌋₊ : ℕ) : ℝ) ≤ 2 * Z := Nat.floor_le (by positivity)
        linarith
      have g2 : (p2 : ℝ) ≤ 2 * Y := by
        have h1 : (p2 : ℝ) ≤ ((⌊2 * Y⌋₊ : ℕ) : ℝ) := by exact_mod_cast hu2
        have h2 : ((⌊2 * Y⌋₊ : ℕ) : ℝ) ≤ 2 * Y := Nat.floor_le (by positivity)
        linarith
      have g3 : (p3 : ℝ) ≤ U := by
        have h1 : (p3 : ℝ) ≤ ((⌊U⌋₊ : ℕ) : ℝ) := by exact_mod_cast hu3
        have h2 : ((⌊U⌋₊ : ℕ) : ℝ) ≤ U := Nat.floor_le (by positivity)
        linarith
      have hp1nn : (0 : ℝ) ≤ (p1 : ℝ) := by positivity
      have hp2nn : (0 : ℝ) ≤ (p2 : ℝ) := by positivity
      have hp3nn : (0 : ℝ) ≤ (p3 : ℝ) := by positivity
      have hZ2Y : (0 : ℝ) ≤ 2 * Z := by linarith
      have g4 : (p1 : ℝ) * (p2 : ℝ) * (p3 : ℝ) ≤ (2 * Z) * (2 * Y) * U := by
        apply mul_le_mul (mul_le_mul g1 g2 hp2nn hZ2Y) g3 hp3nn (by positivity)
      have g5 : (2 * Z) * (2 * Y) * U = (N : ℝ) / 2 := by
        rw [hUdef]
        field_simp
        ring
      have g6 : ((p1 * p2 * p3 : ℕ) : ℝ) = (p1 : ℝ) * (p2 : ℝ) * (p3 : ℝ) := by
        push_cast
        ring
      have g7 : ((p1 * p2 * p3 : ℕ) : ℝ) < (N : ℝ) := by
        rw [g6]
        linarith
      exact_mod_cast g7
    have f6 : Nat.Coprime (p1 * p2 * p3) N := by
      have c1 : Nat.Coprime p1 N := (Nat.Prime.coprime_iff_not_dvd hP1).mpr hD1
      have c2 : Nat.Coprime p2 N := (Nat.Prime.coprime_iff_not_dvd hP2).mpr hD2
      have c3 : Nat.Coprime p3 N := (Nat.Prime.coprime_iff_not_dvd hP3).mpr hD3
      exact (c1.mul_left c2).mul_left c3
    exact mem_filter.mpr ⟨mem_range.mpr f5, f6, p1, p2, p3, hP1, hP2, hP3, f1, f2, f3, f4, rfl⟩
  have hinj : ∀ x ∈ (A1.product A2).product A3, ∀ y ∈ (A1.product A2).product A3,
      x.1.1 * x.1.2 * x.2 = y.1.1 * y.1.2 * y.2 → x = y := by
    intro x hx y hy heq
    obtain ⟨⟨p1, p2⟩, p3⟩ := x
    obtain ⟨⟨q1, q2⟩, q3⟩ := y
    simp only at heq
    obtain ⟨hx1, hp3⟩ := Finset.mem_product.mp hx
    obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hx1
    obtain ⟨hy1, hq3⟩ := Finset.mem_product.mp hy
    obtain ⟨hq1, hq2⟩ := Finset.mem_product.mp hy1
    obtain ⟨hi1, hP1, -⟩ := mem_filter.mp hp1
    obtain ⟨hi2, hP2, -⟩ := mem_filter.mp hp2
    obtain ⟨hi3, hP3, -⟩ := mem_filter.mp hp3
    obtain ⟨-, hu1⟩ := mem_Ioc.mp hi1
    obtain ⟨-, hu2⟩ := mem_Ioc.mp hi2
    obtain ⟨hl3, -⟩ := mem_Ioc.mp hi3
    obtain ⟨hi1', hQ1, -⟩ := mem_filter.mp hq1
    obtain ⟨hi2', hQ2, -⟩ := mem_filter.mp hq2
    obtain ⟨hi3', hQ3, -⟩ := mem_filter.mp hq3
    obtain ⟨-, hu1'⟩ := mem_Ioc.mp hi1'
    have hlt12 : (p1 : ℝ) < Y := by
      have h1 : (p1 : ℝ) ≤ ((⌊2 * Z⌋₊ : ℕ) : ℝ) := by exact_mod_cast hu1
      have h2 : ((⌊2 * Z⌋₊ : ℕ) : ℝ) ≤ 2 * Z := Nat.floor_le (by positivity)
      linarith [h2ZYs]
    have hl2' : ⌊Y⌋₊ < q2 := (mem_Ioc.mp hi2').1
    have hle2 : Y ≤ (q2 : ℝ) := by
      have h1 : (((⌊Y⌋₊ + 1 : ℕ)) : ℝ) ≤ (q2 : ℝ) := by
        exact_mod_cast Nat.succ_le_of_lt hl2'
      push_cast at h1
      have h2 : Y < ((⌊Y⌋₊ : ℕ) : ℝ) + 1 := Nat.lt_floor_add_one Y
      linarith
    have hle3 : Y ≤ (q3 : ℝ) := by
      have h3 : q2 ≤ q3 := le_trans (mem_Ioc.mp hi2').2 (le_of_lt (mem_Ioc.mp hi3').1)
      have h5 : (q2 : ℝ) ≤ (q3 : ℝ) := by exact_mod_cast h3
      linarith
    have hp1q2 : p1 < q2 := by
      have h : (p1 : ℝ) < (q2 : ℝ) := lt_of_lt_of_le hlt12 hle2
      exact_mod_cast h
    have hp1q3 : p1 < q3 := by
      have h : (p1 : ℝ) < (q3 : ℝ) := lt_of_lt_of_le hlt12 hle3
      exact_mod_cast h
    have hl3' : ⌊2 * Y⌋₊ < q3 := (mem_Ioc.mp hi3').1
    have hp2q3 : p2 < q3 := lt_of_le_of_lt hu2 hl3'
    obtain ⟨e1, e2, e3⟩ := triple_cancel hP1 hP2 hQ1 hQ2 hQ3 hp1q2 hp1q3 hp2q3 heq
    subst e1
    subst e2
    subst e3
    rfl
  have hsub : (((A1.product A2).product A3).image (fun x : (ℕ × ℕ) × ℕ => x.1.1 * x.1.2 * x.2))
      ⊆ TSet N Z Y := by
    rintro m hm
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hm
    exact hmem x hx
  have hcardimg : ((((A1.product A2).product A3).image
      (fun x : (ℕ × ℕ) × ℕ => x.1.1 * x.1.2 * x.2)).card : ℝ) =
      (((A1.product A2).product A3).card : ℝ) := by
    rw [card_image_of_injOn hinj]
  have hTS : (((A1.product A2).product A3).card : ℝ) ≤
      (#(TSet N Z Y) : ℝ) := by
    rw [← hcardimg]
    exact_mod_cast Finset.card_le_card hsub
  have hScard : (((A1.product A2).product A3).card : ℝ) =
      (A1.card : ℝ) * (A2.card : ℝ) * (A3.card : ℝ) := by
    have h1 : ((A1.product A2).product A3).card = (A1.product A2).card * A3.card :=
      Finset.card_product _ _
    have h2 : (A1.product A2).card = A1.card * A2.card := Finset.card_product _ _
    rw [h1, h2]
    push_cast
    ring
  -- final arithmetic
  have hZx : 8000 * L ^ 2 ≤ Z := by
    have hL2 : (8000 : ℝ) ≤ L ^ 2 := by nlinarith [hLbig]
    have h2 : (8000 : ℝ) * L ^ 2 ≤ L ^ 4 := by
      have h3 := mul_le_mul_of_nonneg_right hL2 (by positivity : (0:ℝ) ≤ L ^ 2)
      nlinarith [h3]
    have h3 : L ^ 4 ≤ L ^ (32 : ℝ) := by
      rw [← Real.rpow_natCast (L) 4]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
    linarith [h2, h3, hZfuel]
  have h2L : 2 * L ≤ Z / (4000 * L) := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith [hZx]
  have hden1 : 0 < log (2 * Z) := by
    rw [hlog2Z]; linarith [Real.log_pos (by norm_num : (1:ℝ) < 2)]
  have hden2 : 0 < log (2 * Y) := by
    rw [hlog2Y]; linarith [Real.log_pos (by norm_num : (1:ℝ) < 2)]
  have hY1 : (1 : ℝ) ≤ Y := by
    rw [hYZ]
    exact Real.one_le_rpow (by linarith [hZbig] : (1 : ℝ) ≤ Z) (by norm_num)
  have hden3 : 0 < log U := by
    apply log_pos
    have h1 : (200 : ℝ) * Y ≥ 200 := by nlinarith [hY1]
    linarith [hYU]
  have hle1 : log (2 * Z) ≤ L := by rw [hlog2Z]; linarith [log_two_le_one]
  have hle2 : log (2 * Y) ≤ L := by rw [hlog2Y]; linarith [log_two_le_one]
  have hle3 : log U ≤ L := by
    have h8 : log (8 : ℝ) = 3 * log 2 := by
      rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]; push_cast; ring
    have hden : log (8 * Z * Y) = log 8 + log Z + log Y := by
      rw [Real.log_mul (by positivity : (8 : ℝ) * Z ≠ 0) hYpos.ne',
        Real.log_mul (by norm_num : (8 : ℝ) ≠ 0) hZpos.ne']
    have hU' : log U = L - log 8 - L / 8 - L / 3 := by
      rw [hUdef, Real.log_div hNpos.ne' (by positivity), hden, hlogZ, hlogY, hLdef, h8]
      ring
    rw [hU']; linarith
  have hA1lo : Z / (4000 * L) ≤ (A1.card : ℝ) := by
    have ha : Z / (4000 * L) + 2 * L ≤ Z / (2000 * L) := by
      have he : Z / (2000 * L) = Z / (4000 * L) + Z / (4000 * L) := by
        field_simp
        ring
      linarith [h2L, he]
    have hb : Z / (2000 * L) ≤ Z / (2000 * log (2 * Z)) := by
      apply div_le_div_of_nonneg_left hZpos.le (by positivity)
      linarith [hle1]
    linarith [hclean1, ha, hb]
  have hA2lo : Y / (4000 * L) ≤ (A2.card : ℝ) := by
    have ha : Y / (4000 * L) + 2 * L ≤ Y / (2000 * L) := by
      have he : Y / (2000 * L) = Y / (4000 * L) + Y / (4000 * L) := by
        field_simp
        ring
      have hYx : 8000 * L ^ 2 ≤ Y := by
        have h4 : Z ≤ Y := by linarith [h2ZY]
        linarith [hZx, h4]
      have h2L' : 2 * L ≤ Y / (4000 * L) := by
        rw [le_div_iff₀ (by positivity)]
        linarith [hYx]
      linarith [h2L', he]
    have hb : Y / (2000 * L) ≤ Y / (2000 * log (2 * Y)) := by
      apply div_le_div_of_nonneg_left hYpos.le (by positivity)
      linarith [hle2]
    linarith [hclean2, ha, hb]
  have hA3lo : U / (4000 * L) ≤ (A3.card : ℝ) := by
    have ha : U / (4000 * L) + 2 * L ≤ U / (2000 * L) := by
      have he : U / (2000 * L) = U / (4000 * L) + U / (4000 * L) := by
        field_simp
        ring
      have hUbig : 8000 * L ^ 2 ≤ U := by
        have h5 : 200 * Y ≤ U := hYU
        have hYb : 8000 * L ^ 2 ≤ Y := by
          have h4 : Z ≤ Y := by linarith [h2ZY]
          linarith [hZx, h4]
        linarith
      have h2L' : 2 * L ≤ U / (4000 * L) := by
        rw [le_div_iff₀ (by positivity)]
        linarith [hUbig]
      linarith [h2L', he]
    have hb : U / (2000 * L) ≤ U / (2000 * log U) := by
      apply div_le_div_of_nonneg_left hUpos.le (by positivity)
      linarith [hle3]
    linarith [hclean3, ha, hb]
  -- combine
  have hprod : Z / (4000 * L) * (Y / (4000 * L)) * (U / (4000 * L)) ≤
      (A1.card : ℝ) * (A2.card : ℝ) * (A3.card : ℝ) := by
    have h1 : (0 : ℝ) ≤ Z / (4000 * L) := by positivity
    have h2 : (0 : ℝ) ≤ Y / (4000 * L) := by positivity
    have h3 : (0 : ℝ) ≤ (A1.card : ℝ) := by positivity
    have h4 : (0 : ℝ) ≤ (A2.card : ℝ) := by positivity
    have h5 : Z / (4000 * L) * (Y / (4000 * L)) ≤ (A1.card : ℝ) * (A2.card : ℝ) :=
      mul_le_mul hA1lo hA2lo (by positivity) h3
    exact mul_le_mul h5 hA3lo (by positivity) (by positivity)
  have hZYU : Z * Y * U = (N : ℝ) / 8 := by
    rw [hUdef]
    field_simp
    try ring
  have hfinal : (N : ℝ) / (10 ^ 13 * L ^ 3) ≤
      Z / (4000 * L) * (Y / (4000 * L)) * (U / (4000 * L)) := by
    have he : Z / (4000 * L) * (Y / (4000 * L)) * (U / (4000 * L)) =
        Z * Y * U / (64 * 10 ^ 9 * L ^ 3) := by
      field_simp
      try ring
    rw [he, hZYU]
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < 10 ^ 13 * L ^ 3)]
    have he3 : ((N : ℝ) / 8 / (64 * 10 ^ 9 * L ^ 3)) * (10 ^ 13 * L ^ 3) =
        (N : ℝ) * (10 ^ 13 / (8 * 64 * 10 ^ 9)) := by
      field_simp
      try ring
    have h4 : (1 : ℝ) ≤ 10 ^ 13 / (8 * 64 * 10 ^ 9) := by norm_num
    nlinarith [he3, h4, hNpos]
  have hTL : (N : ℝ) / (10 ^ 13 * L ^ 3) ≤ (A1.card : ℝ) * (A2.card : ℝ) * (A3.card : ℝ) :=
    le_trans hfinal hprod
  rw [hLdef] at hTL ⊢
  rw [← hScard] at hTL
  exact le_trans hTL hTS

private theorem s3_two_lt_third {N P p : ℕ}
    (hP : P = ∏ q ∈ (range N).filter (fun q : ℕ => q.Prime ∧ 2 < q ∧
      (q : ℝ) < (N : ℝ) ^ ((1 : ℝ) / 3) ∧ ¬ q ∣ N), q)
    (hp : p ∈ P.primeFactors) : 2 < p := by
  have hpp := Nat.prime_of_mem_primeFactors hp
  have hd := Nat.dvd_of_mem_primeFactors hp
  rw [hP] at hd
  obtain ⟨q, hq, hpq⟩ := (Prime.dvd_finsetProd_iff hpp.prime _).mp hd
  obtain ⟨-, hq1, hq2, -⟩ := mem_filter.mp hq
  rw [(Nat.prime_dvd_prime_iff_eq hpp hq1).mp hpq]
  exact hq2

/-- `leaf_linearDensity_totient` with the same statement, from the two leaves. -/

private theorem s3_linearDensity_third :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (N P : ℕ),
      P = ∏ q ∈ (range N).filter (fun q : ℕ => q.Prime ∧ 2 < q ∧
        (q : ℝ) < (N : ℝ) ^ ((1 : ℝ) / 3) ∧ ¬ q ∣ N), q →
      ∀ (w w' : ℝ), 2 ≤ w → w < w' →
      ∏ p ∈ P.primeFactors.filter
          (fun p : ℕ => w ≤ (p : ℝ) ∧ (p : ℝ) < w'),
        (1 - 1 / ((p : ℝ) - 1))⁻¹ ≤ log w' / log w * (1 + K / log w) := by
  obtain ⟨K1, hK1, hM⟩ := s3_mertens_block_subset
  obtain ⟨K2, hK2, hE⟩ := s3_extra_factor_tail
  refine ⟨K1 + K2 + K1 * K2 / log 2, by positivity, fun N P hP w w' hw hww' => ?_⟩
  set S := P.primeFactors.filter
    (fun p : ℕ => w ≤ (p : ℝ) ∧ (p : ℝ) < w')
  have hmem : ∀ p ∈ S, p.Prime ∧ 2 < p ∧ w ≤ (p : ℝ) ∧ (p : ℝ) < w' := by
    intro p hp
    obtain ⟨hp1, hp2, hp3⟩ := mem_filter.mp hp
    exact ⟨Nat.prime_of_mem_primeFactors hp1, s3_two_lt_third hP hp1, hp2, hp3⟩
  have hsplit : ∏ p ∈ S, (1 - 1 / ((p : ℝ) - 1))⁻¹ =
      (∏ p ∈ S, (1 - 1 / (p : ℝ))⁻¹) * ∏ p ∈ S, (1 + 1 / ((p : ℝ) * ((p : ℝ) - 2))) := by
    rw [← prod_mul_distrib]
    refine prod_congr rfl fun p hp => ?_
    have h3 : (3 : ℝ) ≤ p := by
      have := (hmem p hp).2.1; exact_mod_cast this
    exact s3_local_factor_split h3
  have hA := hM S w w' hw hww' (fun p hp => ⟨(hmem p hp).1, (hmem p hp).2.2⟩)
  have hB := hE S w hw (fun p hp => ⟨(hmem p hp).1, (hmem p hp).2.1, (hmem p hp).2.2.1⟩)
  have hBnn : 0 ≤ ∏ p ∈ S, (1 + 1 / ((p : ℝ) * ((p : ℝ) - 2))) := by
    refine prod_nonneg fun p hp => ?_
    have h3 : (3 : ℝ) ≤ p := by
      have := (hmem p hp).2.1; exact_mod_cast this
    have : 0 ≤ 1 / ((p : ℝ) * ((p : ℝ) - 2)) := by
      apply div_nonneg zero_le_one; nlinarith
    linarith
  have hL2 : 0 < log 2 := log_pos (by norm_num)
  have hLw : log 2 ≤ log w := log_le_log (by norm_num) hw
  have hL : 0 < log w := lt_of_lt_of_le hL2 hLw
  have hL' : 0 < log w' := log_pos (by linarith)
  have hR1 : 0 ≤ log w' / log w * (1 + K1 / log w) := by positivity
  rw [hsplit]
  calc (∏ p ∈ S, (1 - 1 / (p : ℝ))⁻¹) * ∏ p ∈ S, (1 + 1 / ((p : ℝ) * ((p : ℝ) - 2)))
      ≤ (log w' / log w * (1 + K1 / log w)) * (1 + K2 / log w) :=
        mul_le_mul hA hB hBnn hR1
    _ ≤ log w' / log w * (1 + (K1 + K2 + K1 * K2 / log 2) / log w) := by
        rw [mul_assoc]
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        have hq : K1 * K2 / log w / log w ≤ K1 * K2 / log 2 / log w := by
          apply div_le_div_of_nonneg_right _ hL.le
          exact div_le_div_of_nonneg_left (by positivity) hL2 hLw
        have : (1 + K1 / log w) * (1 + K2 / log w) =
            1 + (K1 + K2) / log w + K1 * K2 / log w / log w := by
          field_simp; ring
        rw [this]
        have : 1 + (K1 + K2 + K1 * K2 / log 2) / log w =
            1 + (K1 + K2) / log w + K1 * K2 / log 2 / log w := by
          field_simp; ring
        rw [this]; linarith

/-- The prime factors of the switched primorial are exactly its index set. -/

private theorem sB_primeFactors (N : ℕ) (P : ℕ) (hP : P = (∏ p ∈ (range N).filter (fun p : ℕ => p.Prime ∧ 2 < p ∧
      (p : ℝ) < (N : ℝ) ^ ((1 : ℝ) / 3) ∧ ¬ p ∣ N), p)) :
    P.primeFactors = (range N).filter (fun p : ℕ => p.Prime ∧ 2 < p ∧
      (p : ℝ) < (N : ℝ) ^ ((1 : ℝ) / 3) ∧ ¬ p ∣ N) := by
  subst hP
  
  exact Nat.primeFactors_prod (fun p hp => (mem_filter.mp hp).2.1)

/-- On `B`, coprimality with the sifting primorial `P(y) = ∏_{2 < p < N^{1/3}, p ∤ N} p` is
exactly the sifting condition `SiftedBy N N^{1/3}`: if `r ∣ N` and `r ∣ N − m` then `r ∣ m`,
against `(m, N) = 1`, and `r = 2` is excluded because `N` is even. BJS (109). -/

private theorem sB_coprime_iff_sifted (N : ℕ) (hN : Even N) (hN1 : 1 ≤ N) (P : ℕ)
    (hP : P = (∏ p ∈ (range N).filter (fun p : ℕ => p.Prime ∧ 2 < p ∧
      (p : ℝ) < (N : ℝ) ^ ((1 : ℝ) / 3) ∧ ¬ p ∣ N), p)) (b : ℕ) :
    Nat.Coprime P b ↔ SiftedBy N ((N : ℝ) ^ ((1 : ℝ) / 3)) b := by
  have hN1r : (1 : ℝ) ≤ N := by exact_mod_cast hN1
  have hyN : (N : ℝ) ^ ((1 : ℝ) / 3) ≤ N := by
    calc (N : ℝ) ^ ((1 : ℝ) / 3) ≤ (N : ℝ) ^ (1 : ℝ) :=
          rpow_le_rpow_of_exponent_le hN1r (by norm_num)
      _ = N := rpow_one _
  constructor
  · rintro h3 r hr hry hrN hrb
    have hrT : r ∈ (range N).filter (fun p : ℕ => p.Prime ∧ 2 < p ∧
        (p : ℝ) < (N : ℝ) ^ ((1 : ℝ) / 3) ∧ ¬ p ∣ N) := by
      refine mem_filter.mpr ⟨mem_range.mpr ?_, hr, ?_, hry, hrN⟩
      · have : (r : ℝ) < N := lt_of_lt_of_le hry hyN
        exact_mod_cast this
      · rcases Nat.lt_or_ge 2 r with h | h
        · exact h
        · have hr2 : r = 2 := Nat.le_antisymm h hr.two_le
          subst hr2
          exact absurd (even_iff_two_dvd.mp hN) hrN
    rw [hP] at h3
    
    have h4 := Nat.coprime_prod_left_iff.mp h3 r hrT
    exact (Nat.Prime.coprime_iff_not_dvd hr).mp h4 hrb
  · intro h3
    rw [hP]
    
    apply Nat.coprime_prod_left_iff.mpr
    intro r hr
    obtain ⟨-, hr1, -, hr3, hr4⟩ := mem_filter.mp hr
    exact (Nat.Prime.coprime_iff_not_dvd hr1).mpr (h3 r hr1 hr3 hr4)

/-- The sieve problem for `B = {N − m : m ∈ T}` with support `B`, mass `X = |T|`, density
`g(d) = 1/φ(d)` on the divisors of the switched primorial and remainders
`r_d = #B_d − |T|/φ(d)`. BJS p. 59 equations 186 to 191 at `z = N^{1/8}`, `y = N^{1/3}`. -/

private theorem sB_instance (N : ℕ) (hN : Even N) (hN1 : 1 ≤ N) (P : ℕ)
    (hP : P = (∏ p ∈ (range N).filter (fun p : ℕ => p.Prime ∧ 2 < p ∧
      (p : ℝ) < (N : ℝ) ^ ((1 : ℝ) / 3) ∧ ¬ p ∣ N), p)) :
    ∃ s : BoundingSieve, s.prodPrimes = P ∧
      s.totalMass = (#(TSet N ((N : ℝ) ^ ((1 : ℝ) / 8)) ((N : ℝ) ^ ((1 : ℝ) / 3))) : ℝ) ∧
      (∀ p ∈ s.prodPrimes.primeFactors, s.nu p = 1 / ((p : ℝ) - 1)) ∧
      s.siftedSum = (SB N ((N : ℝ) ^ ((1 : ℝ) / 8)) ((N : ℝ) ^ ((1 : ℝ) / 3)) : ℝ) ∧
      ∀ d ∈ s.prodPrimes.divisors, s.rem d =
        (#((BSet N ((N : ℝ) ^ ((1 : ℝ) / 8)) ((N : ℝ) ^ ((1 : ℝ) / 3))).filter (d ∣ ·)) : ℝ)
          - (#(TSet N ((N : ℝ) ^ ((1 : ℝ) / 8)) ((N : ℝ) ^ ((1 : ℝ) / 3))) : ℝ) / (d.totient : ℝ) := by
  classical
  have hpf := sB_primeFactors N P hP
  have hsq : Squarefree P := by
    rw [hP]
    
    apply Finset.squarefree_prod_of_pairwise_isCoprime
    · intro p hp q' hq' hpq
      exact Nat.coprime_iff_isRelPrime.mp
        ((Nat.coprime_primes (mem_filter.mp hp).2.1 (mem_filter.mp hq').2.1).mpr hpq)
    · intro p hp; exact (mem_filter.mp hp).2.1.squarefree
  let nu : ArithmeticFunction ℝ := ⟨fun d => 1 / (d.totient : ℝ), by simp⟩
  have hnu : ∀ d, nu d = 1 / (d.totient : ℝ) := fun d => rfl
  have hnu_mult : nu.IsMultiplicative := by
    refine ⟨by rw [hnu]; simp, fun {m n} hmn => ?_⟩
    rw [hnu, hnu, hnu, Nat.totient_mul hmn]; push_cast; rw [one_div_mul_one_div]
  have hmemP : ∀ p, p.Prime → p ∣ P → 2 < p := by
    intro p hp hd
    have hmem : p ∈ P.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hd, hsq.ne_zero⟩
    rw [hpf] at hmem
    exact (mem_filter.mp hmem).2.2.1
  refine ⟨BoundingSieve.mk (BSet N ((N : ℝ) ^ ((1 : ℝ) / 8)) ((N : ℝ) ^ ((1 : ℝ) / 3))) P hsq
      (fun _ => 1) (fun _ => zero_le_one)
      (#(TSet N ((N : ℝ) ^ ((1 : ℝ) / 8)) ((N : ℝ) ^ ((1 : ℝ) / 3))) : ℝ)
      nu hnu_mult ?_ ?_, rfl, rfl, ?_, ?_, ?_⟩
  · intro p hp _
    rw [hnu]; have := Nat.totient_pos.mpr hp.pos; positivity
  · intro p hp hd
    have h2 := hmemP p hp hd
    rw [hnu, Nat.totient_prime hp]
    have h3 : (2 : ℝ) ≤ ((p - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ p - 1)
    rw [div_lt_one (by linarith)]; linarith
  · intro p hp
    have hp' := Nat.prime_of_mem_primeFactors hp
    show nu p = _
    rw [hnu, Nat.totient_prime hp', Nat.cast_sub hp'.one_le, Nat.cast_one]
  · show (∑ d ∈ BSet N ((N : ℝ) ^ ((1 : ℝ) / 8)) ((N : ℝ) ^ ((1 : ℝ) / 3)),
        if Nat.Coprime P d then (1 : ℝ) else 0) = _
    rw [sum_boole]
    have hS : (BSet N ((N : ℝ) ^ ((1 : ℝ) / 8)) ((N : ℝ) ^ ((1 : ℝ) / 3))).filter
          (fun d => Nat.Coprime P d) =
        (BSet N ((N : ℝ) ^ ((1 : ℝ) / 8)) ((N : ℝ) ^ ((1 : ℝ) / 3))).filter
          (SiftedBy N ((N : ℝ) ^ ((1 : ℝ) / 3))) := by
      apply filter_congr
      intro b _
      exact sB_coprime_iff_sifted N hN hN1 P hP b
    rw [hS]
    unfold SB
    rfl
  · intro d _
    show (∑ n ∈ BSet N ((N : ℝ) ^ ((1 : ℝ) / 8)) ((N : ℝ) ^ ((1 : ℝ) / 3)),
        if d ∣ n then (1 : ℝ) else 0) - nu d *
        (#(TSet N ((N : ℝ) ^ ((1 : ℝ) / 8)) ((N : ℝ) ^ ((1 : ℝ) / 3))) : ℝ) = _
    rw [sum_boole, hnu]; ring

/-- For `0 < b` and `b / 3 ≤ a`, the relative sieve error `a^{-1/3}` is at most
`3 b^{-1/3}`, so the linear sieve error term is dominated by `C (log N)^{-1/3}`. -/

private theorem sB_error_factor {a b : ℝ} (hb : 0 < b) (ha : b / 3 ≤ a) :
    a ^ (-(1 / 3 : ℝ)) ≤ 3 * b ^ (-(1 / 3 : ℝ)) := by
  have hc : (-(1 / 3 : ℝ)) ≤ 0 := by norm_num
  have ha0 : 0 < a := by linarith
  have h1 : a ^ (-(1 / 3 : ℝ)) ≤ (b / 3) ^ (-(1 / 3 : ℝ)) :=
    Real.rpow_le_rpow_of_nonpos (by linarith) ha hc
  have hbc : 0 < b ^ (-(1 / 3 : ℝ)) := Real.rpow_pos_of_pos hb _
  have h2 : (b / 3) ^ (-(1 / 3 : ℝ)) = b ^ (-(1 / 3 : ℝ)) / (3 : ℝ) ^ (-(1 / 3 : ℝ)) :=
    Real.div_rpow hb.le (by norm_num) (-(1 / 3 : ℝ))
  have h4 : 0 < (3 : ℝ) ^ (-(1 / 3 : ℝ)) := Real.rpow_pos_of_pos (by norm_num) _
  have h3 : (1 : ℝ) ≤ 3 * (3 : ℝ) ^ (-(1 / 3 : ℝ)) := by
    have h := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ (3 : ℝ))
      (by norm_num : (-(1 : ℝ)) ≤ -(1 / 3 : ℝ))
    rw [Real.rpow_neg_one] at h
    nlinarith [h]
  calc a ^ (-(1 / 3 : ℝ)) ≤ (b / 3) ^ (-(1 / 3 : ℝ)) := h1
    _ = b ^ (-(1 / 3 : ℝ)) / (3 : ℝ) ^ (-(1 / 3 : ℝ)) := h2
    _ ≤ 3 * b ^ (-(1 / 3 : ℝ)) := by
        rw [div_le_iff₀ h4]
        have h5 : b ^ (-(1 / 3 : ℝ)) * 1 ≤
            b ^ (-(1 / 3 : ℝ)) * (3 * (3 : ℝ) ^ (-(1 / 3 : ℝ))) :=
          mul_le_mul_of_nonneg_left h3 hbc.le
        linarith [h5]

/-- `F(s) ≤ F(3/2)(1 + η/4)` for the switched sieve parameter `s = log D / log N^{1/3}`. -/

private theorem sB_Fsieve_le (B η : ℝ) (hB : 0 < B) (hη : 0 < η) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → (3 : ℝ) ≤ log (N : ℝ) →
      Decomp1527a.Fsieve (log (((√(N : ℝ) / log (N : ℝ) ^ (B)))) / log ((N : ℝ) ^ ((1 : ℝ) / 3)))
        ≤ (4 * exp eulerMascheroniConstant / 3) * (1 + η / 4) := by
  set c : ℝ := η / (8 + 2 * η) with hcdef
  have hcpos : 0 < c := by rw [hcdef]; positivity
  have hlittle : (fun x : ℝ => log x) =o[atTop] (fun x : ℝ => x) := Real.isLittleO_log_id_atTop
  have hε : (0 : ℝ) < c / B := div_pos hcpos hB
  have hev : ∀ᶠ x : ℝ in atTop, |log x| ≤ (c / B) * |x| := hlittle.bound hε
  obtain ⟨x0, hx0⟩ := eventually_atTop.mp hev
  refine ⟨max ⌈exp (max x0 1)⌉₊ 3, fun N hN hL3 => ?_⟩
  have hN3 : 3 ≤ N := le_trans (le_max_right _ _) hN
  have hNpos : (0 : ℝ) < N := by
    have h3 : (3 : ℝ) ≤ N := by exact_mod_cast hN3
    linarith
  set L : ℝ := log (N : ℝ) with hLdef
  have hLpos : 0 < L := by linarith
  have hLge : max x0 1 ≤ L := by
    rw [hLdef]
    have h1 : (exp (max x0 1) : ℝ) ≤ (⌈exp (max x0 1)⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : ((⌈exp (max x0 1)⌉₊ : ℕ) : ℝ) ≤ (N : ℝ) := by
      exact_mod_cast (le_trans (le_max_left _ _) hN)
    calc max x0 1 = log (exp (max x0 1)) := (Real.log_exp _).symm
      _ ≤ log (N : ℝ) := Real.log_le_log (Real.exp_pos _) (le_trans h1 h2)
  have hx0L : x0 ≤ L := le_trans (le_max_left _ _) hLge
  have hlogL : log L ≤ (c / B) * L := by
    have h := hx0 L hx0L
    have h1' : log L ≤ |log L| := le_abs_self _
    rw [abs_of_pos hLpos] at h
    linarith [h, h1']
  have hBle : B * log L ≤ c * L := by
    have h := mul_le_mul_of_nonneg_left hlogL hB.le
    have h2 : B * ((c / B) * L) = c * L := by field_simp
    linarith [h, h2]
  have hlogD : log (((√(N : ℝ) / log (N : ℝ) ^ (B)))) = L / 2 - B * log L := by
    rw [Real.log_div (Real.sqrt_pos.mpr hNpos).ne'
      (Real.rpow_pos_of_pos hLpos B).ne', Real.log_sqrt hNpos.le,
      Real.log_rpow hLpos, hLdef]
  have hlogy : log ((N : ℝ) ^ ((1 : ℝ) / 3)) = L / 3 := by
    rw [Real.log_rpow hNpos, hLdef]; ring
  have hkey : (3 : ℝ) / 2 - 3 * c = 3 / (2 + η / 2) := by
    rw [hcdef]
    field_simp
    try ring
  have hsform : log (((√(N : ℝ) / log (N : ℝ) ^ (B)))) / log ((N : ℝ) ^ ((1 : ℝ) / 3)) =
      3 / 2 - 3 * B * log L / L := by
    rw [hlogD, hlogy]
    field_simp
    try ring
  have hs1 : 3 / (2 + η / 2) ≤
      log (((√(N : ℝ) / log (N : ℝ) ^ (B)))) / log ((N : ℝ) ^ ((1 : ℝ) / 3)) := by
    rw [hsform, ← hkey]
    have h : 3 * B * log L / L ≤ 3 * c := by
      rw [div_le_iff₀ hLpos]
      nlinarith [hBle]
    linarith
  have hs3 : log (((√(N : ℝ) / log (N : ℝ) ^ (B)))) / log ((N : ℝ) ^ ((1 : ℝ) / 3)) ≤ 3 := by
    rw [hsform]
    have hlogLnn : 0 ≤ log L := log_nonneg (by linarith)
    have h1 : 0 ≤ 3 * B * log L / L := by positivity
    linarith
  have hspos : 0 < log (((√(N : ℝ) / log (N : ℝ) ^ (B)))) / log ((N : ℝ) ^ ((1 : ℝ) / 3)) :=
    lt_of_lt_of_le (by positivity) hs1
  have hEpos : (0 : ℝ) < exp eulerMascheroniConstant := Real.exp_pos _
  rw [Decomp1527a.Fsieve, if_pos hs3]
  have h2 : (2 * exp eulerMascheroniConstant) /
      (log (((√(N : ℝ) / log (N : ℝ) ^ (B)))) / log ((N : ℝ) ^ ((1 : ℝ) / 3))) ≤
      (2 * exp eulerMascheroniConstant) / (3 / (2 + η / 2)) :=
    div_le_div_of_nonneg_left (by positivity) (by positivity) hs1
  have h3 : (2 * exp eulerMascheroniConstant) / (3 / (2 + η / 2)) =
      (4 * exp eulerMascheroniConstant / 3) * (1 + η / 4) := by
    field_simp
    ring
  linarith [h2, h3]

set_option maxHeartbeats 1600000

/-- BJS p. 59 equation 191, the upper linear sieve applied to `B` at `y = N^{1/3}`,
level `D = ((√(N : ℝ) / log (N : ℝ) ^ (B`))), mass `#T`, `g(d) = 1/φ(d)`, with a varying relative error
`O((log N)^{-1/3})`. Iwaniec 1980 Rosser sieve, or Halberstam and Richert Theorem 8.4
with an improved error; Theorem 11.1 alone has the weaker error
`(log log D)^{3/4} (log D)^{-1/4}`. Class HARD. -/

private theorem sB_sieve_upper_aux (B : ℝ) (hB : 0 < B) :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ N : ℕ, Even N → N₀ ≤ N →
      (SB N ((N : ℝ) ^ ((1 : ℝ) / 8)) ((N : ℝ) ^ ((1 : ℝ) / 3)) : ℝ)
        ≤ (#(TSet N ((N : ℝ) ^ ((1 : ℝ) / 8)) ((N : ℝ) ^ ((1 : ℝ) / 3))) : ℝ) *
            ((∏ p ∈ (range N).filter (fun p : ℕ => p.Prime ∧ 2 < p ∧ (p : ℝ) < (N : ℝ) ^ ((1 : ℝ) / 3) ∧ ¬ p ∣ N), (1 - 1 / ((p : ℝ) - 1)))) *
            Decomp1527a.Fsieve (log (((√(N : ℝ) / log (N : ℝ) ^ (B)))) / log ((N : ℝ) ^ ((1 : ℝ) / 3)))
          + C * ((#(TSet N ((N : ℝ) ^ ((1 : ℝ) / 8)) ((N : ℝ) ^ ((1 : ℝ) / 3))) : ℝ) *
              ((∏ p ∈ (range N).filter (fun p : ℕ => p.Prime ∧ 2 < p ∧ (p : ℝ) < (N : ℝ) ^ ((1 : ℝ) / 3) ∧ ¬ p ∣ N), (1 - 1 / ((p : ℝ) - 1))))) / log N ^ ((1 : ℝ) / 3)
          + ∑ d ∈ (∏ p ∈ (range N).filter (fun p : ℕ => p.Prime ∧ 2 < p ∧
      (p : ℝ) < (N : ℝ) ^ ((1 : ℝ) / 3) ∧ ¬ p ∣ N), p).divisors.filter (fun d : ℕ => (d : ℝ) < ((√(N : ℝ) / log (N : ℝ) ^ (B)))),
      |(#((BSet N ((N : ℝ) ^ ((1 : ℝ) / 8)) ((N : ℝ) ^ ((1 : ℝ) / 3))).filter (d ∣ ·)) : ℝ)
        - (#(TSet N ((N : ℝ) ^ ((1 : ℝ) / 8)) ((N : ℝ) ^ ((1 : ℝ) / 3))) : ℝ) /
            (d.totient : ℝ)| := by
  obtain ⟨K, hK, hden⟩ := s3_linearDensity_third
  obtain ⟨C, hC, hjr⟩ := Decomp1527b.jr_upper K hK
  obtain ⟨Nlog, hlog⟩ := s7_BlogL_le B hB
  refine ⟨3 * C, by positivity, max (max Nlog 4096) 3, fun N hEven hN => ?_⟩
  simp only [max_le_iff] at hN
  obtain ⟨⟨hNlog, hN4096⟩, hN3⟩ := hN
  have hNr : (4096 : ℝ) ≤ N := by exact_mod_cast hN4096
  have hN0 : (0 : ℝ) < N := by linarith
  have hL1 : 1 ≤ log (N : ℝ) := by
    rw [← log_exp 1]
    exact log_le_log (exp_pos 1) (by have := exp_one_lt_d9; linarith)
  have hLpos : 0 < log (N : ℝ) := by linarith
  set L := log (N : ℝ) with hLdef
  set z : ℝ := (N : ℝ) ^ ((1 : ℝ) / 3) with hz
  set D : ℝ := ((√(N : ℝ) / log (N : ℝ) ^ (B))) with hDdef
  set P : ℕ := (∏ p ∈ (range N).filter (fun p : ℕ => p.Prime ∧ 2 < p ∧
      (p : ℝ) < (N : ℝ) ^ ((1 : ℝ) / 3) ∧ ¬ p ∣ N), p) with hPdef
  set X : ℝ := (#(TSet N ((N : ℝ) ^ ((1 : ℝ) / 8)) ((N : ℝ) ^ ((1 : ℝ) / 3))) : ℝ) with hXdef
  set V : ℝ := ((∏ p ∈ (range N).filter (fun p : ℕ => p.Prime ∧ 2 < p ∧ (p : ℝ) < (N : ℝ) ^ (((1 : ℝ) / 3)) ∧ ¬ p ∣ N), (1 - 1 / ((p : ℝ) - 1)))) with hVdef
  have hz2 : 2 ≤ z := by
    rw [hz, show (2 : ℝ) = (8 : ℝ) ^ ((1 : ℝ) / 3) by
      rw [show (8 : ℝ) = (2 : ℝ) ^ (3 : ℝ) by norm_num,
        ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num]
    exact Real.rpow_le_rpow (by norm_num) (by linarith) (by norm_num)
  have hzpos : 0 < z := Real.rpow_pos_of_pos hN0 _
  have hLBpos : 0 < log (N : ℝ) ^ B := Real.rpow_pos_of_pos hLpos B
  have hLB1 : 1 ≤ log (N : ℝ) ^ B := Real.one_le_rpow hL1 hB.le
  -- `(log N)^B ≤ N^{1/24}` from the logarithmic bound
  have hlogB : log (N : ℝ) ^ B ≤ (N : ℝ) ^ ((1 : ℝ) / 24) := by
    have h1 : log (N : ℝ) ^ B = exp (B * log (log (N : ℝ))) := by
      rw [Real.rpow_def_of_pos hLpos]
      congr 1
      ring
    have h3 : (N : ℝ) ^ ((1 : ℝ) / 24) = exp (log (N : ℝ) / 24) := by
      rw [Real.rpow_def_of_pos hN0]
      congr 1
      ring
    rw [h1, h3]
    exact exp_le_exp.mpr (hlog N hNlog)
  have hDpos : 0 < D := by
    rw [hDdef]
    exact div_pos (Real.sqrt_pos.mpr hN0) hLBpos
  -- `z ≤ D`
  have hzD : z ≤ D := by
    rw [hz, hDdef]
    rw [le_div_iff₀ hLBpos]
    calc (N : ℝ) ^ ((1 : ℝ) / 3) * log (N : ℝ) ^ B
        ≤ (N : ℝ) ^ ((1 : ℝ) / 3) * (N : ℝ) ^ ((1 : ℝ) / 24) :=
          mul_le_mul_of_nonneg_left hlogB (by positivity)
      _ = (N : ℝ) ^ ((3 : ℝ) / 8) := by
          rw [← Real.rpow_add hN0]; norm_num
      _ ≤ (N : ℝ) ^ ((1 : ℝ) / 2) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
      _ = √(N : ℝ) := (Real.sqrt_eq_rpow N).symm
  -- `D ≤ z^5`
  have hDz : D ≤ z ^ 5 := by
    have h1 : D ≤ √(N : ℝ) := by
      rw [hDdef]
      rw [div_le_iff₀ hLBpos]
      calc √(N : ℝ) = √(N : ℝ) * 1 := by ring
        _ ≤ √(N : ℝ) * log (N : ℝ) ^ B :=
            mul_le_mul_of_nonneg_left hLB1 (Real.sqrt_nonneg N)
    have h2 : √(N : ℝ) ≤ z ^ 5 := by
      have h5 : ((N : ℝ) ^ ((1 : ℝ) / 3)) ^ (5 : ℕ) = (N : ℝ) ^ ((5 : ℝ) / 3) := by
        rw [← Real.rpow_natCast ((N : ℝ) ^ ((1 : ℝ) / 3)) 5, ← Real.rpow_mul hN0.le]
        norm_num
      rw [hz, h5, Real.sqrt_eq_rpow]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
    exact h1.trans h2
  -- the sieve instance
  obtain ⟨s, hsP, hsX, hsnu, hsS, hsrem⟩ := sB_instance N hEven (by omega : 1 ≤ N) P hPdef
  have hsp : s.prodPrimes.primeFactors = (range N).filter (fun p : ℕ => p.Prime ∧ 2 < p ∧
      (p : ℝ) < (N : ℝ) ^ ((1 : ℝ) / 3) ∧ ¬ p ∣ N) := by
    rw [hsP]
    exact sB_primeFactors N P hPdef
  have hPsmall : ∀ p ∈ s.prodPrimes.primeFactors, (p : ℝ) < z := by
    intro p hp
    rw [hsp, ← hz] at hp
    exact (mem_filter.mp hp).2.2.2.1
  have hLD : Decomp1527b.LinearDensity s K := by
    intro w w' hw hww'
    have h := hden N P hPdef w w' hw hww'
    have hprod : ∏ p ∈ s.prodPrimes.primeFactors.filter
          (fun p : ℕ => w ≤ (p : ℝ) ∧ (p : ℝ) < w'), (1 - s.nu p)⁻¹ =
        ∏ p ∈ P.primeFactors.filter
          (fun p : ℕ => w ≤ (p : ℝ) ∧ (p : ℝ) < w'), (1 - 1 / ((p : ℝ) - 1))⁻¹ := by
      rw [hsP]
      apply Finset.prod_congr rfl
      intro p hp
      have hp' : p ∈ s.prodPrimes.primeFactors := by rw [hsP]; exact (mem_filter.mp hp).1
      rw [hsnu p hp']
    rw [hprod]
    exact h
  have hXt : 0 ≤ s.totalMass := by rw [hsX]; positivity
  have hmain := hjr s z D hz2 hzD hDz hPsmall hLD hXt
  have hVs : (∏ p ∈ s.prodPrimes.primeFactors, (1 - s.nu p)) = V := by
    rw [hsp, hVdef]
    apply Finset.prod_congr rfl
    intro p hp
    have hp' : p ∈ s.prodPrimes.primeFactors := by rw [hsp]; exact hp
    rw [hsnu p hp']
  -- the remainder is `switchedRemainder`
  have hremc : (∑ d ∈ s.prodPrimes.divisors.filter (fun d : ℕ => (d : ℝ) < D), |s.rem d|)
      = ∑ d ∈ (∏ p ∈ (range N).filter (fun p : ℕ => p.Prime ∧ 2 < p ∧
      (p : ℝ) < (N : ℝ) ^ ((1 : ℝ) / 3) ∧ ¬ p ∣ N), p).divisors.filter (fun d : ℕ => (d : ℝ) < ((√(N : ℝ) / log (N : ℝ) ^ (B)))),
      |(#((BSet N ((N : ℝ) ^ ((1 : ℝ) / 8)) ((N : ℝ) ^ ((1 : ℝ) / 3))).filter (d ∣ ·)) : ℝ)
        - (#(TSet N ((N : ℝ) ^ ((1 : ℝ) / 8)) ((N : ℝ) ^ ((1 : ℝ) / 3))) : ℝ) /
            (d.totient : ℝ)| := by
    
    rw [← hDdef, hsP, ← hPdef]
    apply Finset.sum_congr rfl
    intro d hd
    obtain ⟨hd1, hd2⟩ := mem_filter.mp hd
    rw [hsrem d (by rw [hsP, hPdef]; exact hd1)]
  -- the relative sieve error term
  have hLd : log (N : ℝ) / 3 ≤ log D := by
    rw [hDdef]
    rw [log_div (Real.sqrt_pos.mpr hN0).ne' hLBpos.ne', Real.log_sqrt hN0.le, log_rpow hLpos]
    linarith [hlog N hNlog]
  have herrL : log D ^ (-(1 / 3 : ℝ)) ≤ 3 * log (N : ℝ) ^ (-(1 / 3 : ℝ)) :=
    sB_error_factor hLpos hLd
  have hX0 : 0 ≤ X := by rw [hXdef]; positivity
  have hV0 : 0 ≤ V := by rw [hVdef]; exact (sieveProduct_pos _ _).le
  rw [hsS, hsX, hVs, hremc] at hmain
  have hF : Decomp1527a.Fsieve (log D / log z) = Decomp1527a.Fsieve (log (((√(N : ℝ) / log (N : ℝ) ^ (B)))) / log ((N : ℝ) ^ ((1 : ℝ) / 3))) := by
    rw [hDdef, hz]
  have hErr : X * V * (C * log D ^ (-(1 / 3 : ℝ))) ≤
      3 * C * (X * V) / log (N : ℝ) ^ ((1 : ℝ) / 3) := by
    have h1 : C * log D ^ (-(1 / 3 : ℝ)) ≤ 3 * C * log (N : ℝ) ^ (-(1 / 3 : ℝ)) := by
      calc C * log D ^ (-(1 / 3 : ℝ)) ≤ C * (3 * log (N : ℝ) ^ (-(1 / 3 : ℝ))) :=
            mul_le_mul_of_nonneg_left herrL hC.le
        _ = 3 * C * log (N : ℝ) ^ (-(1 / 3 : ℝ)) := by ring
    have h2 : X * V * (C * log D ^ (-(1 / 3 : ℝ))) ≤
        X * V * (3 * C * log (N : ℝ) ^ (-(1 / 3 : ℝ))) :=
      mul_le_mul_of_nonneg_left h1 (by positivity)
    have h3 : X * V * (3 * C * log (N : ℝ) ^ (-(1 / 3 : ℝ))) =
        3 * C * (X * V) / log (N : ℝ) ^ ((1 : ℝ) / 3) := by
      rw [Real.rpow_neg hLpos.le (1 / 3)]
      ring
    rw [← h3]
    exact h2
  calc (SB N ((N : ℝ) ^ ((1 : ℝ) / 8)) ((N : ℝ) ^ ((1 : ℝ) / 3)) : ℝ)
      ≤ X * (V * (Decomp1527a.Fsieve (log D / log z) + C * log D ^ (-(1 / 3 : ℝ)))) + ∑ d ∈ (∏ p ∈ (range N).filter (fun p : ℕ => p.Prime ∧ 2 < p ∧
      (p : ℝ) < (N : ℝ) ^ ((1 : ℝ) / 3) ∧ ¬ p ∣ N), p).divisors.filter (fun d : ℕ => (d : ℝ) < ((√(N : ℝ) / log (N : ℝ) ^ (B)))),
      |(#((BSet N ((N : ℝ) ^ ((1 : ℝ) / 8)) ((N : ℝ) ^ ((1 : ℝ) / 3))).filter (d ∣ ·)) : ℝ)
        - (#(TSet N ((N : ℝ) ^ ((1 : ℝ) / 8)) ((N : ℝ) ^ ((1 : ℝ) / 3))) : ℝ) /
            (d.totient : ℝ)| :=
        hmain
    _ = X * V * Decomp1527a.Fsieve (log D / log z) + X * V * (C * log D ^ (-(1 / 3 : ℝ)))
          + ∑ d ∈ (∏ p ∈ (range N).filter (fun p : ℕ => p.Prime ∧ 2 < p ∧
      (p : ℝ) < (N : ℝ) ^ ((1 : ℝ) / 3) ∧ ¬ p ∣ N), p).divisors.filter (fun d : ℕ => (d : ℝ) < ((√(N : ℝ) / log (N : ℝ) ^ (B)))),
      |(#((BSet N ((N : ℝ) ^ ((1 : ℝ) / 8)) ((N : ℝ) ^ ((1 : ℝ) / 3))).filter (d ∣ ·)) : ℝ)
        - (#(TSet N ((N : ℝ) ^ ((1 : ℝ) / 8)) ((N : ℝ) ^ ((1 : ℝ) / 3))) : ℝ) /
            (d.totient : ℝ)| := by ring
    _ ≤ X * V * Decomp1527a.Fsieve (log (((√(N : ℝ) / log (N : ℝ) ^ (B)))) / log ((N : ℝ) ^ ((1 : ℝ) / 3)))
          + 3 * C * (X * V) / log (N : ℝ) ^ ((1 : ℝ) / 3) + ∑ d ∈ (∏ p ∈ (range N).filter (fun p : ℕ => p.Prime ∧ 2 < p ∧
      (p : ℝ) < (N : ℝ) ^ ((1 : ℝ) / 3) ∧ ¬ p ∣ N), p).divisors.filter (fun d : ℕ => (d : ℝ) < ((√(N : ℝ) / log (N : ℝ) ^ (B)))),
      |(#((BSet N ((N : ℝ) ^ ((1 : ℝ) / 8)) ((N : ℝ) ^ ((1 : ℝ) / 3))).filter (d ∣ ·)) : ℝ)
        - (#(TSet N ((N : ℝ) ^ ((1 : ℝ) / 8)) ((N : ℝ) ^ ((1 : ℝ) / 3))) : ℝ) /
            (d.totient : ℝ)| := by
        rw [hF]
        linarith [hErr]
    _ = (X * V) * Decomp1527a.Fsieve (log (((√(N : ℝ) / log (N : ℝ) ^ (B)))) / log ((N : ℝ) ^ ((1 : ℝ) / 3)))
          + 3 * C * (X * V) / log (N : ℝ) ^ ((1 : ℝ) / 3) + ∑ d ∈ (∏ p ∈ (range N).filter (fun p : ℕ => p.Prime ∧ 2 < p ∧
      (p : ℝ) < (N : ℝ) ^ ((1 : ℝ) / 3) ∧ ¬ p ∣ N), p).divisors.filter (fun d : ℕ => (d : ℝ) < ((√(N : ℝ) / log (N : ℝ) ^ (B)))),
      |(#((BSet N ((N : ℝ) ^ ((1 : ℝ) / 8)) ((N : ℝ) ^ ((1 : ℝ) / 3))).filter (d ∣ ·)) : ℝ)
        - (#(TSet N ((N : ℝ) ^ ((1 : ℝ) / 8)) ((N : ℝ) ^ ((1 : ℝ) / 3))) : ℝ) /
            (d.totient : ℝ)| := by ring
    _ = _ := by rw [hVdef, hXdef]


/-- LEAF: BJS pp. 59 to 60 remainder calculation: for some level exponent `B`, the
switched remainder is at most `C N / (log N)^5`. Follows from the proved conditional
`remainder_bset_full_mass_of_levelBVTriples` with `A = 5`, since divisors of `P(y)`
below `D` are coprime to `N` and lie in `[1, ⌊D⌋]`, together with
`N^{7/8} (1 + log D)^2 ≤ N / (log N)^5` for large `N`. Class MEDIUM. -/

private theorem sB_remainder_le (h : LevelBVTriples) :
    ∃ B C : ℝ, 0 < B ∧ 0 < C ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      ∑ d ∈ (∏ p ∈ (range N).filter (fun p : ℕ => p.Prime ∧ 2 < p ∧
      (p : ℝ) < (N : ℝ) ^ ((1 : ℝ) / 3) ∧ ¬ p ∣ N), p).divisors.filter (fun d : ℕ => (d : ℝ) < ((√(N : ℝ) / log (N : ℝ) ^ (B)))),
      |(#((BSet N ((N : ℝ) ^ ((1 : ℝ) / 8)) ((N : ℝ) ^ ((1 : ℝ) / 3))).filter (d ∣ ·)) : ℝ)
        - (#(TSet N ((N : ℝ) ^ ((1 : ℝ) / 8)) ((N : ℝ) ^ ((1 : ℝ) / 3))) : ℝ) /
            (d.totient : ℝ)| ≤ C * N / log N ^ 5 := by
  obtain ⟨K, hK, hA⟩ := remainder_bset_full_mass_of_levelBVTriples h
  obtain ⟨B0, C0, hBC⟩ := hA 5 (by norm_num)
  have hlo := (isLittleO_log_rpow_rpow_atTop (7 : ℝ)
    (show (0 : ℝ) < 1 / 8 by norm_num)).bound one_pos
  obtain ⟨x0, hx0⟩ := eventually_atTop.mp hlo
  set c1 : ℝ := 1 / 2 + |B0| with hc1
  have hc1pos : 0 < c1 := by positivity
  refine ⟨max B0 1, |C0| + K * (1 + c1) ^ 2, by positivity, by positivity,
    max 3 ⌈x0⌉₊, fun N hN => ?_⟩
  have hN3 : 3 ≤ N := le_of_max_le_left hN
  have hNx : x0 ≤ (N : ℝ) := Nat.ceil_le.mp (le_of_max_le_right hN)
  have hNr : (3 : ℝ) ≤ N := by exact_mod_cast hN3
  have hNpos : (0 : ℝ) < N := by linarith
  have hL1 : 1 ≤ log (N : ℝ) := by
    rw [← log_exp 1]
    exact log_le_log (exp_pos 1) (by have := exp_one_lt_d9; linarith)
  have hmain := hBC N (by omega)
  simp only at hmain
  have hlo' := hx0 N hNx
  set L := log (N : ℝ) with hL
  have hLpos : 0 < L := by linarith
  set z : ℝ := (N : ℝ) ^ ((1 : ℝ) / 8) with hz
  have hzpos : 0 < z := rpow_pos_of_pos hNpos _
  have h5 : L ^ (7 : ℕ) ≤ z := by
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (rpow_nonneg hLpos.le _),
      abs_of_nonneg hzpos.le, one_mul] at hlo'
    have : L ^ (7 : ℝ) = L ^ (7 : ℕ) := by exact_mod_cast Real.rpow_natCast L 7
    rw [← this]; exact hlo'
  have h3 : L ^ (5 : ℝ) = L ^ 5 := by exact_mod_cast Real.rpow_natCast L 5
  rw [h3] at hmain
  set D0 := ⌊√(N : ℝ) / L ^ B0⌋₊ with hD0
  have hcop : Nat.Coprime ((∏ p ∈ (range N).filter (fun p : ℕ => p.Prime ∧ 2 < p ∧
      (p : ℝ) < (N : ℝ) ^ ((1 : ℝ) / 3) ∧ ¬ p ∣ N), p)) N := by

    apply Nat.Coprime.prod_left
    intro p hp
    have hp' := (mem_filter.mp hp).2
    exact (Nat.Prime.coprime_iff_not_dvd hp'.1).mpr hp'.2.2.2
  have hLB : L ^ B0 ≤ L ^ (max B0 1) := rpow_le_rpow_of_exponent_le hL1 (le_max_left _ _)
  have hsub : ((∏ p ∈ (range N).filter (fun p : ℕ => p.Prime ∧ 2 < p ∧
      (p : ℝ) < (N : ℝ) ^ ((1 : ℝ) / 3) ∧ ¬ p ∣ N), p)).divisors.filter
      (fun d : ℕ => (d : ℝ) < ((√(N : ℝ) / log (N : ℝ) ^ ((max B0 1))))) ⊆
      (Icc 1 D0).filter (fun d => Nat.Coprime d N) := by
    intro d hd
    obtain ⟨hd1, hd2⟩ := mem_filter.mp hd
    refine mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hd1, Nat.le_floor ?_⟩,
      Nat.Coprime.coprime_dvd_left (Nat.dvd_of_mem_divisors hd1) hcop⟩
    have : ((√(N : ℝ) / log (N : ℝ) ^ ((max B0 1)))) ≤ √(N : ℝ) / L ^ B0 :=
      div_le_div_of_nonneg_left (Real.sqrt_nonneg _) (rpow_pos_of_pos hLpos _) hLB
    linarith
  have hR : ∑ d ∈ (∏ p ∈ (range N).filter (fun p : ℕ => p.Prime ∧ 2 < p ∧
      (p : ℝ) < (N : ℝ) ^ ((1 : ℝ) / 3) ∧ ¬ p ∣ N), p).divisors.filter (fun d : ℕ => (d : ℝ) < ((√(N : ℝ) / log (N : ℝ) ^ ((max B0 1))))),
      |(#((BSet N ((N : ℝ) ^ ((1 : ℝ) / 8)) ((N : ℝ) ^ ((1 : ℝ) / 3))).filter (d ∣ ·)) : ℝ)
        - (#(TSet N ((N : ℝ) ^ ((1 : ℝ) / 8)) ((N : ℝ) ^ ((1 : ℝ) / 3))) : ℝ) /
            (d.totient : ℝ)| ≤
      C0 * N / L ^ 5 + K * ((N : ℝ) / z) * (1 + log (D0 : ℝ)) ^ 2 := by
    
    exact (sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => abs_nonneg _)).trans hmain
  have hlogD : 0 ≤ log (D0 : ℝ) ∧ log (D0 : ℝ) ≤ c1 * L := by
    rcases Nat.eq_zero_or_pos D0 with h0 | h0
    · rw [h0]; simp only [Nat.cast_zero, log_zero, le_refl, true_and]; positivity
    · have hD1 : (1 : ℝ) ≤ D0 := by exact_mod_cast h0
      refine ⟨log_nonneg hD1, ?_⟩
      have hfl : (D0 : ℝ) ≤ √(N : ℝ) / L ^ B0 := Nat.floor_le (by positivity)
      have hl0 : 0 ≤ log L := log_nonneg hL1
      have hlL : log L ≤ L := (log_le_sub_one_of_pos hLpos).trans (by linarith)
      have hB : -B0 * log L ≤ |B0| * L := by
        calc -B0 * log L ≤ |B0| * log L := by gcongr; exact neg_le_abs B0
          _ ≤ |B0| * L := by gcongr
      calc log (D0 : ℝ) ≤ log (√(N : ℝ) / L ^ B0) := log_le_log (by linarith) hfl
        _ = log (√(N : ℝ)) - B0 * log L := by
            rw [log_div (by positivity) (by positivity), log_rpow hLpos]
        _ = L / 2 - B0 * log L := by rw [Real.log_sqrt hNpos.le]
        _ ≤ c1 * L := by rw [hc1]; nlinarith
  have hsq : (1 + log (D0 : ℝ)) ^ 2 ≤ (1 + c1) ^ 2 * L ^ 2 := by
    have h1 : 0 ≤ 1 + log (D0 : ℝ) := by linarith [hlogD.1]
    have h2 : 1 + log (D0 : ℝ) ≤ (1 + c1) * L := by nlinarith [hlogD.2]
    calc (1 + log (D0 : ℝ)) ^ 2 ≤ ((1 + c1) * L) ^ 2 := pow_le_pow_left₀ h1 h2 2
      _ = _ := by ring
  have hL3 : 0 < L ^ 5 := by positivity
  have hNz : (N : ℝ) / z * L ^ 2 ≤ N / L ^ 5 := by
    rw [div_mul_eq_mul_div, div_le_div_iff₀ hzpos hL3]
    have : (N : ℝ) * L ^ 2 * L ^ 5 = N * L ^ 7 := by ring
    rw [this]; exact mul_le_mul_of_nonneg_left h5 hNpos.le
  have hNz0 : 0 ≤ (N : ℝ) / z := by positivity
  have hE : K * ((N : ℝ) / z) * (1 + log (D0 : ℝ)) ^ 2 ≤ K * (1 + c1) ^ 2 * (N / L ^ 5) := by
    calc K * ((N : ℝ) / z) * (1 + log (D0 : ℝ)) ^ 2
        ≤ K * ((N : ℝ) / z) * ((1 + c1) ^ 2 * L ^ 2) := by gcongr
      _ = K * (1 + c1) ^ 2 * ((N : ℝ) / z * L ^ 2) := by ring
      _ ≤ K * (1 + c1) ^ 2 * (N / L ^ 5) := by gcongr
  have hC0 : C0 * N / L ^ 5 ≤ |C0| * N / L ^ 5 := by
    gcongr; exact le_abs_self C0
  calc ∑ d ∈ (∏ p ∈ (range N).filter (fun p : ℕ => p.Prime ∧ 2 < p ∧
      (p : ℝ) < (N : ℝ) ^ ((1 : ℝ) / 3) ∧ ¬ p ∣ N), p).divisors.filter (fun d : ℕ => (d : ℝ) < ((√(N : ℝ) / log (N : ℝ) ^ ((max B0 1))))),
      |(#((BSet N ((N : ℝ) ^ ((1 : ℝ) / 8)) ((N : ℝ) ^ ((1 : ℝ) / 3))).filter (d ∣ ·)) : ℝ)
        - (#(TSet N ((N : ℝ) ^ ((1 : ℝ) / 8)) ((N : ℝ) ^ ((1 : ℝ) / 3))) : ℝ) /
            (d.totient : ℝ)| ≤ |C0| * N / L ^ 5 + K * (1 + c1) ^ 2 * (N / L ^ 5) := by
        linarith
    _ = (|C0| + K * (1 + c1) ^ 2) * N / L ^ 5 := by ring

/-- `c ≤ L^{1/3}` from `c^3 ≤ L` and `0 ≤ c`. -/

private theorem sB_le_rpow_third {c L : ℝ} (hc : 0 ≤ c) (h : c ^ (3 : ℕ) ≤ L) :
    c ≤ L ^ ((1 : ℝ) / 3) := by
  calc c = (c ^ (3 : ℕ)) ^ ((1 : ℝ) / 3) := by
        rw [← Real.rpow_natCast c 3, ← Real.rpow_mul hc,
          show (((3 : ℕ) : ℝ) * (1 / 3)) = 1 by norm_num, Real.rpow_one]
    _ ≤ L ^ ((1 : ℝ) / 3) := Real.rpow_le_rpow (by positivity) h (by norm_num)

/-- `C / L^{1/3} ≤ η/8` from `8C ≤ η L^{1/3}`. -/

private theorem sB_C_div_le {C η L : ℝ} (hη : 0 < η) (hL : 0 < L)
    (h8 : 8 * C ≤ η * L ^ ((1 : ℝ) / 3)) : C / L ^ ((1 : ℝ) / 3) ≤ η / 8 := by
  rw [div_le_iff₀ (Real.rpow_pos_of_pos hL _)]
  linarith

/-- The real-arithmetic assembly of the switched upper sieve: from the sieve application and
the absorbed remainder, the main term at `F(3/2) + η/2`. -/

private theorem sB_arith {Y η F0 Fs X V R C₂ L : ℝ}
    (hη : 0 < η) (hX : 0 ≤ X) (hV : 0 ≤ V) (hL : 0 < L)
    (hstep : Y ≤ X * V * Fs + C₂ * (X * V) / L ^ ((1 : ℝ) / 3) + R)
    (hFs : Fs ≤ F0 + η / 8)
    (hC : C₂ / L ^ ((1 : ℝ) / 3) ≤ η / 8)
    (hR : R ≤ η / 4 * (X * V)) :
    Y ≤ (F0 + η / 2) * (X * V) := by
  have hXV : 0 ≤ X * V := mul_nonneg hX hV
  have hpos : 0 < L ^ ((1 : ℝ) / 3) := Real.rpow_pos_of_pos hL _
  have h1 : X * V * Fs ≤ X * V * (F0 + η / 8) := mul_le_mul_of_nonneg_left hFs hXV
  have h2 : C₂ * (X * V) / L ^ ((1 : ℝ) / 3) ≤ η / 8 * (X * V) := by
    rw [div_le_iff₀ hpos]
    have h := mul_le_mul_of_nonneg_right hC hpos.le
    rw [div_mul_cancel₀ _ (ne_of_gt hpos)] at h
    nlinarith [h, hXV]
  nlinarith [hstep, h1, h2, hR, hXV, hη]

/-- The remainder `C N / log^5 N` is absorbed by `η/4 · XV` given `XV ≫ N / log^4 N`. -/

private theorem sB_rem_absorb {C η N L X V c₀ : ℝ} (hη : 0 < η) (hN : 0 < N) (hL : 0 < L)
    (hc₀ : 0 < c₀) (h8 : 4 * C ≤ η * c₀ * L)
    (hXV : c₀ * (N / L ^ 4) ≤ X * V) :
    C * N / L ^ 5 ≤ η / 4 * (X * V) := by
  have hN4 : 0 < N / L ^ 4 := by positivity
  calc C * N / L ^ 5 = (C / L) * (N / L ^ 4) := by
        field_simp
    _ ≤ (η * c₀ / 4) * (N / L ^ 4) := by
        apply mul_le_mul_of_nonneg_right _ hN4.le
        rw [div_le_iff₀ hL]
        linarith
    _ = η / 4 * (c₀ * (N / L ^ 4)) := by ring
    _ ≤ η / 4 * (X * V) := mul_le_mul_of_nonneg_left hXV (by positivity)

/-- `V_{1/3}(N) ≥ 1/(1000 log N)` eventually, from the PROVED two-sided `twinV_bounds` and
`U_ge`. -/

private theorem sB_V_lower :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      (1 / 1000 : ℝ) / log N ≤ ((∏ p ∈ (range N).filter (fun p : ℕ => p.Prime ∧ 2 < p ∧ (p : ℝ) < (N : ℝ) ^ ((1 : ℝ) / 3) ∧ ¬ p ∣ N), (1 - 1 / ((p : ℝ) - 1)))) := by
  obtain ⟨N₁, hV⟩ := twinV_bounds (1 / 3) (by norm_num) (by norm_num) (1 / 2) (by norm_num)
  refine ⟨max N₁ 2, fun N hN => ?_⟩
  have hN1 : N₁ ≤ N := le_trans (le_max_left _ _) hN
  have hN2 : 2 ≤ N := le_trans (le_max_right _ _) hN
  have hN1r : (1 : ℝ) < N := by exact_mod_cast (by omega : 1 < N)
  have hlog : 0 < log (N : ℝ) := log_pos hN1r
  have hU : (1 / 2000 : ℝ) ≤ (1 - 1 / 2) * U N := by
    have h2 : (1 / 1000 : ℝ) ≤ U N := U_ge N
    nlinarith
  have hstep : (1 / 2000 : ℝ) / ((1 / 3) * log N) ≤
      (1 - 1 / 2 : ℝ) * U N / ((1 / 3) * log N) :=
    div_le_div_of_nonneg_right hU (by positivity)
  have h1 : (1 - 1 / 2 : ℝ) * U N / ((1 / 3) * log N) ≤ ((∏ p ∈ (range N).filter (fun p : ℕ => p.Prime ∧ 2 < p ∧ (p : ℝ) < (N : ℝ) ^ ((1 : ℝ) / 3) ∧ ¬ p ∣ N), (1 - 1 / ((p : ℝ) - 1)))) := by
    exact (hV N hN1).1
  have heq : (1 / 1000 : ℝ) / log N ≤ (1 / 2000 : ℝ) / ((1 / 3) * log N) := by
    rw [div_le_div_iff₀ hlog (by positivity)]
    nlinarith [hlog]
  linarith [h1, hstep, heq]

/-- LEAF: BJS Theorem 51, the upper linear sieve applied to `B = {N - m : m ∈ T}`, before the
Mertens step and before `|T|` is evaluated; Chen's switching principle. Class HARD.
CONDITIONAL ON `LevelBVTriples`: for every `η > 0` and large even `N`,
`S(B, P(N^{1/3})) ≤ (F(3/2) + η) |T| V_{1/3}(N)`. Ingredients: `Decomp1527b.jr_upper` with
`X = |T|`, `g(d) = 1/φ(d)`, `D = N^{1/2}/(log N)^B`, `s = log D / log y → 3/2`, continuity of
`F`; `card_bset_dvd`, `siftedBy_iff_of_mem_bset`, `sum_TSet_coprime_loss_le`,
`remainder_bset_full_mass_of_levelBVTriples`. -/

private theorem SB_sieve_upper (h : LevelBVTriples) :
    ∀ η : ℝ, 0 < η → ∃ N₀ : ℕ, ∀ N : ℕ, Even N → N₀ ≤ N →
      (SB N ((N : ℝ) ^ ((1 : ℝ) / 8)) ((N : ℝ) ^ ((1 : ℝ) / 3)) : ℝ)
      ≤ (Decomp1527a.Fsieve (3 / 2) + η) *
        (#(TSet N ((N : ℝ) ^ ((1 : ℝ) / 8)) ((N : ℝ) ^ ((1 : ℝ) / 3))) : ℝ) *
        ∏ p ∈ (range N).filter (fun p : ℕ => p.Prime ∧ 2 < p ∧
            (p : ℝ) < (N : ℝ) ^ ((1 : ℝ) / 3) ∧ ¬ p ∣ N), (1 - 1 / ((p : ℝ) - 1)) := by
  intro η hη
  set η' : ℝ := 3 * η / (8 * exp eulerMascheroniConstant) with hη'def
  have hη'pos : 0 < η' := by rw [hη'def]; positivity
  set c₀ : ℝ := 1 / 10 ^ 16 with hc₀def
  have hc₀pos : 0 < c₀ := by rw [hc₀def]; positivity
  obtain ⟨B, C₁, hB, hC₁, N₁, hRem⟩ := sB_remainder_le h
  obtain ⟨C₂, hC₂, N₂, hAux⟩ := sB_sieve_upper_aux B hB
  obtain ⟨N₃, hFs⟩ := sB_Fsieve_le B η' hB hη'pos
  obtain ⟨N₄, hTlow⟩ := card_TSet_lower
  obtain ⟨N₅, hVlow⟩ := sB_V_lower
  set K : ℝ := max (max ((8 * C₂ / η) ^ (3 : ℕ)) ((4 * C₁) / (η * c₀))) 3 with hKdef
  refine ⟨max (max (max (max N₁ N₂) (max N₃ N₄)) N₅) ⌈exp K⌉₊, fun N hEven hN => ?_⟩
  have hNB : ⌈exp K⌉₊ ≤ N := le_trans (le_max_right _ _) hN
  have hNA : max (max (max N₁ N₂) (max N₃ N₄)) N₅ ≤ N := le_trans (le_max_left _ _) hN
  have hN₅ : N₅ ≤ N := le_trans (le_max_right _ _) hNA
  have hNA' : max (max N₁ N₂) (max N₃ N₄) ≤ N := le_trans (le_max_left _ _) hNA
  have hN34 : max N₃ N₄ ≤ N := le_trans (le_max_right _ _) hNA'
  have hN₃ : N₃ ≤ N := le_trans (le_max_left _ _) hN34
  have hN₄ : N₄ ≤ N := le_trans (le_max_right _ _) hN34
  have hNab : max N₁ N₂ ≤ N := le_trans (le_max_left _ _) hNA'
  have hN₁ : N₁ ≤ N := le_trans (le_max_left _ _) hNab
  have hN₂ : N₂ ≤ N := le_trans (le_max_right _ _) hNab
  have hNKexp : exp K ≤ (N : ℝ) := le_trans (Nat.le_ceil _) (by exact_mod_cast hNB)
  have hNpos : (0 : ℝ) < N := lt_of_lt_of_le (Real.exp_pos K) hNKexp
  set L : ℝ := log (N : ℝ) with hLdef
  have hLK : K ≤ L := by
    rw [hLdef]
    exact (Real.le_log_iff_exp_le hNpos).mpr hNKexp
  have hL3 : 3 ≤ L := le_trans (le_max_right _ _) hLK
  have hLpos : 0 < L := by linarith
  have hKL : max ((8 * C₂ / η) ^ (3 : ℕ)) ((4 * C₁) / (η * c₀)) ≤ L :=
    le_trans (le_max_left _ _) hLK
  have hcube : (8 * C₂ / η) ^ (3 : ℕ) ≤ L := le_trans (le_max_left _ _) hKL
  have hlin : (4 * C₁) / (η * c₀) ≤ L := le_trans (le_max_right _ _) hKL
  have h8C₂ : 8 * C₂ ≤ η * L ^ ((1 : ℝ) / 3) := by
    have hc : (0 : ℝ) ≤ 8 * C₂ / η := by positivity
    have hstep := sB_le_rpow_third hc hcube
    have hmul := mul_le_mul_of_nonneg_left hstep hη.le
    have heq : η * (8 * C₂ / η) = 8 * C₂ := by field_simp
    rw [heq] at hmul
    exact hmul
  have h8C₁ : 4 * C₁ ≤ η * c₀ * L := by
    have hstep := mul_le_mul_of_nonneg_left hlin (by positivity : (0 : ℝ) ≤ η * c₀)
    have heq : η * c₀ * ((4 * C₁) / (η * c₀)) = 4 * C₁ := by field_simp
    rw [heq] at hstep
    exact hstep
  have hCbound : C₂ / L ^ ((1 : ℝ) / 3) ≤ η / 8 := sB_C_div_le hη hLpos h8C₂
  have hstep := hAux N hEven hN₂
  have hRemN := hRem N hN₁
  have hFsN := hFs N hN₃ (by rw [← hLdef]; exact hL3)
  set X : ℝ := (#(TSet N ((N : ℝ) ^ ((1 : ℝ) / 8)) ((N : ℝ) ^ ((1 : ℝ) / 3))) : ℝ) with hXdef
  set V : ℝ := ((∏ p ∈ (range N).filter (fun p : ℕ => p.Prime ∧ 2 < p ∧ (p : ℝ) < (N : ℝ) ^ ((1 : ℝ) / 3) ∧ ¬ p ∣ N), (1 - 1 / ((p : ℝ) - 1)))) with hVdef
  have hXlow : (N : ℝ) / (10 ^ 13 * log (N : ℝ) ^ 3) ≤ X := by
    rw [hXdef]; exact hTlow N hN₄
  have hVlow' : (1 / 1000 : ℝ) / log (N : ℝ) ≤ V := by
    rw [hVdef]; exact hVlow N hN₅
  have hXnn : (0 : ℝ) ≤ X := le_trans (by positivity) hXlow
  have hVnn : (0 : ℝ) ≤ V := le_trans (by positivity) hVlow'
  have hXVlow : c₀ * (N / L ^ 4) ≤ X * V := by
    have hprod : (N : ℝ) / (10 ^ 13 * log (N : ℝ) ^ 3) * ((1 / 1000 : ℝ) / log (N : ℝ)) ≤
        X * V := mul_le_mul hXlow hVlow' (by positivity) hXnn
    have heq : (N : ℝ) / (10 ^ 13 * log (N : ℝ) ^ 3) * ((1 / 1000 : ℝ) / log (N : ℝ))
        = c₀ * (N / L ^ 4) := by
      rw [hc₀def, hLdef]
      field_simp
      ring
    rw [heq] at hprod
    exact hprod
  have hRabs : C₁ * N / L ^ 5 ≤ η / 4 * (X * V) :=
    sB_rem_absorb hη hNpos hLpos hc₀pos h8C₁ hXVlow
  have hfactor : Decomp1527a.Fsieve (log (((√(N : ℝ) / log (N : ℝ) ^ (B)))) / log ((N : ℝ) ^ ((1 : ℝ) / 3)))
      ≤ Decomp1527a.Fsieve (3 / 2) + η / 8 := by
    have h2 : (4 * exp eulerMascheroniConstant / 3) * (1 + η' / 4)
        = 4 * exp eulerMascheroniConstant / 3 + η / 8 := by
      rw [hη'def]
      field_simp
      try ring
    have h3 : Decomp1527a.Fsieve (3 / 2) = 4 * exp eulerMascheroniConstant / 3 :=
      Fsieve_three_halves
    linarith [hFsN, h2, h3]
  have hmain : (SB N ((N : ℝ) ^ ((1 : ℝ) / 8)) ((N : ℝ) ^ ((1 : ℝ) / 3)) : ℝ)
      ≤ (Decomp1527a.Fsieve (3 / 2) + η / 2) * (X * V) :=
    sB_arith hη hXnn hVnn hLpos hstep hfactor hCbound (le_trans hRemN hRabs)
  have hfin : (Decomp1527a.Fsieve (3 / 2) + η / 2) * (X * V)
      ≤ (Decomp1527a.Fsieve (3 / 2) + η) * (X * V) := by
    apply mul_le_mul_of_nonneg_right _ (mul_nonneg hXnn hVnn)
    linarith
  have hgoal : (Decomp1527a.Fsieve (3 / 2) + η) * X *
      (∏ p ∈ (range N).filter (fun p : ℕ => p.Prime ∧ 2 < p ∧
          (p : ℝ) < (N : ℝ) ^ ((1 : ℝ) / 3) ∧ ¬ p ∣ N), (1 - 1 / ((p : ℝ) - 1)))
      = (Decomp1527a.Fsieve (3 / 2) + η) * (X * V) := by
    rw [hVdef]
    ring
  rw [hgoal]
  exact le_trans hmain hfin

/-- LEAF: BJS Lemma 52, the size of Chen's switched sequence: `|T| ≤ (c̄ + η) N / log N`
eventually, where `c̄ = ∫_{1/8}^{1/3} log(2-3β)/(β(1-β)) dβ`, from the prime number theorem for
`π(N/(p₁p₂))` and Mertens' theorem, the inner integral being
`∫_{1/3}^{(1-α)/2} dβ/(β(1-α-β)) = log(2-3α)/(1-α)`. Class HARD. -/

private theorem coef_SB {E δ c η : ℝ} (hE1 : 1 ≤ E) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 40)
    (hδη : δ ≤ η / 40) (hcδ : 0 ≤ c + δ) (hc1 : c < 0.3631) (hη : 0 < η) :
    3 * (4 * E / 3 + δ) * (c + δ) * (1 + δ) / 2 ≤ (c + η) * (2 * E) := by
  have hY : (4 * E / 3 + δ) * (1 + δ) ≤ 4 * E / 3 + 3 * E * δ := by
    nlinarith [mul_le_mul_of_nonneg_left hE1 hδ0.le, mul_le_mul_of_nonneg_left hδ1 hδ0.le]
  have hZ := mul_le_mul_of_nonneg_right hY hcδ
  have hW2 : E * δ * (c + δ) ≤ E * δ * (2 / 5) :=
    mul_le_mul_of_nonneg_left (by norm_num at hc1; linarith) (by positivity)
  have hD : δ * E ≤ η / 40 * E := mul_le_mul_of_nonneg_right hδη (by linarith)
  have hEη : 0 ≤ η * E := by positivity
  have hX : 3 * (4 * E / 3 + δ) * (c + δ) * (1 + δ) / 2 =
      3 / 2 * ((4 * E / 3 + δ) * (1 + δ) * (c + δ)) := by ring
  rw [hX]
  nlinarith [hZ, hW2, hD, hEη]

/-! ### Assemblies -/

/-- **Parent `Decomp1527c.SA_lower`, assembled from the leaf** `SA_sieve_lower` and the PROVED
`mertens_twin`, `fsieve_four`. Same statement as the parent, CONDITIONAL ON `LevelBV`. -/

private theorem SB_upper_of_leaves (h : LevelBVTriples) :
    ∀ η : ℝ, 0 < η → ∃ N₀ : ℕ, ∀ N : ℕ, Even N → N₀ ≤ N →
      (SB N ((N : ℝ) ^ ((1 : ℝ) / 8)) ((N : ℝ) ^ ((1 : ℝ) / 3)) : ℝ) / 2
        ≤ ((∫ β in (1 / 8 : ℝ)..(1 / 3), log (2 - 3 * β) / (β * (1 - β))) + η) * Mchen N := by
  intro η hη
  set δ : ℝ := min (1 / 40) (η / 40) with hδ
  have hδ0 : 0 < δ := lt_min (by norm_num) (by linarith)
  have hδ1 : δ ≤ 1 / 40 := min_le_left _ _
  have hδη : δ ≤ η / 40 := min_le_right _ _
  obtain ⟨N₁, hS⟩ := SB_sieve_upper h δ hδ0
  obtain ⟨N₂, hV⟩ := twinV_bounds (1 / 3) (by norm_num) (by norm_num) δ hδ0
  obtain ⟨N₃, hT⟩ := card_TSet_le δ hδ0
  refine ⟨max (max N₁ N₂) (max N₃ 2), fun N he hN => ?_⟩
  have hN1 : N₁ ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hN
  have hN2 : N₂ ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hN
  have hN3 : N₃ ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hN
  have hN4 : 2 ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hN
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hlog : 0 < log (N : ℝ) := log_pos (by exact_mod_cast (show 1 < N by omega))
  have hu : 0 < U N := lt_of_lt_of_le (by norm_num) (U_ge N)
  have hs := hS N he hN1
  have hv := hV N hN2
  have ht := hT N hN3
  rw [Fsieve_three_halves] at hs
  set V := ∏ p ∈ (range N).filter (fun p : ℕ => p.Prime ∧ 2 < p ∧
            (p : ℝ) < (N : ℝ) ^ ((1 : ℝ) / 3) ∧ ¬ p ∣ N), (1 - 1 / ((p : ℝ) - 1))
  set T := (#(TSet N ((N : ℝ) ^ ((1 : ℝ) / 8)) ((N : ℝ) ^ ((1 : ℝ) / 3))) : ℝ)
  set c := ∫ β in (1 / 8 : ℝ)..(1 / 3), log (2 - 3 * β) / (β * (1 - β))
  set E := exp eulerMascheroniConstant with hE
  have hE1 : 1 ≤ E := one_le_exp_gamma
  have hc1 : c < 0.3631 := p_cbar_lt'
  have hT0 : 0 ≤ T := Nat.cast_nonneg _
  have hVpos : 0 < V := lt_of_lt_of_le (by
    apply div_pos (mul_pos (by linarith) hu) (mul_pos (by norm_num) hlog)) hv.1
  have hNl : 0 < (N : ℝ) / log N := div_pos hNpos hlog
  have hcδ : 0 ≤ c + δ := by
    by_contra hneg; push Not at hneg
    have : (c + δ) * ((N : ℝ) / log N) < 0 := mul_neg_of_neg_of_pos hneg hNl
    linarith
  have hF : 0 ≤ 4 * E / 3 + δ := by positivity
  have h1 : (SB N ((N : ℝ) ^ ((1 : ℝ) / 8)) ((N : ℝ) ^ ((1 : ℝ) / 3)) : ℝ) ≤
      (4 * E / 3 + δ) * ((c + δ) * ((N : ℝ) / log N)) * V :=
    hs.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht hF) hVpos.le)
  have hc2 : 0 ≤ (4 * E / 3 + δ) * ((c + δ) * ((N : ℝ) / log N)) := by positivity
  have h2 := mul_le_mul_of_nonneg_left hv.2 hc2
  set W : ℝ := U N * N / log N ^ 2 with hW
  have hWpos : 0 < W := by positivity
  have hrhs : (4 * E / 3 + δ) * ((c + δ) * ((N : ℝ) / log N)) * ((1 + δ) * U N / (1 / 3 * log N))
      = 3 * (4 * E / 3 + δ) * (c + δ) * (1 + δ) * W := by
    rw [hW]; field_simp
  have hM : Mchen N = 2 * E * W := by
    unfold Mchen; rw [hW]; try ring
  have hc : 3 * (4 * E / 3 + δ) * (c + δ) * (1 + δ) / 2 ≤ (c + η) * (2 * E) :=
    coef_SB hE1 hδ0 hδ1 hδη hcδ hc1 hη
  rw [hM]
  calc (SB N ((N : ℝ) ^ ((1 : ℝ) / 8)) ((N : ℝ) ^ ((1 : ℝ) / 3)) : ℝ) / 2
        ≤ (3 * (4 * E / 3 + δ) * (c + δ) * (1 + δ) * W) / 2 := by
        rw [← hrhs]; linarith
    _ = (3 * (4 * E / 3 + δ) * (c + δ) * (1 + δ) / 2) * W := by ring
    _ ≤ ((c + η) * (2 * E)) * W := mul_le_mul_of_nonneg_right hc hWpos.le
    _ = (c + η) * (2 * E * W) := by ring


/-- LEAF. Upper bound for `½ S(B, P(y))`, `y = N^{1/3}`: CONDITIONAL ON `LevelBVTriples`, for
every `η > 0` and large even `N`, `≤ (c̄ + η) M(N)`. Apply `Decomp1527b.jr_upper` to `B` with
`X = |T| ~ c̄ N/log N`, `g(d) = 1/φ(d)`, `s → 3/2`, `F(3/2) = 4e^γ/3`, `mertens_twin 1/3`,
`card_bset_dvd`, `siftedBy_iff_of_mem_bset`. BJS Theorem 51 and Lemma 52; Chen's switching.
Unit U-1527. -/
theorem SB_upper (h : LevelBVTriples) :
    ∀ η : ℝ, 0 < η → ∃ N₀ : ℕ, ∀ N : ℕ, Even N → N₀ ≤ N →
      (SB N ((N : ℝ) ^ ((1 : ℝ) / 8)) ((N : ℝ) ^ ((1 : ℝ) / 3)) : ℝ) / 2
        ≤ ((∫ β in (1 / 8 : ℝ)..(1 / 3), log (2 - 3 * β) / (β * (1 - β))) + η) * Mchen N := by
  intro η hη
  set δ : ℝ := min (1 / 40) (η / 40) with hδ
  have hδ0 : 0 < δ := lt_min (by norm_num) (by linarith)
  have hδ1 : δ ≤ 1 / 40 := min_le_left _ _
  have hδη : δ ≤ η / 40 := min_le_right _ _
  obtain ⟨N₁, hS⟩ := SB_sieve_upper h δ hδ0
  obtain ⟨N₂, hV⟩ := twinV_bounds (1 / 3) (by norm_num) (by norm_num) δ hδ0
  obtain ⟨N₃, hT⟩ := card_TSet_le δ hδ0
  refine ⟨max (max N₁ N₂) (max N₃ 2), fun N he hN => ?_⟩
  have hN1 : N₁ ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hN
  have hN2 : N₂ ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hN
  have hN3 : N₃ ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hN
  have hN4 : 2 ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hN
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hlog : 0 < log (N : ℝ) := log_pos (by exact_mod_cast (show 1 < N by omega))
  have hu : 0 < U N := lt_of_lt_of_le (by norm_num) (U_ge N)
  have hs := hS N he hN1
  have hv := hV N hN2
  have ht := hT N hN3
  rw [Fsieve_three_halves] at hs
  set V := ∏ p ∈ (range N).filter (fun p : ℕ => p.Prime ∧ 2 < p ∧
            (p : ℝ) < (N : ℝ) ^ ((1 : ℝ) / 3) ∧ ¬ p ∣ N), (1 - 1 / ((p : ℝ) - 1))
  set T := (#(TSet N ((N : ℝ) ^ ((1 : ℝ) / 8)) ((N : ℝ) ^ ((1 : ℝ) / 3))) : ℝ)
  set c := ∫ β in (1 / 8 : ℝ)..(1 / 3), log (2 - 3 * β) / (β * (1 - β))
  set E := exp eulerMascheroniConstant with hE
  have hE1 : 1 ≤ E := one_le_exp_gamma
  have hc1 : c < 0.3631 := p_cbar_lt'
  have hT0 : 0 ≤ T := Nat.cast_nonneg _
  have hVpos : 0 < V := lt_of_lt_of_le (by
    apply div_pos (mul_pos (by linarith) hu) (mul_pos (by norm_num) hlog)) hv.1
  have hNl : 0 < (N : ℝ) / log N := div_pos hNpos hlog
  have hcδ : 0 ≤ c + δ := by
    by_contra hneg; push Not at hneg
    have : (c + δ) * ((N : ℝ) / log N) < 0 := mul_neg_of_neg_of_pos hneg hNl
    linarith
  have hF : 0 ≤ 4 * E / 3 + δ := by positivity
  have h1 : (SB N ((N : ℝ) ^ ((1 : ℝ) / 8)) ((N : ℝ) ^ ((1 : ℝ) / 3)) : ℝ) ≤
      (4 * E / 3 + δ) * ((c + δ) * ((N : ℝ) / log N)) * V :=
    hs.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht hF) hVpos.le)
  have hc2 : 0 ≤ (4 * E / 3 + δ) * ((c + δ) * ((N : ℝ) / log N)) := by positivity
  have h2 := mul_le_mul_of_nonneg_left hv.2 hc2
  set W : ℝ := U N * N / log N ^ 2 with hW
  have hWpos : 0 < W := by positivity
  have hrhs : (4 * E / 3 + δ) * ((c + δ) * ((N : ℝ) / log N)) * ((1 + δ) * U N / (1 / 3 * log N))
      = 3 * (4 * E / 3 + δ) * (c + δ) * (1 + δ) * W := by
    rw [hW]; field_simp
  have hM : Mchen N = 2 * E * W := by
    unfold Mchen; rw [hW]; try ring
  have hc : 3 * (4 * E / 3 + δ) * (c + δ) * (1 + δ) / 2 ≤ (c + η) * (2 * E) :=
    coef_SB hE1 hδ0 hδ1 hδη hcδ hc1 hη
  rw [hM]
  calc (SB N ((N : ℝ) ^ ((1 : ℝ) / 8)) ((N : ℝ) ^ ((1 : ℝ) / 3)) : ℝ) / 2
        ≤ (3 * (4 * E / 3 + δ) * (c + δ) * (1 + δ) * W) / 2 := by
        rw [← hrhs]; linarith
    _ = (3 * (4 * E / 3 + δ) * (c + δ) * (1 + δ) / 2) * W := by ring
    _ ≤ ((c + η) * (2 * E)) * W := mul_le_mul_of_nonneg_right hc hWpos.le
    _ = (c + η) * (2 * E * W) := by ring

/-- LEAF. The trivial terms of Chen's inequality are small: for every `η > 0`, eventually
`2N^{7/8} + N^{1/3} ≤ η M(N)`, since `U_N ≥ 2e^{-γ} C₂ > 0` and `M(N) ≫ N/log² N`.
BJS Lemma 37 and Section 9. Unit U-1527. -/
theorem error_small :
    ∀ η : ℝ, 0 < η → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      2 * (N : ℝ) ^ ((7 : ℝ) / 8) + (N : ℝ) ^ ((1 : ℝ) / 3) ≤ η * Mchen N := by
  intro η hη
  let c : ℝ := 2 * exp eulerMascheroniConstant / 1000
  have hc : 0 < c := by dsimp [c]; positivity
  have hlog : (fun x : ℝ => log x ^ 2) =o[atTop] (fun x => x ^ ((1 : ℝ) / 8)) := by
    simpa only [rpow_two] using isLittleO_log_rpow_rpow_atTop 2 (by norm_num : (0 : ℝ) < 1 / 8)
  have he := hlog.bound (show 0 < η * c / 3 by positivity)
  have hen := tendsto_natCast_atTop_atTop.eventually he
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hen
  refine ⟨max N₀ 2, fun N hN => ?_⟩
  have hN2 : 2 ≤ N := le_trans (le_max_right _ _) hN
  have hNp : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hL : 0 < log (N : ℝ) ^ 2 := sq_pos_of_pos (log_pos (by exact_mod_cast (show 1 < N by omega)))
  have hb := hN₀ N (le_trans (le_max_left _ _) hN)
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), Real.norm_eq_abs,
    abs_of_nonneg (rpow_nonneg hNp.le _)] at hb
  have hp : (N : ℝ) ^ ((1 : ℝ) / 3) ≤ (N : ℝ) ^ ((7 : ℝ) / 8) :=
    rpow_le_rpow_of_exponent_le hN1 (by norm_num)
  have hmul : (N : ℝ) ^ ((1 : ℝ) / 8) * (N : ℝ) ^ ((7 : ℝ) / 8) = N := by
    rw [← rpow_add hNp]; norm_num
  have herr : (2 * (N : ℝ) ^ ((7 : ℝ) / 8) + (N : ℝ) ^ ((1 : ℝ) / 3)) * log N ^ 2 ≤ η * c * N := by
    calc
      _ ≤ (3 * (N : ℝ) ^ ((7 : ℝ) / 8)) * log N ^ 2 := by gcongr; linarith
      _ ≤ (3 * (N : ℝ) ^ ((7 : ℝ) / 8)) * (η * c / 3 * (N : ℝ) ^ ((1 : ℝ) / 8)) := by gcongr
      _ = η * c * ((N : ℝ) ^ ((1 : ℝ) / 8) * (N : ℝ) ^ ((7 : ℝ) / 8)) := by ring
      _ = η * c * N := by rw [hmul]
  have hM : c * N / log N ^ 2 ≤ Mchen N := by
    unfold Mchen
    apply div_le_div_of_nonneg_right _ hL.le
    have hu := U_ge N
    dsimp [c]
    calc
      _ = (2 * exp eulerMascheroniConstant * (1 / 1000)) * N := by ring
      _ ≤ _ := by gcongr
  have hm := mul_le_mul_of_nonneg_left hM hη.le
  rw [← mul_div_assoc, ← mul_assoc] at hm
  exact ((le_div_iff₀ hL).mpr herr).trans hm

/-- LEAF. `c̄ = ∫_{1/8}^{1/3} log(2−3β)/(β(1−β)) dβ < 0.3631` (value `0.36308373`). The lab file
`ChenExplicit/BJSCbar.lean` has `BJS.cbar_lt : cbar < 0.363084` for the same integral, so this
is a port. BJS Lemma 52. Unit U-1527. -/
theorem cbar_lt' : (∫ β in (1 / 8 : ℝ)..(1 / 3), log (2 - 3 * β) / (β * (1 - β))) < 0.3631 := by
  have hc := BJS.cbar_lt
  unfold BJS.cbar at hc
  linarith

/-- `log 3 − log 2 > 0.405`. -/
theorem log_three_halves_gt : 0.405 < log 3 - log 2 := by
  have := Real.log_three_gt_d9
  have := Real.log_two_lt_d9
  norm_num at *; linarith

/-! ### Assembly: Chen's lower bound, CONDITIONAL ON the level of distribution -/

/-- **Chen's lower bound, CONDITIONAL ON `LevelBV` and `LevelBVTriples`**: for every large even
`N`, `π₂(N) > M(N)/100 = 0.04 C_N N / log² N`, where `π₂(N) = chenCount N` counts primes
`p < N` with `N − p` a product of at most two primes. Assembled from the leaves `SA_lower`,
`sumSAq_upper`, `SB_upper`, `error_small`, `cbar_lt'` and the PROVED Chen inequality
`ChenExplicit.lemma37`; margin `log(3/2) − c̄ − 4η > 0.405 − 0.3631 − 0.02 > 0.01`. -/
theorem chen_lower_conditional (h1 : LevelBV) (h2 : LevelBVTriples) :
    ∃ N₀ : ℕ, ∀ N : ℕ, Even N → N₀ ≤ N → (1 / 100 : ℝ) * Mchen N < chenCount N := by
  obtain ⟨N1, hA⟩ := SA_lower h1 0.005 (by norm_num)
  obtain ⟨N2, hQ⟩ := sumSAq_upper h1 0.005 (by norm_num)
  obtain ⟨N3, hB⟩ := SB_upper h2 0.005 (by norm_num)
  obtain ⟨N4, hE⟩ := error_small 0.005 (by norm_num)
  refine ⟨max (max N1 N2) (max (max N3 N4) 256), fun N he hN => ?_⟩
  have hN1 : N1 ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hN
  have hN2 : N2 ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hN
  have hN3 : N3 ≤ N :=
    le_trans (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_right _ _)) hN
  have hN4 : N4 ≤ N :=
    le_trans (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_right _ _)) hN
  have hN5 : 256 ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hN
  have l37 := lemma37 N hN5
  have a := hA N he hN1
  have q := hQ N he hN2
  have b := hB N he hN3
  have e := hE N hN4
  have hc := cbar_lt'
  have hl := log_three_halves_gt
  have hM := Mchen_pos N (by omega)
  have h6 : log (6 : ℝ) = log 2 + log 3 := by
    rw [show (6 : ℝ) = 2 * 3 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
  rw [h6] at q
  set M := Mchen N
  set cb := ∫ β in (1 / 8 : ℝ)..(1 / 3), log (2 - 3 * β) / (β * (1 - β))
  have hm : 0 ≤ (log 3 - log 2 - cb - 0.03) * M := mul_nonneg (by linarith) hM.le
  nlinarith

/-- **Chen's theorem, CONDITIONAL ON `LevelBV` and `LevelBVTriples`**: every large even `N` is
`p + m` with `p` prime and `m` a product of at most two primes. From `chen_lower_conditional`. -/
theorem chen_conditional (h1 : LevelBV) (h2 : LevelBVTriples) : ∃ T : ℝ, ChenAbove T := by
  obtain ⟨N₀, hN⟩ := chen_lower_conditional h1 h2
  refine ⟨max N₀ 2, fun N he hT => ?_⟩
  have hle : max N₀ 2 ≤ N := by exact_mod_cast hT.le
  have hM := Mchen_pos N (le_of_max_le_right hle)
  have hc := hN N he (le_of_max_le_left hle)
  have hpos' : 0 < chenCount N := by
    have : (0 : ℝ) < chenCount N := by linarith
    exact_mod_cast this
  unfold chenCount at hpos'
  obtain ⟨p, hp⟩ := Finset.card_pos.mp hpos'
  simp only [mem_filter, mem_range] at hp
  exact ⟨p, N - p, hp.2.1, by omega, hp.2.2⟩

/-- Vacuity of `card_bset_dvd` and `card_A_dvd`: at `N = 10`, `d = 3`, the primes `p < 10`,
`p ∤ 10`, `3 ∣ 10 − p` are `p = 7` only. -/
example : ((range 10).filter fun p => p.Prime ∧ ¬ p ∣ 10 ∧ 3 ∣ 10 - p) = {7} := by
  ext p; simp only [mem_filter, mem_range, mem_singleton]
  constructor
  · rintro ⟨h1, h2, h3, h4⟩; interval_cases p <;> norm_num at *
  · rintro rfl; norm_num

/-! Concrete task198 instances. AI wrote these Lean examples. -/

example : 75 ∈ TSet 98 3 5 := by
  simp only [TSet, mem_filter, mem_range]
  refine ⟨by norm_num, by norm_num, 3, 5, 5, ?_⟩
  norm_num
example : #((TSet 98 3 5).filter (3 ∣ ·)) ≤ 32 := by
  simpa using card_TSet_multiples_le 98 3 (by norm_num) 3 5
example : #((TSet 98 3 5).filter (fun m => ¬ Nat.Coprime m 15)) ≤ 51 := by
  have h := card_TSet_not_coprime_le 98 15 (by norm_num) 3 5 (by norm_num)
  norm_num [show (15 : ℕ).primeFactors = {3, 5} by
    rw [show (15 : ℕ) = 3 * 5 by norm_num, Nat.primeFactors_mul (by norm_num) (by norm_num),
      (by decide : Nat.Prime 3).primeFactors, (by decide : Nat.Prime 5).primeFactors]
    simp] at h
  exact h
example : (TSet 98 3 5).filter (fun m => Nat.Coprime m 2) = TSet 98 3 5 := by
  apply TSet_coprime_of_small_primeFactors (by norm_num) (by norm_num)
  norm_num [(by decide : Nat.Prime 2).primeFactors]
example : (3 : ℝ) ≤ (5 : ℕ) := by
  have hm : 75 ∈ TSet 98 3 5 := by
    simp only [TSet, mem_filter, mem_range]
    refine ⟨by norm_num, by norm_num, 3, 5, 5, ?_⟩
    norm_num
  exact TSet_rough (by norm_num : (3 : ℝ) ≤ 5) hm (by norm_num : Nat.Prime 5) (by norm_num)
example : (∏ p ∈ (range ⌈(4 : ℝ)⌉₊).filter Nat.Prime, (1 - 1 / (p : ℝ))) = 1 / 3 := by
  norm_num [Finset.prod_filter, Finset.prod_range_succ]
example : (∏ p ∈ (3 : ℕ).primeFactors.filter (fun p : ℕ => 2 < p ∧ (3 : ℝ) ≤ p),
    (1 - 1 / ((p : ℝ) - 1))) = 1 / 2 := by
  norm_num [Finset.prod_filter, (by decide : Nat.Prime 3).primeFactors]
example : (∏ p ∈ (5 : ℕ).primeFactors.filter (fun p : ℕ => 2 < p ∧ (4 : ℝ) ≤ p),
    (1 - 1 / ((p : ℝ) - 1))) = 3 / 4 := by
  norm_num [Finset.prod_filter, (by decide : Nat.Prime 5).primeFactors]
example : 0 ≤ (1 - (1 / 2 : ℝ)) * (1 - 1 / 2) := by
  have h := chen_product_union_bound ({3, 5} : Finset ℕ) (fun _ => (1 / 2 : ℝ))
    (by intro i hi; norm_num) (by intro i hi; norm_num)
  norm_num at h ⊢
example : ((30 : ℕ).primeFactors.card : ℝ) ≤ log 30 / log 2 :=
  chen_primeFactors_card_log 30 (by norm_num)
example : ∃ C : ℝ, 0 < C ∧
    ∑ d ∈ Icc 1 10, (#((TSet 98 3 5).filter (fun m => ¬ Nat.Coprime m d)) : ℝ) /
      (d.totient : ℝ) ≤ C * (98 / 3 : ℝ) * (1 + log 10) ^ 2 := by
  obtain ⟨C, hC, hbound⟩ := sum_TSet_coprime_loss_le
  exact ⟨C, hC, hbound 98 10 3 5 (by norm_num) (by norm_num)⟩
example : Tendsto (fun N : ℕ => log (√(N : ℝ) / log N ^ (0 : ℝ)) /
    log ((N : ℝ) ^ ((1 : ℝ) / 8))) atTop (𝓝 4) := by
  have h := chen_sieve_parameter_tendsto ((1 : ℝ) / 8) 0 (by norm_num)
  norm_num at h ⊢
  exact h
example : Tendsto (fun N : ℕ => log (√(N : ℝ) / log N ^ (0 : ℝ)) /
    log ((N : ℝ) ^ ((1 : ℝ) / 3))) atTop (𝓝 (3 / 2 : ℝ)) := by
  have h := chen_sieve_parameter_tendsto ((1 : ℝ) / 3) 0 (by norm_num)
  norm_num at h ⊢
  exact h
example : ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
    2 * (N : ℝ) ^ ((7 : ℝ) / 8) + (N : ℝ) ^ ((1 : ℝ) / 3) ≤ Mchen N := by
  simpa using error_small 1 (by norm_num)

example : (1 / 1500 : ℝ) ≤ 1 ∧ (1 : ℝ) ≤ 1 ∧ (1 : ℝ) ≠ exp (-eulerMascheroniConstant) := by
  refine ⟨by norm_num, le_rfl, ?_⟩
  have hγ := one_half_lt_eulerMascheroniConstant
  have hh : exp (-eulerMascheroniConstant) < 1 := by
    rw [← exp_zero]
    exact exp_lt_exp.mpr (by linarith)
  exact ne_of_gt hh


end LeanLab.AlmostPrimeSums.Decomp1527c
