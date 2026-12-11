/-
P0044, Cai 2002, page 598, Lemma 1, the upper bound, applied to L on page 603: the split of the LEAF
leaf118TwoL_lemma1 in Split118SieveTwoLinear.lean into cited pieces.
Lemma 1 is Iwaniec's upper linear sieve, reference [7] of the paper: H. Iwaniec, Rosser's sieve,
Acta Arith. 36 (1980), 171 to 202; in the form of Friedlander and Iwaniec, Opera de Cribro,
Theorem 11.13, it gives upper bound weights λ_d, supported on squarefree d ∣ P(z) with d < D and
|λ_d| ≤ 1, with Σ_{d ∣ (n, P(z))} λ_d ≥ 1 when (n, P(z)) = 1 and ≥ 0 always, and with
Σ λ_d g(d) = V(z) (F(s) + O_K(log^{-1/3} D)), under the one sided form of condition A2:
V(w)/V(z) ≤ (log z/log w)(1 + K/log w) for 2 ≤ w < z. At z = D^{1/2}, s = 2 and F(2) = e^γ.
Pieces:
- leaf118TwoI_iwaniec_upper, LEAF HARD, the weight form of Lemma 1 at s = 2, with d = ∏ T for
  subsets T of the sifting primes;
- leaf118TwoI_A2, LEAF MEDIUM, condition A2 for ω(p)/p = 1/(p - 1) on the primes p ∤ N, by Mertens;
- the counting step A1, |L_d| = X/φ(d) + r_d, and R_D ≤ caiRem118Two, PROVED here, which gives the
  exact statement of leaf118TwoL_lemma1.
AI wrote the Lean code, Claude, burst-20261210, session S5. Binary Goldbach is open.
-/
import Mathlib
import LeanLab.Cai2002.Split118SieveTwoLinear
import LeanLab.Cai2002.Split118SieveTwoA2
import LeanLab.Cai2002.Split118SieveTwoRosser
import LeanLab.Cai2002.Split118SieveTwoBuchstab

open Finset Real

noncomputable section
namespace LeanLab.Cai2002

/-- LEAF: Cai 2002 page 598, Lemma 1, the upper bound, reference [7], Iwaniec's linear sieve at
s = log D/log z = 2, so F(2) = e^γ, in the weight form of Opera de Cribro Theorem 11.13. Class HARD,
cited wall. For a finite set PP of primes below z = D^{1/2} and a density g with 0 ≤ g(p) < 1 on PP
satisfying condition A2 with constant K, there are weights lam on the subsets T of PP, standing for
λ_d with d = ∏ T, of size at most 1, zero unless d < D, with the upper bound sieve property and
main term Σ λ_d g(d) at most V(z) (e^γ + ε) once D ≥ D0(K, ε); the O_K(log^{-1/3} D) error of
Lemma 1 is absorbed in ε. -/
theorem leaf118TwoI_iwaniec_upper (K : ℝ) (hK : 0 < K) (ε : ℝ) (hε : 0 < ε) :
    ∃ D0 : ℝ, ∀ D : ℝ, D0 ≤ D → ∀ PP : Finset ℕ,
      (∀ p ∈ PP, p.Prime ∧ (p : ℝ) < Real.sqrt D) →
      ∀ g : ℕ → ℝ, (∀ p ∈ PP, 0 ≤ g p ∧ g p < 1) →
      (∀ w : ℝ, 2 ≤ w → w < Real.sqrt D →
        ∏ p ∈ PP.filter (fun p : ℕ => w ≤ (p : ℝ)), (1 - g p)⁻¹ ≤
          Real.log (Real.sqrt D) / Real.log w * (1 + K / Real.log w)) →
      ∃ lam : Finset ℕ → ℝ, (∀ T, |lam T| ≤ 1) ∧
        (∀ T ∈ PP.powerset, lam T ≠ 0 → (((∏ p ∈ T, p : ℕ)) : ℝ) < D) ∧
        (∀ n : ℕ, (if ∀ p ∈ PP, ¬ p ∣ n then (1 : ℝ) else 0) ≤
          ∑ T ∈ PP.powerset.filter (fun T => (∏ p ∈ T, p) ∣ n), lam T) ∧
        ∑ T ∈ PP.powerset, lam T * ∏ p ∈ T, g p ≤
          (∏ p ∈ PP, (1 - g p)) * (Real.exp Real.eulerMascheroniConstant + ε) := by
  exact leaf118TwoI_iwaniec_upper_split118TwoB K hK ε hε

/-- LEAF: Cai 2002 page 598, Lemma 1, condition A2, for the density of page 603,
ω(p)/p = 1/(p - 1) on the primes p ∤ N, in the one sided product form
V(w)/V(z) ≤ (log z/log w)(1 + K/log w), 2 ≤ w < z. Class MEDIUM, cited: Mertens' theorems;
route: the explicit Mertens second theorem mertens2_block of AlmostPrimes/Decomp1528b.lean, with
-log(1 - 1/(p - 1)) = 1/p + O(1/p²) and the factors at p ∣ N at least 1 dropped. -/
theorem leaf118TwoI_A2 :
    ∃ K : ℝ, 0 < K ∧ ∀ N : ℕ, Even N → ∀ z w : ℝ, 2 ≤ w → w < z →
      ∏ p ∈ ((range (N + 1)).filter (fun p : ℕ => p.Prime ∧ (p : ℝ) < z ∧
          Nat.Coprime p N)).filter (fun p : ℕ => w ≤ (p : ℝ)), (1 - 1 / ((p : ℝ) - 1))⁻¹ ≤
        Real.log z / Real.log w * (1 + K / Real.log w) := by
  exact leaf118TwoI_A2_split118TwoA2

/-- Page 597: φ(d) for d = ∏ T, T a finite set of primes, is ∏_{p ∈ T} (p - 1). -/
theorem totient_prod_primes_split118TwoI (T : Finset ℕ) (hT : ∀ p ∈ T, p.Prime) :
    (((∏ p ∈ T, p).totient : ℕ) : ℝ) = ∏ p ∈ T, ((p : ℝ) - 1) := by
  induction T using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hpa : a.Prime := hT a (Finset.mem_insert_self a s)
    have hs : ∀ p ∈ s, p.Prime := fun p hp => hT p (Finset.mem_insert_of_mem hp)
    have hcop : Nat.Coprime a (∏ p ∈ s, p) := by
      apply Nat.Coprime.prod_right
      intro q hq
      exact (Nat.coprime_primes hpa (hs q hq)).mpr (fun h => ha (h ▸ hq))
    rw [Finset.prod_insert ha, Finset.prod_insert ha, Nat.totient_mul hcop, Nat.cast_mul,
      ih hs, Nat.totient_prime hpa]
    have h1 : 1 ≤ a := hpa.one_lt.le
    push_cast [h1]
    ring

/-- Page 603, condition A1 for L summed against the weights: for weights lam on the subsets of the
sifting primes, the primes p < z with (p, N) = 1, with the upper bound sieve property, |λ_d| ≤ 1 and support d < D,
S(L, P, z) ≤ X Σ λ_d/φ(d) + R_D, and R_D ≤ caiRem118Two at level D. -/
theorem sift_le_weights_split118TwoI (N : ℕ) (z D : ℝ) (PP : Finset ℕ)
    (hmemP : ∀ p ∈ PP, p.Prime ∧ (p : ℝ) < z ∧ Nat.Coprime p N) (lam : Finset ℕ → ℝ)
    (hlam1 : ∀ T, |lam T| ≤ 1)
    (hsupp : ∀ T ∈ PP.powerset, lam T ≠ 0 → (((∏ p ∈ T, p : ℕ)) : ℝ) < D)
    (hup : ∀ n : ℕ, (if ∀ p ∈ PP, ¬ p ∣ n then (1 : ℝ) else 0) ≤
      ∑ T ∈ PP.powerset.filter (fun T => (∏ p ∈ T, p) ∣ n), lam T) :
    (caiSiftL118Two N 0.95 z : ℝ) ≤
      caiX118Two N 0.95 * ∑ T ∈ PP.powerset, lam T * ∏ p ∈ T, (1 / ((p : ℝ) - 1)) +
        caiRem118Two N 0.95 D := by
  classical
  set I := caiLIdx118Two N 0.95 with hI
  set X := caiX118Two N 0.95 with hX
  -- A(d), the count of l in L with d ∣ l
  let A : ℕ → ℝ := fun d => (((I.filter (fun b => d ∣ N - b.1 * b.2)).card : ℕ) : ℝ)
  let f : ℕ → ℝ := fun d => |A d - X / (Nat.totient d : ℝ)|
  -- step 1: a sifted l has no prime factor in PP
  have hstep1 : (caiSiftL118Two N 0.95 z : ℝ) ≤
      ∑ b ∈ I, (if ∀ p ∈ PP, ¬ p ∣ N - b.1 * b.2 then (1 : ℝ) else 0) := by
    unfold caiSiftL118Two
    rw [Finset.card_filter]
    push_cast
    apply Finset.sum_le_sum
    intro b hb
    by_cases hs : ∀ r ∈ (N - b.1 * b.2).primeFactors, Nat.Coprime r N → z ≤ (r : ℝ)
    · have hlt : b.1 * b.2 < N := by
        have := hb
        simp only [caiLIdx118Two, Finset.mem_filter] at this
        exact this.2.2.2.2
      have hne : N - b.1 * b.2 ≠ 0 := by omega
      have hnd : ∀ p ∈ PP, ¬ p ∣ N - b.1 * b.2 := by
        intro p hp hdvd
        obtain ⟨hpp, hpz, hcop⟩ := hmemP p hp
        have hmem : p ∈ (N - b.1 * b.2).primeFactors :=
          Nat.mem_primeFactors.mpr ⟨hpp, hdvd, hne⟩
        have := hs p hmem hcop
        linarith
      rw [if_pos hs, if_pos hnd]
    · rw [if_neg hs]
      split_ifs <;> norm_num
  -- step 2: the upper bound sieve property and the exchange of sums
  have hstep2 : ∑ b ∈ I, (if ∀ p ∈ PP, ¬ p ∣ N - b.1 * b.2 then (1 : ℝ) else 0) ≤
      ∑ T ∈ PP.powerset, lam T * A (∏ p ∈ T, p) := by
    calc ∑ b ∈ I, (if ∀ p ∈ PP, ¬ p ∣ N - b.1 * b.2 then (1 : ℝ) else 0)
        ≤ ∑ b ∈ I, ∑ T ∈ PP.powerset.filter (fun T => (∏ p ∈ T, p) ∣ N - b.1 * b.2), lam T :=
          Finset.sum_le_sum (fun b _ => hup _)
      _ = ∑ b ∈ I, ∑ T ∈ PP.powerset,
            (if (∏ p ∈ T, p) ∣ N - b.1 * b.2 then lam T else 0) := by
          apply Finset.sum_congr rfl
          intro b _
          rw [Finset.sum_filter]
      _ = ∑ T ∈ PP.powerset, ∑ b ∈ I,
            (if (∏ p ∈ T, p) ∣ N - b.1 * b.2 then lam T else 0) := Finset.sum_comm
      _ = ∑ T ∈ PP.powerset, lam T * A (∏ p ∈ T, p) := by
          apply Finset.sum_congr rfl
          intro T _
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
          ring
  -- step 3: each term against X/φ(d) and the remainder
  have hterm : ∀ T ∈ PP.powerset, lam T * A (∏ p ∈ T, p) ≤
      X * (lam T * ∏ p ∈ T, (1 / ((p : ℝ) - 1))) +
        (if lam T = 0 then 0 else f (∏ p ∈ T, p)) := by
    intro T hT
    have hTP : T ⊆ PP := Finset.mem_powerset.mp hT
    have hTprime : ∀ p ∈ T, p.Prime := fun p hp => (hmemP p (hTP hp)).1
    have hphi : X / ((∏ p ∈ T, p).totient : ℝ) = X * ∏ p ∈ T, (1 / ((p : ℝ) - 1)) := by
      rw [totient_prod_primes_split118TwoI T hTprime, Finset.prod_div_distrib,
        Finset.prod_const_one]
      ring
    have hsplit : lam T * A (∏ p ∈ T, p) =
        X * (lam T * ∏ p ∈ T, (1 / ((p : ℝ) - 1))) +
          lam T * (A (∏ p ∈ T, p) - X / ((∏ p ∈ T, p).totient : ℝ)) := by
      rw [hphi]; ring
    rw [hsplit]
    by_cases h0 : lam T = 0
    · rw [if_pos h0, h0]; simp
    · rw [if_neg h0]
      have hb : lam T * (A (∏ p ∈ T, p) - X / ((∏ p ∈ T, p).totient : ℝ)) ≤
          f (∏ p ∈ T, p) := by
        calc lam T * (A (∏ p ∈ T, p) - X / ((∏ p ∈ T, p).totient : ℝ))
            ≤ |lam T * (A (∏ p ∈ T, p) - X / ((∏ p ∈ T, p).totient : ℝ))| := le_abs_self _
          _ = |lam T| * f (∏ p ∈ T, p) := abs_mul _ _
          _ ≤ 1 * f (∏ p ∈ T, p) :=
              mul_le_mul_of_nonneg_right (hlam1 T) (abs_nonneg _)
          _ = f (∏ p ∈ T, p) := one_mul _
      linarith
  -- step 4: R_D ≤ caiRem118Two
  have hrem : ∑ T ∈ PP.powerset, (if lam T = 0 then 0 else f (∏ p ∈ T, p)) ≤
      caiRem118Two N 0.95 D := by
    have hcongr : ∑ T ∈ PP.powerset, (if lam T = 0 then 0 else f (∏ p ∈ T, p)) =
        ∑ T ∈ PP.powerset.filter (fun T => lam T ≠ 0), f (∏ p ∈ T, p) := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro T _
      by_cases h0 : lam T = 0
      · simp [h0]
      · simp [h0]
    have hinj : Set.InjOn (fun T : Finset ℕ => ∏ p ∈ T, p)
        ↑(PP.powerset.filter (fun T => lam T ≠ 0)) := by
      intro T1 h1 T2 h2 heq
      have hp1 : ∀ p ∈ T1, p.Prime := fun p hp =>
        (hmemP p (Finset.mem_powerset.mp (Finset.mem_filter.mp h1).1 hp)).1
      have hp2 : ∀ p ∈ T2, p.Prime := fun p hp =>
        (hmemP p (Finset.mem_powerset.mp (Finset.mem_filter.mp h2).1 hp)).1
      have e1 := Nat.primeFactors_prod hp1
      have e2 := Nat.primeFactors_prod hp2
      simp only at heq
      rw [← e1, ← e2, heq]
    rw [hcongr, ← Finset.sum_image hinj]
    unfold caiRem118Two
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro d hd
      obtain ⟨T, hT, rfl⟩ := Finset.mem_image.mp hd
      obtain ⟨hTp, hl⟩ := Finset.mem_filter.mp hT
      have hTP : T ⊆ PP := Finset.mem_powerset.mp hTp
      have hTprime : ∀ p ∈ T, p.Prime := fun p hp => (hmemP p (hTP hp)).1
      have hlt := hsupp T hTp hl
      have hpos : 0 < ∏ p ∈ T, p := Finset.prod_pos (fun p hp => (hTprime p hp).pos)
      simp only [Finset.mem_filter, Finset.mem_Icc]
      refine ⟨⟨hpos, Nat.le_floor hlt.le⟩, ?_, ?_⟩
      · refine Finset.squarefree_prod_of_pairwise_isCoprime (fun p hp q hq hpq => ?_)
          (fun p hp => (hTprime p hp).squarefree)
        simp only [Function.onFun, ← Nat.coprime_iff_isRelPrime]
        exact (Nat.coprime_primes (hTprime p hp) (hTprime q hq)).mpr hpq
      · exact Nat.Coprime.prod_left (fun p hp => (hmemP p (hTP hp)).2.2)
    · intro d _ _
      exact abs_nonneg _
  calc (caiSiftL118Two N 0.95 z : ℝ)
      ≤ ∑ b ∈ I, (if ∀ p ∈ PP, ¬ p ∣ N - b.1 * b.2 then (1 : ℝ) else 0) := hstep1
    _ ≤ ∑ T ∈ PP.powerset, lam T * A (∏ p ∈ T, p) := hstep2
    _ ≤ ∑ T ∈ PP.powerset, (X * (lam T * ∏ p ∈ T, (1 / ((p : ℝ) - 1))) +
          (if lam T = 0 then 0 else f (∏ p ∈ T, p))) := Finset.sum_le_sum hterm
    _ = X * ∑ T ∈ PP.powerset, lam T * ∏ p ∈ T, (1 / ((p : ℝ) - 1)) +
          ∑ T ∈ PP.powerset, (if lam T = 0 then 0 else f (∏ p ∈ T, p)) := by
        rw [Finset.sum_add_distrib, Finset.mul_sum]
    _ ≤ X * ∑ T ∈ PP.powerset, lam T * ∏ p ∈ T, (1 / ((p : ℝ) - 1)) +
          caiRem118Two N 0.95 D := by linarith

/-- Page 603, display 4.10, Lemma 1 applied to L: the exact statement of leaf118TwoL_lemma1 in
Split118SieveTwoLinear.lean, from the Iwaniec weights LEAF, the A2 LEAF and the counting step,
with D = N^{θ - 1/2}/log^B N tending to infinity and X ≥ 0. -/
theorem leaf118TwoL_lemma1_split118TwoI (B : ℝ) (hB : 0 < B) (δ : ℝ) (hδ : 0 < δ) :
    ∃ N0 : ℕ, ∀ N : ℕ, Even N → N0 ≤ N →
      (caiSiftL118Two N 0.95 (Real.sqrt (caiD118Two N 0.95 B)) : ℝ) ≤
        caiX118Two N 0.95 *
          (∏ p ∈ (range (N + 1)).filter (fun p : ℕ => p.Prime ∧
              (p : ℝ) < Real.sqrt (caiD118Two N 0.95 B) ∧ Nat.Coprime p N),
            (1 - 1 / ((p : ℝ) - 1))) * (Real.exp Real.eulerMascheroniConstant + δ) +
          caiRem118Two N 0.95 (caiD118Two N 0.95 B) := by
  obtain ⟨K, hK, hA2⟩ := leaf118TwoI_A2
  obtain ⟨D0, hD0⟩ := leaf118TwoI_iwaniec_upper K hK δ hδ
  obtain ⟨N1, hN1⟩ := sqrt_level_ge_split118TwoM B hB (max D0 1)
  obtain ⟨N2, hN2⟩ := caiX_nonneg_split118TwoL
  refine ⟨max N1 N2, fun N hev hN => ?_⟩
  set D := caiD118Two N 0.95 B with hDdef
  set PP := (range (N + 1)).filter (fun p : ℕ => p.Prime ∧
    (p : ℝ) < Real.sqrt D ∧ Nat.Coprime p N) with hPP
  have hs : max D0 1 ≤ Real.sqrt D := hN1 N (le_trans (le_max_left _ _) hN)
  have hX : 0 ≤ caiX118Two N 0.95 := hN2 N (le_trans (le_max_right _ _) hN)
  have hs1 : 1 ≤ Real.sqrt D := le_trans (le_max_right _ _) hs
  have hD0le : D0 ≤ D := by
    have hDnn : 0 ≤ D := by
      by_contra hneg
      have := Real.sqrt_eq_zero_of_nonpos (le_of_lt (not_le.mp hneg))
      linarith
    have hss : Real.sqrt D * Real.sqrt D = D := Real.mul_self_sqrt hDnn
    nlinarith [le_max_left D0 1]
  have hmem : ∀ p ∈ PP,
      p.Prime ∧ (p : ℝ) < Real.sqrt D ∧ Nat.Coprime p N := by
    intro p hp
    simp only [hPP, Finset.mem_filter] at hp
    exact hp.2
  have hg : ∀ p ∈ PP,
      0 ≤ (fun p : ℕ => 1 / ((p : ℝ) - 1)) p ∧ (fun p : ℕ => 1 / ((p : ℝ) - 1)) p < 1 := by
    intro p hp
    obtain ⟨hpp, _, hcop⟩ := hmem p hp
    have h2 : p ≠ 2 := by
      rintro rfl
      exact (Nat.Prime.coprime_iff_not_dvd hpp).mp hcop (even_iff_two_dvd.mp hev)
    have h3 : (3 : ℝ) ≤ p := by
      have := hpp.two_le
      exact_mod_cast (show 3 ≤ p by omega)
    simp only
    constructor
    · exact (one_div_pos.mpr (by linarith)).le
    · rw [div_lt_one (by linarith)]
      linarith
  obtain ⟨lam, h1, h2, h3, h4⟩ := hD0 D hD0le (PP)
    (fun p hp => ⟨(hmem p hp).1, (hmem p hp).2.1⟩) (fun p : ℕ => 1 / ((p : ℝ) - 1)) hg
    (fun w hw hwz => hA2 N hev (Real.sqrt D) w hw hwz)
  have hc := sift_le_weights_split118TwoI N (Real.sqrt D) D _ hmem lam h1 h2 h3
  have hm : caiX118Two N 0.95 * ∑ T ∈ (PP).powerset,
        lam T * ∏ p ∈ T, (1 / ((p : ℝ) - 1)) ≤
      caiX118Two N 0.95 * ((∏ p ∈ PP, (1 - 1 / ((p : ℝ) - 1))) *
        (Real.exp Real.eulerMascheroniConstant + δ)) :=
    mul_le_mul_of_nonneg_left h4 hX
  linarith

end LeanLab.Cai2002

#print axioms LeanLab.Cai2002.sift_le_weights_split118TwoI
#print axioms LeanLab.Cai2002.leaf118TwoL_lemma1_split118TwoI
