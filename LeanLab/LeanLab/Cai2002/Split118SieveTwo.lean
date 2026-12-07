/-
P0044, Cai 2002, page 602 to 604, the proof of display 4.14:
S2 ≤ 6.8086 C(N) N^θ / log² N for θ = 0.95 and every large even N.
This file splits the proof into four cited pieces, the first proved and three LEAF theorems below, and proves the
exact statement of leaf118_sieve_two in Decomp118.lean from them in
leaf118_sieve_two_split118Two. The pieces follow the paper:
displays 4.8 and 4.9, the switch to the sifted multiset L;
display 4.10, Lemma 1, Iwaniec's upper linear sieve at level D = N^{θ-1/2}/log^B N, z = D^{1/2};
displays 4.11 and 4.12, the remainders R1 and R2 with Lemma 4;
display 4.13, Huxley's short interval theorem with integration by parts.
The integral constant is the proof of eq414 in Integral414.lean, repeated with the strict
reserve 6.8085, as eq414_margin118 in Decomp118.lean does; Decomp118 is not imported.
AI wrote the Lean code, Claude, burst-20261207, session S3. Binary Goldbach is open.
-/
import Mathlib
import LeanLab.Cai2002.Sum41
import LeanLab.Cai2002.Integral414
import LeanLab.Cai2002.AnalyticInputs118
import LeanLab.ChenExplicit.Reductions

open Filter Finset Real intervalIntegral Set
open scoped Topology

noncomputable section
namespace LeanLab.Cai2002

/-! ### Definitions of page 602, display 4.8 onward -/

/-- The set E of page 602, after display 4.8: the products e = p1 p2 of primes with
N^{1/11} ≤ p1 < N^{1/3.29} ≤ p2 < (N/p1)^{1/2} and (p1 p2, N) = 1. -/
def caiE118Two (N : ℕ) : Finset ℕ := by
  classical exact (range (N + 1)).filter (fun e => ∃ p1 ∈ range (N + 1), ∃ p2 ∈ range (N + 1),
    p1.Prime ∧ p2.Prime ∧ e = p1 * p2 ∧ z1 N ≤ (p1 : ℝ) ∧ (p1 : ℝ) < z2 N ∧
      z2 N ≤ (p2 : ℝ) ∧ (p2 : ℝ) < ((N : ℝ) / p1) ^ (1 / 2 : ℝ) ∧ Nat.Coprime (p1 * p2) N)

/-- The index multiset of the set L of page 602: the pairs (e, p) with e in E, p prime,
(p, N) = 1 and N - N^θ < e p < N; the element of L is l = N - e p. -/
def caiLIdx118Two (N : ℕ) (θ : ℝ) : Finset (ℕ × ℕ) := by
  classical exact (caiE118Two N ×ˢ range (N + 1)).filter (fun b => b.2.Prime ∧
    Nat.Coprime b.2 N ∧ (N : ℝ) - (N : ℝ) ^ θ < ((b.1 * b.2 : ℕ) : ℝ) ∧ b.1 * b.2 < N)

/-- S(L, P, z) of display 4.9, P the primes coprime to N: the members l = N - e p of L
with no prime factor r < z, (r, N) = 1. -/
def caiSiftL118Two (N : ℕ) (θ z : ℝ) : ℕ := by
  classical exact ((caiLIdx118Two N θ).filter (fun b =>
    ∀ r ∈ (N - b.1 * b.2).primeFactors, Nat.Coprime r N → z ≤ (r : ℝ))).card

/-- The sieve size X of page 602 to 603: the sum over e in E of Li(N/e) - Li((N - N^θ)/e). -/
def caiX118Two (N : ℕ) (θ : ℝ) : ℝ :=
  ∑ e ∈ caiE118Two N, (li118 ((N : ℝ) / e) - li118 (((N : ℝ) - (N : ℝ) ^ θ) / e))

/-- The sieve level D = N^{θ - 1/2} / log^B N of page 603. -/
def caiD118Two (N : ℕ) (θ B : ℝ) : ℝ := (N : ℝ) ^ (θ - 1 / 2) / Real.log N ^ B

/-- The total remainder of Lemma 1 for L at level D, page 603, with density
ω(d)/d = 1/φ(d): the sum over squarefree d ≤ D, (d, N) = 1, of |#{l ∈ L : d ∣ l} - X/φ(d)|.
The paper bounds it by R1 + R2 of display 4.10. -/
def caiRem118Two (N : ℕ) (θ D : ℝ) : ℝ :=
  ∑ d ∈ (Finset.Icc 1 ⌊D⌋₊).filter (fun d => Squarefree d ∧ Nat.Coprime d N),
    |((((caiLIdx118Two N θ).filter (fun b => d ∣ N - b.1 * b.2)).card : ℕ) : ℝ) -
      caiX118Two N θ / (Nat.totient d : ℝ)|

/-! ### The cited pieces -/

/-- Page 602, displays 4.8 and 4.9, one member of L: a p counted by S2 with
N - p = p1 p2 p3, z ≤ p and p ≠ N^θ gives the pair e = p1 p2, p3 of L, and l = N - e p3 = p
survives the sieve by the primes below z. -/
theorem switch_mem118Two (N p p1 p2 p3 : ℕ) (z : ℝ) (hp : p ∈ Pset N 0.95)
    (h1 : p1.Prime) (h2 : p2.Prime) (h3 : p3.Prime) (ha : N - p = p1 * p2 * p3)
    (hz1 : z1 N ≤ (p1 : ℝ)) (hz12 : (p1 : ℝ) < z2 N) (hz2 : z2 N ≤ (p2 : ℝ)) (h23 : p2 < p3)
    (hzp : z ≤ (p : ℝ)) (hne : (p : ℝ) ≠ (N : ℝ) ^ (0.95 : ℝ)) :
    (p1 * p2, p3) ∈ caiLIdx118Two N 0.95 ∧
      ∀ r ∈ (N - p1 * p2 * p3).primeFactors, Nat.Coprime r N → z ≤ (r : ℝ) := by
  classical
  obtain ⟨hpN, hpp, hpθ, hcop, _⟩ := mem_Pset hp
  have hp1 := h1.two_le
  have hp2 := h2.two_le
  have hp3 := h3.two_le
  have hpos : 0 < p1 * p2 := Nat.mul_pos (by omega) (by omega)
  have hle : p1 * p2 * p3 ≤ N := by omega
  have he_le : p1 * p2 ≤ N := le_trans (Nat.le_mul_of_pos_right _ (by omega)) hle
  have hp3_le : p3 ≤ N := le_trans (Nat.le_mul_of_pos_left _ hpos) hle
  have hp1_le : p1 ≤ N := le_trans (Nat.le_mul_of_pos_right _ (by omega)) he_le
  have hp2_le : p2 ≤ N := le_trans (Nat.le_mul_of_pos_left _ (by omega)) he_le
  have hlt : p1 * p2 * p3 < N := by have := hpp.two_le; omega
  have hsq : p1 * (p2 * p2) < N := by
    have : p1 * (p2 * p2) < p1 * (p2 * p3) :=
      Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_pos_left h23 (by omega)) (by omega)
    calc p1 * (p2 * p2) < p1 * (p2 * p3) := this
      _ = p1 * p2 * p3 := by ring
      _ < N := hlt
  have hdiff : N - p1 * p2 * p3 = p := by omega
  simp only [caiLIdx118Two, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
  refine ⟨⟨⟨?_, by omega⟩, h3, ?_, ?_, hlt⟩, ?_⟩
  · simp only [caiE118Two, Finset.mem_filter, Finset.mem_range]
    refine ⟨by omega, p1, by simp; omega, p2, by simp; omega, h1, h2, rfl, hz1, hz12, hz2, ?_, ?_⟩
    · have hp1r : (0 : ℝ) < p1 := by exact_mod_cast (show 0 < p1 by omega)
      rw [← Real.sqrt_eq_rpow]
      apply Real.lt_sqrt (by positivity) |>.mpr
      rw [lt_div_iff₀ hp1r]
      have : ((p1 * (p2 * p2) : ℕ) : ℝ) < (N : ℝ) := by exact_mod_cast hsq
      push_cast at this
      nlinarith
    · exact Nat.Coprime.coprime_dvd_left (by rw [ha]; exact dvd_mul_right _ _) hcop
  · exact Nat.Coprime.coprime_dvd_left (by rw [ha]; exact dvd_mul_left _ _) hcop
  · have hc : ((p1 * p2 * p3 : ℕ) : ℝ) = (N : ℝ) - p := by
      rw [← ha]; push_cast [Nat.cast_sub hpN.le]; ring
    rw [hc]
    have : (p : ℝ) < (N : ℝ) ^ (0.95 : ℝ) := lt_of_le_of_ne hpθ hne
    linarith
  · intro r hr _
    rw [hdiff] at hr
    have hrp : r = p := (Nat.prime_dvd_prime_iff_eq (Nat.prime_of_mem_primeFactors hr) hpp).mp
      (Nat.dvd_of_mem_primeFactors hr)
    rw [hrp]; exact hzp

/-- Cai 2002 page 602, displays 4.8 and 4.9, proved here.
Writing N - p = p1 p2 p3 with e = p1 p2 in E, every p counted by S2 gives the member
l = p of L; those with p < z ≤ N^{1/3} number at most N^{1/3}, one more may have p = N^θ,
the others survive the sieve by primes below z, so S2 ≤ S(L, P, z) + 3 N^{2/3}. -/
theorem leaf118Two_switch :
    ∃ K : ℝ, ∃ N0 : ℕ, ∀ N : ℕ, Even N → N0 ≤ N → ∀ z : ℝ, z ≤ (N : ℝ) ^ (1 / 3 : ℝ) →
      (S2 N 0.95 : ℝ) ≤ (caiSiftL118Two N 0.95 z : ℝ) + K * (N : ℝ) ^ (2 / 3 : ℝ) := by
  classical
  refine ⟨3, 1, fun N _ hN z hz => ?_⟩
  let Q : ℕ → Prop := fun p => ∃ p1 p2 p3 : ℕ, p1.Prime ∧ p2.Prime ∧ p3.Prime ∧
    N - p = p1 * p2 * p3 ∧ z1 N ≤ (p1 : ℝ) ∧ (p1 : ℝ) < z2 N ∧ z2 N ≤ (p2 : ℝ) ∧ p2 < p3
  let T := (Pset N 0.95).filter Q
  have hS2 : S2 N 0.95 = T.card := by
    unfold S2 rho2
    rw [Finset.card_filter]
  let G : ℕ → Prop := fun p => z ≤ (p : ℝ) ∧ (p : ℝ) ≠ (N : ℝ) ^ (0.95 : ℝ)
  have hsplit : T.card = (T.filter G).card + (T.filter (fun p => ¬ G p)).card :=
    (Finset.card_filter_add_card_filter_not G).symm
  -- the good part injects into the sifted L
  let f : ℕ → ℕ × ℕ := fun p => if h : Q p then
    (h.choose * h.choose_spec.choose, h.choose_spec.choose_spec.choose) else (0, 0)
  have hgood : (T.filter G).card ≤ caiSiftL118Two N 0.95 z := by
    unfold caiSiftL118Two
    apply Finset.card_le_card_of_injOn f
    · intro p hp
      have hp' := Finset.mem_filter.mp hp
      have hpT := Finset.mem_filter.mp hp'.1
      have hQ : Q p := hpT.2
      obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8⟩ := hQ.choose_spec.choose_spec.choose_spec
      have hfp : f p = (hQ.choose * hQ.choose_spec.choose, hQ.choose_spec.choose_spec.choose) := by
        simp only [f, dif_pos hQ]
      have hm := switch_mem118Two N p _ _ _ z hpT.1 g1 g2 g3 g4 g5 g6 g7 g8 hp'.2.1 hp'.2.2
      rw [hfp]
      rw [Finset.mem_coe]
      convert (Finset.mem_filter (p := fun b : ℕ × ℕ =>
        ∀ r ∈ (N - b.1 * b.2).primeFactors, Nat.Coprime r N → z ≤ (r : ℝ))).mpr ⟨hm.1, hm.2⟩
    · intro p hp q hq hpq
      have hp' := Finset.mem_filter.mp (Finset.mem_coe.mp hp)
      have hq' := Finset.mem_filter.mp (Finset.mem_coe.mp hq)
      have hpT := Finset.mem_filter.mp hp'.1
      have hqT := Finset.mem_filter.mp hq'.1
      have hQp : Q p := hpT.2
      have hQq : Q q := hqT.2
      have ep := hQp.choose_spec.choose_spec.choose_spec.2.2.2.1
      have eq := hQq.choose_spec.choose_spec.choose_spec.2.2.2.1
      have hfp : f p = (hQp.choose * hQp.choose_spec.choose, hQp.choose_spec.choose_spec.choose) := by
        simp only [f, dif_pos hQp]
      have hfq : f q = (hQq.choose * hQq.choose_spec.choose, hQq.choose_spec.choose_spec.choose) := by
        simp only [f, dif_pos hQq]
      rw [hfp, hfq] at hpq
      have h1 := congrArg (fun b : ℕ × ℕ => b.1 * b.2) hpq
      simp only at h1
      have hpN := (mem_Pset hpT.1).1
      have hqN := (mem_Pset hqT.1).1
      omega
  -- the bad part is small
  have hbad : (T.filter (fun p => ¬ G p)) ⊆
      Finset.range (⌊z⌋₊ + 1) ∪ T.filter (fun p => (p : ℝ) = (N : ℝ) ^ (0.95 : ℝ)) := by
    intro p hp
    have hp' := Finset.mem_filter.mp hp
    rw [Finset.mem_union]
    by_cases hzp : z ≤ (p : ℝ)
    · right
      refine Finset.mem_filter.mpr ⟨hp'.1, ?_⟩
      by_contra hne
      exact hp'.2 ⟨hzp, hne⟩
    · left
      push_neg at hzp
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor hzp.le))
  have hone : (T.filter (fun p : ℕ => ((p : ℕ) : ℝ) = (N : ℝ) ^ (0.95 : ℝ))).card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro a ha b hb
    have h1 := (Finset.mem_filter.mp ha).2
    have h2 := (Finset.mem_filter.mp hb).2
    exact_mod_cast h1.trans h2.symm
  have hbadc : (T.filter (fun p => ¬ G p)).card ≤ ⌊z⌋₊ + 2 := by
    have := (Finset.card_le_card hbad).trans (Finset.card_union_le _ _)
    rw [Finset.card_range] at this
    omega
  have hNr : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hfl : (⌊z⌋₊ : ℝ) ≤ (N : ℝ) ^ (1 / 3 : ℝ) :=
    (Nat.cast_le.mpr (Nat.floor_mono hz)).trans (Nat.floor_le (by positivity))
  have h13 : (N : ℝ) ^ (1 / 3 : ℝ) ≤ (N : ℝ) ^ (2 / 3 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hNr (by norm_num)
  have h23 : (1 : ℝ) ≤ (N : ℝ) ^ (2 / 3 : ℝ) := Real.one_le_rpow hNr (by norm_num)
  have hgr : ((T.filter G).card : ℝ) ≤ (caiSiftL118Two N 0.95 z : ℝ) := by exact_mod_cast hgood
  have hbr : ((T.filter (fun p => ¬ G p)).card : ℝ) ≤ (⌊z⌋₊ : ℝ) + 2 := by exact_mod_cast hbadc
  rw [hS2, hsplit]
  push_cast
  linarith

/-- LEAF: Cai 2002 page 603, display 4.10, Lemma 1 applied to L. Class HARD, cited wall:
Iwaniec's upper linear sieve with F(2) = e^γ, and the Mertens product
V(z) = (2 e^{-γ} + o(1)) C(N) / log z at z = D^{1/2}, log z = (2θ - 1)/4 log N + O(log log N),
giving S(L, P, z) ≤ 8/(2θ - 1) (1 + o(1)) C(N) X / log N + R1 + R2. -/
theorem leaf118Two_linear_sieve (B : ℝ) (hB : 0 < B) (δ : ℝ) (hδ : 0 < δ) :
    ∃ N0 : ℕ, ∀ N : ℕ, Even N → N0 ≤ N →
      (caiSiftL118Two N 0.95 (Real.sqrt (caiD118Two N 0.95 B)) : ℝ) ≤
        (8 / (2 * 0.95 - 1) + δ) * (C N * caiX118Two N 0.95 / Real.log N) +
          caiRem118Two N 0.95 (caiD118Two N 0.95 B) := by
  sorry

/-- LEAF: Cai 2002 page 603, displays 4.11 and 4.12. Class HARD, cited wall: Lemma 4 of
page 599, the Pan and Pan mean value theorem, gives R1 ≪ N^θ / log^5 N for a suitable
B = B(5) > 0, and the elementary divisor sum 4.11 gives R2 ≪ N^{10/11} log² N. -/
theorem leaf118Two_remainder :
    ∃ B : ℝ, 0 < B ∧ ∃ K : ℝ, ∃ N0 : ℕ, ∀ N : ℕ, Even N → N0 ≤ N →
      caiRem118Two N 0.95 (caiD118Two N 0.95 B) ≤
        K * ((N : ℝ) ^ (0.95 : ℝ) / Real.log N ^ 5 +
          (N : ℝ) ^ (10 / 11 : ℝ) * Real.log N ^ 2) := by
  sorry

/-- LEAF: Cai 2002 page 603 to 604, display 4.13. Class HARD, cited wall: Huxley's prime
number theorem in short intervals and integration by parts turn X into
N^θ / log N times the integral from 2.29 to 10 of log(2.29 - 3.29/(s+1))/s, with factor 1 + o(1);
only the upper half is used. -/
theorem leaf118Two_huxley (δ : ℝ) (hδ : 0 < δ) :
    ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N →
      caiX118Two N 0.95 ≤
        ((∫ s in (2.29 : ℝ)..10, Real.log (2.29 - 3.29 / (s + 1)) / s) + δ) *
          ((N : ℝ) ^ (0.95 : ℝ) / Real.log N) := by
  sorry

/-! ### Proved helpers -/

/-- Page 604 display 4.14 constant with a strict reserve, the proof of eq414 in Integral414.lean
and of eq414_margin118 in Decomp118.lean, repeated so Decomp118 need not be imported. -/
theorem eq414_margin118Two :
    8 / (2 * (0.95 : ℝ) - 1) * ∫ t in (2.29 : ℝ)..10, Real.log (2.29 - 3.29 / (t + 1)) / t ≤
      6.8085 := by
  rw [change_var]
  have hab : (1 / 11 : ℝ) ≤ 100 / 329 := by norm_num
  have hmono : ∫ s in (1 / 11 : ℝ)..(100 / 329), Real.log (2.29 - 3.29 * s) * (1 / s + 1 / (1 - s))
      ≤ ∫ s in (1 / 11 : ℝ)..(100 / 329), Qv (vf s) * (1 / s + 1 / (1 - s)) := by
    apply intervalIntegral.integral_mono_on hab (h_cont.intervalIntegrable_of_Icc hab)
      (Q_cont.intervalIntegrable_of_Icc hab)
    intro s hs
    have hw : 0 ≤ 1 / s + 1 / (1 - s) := by
      have h1 : (1 / 11 : ℝ) ≤ s := hs.1
      have h2 : s ≤ (100 / 329 : ℝ) := hs.2
      have : 0 < 1 - s := by linarith
      have : 0 < s := by linarith
      positivity
    exact mul_le_mul_of_nonneg_right (log_le_Qv hs) hw
  have hsplit : ∫ s in (1 / 11 : ℝ)..(100 / 329), Qv (vf s) * (1 / s + 1 / (1 - s)) =
      (∫ s in (1 / 11 : ℝ)..(100 / 329), Rp s) + Qv (vf 0) * (∫ s in (1 / 11 : ℝ)..(100 / 329), s⁻¹)
        + Qv (vf 1) * (∫ s in (1 / 11 : ℝ)..(100 / 329), (1 - s)⁻¹) := by
    have hc : ∫ s in (1 / 11 : ℝ)..(100 / 329), Qv (vf s) * (1 / s + 1 / (1 - s)) =
        ∫ s in (1 / 11 : ℝ)..(100 / 329), (Rp s + Qv (vf 0) * s⁻¹ + Qv (vf 1) * (1 - s)⁻¹) := by
      apply intervalIntegral.integral_congr
      intro s hs
      rw [Set.uIcc_of_le hab] at hs
      have h1 : (1 / 11 : ℝ) ≤ s := hs.1
      have h2 : s ≤ (100 / 329 : ℝ) := hs.2
      exact split_Q (by intro h'; linarith) (by intro h'; linarith)
    rw [hc]
    have iR : IntervalIntegrable Rp MeasureTheory.volume (1 / 11 : ℝ) (100 / 329) := by
      apply Continuous.intervalIntegrable; unfold Rp; fun_prop
    have i1 := (inv_cont.intervalIntegrable_of_Icc (μ := MeasureTheory.volume) hab).const_mul (Qv (vf 0))
    have i2 := (inv1_cont.intervalIntegrable_of_Icc (μ := MeasureTheory.volume) hab).const_mul (Qv (vf 1))
    rw [intervalIntegral.integral_add (iR.add i1) i2, intervalIntegral.integral_add iR i1,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  have hinv : ∫ s in (1 / 11 : ℝ)..(100 / 329), s⁻¹ = Real.log (1100 / 329) := by
    rw [integral_inv_of_pos (by norm_num) (by norm_num)]; norm_num
  have hinv1 : ∫ s in (1 / 11 : ℝ)..(100 / 329), (1 - s)⁻¹ = Real.log (3290 / 2519) := by
    rw [intervalIntegral.integral_comp_sub_left (fun x => x⁻¹) (1 : ℝ),
      integral_inv_of_pos (by norm_num) (by norm_num)]
    norm_num
  rw [hsplit, hinv, hinv1, integral_Rp] at hmono
  have hQ0 : 0 < Qv (vf 0) := by unfold Qv vf; norm_num
  have hQ1 : 0 < Qv (vf 1) := by unfold Qv vf; norm_num
  have l1 := mul_le_mul_of_nonneg_left log_ba_le hQ0.le
  have l2 := mul_le_mul_of_nonneg_left log_r2_le hQ1.le
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, rC] at hmono
  norm_num [Qv, vf] at hmono l1 l2
  norm_num
  linarith

/-- C(N) is at least the twin prime constant, page 597. -/
theorem twinC_le_C118Two (N : ℕ) : LeanLab.ChenExplicit.twinC ≤ C N := by
  unfold C
  exact le_mul_of_one_le_right LeanLab.ChenExplicit.twinC_pos.le
    (LeanLab.ChenExplicit.one_le_oddFactor N)

/-- Page 603 display 4.11 against the main scale: N^{10/11} (1 + log N)^3 is eventually at most
η C(N) N^θ / log² N. The proof of remainder_log_cube_small118 in Decomp118.lean, repeated. -/
theorem remainder_log_cube_small118Two (η : ℝ) (hη : 0 < η) :
    ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N →
      (N : ℝ) ^ (10 / 11 : ℝ) * (1 + log N) ^ 3 ≤
        η * (C N * (N : ℝ) ^ (0.95 : ℝ) / log N ^ 2) := by
  have hc := LeanLab.ChenExplicit.twinC_pos
  have ho : (fun n : ℕ => log (n : ℝ) ^ 5) =o[atTop]
      (fun n : ℕ => (n : ℝ) ^ (9 / 220 : ℝ)) := by
    have h := (isLittleO_log_rpow_rpow_atTop (5 : ℝ)
      (s := 9 / 220) (by norm_num)).comp_tendsto
        (tendsto_natCast_atTop_atTop (R := ℝ))
    convert h using 1 <;> simp only [Function.comp_def]
    ext n
    exact (Real.rpow_natCast _ 5).symm
  obtain ⟨n0, hn0⟩ := eventually_atTop.mp
    (ho.bound (show 0 < η * LeanLab.ChenExplicit.twinC / 8 by positivity))
  refine ⟨max n0 (max 2 ⌈exp 1⌉₊), fun N hN => ?_⟩
  have hn : n0 ≤ N := (le_max_left ..).trans hN
  have hN2 : 2 ≤ N := (le_max_left 2 _).trans ((le_max_right ..).trans hN)
  have heN : exp 1 ≤ (N : ℝ) := (Nat.le_ceil _).trans
    (Nat.cast_le.mpr ((le_max_right 2 _).trans ((le_max_right ..).trans hN)))
  have hL1 : 1 ≤ log (N : ℝ) := by simpa using log_le_log (exp_pos 1) heN
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hlog : 0 < log (N : ℝ) ^ 2 := by positivity
  have hh := hn0 N hn
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), Real.norm_eq_abs,
    abs_of_pos (rpow_pos_of_pos hNpos _)] at hh
  have hC : LeanLab.ChenExplicit.twinC ≤ C N := twinC_le_C118Two N
  have hpow : (N : ℝ) ^ (0.95 : ℝ) =
      (N : ℝ) ^ (10 / 11 : ℝ) * (N : ℝ) ^ (9 / 220 : ℝ) := by
    rw [← rpow_add hNpos]
    norm_num
  have hcube : (1 + log (N : ℝ)) ^ 3 * log N ^ 2 ≤ 8 * log N ^ 5 := by
    have hh : (1 + log (N : ℝ)) ^ 3 ≤ (2 * log N) ^ 3 :=
      pow_le_pow_left₀ (by positivity) (by linarith) 3
    have hh' := mul_le_mul_of_nonneg_right hh (sq_nonneg (log (N : ℝ)))
    nlinarith only [hh']
  rw [← mul_div_assoc]
  apply (le_div_iff₀ hlog).mpr
  calc
    _ = (N : ℝ) ^ (10 / 11 : ℝ) * ((1 + log N) ^ 3 * log N ^ 2) := by ring
    _ ≤ (N : ℝ) ^ (10 / 11 : ℝ) * (8 * log N ^ 5) :=
      mul_le_mul_of_nonneg_left hcube (rpow_pos_of_pos hNpos _).le
    _ ≤ (N : ℝ) ^ (10 / 11 : ℝ) *
        (8 * ((η * LeanLab.ChenExplicit.twinC / 8) * (N : ℝ) ^ (9 / 220 : ℝ))) := by
      gcongr
    _ = η * (LeanLab.ChenExplicit.twinC * (N : ℝ) ^ (0.95 : ℝ)) := by rw [hpow]; ring
    _ ≤ η * (C N * (N : ℝ) ^ (0.95 : ℝ)) := by
      gcongr

/-- Page 603 display 4.12 against the main scale: N^θ / log^5 N is eventually at most
η C(N) N^θ / log² N. -/
theorem log_five_small118Two (η : ℝ) (hη : 0 < η) :
    ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N →
      (N : ℝ) ^ (0.95 : ℝ) / log N ^ 5 ≤ η * (C N * (N : ℝ) ^ (0.95 : ℝ) / log N ^ 2) := by
  have hc := LeanLab.ChenExplicit.twinC_pos
  set L0 : ℝ := max 1 (1 / (η * LeanLab.ChenExplicit.twinC))
  refine ⟨⌈exp L0⌉₊ + 1, fun N hN => ?_⟩
  have heN : exp L0 ≤ (N : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast (by omega : ⌈exp L0⌉₊ ≤ N))
  have hNpos : (0 : ℝ) < N := lt_of_lt_of_le (exp_pos _) heN
  have hL : L0 ≤ log (N : ℝ) := by simpa using log_le_log (exp_pos L0) heN
  have hL1 : 1 ≤ log (N : ℝ) := (le_max_left _ _).trans hL
  have hL2 : 1 / (η * LeanLab.ChenExplicit.twinC) ≤ log (N : ℝ) := (le_max_right _ _).trans hL
  have hηc : 0 < η * LeanLab.ChenExplicit.twinC := mul_pos hη hc
  have h1 : 1 ≤ η * LeanLab.ChenExplicit.twinC * log (N : ℝ) := by
    rw [div_le_iff₀' hηc] at hL2; linarith
  have hl3 : log (N : ℝ) ≤ log (N : ℝ) ^ 3 := by
    nlinarith [mul_nonneg (mul_nonneg (sub_nonneg.2 hL1) (by linarith : (0 : ℝ) ≤ log (N : ℝ)))
      (by linarith : (0 : ℝ) ≤ log (N : ℝ) + 1)]
  have hC := twinC_le_C118Two N
  have hP : 0 < (N : ℝ) ^ (0.95 : ℝ) := rpow_pos_of_pos hNpos _
  have hlp : 0 < log (N : ℝ) := by linarith
  rw [div_le_iff₀ (by positivity)]
  have e : η * (C N * (N : ℝ) ^ (0.95 : ℝ) / log N ^ 2) * log N ^ 5 =
      (η * C N * log N ^ 3) * (N : ℝ) ^ (0.95 : ℝ) := by
    field_simp
  rw [e]
  have h2 : 1 ≤ η * C N * log (N : ℝ) ^ 3 := by
    have : η * LeanLab.ChenExplicit.twinC * log (N : ℝ) ≤ η * C N * log (N : ℝ) ^ 3 := by
      have := mul_le_mul hC hl3 hlp.le (hc.le.trans hC)
      nlinarith
    linarith
  nlinarith

/-- Page 604: z = D^{1/2} ≤ N^{1/3} for the level D of page 603 once log N ≥ 1, so display 4.9
applies at the sieve's z. -/
theorem sqrt_level_le118Two (N : ℕ) (B : ℝ) (hB : 0 < B) (hL : 1 ≤ Real.log N) :
    Real.sqrt (caiD118Two N 0.95 B) ≤ (N : ℝ) ^ (1 / 3 : ℝ) := by
  have hNpos : (0 : ℝ) < N := by
    by_contra h
    push_neg at h
    have : (N : ℝ) = 0 := le_antisymm h (Nat.cast_nonneg N)
    rw [this, Real.log_zero] at hL; linarith
  have hN1 : (1 : ℝ) ≤ N := by
    by_contra h
    push_neg at h
    have := Real.log_neg hNpos h
    linarith
  have hLB : 1 ≤ Real.log N ^ B := Real.one_le_rpow hL hB.le
  have hD : caiD118Two N 0.95 B ≤ (N : ℝ) ^ (2 / 3 : ℝ) := by
    unfold caiD118Two
    rw [div_le_iff₀ (by linarith)]
    have h1 : (N : ℝ) ^ ((0.95 : ℝ) - 1 / 2) ≤ (N : ℝ) ^ (2 / 3 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)
    have h2 : 0 ≤ (N : ℝ) ^ (2 / 3 : ℝ) := (rpow_pos_of_pos hNpos _).le
    nlinarith
  have hsq : (N : ℝ) ^ (2 / 3 : ℝ) = ((N : ℝ) ^ (1 / 3 : ℝ)) ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hNpos.le]
    norm_num
  rw [hsq] at hD
  calc Real.sqrt (caiD118Two N 0.95 B) ≤ Real.sqrt (((N : ℝ) ^ (1 / 3 : ℝ)) ^ 2) :=
        Real.sqrt_le_sqrt hD
    _ = (N : ℝ) ^ (1 / 3 : ℝ) := Real.sqrt_sq (rpow_pos_of_pos hNpos _).le

/-! ### Assembly -/

set_option maxHeartbeats 1000000 in
/-- Page 604 display 4.14, the exact statement of leaf118_sieve_two in Decomp118.lean, from
the four LEAF pieces above and the proved constant eq414_margin118Two. -/
theorem leaf118_sieve_two_split118Two :
    ∃ N0 : ℕ, ∀ N : ℕ, Even N → N0 ≤ N →
      (S2 N 0.95 : ℝ) ≤
        6.8086 * (C N * (N : ℝ) ^ (0.95 : ℝ) / Real.log N ^ 2) := by
  have hI : 8 / (2 * (0.95 : ℝ) - 1) *
      (∫ s in (2.29 : ℝ)..10, Real.log (2.29 - 3.29 / (s + 1)) / s) ≤ 6.8085 :=
    eq414_margin118Two
  obtain ⟨I, hIdef⟩ : ∃ I : ℝ, I = ∫ s in (2.29 : ℝ)..10, Real.log (2.29 - 3.29 / (s + 1)) / s :=
    ⟨_, rfl⟩
  rw [← hIdef] at hI
  have hI' : 80 / 9 * I ≤ 6.8085 := by norm_num at hI; linarith
  have hIle : I ≤ 0.77 := by linarith
  have hδ : (0 : ℝ) < 1 / 1000000 := by norm_num
  obtain ⟨K1, N1, h1⟩ := leaf118Two_switch
  obtain ⟨B, hB, K3, N3, h3⟩ := leaf118Two_remainder
  obtain ⟨N2, h2⟩ := leaf118Two_linear_sieve B hB (1 / 1000000) hδ
  obtain ⟨N4, h4⟩ := leaf118Two_huxley (1 / 1000000) hδ
  rw [← hIdef] at h4
  obtain ⟨K, hKdef⟩ : ∃ K : ℝ, K = max K1 0 + max K3 0 + 1 := ⟨_, rfl⟩
  have hm1 : 0 ≤ max K1 0 := le_max_right _ _
  have hm3 : 0 ≤ max K3 0 := le_max_right _ _
  have hK1 : K1 ≤ max K1 0 := le_max_left _ _
  have hK3 : K3 ≤ max K3 0 := le_max_left _ _
  have hK : 1 ≤ K := by linarith
  have hKpos : 0 < K := by linarith
  have hη : (0 : ℝ) < 1 / 100000 / K := by positivity
  obtain ⟨N5, h5⟩ := remainder_log_cube_small118Two (1 / 100000 / K) hη
  obtain ⟨N6, h6⟩ := log_five_small118Two (1 / 100000 / K) hη
  refine ⟨max (max (max N1 N2) (max N3 N4)) (max (max N5 N6) 3), fun N he hN => ?_⟩
  have hN1 : N1 ≤ N := by omega
  have hN2 : N2 ≤ N := by omega
  have hN3 : N3 ≤ N := by omega
  have hN4 : N4 ≤ N := by omega
  have hN5 : N5 ≤ N := by omega
  have hN6 : N6 ≤ N := by omega
  have hN7 : 3 ≤ N := by omega
  have hNr : (3 : ℝ) ≤ N := by exact_mod_cast hN7
  have hNpos : (0 : ℝ) < N := by linarith
  have hlog1 : 1 ≤ Real.log N := by
    have h3e : exp 1 ≤ (N : ℝ) := by
      have := Real.exp_one_lt_d9; linarith
    simpa using log_le_log (exp_pos 1) h3e
  have hlp : 0 < Real.log N := by linarith
  have hC0 : 0 < C N := lt_of_lt_of_le LeanLab.ChenExplicit.twinC_pos (twinC_le_C118Two N)
  have hP : 0 < (N : ℝ) ^ (0.95 : ℝ) := rpow_pos_of_pos hNpos _
  have hz := sqrt_level_le118Two N B hB hlog1
  have hS := h1 N he hN1 _ hz
  have hSL := h2 N he hN2
  have hX := h4 N hN4
  have hR := h3 N he hN3
  have hA := h5 N hN5
  have hB5 := h6 N hN6
  obtain ⟨s, hsdef⟩ : ∃ s : ℝ, s = C N * (N : ℝ) ^ (0.95 : ℝ) / Real.log N ^ 2 := ⟨_, rfl⟩
  have hs : 0 < s := by rw [hsdef]; positivity
  rw [← hsdef] at hA hB5 ⊢
  obtain ⟨A, hAdef⟩ : ∃ A : ℝ, A = (N : ℝ) ^ (10 / 11 : ℝ) * (1 + Real.log N) ^ 3 := ⟨_, rfl⟩
  rw [← hAdef] at hA
  obtain ⟨Bv, hBvdef⟩ : ∃ Bv : ℝ, Bv = (N : ℝ) ^ (0.95 : ℝ) / Real.log N ^ 5 := ⟨_, rfl⟩
  rw [← hBvdef] at hB5 hR
  obtain ⟨X, hXdef⟩ : ∃ X : ℝ, X = caiX118Two N 0.95 := ⟨_, rfl⟩
  rw [← hXdef] at hX hSL
  -- the main term, displays 4.10 and 4.13
  have hc : C N * X / Real.log N ≤ (1 / 1000000 + I) * s := by
    rw [div_le_iff₀ hlp]
    have := mul_le_mul_of_nonneg_left hX hC0.le
    calc C N * X ≤ C N * ((I + 1 / 1000000) * ((N : ℝ) ^ (0.95 : ℝ) / Real.log N)) := this
      _ = (1 / 1000000 + I) * s * Real.log N := by
          rw [hsdef]; field_simp; ring
  have h89 : (8 / (2 * 0.95 - 1) + 1 / 1000000 : ℝ) = 80 / 9 + 1 / 1000000 := by norm_num
  rw [h89] at hSL
  have hmain : (80 / 9 + 1 / 1000000 : ℝ) * (C N * X / Real.log N) ≤
      (80 / 9 + 1 / 1000000) * ((1 / 1000000 + I) * s) :=
    mul_le_mul_of_nonneg_left hc (by norm_num)
  have hcoef : (80 / 9 + 1 / 1000000 : ℝ) * ((1 / 1000000 + I) * s) ≤
      (6.8085 + 10 / 1000000) * s := by
    have e : (80 / 9 + 1 / 1000000 : ℝ) * ((1 / 1000000 + I) * s) =
        (80 / 9 * I + 1 / 1000000 * I + 1 / 1000000 * (80 / 9 + 1 / 1000000)) * s := by ring
    rw [e]
    apply mul_le_mul_of_nonneg_right _ hs.le
    linarith
  -- the error terms, displays 4.9, 4.11 and 4.12
  have hA0 : 0 ≤ A := by rw [hAdef]; positivity
  have hpow23 : (N : ℝ) ^ (2 / 3 : ℝ) ≤ A := by
    have h1' : (N : ℝ) ^ (2 / 3 : ℝ) ≤ (N : ℝ) ^ (10 / 11 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
    have h2' : 1 ≤ (1 + Real.log N) ^ 3 := one_le_pow₀ (by linarith)
    have h3' : 0 ≤ (N : ℝ) ^ (10 / 11 : ℝ) := (rpow_pos_of_pos hNpos _).le
    rw [hAdef]
    calc (N : ℝ) ^ (2 / 3 : ℝ) ≤ (N : ℝ) ^ (10 / 11 : ℝ) := h1'
      _ = (N : ℝ) ^ (10 / 11 : ℝ) * 1 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h2' h3'
  have hlog2 : (N : ℝ) ^ (10 / 11 : ℝ) * Real.log N ^ 2 ≤ A := by
    have : Real.log N ^ 2 ≤ (1 + Real.log N) ^ 3 := by nlinarith
    rw [hAdef]
    exact mul_le_mul_of_nonneg_left this (rpow_pos_of_pos hNpos _).le
  have hKA : K * A ≤ 1 / 100000 * s := by
    have := mul_le_mul_of_nonneg_left hA hKpos.le
    calc K * A ≤ K * (1 / 100000 / K * s) := this
      _ = 1 / 100000 * s := by field_simp
  have hKB : K * Bv ≤ 1 / 100000 * s := by
    have := mul_le_mul_of_nonneg_left hB5 hKpos.le
    calc K * Bv ≤ K * (1 / 100000 / K * s) := this
      _ = 1 / 100000 * s := by field_simp
  have hBv0 : 0 ≤ Bv := by rw [hBvdef]; positivity
  have hp0 : 0 ≤ (N : ℝ) ^ (2 / 3 : ℝ) := (rpow_pos_of_pos hNpos _).le
  have hE1 : K1 * (N : ℝ) ^ (2 / 3 : ℝ) ≤ 1 / 100000 * s := by
    have a1 : K1 * (N : ℝ) ^ (2 / 3 : ℝ) ≤ K * (N : ℝ) ^ (2 / 3 : ℝ) :=
      mul_le_mul_of_nonneg_right (by linarith) hp0
    have a2 : K * (N : ℝ) ^ (2 / 3 : ℝ) ≤ K * A := mul_le_mul_of_nonneg_left hpow23 hKpos.le
    linarith
  have hE3 : caiRem118Two N 0.95 (caiD118Two N 0.95 B) ≤ 2 / 100000 * s := by
    have hsum0 : 0 ≤ Bv + (N : ℝ) ^ (10 / 11 : ℝ) * Real.log N ^ 2 := by positivity
    have a1 : K3 * (Bv + (N : ℝ) ^ (10 / 11 : ℝ) * Real.log N ^ 2) ≤
        K * (Bv + (N : ℝ) ^ (10 / 11 : ℝ) * Real.log N ^ 2) :=
      mul_le_mul_of_nonneg_right (by linarith) hsum0
    have a2 : K * ((N : ℝ) ^ (10 / 11 : ℝ) * Real.log N ^ 2) ≤ K * A :=
      mul_le_mul_of_nonneg_left hlog2 hKpos.le
    rw [mul_add] at a1
    linarith
  -- combine
  calc (S2 N 0.95 : ℝ)
      ≤ (caiSiftL118Two N 0.95 (Real.sqrt (caiD118Two N 0.95 B)) : ℝ) +
          K1 * (N : ℝ) ^ (2 / 3 : ℝ) := hS
    _ ≤ (6.8085 + 10 / 1000000) * s + 2 / 100000 * s + 1 / 100000 * s := by linarith
    _ ≤ 6.8086 * s := by nlinarith

end LeanLab.Cai2002
