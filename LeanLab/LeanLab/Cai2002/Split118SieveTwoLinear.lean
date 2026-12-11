/-
P0044, Cai 2002, page 603, display 4.10: the split of leaf118Two_linear_sieve in
Split118SieveTwo.lean into cited pieces. Lemma 1 of page 598, Iwaniec's upper linear sieve, at
level D with z = D^{1/2}, so s = 2 and F(2) = e^γ, gives S(L, P, z) ≤ X V(z) (e^γ + o(1)) + R_D, where
V(z) is the product over primes p < z, (p, N) = 1, of 1 - 1/(p - 1), and R_D is at most the total
remainder caiRem118Two. The formula for V(z) in Lemma 1, with C(ω) = 2 C(N) for ω(p) = p/(p - 1),
gives V(z) = (2 e^{-γ} + o(1)) C(N)/log z, and log z = (2θ - 1)/4 · log N - (B/2) log log N.
These combine to 8/(2θ - 1) (1 + o(1)) C(N) X/log N, display 4.10.
AI wrote the Lean code, Claude, burst-20261209, session S3. Binary Goldbach is open.
-/
import Mathlib
import LeanLab.Cai2002.Split118SieveTwo
import LeanLab.Cai2002.Split118SieveTwoHuxley
import LeanLab.Cai2002.Split118SieveTwoMertens

open Finset Real

noncomputable section
namespace LeanLab.Cai2002

/-- LEAF: Cai 2002 page 598, Lemma 1, the upper bound, applied to L on page 603. Class HARD,
cited wall: Iwaniec's linear sieve with ω(d)/d = 1/φ(d) for squarefree d with (d, N) = 1, condition
A2 by Mertens, s = log D/log z = 2 and F(2) = e^γ; the O(log^{-1/3} D) error is absorbed in δ, and
R_D, the sum of |r_d| over d < D, d ∣ P(z), is at most caiRem118Two at level D. -/
theorem leaf118TwoL_lemma1 (B : ℝ) (hB : 0 < B) (δ : ℝ) (hδ : 0 < δ) :
    ∃ N0 : ℕ, ∀ N : ℕ, Even N → N0 ≤ N →
      (caiSiftL118Two N 0.95 (Real.sqrt (caiD118Two N 0.95 B)) : ℝ) ≤
        caiX118Two N 0.95 *
          (∏ p ∈ (range (N + 1)).filter (fun p : ℕ => p.Prime ∧
              (p : ℝ) < Real.sqrt (caiD118Two N 0.95 B) ∧ Nat.Coprime p N),
            (1 - 1 / ((p : ℝ) - 1))) * (Real.exp Real.eulerMascheroniConstant + δ) +
          caiRem118Two N 0.95 (caiD118Two N 0.95 B) := by
  sorry

/-- LEAF: Cai 2002 page 598, Lemma 1, the formula V(z) = C(ω) e^{-γ}/log z (1 + O(1/log z)) with
ω(p)/p = 1/(p - 1) on the primes p ∤ N, where C(ω) = 2 C(N), page 597; used at z = D^{1/2} on
page 603. Class HARD, cited wall: Mertens' product theorem. -/
theorem leaf118TwoL_mertens (B : ℝ) (hB : 0 < B) (δ : ℝ) (hδ : 0 < δ) :
    ∃ N0 : ℕ, ∀ N : ℕ, Even N → N0 ≤ N →
      (∏ p ∈ (range (N + 1)).filter (fun p : ℕ => p.Prime ∧
          (p : ℝ) < Real.sqrt (caiD118Two N 0.95 B) ∧ Nat.Coprime p N),
        (1 - 1 / ((p : ℝ) - 1))) ≤
        (2 * Real.exp (-Real.eulerMascheroniConstant) + δ) * C N /
          Real.log (Real.sqrt (caiD118Two N 0.95 B)) := by
  exact leaf118TwoL_mertens_split118TwoM B hB δ hδ

/-- Page 603: log z for z = D^{1/2}, D = N^{θ - 1/2}/log^B N, is (2θ - 1)/4 · log N - (B/2) log log N,
so for every η > 0 it is eventually at least (1 - η)(2θ - 1)/4 · log N. -/
theorem log_sqrt_level_ge_split118TwoL (B : ℝ) (hB : 0 < B) (η : ℝ) (hη : 0 < η) :
    ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N →
      (1 - η) * ((2 * 0.95 - 1) / 4 * Real.log N) ≤
        Real.log (Real.sqrt (caiD118Two N 0.95 B)) := by
  set c : ℝ := η * 0.45 / B with hc
  have hcpos : 0 < c := by positivity
  set K : ℝ := max 1 (4 / c ^ 2) with hK
  refine ⟨⌈Real.exp K⌉₊ + 1, fun N hN => ?_⟩
  have hNr : Real.exp K < (N : ℝ) := by
    have h1 := Nat.le_ceil (Real.exp K)
    have h2 : ((⌈Real.exp K⌉₊ + 1 : ℕ) : ℝ) ≤ N := by exact_mod_cast hN
    push_cast at h2
    linarith
  have hNpos : (0 : ℝ) < N := lt_trans (Real.exp_pos K) hNr
  set L := Real.log N with hLdef
  have hLK : K < L := by
    rw [hLdef, ← Real.log_exp K]
    exact Real.log_lt_log (Real.exp_pos K) hNr
  have hK1 : 1 ≤ K := le_max_left _ _
  have hK2 : 4 / c ^ 2 ≤ K := le_max_right _ _
  have hLpos : 0 < L := by linarith
  have hD : caiD118Two N 0.95 B = (N : ℝ) ^ ((0.95 : ℝ) - 1 / 2) / L ^ B := rfl
  have hpow1 : 0 < (N : ℝ) ^ ((0.95 : ℝ) - 1 / 2) := Real.rpow_pos_of_pos hNpos _
  have hpow2 : 0 < L ^ B := Real.rpow_pos_of_pos hLpos _
  have hDpos : 0 < caiD118Two N 0.95 B := by rw [hD]; positivity
  have hlogD : Real.log (caiD118Two N 0.95 B) = ((0.95 : ℝ) - 1 / 2) * L - B * Real.log L := by
    rw [hD, Real.log_div hpow1.ne' hpow2.ne', Real.log_rpow hNpos, Real.log_rpow hLpos]
  rw [Real.log_sqrt hDpos.le, hlogD]
  -- log L ≤ 2 sqrt L ≤ c L
  have hlogL : Real.log L ≤ L ^ (1 / 2 : ℝ) / (1 / 2) :=
    Real.log_le_rpow_div hLpos.le (by norm_num)
  have hsq : L ^ (1 / 2 : ℝ) = Real.sqrt L := (Real.sqrt_eq_rpow L).symm
  rw [hsq] at hlogL
  have hsL : 0 < Real.sqrt L := Real.sqrt_pos.mpr hLpos
  have hss : Real.sqrt L * Real.sqrt L = L := Real.mul_self_sqrt hLpos.le
  have hs2 : 2 / c ≤ Real.sqrt L := by
    rw [show 2 / c = Real.sqrt ((2 / c) ^ 2) from (Real.sqrt_sq (by positivity)).symm]
    apply Real.sqrt_le_sqrt
    have : (2 / c) ^ 2 = 4 / c ^ 2 := by ring
    linarith
  have hcL : Real.log L ≤ c * L := by
    have h1 : 2 * Real.sqrt L ≤ c * L := by
      have := mul_le_mul_of_nonneg_right hs2 hsL.le
      rw [hss] at this
      have h3 : 2 / c * Real.sqrt L * c = 2 * Real.sqrt L := by field_simp
      nlinarith
    linarith
  have hBl : B * Real.log L ≤ B * (c * L) := mul_le_mul_of_nonneg_left hcL hB.le
  have hBc : B * c = η * 0.45 := by rw [hc]; field_simp
  have : B * (c * L) = η * 0.45 * L := by rw [← hBc]; ring
  rw [this] at hBl
  nlinarith

/-- Li is nondecreasing on [2, ∞): the integrand 1/log t is positive there. -/
theorem li118_mono_split118TwoL (a b : ℝ) (ha : 2 ≤ a) (hab : a ≤ b) :
    li118 a ≤ li118 b := by
  let f : ℝ → ℝ := fun t => 1 / Real.log t
  have hc (u v : ℝ) (hu : 2 ≤ u) (huv : u ≤ v) :
      IntervalIntegrable f MeasureTheory.volume u v := by
    apply ContinuousOn.intervalIntegrable_of_Icc huv
    exact continuousOn_const.div
      (continuousOn_id.log (fun t ht => by change t ≠ 0; linarith [ht.1]))
      (fun t ht => ne_of_gt (Real.log_pos (by linarith [ht.1])))
  have hi := intervalIntegral.integral_add_adjacent_intervals (hc 2 a le_rfl ha) (hc a b ha hab)
  have hid : li118 b - li118 a = ∫ t in a..b, f t := by
    change (∫ t in (2 : ℝ)..b, f t) - (∫ t in (2 : ℝ)..a, f t) = _
    linarith
  have hnn : 0 ≤ ∫ t in a..b, f t := by
    apply intervalIntegral.integral_nonneg hab
    intro t ht
    have : 0 < Real.log t := Real.log_pos (by linarith [ht.1])
    exact (one_div_pos.mpr this).le
  linarith

/-- Page 602 to 603: X ≥ 0 for large N, since each e in E has e < N/2 ≤ N - N^θ and Li increases
beyond 1. -/
theorem caiX_nonneg_split118TwoL : ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N → 0 ≤ caiX118Two N 0.95 := by
  obtain ⟨N0, hN0⟩ := leaf118TwoH_endpoint
  refine ⟨N0, fun N hN => ?_⟩
  unfold caiX118Two
  apply Finset.sum_nonneg
  intro e he
  obtain ⟨hepos, h2⟩ := hN0 N hN e he
  have hle : ((N : ℝ) - (N : ℝ) ^ (0.95 : ℝ)) / e ≤ (N : ℝ) / e := by
    have : 0 ≤ (N : ℝ) ^ (0.95 : ℝ) := Real.rpow_nonneg (Nat.cast_nonneg N) _
    have he : (0 : ℝ) < e := by exact_mod_cast hepos
    exact div_le_div_of_nonneg_right (by linarith) he.le
  exact sub_nonneg.mpr (li118_mono_split118TwoL _ _ h2 hle)

/-- Page 603, display 4.10: the exact statement of leaf118Two_linear_sieve in Split118SieveTwo.lean,
from the two LEAF pieces and the two proved lemmas above. -/
theorem leaf118Two_linear_sieve_split118TwoL (B : ℝ) (hB : 0 < B) (δ : ℝ) (hδ : 0 < δ) :
    ∃ N0 : ℕ, ∀ N : ℕ, Even N → N0 ≤ N →
      (caiSiftL118Two N 0.95 (Real.sqrt (caiD118Two N 0.95 B)) : ℝ) ≤
        (8 / (2 * 0.95 - 1) + δ) * (C N * caiX118Two N 0.95 / Real.log N) +
          caiRem118Two N 0.95 (caiD118Two N 0.95 B) := by
  set a : ℝ := Real.exp Real.eulerMascheroniConstant with ha
  set b : ℝ := Real.exp (-Real.eulerMascheroniConstant) with hb
  have hapos : 0 < a := Real.exp_pos _
  have hbpos : 0 < b := Real.exp_pos _
  have hab : a * b = 1 := by rw [ha, hb, ← Real.exp_add]; simp
  set t : ℝ := min (1 / 4) (9 * δ / 640) with htdef
  have htpos : 0 < t := lt_min (by norm_num) (by positivity)
  have ht4 : t ≤ 1 / 4 := min_le_left _ _
  have htδ : t ≤ 9 * δ / 640 := min_le_right _ _
  obtain ⟨N1, h1⟩ := leaf118TwoL_lemma1 B hB (t * a) (by positivity)
  obtain ⟨N2, h2⟩ := leaf118TwoL_mertens B hB (t * (2 * b)) (by positivity)
  obtain ⟨N3, h3⟩ := log_sqrt_level_ge_split118TwoL B hB t htpos
  obtain ⟨N4, h4⟩ := caiX_nonneg_split118TwoL
  refine ⟨max (max N1 N2) (max (max N3 N4) 2), fun N hev hN => ?_⟩
  have hN1 : N1 ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hN
  have hN2 : N2 ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hN
  have hN3 : N3 ≤ N :=
    le_trans (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_right _ _)) hN
  have hN4 : N4 ≤ N :=
    le_trans (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_right _ _)) hN
  have hN5 : 2 ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hN
  have hS := h1 N hev hN1
  have hV := h2 N hev hN2
  have hz := h3 N hN3
  have hX := h4 N hN4
  set V := ∏ p ∈ (range (N + 1)).filter (fun p : ℕ => p.Prime ∧
              (p : ℝ) < Real.sqrt (caiD118Two N 0.95 B) ∧ Nat.Coprime p N),
            (1 - 1 / ((p : ℝ) - 1)) with hVdef
  set X := caiX118Two N 0.95
  set R := caiRem118Two N 0.95 (caiD118Two N 0.95 B)
  set lz := Real.log (Real.sqrt (caiD118Two N 0.95 B))
  set L := Real.log (N : ℝ) with hL
  have hLpos : 0 < L := Real.log_pos (by exact_mod_cast (show 1 < N by omega))
  have hC : 0 < C N := by
    unfold C
    exact mul_pos LeanLab.ChenExplicit.twinC_pos
      (lt_of_lt_of_le zero_lt_one (LeanLab.ChenExplicit.one_le_oddFactor N))
  have hm : 0 < (1 - t) * ((2 * 0.95 - 1) / 4 * L) := by
    have : 0 < 1 - t := by linarith
    positivity
  have hlz : 0 < lz := lt_of_lt_of_le hm hz
  have hQ : 0 ≤ C N * X := mul_nonneg hC.le hX
  -- step 1: substitute the Mertens bound
  have e1 : X * V * (a + t * a) ≤ X * ((2 * b + t * (2 * b)) * C N / lz) * (a + t * a) := by
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    exact mul_le_mul_of_nonneg_left hV hX
  have e2 : X * ((2 * b + t * (2 * b)) * C N / lz) * (a + t * a) =
      2 * (1 + t) ^ 2 * (C N * X) / lz := by
    have : X * ((2 * b + t * (2 * b)) * C N / lz) * (a + t * a) =
        2 * (1 + t) ^ 2 * (a * b) * (C N * X) / lz := by ring
    rw [this, hab, mul_one]
  have e3 : 2 * (1 + t) ^ 2 * (C N * X) / lz ≤
      2 * (1 + t) ^ 2 * (C N * X) / ((1 - t) * ((2 * 0.95 - 1) / 4 * L)) :=
    div_le_div_of_nonneg_left (by positivity) hm hz
  have e4 : 2 * (1 + t) ^ 2 * (C N * X) / ((1 - t) * ((2 * 0.95 - 1) / 4 * L)) ≤
      (8 / (2 * 0.95 - 1) + δ) * (C N * X / L) := by
    have h1t : 0 < 1 - t := by linarith
    rw [div_le_iff₀ hm]
    have hk : 2 * (1 + t) ^ 2 ≤ (8 / (2 * 0.95 - 1) + δ) * ((1 - t) * ((2 * 0.95 - 1) / 4)) := by
      norm_num
      nlinarith
    have : (8 / (2 * 0.95 - 1) + δ) * (C N * X / L) * ((1 - t) * ((2 * 0.95 - 1) / 4 * L)) =
        (8 / (2 * 0.95 - 1) + δ) * ((1 - t) * ((2 * 0.95 - 1) / 4)) * (C N * X) := by
      field_simp
    rw [this]
    exact mul_le_mul_of_nonneg_right hk hQ
  have hgoal : (8 / (2 * 0.95 - 1) + δ) * (C N * X / L) =
      (8 / (2 * 0.95 - 1) + δ) * (C N * caiX118Two N 0.95 / Real.log N) := by
    rw [mul_div_assoc]
  rw [← hgoal]
  have : X * V * (Real.exp Real.eulerMascheroniConstant + t * a) = X * V * (a + t * a) := rfl
  linarith

end LeanLab.Cai2002
