/-
P0044, Cai 2002, page 598, Lemma 1, condition A2, for the density ω(p)/p = 1/(p - 1) on the primes
p ∤ N of page 603: the proof of the LEAF leaf118TwoI_A2 in Split118SieveTwoIwaniec.lean.
For p ≥ 3, log((1 - 1/(p - 1))⁻¹) = log((p - 1)/(p - 2)) ≤ 1/(p - 2) ≤ 1/p + 6/p²; the sum of 1/p
over w ≤ p < z is at most log log z - log log w + 4/log w + 1/w by the explicit Mertens second
theorem mertens2_block of AlmostPrimes/Decomp1528b.lean, and the sum of 1/p² over p ≥ w is at most
2/w. So the product is at most (log z/log w) e^{17/log w} ≤ (log z/log w)(1 + K/log w).
AI wrote the Lean code, Claude, burst-20261210, session S5. Binary Goldbach is open.
-/
import Mathlib
import LeanLab.AlmostPrimes.Decomp1528b

open Finset Real

noncomputable section
namespace LeanLab.Cai2002

/-- Page 598, A2: one local factor, log((1 - 1/(p - 1))⁻¹) ≤ 1/p + 6/p² for p ≥ 3. -/
theorem log_local_le_split118TwoA2 (p : ℕ) (hp : 3 ≤ p) :
    Real.log ((1 - 1 / ((p : ℝ) - 1))⁻¹) ≤ 1 / (p : ℝ) + 6 * ((p : ℝ) ^ 2)⁻¹ := by
  have hp' : (3 : ℝ) ≤ p := by exact_mod_cast hp
  have hx : (1 - 1 / ((p : ℝ) - 1))⁻¹ = ((p : ℝ) - 1) / ((p : ℝ) - 2) := by
    have h1 : (p : ℝ) - 1 ≠ 0 := by linarith
    have h3 : 1 - 1 / ((p : ℝ) - 1) = ((p : ℝ) - 2) / ((p : ℝ) - 1) := by
      field_simp
      ring
    rw [h3, inv_div]
  rw [hx]
  have hpos : 0 < ((p : ℝ) - 1) / ((p : ℝ) - 2) := div_pos (by linarith) (by linarith)
  have hlog := Real.log_le_sub_one_of_pos hpos
  have hsub : ((p : ℝ) - 1) / ((p : ℝ) - 2) - 1 = 1 / ((p : ℝ) - 2) := by
    field_simp [show (p : ℝ) - 2 ≠ 0 by linarith]
    ring
  rw [hsub] at hlog
  have hb : 1 / ((p : ℝ) - 2) ≤ 1 / (p : ℝ) + 6 * ((p : ℝ) ^ 2)⁻¹ := by
    rw [div_le_iff₀ (by linarith)]
    have hp0 : (0 : ℝ) < p := by linarith
    have : (1 / (p : ℝ) + 6 * ((p : ℝ) ^ 2)⁻¹) * ((p : ℝ) - 2) =
        1 + 4 / (p : ℝ) - 12 / (p : ℝ) ^ 2 := by
      field_simp
      ring
    rw [this]
    have h4 : 12 / (p : ℝ) ^ 2 ≤ 4 / (p : ℝ) := by
      rw [div_le_div_iff₀ (by positivity) hp0]
      nlinarith
    linarith
  linarith

/-- e^u ≤ 1 + u e^U for 0 ≤ u ≤ U. -/
theorem exp_le_one_add_split118TwoA2 (u U : ℝ) (hu : 0 ≤ u) (huU : u ≤ U) :
    Real.exp u ≤ 1 + u * Real.exp U := by
  have h1 := Real.add_one_le_exp (-u)
  have hE : 0 < Real.exp u := Real.exp_pos u
  have h2 : (1 - u) * Real.exp u ≤ 1 := by
    have : Real.exp (-u) * Real.exp u = 1 := by rw [← Real.exp_add]; simp
    nlinarith
  have h3 : Real.exp u ≤ Real.exp U := Real.exp_le_exp.mpr huU
  nlinarith

/-- Cai 2002 page 598, Lemma 1, condition A2 for ω(p)/p = 1/(p - 1) on the primes p ∤ N, the
statement of leaf118TwoI_A2, with K = 17 e^{17/log 2}. -/
theorem leaf118TwoI_A2_split118TwoA2 :
    ∃ K : ℝ, 0 < K ∧ ∀ N : ℕ, Even N → ∀ z w : ℝ, 2 ≤ w → w < z →
      ∏ p ∈ ((range (N + 1)).filter (fun p : ℕ => p.Prime ∧ (p : ℝ) < z ∧
          Nat.Coprime p N)).filter (fun p : ℕ => w ≤ (p : ℝ)), (1 - 1 / ((p : ℝ) - 1))⁻¹ ≤
        Real.log z / Real.log w * (1 + K / Real.log w) := by
  set U : ℝ := 17 / Real.log 2 with hU
  refine ⟨17 * Real.exp U, by positivity, fun N hN z w hw hwz => ?_⟩
  set S := ((range (N + 1)).filter (fun p : ℕ => p.Prime ∧ (p : ℝ) < z ∧
          Nat.Coprime p N)).filter (fun p : ℕ => w ≤ (p : ℝ)) with hS
  have hmem : ∀ p ∈ S, p.Prime ∧ 3 ≤ p ∧ (p : ℝ) < z ∧ w ≤ (p : ℝ) ∧ p < N + 1 := by
    intro p hp
    simp only [hS, Finset.mem_filter, Finset.mem_range] at hp
    obtain ⟨⟨hpN, hpp, hpz, hcop⟩, hwp⟩ := hp
    have h2 : p ≠ 2 := by
      rintro rfl
      exact (Nat.Prime.coprime_iff_not_dvd hpp).mp hcop (even_iff_two_dvd.mp hN)
    exact ⟨hpp, by have := hpp.two_le; omega, hpz, hwp, hpN⟩
  have hlw : 0 < Real.log w := Real.log_pos (by linarith)
  have hlz : 0 < Real.log z := Real.log_pos (by linarith)
  have hl2 : Real.log 2 ≤ Real.log w := Real.log_le_log (by norm_num) hw
  have hwlog : Real.log w ≤ w := by
    have := Real.log_le_sub_one_of_pos (show 0 < w by linarith)
    linarith
  -- the product as exp of a sum of logs
  have hfpos : ∀ p ∈ S, 0 < (1 - 1 / ((p : ℝ) - 1))⁻¹ := by
    intro p hp
    have h3 : (3 : ℝ) ≤ p := by exact_mod_cast (hmem p hp).2.1
    apply inv_pos.mpr
    have : 1 / ((p : ℝ) - 1) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) (by linarith)
    linarith
  have hprod : ∏ p ∈ S, (1 - 1 / ((p : ℝ) - 1))⁻¹ =
      Real.exp (∑ p ∈ S, Real.log ((1 - 1 / ((p : ℝ) - 1))⁻¹)) := by
    rw [Real.exp_sum]
    apply Finset.prod_congr rfl
    intro p hp
    exact (Real.exp_log (hfpos p hp)).symm
  -- sum of logs ≤ sum of 1/p + 6 sum of 1/p²
  have hsum1 : ∑ p ∈ S, Real.log ((1 - 1 / ((p : ℝ) - 1))⁻¹) ≤
      ∑ p ∈ S, 1 / (p : ℝ) + 6 * ∑ p ∈ S, ((p : ℝ) ^ 2)⁻¹ := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum (fun p hp => log_local_le_split118TwoA2 p (hmem p hp).2.1)
  -- the reciprocal sum, by mertens2_block
  have hA : ∑ p ∈ S, 1 / (p : ℝ) ≤
      Real.log (Real.log z) - Real.log (Real.log w) + 4 / Real.log w + 1 / w := by
    rw [← Finset.sum_filter_add_sum_filter_not S (fun p => ⌊w⌋₊ < p)]
    have hin : ∑ p ∈ S.filter (fun p => ⌊w⌋₊ < p), 1 / (p : ℝ) ≤
        ∑ p ∈ (Ioc ⌊w⌋₊ ⌊z⌋₊).filter Nat.Prime, (1 : ℝ) / p := by
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro p hp
        obtain ⟨hpS, hpw⟩ := Finset.mem_filter.mp hp
        obtain ⟨hpp, _, hpz, _, _⟩ := hmem p hpS
        simp only [Finset.mem_filter, Finset.mem_Ioc]
        exact ⟨⟨hpw, Nat.le_floor hpz.le⟩, hpp⟩
      · intro p _ _
        positivity
    have hblock := LeanLab.AlmostPrimes.Decomp1528b.mertens2_block hw hwz.le
    have hblock' := (abs_le.mp hblock).2
    have hout : ∑ p ∈ S.filter (fun p => ¬ ⌊w⌋₊ < p), 1 / (p : ℝ) ≤ 1 / w := by
      have hsub : S.filter (fun p => ¬ ⌊w⌋₊ < p) ⊆ {⌊w⌋₊} := by
        intro p hp
        obtain ⟨hpS, hpw⟩ := Finset.mem_filter.mp hp
        have hwp := (hmem p hpS).2.2.2.1
        have h1 : ⌊w⌋₊ ≤ p := Nat.floor_le_of_le hwp
        simp only [Finset.mem_singleton]
        omega
      calc ∑ p ∈ S.filter (fun p => ¬ ⌊w⌋₊ < p), 1 / (p : ℝ)
          ≤ ∑ p ∈ S.filter (fun p => ¬ ⌊w⌋₊ < p), 1 / w := by
            apply Finset.sum_le_sum
            intro p hp
            have hwp := (hmem p (Finset.mem_filter.mp hp).1).2.2.2.1
            exact one_div_le_one_div_of_le (by linarith) hwp
        _ = (S.filter (fun p => ¬ ⌊w⌋₊ < p)).card * (1 / w) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ 1 * (1 / w) := by
            apply mul_le_mul_of_nonneg_right _ (by positivity)
            have := Finset.card_le_card hsub
            rw [Finset.card_singleton] at this
            exact_mod_cast this
        _ = 1 / w := one_mul _
    linarith
  -- the square sum, by sum_Ioo_inv_sq_le
  have hB : ∑ p ∈ S, ((p : ℝ) ^ 2)⁻¹ ≤ 2 / w := by
    have hc1 : 1 ≤ ⌈w⌉₊ := Nat.one_le_iff_ne_zero.mpr (by
      have := Nat.ceil_pos.mpr (show 0 < w by linarith); omega)
    have hsub : S ⊆ Ioo (⌈w⌉₊ - 1) (N + 1) := by
      intro p hp
      obtain ⟨_, _, _, hwp, hpN⟩ := hmem p hp
      have : ⌈w⌉₊ ≤ p := Nat.ceil_le.mpr hwp
      simp only [Finset.mem_Ioo]
      omega
    calc ∑ p ∈ S, ((p : ℝ) ^ 2)⁻¹ ≤ ∑ p ∈ Ioo (⌈w⌉₊ - 1) (N + 1), ((p : ℝ) ^ 2)⁻¹ :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
      _ ≤ 2 / (((⌈w⌉₊ - 1 : ℕ) : ℝ) + 1) := sum_Ioo_inv_sq_le _ _
      _ = 2 / (⌈w⌉₊ : ℝ) := by
          rw [Nat.cast_sub hc1]
          push_cast
          ring
      _ ≤ 2 / w := div_le_div_of_nonneg_left (by norm_num) (by linarith) (Nat.le_ceil w)
  -- combine: sum of logs ≤ log log z - log log w + 17/log w
  have hinvw : 1 / w ≤ 1 / Real.log w := one_div_le_one_div_of_le hlw hwlog
  have hlogsum : ∑ p ∈ S, Real.log ((1 - 1 / ((p : ℝ) - 1))⁻¹) ≤
      Real.log (Real.log z) - Real.log (Real.log w) + 17 / Real.log w := by
    have : 17 / Real.log w = 4 / Real.log w + 13 * (1 / Real.log w) := by ring
    have h2w : 2 / w = 2 * (1 / w) := by ring
    nlinarith
  set u := 17 / Real.log w with hu
  have hu0 : 0 ≤ u := by positivity
  have huU : u ≤ U := div_le_div_of_nonneg_left (by norm_num) (by positivity) hl2
  rw [hprod]
  calc Real.exp (∑ p ∈ S, Real.log ((1 - 1 / ((p : ℝ) - 1))⁻¹))
      ≤ Real.exp (Real.log (Real.log z) - Real.log (Real.log w) + u) :=
        Real.exp_le_exp.mpr hlogsum
    _ = Real.log z / Real.log w * Real.exp u := by
        rw [Real.exp_add, Real.exp_sub, Real.exp_log hlz, Real.exp_log hlw]
    _ ≤ Real.log z / Real.log w * (1 + u * Real.exp U) :=
        mul_le_mul_of_nonneg_left (exp_le_one_add_split118TwoA2 u U hu0 huU) (by positivity)
    _ = Real.log z / Real.log w * (1 + 17 * Real.exp U / Real.log w) := by
        rw [hu]
        ring

end LeanLab.Cai2002

#print axioms LeanLab.Cai2002.leaf118TwoI_A2_split118TwoA2
