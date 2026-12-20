/-
Split of the HARD LEAF `leaf_split118_wu_R1_large_h`, Split118WuR1.lean: the moduli q with
h q at least x^theta / log^(A+3) x, where the interval (z/l, (z + h)/l] is long enough for a
short-interval prime number theorem to give a logarithmic power saving, and the loss from
removing the integers not coprime to q is controlled by the number of prime factors of q.

* LEAF `leaf_split118_wu_R1_large_h_pointwise`: the pointwise error bound for wuE0 at a single
  modulus q and index l in the large-h range, with main term (h/l) / log^(A+2) x and error
  log^2 x. This isolates the analytic short-interval input and the coprimality loss.
* LEAF `leaf_split118_wu_R1_large_h_totient_sum`: the elementary reciprocal-totient sum bound,
  the sum of 1/phi(d) over d at most M is at most 3 (1 + log M).
* `leaf_split118_wu_R1_large_h_split`: the exact statement of the target, proved from the two
  LEAFs by summing the pointwise bound over l with the harmonic estimate and over q with the
  reciprocal-totient estimate, then absorbing the logarithmic powers and the floor error.

No new definition. AI wrote the Lean code. Binary Goldbach is OPEN.
-/
import LeanLab.Cai2002.Split118WuR1Small
import LeanLab.Cai2002.Split118WuR1Point

open Filter Finset Real
noncomputable section
namespace LeanLab.Cai2002

/-- LEAF: pointwise short-interval bound for the principal-character error at one modulus and
one index. For parameters with 0 < ε, 3/5 + ε ≤ θ ≤ 1 and 0 < A, there are K > 0 and x0 such
that for x ≥ x0, every z with x/2 < z ≤ x, every h with
x^θ / log^(A+3) x ≤ h ≤ x^θ, every modulus q with 1 ≤ q ≤ x and every index l with
1 ≤ l ≤ x^((5θ - 3)/2 - ε), the absolute value of wuE0 z h q l is at most
K (h/l) / log^(A+2) x + K (log x)^2. -/
theorem leaf_split118_wu_R1_large_h_pointwise :
    ∀ θ ε A : ℝ, 0 < ε → 3 / 5 + ε ≤ θ → θ ≤ 1 → 0 < A →
      ∃ K : ℝ, 0 < K ∧ ∃ x0 : ℝ, ∀ x : ℝ, x0 ≤ x →
      ∀ (z h : ℝ) (q l : ℕ), x / 2 < z → z ≤ x →
        x ^ θ / Real.log x ^ (A + 3) ≤ h → h ≤ x ^ θ → 1 ≤ q → (q : ℝ) ≤ x → 1 ≤ l →
        (l : ℝ) ≤ x ^ ((5 * θ - 3) / 2 - ε) →
        |wuE0 z h q l| ≤ K * (h / l) / Real.log x ^ (A + 2) + K * Real.log x ^ 2 :=
  wuE0_large_pointwise_of_full

/-- LEAF: elementary reciprocal-totient sum estimate. For every integer M at least 1, the sum
of 1/phi(d) over d in {1, ..., M} is at most 3 (1 + log M). -/
theorem leaf_split118_wu_R1_large_h_totient_sum (M : ℕ) (hM : 1 ≤ M) :
    ∑ d ∈ Icc 1 M, 1 / (d.totient : ℝ) ≤ 3 * (1 + Real.log M) := by
  exact wuR1_sum_inv_totient_le M hM

/-- Assembly of the target statement from the two LEAFs: apply the pointwise bound at every q
in the filtered range and every l ≤ L, sum over l using |g l| ≤ 1 and the harmonic estimate,
sum over q with the reciprocal-totient estimate, and absorb the extra logarithmic powers and
the floor error using the eventual dominance of x^ε over log^(A+3) x. -/
theorem leaf_split118_wu_R1_large_h_split :
    ∀ θ ε A B : ℝ, 0 < ε → 3 / 5 + ε ≤ θ → θ ≤ 1 → 0 < A → 0 < B →
      ∃ K : ℝ, 0 < K ∧ ∃ x0 : ℝ, ∀ x : ℝ, x0 ≤ x →
      ∀ g : ℕ → ℝ, (∀ n, |g n| ≤ 1) →
      ∀ (h z : ℕ → ℝ), (∀ q, 0 ≤ h q ∧ h q ≤ x ^ θ) → (∀ q, x / 2 < z q ∧ z q ≤ x) →
        ∑ q ∈ (Icc 1 ⌊x ^ (θ - 1 / 2) / log x ^ B⌋₊).filter
            (fun q => x ^ θ / log x ^ (A + 3) ≤ h q), 1 / (q.totient : ℝ) *
          |∑ l ∈ (Icc 1 ⌊x ^ ((5 * θ - 3) / 2 - ε)⌋₊).filter (fun l => l.Coprime q),
            g l * wuE0 (z q) (h q) q l| ≤ K * x ^ θ / log x ^ A := by
  intro θ ε A B hε hθ hθ1 hA hB
  obtain ⟨K1, hK1, x1, P⟩ := leaf_split118_wu_R1_large_h_pointwise θ ε A hε hθ hθ1 hA
  refine ⟨12 * K1 + 1, by positivity, ?_⟩
  have hlo := (isLittleO_log_rpow_rpow_atTop (A + 3) hε).bound
    (show (0 : ℝ) < 1 / (6 * K1) by positivity)
  obtain ⟨x0, hx0⟩ := eventually_atTop.1
    ((hlo.and (eventually_ge_atTop (3 : ℝ))).and (eventually_ge_atTop x1))
  refine ⟨x0, fun x hx g hg h z hh hz => ?_⟩
  obtain ⟨⟨hbig, hx3⟩, hxx1⟩ := hx0 x hx
  have hx0' : (0 : ℝ) < x := by linarith
  have hx1 : (1 : ℝ) ≤ x := by linarith
  set lx := Real.log x with hlxdef
  have hlx : 1 ≤ lx := by
    rw [hlxdef, Real.le_log_iff_exp_le hx0']
    linarith [Real.exp_one_lt_d9]
  have hlx0 : 0 < lx := by linarith
  have hxe : 0 < x ^ ε := Real.rpow_pos_of_pos hx0' ε
  have hbig' : 6 * K1 * lx ^ (A + 3) ≤ x ^ ε := by
    rw [Real.norm_of_nonneg (Real.rpow_nonneg hlx0.le _),
      Real.norm_of_nonneg hxe.le] at hbig
    have := mul_le_mul_of_nonneg_left hbig (show (0 : ℝ) ≤ 6 * K1 by positivity)
    rwa [← mul_assoc, mul_one_div_cancel (by positivity), one_mul] at this
  set Q := ⌊x ^ (θ - 1 / 2) / lx ^ B⌋₊ with hQ
  set L := ⌊x ^ ((5 * θ - 3) / 2 - ε)⌋₊ with hL
  have hLx : (L : ℝ) ≤ x := by
    calc (L : ℝ) ≤ x ^ ((5 * θ - 3) / 2 - ε) := Nat.floor_le (by positivity)
      _ ≤ x ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
      _ = x := Real.rpow_one x
  have hlogL : 1 + Real.log L ≤ 2 * lx := by
    rcases Nat.eq_zero_or_pos L with h0 | h0
    · rw [h0]; simp; linarith
    · have := Real.log_le_log (by exact_mod_cast h0) hLx
      linarith
  have hlogL0 : 0 ≤ 1 + Real.log L := by
    rcases Nat.eq_zero_or_pos L with h0 | h0
    · rw [h0]; simp
    · have : (1 : ℝ) ≤ L := by exact_mod_cast h0
      linarith [Real.log_nonneg this]
  have hQx : (Q : ℝ) ≤ x := by
    calc (Q : ℝ) ≤ x ^ (θ - 1 / 2) / lx ^ B := Nat.floor_le (by positivity)
      _ ≤ x ^ (θ - 1 / 2) := div_le_self (by positivity) (Real.one_le_rpow hlx hB.le)
      _ ≤ x ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
      _ = x := Real.rpow_one x
  have hM1 : 1 ≤ max Q 1 := le_max_right _ _
  have hlogM : 1 + Real.log (max Q 1 : ℕ) ≤ 2 * lx := by
    have hMx : ((max Q 1 : ℕ) : ℝ) ≤ x := by
      rcases le_total Q 1 with hq | hq
      · rw [max_eq_right hq]; simpa using hx1
      · rw [max_eq_left hq]; exact hQx
    have := Real.log_le_log (by exact_mod_cast hM1) hMx
    linarith
  have htot : ∑ q ∈ Icc 1 Q, 1 / (q.totient : ℝ) ≤ 6 * lx := by
    calc ∑ q ∈ Icc 1 Q, 1 / (q.totient : ℝ) ≤ ∑ q ∈ Icc 1 (max Q 1), 1 / (q.totient : ℝ) :=
          sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc le_rfl (le_max_left _ _))
            (fun _ _ _ => by positivity)
      _ ≤ 3 * (1 + Real.log (max Q 1 : ℕ)) := leaf_split118_wu_R1_large_h_totient_sum _ hM1
      _ ≤ 6 * lx := by linarith
  have hlA2 : 0 < lx ^ (A + 2) := Real.rpow_pos_of_pos hlx0 _
  set T := K1 * x ^ θ * (2 * lx) / lx ^ (A + 2) + K1 * lx ^ 2 * L with hT
  have hT0 : 0 ≤ T := by positivity
  have hper : ∀ q ∈ (Icc 1 Q).filter (fun q => x ^ θ / Real.log x ^ (A + 3) ≤ h q),
      1 / (q.totient : ℝ) *
        |∑ l ∈ (Icc 1 L).filter (fun l => l.Coprime q), g l * wuE0 (z q) (h q) q l| ≤
      1 / (q.totient : ℝ) * T := by
    intro q hq
    obtain ⟨hqI, hhq⟩ := mem_filter.mp hq
    obtain ⟨hq1, hqQ⟩ := mem_Icc.mp hqI
    have hqx : (q : ℝ) ≤ x := le_trans (by exact_mod_cast hqQ) hQx
    obtain ⟨hh0, hhθ⟩ := hh q
    obtain ⟨hz1, hz2⟩ := hz q
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have hE : ∀ l ∈ Icc 1 L, |wuE0 (z q) (h q) q l| ≤
        K1 * h q / lx ^ (A + 2) * (1 / (l : ℝ)) + K1 * lx ^ 2 := by
      intro l hl
      obtain ⟨hl1, hlL⟩ := mem_Icc.mp hl
      have hlx' : (l : ℝ) ≤ x ^ ((5 * θ - 3) / 2 - ε) :=
        le_trans (by exact_mod_cast hlL) (Nat.floor_le (by positivity))
      have := P x hxx1 (z q) (h q) q l hz1 hz2 hhq hhθ hq1 hqx hl1 hlx'
      have e : K1 * (h q / l) / Real.log x ^ (A + 2) =
          K1 * h q / lx ^ (A + 2) * (1 / (l : ℝ)) := by rw [hlxdef]; ring
      linarith
    have hharm : ∑ l ∈ Icc 1 L, 1 / (l : ℝ) ≤ 1 + Real.log L := by
      simpa only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast,
        one_div] using harmonic_le_one_add_log L
    calc |∑ l ∈ (Icc 1 L).filter (fun l => l.Coprime q), g l * wuE0 (z q) (h q) q l|
        ≤ ∑ l ∈ (Icc 1 L).filter (fun l => l.Coprime q), |g l * wuE0 (z q) (h q) q l| :=
          abs_sum_le_sum_abs _ _
      _ ≤ ∑ l ∈ (Icc 1 L).filter (fun l => l.Coprime q), |wuE0 (z q) (h q) q l| := by
          refine sum_le_sum (fun l _ => ?_)
          rw [abs_mul]
          exact mul_le_of_le_one_left (abs_nonneg _) (hg l)
      _ ≤ ∑ l ∈ Icc 1 L, |wuE0 (z q) (h q) q l| :=
          sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => abs_nonneg _)
      _ ≤ ∑ l ∈ Icc 1 L, (K1 * h q / lx ^ (A + 2) * (1 / (l : ℝ)) + K1 * lx ^ 2) :=
          sum_le_sum hE
      _ = K1 * h q / lx ^ (A + 2) * ∑ l ∈ Icc 1 L, 1 / (l : ℝ) + K1 * lx ^ 2 * L := by
          rw [sum_add_distrib, ← mul_sum, sum_const, Nat.card_Icc, nsmul_eq_mul]
          simp only [add_tsub_cancel_right]
          ring
      _ ≤ K1 * x ^ θ / lx ^ (A + 2) * (2 * lx) + K1 * lx ^ 2 * L := by
          gcongr
          · exact hharm.trans hlogL
      _ = T := by rw [hT]; ring
  have hsum : ∑ q ∈ (Icc 1 Q).filter (fun q => x ^ θ / Real.log x ^ (A + 3) ≤ h q),
      1 / (q.totient : ℝ) *
        |∑ l ∈ (Icc 1 L).filter (fun l => l.Coprime q), g l * wuE0 (z q) (h q) q l| ≤
      6 * lx * T := by
    calc _ ≤ ∑ q ∈ (Icc 1 Q).filter (fun q => x ^ θ / Real.log x ^ (A + 3) ≤ h q),
          1 / (q.totient : ℝ) * T := sum_le_sum hper
      _ ≤ ∑ q ∈ Icc 1 Q, 1 / (q.totient : ℝ) * T :=
          sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => by positivity)
      _ = (∑ q ∈ Icc 1 Q, 1 / (q.totient : ℝ)) * T := by rw [sum_mul]
      _ ≤ 6 * lx * T := mul_le_mul_of_nonneg_right htot hT0
  refine hsum.trans ?_
  have hrp2 : lx ^ (A + 2) = lx ^ A * lx ^ 2 := by
    rw [Real.rpow_add hlx0, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have hrp3 : lx ^ (A + 3) = lx ^ A * lx ^ 3 := by
    rw [Real.rpow_add hlx0, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have hlA : 0 < lx ^ A := Real.rpow_pos_of_pos hlx0 A
  have hLx' : (L : ℝ) ≤ x ^ θ / x ^ ε := by
    rw [← Real.rpow_sub hx0']
    calc (L : ℝ) ≤ x ^ ((5 * θ - 3) / 2 - ε) := Nat.floor_le (by positivity)
      _ ≤ x ^ (θ - ε) := Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
  have hfirst : 6 * lx * (K1 * x ^ θ * (2 * lx) / lx ^ (A + 2)) = 12 * K1 * (x ^ θ / lx ^ A) := by
    rw [hrp2]; field_simp; ring
  have hsecond : 6 * lx * (K1 * lx ^ 2 * L) ≤ x ^ θ / lx ^ A := by
    calc 6 * lx * (K1 * lx ^ 2 * L) ≤ 6 * K1 * lx ^ 3 * (x ^ θ / x ^ ε) := by
          have : 6 * lx * (K1 * lx ^ 2 * L) = 6 * K1 * lx ^ 3 * L := by ring
          rw [this]; exact mul_le_mul_of_nonneg_left hLx' (by positivity)
      _ = x ^ θ * (6 * K1 * lx ^ 3) / x ^ ε := by ring
      _ ≤ x ^ θ * (6 * K1 * lx ^ 3) / (6 * K1 * lx ^ (A + 3)) := by
          apply div_le_div_of_nonneg_left (by positivity) (by positivity) hbig'
      _ = x ^ θ / lx ^ A := by rw [hrp3]; field_simp
  calc 6 * lx * T = 6 * lx * (K1 * x ^ θ * (2 * lx) / lx ^ (A + 2)) +
        6 * lx * (K1 * lx ^ 2 * L) := by rw [hT]; ring
    _ ≤ 12 * K1 * (x ^ θ / lx ^ A) + x ^ θ / lx ^ A := by rw [hfirst]; linarith
    _ = (12 * K1 + 1) * x ^ θ / lx ^ A := by ring

end LeanLab.Cai2002
