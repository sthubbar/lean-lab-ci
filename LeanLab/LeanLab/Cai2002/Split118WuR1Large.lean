/-
Split of the HARD LEAF `leaf_split118_wu_R1_large_h`, Split118WuR1.lean:
J. Wu, Theoremes generalises de Bombieri-Vinogradov dans les petits intervalles,
Quart. J. Math. Oxford 44 (1993), 109 to 128, display 3.3, page 117, the moduli q at which
h q is at least y / log^(A+3) x, y = x^theta. ROUTE BURST burst-20261210, session S3, KEEP GOING
on target Cai2002, part p2 of claude/Cai2002-S3-b1210.

Wu derives 3.3 from "le theoreme des nombres premiers" for E(z, h, l; chi_0). The split isolates
the one analytic input, the prime number theorem in short intervals, as a pure citation:

* LEAF `leaf_wu_huxley_psi_short`, class HARD, CITED: psi(X + H) - psi(X) = H + O(H log^(-C) X)
  for X^(7/12 + eta) <= H <= X, Huxley 1972, Invent. Math. 15, with the logarithmic saving of
  the zero density method and the Vinogradov zero free region; the input cited for Cai 2002
  display 4.13.
* LEAF `leaf_wuE0_noncoprime_le`, class EASY: the n with (n, q) > 1 and Lambda(n) nonzero are
  powers p^k of the omega(q) primes p | q; the k with p^k <= N contribute at most log N for
  each p, so their total is at most omega(q) log (z + h).
* LEAF `leaf_wuE0_psi_identity`, class EASY: the von Mangoldt sum over z < l n <= z + h is
  psi((z + h)/l) - psi(z/l).
* LEAF `leaf_wuE0_large_pointwise`, class MEDIUM: for h at least y / log^(A+3) x and l at most
  L, |E(z, h, l; chi_0)| is at most K (h/l) / log^(A+2) x + K log^2 x, from the two LEAFs above
  applied on the two halves of (z/l, (z + h)/l], and omega(q) at most 2 log x for q at most x.
* PROVED `wuR1_large_h_of_pointwise`: the exact statement of `leaf_split118_wu_R1_large_h` from
  `leaf_wuE0_large_pointwise`, by the sums over l and q of Split118WuR1Small.lean.
* PROVED `wuR1_principal_proved_of_large`: the exact statement of
  `leaf_split118_wu_R1_principal` from `wuR1_small_h_proved` and the large h part.

No new definition. AI wrote the Lean code. Binary Goldbach is OPEN.
-/
import LeanLab.Cai2002.Split118WuR1Small

open Filter Finset Real
noncomputable section
namespace LeanLab.Cai2002

/-- LEAF: the prime number theorem in short intervals with a logarithmic power saving,
Huxley 1972, Invent. Math. 15, 164 to 170, the input of Wu 1993 display 3.3, page 117, and of
Cai 2002 display 4.13: for every eta > 0 and C > 0 there are K and X0 with
|psi(X + H) - psi(X) - H| at most K H / log^C X for X >= X0 and X^(7/12 + eta) <= H <= X.
Class HARD, a CITED wall. -/
theorem leaf_wu_huxley_psi_short :
    ∀ η C : ℝ, 0 < η → 0 < C → ∃ K : ℝ, 0 < K ∧ ∃ X0 : ℝ, ∀ X : ℝ, X0 ≤ X →
      ∀ H : ℝ, X ^ (7 / 12 + η) ≤ H → H ≤ X →
        |Chebyshev.psi (X + H) - Chebyshev.psi X - H| ≤ K * H / Real.log X ^ C := by
  sorry

/-- LEAF: Wu 1993 page 117, the passage from psi to E(z, h, l; chi_0), which keeps only the n
coprime to q. The n in z < l n <= z + h with (n, q) > 1 and Lambda(n) nonzero are p^k with p | q;
for each such p the k with p^k <= z + h number at most log (z + h) / log p, each with weight
log p, so the total is at most omega(q) log (z + h). Class EASY. -/
theorem leaf_wuE0_noncoprime_le (z h : ℝ) (q l : ℕ) (hz : 1 ≤ z) (hh : 0 ≤ h) (hq : 1 ≤ q)
    (hl : 1 ≤ l) :
    ∑ n ∈ (range (⌊z + h⌋₊ + 1)).filter (fun n =>
        z < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ z + h ∧ ¬ n.Coprime q),
      (ArithmeticFunction.vonMangoldt n : ℝ) ≤ q.primeFactors.card * Real.log (z + h) := by
  sorry

/-- LEAF: Wu 1993 page 116, relation 3.1 read for the principal character: the n with
z < l n <= z + h are the n with z/l < n <= (z + h)/l, so the von Mangoldt sum over them is
psi((z + h)/l) - psi(z/l). Class EASY. -/
theorem leaf_wuE0_psi_identity (z h : ℝ) (l : ℕ) (hz : 0 ≤ z) (hh : 0 ≤ h) (hl : 1 ≤ l) :
    ∑ n ∈ (range (⌊z + h⌋₊ + 1)).filter (fun n =>
        z < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ z + h),
      (ArithmeticFunction.vonMangoldt n : ℝ) =
      Chebyshev.psi ((z + h) / l) - Chebyshev.psi (z / l) := by
  sorry

/-- LEAF: Wu 1993 display 3.3, page 117, the pointwise bound for E(z, h, l; chi_0) at the moduli
with h at least y / log^(A+3) x, y = x^theta. Split (z/l, (z + h)/l] into two halves of length
h/(2l); h <= x^theta <= x < 2 z gives h/(2l) <= z/l, and at l <= L = x^((5 theta - 3)/2 - epsilon)
the length h/(2l) is at least the 7/12 + eta power of the right end for eta = epsilon / 30, the
exponent gap being (1 - theta)/24 + 5 epsilon / 12 - eta at l = L. Then
`leaf_wu_huxley_psi_short` with C = A + 2 on each half, log (z/l) >= epsilon log x / 2, and
`leaf_wuE0_noncoprime_le` with omega(q) <= log q / log 2 <= 2 log x. Class MEDIUM. -/
theorem leaf_wuE0_large_pointwise :
    ∀ θ ε A : ℝ, 0 < ε → 3 / 5 + ε ≤ θ → θ ≤ 1 → 0 < A →
      ∃ K : ℝ, 0 < K ∧ ∃ x0 : ℝ, ∀ x : ℝ, x0 ≤ x →
      ∀ (z h : ℝ) (q l : ℕ), x / 2 < z → z ≤ x →
        x ^ θ / Real.log x ^ (A + 3) ≤ h → h ≤ x ^ θ → 1 ≤ q → (q : ℝ) ≤ x → 1 ≤ l →
        (l : ℝ) ≤ x ^ ((5 * θ - 3) / 2 - ε) →
        |wuE0 z h q l| ≤ K * (h / l) / Real.log x ^ (A + 2) + K * Real.log x ^ 2 := by
  sorry

/-- The exact statement of `leaf_split118_wu_R1_large_h`, Wu 1993 display 3.3 at the moduli q
with h q at least y / log^(A+3) x, from `leaf_wuE0_large_pointwise`: the sum over l at most L
of the pointwise bound is at most K h (1 + log L) / log^(A+2) x + K L log^2 x, and the sum of
1/phi(q) over q at most x is at most 6 log x. -/
theorem wuR1_large_h_of_pointwise : type_of% leaf_split118_wu_R1_large_h := by
  intro θ ε A B hε hθ hθ1 hA hB
  obtain ⟨K1, hK1, x1, P⟩ := leaf_wuE0_large_pointwise θ ε A hε hθ hθ1 hA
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
      _ ≤ 3 * (1 + Real.log (max Q 1 : ℕ)) := wuR1_sum_inv_totient_le _ hM1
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

/-- The exact statement of `leaf_split118_wu_R1_principal`, Wu 1993 display 3.3, from the
PROVED small h part `wuR1_small_h_proved` and the large h part of this file. CONDITIONAL ON
the LEAFs of this file. -/
theorem wuR1_principal_proved_of_large : type_of% leaf_split118_wu_R1_principal := by
  intro θ ε A B hε hθ hθ1 hA hB
  obtain ⟨K1, hK1, x1, H1⟩ := wuR1_small_h_proved θ ε A B hε hθ hθ1 hA hB
  obtain ⟨K2, hK2, x2, H2⟩ := wuR1_large_h_of_pointwise θ ε A B hε hθ hθ1 hA hB
  refine ⟨K1 + K2, by positivity, max x1 x2, fun x hx g hg h z hh hz => ?_⟩
  have e1 := H1 x ((le_max_left _ _).trans hx) g hg h z hh hz
  have e2 := H2 x ((le_max_right _ _).trans hx) g hg h z hh hz
  rw [← Finset.sum_filter_add_sum_filter_not
    (Icc 1 ⌊x ^ (θ - 1 / 2) / log x ^ B⌋₊) (fun q => h q < x ^ θ / log x ^ (A + 3))]
  have hfil : (Icc 1 ⌊x ^ (θ - 1 / 2) / log x ^ B⌋₊).filter
      (fun q => ¬ h q < x ^ θ / log x ^ (A + 3)) =
      (Icc 1 ⌊x ^ (θ - 1 / 2) / log x ^ B⌋₊).filter
      (fun q => x ^ θ / log x ^ (A + 3) ≤ h q) :=
    Finset.filter_congr (fun q _ => not_lt)
  rw [hfil]
  calc _ ≤ K1 * x ^ θ / log x ^ A + K2 * x ^ θ / log x ^ A := add_le_add e1 e2
    _ = (K1 + K2) * x ^ θ / log x ^ A := by ring

#print axioms wuR1_large_h_of_pointwise
#print axioms wuR1_principal_proved_of_large

end LeanLab.Cai2002
