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

ROUTE BURST burst-20261211, session S4, branch claude/Cai2002-S4-b1211: the two EASY LEAFs
`leaf_wuE0_noncoprime_le` and `leaf_wuE0_psi_identity` are PROVED below, statements unchanged,
from Mathlib alone. The HARD Huxley wall `leaf_wu_huxley_psi_short` and the MEDIUM
`leaf_wuE0_large_pointwise` stay open.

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
  set S := (range (⌊z + h⌋₊ + 1)).filter (fun n =>
        z < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ z + h ∧ ¬ n.Coprime q) with hS
  have hzh : 1 ≤ z + h := by linarith
  have hlogzh : 0 ≤ Real.log (z + h) := Real.log_nonneg hzh
  -- the prime powers of a prime p | q up to z + h
  set K : ℕ → ℕ := fun p => ⌊Real.log (z + h) / Real.log p⌋₊ with hK
  set I : ℕ → Finset ℕ := fun p => (Icc 1 (K p)).image (fun k => p ^ k) with hI
  have hmem : ∀ n ∈ S, ArithmeticFunction.vonMangoldt n ≠ 0 → ∃ p ∈ q.primeFactors, n ∈ I p := by
    intro n hn hΛ
    obtain ⟨hnr, h1, h2, hnc⟩ := mem_filter.mp hn
    obtain ⟨p, hp, hpn, hpq⟩ := Nat.Prime.not_coprime_iff_dvd.mp hnc
    have hpp : IsPrimePow n := ArithmeticFunction.vonMangoldt_ne_zero_iff.mp hΛ
    obtain ⟨r, k, hr, hk, hrk⟩ := (isPrimePow_nat_iff n).mp hpp
    have hpr : p = r := by
      rw [← hrk] at hpn
      exact (Nat.prime_dvd_prime_iff_eq hp hr).mp (hp.dvd_of_dvd_pow hpn)
    subst hpr
    refine ⟨p, Nat.mem_primeFactors.mpr ⟨hp, hpq, by omega⟩, ?_⟩
    have hlogp : 0 < Real.log p := Real.log_pos (by exact_mod_cast hp.one_lt)
    have hnl : (n : ℝ) ≤ z + h := by
      have : (n : ℝ) ≤ ((l * n : ℕ) : ℝ) := by
        exact_mod_cast Nat.le_mul_of_pos_left n (by omega)
      linarith
    have hpow : ((p : ℝ)) ^ k ≤ z + h := by
      have := hnl
      rw [← hrk] at this
      exact_mod_cast this
    have hklog : (k : ℝ) * Real.log p ≤ Real.log (z + h) := by
      rw [← Real.log_pow]
      exact Real.log_le_log (pow_pos (by exact_mod_cast hp.pos) k) hpow
    have hkK : k ≤ K p := by
      apply Nat.le_floor
      rw [le_div_iff₀ hlogp]
      exact hklog
    exact mem_image.mpr ⟨k, mem_Icc.mpr ⟨hk, hkK⟩, hrk⟩
  have hnn : ∀ n, 0 ≤ (ArithmeticFunction.vonMangoldt n : ℝ) := fun n =>
    ArithmeticFunction.vonMangoldt_nonneg
  have hper : ∀ p ∈ q.primeFactors, ∑ n ∈ I p, (ArithmeticFunction.vonMangoldt n : ℝ) ≤
      Real.log (z + h) := by
    intro p hp
    have hpp : p.Prime := (Nat.mem_primeFactors.mp hp).1
    have hlogp : 0 < Real.log p := Real.log_pos (by exact_mod_cast hpp.one_lt)
    rw [hI]
    simp only
    rw [sum_image (fun a _ b _ hab => Nat.pow_right_injective hpp.two_le hab)]
    have : ∀ k ∈ Icc 1 (K p), (ArithmeticFunction.vonMangoldt (p ^ k) : ℝ) = Real.log p := by
      intro k hk
      rw [ArithmeticFunction.vonMangoldt_apply_pow (by have := (mem_Icc.mp hk).1; omega),
        ArithmeticFunction.vonMangoldt_apply_prime hpp]
    rw [sum_congr rfl this, sum_const, Nat.card_Icc, nsmul_eq_mul]
    simp only [add_tsub_cancel_right]
    have hKle : (K p : ℝ) ≤ Real.log (z + h) / Real.log p :=
      Nat.floor_le (div_nonneg hlogzh hlogp.le)
    rwa [le_div_iff₀ hlogp] at hKle
  calc ∑ n ∈ S, (ArithmeticFunction.vonMangoldt n : ℝ)
      ≤ ∑ n ∈ S, ∑ p ∈ q.primeFactors,
          (if n ∈ I p then (ArithmeticFunction.vonMangoldt n : ℝ) else 0) := by
        refine sum_le_sum (fun n hn => ?_)
        by_cases hΛ : ArithmeticFunction.vonMangoldt n = 0
        · rw [hΛ]
          exact sum_nonneg (fun p _ => by split_ifs <;> simp)
        · obtain ⟨p, hp, hnp⟩ := hmem n hn hΛ
          calc (ArithmeticFunction.vonMangoldt n : ℝ)
              = (if n ∈ I p then (ArithmeticFunction.vonMangoldt n : ℝ) else 0) := by
                simp [hnp]
            _ ≤ _ := single_le_sum (f := fun p => if n ∈ I p then
                (ArithmeticFunction.vonMangoldt n : ℝ) else 0)
                (fun p _ => by split_ifs <;> simp) hp
    _ = ∑ p ∈ q.primeFactors, ∑ n ∈ S,
          (if n ∈ I p then (ArithmeticFunction.vonMangoldt n : ℝ) else 0) := sum_comm
    _ ≤ ∑ p ∈ q.primeFactors, Real.log (z + h) := by
        refine sum_le_sum (fun p hp => ?_)
        rw [← sum_filter]
        refine le_trans ?_ (hper p hp)
        exact sum_le_sum_of_subset_of_nonneg (fun n hn => (mem_filter.mp hn).2)
          (fun n _ _ => hnn n)
    _ = q.primeFactors.card * Real.log (z + h) := by rw [sum_const, nsmul_eq_mul]

/-- LEAF: Wu 1993 page 116, relation 3.1 read for the principal character: the n with
z < l n <= z + h are the n with z/l < n <= (z + h)/l, so the von Mangoldt sum over them is
psi((z + h)/l) - psi(z/l). Class EASY. -/
theorem leaf_wuE0_psi_identity (z h : ℝ) (l : ℕ) (hz : 0 ≤ z) (hh : 0 ≤ h) (hl : 1 ≤ l) :
    ∑ n ∈ (range (⌊z + h⌋₊ + 1)).filter (fun n =>
        z < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ z + h),
      (ArithmeticFunction.vonMangoldt n : ℝ) =
      Chebyshev.psi ((z + h) / l) - Chebyshev.psi (z / l) := by
  have hl0 : (0 : ℝ) < l := by exact_mod_cast hl
  have hza : 0 ≤ z / l := div_nonneg hz hl0.le
  have hle : ⌊z / l⌋₊ ≤ ⌊(z + h) / l⌋₊ :=
    Nat.floor_le_floor (div_le_div_of_nonneg_right (by linarith) hl0.le)
  have hset : (range (⌊z + h⌋₊ + 1)).filter (fun n =>
        z < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ z + h) =
      Ioc ⌊z / l⌋₊ ⌊(z + h) / l⌋₊ := by
    ext n
    simp only [mem_filter, mem_range, mem_Ioc, Nat.cast_mul]
    rw [Nat.floor_lt hza, Nat.le_floor_iff (div_nonneg (by linarith) hl0.le),
      div_lt_iff₀ hl0, le_div_iff₀ hl0]
    constructor
    · rintro ⟨-, h1, h2⟩
      exact ⟨by linarith [mul_comm (l : ℝ) n], by linarith [mul_comm (l : ℝ) n]⟩
    · rintro ⟨h1, h2⟩
      refine ⟨?_, by linarith [mul_comm (l : ℝ) n], by linarith [mul_comm (l : ℝ) n]⟩
      have h3 : n ≤ ⌊(z + h) / l⌋₊ := Nat.le_floor ((le_div_iff₀ hl0).2 (by linarith))
      have h4 : ⌊(z + h) / l⌋₊ ≤ ⌊z + h⌋₊ :=
        Nat.floor_le_floor (div_le_self (by linarith) (by exact_mod_cast hl))
      omega
  rw [hset, Chebyshev.psi, Chebyshev.psi, eq_sub_iff_add_eq, add_comm,
    sum_Ioc_consecutive _ (Nat.zero_le _) hle]

/-- Wu 1993 page 116: E(z, h, l; chi_0) is the full von Mangoldt sum over z < l n <= z + h
minus h/l, minus the sum over the n of that window not coprime to q. -/
private theorem wuE0_eq_full_sub_noncoprime (z h : ℝ) (q l : ℕ) :
    wuE0 z h q l =
      ((∑ n ∈ (range (⌊z + h⌋₊ + 1)).filter (fun n =>
          z < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ z + h),
        (ArithmeticFunction.vonMangoldt n : ℝ)) - h / l) -
      ∑ n ∈ (range (⌊z + h⌋₊ + 1)).filter (fun n =>
          z < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ z + h ∧ ¬ n.Coprime q),
        (ArithmeticFunction.vonMangoldt n : ℝ) := by
  unfold wuE0
  rw [← Finset.sum_filter_add_sum_filter_not
    ((range (⌊z + h⌋₊ + 1)).filter (fun n =>
      z < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ z + h)) (fun n => n.Coprime q),
    Finset.filter_filter, Finset.filter_filter]
  have e1 : (range (⌊z + h⌋₊ + 1)).filter (fun n =>
      (z < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ z + h) ∧ n.Coprime q) =
      (range (⌊z + h⌋₊ + 1)).filter (fun n =>
      z < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ z + h ∧ n.Coprime q) :=
    Finset.filter_congr (fun n _ => and_assoc)
  have e2 : (range (⌊z + h⌋₊ + 1)).filter (fun n =>
      (z < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ z + h) ∧ ¬ n.Coprime q) =
      (range (⌊z + h⌋₊ + 1)).filter (fun n =>
      z < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ z + h ∧ ¬ n.Coprime q) :=
    Finset.filter_congr (fun n _ => and_assoc)
  rw [e1, e2]
  ring

/-- omega(q) is at most 2 log q for q at least 1: the product of the prime factors divides q
and each is at least 2, so 2^omega(q) <= q, and log 2 > 1/2. -/
private theorem wuR1_card_primeFactors_le (q : ℕ) (hq : 1 ≤ q) :
    (q.primeFactors.card : ℝ) ≤ 2 * Real.log q := by
  have hprod : 2 ^ q.primeFactors.card ≤ ∏ p ∈ q.primeFactors, p :=
    Finset.pow_card_le_prod _ _ _ (fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le)
  have hdvd : ∏ p ∈ q.primeFactors, p ≤ q :=
    Nat.le_of_dvd (by omega) (Nat.prod_primeFactors_dvd q)
  have h2 : ((2 : ℝ)) ^ q.primeFactors.card ≤ q := by exact_mod_cast hprod.trans hdvd
  have hlog := Real.log_le_log (by positivity) h2
  rw [Real.log_pow] at hlog
  have hl2 : (1 : ℝ) / 2 < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hc0 : (0 : ℝ) ≤ q.primeFactors.card := Nat.cast_nonneg _
  nlinarith

/-- Wu 1993 display 3.3, page 117, the left end X1 = z/l of the window is large: for z > x/2
and 1 <= l <= x^((5 theta - 3)/2 - epsilon), z/l >= x^epsilon / 2 since theta <= 1, so for x
large z/l >= M and log (z/l) >= epsilon log x / 2. -/
private theorem wuR1_window_left_end_proved :
    ∀ θ ε M : ℝ, 0 < ε → 3 / 5 + ε ≤ θ → θ ≤ 1 →
      ∃ x0 : ℝ, ∀ x : ℝ, x0 ≤ x → ∀ (z : ℝ) (l : ℕ), x / 2 < z → 1 ≤ l →
        (l : ℝ) ≤ x ^ ((5 * θ - 3) / 2 - ε) →
        M ≤ z / l ∧ ε / 2 * Real.log x ≤ Real.log (z / l) := by
  intro θ ε M hε hθ1 hθ2
  have h1 : ∀ᶠ x : ℝ in atTop, 2 * M ≤ x ^ ε :=
    (tendsto_rpow_atTop hε).eventually_ge_atTop (2 * M)
  have h2 : ∀ᶠ x : ℝ in atTop, 2 * Real.log 2 / ε ≤ Real.log x :=
    Real.tendsto_log_atTop.eventually_ge_atTop _
  have h3 : ∀ᶠ x : ℝ in atTop, (1:ℝ) ≤ x := eventually_ge_atTop 1
  obtain ⟨x0, hx0⟩ := eventually_atTop.1 (h1.and (h2.and h3))
  refine ⟨x0, fun x hx z l hz hl hlx => ?_⟩
  obtain ⟨hA, hB, hC⟩ := hx0 x hx
  have hxpos : 0 < x := by linarith
  have hlpos : (0:ℝ) < l := by exact_mod_cast hl
  have hexp : (5 * θ - 3) / 2 - ε ≤ 1 - ε := by linarith
  have hl2 : (l:ℝ) ≤ x ^ (1 - ε) :=
    hlx.trans (Real.rpow_le_rpow_of_exponent_le hC hexp)
  have hpow : x / x ^ (1 - ε) = x ^ ε := by
    rw [Real.rpow_sub hxpos, Real.rpow_one]
    have : 0 < x ^ ε := Real.rpow_pos_of_pos hxpos ε
    field_simp
  have hxe : 0 < x ^ ε := Real.rpow_pos_of_pos hxpos ε
  have hp1 : 0 < x ^ (1 - ε) := Real.rpow_pos_of_pos hxpos _
  have hzpos : 0 < z := by linarith
  have key : x ^ ε / 2 ≤ z / l := by
    rw [← hpow]
    rw [div_div, le_div_iff₀ hlpos]
    have : x / (x ^ (1 - ε) * 2) * (l:ℝ) ≤ x / (x ^ (1 - ε) * 2) * x ^ (1 - ε) :=
      mul_le_mul_of_nonneg_left hl2 (by positivity)
    have e : x / (x ^ (1 - ε) * 2) * x ^ (1 - ε) = x / 2 := by
      field_simp
    linarith
  refine ⟨by linarith, ?_⟩
  have hlog : Real.log (x ^ ε / 2) ≤ Real.log (z / l) :=
    Real.log_le_log (by positivity) key
  rw [Real.log_div hxe.ne' (by norm_num), Real.log_rpow hxpos] at hlog
  have : 2 * Real.log 2 ≤ ε * Real.log x := by
    rw [div_le_iff₀ hε] at hB; linarith
  linarith

/-- Wu 1993 display 3.3, page 117, the window halves are in the range of Huxley's theorem: the
half length h/(2l) is at least ((z + h)/l)^(7/12 + epsilon/30) and at most z/l, the exponent gap
(1 - theta)/24 + 5 epsilon/12 - (epsilon/30) ((5 - 5 theta)/2 + epsilon) at l = L being at least
epsilon / 3. -/
private theorem wuR1_window_huxley_range_proved :
    ∀ θ ε A : ℝ, 0 < ε → 3 / 5 + ε ≤ θ → θ ≤ 1 → 0 < A →
      ∃ x0 : ℝ, ∀ x : ℝ, x0 ≤ x → ∀ (z h : ℝ) (l : ℕ), x / 2 < z → z ≤ x →
        x ^ θ / Real.log x ^ (A + 3) ≤ h → h ≤ x ^ θ → 1 ≤ l →
        (l : ℝ) ≤ x ^ ((5 * θ - 3) / 2 - ε) →
        ((z + h) / l) ^ (7 / 12 + ε / 30) ≤ h / (2 * l) ∧ h / (2 * l) ≤ z / l := by
  intro θ ε A hε hθ1 hθ2 hA
  have hε25 : ε ≤ 2/5 := by linarith
  have he0 : 0 ≤ (5*θ-3)/2 - ε := by linarith
  have ha0 : 0 < 7/12 + ε/30 := by linarith
  have h1a : 0 < 1 - (7/12 + ε/30) := by linarith
  have hexp : ε/3 + (7/12 + ε/30) + ((5*θ-3)/2 - ε)*(1-(7/12 + ε/30)) ≤ θ := by
    nlinarith [mul_nonneg hε.le (sub_nonneg.2 hθ2), mul_nonneg hε.le (sub_nonneg.2 hε25)]
  have hlo := isLittleO_log_rpow_rpow_atTop (A+3) (show (0:ℝ) < ε/3 by linarith)
  have hb := hlo.bound (show (0:ℝ) < 1 / 2^((7/12 + ε/30)+1) by positivity)
  have hev := hb.and (eventually_ge_atTop (2:ℝ))
  obtain ⟨x0, hx0⟩ := eventually_atTop.1 hev
  refine ⟨x0, fun x hx z h l hz1 hz2 hh1 hh2 hl1 hl2 => ?_⟩
  obtain ⟨hB, hx2⟩ := hx0 x hx
  have hx0' : 0 < x := by linarith
  have hx1 : 1 ≤ x := by linarith
  have hlog : 0 < Real.log x := Real.log_pos (by linarith)
  have hL : 0 < Real.log x ^ (A+3) := Real.rpow_pos_of_pos hlog _
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hL,
    abs_of_pos (Real.rpow_pos_of_pos hx0' _)] at hB
  have hxθ : 0 < x^θ := Real.rpow_pos_of_pos hx0' _
  have hh0 : 0 < h := lt_of_lt_of_le (div_pos hxθ hL) hh1
  have hl1' : (1:ℝ) ≤ l := by exact_mod_cast hl1
  have hl0 : (0:ℝ) < l := by linarith
  have hz0 : 0 < z := by linarith
  have hxθx : x^θ ≤ x := by
    calc x^θ ≤ x^(1:ℝ) := Real.rpow_le_rpow_of_exponent_le hx1 hθ2
      _ = x := Real.rpow_one x
  constructor
  · set a : ℝ := 7/12 + ε/30 with ha
    set e : ℝ := (5*θ-3)/2 - ε with he
    have h2a : (0:ℝ) < 2^(a+1) := by positivity
    have hB' : 2^(a+1) * Real.log x ^ (A+3) ≤ x^(ε/3) := by
      have h3 : 2^(a+1) * (1 / 2^(a+1) * x^(ε/3)) = x^(ε/3) := by
        field_simp
      calc 2^(a+1) * Real.log x ^ (A+3) ≤ 2^(a+1) * (1 / 2^(a+1) * x^(ε/3)) :=
            mul_le_mul_of_nonneg_left hB h2a.le
        _ = x^(ε/3) := h3
    have step1 : ((z+h)/l)^a ≤ (2*x/l)^a :=
      Real.rpow_le_rpow (by positivity) (div_le_div_of_nonneg_right (by linarith) hl0.le) ha0.le
    have step2 : (2*x/l)^a = 2^a * x^a / l^a := by
      rw [Real.div_rpow (by positivity) hl0.le, Real.mul_rpow (by norm_num) hx0'.le]
    have hlsplit : (l:ℝ) = l^a * l^(1-a) := by
      rw [← Real.rpow_add hl0, add_sub_cancel, Real.rpow_one]
    have hl1a : (l:ℝ)^(1-a) ≤ x^(e*(1-a)) := by
      rw [Real.rpow_mul hx0'.le]
      exact Real.rpow_le_rpow hl0.le hl2 h1a.le
    have h2 : (2:ℝ)^(a+1) = 2^a * 2 := Real.rpow_add_one two_ne_zero a
    have hxa : 0 < x^a := Real.rpow_pos_of_pos hx0' _
    have hla : 0 < (l:ℝ)^a := Real.rpow_pos_of_pos hl0 _
    have hla' : 0 < (l:ℝ)^(1-a) := Real.rpow_pos_of_pos hl0 _
    have hsum : x^(ε/3) * x^a * x^(e*(1-a)) = x^(ε/3 + a + e*(1-a)) := by
      rw [← Real.rpow_add hx0', ← Real.rpow_add hx0']
    have hmono : x^(ε/3 + a + e*(1-a)) ≤ x^θ :=
      Real.rpow_le_rpow_of_exponent_le hx1 hexp
    have hP : 2^a * x^a * 2 * l^(1-a) * Real.log x ^ (A+3) ≤ x^θ := by
      calc 2^a * x^a * 2 * l^(1-a) * Real.log x ^ (A+3)
          = (2^(a+1) * Real.log x ^ (A+3)) * x^a * l^(1-a) := by rw [h2]; ring
        _ ≤ x^(ε/3) * x^a * x^(e*(1-a)) := by
          apply mul_le_mul (mul_le_mul_of_nonneg_right hB' hxa.le) hl1a hla'.le (by positivity)
        _ = x^(ε/3 + a + e*(1-a)) := hsum
        _ ≤ x^θ := hmono
    have hhL : x^θ ≤ h * Real.log x ^ (A+3) := (div_le_iff₀ hL).1 hh1
    have hP' : 2^a * x^a * 2 * l^(1-a) ≤ h := by
      by_contra hc
      push Not at hc
      have := mul_lt_mul_of_pos_right hc hL
      linarith
    rw [step2] at step1
    refine le_trans step1 ?_
    rw [div_le_div_iff₀ hla (by positivity)]
    calc 2^a * x^a * (2 * (l:ℝ)) = (2^a * x^a * 2 * l^(1-a)) * l^a := by
          rw [hlsplit]; ring_nf; rw [← hlsplit]; ring
      _ ≤ h * l^a := mul_le_mul_of_nonneg_right hP' hla.le
  · rw [div_le_div_iff₀ (by positivity) hl0]
    nlinarith

/-- LEAF: Wu 1993 display 3.3, page 117, the short interval prime number theorem step for the
moduli with h at least y / log^(A+3) x, y = x^theta: the full von Mangoldt sum over
z < l n <= z + h differs from h/l by at most K (h/l) / log^(A+2) x. By `leaf_wuE0_psi_identity`
the sum is psi((z + h)/l) - psi(z/l); split at (z + h/2)/l into two windows of length h/(2l),
each at most its left end since h <= x^theta <= x < 2 z, and at least the 7/12 + eta power of
its right end for eta = epsilon / 30 when l <= L = x^((5 theta - 3)/2 - epsilon); apply
`leaf_wu_huxley_psi_short` with C = A + 2 to each, and log (z/l) >= epsilon log x / 2.
Class MEDIUM. -/
private theorem leaf_wuE0_large_full :
    ∀ θ ε A : ℝ, 0 < ε → 3 / 5 + ε ≤ θ → θ ≤ 1 → 0 < A →
      ∃ K : ℝ, 0 < K ∧ ∃ x0 : ℝ, ∀ x : ℝ, x0 ≤ x →
      ∀ (z h : ℝ) (l : ℕ), x / 2 < z → z ≤ x →
        x ^ θ / Real.log x ^ (A + 3) ≤ h → h ≤ x ^ θ → 1 ≤ l →
        (l : ℝ) ≤ x ^ ((5 * θ - 3) / 2 - ε) →
        |(∑ n ∈ (range (⌊z + h⌋₊ + 1)).filter (fun n =>
            z < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ z + h),
          (ArithmeticFunction.vonMangoldt n : ℝ)) - h / l| ≤
          K * (h / l) / Real.log x ^ (A + 2) := by
  intro θ ε A hε hθ hθ1 hA
  obtain ⟨K, hK, X0, Hux⟩ := leaf_wu_huxley_psi_short (ε / 30) (A + 2) (by positivity) (by linarith)
  obtain ⟨x1, HL⟩ := wuR1_window_left_end_proved θ ε (max X0 2) hε hθ hθ1
  obtain ⟨x2, HR⟩ := wuR1_window_huxley_range_proved θ ε A hε hθ hθ1 hA
  refine ⟨K * (2 / ε) ^ (A + 2), by positivity, max (max x1 x2) 3,
    fun x hx z h l hz1 hz2 hh1 hh2 hl1 hlL => ?_⟩
  have hx1 : x1 ≤ x := (le_max_left _ _).trans ((le_max_left _ _).trans hx)
  have hx2 : x2 ≤ x := (le_max_right _ _).trans ((le_max_left _ _).trans hx)
  have hx3 : (3 : ℝ) ≤ x := (le_max_right _ _).trans hx
  have hx0 : (0 : ℝ) < x := by linarith
  have hlx : 0 < Real.log x := Real.log_pos (by linarith)
  obtain ⟨hM, hlog⟩ := HL x hx1 z l hz1 hl1 hlL
  obtain ⟨hr1, hr2⟩ := HR x hx2 z h l hz1 hz2 hh1 hh2 hl1 hlL
  have hl0 : (0 : ℝ) < l := by exact_mod_cast hl1
  have hz0 : 0 ≤ z := by linarith
  have hh0 : 0 ≤ h := le_trans (div_nonneg (Real.rpow_nonneg hx0.le _)
    (Real.rpow_nonneg hlx.le _)) hh1
  rw [leaf_wuE0_psi_identity z h l hz0 hh0 hl1]
  set X1 := z / l with hX1
  set H := h / (2 * l) with hH
  have hX0 : X0 ≤ X1 := (le_max_left _ _).trans hM
  have hX1pos : 0 < X1 := lt_of_lt_of_le (by norm_num) ((le_max_right _ _).trans hM)
  have hH0 : 0 ≤ H := by positivity
  have hend : (z + h) / l = (X1 + H) + H := by rw [hX1, hH]; field_simp; ring
  have hhl : h / l = H + H := by rw [hH]; field_simp; ring
  have ha : (0 : ℝ) ≤ 7 / 12 + ε / 30 := by positivity
  have hX1e : X1 ≤ (z + h) / l := by rw [hend]; linarith
  have hX2e : X1 + H ≤ (z + h) / l := by rw [hend]; linarith
  have E1 := Hux X1 hX0 H
    ((Real.rpow_le_rpow hX1pos.le hX1e ha).trans hr1) hr2
  have E2 := Hux (X1 + H) (by linarith) H
    ((Real.rpow_le_rpow (by linarith) hX2e ha).trans hr1) (by linarith)
  -- logarithms of the two left ends
  have hL1 : ε / 2 * Real.log x ≤ Real.log X1 := hlog
  have hL2 : Real.log X1 ≤ Real.log (X1 + H) := Real.log_le_log hX1pos (by linarith)
  have hc0 : 0 < ε / 2 * Real.log x := by positivity
  have hpow1 : (ε / 2 * Real.log x) ^ (A + 2) ≤ Real.log X1 ^ (A + 2) :=
    Real.rpow_le_rpow hc0.le hL1 (by linarith)
  have hpow2 : (ε / 2 * Real.log x) ^ (A + 2) ≤ Real.log (X1 + H) ^ (A + 2) :=
    hpow1.trans (Real.rpow_le_rpow (hc0.le.trans hL1) hL2 (by linarith))
  have hcpos : 0 < (ε / 2 * Real.log x) ^ (A + 2) := Real.rpow_pos_of_pos hc0 _
  have hb1 : K * H / Real.log X1 ^ (A + 2) ≤ K * H / (ε / 2 * Real.log x) ^ (A + 2) :=
    div_le_div_of_nonneg_left (by positivity) hcpos hpow1
  have hb2 : K * H / Real.log (X1 + H) ^ (A + 2) ≤ K * H / (ε / 2 * Real.log x) ^ (A + 2) :=
    div_le_div_of_nonneg_left (by positivity) hcpos hpow2
  have hsplit : Chebyshev.psi ((z + h) / l) - Chebyshev.psi X1 - h / l =
      (Chebyshev.psi (X1 + H) - Chebyshev.psi X1 - H) +
      (Chebyshev.psi (X1 + H + H) - Chebyshev.psi (X1 + H) - H) := by
    rw [hend, hhl]; ring
  have hfin : 2 * (K * H / (ε / 2 * Real.log x) ^ (A + 2)) =
      K * (2 / ε) ^ (A + 2) * (h / l) / Real.log x ^ (A + 2) := by
    rw [Real.mul_rpow (by positivity) hlx.le, show (2 : ℝ) / ε = (ε / 2)⁻¹ by rw [inv_div],
      Real.inv_rpow (by positivity), hhl]
    have : 0 < (ε / 2) ^ (A + 2) := Real.rpow_pos_of_pos (by positivity) _
    have : 0 < Real.log x ^ (A + 2) := Real.rpow_pos_of_pos hlx _
    field_simp
    ring
  rw [hsplit, ← hfin]
  calc _ ≤ |Chebyshev.psi (X1 + H) - Chebyshev.psi X1 - H| +
        |Chebyshev.psi (X1 + H + H) - Chebyshev.psi (X1 + H) - H| := abs_add_le _ _
    _ ≤ K * H / Real.log X1 ^ (A + 2) + K * H / Real.log (X1 + H) ^ (A + 2) := add_le_add E1 E2
    _ ≤ _ := by linarith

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
  intro θ ε A hε hθ hθ1 hA
  obtain ⟨K, hK, x1, H⟩ := leaf_wuE0_large_full θ ε A hε hθ hθ1 hA
  refine ⟨K + 4, by positivity, max x1 2, fun x hx z h q l hz1 hz2 hh1 hh2 hq1 hqx hl1 hlL => ?_⟩
  have hx1 : x1 ≤ x := (le_max_left _ _).trans hx
  have hx2 : (2 : ℝ) ≤ x := (le_max_right _ _).trans hx
  have hx0 : (0 : ℝ) < x := by linarith
  have hxθ : x ^ θ ≤ x := by
    calc x ^ θ ≤ x ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) hθ1
      _ = x := Real.rpow_one x
  have hlx0 : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
  have hh0 : 0 ≤ h :=
    le_trans (div_nonneg (Real.rpow_nonneg hx0.le _) (Real.rpow_nonneg hlx0 _)) hh1
  have hz1' : 1 ≤ z := by linarith
  have hl2x : Real.log 2 ≤ Real.log x := Real.log_le_log (by norm_num) hx2
  have hc : Real.log (z + h) ≤ 2 * Real.log x := by
    have := Real.log_le_log (by linarith) (show z + h ≤ 2 * x by linarith)
    rw [Real.log_mul (by norm_num) hx0.ne'] at this
    linarith
  have hw : (q.primeFactors.card : ℝ) ≤ 2 * Real.log x :=
    (wuR1_card_primeFactors_le q hq1).trans
      (by linarith [Real.log_le_log (by exact_mod_cast hq1) hqx])
  have hF := H x hx1 z h l hz1 hz2 hh1 hh2 hl1 hlL
  have hN := leaf_wuE0_noncoprime_le z h q l hz1' hh0 hq1 hl1
  have hN0 : 0 ≤ ∑ n ∈ (range (⌊z + h⌋₊ + 1)).filter (fun n =>
      z < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ z + h ∧ ¬ n.Coprime q),
      (ArithmeticFunction.vonMangoldt n : ℝ) :=
    sum_nonneg (fun n _ => ArithmeticFunction.vonMangoldt_nonneg)
  have hc0 : 0 ≤ Real.log (z + h) := Real.log_nonneg (by linarith)
  have hNb : (q.primeFactors.card : ℝ) * Real.log (z + h) ≤ 4 * Real.log x ^ 2 := by
    nlinarith [Nat.cast_nonneg (α := ℝ) q.primeFactors.card]
  have hpos : 0 ≤ (K + 4) * (h / l) / Real.log x ^ (A + 2) - K * (h / l) / Real.log x ^ (A + 2) := by
    have : (K + 4) * (h / l) / Real.log x ^ (A + 2) - K * (h / l) / Real.log x ^ (A + 2) =
        4 * (h / l) / Real.log x ^ (A + 2) := by ring
    rw [this]
    exact div_nonneg (mul_nonneg (by norm_num) (div_nonneg hh0 (Nat.cast_nonneg _)))
      (Real.rpow_nonneg hlx0 _)
  rw [wuE0_eq_full_sub_noncoprime]
  calc _ ≤ |(∑ n ∈ (range (⌊z + h⌋₊ + 1)).filter (fun n =>
            z < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ z + h),
          (ArithmeticFunction.vonMangoldt n : ℝ)) - h / l| +
        |∑ n ∈ (range (⌊z + h⌋₊ + 1)).filter (fun n =>
          z < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ z + h ∧ ¬ n.Coprime q),
          (ArithmeticFunction.vonMangoldt n : ℝ)| := abs_sub _ _
    _ ≤ K * (h / l) / Real.log x ^ (A + 2) + 4 * Real.log x ^ 2 := by
        rw [abs_of_nonneg hN0]; linarith
    _ ≤ (K + 4) * (h / l) / Real.log x ^ (A + 2) + (K + 4) * Real.log x ^ 2 := by
        nlinarith [sq_nonneg (Real.log x)]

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

#print axioms leaf_wuE0_noncoprime_le
#print axioms leaf_wuE0_psi_identity
#print axioms wuR1_large_h_of_pointwise
#print axioms wuR1_principal_proved_of_large

end LeanLab.Cai2002
