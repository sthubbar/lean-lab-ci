/-
P0093 page 160, the principal mass in equation 5.5: a split of the leaf
principal_arc_mass491 of SPLIT_mixed_pair_repair491 into three cited steps, one of them
an open leaf.

The statement is not a printed display of P0093, so the steps are cited to the standard
sources.

1. fejer_arc_majorant1129. The Fejer kernel form of Gallagher's inequality, Gallagher 1970,
   A large sieve density estimate near sigma = 1, Lemma 1, or Montgomery, Topics in
   multiplicative number theory, Lemma 1.9. The mean square of the damped prime series over
   an arc of radius T is at most a constant times T times the damped count of prime pairs
   at distance at most H, for every natural H at least 1 / T.
2. brun_titchmarsh_interval1129. The Brun Titchmarsh bound in a weak form, Montgomery and
   Vaughan 1973, The large sieve, Theorem 2: a closed interval of natural numbers of length
   H at least 2 holds at most a constant times H over log H primes. This step is PROVED
   below with the constant 3076 from the lab Selberg sieve theorem
   LeanLab.PNTSieve.BrunTitchmarsh.primesBetween_le.
3. damped_prime_sum1129. The Chebyshev upper bound in damped form: the sum over primes of
   exp(-2p/N) is at most a constant times N over log N. This step is PROVED below from
   Mathlib's Chebyshev.pi_le_log4_mul_div.

Proof hint for fejer_arc_majorant1129. The function F(z) = (sin(pi z / (2T)) / (pi z / (2T)))^2 is at
least 4 / pi^2 on the arc and its Fourier transform is 2T max(0, 1 - 2T|u|), supported
on |u| at most 1 / (2T). So the integral is at most (pi^2 / 4) 2T times the sum over
ordered pairs of primes at distance at most 1 / (2T) of a_p a_p', where a_p is the
value of the principal character at p times exp(-p/N), between 0 and exp(-p/N). The
pair sum is at most twice the sum over p at most p' of a_p^2, since a_p' is at most a_p
there. The constant pi^2 suffices. The series on the right is summable since the count
is at most H + 1.
Lab pointer for fejer_arc_majorant1129. The finite form is already proved in the lab:
LeanLab.BHP1997.Gallagher605.gallagher_frequency_smoothing bounds the integral over the
arc of radius T of the squared norm of a finite exponential sum by pi^2 / (4 delta) times
the triangle quadratic form with frequency window delta, for delta T at most 1 / 2. Take
delta = 1 / (2T), the finite set of primes up to M and the frequencies -p, then let M
tend to infinity: the truncated sums converge uniformly on the arc since the tail of the
sum of exp(-p/N) tends to 0, and the finite pair sums are at most the full series on the
right. That module is not in the prebuilt cache of this burst, so it is not imported here.

The assembly principal_arc_mass491_split has exactly the statement of principal_arc_mass491
and uses only the open leaf of step 1 and the proved steps 2 and 3. No statement on main is changed.
AI wrote the Lean code. Binary Goldbach is open.
-/
import LeanLab.Linnik1951.Base280b
import LeanLab.PNTSieve.BrunTitchmarsh

namespace LeanLab.Linnik1951

open Finset MeasureTheory

/-- LEAF: the Fejer majorant step for P0093 page 160 equation 5.5, cited to Gallagher 1970,
A large sieve density estimate near sigma = 1, Lemma 1, and Montgomery, Topics in
multiplicative number theory, Lemma 1.9. HARD. For N at least 1, a modulus q at least 1,
an arc radius T above 0 and a natural H at least 1 / T, the mean square over the arc of
radius T of the principal character prime series is at most a constant times T times the
sum over primes p of exp(-2p/N) times the number of primes in the closed interval from
p to p + H. The proof hint is in the
file header. -/
theorem fejer_arc_majorant1129 :
    ∃ C0 : ℝ, 0 < C0 ∧ ∀ N : ℕ, 1 ≤ N → ∀ q : ℕ, 1 ≤ q → ∀ T : ℝ, 0 < T →
      ∀ H : ℕ, 1 / T ≤ (H : ℝ) →
        (∫ z in -T..T, ‖characterPrime280 (1 : DirichletCharacter ℂ q) N z‖ ^ 2) ≤
          C0 * T * ∑' p : Nat.Primes, Real.exp (-(2 * ((p : ℕ) : ℝ)) / N) *
            (((Finset.Icc (p : ℕ) ((p : ℕ) + H)).filter Nat.Prime).card : ℝ) := by
  sorry

/-- The Brun Titchmarsh interval count for a positive left end, from the lab theorem
LeanLab.PNTSieve.BrunTitchmarsh.primesBetween_le, a Selberg sieve bound, with the sieve
level the square root of H. Montgomery and Vaughan 1973, The large sieve, Theorem 2, has
the constant 2; the constant here is 3076. -/
theorem brun_titchmarsh_pos1129 (x H : ℕ) (hx : 1 ≤ x) (hH : 2 ≤ H) :
    (((Finset.Icc x (x + H)).filter Nat.Prime).card : ℝ) ≤
      3076 * (H : ℝ) / Real.log H := by
  have hxr : (0 : ℝ) < (x : ℝ) := by exact_mod_cast hx
  have hHr : (2 : ℝ) ≤ (H : ℝ) := by exact_mod_cast hH
  have hH0 : (0 : ℝ) ≤ (H : ℝ) := by linarith
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = √(H : ℝ) := ⟨_, rfl⟩
  have h12 : (1 : ℝ) ^ 2 < (H : ℝ) := by rw [one_pow]; linarith
  have hs1 : 1 < s := by
    rw [hs, Real.lt_sqrt (by norm_num)]; exact h12
  have hs0 : 0 ≤ s := by linarith
  have hss : s * s = (H : ℝ) := by rw [hs]; exact Real.mul_self_sqrt hH0
  obtain ⟨L, hL⟩ : ∃ L : ℝ, L = Real.log s := ⟨_, rfl⟩
  have hLpos : 0 < L := by rw [hL]; exact Real.log_pos hs1
  have hlogH : Real.log (H : ℝ) = 2 * L := by
    rw [hL, hs, Real.log_sqrt hH0]; ring
  have hexp : Real.exp L = s := by rw [hL]; exact Real.exp_log (by linarith)
  have hE : (1 + L) ^ 4 ≤ 256 * s := by
    have h1 : L / 4 + 1 ≤ Real.exp (L / 4) := Real.add_one_le_exp _
    have h2 : (L / 4 + 1) ^ 4 ≤ Real.exp (L / 4) ^ 4 :=
      pow_le_pow_left₀ (by linarith) h1 4
    have h3 : Real.exp (L / 4) ^ 4 = s := by
      rw [← Real.exp_nat_mul, ← hexp]; congr 1; push_cast; ring
    have h4 : (1 + L) ^ 4 ≤ (L + 4) ^ 4 := pow_le_pow_left₀ (by linarith) (by linarith) 4
    have h5 : (L + 4) ^ 4 = 256 * (L / 4 + 1) ^ 4 := by ring
    linarith
  have h := LeanLab.PNTSieve.BrunTitchmarsh.primesBetween_le (x : ℝ) (H : ℝ) s hxr
    (by linarith) hs1
  have e : LeanLab.PNTSieve.BrunTitchmarsh.primesBetween (x : ℝ) ((x : ℝ) + (H : ℝ)) =
      ((Finset.Icc x (x + H)).filter Nat.Prime).card := by
    rw [LeanLab.PNTSieve.BrunTitchmarsh.primesBetween, ← Nat.cast_add, Nat.ceil_natCast,
      Nat.floor_natCast]
  rw [e, ← hL] at h
  have hb : 6 * s * (1 + L) ^ 3 ≤ 1536 * (H : ℝ) / L := by
    rw [le_div_iff₀ hLpos, ← hss]
    have h6 : (1 + L) ^ 3 * L ≤ (1 + L) ^ 4 := by
      have h7 : (1 + L) ^ 4 = (1 + L) ^ 3 * (1 + L) := by ring
      rw [h7]
      exact mul_le_mul_of_nonneg_left (by linarith) (pow_nonneg (by linarith) 3)
    nlinarith [mul_le_mul_of_nonneg_left (h6.trans hE)
      (mul_nonneg (by norm_num : (0 : ℝ) ≤ 6) hs0)]
  rw [hlogH]
  have hsplit : 3076 * (H : ℝ) / (2 * L) = 2 * (H : ℝ) / L + 1536 * (H : ℝ) / L := by
    field_simp; ring
  rw [hsplit]
  linarith

/-- The Brun Titchmarsh interval count used for P0093 page 160 equation 5.5, cited to
Montgomery and Vaughan 1973, The large sieve, Theorem 2, in a weak form with an
unspecified constant. For natural x and H with H at least 2, the number of primes in the
closed interval from x to x + H is at most a constant times H over log H. This was a
LEAF of the first push of this file and is now proved, with the constant 3076, from the
lab Selberg sieve theorem primesBetween_le. -/
theorem brun_titchmarsh_interval1129 :
    ∃ C1 : ℝ, 0 < C1 ∧ ∀ x H : ℕ, 2 ≤ H →
      (((Finset.Icc x (x + H)).filter Nat.Prime).card : ℝ) ≤ C1 * (H : ℝ) / Real.log H := by
  refine ⟨3076, by norm_num, fun x H hH => ?_⟩
  rcases Nat.eq_zero_or_pos x with rfl | hx
  · refine le_trans ?_ (brun_titchmarsh_pos1129 1 H le_rfl hH)
    have hc : ((Finset.Icc 0 (0 + H)).filter Nat.Prime).card ≤
        ((Finset.Icc 1 (1 + H)).filter Nat.Prime).card := by
      apply Finset.card_le_card
      intro p hp
      rw [Finset.mem_filter, Finset.mem_Icc] at hp ⊢
      exact ⟨⟨hp.2.one_le, by omega⟩, hp.2⟩
    exact_mod_cast hc
  · exact brun_titchmarsh_pos1129 x H hx hH

/-- The damped prime series of damped_prime_sum1129 is summable for N at least 1. -/
theorem summable_damped_prime1129 (N : ℕ) (hN : 1 ≤ N) :
    Summable (fun p : Nat.Primes => Real.exp (-(2 * ((p : ℕ) : ℝ)) / N)) := by
  have hNr : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have h := (Real.summable_exp_nat_mul_iff (a := -2 / (N : ℝ))).2
    (div_neg_of_neg_of_pos (by norm_num) hNr)
  have h2 := h.comp_injective Nat.Primes.coe_nat_injective
  refine h2.congr (fun p => ?_)
  show Real.exp _ = Real.exp _
  congr 1
  ring

/-- Chebyshev's upper bound with an explicit constant, from Mathlib's
Chebyshev.pi_le_log4_mul_div: the number of primes up to m is at most 6 m / log m for m
at least 2. -/
theorem prime_counting_le1129 (m : ℕ) (hm : 2 ≤ m) :
    (Nat.primeCounting m : ℝ) ≤ 6 * (m : ℝ) / Real.log m := by
  have hm2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hx : (1 : ℝ) < (m : ℝ) := by linarith
  have hm0 : (0 : ℝ) ≤ (m : ℝ) := by linarith
  have h := Chebyshev.pi_le_log4_mul_div hx
  rw [Nat.floor_natCast] at h
  have hlog : 0 < Real.log m := Real.log_pos hx
  have hs : Real.log (√(m : ℝ)) = Real.log m / 2 := Real.log_sqrt hm0
  have hsq : Real.log m ≤ 2 * √(m : ℝ) := by
    have := Real.log_le_sub_one_of_pos (Real.sqrt_pos.2 (by linarith : (0 : ℝ) < m))
    rw [hs] at this
    linarith
  have h1 : √(m : ℝ) ≤ 2 * (m : ℝ) / Real.log m := by
    rw [le_div_iff₀ hlog]
    have := Real.mul_self_sqrt hm0
    nlinarith [Real.sqrt_nonneg (m : ℝ)]
  have h4 : Real.log 4 ≤ 2 := by
    have : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
    linarith [Real.log_two_lt_d9]
  have h2 : Real.log 4 * (m : ℝ) / Real.log (√(m : ℝ)) ≤ 4 * (m : ℝ) / Real.log m := by
    rw [hs, div_le_div_iff₀ (by positivity) hlog]
    nlinarith [mul_le_mul_of_nonneg_right h4 (mul_nonneg hm0 hlog.le)]
  calc (Nat.primeCounting m : ℝ) ≤ 4 * (m : ℝ) / Real.log m + 2 * (m : ℝ) / Real.log m := by
        linarith
    _ = 6 * (m : ℝ) / Real.log m := by ring

/-- exp(-2) is at most one quarter. -/
theorem exp_neg_two_le1129 : Real.exp (-2) ≤ 1 / 4 := by
  have h1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
  have h4 : 4 ≤ Real.exp 2 := by rw [h2]; nlinarith
  have h3 : Real.exp (-2) * Real.exp 2 = 1 := by rw [← Real.exp_add]; norm_num
  nlinarith [mul_nonneg (Real.exp_pos (-2 : ℝ)).le (sub_nonneg.2 h4)]

/-- The damped Chebyshev sum with an explicit constant: for N at least 2 the sum over
primes p of exp(-2p/N) is at most 12 N / log N. The primes are grouped by the quotient
k of p by N; the group k has at most 6 (k + 1) N / log N members by Chebyshev and its
damping is at most exp(-2k), and (k + 1) exp(-2k) is at most 2^(-k). -/
theorem damped_prime_sum_explicit1129 (N : ℕ) (hN : 2 ≤ N) :
    (∑' p : Nat.Primes, Real.exp (-(2 * ((p : ℕ) : ℝ)) / N)) ≤
      12 * (N : ℝ) / Real.log N := by
  have hNr : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hNpos : (0 : ℝ) < (N : ℝ) := by linarith
  have hN0 : 0 < N := by omega
  have hlog : 0 < Real.log N := Real.log_pos (by linarith)
  refine (summable_damped_prime1129 N (by omega)).tsum_le_of_sum_le (fun s => ?_)
  set g : Nat.Primes → ℕ := fun p => (p : ℕ) / N with hg
  have hpt : ∀ p : Nat.Primes,
      Real.exp (-(2 * ((p : ℕ) : ℝ)) / N) ≤ Real.exp (-2) ^ (g p) := by
    intro p
    rw [← Real.exp_nat_mul]
    apply Real.exp_le_exp.2
    have h1 : ((g p : ℕ) : ℝ) ≤ ((p : ℕ) : ℝ) / N := by
      rw [le_div_iff₀ hNpos]
      exact_mod_cast Nat.div_mul_le_self (p : ℕ) N
    have h2 : -(2 * ((p : ℕ) : ℝ)) / N = -2 * (((p : ℕ) : ℝ) / N) := by ring
    rw [h2]
    linarith
  have hterm : ∀ k ∈ s.image g,
      ∑ p ∈ s with g p = k, Real.exp (-2) ^ (g p) ≤
        (6 * (N : ℝ) / Real.log N) * (1 / 2 : ℝ) ^ k := by
    intro k _
    have hconst : ∀ p ∈ s.filter (fun p => g p = k),
        Real.exp (-2) ^ (g p) = Real.exp (-2) ^ k := fun p hp => by
      rw [(Finset.mem_filter.1 hp).2]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
    have hm : 2 ≤ (k + 1) * N := le_trans hN (Nat.le_mul_of_pos_left N (Nat.succ_pos k))
    have hpc : Nat.primeCounting ((k + 1) * N) =
        ((Finset.range ((k + 1) * N + 1)).filter Nat.Prime).card := by
      rw [Nat.primeCounting, Nat.primeCounting', Nat.count_eq_card_filter_range]
    have hcardNat : (s.filter (fun p => g p = k)).card ≤ Nat.primeCounting ((k + 1) * N) := by
      rw [hpc]
      refine Finset.card_le_card_of_injOn (fun p : Nat.Primes => (p : ℕ)) ?_
        (Nat.Primes.coe_nat_injective.injOn)
      intro p hp
      have hk : (p : ℕ) / N = k := (Finset.mem_filter.1 hp).2
      have h1 : (p : ℕ) < N * ((p : ℕ) / N + 1) := Nat.lt_mul_div_succ (p : ℕ) hN0
      rw [hk, Nat.mul_comm] at h1
      simp only [Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq]
      exact ⟨by omega, p.2⟩
    have hcard : (((s.filter (fun p => g p = k)).card : ℕ) : ℝ) ≤
        6 * (((k + 1) * N : ℕ) : ℝ) / Real.log (((k + 1) * N : ℕ) : ℝ) :=
      le_trans (by exact_mod_cast hcardNat) (prime_counting_le1129 _ hm)
    have hm_cast : (((k + 1) * N : ℕ) : ℝ) = ((k : ℝ) + 1) * N := by push_cast; ring
    have hmN : (N : ℝ) ≤ (((k + 1) * N : ℕ) : ℝ) := by
      exact_mod_cast Nat.le_mul_of_pos_left N (Nat.succ_pos k)
    have hc2 : 6 * (((k + 1) * N : ℕ) : ℝ) / Real.log (((k + 1) * N : ℕ) : ℝ) ≤
        6 * (((k + 1) * N : ℕ) : ℝ) / Real.log N :=
      div_le_div_of_nonneg_left (by positivity) hlog (Real.log_le_log hNpos hmN)
    have hk1 : ((k : ℝ) + 1) ≤ (2 : ℝ) ^ k := by
      exact_mod_cast Nat.succ_le_of_lt (Nat.lt_two_pow_self (n := k))
    have hk2 : ((k : ℝ) + 1) * Real.exp (-2) ^ k ≤ (1 / 2 : ℝ) ^ k := by
      have he : Real.exp (-2) ^ k ≤ (1 / 4 : ℝ) ^ k :=
        pow_le_pow_left₀ (Real.exp_pos _).le exp_neg_two_le1129 k
      have h24 : (2 : ℝ) ^ k * (1 / 4 : ℝ) ^ k = (1 / 2 : ℝ) ^ k := by
        rw [← mul_pow]; norm_num
      calc ((k : ℝ) + 1) * Real.exp (-2) ^ k ≤ (2 : ℝ) ^ k * (1 / 4 : ℝ) ^ k :=
            mul_le_mul hk1 he (by positivity) (by positivity)
        _ = (1 / 2 : ℝ) ^ k := h24
    calc (((s.filter (fun p => g p = k)).card : ℕ) : ℝ) * Real.exp (-2) ^ k
        ≤ (6 * (((k + 1) * N : ℕ) : ℝ) / Real.log N) * Real.exp (-2) ^ k :=
          mul_le_mul_of_nonneg_right (hcard.trans hc2) (by positivity)
      _ = (6 * (N : ℝ) / Real.log N) * (((k : ℝ) + 1) * Real.exp (-2) ^ k) := by
          rw [hm_cast]; ring
      _ ≤ (6 * (N : ℝ) / Real.log N) * (1 / 2 : ℝ) ^ k :=
          mul_le_mul_of_nonneg_left hk2 (by positivity)
  have hgeo : ∑ k ∈ s.image g, (1 / 2 : ℝ) ^ k ≤ 2 := by
    have := summable_geometric_two.sum_le_tsum (s.image g) (fun _ _ => by positivity)
    rwa [tsum_geometric_two] at this
  calc ∑ p ∈ s, Real.exp (-(2 * ((p : ℕ) : ℝ)) / N)
      ≤ ∑ p ∈ s, Real.exp (-2) ^ (g p) := Finset.sum_le_sum (fun p _ => hpt p)
    _ = ∑ k ∈ s.image g, ∑ p ∈ s with g p = k, Real.exp (-2) ^ (g p) :=
        (Finset.sum_fiberwise_of_maps_to (fun p hp => Finset.mem_image_of_mem g hp) _).symm
    _ ≤ ∑ k ∈ s.image g, (6 * (N : ℝ) / Real.log N) * (1 / 2 : ℝ) ^ k :=
        Finset.sum_le_sum hterm
    _ = (6 * (N : ℝ) / Real.log N) * ∑ k ∈ s.image g, (1 / 2 : ℝ) ^ k := by
        rw [Finset.mul_sum]
    _ ≤ (6 * (N : ℝ) / Real.log N) * 2 := mul_le_mul_of_nonneg_left hgeo (by positivity)
    _ = 12 * (N : ℝ) / Real.log N := by ring

/-- The damped Chebyshev sum used for P0093 page 160 equation 5.5, from the Chebyshev
upper bound for the prime counting function, Mathlib NumberTheory Chebyshev. For N at
least 2 the sum over primes p of exp(-2p/N) is at most a constant times N over log N.
This was a LEAF of the first push of this file and is now proved, with the constant 12. -/
theorem damped_prime_sum1129 :
    ∃ C2 : ℝ, 0 < C2 ∧ ∀ N : ℕ, 2 ≤ N →
      (∑' p : Nat.Primes, Real.exp (-(2 * ((p : ℕ) : ℝ)) / N)) ≤
        C2 * (N : ℝ) / Real.log N :=
  ⟨12, by norm_num, damped_prime_sum_explicit1129⟩

/-- Assembly: the exact statement of principal_arc_mass491 of SPLIT_mixed_pair_repair491
from the leaf fejer_arc_majorant1129 and the proved brun_titchmarsh_interval1129 and
damped_prime_sum1129, with the arc radius T = 1 / (q N^(1/7)) and the window H the
ceiling of q N^(1/7). P0093 page 160 equation 5.5. -/
theorem principal_arc_mass491_split :
    ∃ C : ℝ, 0 < C ∧ ∃ N0 : ℕ, ∀ N : ℕ, N0 < N →
      ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ (N : ℝ) ^ (1 / 10 : ℝ) →
        (∫ z in -(1 / ((q : ℝ) * (N : ℝ) ^ (1 / 7 : ℝ)))..
            (1 / ((q : ℝ) * (N : ℝ) ^ (1 / 7 : ℝ))),
          ‖characterPrime280 (1 : DirichletCharacter ℂ q) N z‖ ^ 2) ≤
          C * (N : ℝ) / Real.log N ^ 2 := by
  obtain ⟨C0, hC0, hA⟩ := fejer_arc_majorant1129
  obtain ⟨C1, hC1, hB⟩ := brun_titchmarsh_interval1129
  obtain ⟨C2, hC2, hCh⟩ := damped_prime_sum1129
  refine ⟨14 * C0 * C1 * C2, by positivity, 128, ?_⟩
  intro N hN q hq _hqQ
  have hNr : (128 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hNpos : (0 : ℝ) < (N : ℝ) := by linarith
  have hN1 : 1 ≤ N := by omega
  have hN2 : 2 ≤ N := by omega
  have hlogN : 0 < Real.log N := Real.log_pos (by linarith)
  have hqr : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  -- N^(1/7) is at least 2
  have h128 : (128 : ℝ) ^ (1 / 7 : ℝ) = 2 := by
    have h7 : (128 : ℝ) = (2 : ℝ) ^ (7 : ℝ) := by
      rw [show (7 : ℝ) = ((7 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; norm_num
    rw [h7, ← Real.rpow_mul (by norm_num)]
    norm_num
  have hroot : (2 : ℝ) ≤ (N : ℝ) ^ (1 / 7 : ℝ) := by
    rw [← h128]
    exact Real.rpow_le_rpow (by norm_num) hNr.le (by norm_num)
  set R : ℝ := (N : ℝ) ^ (1 / 7 : ℝ) with hR
  set X : ℝ := (q : ℝ) * R with hX
  have hRpos : 0 < R := by linarith
  have hXR : R ≤ X := by
    have := mul_le_mul_of_nonneg_right hqr hRpos.le
    simpa [hX] using this
  have hX2 : (2 : ℝ) ≤ X := le_trans hroot hXR
  have hXpos : 0 < X := by linarith
  have hT : 0 < 1 / X := by positivity
  set H : ℕ := ⌈X⌉₊ with hH
  have hHX : X ≤ (H : ℝ) := Nat.le_ceil X
  have hH1 : 1 / (1 / X) ≤ (H : ℝ) := by rw [one_div_one_div]; exact hHX
  have hHlt : (H : ℝ) < X + 1 := Nat.ceil_lt_add_one hXpos.le
  have hH2X : (H : ℝ) ≤ 2 * X := by linarith
  have hH2r : (2 : ℝ) ≤ (H : ℝ) := le_trans hX2 hHX
  have hH2 : 2 ≤ H := by exact_mod_cast hH2r
  have hlogR : Real.log R = (1 / 7 : ℝ) * Real.log N := by
    rw [hR, Real.log_rpow hNpos]
  have hlogH : (1 / 7 : ℝ) * Real.log N ≤ Real.log H := by
    rw [← hlogR]
    exact Real.log_le_log hRpos (le_trans hXR hHX)
  have hlog7 : 0 < (1 / 7 : ℝ) * Real.log N := by positivity
  set K : ℝ := C1 * (2 * X) / ((1 / 7 : ℝ) * Real.log N) with hK
  have hKnn : 0 ≤ K := by positivity
  have hcount : ∀ x : ℕ,
      (((Finset.Icc x (x + H)).filter Nat.Prime).card : ℝ) ≤ K := by
    intro x
    refine le_trans (hB x H hH2) ?_
    refine div_le_div₀ (by positivity) ?_ hlog7 hlogH
    exact mul_le_mul_of_nonneg_left hH2X hC1.le
  have hg := summable_damped_prime1129 N hN1
  have hterm : ∀ p : Nat.Primes,
      Real.exp (-(2 * ((p : ℕ) : ℝ)) / N) *
          (((Finset.Icc (p : ℕ) ((p : ℕ) + H)).filter Nat.Prime).card : ℝ) ≤
        Real.exp (-(2 * ((p : ℕ) : ℝ)) / N) * K := fun p =>
    mul_le_mul_of_nonneg_left (hcount p) (Real.exp_pos _).le
  have hf : Summable (fun p : Nat.Primes => Real.exp (-(2 * ((p : ℕ) : ℝ)) / N) *
      (((Finset.Icc (p : ℕ) ((p : ℕ) + H)).filter Nat.Prime).card : ℝ)) :=
    Summable.of_nonneg_of_le (fun p => by positivity) hterm (hg.mul_right K)
  have hsum : (∑' p : Nat.Primes, Real.exp (-(2 * ((p : ℕ) : ℝ)) / N) *
      (((Finset.Icc (p : ℕ) ((p : ℕ) + H)).filter Nat.Prime).card : ℝ)) ≤
      (C2 * (N : ℝ) / Real.log N) * K := by
    calc _ ≤ ∑' p : Nat.Primes, Real.exp (-(2 * ((p : ℕ) : ℝ)) / N) * K :=
          hf.tsum_le_tsum hterm (hg.mul_right K)
      _ = (∑' p : Nat.Primes, Real.exp (-(2 * ((p : ℕ) : ℝ)) / N)) * K := tsum_mul_right
      _ ≤ (C2 * (N : ℝ) / Real.log N) * K :=
          mul_le_mul_of_nonneg_right (hCh N hN2) hKnn
  have hmain := hA N hN1 q hq (1 / X) hT H hH1
  refine le_trans hmain ?_
  have hstep : C0 * (1 / X) * ((C2 * (N : ℝ) / Real.log N) * K) =
      14 * C0 * C1 * C2 * (N : ℝ) / Real.log N ^ 2 := by
    rw [hK]
    field_simp
    ring
  rw [← hstep]
  exact mul_le_mul_of_nonneg_left hsum (by positivity)

end LeanLab.Linnik1951

#print axioms LeanLab.Linnik1951.brun_titchmarsh_pos1129
#print axioms LeanLab.Linnik1951.brun_titchmarsh_interval1129
#print axioms LeanLab.Linnik1951.summable_damped_prime1129
#print axioms LeanLab.Linnik1951.prime_counting_le1129
#print axioms LeanLab.Linnik1951.exp_neg_two_le1129
#print axioms LeanLab.Linnik1951.damped_prime_sum_explicit1129
#print axioms LeanLab.Linnik1951.damped_prime_sum1129
#print axioms LeanLab.Linnik1951.principal_arc_mass491_split
