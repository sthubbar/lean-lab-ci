import LeanLab.ChenDoubleSieve.Decomp363b
import LeanLab.HeathBrown1985.DivMoments

/-!
# The tau weighted Bombieri Vinogradov remainder for the prime difference sequence

Source: Wu 2004, Chen's double sieve, Goldbach's conjecture and the twin prime problem,
https://arxiv.org/pdf/0705.1652, page 38, the display before 10.3, with Lemma 2.3 on page 6.

The weighted sum over q coprime to N of tau(q) times the discrepancy
`|#{N - p : q divides N - p} - pi(N) / phi(q)|` is at most `K N / (log N)^3`.
The proof: Cauchy Schwarz against the unweighted Bombieri Vinogradov bound
`bvPi` of `LeanLab.PNTPort.BVMax`, the trivial bound `count <= N / q + 1`,
the prime number theorem with error term read off the q = 1 term of the same
Bombieri Vinogradov sum, and the classical divisor moment
`sum_{q <= Q} tau(q)^2 / phi(q) << (1 + log Q)^4`, which is the one LEAF.

AI wrote the Lean code. Binary Goldbach is open.
-/

noncomputable section
open Real Finset Filter Set
open scoped Classical Topology
namespace LeanLab.ChenDoubleSieve.Feed1122.S148
open LeanLab.ChenDoubleSieve.Task275 LeanLab.ChenDoubleSieve.Task348
open Wu04Functional (IsLinearSieve)

/-! ### Private helpers for the divisor moment leaf -/

private theorem inv_totient_mul {m n : ℕ} (h : m.Coprime n) :
    1 / ((m * n).totient : ℝ) = (1 / (m.totient : ℝ)) * (1 / (n.totient : ℝ)) := by
  rw [Nat.totient_mul h, Nat.cast_mul, one_div_mul_one_div]

/-- The reciprocal totient is multiplicative, so on a squarefree modulus the divisor sum
factorises. -/
private theorem sum_inv_totient_squarefree {m : ℕ} (hm : Squarefree m) :
    ∑ d ∈ m.divisors, 1 / (d.totient : ℝ) =
      ∏ p ∈ m.primeFactors, (1 + 1 / (p.totient : ℝ)) := by
  let g : ArithmeticFunction ℝ := ⟨fun n => 1 / (n.totient : ℝ), by simp⟩
  have hg : g.IsMultiplicative := by
    constructor
    · simp [g]
    · intro a b hab
      exact inv_totient_mul hab
  have h := hg.prodPrimeFactors_one_add_of_squarefree hm
  simpa [g] using h.symm

/-- For a prime, the reciprocal totient is `1 / (p - 1)`. -/
private theorem prod_inv_totient_prime {m : ℕ} (hm : Squarefree m) :
    ∏ p ∈ m.primeFactors, (1 + 1 / (p.totient : ℝ)) =
      ∏ p ∈ m.primeFactors, (1 + 1 / ((p : ℝ) - 1)) := by
  refine Finset.prod_congr rfl fun p hp => ?_
  have hp' := Nat.prime_of_mem_primeFactors hp
  rw [Nat.totient_prime hp', Nat.cast_sub hp'.one_lt.le, Nat.cast_one]

/-- Euler's product, in the form used below. -/
private theorem div_totient_eq_prod {n : ℕ} (hn : n ≠ 0) :
    (n : ℝ) / (n.totient : ℝ) = ∏ p ∈ n.primeFactors, (1 + 1 / ((p : ℝ) - 1)) := by
  have hQ : (∏ p ∈ n.primeFactors, ((p - 1 : ℕ) : ℝ))
      = ∏ p ∈ n.primeFactors, ((p : ℝ) - 1) := by
    refine Finset.prod_congr rfl fun p hp => ?_
    rw [Nat.cast_sub (Nat.prime_of_mem_primeFactors hp).one_lt.le, Nat.cast_one]
  have hcast : (n.totient : ℝ) * ∏ p ∈ n.primeFactors, (p : ℝ)
      = (n : ℝ) * ∏ p ∈ n.primeFactors, ((p : ℝ) - 1) := by
    have h2 : ((n.totient * ∏ p ∈ n.primeFactors, p : ℕ) : ℝ)
        = ((n * ∏ p ∈ n.primeFactors, (p - 1) : ℕ) : ℝ) := by
      rw [Nat.totient_mul_prod_primeFactors n]
    push_cast at h2
    rwa [hQ] at h2
  have hphi0 : (n.totient : ℝ) ≠ 0 := by
    have h := Nat.totient_pos.mpr (Nat.pos_of_ne_zero hn)
    positivity
  have hP0 : (∏ p ∈ n.primeFactors, (p : ℝ)) ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr fun p hp => ?_
    have := (Nat.prime_of_mem_primeFactors hp).pos
    positivity
  have hQ0 : (∏ p ∈ n.primeFactors, ((p : ℝ) - 1)) ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr fun p hp => ?_
    have hp2 : (1 : ℝ) < (p : ℝ) := by
      exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_lt
    linarith
  have hrhs : (∏ p ∈ n.primeFactors, (1 + 1 / ((p : ℝ) - 1)))
      = (∏ p ∈ n.primeFactors, (p : ℝ)) / (∏ p ∈ n.primeFactors, ((p : ℝ) - 1)) := by
    rw [← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun p hp => ?_
    have hp2 : (1 : ℝ) < (p : ℝ) := by
      exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_lt
    have hp1 : ((p : ℝ) - 1) ≠ 0 := by linarith
    rw [eq_div_iff hp1]
    field_simp
    ring
  rw [hrhs, div_eq_div_iff hphi0 hQ0]
  linarith [hcast]

/-- A product of distinct primes is squarefree. -/
private theorem squarefree_prod_of_primes (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime) :
    Squarefree (∏ p ∈ s, p) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    have ha' : a.Prime := hs a (Finset.mem_insert_self a s)
    have hs' : ∀ p ∈ s, p.Prime := fun p hp => hs p (Finset.mem_insert_of_mem hp)
    have hcop : a.Coprime (∏ p ∈ s, p) := by
      rw [ha'.coprime_iff_not_dvd]
      intro hdvd
      obtain ⟨b, hb, hdvd'⟩ := (ha'.prime).dvd_finsetProd_iff id |>.mp hdvd
      have hba : a = b := (Nat.prime_dvd_prime_iff_eq ha' (hs' b hb)).mp hdvd'
      exact ha (hba ▸ hb)
    have hsq : Squarefree (a * ∏ p ∈ s, p) :=
      (Nat.squarefree_mul hcop).mpr ⟨ha'.squarefree, ih hs'⟩
    simpa [Finset.prod_insert ha] using hsq

/-- `1 / φ n` as an average of `1 / φ d` over the squarefree divisors of `n`. -/
private theorem inv_totient_eq_sum_divisors_prod_primeFactors {n : ℕ} (hn : 1 ≤ n) :
    1 / (n.totient : ℝ) =
      (1 / (n : ℝ)) * ∑ d ∈ (n.primeFactors.prod id).divisors, 1 / (d.totient : ℝ) := by
  have hn0 : n ≠ 0 := by omega
  have hRsf : Squarefree (n.primeFactors.prod id) :=
    squarefree_prod_of_primes _ fun p hp => Nat.prime_of_mem_primeFactors hp
  have hRpf : (n.primeFactors.prod id).primeFactors = n.primeFactors :=
    Nat.primeFactors_prod fun p hp => Nat.prime_of_mem_primeFactors hp
  have hsum : ∑ d ∈ (n.primeFactors.prod id).divisors, 1 / (d.totient : ℝ)
      = ∏ p ∈ n.primeFactors, (1 + 1 / ((p : ℝ) - 1)) := by
    have h1 := (sum_inv_totient_squarefree hRsf).trans (prod_inv_totient_prime hRsf)
    rw [hRpf] at h1
    exact h1
  rw [hsum, ← div_totient_eq_prod hn0]
  have hn0' : (n : ℝ) ≠ 0 := by
    have := hn; positivity
  field_simp

/-- `Σ_{2 ≤ n ≤ M} 1/n² ≤ 1 - 1/M`. -/
private theorem sum_inv_sq_Icc_le (M : ℕ) (hM : 1 ≤ M) :
    ∑ n ∈ Finset.Icc 2 M, 1 / ((n : ℝ) ^ 2) ≤ 1 - 1 / (M : ℝ) := by
  induction M with
  | zero => omega
  | succ m ih =>
    rcases Nat.eq_zero_or_pos m with hm | hm
    · subst hm
      simp
    · have hm1 : 1 ≤ m := hm
      have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
      rw [Finset.sum_Icc_succ_top (by omega : 2 ≤ m + 1) (fun n => 1 / ((n : ℝ) ^ 2))]
      have hprev := ih hm1
      have hstep : 1 / (((m : ℝ) + 1) ^ 2) ≤ 1 / (m : ℝ) - 1 / ((m : ℝ) + 1) := by
        have h1 : (0 : ℝ) < (m : ℝ) + 1 := by linarith
        rw [div_sub_div _ _ hmpos.ne' h1.ne']
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith
      push_cast
      linarith

/-- The squarefree weight `τ(d)² / (φ(d) d)` as a product over the primes of `d`. -/
private theorem tau_sq_div_totient_mul_of_squarefree {d : ℕ} (hd : Squarefree d) :
    (d.divisors.card : ℝ) ^ 2 / ((d.totient : ℝ) * (d : ℝ)) =
      ∏ p ∈ d.primeFactors, 4 / (((p : ℝ) - 1) * (p : ℝ)) := by
  have hd0 : d ≠ 0 := hd.ne_zero
  have htau : (d.divisors.card : ℝ) = ∏ p ∈ d.primeFactors, (2 : ℝ) := by
    rw [Nat.card_divisors hd0]
    push_cast
    refine Finset.prod_congr rfl fun p hp => ?_
    have hpp := Nat.prime_of_mem_primeFactors hp
    rw [Nat.factorization_eq_one_of_squarefree hd hpp (Nat.dvd_of_mem_primeFactors hp)]
    norm_num
  have hdprod : (∏ p ∈ d.primeFactors, (p : ℝ)) = (d : ℝ) := by
    rw [← Nat.cast_prod, Nat.prod_primeFactors_of_squarefree hd]
  have hphi : (d.totient : ℝ) = ∏ p ∈ d.primeFactors, ((p : ℝ) - 1) := by
    have hfac := Nat.totient_mul_prod_primeFactors d
    have hcast : (d.totient : ℝ) * (d : ℝ)
        = (d : ℝ) * ∏ p ∈ d.primeFactors, ((p : ℝ) - 1) := by
      have h2 := congrArg (fun x : ℕ => (x : ℝ)) hfac
      push_cast at h2
      have hQ : (∏ p ∈ d.primeFactors, ((p - 1 : ℕ) : ℝ))
          = ∏ p ∈ d.primeFactors, ((p : ℝ) - 1) := by
        refine Finset.prod_congr rfl fun p hp => ?_
        rw [Nat.cast_sub (Nat.prime_of_mem_primeFactors hp).one_lt.le, Nat.cast_one]
      rw [hQ, hdprod] at h2
      exact h2
    have hdpos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hd0
    rw [mul_comm (d : ℝ)] at hcast
    exact mul_right_cancel₀ hdpos.ne' hcast
  have hdprod' : (d : ℝ) = ∏ p ∈ d.primeFactors, (p : ℝ) := hdprod.symm
  have h1 : (∏ p ∈ d.primeFactors, (2 : ℝ)) ^ 2 = ∏ p ∈ d.primeFactors, (4 : ℝ) := by
    rw [← Finset.prod_pow]
    exact Finset.prod_congr rfl fun p hp => by norm_num
  have h2 : (∏ p ∈ d.primeFactors, ((p : ℝ) - 1)) * (∏ p ∈ d.primeFactors, (p : ℝ))
      = ∏ p ∈ d.primeFactors, (((p : ℝ) - 1) * (p : ℝ)) := Finset.prod_mul_distrib.symm
  have h3 : (∏ p ∈ d.primeFactors, (4 : ℝ)) / (∏ p ∈ d.primeFactors, (((p : ℝ) - 1) * (p : ℝ)))
      = ∏ p ∈ d.primeFactors, 4 / (((p : ℝ) - 1) * (p : ℝ)) := (Finset.prod_div_distrib _ _).symm
  rw [htau, hphi, hdprod', h1, h2, h3]

private theorem sum_inv_sq_Icc_le_one (M : ℕ) :
    ∑ n ∈ Finset.Icc 2 M, 1 / ((n : ℝ) ^ 2) ≤ 1 := by
  rcases Nat.eq_zero_or_pos M with h | h
  · subst h
    simp
  · have h1 := sum_inv_sq_Icc_le M h
    have hM : (0 : ℝ) < (M : ℝ) := by exact_mod_cast h
    have h2 : (0 : ℝ) ≤ 1 / (M : ℝ) := by positivity
    linarith

/-- The per-prime weight is nonnegative. -/
private theorem lam_nonneg (p : ℕ) : (0 : ℝ) ≤ 4 / (((p : ℝ) - 1) * (p : ℝ)) := by
  rcases Nat.eq_zero_or_pos p with h | h
  · simp [h]
  · have hp : (0 : ℝ) ≤ (p : ℝ) := by positivity
    have hp1 : (0 : ℝ) ≤ (p : ℝ) - 1 := by
      have : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast h
      linarith
    positivity

/-- The squarefree weight sum is bounded uniformly in `Q`. -/
private theorem sum_squarefree_weight_le (Q : ℕ) :
    ∑ d ∈ (Finset.range (Q + 1)).filter Squarefree,
        (d.divisors.card : ℝ) ^ 2 / ((d.totient : ℝ) * (d : ℝ)) ≤ Real.exp 8 := by
  classical
  have hinj : ∀ d ∈ (Finset.range (Q + 1)).filter Squarefree,
      ∀ e ∈ (Finset.range (Q + 1)).filter Squarefree,
      d.primeFactors = e.primeFactors → d = e := by
    intro d hd e he h
    rw [← Nat.prod_primeFactors_of_squarefree (Finset.mem_filter.mp hd).2,
      ← Nat.prod_primeFactors_of_squarefree (Finset.mem_filter.mp he).2, h]
  have hsub : ((Finset.range (Q + 1)).filter Squarefree).image (fun d => d.primeFactors)
      ⊆ ((Finset.range (Q + 1)).filter Nat.Prime).powerset := by
    intro s hs
    rw [Finset.mem_image] at hs
    obtain ⟨d, hd, rfl⟩ := hs
    rw [Finset.mem_powerset]
    intro p hp
    rw [Finset.mem_filter, Finset.mem_range]
    have hdn : d ≤ Q := by
      have := (Finset.mem_filter.mp hd).1
      rw [Finset.mem_range] at this
      omega
    exact ⟨by have := Nat.le_of_mem_primeFactors hp; omega, Nat.prime_of_mem_primeFactors hp⟩
  have hnb : ∀ p ∈ (Finset.range (Q + 1)).filter Nat.Prime,
      4 / (((p : ℝ) - 1) * (p : ℝ)) ≤ 8 / (p : ℝ) ^ 2 := by
    intro p hp
    obtain ⟨-, hpp⟩ := Finset.mem_filter.mp hp
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hpp.two_le
    have h1 : (0 : ℝ) < (p : ℝ) := by linarith
    have h2 : (0 : ℝ) < (p : ℝ) - 1 := by linarith
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have hstep : ∏ p ∈ (Finset.range (Q + 1)).filter Nat.Prime,
        (1 + 4 / (((p : ℝ) - 1) * (p : ℝ))) ≤
      Real.exp (∑ p ∈ (Finset.range (Q + 1)).filter Nat.Prime, 8 / (p : ℝ) ^ 2) := by
    rw [Real.exp_sum]
    refine Finset.prod_le_prod₀ (fun p hp => by have := lam_nonneg p; linarith) fun p hp => ?_
    calc 1 + 4 / (((p : ℝ) - 1) * (p : ℝ)) ≤ Real.exp (4 / (((p : ℝ) - 1) * (p : ℝ))) := by
          linarith [Real.add_one_le_exp (4 / (((p : ℝ) - 1) * (p : ℝ)))]
      _ ≤ Real.exp (8 / (p : ℝ) ^ 2) := Real.exp_le_exp.mpr (hnb p hp)
  have hsum8 : ∑ p ∈ (Finset.range (Q + 1)).filter Nat.Prime, 8 / (p : ℝ) ^ 2 ≤ 8 := by
    have hsub2 : (Finset.range (Q + 1)).filter Nat.Prime ⊆ Finset.Icc 2 Q := by
      intro p hp
      obtain ⟨hp1, hp2⟩ := Finset.mem_filter.mp hp
      rw [Finset.mem_range] at hp1
      simp only [Finset.mem_Icc]
      exact ⟨hp2.two_le, by omega⟩
    calc ∑ p ∈ (Finset.range (Q + 1)).filter Nat.Prime, 8 / (p : ℝ) ^ 2
        ≤ ∑ p ∈ Finset.Icc 2 Q, 8 / (p : ℝ) ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub2 (fun p _ _ => by positivity)
      _ = 8 * ∑ p ∈ Finset.Icc 2 Q, 1 / (p : ℝ) ^ 2 := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun p hp => by rw [mul_one_div]
      _ ≤ 8 * 1 := by
          have h := sum_inv_sq_Icc_le_one Q
          nlinarith
      _ = 8 := by ring
  calc ∑ d ∈ (Finset.range (Q + 1)).filter Squarefree,
        (d.divisors.card : ℝ) ^ 2 / ((d.totient : ℝ) * (d : ℝ))
      = ∑ d ∈ (Finset.range (Q + 1)).filter Squarefree,
          ∏ p ∈ d.primeFactors, 4 / (((p : ℝ) - 1) * (p : ℝ)) :=
        Finset.sum_congr rfl fun d hd =>
          tau_sq_div_totient_mul_of_squarefree (Finset.mem_filter.mp hd).2
    _ = ∑ s ∈ ((Finset.range (Q + 1)).filter Squarefree).image (fun d : ℕ => d.primeFactors),
          ∏ p ∈ s, 4 / (((p : ℝ) - 1) * (p : ℝ)) := by
        refine (Finset.sum_image (f := fun s : Finset ℕ =>
          ∏ p ∈ s, (4 / (((p : ℝ) - 1) * (p : ℝ)))) ?_).symm
        exact hinj
    _ ≤ ∑ s ∈ ((Finset.range (Q + 1)).filter Nat.Prime).powerset,
          ∏ p ∈ s, 4 / (((p : ℝ) - 1) * (p : ℝ)) :=
        Finset.sum_le_sum_of_subset_of_nonneg
          (f := fun s : Finset ℕ => ∏ p ∈ s, (4 / (((p : ℝ) - 1) * (p : ℝ)))) hsub
          (fun s _ _ => Finset.prod_nonneg (fun p _ => lam_nonneg p))
    _ = ∏ p ∈ (Finset.range (Q + 1)).filter Nat.Prime,
          (1 + 4 / (((p : ℝ) - 1) * (p : ℝ))) := (Finset.prod_one_add _).symm
    _ ≤ Real.exp (∑ p ∈ (Finset.range (Q + 1)).filter Nat.Prime, 8 / (p : ℝ) ^ 2) := hstep
    _ ≤ Real.exp 8 := Real.exp_le_exp.mpr hsum8

/-- For a squarefree `d` and `n ≥ 1`, `d` divides the radical of `n` exactly when `d ∣ n`. -/
private theorem dvd_prod_primeFactors_iff {d n : ℕ} (hd : Squarefree d) (hn : 1 ≤ n) :
    d ∣ n.primeFactors.prod id ↔ d ∣ n := by
  constructor
  · intro h
    exact h.trans (Nat.prod_primeFactors_dvd n)
  · intro h
    rw [← Nat.prod_primeFactors_of_squarefree hd]
    have hn0 : n ≠ 0 := by omega
    refine Finset.prod_dvd_prod_of_subset _ _ _ fun p hp => ?_
    exact Nat.mem_primeFactors.mpr
      ⟨Nat.prime_of_mem_primeFactors hp, (Nat.dvd_of_mem_primeFactors hp).trans h, hn0⟩

/-- Reindexing multiples of `d` up to `Q` as `d * m` with `m ≤ Q / d`. -/
private theorem sum_filter_dvd_eq {Q d : ℕ} (hd : 1 ≤ d) (g : ℕ → ℝ) :
    ∑ n ∈ (Finset.Icc 1 Q).filter (fun n => d ∣ n), g n
      = ∑ m ∈ Finset.Icc 1 (Q / d), g (d * m) := by
  have hd0 : 0 < d := by omega
  have hset : (Finset.Icc 1 Q).filter (fun n => d ∣ n)
      = (Finset.Icc 1 (Q / d)).image (fun m => d * m) := by
    ext n
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image]
    constructor
    · rintro ⟨⟨h1, h2⟩, m, rfl⟩
      have hm1 : 1 ≤ m := by
        rcases Nat.eq_zero_or_pos m with h | h
        · subst h; simp at h1
        · exact h
      refine ⟨m, ⟨hm1, ?_⟩, rfl⟩
      exact (Nat.le_div_iff_mul_le hd0).mpr (by linarith [Nat.mul_comm d m])
    · rintro ⟨m, ⟨hm1, hm2⟩, rfl⟩
      refine ⟨⟨hm1.trans (Nat.le_mul_of_pos_left m hd0), ?_⟩, m, rfl⟩
      have := (Nat.le_div_iff_mul_le hd0).mp hm2
      rwa [Nat.mul_comm m d] at this
  rw [hset, Finset.sum_image]
  intro x hx y hy hxy
  exact Nat.mul_left_cancel hd0 hxy

/-- The squarefree weight is nonnegative. -/
private theorem weight_nonneg (d : ℕ) :
    (0 : ℝ) ≤ (d.divisors.card : ℝ) ^ 2 / ((d : ℝ) * (d.totient : ℝ)) := by
  rcases Nat.eq_zero_or_pos d with h | h
  · simp [h]
  · have hd : (0 : ℝ) < (d : ℝ) := by exact_mod_cast h
    have ht : (0 : ℝ) < (d.totient : ℝ) := by
      have := Nat.totient_pos.mpr h
      exact_mod_cast this
    positivity

/-- The divisor moment: `Σ_{q ≤ Q} τ(q)² / φ(q) ≪ (log Q)^4`. -/
private theorem tau_sq_div_totient_moment_aux :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ Q : ℕ,
      ∑ q ∈ Finset.Icc 1 Q, (q.divisors.card : ℝ) ^ 2 / (q.totient : ℝ) ≤
        K * (1 + Real.log Q) ^ 4 := by
  have hexp : (0 : ℝ) ≤ Real.exp 8 := (Real.exp_pos 8).le
  refine ⟨Real.exp 8, hexp, fun Q => ?_⟩
  rcases Nat.eq_zero_or_pos Q with hQ0 | hQ0
  · subst hQ0
    have hempty : Finset.Icc 1 0 = (∅ : Finset ℕ) := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro x hx
      simp only [Finset.mem_Icc] at hx
      omega
    rw [hempty]
    simp only [Finset.sum_empty, Nat.cast_zero, Real.log_zero, add_zero, one_pow, mul_one]
    exact hexp
  have hHn0 : (0 : ℝ) ≤ LeanLab.HeathBrown1985.Hn Q := LeanLab.HeathBrown1985.Hn_nonneg Q
  have hHnle : LeanLab.HeathBrown1985.Hn Q ≤ 1 + Real.log Q := LeanLab.HeathBrown1985.Hn_le Q
  have hmono : ∀ M ≤ Q, LeanLab.HeathBrown1985.Hn M ≤ LeanLab.HeathBrown1985.Hn Q := by
    intro M hM
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun x _ _ => by positivity)
    intro x hx
    rw [Finset.mem_Icc] at hx ⊢
    exact ⟨hx.1, hx.2.trans hM⟩
  have hmain : ∑ n ∈ Finset.Icc 1 Q, (n.divisors.card : ℝ) ^ 2 / (n.totient : ℝ)
      ≤ Real.exp 8 * LeanLab.HeathBrown1985.Hn Q ^ 4 := by
    have hpt : ∀ n ∈ Finset.Icc 1 Q,
        (n.divisors.card : ℝ) ^ 2 / (n.totient : ℝ)
          = ∑ d ∈ (n.primeFactors.prod id).divisors,
              (n.divisors.card : ℝ) ^ 2 / ((n : ℝ) * (d.totient : ℝ)) := by
      intro n hn
      have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
      calc (n.divisors.card : ℝ) ^ 2 / (n.totient : ℝ)
          = (n.divisors.card : ℝ) ^ 2 *
              ((1 / (n : ℝ)) * ∑ d ∈ (n.primeFactors.prod id).divisors, 1 / (d.totient : ℝ)) := by
            rw [div_eq_mul_inv, inv_eq_one_div,
              inv_totient_eq_sum_divisors_prod_primeFactors hn1]
        _ = ∑ d ∈ (n.primeFactors.prod id).divisors,
              (n.divisors.card : ℝ) ^ 2 / ((n : ℝ) * (d.totient : ℝ)) := by
            rw [← mul_assoc, Finset.mul_sum]
            refine Finset.sum_congr rfl fun d hd => ?_
            have hn0' : ((n : ℝ)) ≠ 0 := by
              have : (0:ℝ) < (n:ℝ) := by exact_mod_cast (by omega : 0 < n)
              positivity
            have hdd : 1 ≤ d := by
              rw [Nat.mem_divisors] at hd
              exact Nat.pos_of_dvd_of_pos hd.1 (by omega)
            have hd0' : ((d.totient : ℝ)) ≠ 0 := by
              have := Nat.totient_pos.mpr (by omega : 0 < d)
              positivity
            field_simp
    calc ∑ n ∈ Finset.Icc 1 Q, (n.divisors.card : ℝ) ^ 2 / (n.totient : ℝ)
        = ∑ n ∈ Finset.Icc 1 Q, ∑ d ∈ Finset.Icc 1 Q,
            (if d ∣ n.primeFactors.prod id then
              (n.divisors.card : ℝ) ^ 2 / ((n : ℝ) * (d.totient : ℝ)) else 0) := by
          refine Finset.sum_congr rfl fun n hn => ?_
          rw [hpt n hn]
          have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
          have hnQ : n ≤ Q := (Finset.mem_Icc.mp hn).2
          have hrn0 : 0 < n.primeFactors.prod id := by
            rcases Nat.eq_zero_or_pos (n.primeFactors.prod id) with h | h
            · exfalso
              have hdvd : (n.primeFactors.prod id) ∣ n := Nat.prod_primeFactors_dvd n
              rw [h] at hdvd
              exact absurd (Nat.eq_zero_of_zero_dvd hdvd) (by omega)
            · exact h
          have hrnQ : n.primeFactors.prod id ≤ Q :=
            Nat.le_trans (Nat.le_of_dvd (by omega) (Nat.prod_primeFactors_dvd n)) hnQ
          have hfe : (Finset.Icc 1 Q).filter (fun d => d ∣ n.primeFactors.prod id)
              = (n.primeFactors.prod id).divisors := by
            ext d
            rw [Finset.mem_filter, Finset.mem_Icc, Nat.mem_divisors]
            constructor
            · rintro ⟨⟨h1, h2⟩, hdvd⟩
              exact ⟨hdvd, by omega⟩
            · rintro ⟨hdvd, h0⟩
              exact ⟨⟨Nat.pos_of_dvd_of_pos hdvd hrn0, (Nat.le_of_dvd hrn0 hdvd).trans hrnQ⟩, hdvd⟩
          rw [← Finset.sum_filter, hfe]
      _ = ∑ d ∈ Finset.Icc 1 Q, ∑ n ∈ Finset.Icc 1 Q,
            (if d ∣ n.primeFactors.prod id then
              (n.divisors.card : ℝ) ^ 2 / ((n : ℝ) * (d.totient : ℝ)) else 0) := Finset.sum_comm
      _ = ∑ d ∈ (Finset.Icc 1 Q).filter Squarefree, ∑ n ∈ Finset.Icc 1 Q,
            (if d ∣ n.primeFactors.prod id then
              (n.divisors.card : ℝ) ^ 2 / ((n : ℝ) * (d.totient : ℝ)) else 0) := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun d hd => ?_
          by_cases hs : Squarefree d
          · rw [if_pos hs]
          · rw [if_neg hs]
            refine Finset.sum_eq_zero fun n hn => ?_
            rw [if_neg]
            intro hdvd
            exact hs ((squarefree_prod_of_primes n.primeFactors
              (fun p hp => Nat.prime_of_mem_primeFactors hp)).squarefree_of_dvd hdvd)
      _ ≤ ∑ d ∈ (Finset.Icc 1 Q).filter Squarefree,
            ((d.divisors.card : ℝ) ^ 2 / ((d : ℝ) * (d.totient : ℝ))) *
              LeanLab.HeathBrown1985.Hn Q ^ 4 := by
          refine Finset.sum_le_sum fun d hd => ?_
          obtain ⟨hdS, hdsq⟩ := Finset.mem_filter.mp hd
          obtain ⟨hd1, hdQ⟩ := Finset.mem_Icc.mp hdS
          have hflt : (Finset.Icc 1 Q).filter (fun n => d ∣ n.primeFactors.prod id)
              = (Finset.Icc 1 Q).filter (fun n => d ∣ n) := by
            refine Finset.filter_congr fun n hn => ?_
            exact dvd_prod_primeFactors_iff hdsq (Finset.mem_Icc.mp hn).1
          rw [← Finset.sum_filter, hflt, sum_filter_dvd_eq hd1]
          have hw0 : (0 : ℝ) ≤ (d.divisors.card : ℝ) ^ 2 / ((d : ℝ) * (d.totient : ℝ)) :=
            weight_nonneg d
          calc ∑ m ∈ Finset.Icc 1 (Q / d),
                ((d * m).divisors.card : ℝ) ^ 2 / (((d * m : ℕ) : ℝ) * (d.totient : ℝ))
              ≤ ∑ m ∈ Finset.Icc 1 (Q / d),
                ((d.divisors.card : ℝ) ^ 2 / ((d : ℝ) * (d.totient : ℝ))) *
                  ((m.divisors.card : ℝ) ^ 2 / (m : ℝ)) := by
                refine Finset.sum_le_sum fun m hm => ?_
                have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
                have hcard : (((d * m).divisors.card : ℝ))
                    ≤ (d.divisors.card : ℝ) * (m.divisors.card : ℝ) := by
                  have := LeanLab.HeathBrown1985.card_divisors_mul_le d m
                  exact_mod_cast this
                have hsq : (((d * m).divisors.card : ℝ)) ^ 2
                    ≤ ((d.divisors.card : ℝ) * (m.divisors.card : ℝ)) ^ 2 :=
                  pow_le_pow_left₀ (by positivity) hcard 2
                have hdm : (0 : ℝ) < ((d * m) : ℝ) := by
                  have : 0 < d * m := Nat.mul_pos (by omega) (by omega)
                  exact_mod_cast this
                have ht : (0 : ℝ) < (d.totient : ℝ) := by
                  have := Nat.totient_pos.mpr (by omega : 0 < d)
                  exact_mod_cast this
                have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm1
                have hden : (0 : ℝ) < ((d * m : ℕ) : ℝ) * (d.totient : ℝ) := by
                  have : (0:ℝ) < ((d * m : ℕ) : ℝ) := by
                    have : 0 < d * m := Nat.mul_pos (by omega) (by omega)
                    exact_mod_cast this
                  positivity
                calc ((d * m).divisors.card : ℝ) ^ 2 / (((d * m : ℕ) : ℝ) * (d.totient : ℝ))
                    ≤ ((d.divisors.card : ℝ) * (m.divisors.card : ℝ)) ^ 2 /
                        (((d * m : ℕ) : ℝ) * (d.totient : ℝ)) :=
                      div_le_div_of_nonneg_right hsq hden.le
                  _ = ((d.divisors.card : ℝ) ^ 2 / ((d : ℝ) * (d.totient : ℝ))) *
                        ((m.divisors.card : ℝ) ^ 2 / (m : ℝ)) := by
                      push_cast
                      field_simp
            _ = ((d.divisors.card : ℝ) ^ 2 / ((d : ℝ) * (d.totient : ℝ))) *
                  ∑ m ∈ Finset.Icc 1 (Q / d), (m.divisors.card : ℝ) ^ 2 / (m : ℝ) := by
                rw [Finset.mul_sum]
            _ ≤ ((d.divisors.card : ℝ) ^ 2 / ((d : ℝ) * (d.totient : ℝ))) *
                  LeanLab.HeathBrown1985.Hn (Q / d) ^ 4 := by
                refine mul_le_mul_of_nonneg_left
                  (LeanLab.HeathBrown1985.sum_sq_divisors_div_le (Q / d)) hw0
            _ ≤ ((d.divisors.card : ℝ) ^ 2 / ((d : ℝ) * (d.totient : ℝ))) *
                  LeanLab.HeathBrown1985.Hn Q ^ 4 := by
                refine mul_le_mul_of_nonneg_left ?_ hw0
                exact pow_le_pow_left₀ (LeanLab.HeathBrown1985.Hn_nonneg _)
                  (hmono (Q / d) (Nat.div_le_self Q d)) 4
      _ = (∑ d ∈ (Finset.Icc 1 Q).filter Squarefree,
            (d.divisors.card : ℝ) ^ 2 / ((d : ℝ) * (d.totient : ℝ))) *
              LeanLab.HeathBrown1985.Hn Q ^ 4 := by
          rw [Finset.sum_mul]
      _ ≤ Real.exp 8 * LeanLab.HeathBrown1985.Hn Q ^ 4 := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          have h2 : ∑ d ∈ (Finset.range (Q + 1)).filter Squarefree,
              (d.divisors.card : ℝ) ^ 2 / ((d : ℝ) * (d.totient : ℝ)) ≤ Real.exp 8 := by
            simpa [mul_comm] using sum_squarefree_weight_le Q
          refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_) h2
          · intro d hd
            obtain ⟨hdS, hdsq⟩ := Finset.mem_filter.mp hd
            obtain ⟨hd1, hdQ⟩ := Finset.mem_Icc.mp hdS
            rw [Finset.mem_filter, Finset.mem_range]
            exact ⟨by omega, hdsq⟩
          · intro d hd _
            exact weight_nonneg d
  calc ∑ q ∈ Finset.Icc 1 Q, (q.divisors.card : ℝ) ^ 2 / (q.totient : ℝ)
      ≤ Real.exp 8 * LeanLab.HeathBrown1985.Hn Q ^ 4 := hmain
    _ ≤ Real.exp 8 * (1 + Real.log Q) ^ 4 := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact pow_le_pow_left₀ hHn0 hHnle 4

/-- LEAF: classical divisor moment, sum over q at most Q of tau(q)^2 / phi(q) is O((1 + log Q)^4),
used in Wu 2004 page 38 to pass from Lemma 2.3 to the tau weighted remainder. MEDIUM -/
theorem leaf_tau_sq_div_totient_moment :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ Q : ℕ,
      ∑ q ∈ Finset.Icc 1 Q, (q.divisors.card : ℝ) ^ 2 / (q.totient : ℝ) ≤
        K * (1 + Real.log Q) ^ 4 := by
  exact tau_sq_div_totient_moment_aux

/-- Number of elements of `primeSequence N` divisible by `q` is at most `N / q + 1`. -/
private theorem card_filter_dvd_le (N q : ℕ) (hq : 1 ≤ q) :
    (((primeSequence N).filter (fun a => q ∣ a)).card : ℝ) ≤ (N : ℝ) / q + 1 := by
  have hsub : (primeSequence N).filter (fun a => q ∣ a) ⊆
      insert 0 ((Finset.Ioc 0 N).filter (fun a => q ∣ a)) := by
    intro a ha
    simp only [primeSequence, Finset.mem_filter, Finset.mem_image, Finset.mem_range] at ha
    obtain ⟨⟨p, ⟨hp, _⟩, rfl⟩, hd⟩ := ha
    rcases Nat.eq_zero_or_pos (N - p) with h0 | h0
    · rw [h0]; exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem (by simp only [Finset.mem_filter, Finset.mem_Ioc]; exact ⟨⟨h0, by omega⟩, hd⟩)
  have h1 := Finset.card_le_card hsub
  have h2 := Finset.card_insert_le 0 ((Finset.Ioc 0 N).filter (fun a => q ∣ a))
  rw [Nat.Ioc_filter_dvd_card_eq_div] at h2
  have h3 : (((N / q : ℕ)) : ℝ) ≤ (N : ℝ) / q := Nat.cast_div_le
  have h4 : (((primeSequence N).filter (fun a => q ∣ a)).card : ℝ) ≤ ((N / q : ℕ) : ℝ) + 1 := by
    exact_mod_cast h1.trans h2
  linarith

/-- The count of `primeSequence N` is the prime count. -/
private theorem card_primeSequence (N : ℕ) :
    (primeSequence N).card = ((Finset.range (N + 1)).filter Nat.Prime).card := by
  unfold primeSequence
  apply Finset.card_image_of_injOn
  intro a ha b hb h
  simp only [Finset.coe_filter, Finset.mem_range, Set.mem_setOf_eq] at ha hb
  simp only at h
  omega

/-- Final arithmetic: from Cauchy Schwarz. -/
private theorem final_arith (X a b α β n L : ℝ) (hX : 0 ≤ X) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hn : 0 ≤ n) (hL : 1 ≤ L)
    (hXab : X ^ 2 ≤ a * b) (haα : a ≤ α * n / L ^ 10) (hbβ : b ≤ β * n * L ^ 4) :
    X ≤ (Real.sqrt (α * β) + 1) * n / L ^ 3 := by
  have hL0 : 0 < L := by linarith
  have hL3 : 0 < L ^ 3 := by positivity
  have hab : a * b ≤ (α * n / L ^ 10) * (β * n * L ^ 4) :=
    mul_le_mul haα hbβ hb (by positivity)
  have heq : (α * n / L ^ 10) * (β * n * L ^ 4) = (Real.sqrt (α * β) * n / L ^ 3) ^ 2 := by
    rw [div_pow, mul_pow, Real.sq_sqrt (mul_nonneg hα hβ)]
    field_simp
  have hsq : X ^ 2 ≤ (Real.sqrt (α * β) * n / L ^ 3) ^ 2 := by linarith
  have hX' : X ≤ Real.sqrt (α * β) * n / L ^ 3 :=
    le_of_pow_le_pow_left₀ two_ne_zero (by positivity) hsq
  have : Real.sqrt (α * β) * n / L ^ 3 ≤ (Real.sqrt (α * β) + 1) * n / L ^ 3 := by
    apply div_le_div_of_nonneg_right _ hL3.le
    nlinarith
  linarith

/-- Assembly: Cauchy Schwarz from an unweighted Bombieri Vinogradov bound with main term `Lf N`.
Wu 2004 page 38, display before 10.3. -/
private theorem weighted_of_bv (Lf : ℕ → ℝ)
    (hbv : ∀ A : ℝ, 0 < A → ∃ B : ℝ, 0 < B ∧ ∃ K : ℝ, ∀ N : ℕ, 2 ≤ N →
      ∑ d ∈ (Finset.Icc 1 ⌊Real.sqrt N / Real.log N ^ B⌋₊).filter
          (fun d => Nat.Coprime N d),
        |((((primeSequence N).filter (fun m => d ∣ m)).card : ℕ) : ℝ) -
          Lf N / (d.totient : ℝ)| ≤ K * N / Real.log N ^ A) :
    ∃ B : ℝ, 0 < B ∧ ∃ K : ℝ, 0 < K ∧ ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N →
        ∑ q ∈ (Finset.range ⌈(N : ℝ) ^ (1 / 2 : ℝ) / (log N) ^ B⌉₊).filter
            (fun q => q.Coprime N),
          (q.divisors.card : ℝ) *
            |(((primeSequence N).filter (fun a => q ∣ a)).card : ℝ) -
              (((Finset.range (N + 1)).filter Nat.Prime).card : ℝ) / (q.totient : ℝ)| ≤
          K * N / (log N) ^ 3 := by
  obtain ⟨B, hB, K, hK⟩ := hbv 14 (by norm_num)
  obtain ⟨Km, hKm0, hKm⟩ := leaf_tau_sq_div_totient_moment
  set K' := max K 0 with hK'
  have hK'0 : 0 ≤ K' := le_max_right _ _
  set α := K' * (1 + 16 * Km) with hα
  set β := 64 * Km with hβ
  refine ⟨B, hB, Real.sqrt (α * β) + 1, by positivity, 3, fun N hN => ?_⟩
  have hN2 : 2 ≤ N := by omega
  have hNr : (3 : ℝ) ≤ N := by exact_mod_cast hN
  have hL : 1 ≤ Real.log N := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    have := Real.exp_one_lt_d9
    linarith
  set L := Real.log N with hLdef
  set P : ℝ := (((Finset.range (N + 1)).filter Nat.Prime).card : ℝ) with hP
  set M := ⌊Real.sqrt N / L ^ B⌋₊ with hM
  set S := (Finset.Icc 1 M).filter (fun d => Nat.Coprime N d) with hS
  set c : ℕ → ℝ := fun q => (((primeSequence N).filter (fun a => q ∣ a)).card : ℝ) with hc
  -- step 1: the target range is inside S
  have hsub : (Finset.range ⌈(N : ℝ) ^ (1 / 2 : ℝ) / L ^ B⌉₊).filter
      (fun q => q.Coprime N) ⊆ S := by
    intro q hq
    simp only [Finset.mem_filter, Finset.mem_range] at hq
    obtain ⟨hq1, hq2⟩ := hq
    have hq0 : q ≠ 0 := by
      rintro rfl
      rw [Nat.coprime_zero_left] at hq2
      omega
    have hlt : (q : ℝ) < (N : ℝ) ^ (1 / 2 : ℝ) / L ^ B := Nat.lt_ceil.mp hq1
    rw [← Real.sqrt_eq_rpow] at hlt
    simp only [hS, Finset.mem_filter, Finset.mem_Icc]
    exact ⟨⟨Nat.one_le_iff_ne_zero.mpr hq0, Nat.le_floor hlt.le⟩, hq2.symm⟩
  have hstep1 := Finset.sum_le_sum_of_subset_of_nonneg hsub
    (f := fun q => (q.divisors.card : ℝ) * |c q - P / (q.totient : ℝ)|)
    (fun q _ _ => mul_nonneg (Nat.cast_nonneg _) (abs_nonneg _))
  refine le_trans hstep1 ?_
  have hL3 : 0 < L ^ 3 := by positivity
  rcases Nat.eq_zero_or_pos M with hM0 | hM0
  · have : S = ∅ := by
      rw [hS, hM0]; rfl
    rw [this, Finset.sum_empty]
    positivity
  have hLB : 1 ≤ L ^ B := Real.one_le_rpow hL hB.le
  have hMN : (M : ℝ) ≤ N := by
    have h1 : (M : ℝ) ≤ Real.sqrt N / L ^ B := Nat.floor_le (by positivity)
    have h2 : Real.sqrt N / L ^ B ≤ Real.sqrt N := div_le_self (Real.sqrt_nonneg _) hLB
    have h3 : Real.sqrt N ≤ N := by
      rw [Real.sqrt_le_iff]; constructor <;> nlinarith
    linarith
  have hqS : ∀ q ∈ S, 1 ≤ q ∧ (q : ℝ) ≤ N := by
    intro q hq
    simp only [hS, Finset.mem_filter, Finset.mem_Icc] at hq
    refine ⟨hq.1.1, ?_⟩
    have : (q : ℝ) ≤ M := by exact_mod_cast hq.1.2
    linarith
  have hphi : ∀ q ∈ S, 0 < (q.totient : ℝ) := by
    intro q hq
    exact_mod_cast Nat.totient_pos.mpr (hqS q hq).1
  have hbvN := hK N hN2
  have h14 : L ^ (14 : ℝ) = L ^ (14 : ℕ) := by
    rw [← Real.rpow_natCast]; norm_num
  set T := K' * N / L ^ (14 : ℕ) with hT
  have hT0 : 0 ≤ T := by positivity
  have hD : ∑ q ∈ S, |c q - Lf N / (q.totient : ℝ)| ≤ T := by
    have : K * N / L ^ (14 : ℝ) ≤ T := by
      rw [h14, hT]
      apply div_le_div_of_nonneg_right _ (by positivity)
      exact mul_le_mul_of_nonneg_right (le_max_left _ _) (Nat.cast_nonneg _)
    exact le_trans hbvN this
  have h1S : 1 ∈ S := by
    simp only [hS, Finset.mem_filter, Finset.mem_Icc]
    exact ⟨⟨le_rfl, hM0⟩, Nat.coprime_one_right _⟩
  have herr : |P - Lf N| ≤ T := by
    have h1 := Finset.single_le_sum (f := fun q => |c q - Lf N / (q.totient : ℝ)|)
      (fun q _ => abs_nonneg _) h1S
    have hc1 : c 1 = P := by
      simp only [hc, Nat.one_dvd, Finset.filter_true]
      rw [card_primeSequence]
    simp only [hc1, Nat.totient_one, Nat.cast_one, div_one] at h1
    linarith
  have hmomS : ∑ q ∈ S, (q.divisors.card : ℝ) ^ 2 / (q.totient : ℝ) ≤ 16 * Km * L ^ 4 := by
    have h1 : ∑ q ∈ S, (q.divisors.card : ℝ) ^ 2 / (q.totient : ℝ) ≤
        ∑ q ∈ Finset.Icc 1 M, (q.divisors.card : ℝ) ^ 2 / (q.totient : ℝ) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        (fun q _ _ => div_nonneg (sq_nonneg _) (Nat.cast_nonneg _))
    have h2 := hKm M
    have hlogM : Real.log M ≤ L := Real.log_le_log (by exact_mod_cast hM0) hMN
    have hlogM0 : 0 ≤ Real.log M := Real.log_nonneg (by exact_mod_cast hM0)
    have h3 : (1 + Real.log M) ^ 4 ≤ (2 * L) ^ 4 := by
      apply pow_le_pow_left₀ (by linarith); linarith
    have h4 : Km * (1 + Real.log M) ^ 4 ≤ 16 * Km * L ^ 4 := by
      have := mul_le_mul_of_nonneg_left h3 hKm0
      nlinarith
    linarith
  have hinv : ∑ q ∈ S, 1 / (q.totient : ℝ) ≤ 16 * Km * L ^ 4 := by
    refine le_trans (Finset.sum_le_sum fun q hq => ?_) hmomS
    apply div_le_div_of_nonneg_right _ (hphi q hq).le
    have : (1 : ℝ) ≤ q.divisors.card := by
      exact_mod_cast Finset.card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr (by have := (hqS q hq).1; omega)⟩
    nlinarith
  have hE1 : ∀ q ∈ S, |c q - P / (q.totient : ℝ)| ≤
      |c q - Lf N / (q.totient : ℝ)| + |P - Lf N| * (1 / (q.totient : ℝ)) := by
    intro q hq
    have hp := hphi q hq
    have : c q - P / (q.totient : ℝ) = (c q - Lf N / (q.totient : ℝ)) - (P - Lf N) / (q.totient : ℝ) := by
      field_simp; ring
    rw [this]
    refine (abs_sub _ _).trans (le_of_eq ?_)
    rw [abs_div, abs_of_pos hp]; ring
  have hE2 : ∀ q ∈ S, |c q - P / (q.totient : ℝ)| ≤ 4 * N * (1 / (q.totient : ℝ)) := by
    intro q hq
    have hp := hphi q hq
    obtain ⟨hq1, hqN⟩ := hqS q hq
    have hq0 : (0 : ℝ) < q := by exact_mod_cast hq1
    have htq : (q.totient : ℝ) ≤ q := by exact_mod_cast Nat.totient_le q
    have hc1 : c q ≤ N / q + 1 := card_filter_dvd_le N q hq1
    have hc0 : 0 ≤ c q := Nat.cast_nonneg _
    have hPle : P ≤ N + 1 := by
      have : ((Finset.range (N + 1)).filter Nat.Prime).card ≤ N + 1 :=
        (Finset.card_filter_le _ _).trans (by simp)
      simp only [hP]; exact_mod_cast this
    have hP0 : 0 ≤ P := Nat.cast_nonneg _
    have hNq : (N : ℝ) / q ≤ N / q.totient := div_le_div_of_nonneg_left (by positivity) hp htq
    have h1q : (1 : ℝ) ≤ N / q.totient := by rw [le_div_iff₀ hp]; linarith
    have hPq : P / q.totient ≤ 2 * (N / q.totient) := by
      rw [← mul_div_assoc]; apply div_le_div_of_nonneg_right _ hp.le; linarith
    have hPq0 : 0 ≤ P / q.totient := div_nonneg hP0 hp.le
    rw [abs_le]
    constructor
    · have : 4 * (N : ℝ) * (1 / q.totient) = 4 * (N / q.totient) := by ring
      rw [this]; linarith
    · have : 4 * (N : ℝ) * (1 / q.totient) = 4 * (N / q.totient) := by ring
      rw [this]; linarith
  -- sums
  have hsumE : ∑ q ∈ S, |c q - P / (q.totient : ℝ)| ≤ α * N / L ^ 10 := by
    have h1 : ∑ q ∈ S, |c q - P / (q.totient : ℝ)| ≤
        ∑ q ∈ S, |c q - Lf N / (q.totient : ℝ)| + |P - Lf N| * ∑ q ∈ S, 1 / (q.totient : ℝ) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_le_sum hE1
    have h2 : |P - Lf N| * ∑ q ∈ S, 1 / (q.totient : ℝ) ≤ T * (16 * Km * L ^ 4) :=
      mul_le_mul herr hinv (Finset.sum_nonneg fun q hq => (one_div_pos.mpr (hphi q hq)).le) hT0
    have h3 : T + T * (16 * Km * L ^ 4) ≤ α * N / L ^ 10 := by
      have hL4 : 1 ≤ L ^ 4 := one_le_pow₀ hL
      have hL0 : 0 < L := by linarith
      have e1 : T = K' * N / L ^ 10 * (1 / L ^ 4) := by
        rw [hT]; field_simp
      rw [e1, hα]
      have hX : 0 ≤ K' * N / L ^ 10 := by positivity
      have hinvL : 1 / L ^ 4 ≤ 1 := by rw [div_le_one (by positivity)]; exact hL4
      have : K' * N / L ^ 10 * (1 / L ^ 4) * (16 * Km * L ^ 4) = K' * N / L ^ 10 * (16 * Km) := by
        field_simp
      rw [this]
      have : K' * ↑N / L ^ 10 * (1 / L ^ 4) ≤ K' * N / L ^ 10 := by
        nlinarith [mul_le_mul_of_nonneg_left hinvL hX]
      have e2 : K' * (1 + 16 * Km) * N / L ^ 10 = K' * N / L ^ 10 + K' * N / L ^ 10 * (16 * Km) := by
        ring
      rw [e2]; linarith
    linarith
  have hsumE2 : ∑ q ∈ S, (q.divisors.card : ℝ) ^ 2 * |c q - P / (q.totient : ℝ)| ≤ β * N * L ^ 4 := by
    have h1 : ∑ q ∈ S, (q.divisors.card : ℝ) ^ 2 * |c q - P / (q.totient : ℝ)| ≤
        ∑ q ∈ S, 4 * N * ((q.divisors.card : ℝ) ^ 2 / (q.totient : ℝ)) := by
      refine Finset.sum_le_sum fun q hq => ?_
      have := mul_le_mul_of_nonneg_left (hE2 q hq) (sq_nonneg (q.divisors.card : ℝ))
      calc _ ≤ _ := this
        _ = _ := by ring
    rw [← Finset.mul_sum] at h1
    have h2 := mul_le_mul_of_nonneg_left hmomS (by positivity : (0 : ℝ) ≤ 4 * N)
    rw [hβ]; nlinarith
  have hCS : (∑ q ∈ S, (q.divisors.card : ℝ) * |c q - P / (q.totient : ℝ)|) ^ 2 ≤
      (∑ q ∈ S, |c q - P / (q.totient : ℝ)|) *
        ∑ q ∈ S, (q.divisors.card : ℝ) ^ 2 * |c q - P / (q.totient : ℝ)| := by
    apply Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul
    · intro q _; exact abs_nonneg _
    · intro q _; exact mul_nonneg (sq_nonneg _) (abs_nonneg _)
    · intro q _; exact le_of_eq (by ring)
  exact final_arith _ _ _ α β N L
    (Finset.sum_nonneg fun q _ => mul_nonneg (Nat.cast_nonneg _) (abs_nonneg _))
    (Finset.sum_nonneg fun q _ => abs_nonneg _)
    (Finset.sum_nonneg fun q _ => mul_nonneg (sq_nonneg _) (abs_nonneg _))
    (by positivity) (by positivity) (Nat.cast_nonneg _) hL hCS hsumE hsumE2

section BVCopy
open LeanLab.PNTPort.BVMax

/-- Copied from `LeanLab/ChenDoubleSieve/Decomp363b.lean`, where it is private:
the sieve remainder of `primeSequence N` at modulus `d` is `pi(N; d, N)`. -/
private theorem card_dvd_primeSequence_S148 (N d : ℕ) (hd : 1 ≤ d) :
    (((primeSequence N).filter (fun m => d ∣ m)).card : ℝ) = piN N d N := by
  unfold primeSequence piN
  rw [filter_image, card_image_of_injOn]
  · congr 2
    ext p
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc, Function.comp]
    constructor
    · rintro ⟨⟨hp, hpr⟩, hdvd⟩
      exact ⟨⟨hpr.one_lt.le, by omega⟩, ((Nat.modEq_iff_dvd' (by omega)).mpr hdvd), hpr⟩
    · rintro ⟨⟨h1, h2⟩, hmod, hpr⟩
      exact ⟨⟨by omega, hpr⟩, (Nat.modEq_iff_dvd' (by omega)).mp hmod⟩
  · intro a ha b hb he
    simp only [Finset.coe_filter, Finset.mem_filter, Finset.mem_range, Set.mem_ofPred_eq] at ha hb
    simp only at he
    omega

/-- Copied from `LeanLab/ChenDoubleSieve/Decomp363b.lean`, where it is private:
Bombieri Vinogradov for the difference sequence `{N - p : p <= N prime}`,
unconditional through `bvPi`. -/
private theorem bvPrimeSequence_S148 (A : ℝ) (hA : 0 < A) :
    ∃ B : ℝ, 0 < B ∧ ∃ K : ℝ, ∀ N : ℕ, 2 ≤ N →
      ∑ d ∈ (Finset.Icc 1 ⌊Real.sqrt N / Real.log N ^ B⌋₊).filter
          (fun d => Nat.Coprime N d),
        |((((primeSequence N).filter (fun m => d ∣ m)).card : ℕ) : ℝ) -
          liD (N : ℝ) / (d.totient : ℝ)| ≤ K * N / Real.log N ^ A := by
  obtain ⟨B, hB, K, hK⟩ := bvPi A hA
  refine ⟨B, hB, K, fun N hN => ?_⟩
  have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
  set a : ℕ → ℕ := fun d => if Nat.Coprime N d then N else 1 with ha
  have hacop : ∀ d, Nat.Coprime (a d) d := by
    intro d; simp only [ha]; split_ifs with h
    · exact h
    · exact Nat.coprime_one_left d
  have hbv := hK N hN2 a hacop (fun _ => (N : ℝ)) (fun _ => ⟨by positivity, le_rfl⟩)
  refine le_trans ?_ hbv
  have hEq : ∀ d ∈ (Finset.Icc 1 ⌊Real.sqrt N / Real.log N ^ B⌋₊).filter
        (fun d => Nat.Coprime N d),
      |((((primeSequence N).filter (fun m => d ∣ m)).card : ℕ) : ℝ) -
          liD (N : ℝ) / (d.totient : ℝ)|
        = |piAP (N : ℝ) d (a d) - liD (N : ℝ) / (d.totient : ℝ)| := by
    intro d hd
    rw [mem_filter] at hd
    have had : a d = N := by simp only [ha]; rw [if_pos hd.2]
    rw [had, card_dvd_primeSequence_S148 N d (by rw [Finset.mem_Icc] at hd; omega)]
    simp only [piAP, Nat.floor_natCast]
  calc ∑ d ∈ (Finset.Icc 1 ⌊Real.sqrt N / Real.log N ^ B⌋₊).filter
          (fun d => Nat.Coprime N d),
        |((((primeSequence N).filter (fun m => d ∣ m)).card : ℕ) : ℝ) -
            liD (N : ℝ) / (d.totient : ℝ)|
      = ∑ d ∈ (Finset.Icc 1 ⌊Real.sqrt N / Real.log N ^ B⌋₊).filter
          (fun d => Nat.Coprime N d),
        |piAP (N : ℝ) d (a d) - liD (N : ℝ) / (d.totient : ℝ)| :=
        sum_congr rfl hEq
    _ ≤ ∑ d ∈ Finset.Icc 1 ⌊Real.sqrt N / Real.log N ^ B⌋₊,
        |piAP (N : ℝ) d (a d) - liD (N : ℝ) / (d.totient : ℝ)| :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => abs_nonneg _)

end BVCopy

/-- Wu 2004 page 38, display before 10.3, from Lemma 2.3: the tau weighted
Bombieri Vinogradov remainder with main term pi(N) / phi(q). -/
theorem leaf_bv_weighted_pi_proved :
    ∃ B : ℝ, 0 < B ∧ ∃ K : ℝ, 0 < K ∧ ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N →
      ∑ q ∈ (Finset.range ⌈(N : ℝ) ^ (1 / 2 : ℝ) / (log N) ^ B⌉₊).filter
          (fun q => q.Coprime N),
        (q.divisors.card : ℝ) *
          |(((primeSequence N).filter (fun a => q ∣ a)).card : ℝ) -
            (((Finset.range (N + 1)).filter Nat.Prime).card : ℝ) / (q.totient : ℝ)| ≤
        K * N / (log N) ^ 3 :=
  weighted_of_bv (fun N => LeanLab.PNTPort.BVMax.liD (N : ℝ)) bvPrimeSequence_S148

end LeanLab.ChenDoubleSieve.Feed1122.S148
