import LeanLab.OpenProblems.SPLIT_route_euler_positive_density
import LeanLab.PNTPort.LargeSieve.MontgomeryTwin

/-!
# Feed1122 split of `route_euler_positive_density` (OpenProblems, State1612), repaired

`SPLIT_route_euler_positive_density.lean` assembles `route_euler_positive_density` from five
leaves, but its LEAF 3, `leaf_second_moment_card`, quantifies over every `R` with the right zero
set and is false; `Feed1122SPLIT_route_euler_positive_densityFalse.lean` on the sibling branch
`claude/OpenProblems-feed1122-SPLIT_route_euler_positive_density` of this burst refutes it in
Lean with `R n = n` on representable `n`.

This file repairs the route as `leaf_first_moment_card` was repaired, by pinning `R` with `hRdef`
to the triangular count of LEAF 1, the number of `k` with `4n + 1 - 2k(k+1)` prime, and it splits
the repaired second moment further.  Writing `R ^ 2 = R (R - 1) + R`:

* the diagonal, the sum of `R` over the representable `n ≤ X`, is PROVED here at most
  `X ^ 2 / (log X) ^ 2`, from `R n ≤ sqrt (2n) + 1` and `(log X) ^ 2 * sqrt X = o(X)`;
* the off diagonal, the sum of `R (R - 1)`, a count of ordered pairs `k ≠ l` with both
  `4n + 1 - 2k(k+1)` and `4n + 1 - 2l(l+1)` prime, is the one LEAF, class HARD.

The assembly reuses the proved LEAF 1, LEAF 2, LEAF 4 and LEAF 5 of the existing split; LEAF 2,
`leaf_first_moment_card`, is sorry free.  So `route_euler_positive_density` now rests on the single
off diagonal leaf below.  No definition is introduced.  AI wrote the Lean code.  Binary Goldbach
is open.
-/

namespace LeanLab.OpenProblems.State1612

open LeanLab
open scoped Classical

/-- The triangular count is at most `sqrt (2n) + 1`: a prime difference forces `2k(k+1) < 4n`. -/
private lemma tri_count_le (n : ℕ) :
    ((Finset.range (4 * n + 2)).filter
        (fun k => (4 * n + 1 - 2 * k * (k + 1)).Prime)).card ≤ Nat.sqrt (2 * n) + 1 := by
  calc _ ≤ (Finset.range (Nat.sqrt (2 * n) + 1)).card := by
        apply Finset.card_le_card
        intro k hk
        rw [Finset.mem_filter] at hk
        rw [Finset.mem_range, Nat.lt_succ_iff]
        have h2 := hk.2.two_le
        apply Nat.le_sqrt.mpr
        have : 2 * k * (k + 1) ≤ 4 * n := by omega
        nlinarith
    _ = Nat.sqrt (2 * n) + 1 := Finset.card_range _

/-- `(log X) ^ 2 * (sqrt (2X) + 1) ≤ X` for all large `X`, from `log X = o(X ^ (1/4))`. -/
private lemma log_sq_mul_le :
    ∀ᶠ X : ℕ in Filter.atTop,
      Real.log (X : ℝ) ^ 2 * (Real.sqrt (2 * (X : ℝ)) + 1) ≤ (X : ℝ) := by
  have hlo := (isLittleO_log_rpow_atTop (r := (1 / 4 : ℝ)) (by norm_num)).bound
    (c := 1 / 4) (by norm_num)
  have hlo' := tendsto_natCast_atTop_atTop.eventually hlo
  filter_upwards [hlo', Filter.eventually_ge_atTop 1] with X hX h1
  have hx1 : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast h1
  have hx0 : (0 : ℝ) ≤ (X : ℝ) := by linarith
  set y := (X : ℝ) ^ (1 / 4 : ℝ) with hy
  have hy0 : 0 ≤ y := Real.rpow_nonneg hx0 _
  have hy4 : y ^ 4 = (X : ℝ) := by
    rw [hy, ← Real.rpow_natCast, ← Real.rpow_mul hx0]; norm_num
  have hy1 : 1 ≤ y := Real.one_le_rpow hx1 (by norm_num)
  have hlog0 : 0 ≤ Real.log (X : ℝ) := Real.log_nonneg hx1
  have hlogy : Real.log (X : ℝ) ≤ y / 4 := by
    have := hX
    rw [Real.norm_of_nonneg hlog0, Real.norm_of_nonneg hy0] at this
    linarith
  have hsq : Real.sqrt (X : ℝ) = y ^ 2 := by
    rw [← hy4, show y ^ 4 = (y ^ 2) ^ 2 by ring, Real.sqrt_sq (by positivity)]
  have hs2 : Real.sqrt (2 * (X : ℝ)) ≤ 2 * y ^ 2 := by
    rw [Real.sqrt_mul (by norm_num), hsq]
    have : Real.sqrt 2 ≤ 2 := by
      rw [Real.sqrt_le_left (by norm_num)]; norm_num
    nlinarith [sq_nonneg y]
  have hL2 : Real.log (X : ℝ) ^ 2 ≤ y ^ 2 / 16 := by nlinarith
  have hA : Real.sqrt (2 * (X : ℝ)) + 1 ≤ 3 * y ^ 2 := by nlinarith
  calc Real.log (X : ℝ) ^ 2 * (Real.sqrt (2 * (X : ℝ)) + 1)
      ≤ (y ^ 2 / 16) * (3 * y ^ 2) :=
        mul_le_mul hL2 hA (by positivity) (by positivity)
    _ = 3 / 16 * y ^ 4 := by ring
    _ ≤ (X : ℝ) := by rw [hy4]; linarith

/-- The diagonal: the sum of `R` over the representable `n ≤ X` is at most `X ^ 2 / (log X) ^ 2`. -/
private lemma diag_bound (R : ℕ → ℕ)
    (hRdef : ∀ n : ℕ, R n = ((Finset.range (4 * n + 2)).filter
        (fun k => (4 * n + 1 - 2 * k * (k + 1)).Prime)).card) :
    ∀ᶠ X : ℕ in Filter.atTop,
      Finset.sum ((Finset.Icc 1 X).filter (fun n => IsEuler (8 * n + 3)))
          (fun n => (R n : ℝ))
        ≤ (X : ℝ) ^ 2 / (Real.log (X : ℝ)) ^ 2 := by
  filter_upwards [log_sq_mul_le, Filter.eventually_ge_atTop 2] with X hX h2
  set s := (Finset.Icc 1 X).filter (fun n => IsEuler (8 * n + 3)) with hs
  have hx0 : (0 : ℝ) ≤ (X : ℝ) := Nat.cast_nonneg _
  have hterm : ∀ n ∈ s, (R n : ℝ) ≤ Real.sqrt (2 * (X : ℝ)) + 1 := by
    intro n hn
    have hnX : n ≤ X := (Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).2
    have h1 : R n ≤ Nat.sqrt (2 * X) + 1 := by
      rw [hRdef n]
      exact (tri_count_le n).trans (by
        have := Nat.sqrt_le_sqrt (show 2 * n ≤ 2 * X by omega); omega)
    have h2 : ((Nat.sqrt (2 * X) : ℕ) : ℝ) ≤ Real.sqrt (2 * (X : ℝ)) := by
      have := Real.nat_sqrt_le_real_sqrt (a := 2 * X)
      simpa using this
    have h1' : (R n : ℝ) ≤ ((Nat.sqrt (2 * X) : ℕ) : ℝ) + 1 := by exact_mod_cast h1
    linarith
  have hcard : (s.card : ℝ) ≤ (X : ℝ) := by
    have : s.card ≤ X := by
      calc s.card ≤ (Finset.Icc 1 X).card := Finset.card_filter_le _ _
        _ = X := by rw [Nat.card_Icc]; omega
    exact_mod_cast this
  have hsum : s.sum (fun n => (R n : ℝ)) ≤ (X : ℝ) * (Real.sqrt (2 * (X : ℝ)) + 1) := by
    calc s.sum (fun n => (R n : ℝ)) ≤ s.sum (fun _ => Real.sqrt (2 * (X : ℝ)) + 1) :=
          Finset.sum_le_sum hterm
      _ = (s.card : ℝ) * (Real.sqrt (2 * (X : ℝ)) + 1) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (X : ℝ) * (Real.sqrt (2 * (X : ℝ)) + 1) :=
          mul_le_mul_of_nonneg_right hcard (by positivity)
  have hL : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast h2)
  rw [le_div_iff₀ (by positivity)]
  calc s.sum (fun n => (R n : ℝ)) * Real.log (X : ℝ) ^ 2
      ≤ (X : ℝ) * (Real.sqrt (2 * (X : ℝ)) + 1) * Real.log (X : ℝ) ^ 2 :=
        mul_le_mul_of_nonneg_right hsum (by positivity)
    _ = (X : ℝ) * (Real.log (X : ℝ) ^ 2 * (Real.sqrt (2 * (X : ℝ)) + 1)) := by ring
    _ ≤ (X : ℝ) * (X : ℝ) := mul_le_mul_of_nonneg_left hX hx0
    _ = (X : ℝ) ^ 2 := by ring

/-- The second moment from the off diagonal leaf: `R ^ 2 = R (R - 1) + R`, and the diagonal sum
of `R` is at most `X ^ 2 / (log X) ^ 2` because `R n ≤ sqrt (2n) + 1`. -/
theorem second_of_offdiag (R : ℕ → ℕ)
    (hRdef : ∀ n : ℕ, R n = ((Finset.range (4 * n + 2)).filter
        (fun k => (4 * n + 1 - 2 * k * (k + 1)).Prime)).card)
    (hoff : ∃ b : ℝ, 0 < b ∧ ∀ᶠ X : ℕ in Filter.atTop,
      Finset.sum ((Finset.Icc 1 X).filter (fun n => IsEuler (8 * n + 3)))
          (fun n => (R n : ℝ) * ((R n : ℝ) - 1))
        ≤ b * (X : ℝ) ^ 2 / (Real.log (X : ℝ)) ^ 2) :
    ∃ b : ℝ, 0 < b ∧ ∀ᶠ X : ℕ in Filter.atTop,
      Finset.sum ((Finset.Icc 1 X).filter (fun n => IsEuler (8 * n + 3)))
          (fun n => (R n : ℝ) ^ 2)
        ≤ b * (X : ℝ) ^ 2 / (Real.log (X : ℝ)) ^ 2 := by
  obtain ⟨b, hb, hev⟩ := hoff
  refine ⟨b + 1, by linarith, ?_⟩
  filter_upwards [hev, diag_bound R hRdef] with X h1 h2
  have hsplit : Finset.sum ((Finset.Icc 1 X).filter (fun n => IsEuler (8 * n + 3)))
        (fun n => (R n : ℝ) ^ 2) =
      Finset.sum ((Finset.Icc 1 X).filter (fun n => IsEuler (8 * n + 3)))
        (fun n => (R n : ℝ) * ((R n : ℝ) - 1)) +
      Finset.sum ((Finset.Icc 1 X).filter (fun n => IsEuler (8 * n + 3)))
        (fun n => (R n : ℝ)) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun n _ => by ring)
  rw [hsplit]
  have : (b + 1) * (X : ℝ) ^ 2 / Real.log (X : ℝ) ^ 2 =
      b * (X : ℝ) ^ 2 / Real.log (X : ℝ) ^ 2 + (X : ℝ) ^ 2 / Real.log (X : ℝ) ^ 2 := by ring
  rw [this]
  linarith


/-! ### The Montgomery sieve for an even shift

`leaf_offdiag_second_moment` needs an upper bound for the number of primes `p ≤ N` with `p + h`
prime, uniformly in `h`, in the form `(N + 2Q²)` over the sieve sum.  `twin_upper_montgomery` is
that bound for `h = 2`; the two lemmas below carry it to every even `h ≥ 2`, at the cost of the
factor `(h / φ h)²`, which is what the primes dividing `h` cost: modulo such a prime `ℓ` a prime
pair of shift `h` misses the single class `0` rather than two. -/

/-- Residue class step: a prime `q` in the class `-h` modulo `ℓ` satisfies `ℓ ∣ q + h`. -/
private lemma dvd_add_of_mod_eq (h ℓ q : ℕ) (hℓ : 0 < ℓ) (hq : q % ℓ = (ℓ - h % ℓ) % ℓ) :
    ℓ ∣ q + h := by
  rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod, hq]
  rcases Nat.eq_zero_or_pos (h % ℓ) with h0 | hpos
  · rw [h0, Nat.sub_zero, Nat.mod_self, Nat.zero_add, Nat.zero_mod]
  · have hlt : ℓ - h % ℓ < ℓ := Nat.sub_lt hℓ hpos
    rw [Nat.mod_eq_of_lt hlt, Nat.sub_add_cancel (le_of_lt (Nat.mod_lt h hℓ)), Nat.mod_self]

/-- The forbidden classes `{0, -h}` modulo a prime `ℓ` are proper classes. -/
private lemma shift_class_ok (h : ℕ) (hh : 2 ≤ h) (hev : Even h) :
    ∀ ℓ, ℓ.Prime →
      (({0, (ℓ - h % ℓ) % ℓ} : Finset ℕ) ⊆ Finset.range ℓ ∧
        ({0, (ℓ - h % ℓ) % ℓ} : Finset ℕ).card < ℓ) := by
  intro ℓ hℓ
  have hpos := hℓ.pos
  refine ⟨?_, ?_⟩
  · intro b hb
    simp only [Finset.mem_insert, Finset.mem_singleton] at hb
    rw [Finset.mem_range]
    rcases hb with rfl | rfl
    · exact hpos
    · exact Nat.mod_lt _ hpos
  · have hcard2 : ({0, (ℓ - h % ℓ) % ℓ} : Finset ℕ).card ≤ 2 := by
      have h1 := Finset.card_insert_le (0 : ℕ) ({(ℓ - h % ℓ) % ℓ} : Finset ℕ)
      rw [Finset.card_singleton] at h1
      exact h1
    rcases hℓ.eq_two_or_odd' with h2 | hodd
    · subst h2
      have hmod : h % 2 = 0 := Nat.even_iff.1 hev
      have hset : ({0, (2 - h % 2) % 2} : Finset ℕ) = {0} := by simp [hmod]
      rw [hset, Finset.card_singleton]
      omega
    · have h3 : 3 ≤ ℓ := by rcases hodd with ⟨m, hm⟩; have := hℓ.two_le; omega
      omega

/-- **Montgomery's sieve for an even shift.**  For `h ≥ 2` even, the number of primes `p ≤ N` with
`p + h` prime is at most `Q + (N + 2Q²) (h / φ h)² / (log²(Q+1)/2 - 3/4)`. -/
private lemma shift_upper_montgomery (N Q h : ℕ) (hN : 1 ≤ N) (hQ : 3 ≤ Q) (hh : 2 ≤ h)
    (hev : Even h) :
    ((((Finset.Icc 1 N).filter (fun p => p.Prime ∧ (p + h).Prime)).card : ℕ) : ℝ) ≤
      (Q : ℝ) + (N + 2 * (Q : ℝ) ^ 2) * (((h : ℝ) / h.totient) ^ 2) /
        (Real.log ((Q : ℝ) + 1) ^ 2 / 2 - 3 / 4) := by
  classical
  set P := (Finset.Icc 1 N).filter (fun p => p.Prime ∧ (p + h).Prime) with hPdef
  set Pbig := P.filter (fun p => Q < p) with hPbig
  set Psmall := P.filter (fun p => ¬ Q < p) with hPsmall
  have hsplit : P.card = Pbig.card + Psmall.card := (Finset.card_filter_add_card_filter_not _).symm
  have hsmall : (Psmall.card : ℝ) ≤ Q := by
    have hsub : Psmall ⊆ Finset.Icc 1 Q := by
      intro p hp
      simp only [hPsmall, hPdef, Finset.mem_filter, Finset.mem_Icc, not_lt] at hp
      exact Finset.mem_Icc.2 ⟨hp.1.1.1, hp.2⟩
    have := Finset.card_le_card hsub
    rw [Nat.card_Icc] at this
    exact_mod_cast (by omega : Psmall.card ≤ Q)
  set A : Finset ℤ := Pbig.image (fun p : ℕ => (p : ℤ)) with hAdef
  have hAcard : A.card = Pbig.card := Finset.card_image_of_injective _ Nat.cast_injective
  have hA : A ⊆ Finset.Ioc (0 : ℤ) (0 + (N : ℕ)) := by
    intro n hn
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hn
    simp only [hPbig, hPdef, Finset.mem_filter, Finset.mem_Icc] at hp
    rw [Finset.mem_Ioc]
    constructor <;> push_cast <;> omega
  set B : ℕ → Finset ℕ := fun ℓ => {0, (ℓ - h % ℓ) % ℓ} with hBdef
  have hB : ∀ ℓ, ℓ.Prime → B ℓ ⊆ Finset.range ℓ ∧ (B ℓ).card < ℓ := shift_class_ok h hh hev
  have hAB : ∀ ℓ, ℓ.Prime → ℓ ≤ Q → ∀ n ∈ A, ((n % (ℓ : ℤ)).toNat) ∉ B ℓ := by
    intro ℓ hℓ hℓQ n hn
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hn
    simp only [hPbig, hPdef, Finset.mem_filter, Finset.mem_Icc] at hp
    obtain ⟨⟨-, hpp, hpshift⟩, hQp⟩ := hp
    simp only [hBdef, Finset.mem_insert, Finset.mem_singleton]
    rw [← Int.natCast_mod, Int.toNat_natCast]
    rintro (h0 | h1)
    · have hd : ℓ ∣ p := Nat.dvd_of_mod_eq_zero h0
      have := (Nat.prime_dvd_prime_iff_eq hℓ hpp).1 hd
      omega
    · have hd : ℓ ∣ p + h := dvd_add_of_mod_eq h ℓ p hℓ.pos h1
      have := (Nat.prime_dvd_prime_iff_eq hℓ hpshift).1 hd
      omega
  have hmont := LeanLab.PNTPort.LargeSieve.montgomery_sieve (Q := Q) (by omega) 0 N A hA B hB hAB
  set S := ∑ q ∈ (Finset.Icc 1 Q).filter Squarefree, LeanLab.PNTPort.LargeSieve.hW B q
    with hSdef
  have hcop : ∑ q ∈ (Finset.Icc 1 Q).filter (fun q => Squarefree q ∧ Nat.Coprime q h),
      LeanLab.PNTPort.LargeSieve.fC q ≤ S := by
    have hsub : (Finset.Icc 1 Q).filter (fun q => Squarefree q ∧ Nat.Coprime q h) ⊆
        (Finset.Icc 1 Q).filter Squarefree := by
      intro q hq; rw [Finset.mem_filter] at hq ⊢; exact ⟨hq.1, hq.2.1⟩
    have hle : ∀ q ∈ (Finset.Icc 1 Q).filter (fun q => Squarefree q ∧ Nat.Coprime q h),
        LeanLab.PNTPort.LargeSieve.fC q ≤ LeanLab.PNTPort.LargeSieve.hW B q := by
      intro q hq
      rw [Finset.mem_filter] at hq
      obtain ⟨-, hsqf, hcopq⟩ := hq
      unfold LeanLab.PNTPort.LargeSieve.fC LeanLab.PNTPort.LargeSieve.hW
      apply Finset.prod_le_prod₀
        (fun ℓ hℓ => LeanLab.PNTPort.LargeSieve.cW_nonneg (Nat.prime_of_mem_primeFactors hℓ))
      intro ℓ hℓ
      have hℓp := Nat.prime_of_mem_primeFactors hℓ
      have hdiv : ℓ ∣ q := Nat.dvd_of_mem_primeFactors hℓ
      have hmod : h % ℓ ≠ 0 := by
        intro h0
        have hdvd : ℓ ∣ h := Nat.dvd_of_mod_eq_zero h0
        have hone : ℓ ∣ 1 := by
          have hg := Nat.dvd_gcd hdiv hdvd
          rwa [hcopq.gcd_eq_one] at hg
        exact hℓp.one_lt.ne' (Nat.dvd_one.1 hone)
      have h2 : ℓ ≠ 2 := by
        intro h2
        exact hmod (by rw [h2]; exact Nat.even_iff.1 hev)
      have hℓ3 : 3 ≤ ℓ := by
        rcases hℓp.eq_two_or_odd' with h | hodd
        · exact absurd h h2
        · rcases hodd with ⟨m, hm⟩; have := hℓp.two_le; omega
      have hcard : (B ℓ).card = 2 := by
        have hlt : h % ℓ < ℓ := Nat.mod_lt h hℓp.pos
        have hlt2 : ℓ - h % ℓ < ℓ := by omega
        have hne : (0 : ℕ) ≠ (ℓ - h % ℓ) % ℓ := by
          rw [Nat.mod_eq_of_lt hlt2]; omega
        simp only [hBdef]
        exact Finset.card_pair hne
      rw [hcard]
      push_cast
      exact LeanLab.PNTPort.LargeSieve.cW_le_two_div hℓ3
    refine (Finset.sum_le_sum hle).trans (Finset.sum_le_sum_of_subset_of_nonneg hsub ?_)
    intro q _ _
    unfold LeanLab.PNTPort.LargeSieve.hW
    refine Finset.prod_nonneg fun ℓ hℓ => ?_
    have hℓp := Nat.prime_of_mem_primeFactors hℓ
    have hlt := (hB ℓ hℓp).2
    have hcast : ((B ℓ).card : ℝ) < (ℓ : ℝ) := by exact_mod_cast hlt
    exact div_nonneg (Nat.cast_nonneg _) (by linarith)
  have hsplitC := LeanLab.PNTPort.LargeSieve.sum_sqf_c_le_coprime (k := h) (by omega : 1 ≤ h) Q
  have htau := LeanLab.PNTPort.LargeSieve.sum_tau_le_sum_sqf Q
  have hge := LeanLab.PNTPort.LargeSieve.sum_tau_ge Q hQ
  have hD : 0 < Real.log ((Q : ℝ) + 1) ^ 2 / 2 - 3 / 4 := by
    have h4 : Real.log 4 ≤ Real.log ((Q : ℝ) + 1) := by
      apply Real.log_le_log (by norm_num)
      have : (3 : ℝ) ≤ Q := by exact_mod_cast hQ
      linarith
    have hl4 : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; push_cast; ring
    have hl2 : 0.6931471803 < Real.log 2 := Real.log_two_gt_d9
    nlinarith
  have hS : (Real.log ((Q : ℝ) + 1) ^ 2 / 2 - 3 / 4) ≤ (((h : ℝ) / h.totient) ^ 2) * S := by
    have h1 : (∑ n ∈ Finset.Icc 1 Q, LeanLab.PNTPort.LargeSieve.tau n / n)
        ≤ ∑ q ∈ (Finset.Icc 1 Q).filter Squarefree, LeanLab.PNTPort.LargeSieve.fC q := by
      simpa [LeanLab.PNTPort.LargeSieve.fC] using htau
    refine hge.trans (h1.trans (hsplitC.trans ?_))
    exact mul_le_mul_of_nonneg_left hcop (by positivity)
  have hAcard_le : ((A.card : ℕ) : ℝ) ≤ (N + 2 * (Q : ℝ) ^ 2) * (((h : ℝ) / h.totient) ^ 2) /
      (Real.log ((Q : ℝ) + 1) ^ 2 / 2 - 3 / 4) := by
    have hφpos : (0 : ℝ) < h.totient := by
      have hpos : 0 < h.totient := Nat.totient_pos.2 (by omega : 0 < h)
      exact_mod_cast hpos
    have hcpos : (0 : ℝ) < ((h : ℝ) / h.totient) ^ 2 := by positivity
    have step1 : ((A.card : ℕ) : ℝ) * (Real.log ((Q : ℝ) + 1) ^ 2 / 2 - 3 / 4)
        ≤ ((A.card : ℕ) : ℝ) * (((h : ℝ) / h.totient) ^ 2 * S) :=
      mul_le_mul_of_nonneg_left hS (Nat.cast_nonneg _)
    have step2 : ((A.card : ℕ) : ℝ) * (((h : ℝ) / h.totient) ^ 2 * S)
        = ((h : ℝ) / h.totient) ^ 2 * ((((A.card : ℕ) : ℝ)) * S) := by ring
    have step3 : ((h : ℝ) / h.totient) ^ 2 * ((((A.card : ℕ) : ℝ)) * S)
        ≤ ((h : ℝ) / h.totient) ^ 2 * (N + 2 * (Q : ℝ) ^ 2) :=
      mul_le_mul_of_nonneg_left hmont (le_of_lt hcpos)
    rw [le_div_iff₀ hD]
    nlinarith [step1, step2, step3]
  have hcast : ((Pbig.card : ℕ) : ℝ) = ((A.card : ℕ) : ℝ) := by rw [hAcard]
  rw [hsplit, Nat.cast_add]
  linarith [hsmall, hAcard_le, hcast]



/-! ### Mean value of the shift weight `(m / φ m) ^ 2`

The off diagonal sum runs over the `~X` pairs `(k, l)`, and each pair costs the singular series
factor `(h / φ h) ^ 2` of its shift `h = 2 (l - k) (l + k + 1)`.  What the leaf needs is that this
factor has bounded mean: `∑_{m ≤ M} (m / φ m) ^ 2 ≤ C M`.  The proof below follows the in-tree
identity `∑_{d ∣ rad m} fC d = (m / φ m) ^ 2` of `LargeSieve.sum_divisors_rad_fC`, exchanges the two
sums, and closes with the Euler product `∑_d fC d / d ≤ exp 16`, whose prime factor is
`cW p / (p - 1) ≤ 16 / p ^ 2`. -/

/-- `cW p / (p - 1) ≤ 16 / p ^ 2` for a prime `p`: the Euler factor at `p` of `∑ fC d / d`. -/
private lemma cW_div_prime_le {p : ℕ} (hp : p.Prime) :
    LeanLab.PNTPort.LargeSieve.cW p / ((p : ℝ) - 1) ≤ 16 / (p : ℝ) ^ 2 := by
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
  have hpos : (0 : ℝ) < (p : ℝ) - 1 := by linarith
  have hkey : (0 : ℝ) ≤ 14 * (p : ℝ) ^ 2 - 19 * (p : ℝ) + 8 := by
    nlinarith [sq_nonneg ((p : ℝ) - 1)]
  unfold LeanLab.PNTPort.LargeSieve.cW
  rw [div_le_div_iff₀ hpos (by positivity), div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ (p : ℝ) - 2) hkey]

/-- The fibre of `n ↦ n.primeFactors` over a prime set `P`: `∑ fC n / n ≤ ∏_{p ∈ P} cW p / (p-1)`,
the prime-power sum `∑_k cW p / p ^ k = cW p / (p - 1)` being the Euler factor. -/
private lemma fibre_sum_le (Q : ℕ) (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) :
    ∑ n ∈ (Finset.Icc 1 Q).filter (fun n => n.primeFactors = P),
        LeanLab.PNTPort.LargeSieve.fC n / (n : ℝ)
      ≤ ∏ p ∈ P, LeanLab.PNTPort.LargeSieve.cW p / ((p : ℝ) - 1) := by
  induction P using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty]
    have hsub : (Finset.Icc 1 Q).filter (fun n => n.primeFactors = ∅) ⊆ {1} := by
      intro n hn
      rw [Finset.mem_filter, Finset.mem_Icc, Nat.primeFactors_eq_empty] at hn
      rw [Finset.mem_singleton]
      omega
    refine (Finset.sum_le_sum_of_subset_of_nonneg hsub
      (fun n _ _ => div_nonneg (LeanLab.PNTPort.LargeSieve.fC_nonneg n)
        (Nat.cast_nonneg n))).trans ?_
    rw [Finset.sum_singleton]
    unfold LeanLab.PNTPort.LargeSieve.fC
    rw [Nat.primeFactors_one, Finset.prod_empty]
    norm_num
  | insert p P' hpP' ih =>
    have hp : p.Prime := hP p (Finset.mem_insert_self _ _)
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
    have hP' : ∀ r ∈ P', r.Prime := fun r hr => hP r (Finset.mem_insert_of_mem hr)
    set T' := (Finset.Icc 1 Q).filter (fun n => n.primeFactors = P') with hT'def
    have hsub : (Finset.Icc 1 Q).filter (fun n => n.primeFactors = insert p P') ⊆
        (Finset.Icc 1 Q ×ˢ T').image (fun km : ℕ × ℕ => p ^ km.1 * km.2) := by
      intro n hn
      rw [Finset.mem_filter, Finset.mem_Icc] at hn
      obtain ⟨⟨hn1, hnQ⟩, hpf⟩ := hn
      have hn0 : n ≠ 0 := by omega
      have hpn : p ∣ n :=
        Nat.dvd_of_mem_primeFactors (by rw [hpf]; exact Finset.mem_insert_self _ _)
      set k := n.factorization p with hkdef
      have hk1 : 1 ≤ k := hp.factorization_pos_of_dvd hn0 hpn
      have hpk : p ^ k ∣ n := Nat.ordProj_dvd n p
      have hkQ : k ≤ Q := by
        have h2 : k < p ^ k := Nat.lt_pow_self hp.one_lt (n := k)
        have h3 : p ^ k ≤ n := Nat.le_of_dvd (by omega : 0 < n) hpk
        omega
      set m := n / p ^ k with hmdef
      have hm0 : 0 < m := Nat.ordCompl_pos p hn0
      have hmQ : m ≤ Q := (Nat.div_le_self n _).trans hnQ
      have hcop : Nat.Coprime p m := Nat.coprime_ordCompl hp hn0
      have hmn : n = p ^ k * m := (Nat.ordProj_mul_ordCompl_eq_self n p).symm
      have hpfm : m.primeFactors = P' := by
        ext r
        constructor
        · intro hr
          have hrn : r ∈ n.primeFactors :=
            Nat.primeFactors_mono (Nat.ordCompl_dvd n p) hn0 hr
          rw [hpf, Finset.mem_insert] at hrn
          rcases hrn with rfl | h
          · exact absurd (Nat.dvd_of_mem_primeFactors hr)
              ((Nat.Prime.coprime_iff_not_dvd hp).1 hcop)
          · exact h
        · intro hr
          have hrn : r ∈ n.primeFactors := by rw [hpf]; exact Finset.mem_insert_of_mem hr
          have hrp : r ≠ p := fun h => hpP' (h ▸ hr)
          have hrprime := hP' r hr
          have hcr : Nat.Coprime r (p ^ k) :=
            Nat.Coprime.pow_right k ((Nat.coprime_primes hrprime hp).2 hrp)
          have hrd : r ∣ p ^ k * m := hmn ▸ Nat.dvd_of_mem_primeFactors hrn
          exact Nat.mem_primeFactors.2 ⟨hrprime, hcr.dvd_of_dvd_mul_left hrd, hm0.ne'⟩
      refine Finset.mem_image.2 ⟨(k, m), ?_, hmn.symm⟩
      rw [Finset.mem_product]
      exact ⟨Finset.mem_Icc.2 ⟨hk1, hkQ⟩, Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨hm0, hmQ⟩, hpfm⟩⟩
    have hterm : ∀ km ∈ Finset.Icc 1 Q ×ˢ T',
        LeanLab.PNTPort.LargeSieve.fC (p ^ km.1 * km.2) / ((p ^ km.1 * km.2 : ℕ) : ℝ) =
          (LeanLab.PNTPort.LargeSieve.cW p / (p : ℝ) ^ km.1) *
            (LeanLab.PNTPort.LargeSieve.fC km.2 / (km.2 : ℝ)) := by
      intro km hkm
      rw [Finset.mem_product, Finset.mem_filter] at hkm
      have hcop : Nat.Coprime (p ^ km.1) km.2 := by
        apply Nat.Coprime.pow_left
        rw [Nat.Prime.coprime_iff_not_dvd hp]
        intro hd
        have hm0 : km.2 ≠ 0 := by have := (Finset.mem_Icc.1 hkm.2.1).1; omega
        have : p ∈ km.2.primeFactors := Nat.mem_primeFactors.2 ⟨hp, hd, hm0⟩
        rw [hkm.2.2] at this
        exact hpP' this
      have hk1 : km.1 ≠ 0 := by
        have := (Finset.mem_Icc.1 hkm.1).1
        omega
      have hfCpow : LeanLab.PNTPort.LargeSieve.fC (p ^ km.1) =
          LeanLab.PNTPort.LargeSieve.cW p := by
        unfold LeanLab.PNTPort.LargeSieve.fC
        rw [Nat.primeFactors_prime_pow hk1 hp, Finset.prod_singleton]
      rw [LeanLab.PNTPort.LargeSieve.fC_mul hcop, hfCpow]
      have hpne : ((p : ℝ) ^ km.1) ≠ 0 := by
        have hp0 : (0 : ℝ) < (p : ℝ) := by
          have := hp.pos
          exact_mod_cast this
        positivity
      have hm0 : km.2 ≠ 0 := by
        have := (Finset.mem_Icc.1 hkm.2.1).1
        omega
      have hmne : ((km.2 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast hm0
      push_cast
      field_simp
    calc ∑ n ∈ (Finset.Icc 1 Q).filter (fun n => n.primeFactors = insert p P'),
            LeanLab.PNTPort.LargeSieve.fC n / (n : ℝ)
        ≤ ∑ n ∈ (Finset.Icc 1 Q ×ˢ T').image (fun km : ℕ × ℕ => p ^ km.1 * km.2),
            LeanLab.PNTPort.LargeSieve.fC n / (n : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub
            (fun n _ _ => div_nonneg (LeanLab.PNTPort.LargeSieve.fC_nonneg n) (Nat.cast_nonneg n))
      _ ≤ ∑ km ∈ Finset.Icc 1 Q ×ˢ T',
            LeanLab.PNTPort.LargeSieve.fC (p ^ km.1 * km.2) / ((p ^ km.1 * km.2 : ℕ) : ℝ) :=
          LeanLab.PNTPort.LargeSieve.sum_image_le_of_nonneg' _ _
            (fun n : ℕ => LeanLab.PNTPort.LargeSieve.fC n / (n : ℝ))
            (fun n => div_nonneg (LeanLab.PNTPort.LargeSieve.fC_nonneg n) (Nat.cast_nonneg n))
      _ = (∑ k ∈ Finset.Icc 1 Q, LeanLab.PNTPort.LargeSieve.cW p / (p : ℝ) ^ k) *
            ∑ m ∈ T', LeanLab.PNTPort.LargeSieve.fC m / (m : ℝ) := by
          rw [Finset.sum_congr rfl hterm, Finset.sum_mul_sum, Finset.sum_product]
      _ ≤ (LeanLab.PNTPort.LargeSieve.cW p / ((p : ℝ) - 1)) *
            ∏ r ∈ P', LeanLab.PNTPort.LargeSieve.cW r / ((r : ℝ) - 1) := by
          refine mul_le_mul ?_ (ih hP') (Finset.sum_nonneg fun _ _ =>
            div_nonneg (LeanLab.PNTPort.LargeSieve.fC_nonneg _) (Nat.cast_nonneg _)) ?_
          · have hcw : (0 : ℝ) ≤ LeanLab.PNTPort.LargeSieve.cW p :=
              LeanLab.PNTPort.LargeSieve.cW_nonneg hp
            have h1 : ∑ k ∈ Finset.Icc 1 Q, LeanLab.PNTPort.LargeSieve.cW p / (p : ℝ) ^ k =
                LeanLab.PNTPort.LargeSieve.cW p * ∑ k ∈ Finset.Icc 1 Q, (1 / (p : ℝ)) ^ k := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun k _ => ?_
              rw [one_div_pow, mul_one_div]
            have hg := LeanLab.PNTPort.LargeSieve.geom_inv_le hp Q
            rw [h1]
            calc LeanLab.PNTPort.LargeSieve.cW p * ∑ k ∈ Finset.Icc 1 Q, (1 / (p : ℝ)) ^ k
                ≤ LeanLab.PNTPort.LargeSieve.cW p * (1 / ((p : ℝ) - 1)) :=
                  mul_le_mul_of_nonneg_left hg hcw
              _ = LeanLab.PNTPort.LargeSieve.cW p / ((p : ℝ) - 1) := by rw [mul_one_div]
          · exact div_nonneg (LeanLab.PNTPort.LargeSieve.cW_nonneg hp)
              (by linarith : (0 : ℝ) ≤ (p : ℝ) - 1)
      _ = ∏ r ∈ insert p P', LeanLab.PNTPort.LargeSieve.cW r / ((r : ℝ) - 1) := by
          rw [Finset.prod_insert hpP']

/-- Every prime factor of `m ∈ [1, M]` is a prime in `[2, M]`. -/
private lemma primeFactors_subset (M m : ℕ) (hm : m ∈ Finset.Icc 1 M) :
    m.primeFactors ⊆ (Finset.Icc 2 M).filter Nat.Prime := by
  intro p hp
  have hp' := Nat.prime_of_mem_primeFactors hp
  have hdvd := Nat.dvd_of_mem_primeFactors hp
  have hm1 : 1 ≤ m := (Finset.mem_Icc.1 hm).1
  have hmM : m ≤ M := (Finset.mem_Icc.1 hm).2
  refine Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨hp'.two_le, ?_⟩, hp'⟩
  exact (Nat.le_of_dvd (by omega) hdvd).trans hmM


/-- `n ↦ fC n / n` is a multiplicative arithmetic function, and `p ↦ cW p / p` on primes. -/
private lemma exists_fC_multiplicative :
    ∃ F : ArithmeticFunction ℝ, F.IsMultiplicative ∧
      ∀ n : ℕ, n ≠ 0 → F n = LeanLab.PNTPort.LargeSieve.fC n / (n : ℝ) := by
  refine ⟨⟨fun n => if n = 0 then 0 else LeanLab.PNTPort.LargeSieve.fC n / (n : ℝ), by simp⟩,
    ⟨?_, ?_⟩, fun n _ => ?_⟩
  · simp [LeanLab.PNTPort.LargeSieve.fC]
  · intro m n hmn
    simp only [ArithmeticFunction.coe_mk]
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · have hn1 : n = 1 := by simpa using hmn
      subst hn1
      simp
    · rcases Nat.eq_zero_or_pos n with rfl | hn
      · have hm1 : m = 1 := by simpa using hmn
        subst hm1
        simp
      · have hmn0 : m * n ≠ 0 := Nat.mul_ne_zero hm.ne' hn.ne'
        rw [if_neg hmn0, if_neg hm.ne', if_neg hn.ne', LeanLab.PNTPort.LargeSieve.fC_mul hmn]
        push_cast
        field_simp
  · simp only [ArithmeticFunction.coe_mk]
    rw [if_neg ‹_ ≠ 0›]

/-- The squarefree part of the mean value: `∑_{d ≤ M, squarefree} fC d / d ≤ exp 16`, by Euler's
product identity for a squarefree `N` (`IsMultiplicative.prodPrimeFactors_one_add_of_squarefree`). -/
private lemma sum_sqf_fC_div_le (M : ℕ) :
    ∑ d ∈ (Finset.Icc 1 M).filter Squarefree, LeanLab.PNTPort.LargeSieve.fC d / (d : ℝ)
      ≤ Real.exp 16 := by
  classical
  set S := (Finset.Icc 2 M).filter Nat.Prime with hS
  have hSprime : ∀ p ∈ S, p.Prime := fun p hp => (Finset.mem_filter.1 hp).2
  set N := ∏ p ∈ S, p with hN
  have hN0 : N ≠ 0 := Finset.prod_ne_zero_iff.2 fun p hp => (hSprime p hp).ne_zero
  have hpfN : N.primeFactors = S := by
    rw [hN]
    exact Nat.primeFactors_prod hSprime
  have hNsqf : Squarefree N := by
    have h1 : N = LeanLab.PNTPort.LargeSieve.rad N := by
      unfold LeanLab.PNTPort.LargeSieve.rad
      rw [hpfN]
    rw [h1]
    exact LeanLab.PNTPort.LargeSieve.rad_sqf N
  obtain ⟨F, hFmult, hFapply⟩ := exists_fC_multiplicative
  have hident := hFmult.prodPrimeFactors_one_add_of_squarefree (n := N) hNsqf
  rw [hpfN] at hident
  have hcongr : ∑ d ∈ (Finset.Icc 1 M).filter Squarefree,
        LeanLab.PNTPort.LargeSieve.fC d / (d : ℝ) =
      ∑ d ∈ (Finset.Icc 1 M).filter Squarefree, F d := by
    refine Finset.sum_congr rfl fun d hd => ?_
    rw [Finset.mem_filter, Finset.mem_Icc] at hd
    exact (hFapply d (by omega)).symm
  have hsub : (Finset.Icc 1 M).filter Squarefree ⊆ N.divisors := by
    intro d hd
    rw [Finset.mem_filter, Finset.mem_Icc] at hd
    obtain ⟨⟨hd1, hdM⟩, hdsqf⟩ := hd
    rw [Nat.mem_divisors]
    refine ⟨?_, hN0⟩
    rw [← Nat.prod_primeFactors_of_squarefree hdsqf, hN]
    refine Finset.prod_dvd_prod_of_subset _ _ _ ?_
    intro p hp
    have hpp := Nat.prime_of_mem_primeFactors hp
    have hdvd := Nat.dvd_of_mem_primeFactors hp
    refine Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨hpp.two_le, ?_⟩, hpp⟩
    exact (Nat.le_of_dvd (by omega) hdvd).trans hdM
  rw [hcongr]
  refine (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun d hd _ => ?_)).trans ?_
  · rw [hFapply d (Nat.pos_of_mem_divisors hd).ne']
    exact div_nonneg (LeanLab.PNTPort.LargeSieve.fC_nonneg d) (Nat.cast_nonneg d)
  · rw [← hident]
    have hFp : ∀ p ∈ S, F p = LeanLab.PNTPort.LargeSieve.cW p / (p : ℝ) := by
      intro p hp
      have hpp := hSprime p hp
      rw [hFapply p hpp.ne_zero]
      have : LeanLab.PNTPort.LargeSieve.fC p = LeanLab.PNTPort.LargeSieve.cW p := by
        unfold LeanLab.PNTPort.LargeSieve.fC
        rw [hpp.primeFactors, Finset.prod_singleton]
      rw [this]
    have hprodeq : ∏ p ∈ S, (1 + F p) =
        ∏ p ∈ S, (LeanLab.PNTPort.LargeSieve.cW p / (p : ℝ) + 1) :=
      Finset.prod_congr rfl fun p hp => by rw [hFp p hp, add_comm]
    rw [hprodeq]
    have hstep : ∀ p ∈ S, LeanLab.PNTPort.LargeSieve.cW p / (p : ℝ) + 1 ≤
        Real.exp (16 / (p : ℝ) ^ 2) := by
      intro p hp
      have hpp := hSprime p hp
      have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hpp.two_le
      have hx : LeanLab.PNTPort.LargeSieve.cW p / (p : ℝ) ≤ 16 / (p : ℝ) ^ 2 := by
        refine (div_le_div_of_nonneg_left (LeanLab.PNTPort.LargeSieve.cW_nonneg hpp)
          (by linarith : (0 : ℝ) < (p : ℝ) - 1) (by linarith : (p : ℝ) - 1 ≤ (p : ℝ))).trans
          (cW_div_prime_le hpp)
      have h1 : LeanLab.PNTPort.LargeSieve.cW p / (p : ℝ) + 1 ≤
          Real.exp (LeanLab.PNTPort.LargeSieve.cW p / (p : ℝ)) := by
        have := Real.add_one_le_exp (LeanLab.PNTPort.LargeSieve.cW p / (p : ℝ))
        linarith
      exact h1.trans (Real.exp_le_exp.2 hx)
    have hprod : ∏ p ∈ S, (LeanLab.PNTPort.LargeSieve.cW p / (p : ℝ) + 1) ≤
        ∏ p ∈ S, Real.exp (16 / (p : ℝ) ^ 2) :=
      Finset.prod_le_prod₀ (fun p hp => by
        have hpp := hSprime p hp
        have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hpp.two_le
        have := LeanLab.PNTPort.LargeSieve.cW_nonneg hpp
        positivity) hstep
    refine hprod.trans ?_
    rw [← Real.exp_sum]
    apply Real.exp_le_exp.2
    have hsub2 : S ⊆ Finset.Ioo 1 (M + 1) := by
      intro p hp
      rw [Finset.mem_filter, Finset.mem_Icc] at hp
      rw [Finset.mem_Ioo]
      omega
    have hle : ∑ p ∈ S, 16 / (p : ℝ) ^ 2 ≤ ∑ p ∈ Finset.Ioo 1 (M + 1), 16 / (p : ℝ) ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub2 (fun p _ _ => by positivity)
    have hb : ∑ p ∈ Finset.Ioo 1 (M + 1), 16 / (p : ℝ) ^ 2 =
        16 * ∑ p ∈ Finset.Ioo 1 (M + 1), ((p : ℝ) ^ 2)⁻¹ := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun p _ => by rw [div_eq_mul_inv]
    have hps : ∑ p ∈ Finset.Ioo 1 (M + 1), ((p : ℝ) ^ 2)⁻¹ ≤ 1 := by
      have h := sum_Ioo_inv_sq_le (α := ℝ) 1 (M + 1)
      have h2 : (2 : ℝ) / (1 + 1) = 1 := by norm_num
      linarith [h, h2]
    refine hle.trans ?_
    rw [hb]
    nlinarith [hps]

/-- **Mean value of the shift weight.**  `∑_{m ≤ M} (m / φ m) ^ 2 ≤ exp 16 * M`, from
`(m / φ m) ^ 2 = ∑_{d ∣ rad m} fC d` and `∑_{d ≤ M, squarefree} fC d / d ≤ exp 16`. -/
private lemma mean_shift_weight (M : ℕ) :
    ∑ m ∈ Finset.Icc 1 M, ((m : ℝ) / (m.totient : ℝ)) ^ 2 ≤ Real.exp 16 * (M : ℝ) := by
  classical
  have hrad_le : ∀ m : ℕ, 1 ≤ m → LeanLab.PNTPort.LargeSieve.rad m ≤ m := by
    intro m hm
    have h := Nat.prod_primeFactors_dvd m
    unfold LeanLab.PNTPort.LargeSieve.rad
    exact Nat.le_of_dvd (by omega) h
  have hterm : ∀ m ∈ Finset.Icc 1 M, ((m : ℝ) / (m.totient : ℝ)) ^ 2 ≤
      ∑ d ∈ Finset.Icc 1 M,
        (if d ∣ LeanLab.PNTPort.LargeSieve.rad m then LeanLab.PNTPort.LargeSieve.fC d else 0) := by
    intro m hm
    have hm1 : 1 ≤ m := (Finset.mem_Icc.1 hm).1
    have hradpos := LeanLab.PNTPort.LargeSieve.rad_pos m
    have heq : (Finset.Icc 1 M).filter (fun d => d ∣ LeanLab.PNTPort.LargeSieve.rad m) =
        (LeanLab.PNTPort.LargeSieve.rad m).divisors := by
      ext d
      rw [Finset.mem_filter, Finset.mem_Icc, Nat.mem_divisors]
      constructor
      · rintro ⟨⟨h1, -⟩, hdvd⟩
        exact ⟨hdvd, hradpos.ne'⟩
      · rintro ⟨hdvd, -⟩
        exact ⟨⟨Nat.pos_of_dvd_of_pos hdvd hradpos,
          (Nat.le_of_dvd hradpos hdvd).trans ((hrad_le m hm1).trans
            (Finset.mem_Icc.1 hm).2)⟩, hdvd⟩
    rw [← LeanLab.PNTPort.LargeSieve.sum_divisors_rad_fC hm1, ← Finset.sum_filter, heq]
  refine (Finset.sum_le_sum hterm).trans ?_
  have hswap : ∑ m ∈ Finset.Icc 1 M, ∑ d ∈ Finset.Icc 1 M,
        (if d ∣ LeanLab.PNTPort.LargeSieve.rad m then LeanLab.PNTPort.LargeSieve.fC d else 0) =
      ∑ d ∈ Finset.Icc 1 M, LeanLab.PNTPort.LargeSieve.fC d *
        (((Finset.Icc 1 M).filter (fun m => d ∣ LeanLab.PNTPort.LargeSieve.rad m)).card : ℝ) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun d _ => ?_
    calc ∑ m ∈ Finset.Icc 1 M,
          (if d ∣ LeanLab.PNTPort.LargeSieve.rad m then LeanLab.PNTPort.LargeSieve.fC d else 0)
        = ∑ m ∈ Finset.Icc 1 M, LeanLab.PNTPort.LargeSieve.fC d *
            (if d ∣ LeanLab.PNTPort.LargeSieve.rad m then (1 : ℝ) else 0) := by
          refine Finset.sum_congr rfl fun m _ => ?_
          split_ifs <;> simp
      _ = LeanLab.PNTPort.LargeSieve.fC d *
            ∑ m ∈ Finset.Icc 1 M,
              (if d ∣ LeanLab.PNTPort.LargeSieve.rad m then (1 : ℝ) else 0) := by
          rw [Finset.mul_sum]
      _ = LeanLab.PNTPort.LargeSieve.fC d *
            (((Finset.Icc 1 M).filter (fun m => d ∣ LeanLab.PNTPort.LargeSieve.rad m)).card : ℝ) := by
          congr 1
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  rw [hswap]
  -- the terms with `¬ Squarefree d` vanish, and on squarefree `d` the count is `M / d`
  have hcount : ∀ d ∈ Finset.Icc 1 M,
      (((Finset.Icc 1 M).filter (fun m => d ∣ LeanLab.PNTPort.LargeSieve.rad m)).card : ℝ) ≤
        ((M / d : ℕ) : ℝ) := by
    intro d hd
    rcases Nat.eq_zero_or_pos d with rfl | hd0
    · have hempty : (Finset.Icc 1 M).filter (fun m => (0 : ℕ) ∣ LeanLab.PNTPort.LargeSieve.rad m) = ∅ := by
        refine Finset.filter_eq_empty_iff.2 ?_
        intro m _ h0
        have hz : LeanLab.PNTPort.LargeSieve.rad m = 0 := Nat.zero_dvd.1 h0
        exact absurd hz (LeanLab.PNTPort.LargeSieve.rad_pos m).ne'
      rw [hempty, Finset.card_empty]
      simp
    have hIoc : Finset.Ioc 0 M = Finset.Icc 1 M := by
      ext x
      simp only [Finset.mem_Ioc, Finset.mem_Icc]
      omega
    by_cases hdsqf : Squarefree d
    · have hiff : ∀ m : ℕ, 1 ≤ m →
          (d ∣ LeanLab.PNTPort.LargeSieve.rad m ↔ d ∣ m) := by
        intro m hm1
        have hd_eq : d = ∏ p ∈ d.primeFactors, p :=
          (Nat.prod_primeFactors_of_squarefree hdsqf).symm
        constructor
        · intro hdvd
          have hsub : d.primeFactors ⊆ m.primeFactors := by
            intro p hp
            have hpd : p ∣ LeanLab.PNTPort.LargeSieve.rad m :=
              (Nat.dvd_of_mem_primeFactors hp).trans hdvd
            have hpp := Nat.prime_of_mem_primeFactors hp
            have hmem : p ∈ (LeanLab.PNTPort.LargeSieve.rad m).primeFactors :=
              Nat.mem_primeFactors.2 ⟨hpp, hpd, (LeanLab.PNTPort.LargeSieve.rad_pos m).ne'⟩
            rwa [LeanLab.PNTPort.LargeSieve.rad_pf m] at hmem
          calc d = ∏ p ∈ d.primeFactors, p := hd_eq
            _ ∣ ∏ p ∈ m.primeFactors, p := Finset.prod_dvd_prod_of_subset _ _ _ hsub
            _ ∣ m := Nat.prod_primeFactors_dvd m
        · intro hdvd
          have hsub : d.primeFactors ⊆ m.primeFactors :=
            Nat.primeFactors_mono hdvd (by omega : m ≠ 0)
          calc d = ∏ p ∈ d.primeFactors, p := hd_eq
            _ ∣ ∏ p ∈ m.primeFactors, p := Finset.prod_dvd_prod_of_subset _ _ _ hsub
            _ = LeanLab.PNTPort.LargeSieve.rad m := rfl
      have heq : (Finset.Icc 1 M).filter (fun m => d ∣ LeanLab.PNTPort.LargeSieve.rad m) =
          (Finset.Ioc 0 M).filter (fun m => d ∣ m) := by
        ext m
        rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc]
        constructor
        · rintro ⟨⟨h1, h2⟩, hdvd⟩
          exact ⟨⟨h1, h2⟩, (hiff m h1).1 hdvd⟩
        · rintro ⟨⟨h1, h2⟩, hdvd⟩
          exact ⟨⟨h1, h2⟩, (hiff m h1).2 hdvd⟩
      rw [heq, Nat.Ioc_filter_dvd_card_eq_div]
    · have hzero : (Finset.Icc 1 M).filter (fun m => d ∣ LeanLab.PNTPort.LargeSieve.rad m) = ∅ := by
        refine Finset.filter_eq_empty_iff.2 ?_
        intro m _ hdvd
        exact hdsqf ((LeanLab.PNTPort.LargeSieve.rad_sqf m).squarefree_of_dvd hdvd)
      rw [hzero]
      simp
  have hstep2 : ∑ d ∈ Finset.Icc 1 M, LeanLab.PNTPort.LargeSieve.fC d *
        (((Finset.Icc 1 M).filter (fun m => d ∣ LeanLab.PNTPort.LargeSieve.rad m)).card : ℝ) ≤
      (M : ℝ) * ∑ d ∈ (Finset.Icc 1 M).filter Squarefree,
        LeanLab.PNTPort.LargeSieve.fC d / (d : ℝ) := by
    have hzero : ∀ d ∈ Finset.Icc 1 M, ¬ Squarefree d →
        LeanLab.PNTPort.LargeSieve.fC d *
          (((Finset.Icc 1 M).filter (fun m => d ∣ LeanLab.PNTPort.LargeSieve.rad m)).card : ℝ) = 0 := by
      intro d _ hdsqf
      have hzero' : (Finset.Icc 1 M).filter (fun m => d ∣ LeanLab.PNTPort.LargeSieve.rad m) = ∅ := by
        refine Finset.filter_eq_empty_iff.2 ?_
        intro m _ hdvd
        exact hdsqf ((LeanLab.PNTPort.LargeSieve.rad_sqf m).squarefree_of_dvd hdvd)
      rw [hzero', Finset.card_empty]
      simp
    have hLHS : ∑ d ∈ Finset.Icc 1 M, LeanLab.PNTPort.LargeSieve.fC d *
          (((Finset.Icc 1 M).filter (fun m => d ∣ LeanLab.PNTPort.LargeSieve.rad m)).card : ℝ) =
        ∑ d ∈ (Finset.Icc 1 M).filter Squarefree, LeanLab.PNTPort.LargeSieve.fC d *
          (((Finset.Icc 1 M).filter (fun m => d ∣ LeanLab.PNTPort.LargeSieve.rad m)).card : ℝ) := by
      refine (Finset.sum_subset (Finset.filter_subset _ _) ?_).symm
      intro d hd hnot
      exact hzero d hd (fun hsq => hnot (Finset.mem_filter.2 ⟨hd, hsq⟩))
    rw [hLHS]
    calc ∑ d ∈ (Finset.Icc 1 M).filter Squarefree, LeanLab.PNTPort.LargeSieve.fC d *
          (((Finset.Icc 1 M).filter (fun m => d ∣ LeanLab.PNTPort.LargeSieve.rad m)).card : ℝ)
        ≤ ∑ d ∈ (Finset.Icc 1 M).filter Squarefree,
            LeanLab.PNTPort.LargeSieve.fC d * ((M / d : ℕ) : ℝ) := by
          refine Finset.sum_le_sum fun d hd => ?_
          exact mul_le_mul_of_nonneg_left (hcount d (Finset.mem_filter.1 hd).1)
            (LeanLab.PNTPort.LargeSieve.fC_nonneg d)
      _ ≤ ∑ d ∈ (Finset.Icc 1 M).filter Squarefree,
            (M : ℝ) * (LeanLab.PNTPort.LargeSieve.fC d / (d : ℝ)) := by
          refine Finset.sum_le_sum fun d hd => ?_
          obtain ⟨hdIcc, -⟩ := Finset.mem_filter.1 hd
          have hd1 : 1 ≤ d := (Finset.mem_Icc.1 hdIcc).1
          have hcast : ((M / d : ℕ) : ℝ) ≤ (M : ℝ) / (d : ℝ) := by
            rw [le_div_iff₀ (by exact_mod_cast hd1)]
            have hnat : (M / d) * d ≤ M := Nat.div_mul_le_self M d
            have hc : (((M / d) * d : ℕ) : ℝ) ≤ (M : ℝ) := by exact_mod_cast hnat
            push_cast at hc
            linarith
          calc LeanLab.PNTPort.LargeSieve.fC d * ((M / d : ℕ) : ℝ)
              ≤ LeanLab.PNTPort.LargeSieve.fC d * ((M : ℝ) / (d : ℝ)) :=
                mul_le_mul_of_nonneg_left hcast (LeanLab.PNTPort.LargeSieve.fC_nonneg d)
            _ = (M : ℝ) * (LeanLab.PNTPort.LargeSieve.fC d / (d : ℝ)) := by ring
      _ = (M : ℝ) * ∑ d ∈ (Finset.Icc 1 M).filter Squarefree,
            LeanLab.PNTPort.LargeSieve.fC d / (d : ℝ) := by rw [Finset.mul_sum]
  refine hstep2.trans ?_
  have hb := sum_sqf_fC_div_le M
  have hM : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg M
  calc (M : ℝ) * ∑ d ∈ (Finset.Icc 1 M).filter Squarefree,
        LeanLab.PNTPort.LargeSieve.fC d / (d : ℝ)
      ≤ (M : ℝ) * Real.exp 16 := mul_le_mul_of_nonneg_left hb hM
    _ = Real.exp 16 * (M : ℝ) := by ring

/-- `φ a * φ b ≤ φ (a * b)`: the totient is submultiplicative, from
`φ (gcd a b) * φ (a * b) = φ a * φ b * gcd a b` and `φ (gcd a b) ≤ gcd a b`. -/
private lemma totient_mul_le (a b : ℕ) : a.totient * b.totient ≤ (a * b).totient := by
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · simp
  rcases Nat.eq_zero_or_pos b with rfl | hb
  · simp
  have h := Nat.totient_gcd_mul_totient_mul a b
  have hg : 0 < a.gcd b := Nat.gcd_pos_of_pos_left b ha
  have hle : (a.gcd b).totient ≤ a.gcd b := Nat.totient_le _
  have h1 : 0 < a.totient := Nat.totient_pos.2 ha
  have h2 : 0 < b.totient := Nat.totient_pos.2 hb
  have h3 : 0 < (a.gcd b).totient := Nat.totient_pos.2 hg
  nlinarith

/-- The shift weight is submultiplicative: `f (a * b) ≤ f a * f b` for `a, b ≥ 1`. -/
private lemma weight_mul_le {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    (((a * b : ℕ) : ℝ) / (((a * b).totient : ℕ) : ℝ)) ^ 2 ≤
      (((a : ℕ) : ℝ) / ((a.totient : ℕ) : ℝ)) ^ 2 *
        (((b : ℕ) : ℝ) / ((b.totient : ℕ) : ℝ)) ^ 2 := by
  have h0a : 0 < a := by omega
  have h0b : 0 < b := by omega
  have htab : a.totient * b.totient ≤ (a * b).totient := totient_mul_le a b
  have h1 : (0 : ℝ) < (a.totient : ℝ) := by exact_mod_cast Nat.totient_pos.2 h0a
  have h2 : (0 : ℝ) < (b.totient : ℝ) := by exact_mod_cast Nat.totient_pos.2 h0b
  have h3 : (0 : ℝ) < (((a * b).totient : ℕ) : ℝ) := by
    exact_mod_cast Nat.totient_pos.2 (Nat.mul_pos h0a h0b)
  have hsq : (((a.totient : ℝ)) * (b.totient : ℝ)) ^ 2 ≤ ((((a * b).totient : ℕ) : ℝ)) ^ 2 := by
    have hle : ((a.totient : ℝ)) * (b.totient : ℝ) ≤ (((a * b).totient : ℕ) : ℝ) := by
      exact_mod_cast htab
    have hnn : (0 : ℝ) ≤ ((a.totient : ℝ)) * (b.totient : ℝ) := by positivity
    nlinarith
  have hL : (((a * b : ℕ) : ℝ)) ^ 2 / ((((a * b).totient : ℕ) : ℝ)) ^ 2 ≤
      (((a * b : ℕ) : ℝ)) ^ 2 / (((a.totient : ℝ)) * (b.totient : ℝ)) ^ 2 :=
    div_le_div_of_nonneg_left (by positivity) (by positivity) hsq
  have hR : (((a * b : ℕ) : ℝ)) ^ 2 / (((a.totient : ℝ)) * (b.totient : ℝ)) ^ 2 =
      (((a : ℕ) : ℝ) / ((a.totient : ℕ) : ℝ)) ^ 2 *
        (((b : ℕ) : ℝ) / ((b.totient : ℕ) : ℝ)) ^ 2 := by
    push_cast
    field_simp
  rw [div_pow]
  linarith [hL, hR]

/-- **The shift weights of the off diagonal pairs have a bounded mean.**  On the pairs `(k, k + u)`
the shift is `2u(2k + u + 1)`, so `f (2u(2k+u+1)) ≤ 4 f u * f (2k+u+1)`, and each factor has mean
`O (K)` by `mean_shift_weight`: `∑_{k, u ≤ K} f (2u(2k+u+1)) ≤ 4 e ^ 32 (K+1)(3K+2)`. -/
private lemma sum_shift_weight_le (K : ℕ) :
    ∑ k ∈ Finset.range (K + 1), ∑ u ∈ Finset.range (K + 1),
        (if u = 0 then 0 else
          (((2 * u * (2 * k + u + 1) : ℕ) : ℝ) /
            (((2 * u * (2 * k + u + 1)).totient : ℕ) : ℝ)) ^ 2)
      ≤ 4 * (Real.exp 16 * ((K : ℝ) + 1)) * (Real.exp 16 * (3 * (K : ℝ) + 2)) := by
  have hw2 : (((2 : ℕ) : ℝ) / (((2 : ℕ).totient : ℕ) : ℝ)) ^ 2 = 4 := by
    norm_num [Nat.totient_two]
  have hstep : ∀ k ∈ Finset.range (K + 1), ∀ u ∈ Finset.range (K + 1),
      (if u = 0 then 0 else
        (((2 * u * (2 * k + u + 1) : ℕ) : ℝ) /
          (((2 * u * (2 * k + u + 1)).totient : ℕ) : ℝ)) ^ 2)
      ≤ 4 * ((((u : ℕ) : ℝ) / ((u.totient : ℕ) : ℝ)) ^ 2 *
          ((((2 * k + u + 1 : ℕ) : ℝ)) / (((2 * k + u + 1).totient : ℕ) : ℝ)) ^ 2) := by
    intro k hk u hu
    rcases Nat.eq_zero_or_pos u with rfl | hu0
    · simp
    · rw [if_neg hu0.ne',
        show (2 * u * (2 * k + u + 1) : ℕ) = 2 * (u * (2 * k + u + 1)) by ring]
      have hA := weight_mul_le (a := 2) (b := u * (2 * k + u + 1)) (by omega : 1 ≤ 2)
        (Nat.mul_pos hu0 (by omega : 0 < 2 * k + u + 1))
      have hB := weight_mul_le (a := u) (b := 2 * k + u + 1) hu0 (by omega : 1 ≤ 2 * k + u + 1)
      calc (((2 * (u * (2 * k + u + 1)) : ℕ) : ℝ) /
            (((2 * (u * (2 * k + u + 1))).totient : ℕ) : ℝ)) ^ 2
          ≤ ((((2 : ℕ) : ℝ) / (((2 : ℕ).totient : ℕ) : ℝ)) ^ 2 *
              ((((u * (2 * k + u + 1) : ℕ) : ℝ) /
                (((u * (2 * k + u + 1)).totient : ℕ) : ℝ)) ^ 2)) := hA
        _ = 4 * ((((u * (2 * k + u + 1) : ℕ) : ℝ) /
                (((u * (2 * k + u + 1)).totient : ℕ) : ℝ)) ^ 2) := by rw [hw2]
        _ ≤ 4 * (((((u : ℕ) : ℝ) / ((u.totient : ℕ) : ℝ)) ^ 2 *
              ((((2 * k + u + 1 : ℕ) : ℝ)) /
                (((2 * k + u + 1).totient : ℕ) : ℝ)) ^ 2)) :=
            mul_le_mul_of_nonneg_left hB (by norm_num)
  refine (Finset.sum_le_sum fun k hk => Finset.sum_le_sum (hstep k hk)).trans ?_
  have hfac2 : ∑ k ∈ Finset.range (K + 1), ∑ u ∈ Finset.range (K + 1),
        (4 * ((((u : ℕ) : ℝ) / ((u.totient : ℕ) : ℝ)) ^ 2 *
          ((((2 * k + u + 1 : ℕ) : ℝ)) / (((2 * k + u + 1).totient : ℕ) : ℝ)) ^ 2))
      = 4 * ∑ k ∈ Finset.range (K + 1), ∑ u ∈ Finset.range (K + 1),
        ((((u : ℕ) : ℝ) / ((u.totient : ℕ) : ℝ)) ^ 2 *
          ((((2 * k + u + 1 : ℕ) : ℝ)) / (((2 * k + u + 1).totient : ℕ) : ℝ)) ^ 2) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => (Finset.mul_sum _ _ _).symm
  have hfac1 : ∑ k ∈ Finset.range (K + 1), ∑ u ∈ Finset.range (K + 1),
        ((((u : ℕ) : ℝ) / ((u.totient : ℕ) : ℝ)) ^ 2 *
          ((((2 * k + u + 1 : ℕ) : ℝ)) / (((2 * k + u + 1).totient : ℕ) : ℝ)) ^ 2)
      = ∑ u ∈ Finset.range (K + 1), ((((u : ℕ) : ℝ) / ((u.totient : ℕ) : ℝ)) ^ 2 *
          ∑ k ∈ Finset.range (K + 1),
            ((((2 * k + u + 1 : ℕ) : ℝ)) / (((2 * k + u + 1).totient : ℕ) : ℝ)) ^ 2) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun u _ => (Finset.mul_sum _ _ _).symm
  rw [hfac2, hfac1]
  have hupper : ∑ u ∈ Finset.range (K + 1),
        ((((u : ℕ) : ℝ) / ((u.totient : ℕ) : ℝ)) ^ 2) ≤ Real.exp 16 * ((K : ℝ) + 1) := by
    let H : ℕ → ℝ := fun v => (((v : ℕ) : ℝ) / ((v.totient : ℕ) : ℝ)) ^ 2
    have h0 : (0 : ℕ) ∉ Finset.Icc 1 K := by simp
    have hrange : ∑ u ∈ Finset.range (K + 1), H u = ∑ u ∈ Finset.Icc 1 K, H u := by
      rw [show Finset.range (K + 1) = insert 0 (Finset.Icc 1 K) from by
        ext x
        simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
        omega]
      rw [Finset.sum_insert h0]
      simp [H]
    have hmean := mean_shift_weight K
    have hK : (0 : ℝ) ≤ (K : ℝ) := Nat.cast_nonneg K
    have he : (0 : ℝ) < Real.exp 16 := Real.exp_pos 16
    calc ∑ u ∈ Finset.range (K + 1), ((((u : ℕ) : ℝ) / ((u.totient : ℕ) : ℝ)) ^ 2)
        = ∑ u ∈ Finset.range (K + 1), H u := rfl
      _ = ∑ u ∈ Finset.Icc 1 K, H u := hrange
      _ = ∑ u ∈ Finset.Icc 1 K, ((((u : ℕ) : ℝ) / ((u.totient : ℕ) : ℝ)) ^ 2) := rfl
      _ ≤ Real.exp 16 * (K : ℝ) := hmean
      _ ≤ Real.exp 16 * ((K : ℝ) + 1) := by nlinarith
  have hinner : ∀ u : ℕ, u ≤ K → ∑ k ∈ Finset.range (K + 1),
        ((((2 * k + u + 1 : ℕ) : ℝ)) / (((2 * k + u + 1).totient : ℕ) : ℝ)) ^ 2
      ≤ Real.exp 16 * (3 * (K : ℝ) + 2) := by
    intro u huK
    let H : ℕ → ℝ := fun v => (((v : ℕ) : ℝ) / ((v.totient : ℕ) : ℝ)) ^ 2
    have hstep1 : ∑ k ∈ Finset.range (K + 1), H (2 * k + u + 1)
        = ∑ v ∈ (Finset.range (K + 1)).image (fun k => 2 * k + u + 1), H v :=
      (Finset.sum_image (f := H) (g := fun k => 2 * k + u + 1)
        (fun k1 _ k2 _ h => by simp only at h; omega)).symm
    have hsub : (Finset.range (K + 1)).image (fun k => 2 * k + u + 1) ⊆
        Finset.range (3 * K + 2) := by
      intro v hv
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hv
      rw [Finset.mem_range] at hk ⊢
      omega
    have hmono : ∑ v ∈ (Finset.range (K + 1)).image (fun k => 2 * k + u + 1), H v
        ≤ ∑ v ∈ Finset.range (3 * K + 2), H v :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun v _ _ => by positivity)
    have h0 : (0 : ℕ) ∉ Finset.Icc 1 (3 * K + 1) := by simp
    have hrange : ∑ v ∈ Finset.range (3 * K + 2), H v
        = ∑ v ∈ Finset.Icc 1 (3 * K + 1), H v := by
      rw [show Finset.range (3 * K + 2) = insert 0 (Finset.Icc 1 (3 * K + 1)) from by
        ext x
        simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
        omega]
      rw [Finset.sum_insert h0]
      simp [H]
    have hmean := mean_shift_weight (3 * K + 1)
    have hcast : ((3 * K + 1 : ℕ) : ℝ) = 3 * (K : ℝ) + 1 := by push_cast; ring
    rw [hcast] at hmean
    calc ∑ k ∈ Finset.range (K + 1),
          ((((2 * k + u + 1 : ℕ) : ℝ)) / (((2 * k + u + 1).totient : ℕ) : ℝ)) ^ 2
        = ∑ k ∈ Finset.range (K + 1), H (2 * k + u + 1) := rfl
      _ ≤ ∑ v ∈ Finset.range (3 * K + 2), H v := hstep1.trans_le hmono
      _ = ∑ v ∈ Finset.Icc 1 (3 * K + 1), H v := hrange
      _ = ∑ v ∈ Finset.Icc 1 (3 * K + 1),
            ((((v : ℕ) : ℝ)) / ((v.totient : ℕ) : ℝ)) ^ 2 := rfl
      _ ≤ Real.exp 16 * (3 * (K : ℝ) + 1) := hmean
      _ ≤ Real.exp 16 * (3 * (K : ℝ) + 2) := by nlinarith [Real.exp_pos 16]
  calc 4 * ∑ u ∈ Finset.range (K + 1),
        ((((u : ℕ) : ℝ) / ((u.totient : ℕ) : ℝ)) ^ 2 *
          ∑ k ∈ Finset.range (K + 1),
            ((((2 * k + u + 1 : ℕ) : ℝ)) / (((2 * k + u + 1).totient : ℕ) : ℝ)) ^ 2)
      ≤ 4 * ∑ u ∈ Finset.range (K + 1),
          ((((u : ℕ) : ℝ) / ((u.totient : ℕ) : ℝ)) ^ 2 *
            (Real.exp 16 * (3 * (K : ℝ) + 2))) := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun u hu => ?_) (by norm_num)
        exact mul_le_mul_of_nonneg_left (hinner u (Nat.lt_succ_iff.1 (Finset.mem_range.1 hu))) (by positivity)
    _ = 4 * (Real.exp 16 * (3 * (K : ℝ) + 2)) *
          ∑ u ∈ Finset.range (K + 1), ((((u : ℕ) : ℝ) / ((u.totient : ℕ) : ℝ)) ^ 2) := by
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun u _ => by ring
    _ ≤ 4 * (Real.exp 16 * (3 * (K : ℝ) + 2)) * (Real.exp 16 * ((K : ℝ) + 1)) := by
        refine mul_le_mul_of_nonneg_left hupper (by positivity)
    _ = 4 * (Real.exp 16 * ((K : ℝ) + 1)) * (Real.exp 16 * (3 * (K : ℝ) + 2)) := by ring

/-- **The off diagonal sum is a double count.**  `R n * (R n - 1)` counts the ordered pairs
`k ≠ l` of primes `4n+1-2k(k+1)`, `4n+1-2l(l+1)`, and every such `k` is at most `sqrt (2X) + 1`, so
the sum is at most the sum over `k, l ≤ sqrt (2X) + 1` of the number of `n ≤ X` with both prime. -/
private lemma offdiag_double_count (R : ℕ → ℕ)
    (hRdef : ∀ n : ℕ, R n = ((Finset.range (4 * n + 2)).filter
        (fun k => (4 * n + 1 - 2 * k * (k + 1)).Prime)).card)
    (X : ℕ) :
    ∑ n ∈ Finset.Icc 1 X, (R n : ℝ) * ((R n : ℝ) - 1)
      ≤ ∑ k ∈ Finset.range (Nat.sqrt (2 * X) + 2),
          ∑ l ∈ Finset.range (Nat.sqrt (2 * X) + 2),
            (((Finset.Icc 1 X).filter (fun n =>
              (4 * n + 1 - 2 * k * (k + 1)).Prime ∧
              (4 * n + 1 - 2 * l * (l + 1)).Prime)).card : ℝ) := by
  classical
  set Kf := Finset.range (Nat.sqrt (2 * X) + 2) with hKf
  have hsub : ∀ n ∈ Finset.Icc 1 X, ((Finset.range (4 * n + 2)).filter
      (fun k => (4 * n + 1 - 2 * k * (k + 1)).Prime)) ⊆ Kf := by
    intro n hn k hk
    rw [Finset.mem_filter, Finset.mem_range] at hk
    obtain ⟨-, hprime⟩ := hk
    have h2 := hprime.two_le
    have hnX : n ≤ X := (Finset.mem_Icc.1 hn).2
    have h1 : 2 * k * (k + 1) ≤ 4 * n + 1 := by omega
    have h3 : k * k ≤ 2 * X := by nlinarith
    have h4 : k ≤ Nat.sqrt (2 * X) := Nat.le_sqrt.2 h3
    rw [hKf, Finset.mem_range]
    omega
  have hkey : ∀ c : ℕ, (c : ℝ) * ((c : ℝ) - 1) = ((c * c - c : ℕ) : ℝ) := by
    intro c
    rcases c with _ | m
    · simp
    · rw [show ((m + 1) * (m + 1) - (m + 1) : ℕ) = (m + 1) * m by
        rw [show (m + 1) * (m + 1) = (m + 1) * m + (m + 1) by ring, Nat.add_sub_cancel]]
      push_cast
      ring
  have hmid : ∑ n ∈ Finset.Icc 1 X, (R n : ℝ) * ((R n : ℝ) - 1)
      ≤ ∑ n ∈ Finset.Icc 1 X, ∑ k ∈ Kf, ∑ l ∈ Kf,
          (if k ≠ l ∧ (4 * n + 1 - 2 * k * (k + 1)).Prime ∧
              (4 * n + 1 - 2 * l * (l + 1)).Prime then (1 : ℝ) else 0) := by
    refine Finset.sum_le_sum fun n hn => ?_
    -- the pointwise bound
    set s := (Finset.range (4 * n + 2)).filter
      (fun k => (4 * n + 1 - 2 * k * (k + 1)).Prime) with hs
    have hR : (R n : ℝ) * ((R n : ℝ) - 1) = ((s.offDiag).card : ℝ) := by
      have hRn : R n = s.card := hRdef n
      rw [hRn, Finset.offDiag_card]
      exact hkey s.card
    rw [hR]
    have hsub2 : s.offDiag ⊆ (Kf ×ˢ Kf).filter (fun p : ℕ × ℕ =>
        p.1 ≠ p.2 ∧ (4 * n + 1 - 2 * p.1 * (p.1 + 1)).Prime ∧
          (4 * n + 1 - 2 * p.2 * (p.2 + 1)).Prime) := by
      intro p hp
      rw [Finset.mem_offDiag] at hp
      obtain ⟨h1, h2, h3⟩ := hp
      have h1' := hsub n hn h1
      have h2' := hsub n hn h2
      rw [Finset.mem_filter, Finset.mem_product]
      exact ⟨⟨h1', h2'⟩, h3, (Finset.mem_filter.1 h1).2, (Finset.mem_filter.1 h2).2⟩
    refine (Nat.cast_le.2 (Finset.card_le_card hsub2)).trans (le_of_eq ?_)
    have hcard2 : (((Kf ×ˢ Kf).filter (fun p : ℕ × ℕ =>
        p.1 ≠ p.2 ∧ (4 * n + 1 - 2 * p.1 * (p.1 + 1)).Prime ∧
          (4 * n + 1 - 2 * p.2 * (p.2 + 1)).Prime)).card : ℝ) =
        ∑ k ∈ Kf, ∑ l ∈ Kf,
          (if k ≠ l ∧ (4 * n + 1 - 2 * k * (k + 1)).Prime ∧
              (4 * n + 1 - 2 * l * (l + 1)).Prime then (1 : ℝ) else 0) := by
      rw [Finset.card_filter]
      push_cast
      rw [Finset.sum_product]
    exact hcard2
  refine hmid.trans ?_
  -- swap the sums and bound each pair count
  have hswap : ∑ n ∈ Finset.Icc 1 X, ∑ k ∈ Kf, ∑ l ∈ Kf,
        (if k ≠ l ∧ (4 * n + 1 - 2 * k * (k + 1)).Prime ∧
            (4 * n + 1 - 2 * l * (l + 1)).Prime then (1 : ℝ) else 0)
      = ∑ k ∈ Kf, ∑ l ∈ Kf, ∑ n ∈ Finset.Icc 1 X,
        (if k ≠ l ∧ (4 * n + 1 - 2 * k * (k + 1)).Prime ∧
            (4 * n + 1 - 2 * l * (l + 1)).Prime then (1 : ℝ) else 0) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_comm]
  rw [hswap]
  refine Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun l _ => ?_
  have h1 : ∑ n ∈ Finset.Icc 1 X,
        (if k ≠ l ∧ (4 * n + 1 - 2 * k * (k + 1)).Prime ∧
            (4 * n + 1 - 2 * l * (l + 1)).Prime then (1 : ℝ) else 0)
      = (((Finset.Icc 1 X).filter (fun n => k ≠ l ∧
            (4 * n + 1 - 2 * k * (k + 1)).Prime ∧
            (4 * n + 1 - 2 * l * (l + 1)).Prime)).card : ℝ) := by
    rw [Finset.card_filter]
    push_cast
    simp only [Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  rw [h1]
  refine Nat.cast_le.2 (Finset.card_le_card ?_)
  intro n hn
  rw [Finset.mem_filter] at hn ⊢
  exact ⟨hn.1, hn.2.2.1, hn.2.2.2⟩

/-- The same weight sum, indexed by the pair `(k, l)` with `k < l`: the shift is
`2(l-k)(l+k+1) = 2u(2k+u+1)` with `u = l - k`, so `sum_shift_weight_le` applies. -/
private lemma pair_weight_sum_le (K : ℕ) :
    ∑ k ∈ Finset.range (K + 1), ∑ l ∈ Finset.range (K + 1),
        (if k < l then (((2 * (l - k) * (k + l + 1) : ℕ) : ℝ) /
          (((2 * (l - k) * (k + l + 1)).totient : ℕ) : ℝ)) ^ 2 else 0)
      ≤ 4 * (Real.exp 16 * ((K : ℝ) + 1)) * (Real.exp 16 * (3 * (K : ℝ) + 2)) := by
  have hpt : ∀ k ∈ Finset.range (K + 1), ∑ l ∈ Finset.range (K + 1),
        (if k < l then (((2 * (l - k) * (k + l + 1) : ℕ) : ℝ) /
          (((2 * (l - k) * (k + l + 1)).totient : ℕ) : ℝ)) ^ 2 else 0)
      ≤ ∑ u ∈ Finset.range (K + 1),
        (if u = 0 then 0 else (((2 * u * (2 * k + u + 1) : ℕ) : ℝ) /
          (((2 * u * (2 * k + u + 1)).totient : ℕ) : ℝ)) ^ 2) := by
    intro k hk
    let H : ℕ → ℝ := fun u => if u = 0 then 0 else
      (((2 * u * (2 * k + u + 1) : ℕ) : ℝ) /
        (((2 * u * (2 * k + u + 1)).totient : ℕ) : ℝ)) ^ 2
    have h1 : ∑ l ∈ Finset.range (K + 1),
          (if k < l then (((2 * (l - k) * (k + l + 1) : ℕ) : ℝ) /
            (((2 * (l - k) * (k + l + 1)).totient : ℕ) : ℝ)) ^ 2 else 0)
        = ∑ l ∈ Finset.range (K + 1), (if k < l then H (l - k) else 0) := by
      refine Finset.sum_congr rfl fun l _ => ?_
      split_ifs with h
      · have hne : l - k ≠ 0 := by omega
        have harg : 2 * (l - k) * (k + l + 1) = 2 * (l - k) * (2 * k + (l - k) + 1) := by
          have : 2 * k + (l - k) + 1 = k + l + 1 := by omega
          rw [this]
        simp only [H, hne, if_false, harg]
      · rfl
    rw [h1, ← Finset.sum_filter]
    have h3 : ∑ l ∈ (Finset.range (K + 1)).filter (fun l => k < l), H (l - k)
        = ∑ u ∈ ((Finset.range (K + 1)).filter (fun l => k < l)).image (fun l => l - k), H u :=
      (Finset.sum_image (f := H) (g := fun l => l - k) (fun l1 hl1 l2 hl2 h => by
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hl1 hl2
        obtain ⟨-, h1⟩ := hl1
        obtain ⟨-, h2⟩ := hl2
        have e1 : l1 - k + k = l1 := Nat.sub_add_cancel (le_of_lt h1)
        have e2 : l2 - k + k = l2 := Nat.sub_add_cancel (le_of_lt h2)
        simp only [] at h
        omega)).symm
    rw [h3]
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun u _ _ => ?_)
    · intro u hu
      obtain ⟨l, hl, rfl⟩ := Finset.mem_image.1 hu
      rw [Finset.mem_filter, Finset.mem_range] at hl
      rw [Finset.mem_range]
      omega
    · simp only [H]
      split_ifs with h0
      · simp
      · positivity
  exact (Finset.sum_le_sum hpt).trans (sum_shift_weight_le K)

/-- **One pair of shifts.**  For `k < l` the smaller prime is `4n+1-2l(l+1)`, and shifting it by
`h = 2(l-k)(l+k+1)` gives `4n+1-2k(k+1)`; so the pairs `(n, k, l)` inject into the prime pairs of
shift `h` below `4X + 1`, which `shift_upper_montgomery` bounds. -/
private lemma pair_count_le (X Q : ℕ) (hQ : 3 ≤ Q) {k l : ℕ} (hkl : k < l) :
    (((Finset.Icc 1 X).filter (fun n =>
        (4 * n + 1 - 2 * k * (k + 1)).Prime ∧
        (4 * n + 1 - 2 * l * (l + 1)).Prime)).card : ℝ)
      ≤ (Q : ℝ) + (((4 * X + 1 : ℕ) : ℝ) + 2 * (Q : ℝ) ^ 2) *
        ((((2 * (l - k) * (k + l + 1) : ℕ) : ℝ) /
          (((2 * (l - k) * (k + l + 1)).totient : ℕ) : ℝ)) ^ 2) /
        (Real.log ((Q : ℝ) + 1) ^ 2 / 2 - 3 / 4) := by
  classical
  obtain ⟨d, hld⟩ := Nat.exists_eq_add_of_le (le_of_lt hkl)
  subst hld
  have hd : 1 ≤ d := by omega
  set h := 2 * d * (2 * k + d + 1) with hh
  have hsub : 2 * ((k + d) - k) * (k + (k + d) + 1) = h := by
    rw [hh, show (k + d) - k = d from Nat.add_sub_cancel_left k d]
    ring
  have hh2 : 2 ≤ h := by
    rw [hh]
    nlinarith
  have hhev : Even h := ⟨d * (2 * k + d + 1), by rw [hh]; ring⟩
  set φ : ℕ → ℕ := fun n => 4 * n + 1 - 2 * (k + d) * (k + d + 1) with hφ
  set F := (Finset.Icc 1 X).filter (fun n =>
      (4 * n + 1 - 2 * k * (k + 1)).Prime ∧
      (4 * n + 1 - 2 * (k + d) * ((k + d) + 1)).Prime) with hF
  set G := (Finset.Icc 1 (4 * X + 1)).filter (fun q => q.Prime ∧ (q + h).Prime) with hG
  have hle_of_prime : ∀ n : ℕ,
      2 * (k + d) * (k + d + 1) ≤ 4 * n + 1 ∨
        ¬(4 * n + 1 - 2 * (k + d) * (k + d + 1)).Prime := by
    intro n
    rcases Nat.lt_or_ge (4 * n + 1) (2 * (k + d) * (k + d + 1)) with hlt | hge
    · right
      rw [Nat.sub_eq_zero_of_le (le_of_lt hlt)]
      exact Nat.not_prime_zero
    · exact Or.inl hge
  have hinj : ∀ n1 ∈ F, ∀ n2 ∈ F, φ n1 = φ n2 → n1 = n2 := by
    intro n1 hn1 n2 hn2 hφEq
    rw [hF, Finset.mem_filter, Finset.mem_Icc] at hn1 hn2
    obtain ⟨⟨-, -⟩, -, hpl1⟩ := hn1
    obtain ⟨⟨-, -⟩, -, hpl2⟩ := hn2
    have b1 : 2 * (k + d) * (k + d + 1) ≤ 4 * n1 + 1 := by
      rcases hle_of_prime n1 with h | h
      · exact h
      · exact absurd hpl1 h
    have b2 : 2 * (k + d) * (k + d + 1) ≤ 4 * n2 + 1 := by
      rcases hle_of_prime n2 with h | h
      · exact h
      · exact absurd hpl2 h
    simp only [hφ] at hφEq
    omega
  have hmap : ∀ n ∈ F, φ n ∈ G := by
    intro n hn
    rw [hF, Finset.mem_filter, Finset.mem_Icc] at hn
    obtain ⟨⟨hn1, hnX⟩, hpk, hpl⟩ := hn
    have e_alg : 2 * (k + d) * (k + d + 1) = 2 * k * (k + 1) + h := by
      rw [hh]; ring
    have hB : 2 * (k + d) * (k + d + 1) ≤ 4 * n + 1 := by
      rcases hle_of_prime n with h | h
      · exact h
      · exact absurd hpl h
    have hbound : 2 * k * (k + 1) + h ≤ 4 * n + 1 := by
      rw [← e_alg]
      exact hB
    have hle : 2 * k * (k + 1) ≤ 4 * n + 1 := le_trans (Nat.le_add_right _ h) hbound
    have hkey : φ n + h = 4 * n + 1 - 2 * k * (k + 1) := by
      simp only [hφ]
      rw [e_alg, ← Nat.sub_sub, Nat.sub_add_cancel]
      exact (Nat.le_sub_iff_add_le hle).2 (by rw [add_comm]; exact hbound)
    rw [hG, Finset.mem_filter, Finset.mem_Icc]
    refine ⟨⟨?_, ?_⟩, hpl, ?_⟩
    · simp only [hφ]
      exact le_trans (by norm_num : 1 ≤ 2) hpl.two_le
    · calc 4 * n + 1 - 2 * (k + d) * (k + d + 1) ≤ 4 * n + 1 := Nat.sub_le _ _
        _ ≤ 4 * X + 1 := by
            exact Nat.add_le_add_right (Nat.mul_le_mul_left 4 hnX) 1
    · rw [hkey]
      exact hpk
  have hcard : (F.card : ℝ) ≤ (G.card : ℝ) := by
    have h1 : (F.image φ).card = F.card := Finset.card_image_of_injOn hinj
    rw [← h1]
    refine Nat.cast_le.2 (Finset.card_le_card ?_)
    intro q hq
    obtain ⟨n, hn, rfl⟩ := Finset.mem_image.1 hq
    exact hmap n hn
  refine hcard.trans ?_
  rw [hsub]
  exact shift_upper_montgomery (4 * X + 1) Q h (by omega) hQ hh2 hhev

/-- Additivity of a double sum. -/
private lemma double_sum_add (s t : Finset ℕ) (f g : ℕ → ℕ → ℝ) :
    ∑ k ∈ s, ∑ l ∈ t, (f k l + g k l) = (∑ k ∈ s, ∑ l ∈ t, f k l) + ∑ k ∈ s, ∑ l ∈ t, g k l := by
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun k _ => Finset.sum_add_distrib

/-- Pulling a constant out of a double sum. -/
private lemma double_sum_const_mul (s t : Finset ℕ) (c : ℝ) (f : ℕ → ℕ → ℝ) :
    ∑ k ∈ s, ∑ l ∈ t, c * f k l = c * ∑ k ∈ s, ∑ l ∈ t, f k l := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.mul_sum]

set_option maxHeartbeats 2000000

/-- LEAF: off diagonal part of the second moment step in the Cauchy-Schwarz route to positive
density.  Class HARD.  For the triangular count `R n`, the number of `k` with `4n + 1 - 2k(k+1)`
prime, the sum of `R n * (R n - 1)` over the representable `n ≤ X` is at most
`b * X ^ 2 / (log X) ^ 2` for a fixed `b > 0` and all large `X`.  The sum counts triples
`(n, k, l)` with `k ≠ l` and both `p = 4n + 1 - 2k(k+1)` and `p + h` prime, where
`h = 2 (k (k+1) - l (l+1)) ≠ 0`; an upper bound sieve, Selberg or Brun, bounds each shift by a
constant times the singular series of `h` times `X / (log X) ^ 2`, there are about `X` pairs
`(k, l)`, and the singular series has bounded mean over them.  The diagonal `k = l` is not part
of this leaf; it is proved above. -/
theorem leaf_offdiag_second_moment (R : ℕ → ℕ)
    (hRdef : ∀ n : ℕ, R n = ((Finset.range (4 * n + 2)).filter
        (fun k => (4 * n + 1 - 2 * k * (k + 1)).Prime)).card) :
    ∃ b : ℝ, 0 < b ∧ ∀ᶠ X : ℕ in Filter.atTop,
      Finset.sum ((Finset.Icc 1 X).filter (fun n => IsEuler (8 * n + 3)))
          (fun n => (R n : ℝ) * ((R n : ℝ) - 1))
        ≤ b * (X : ℝ) ^ 2 / (Real.log (X : ℝ)) ^ 2 := by
  classical
  refine ⟨1000000 * Real.exp 32, by positivity, ?_⟩
  have hlog20 : ∀ᶠ X : ℕ in Filter.atTop, 20 ≤ Real.log (X : ℝ) := by
    have h : Filter.Tendsto (fun X : ℕ => Real.log (X : ℝ)) Filter.atTop Filter.atTop :=
      Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
    exact h.eventually (Filter.eventually_ge_atTop 20)
  filter_upwards [hlog20, log_sq_mul_le, Filter.eventually_ge_atTop 16] with X hlog20 hlsq hX16
  have hlog4 : 4 ≤ Real.log (X : ℝ) := by linarith
  have hX16' : (16 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX16
  have hXsign : (0 : ℝ) < (X : ℝ) := by linarith
  have hlogpos : 0 < Real.log (X : ℝ) := by linarith
  have hlogsq_pos : 0 < Real.log (X : ℝ) ^ 2 := by positivity
  set K := Nat.sqrt (2 * X) + 2 with hKdef
  set Q := Nat.sqrt X with hQdef
  have hQ3 : 3 ≤ Q := by
    have h9 : 3 * 3 ≤ X := by omega
    have hsqrt : 3 ≤ Nat.sqrt X := Nat.le_sqrt.2 h9
    rw [hQdef]; exact hsqrt
  have hsqrtX : (4 : ℝ) ≤ Real.sqrt (X : ℝ) := by
    rw [show (4 : ℝ) = Real.sqrt 16 by
      rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by linarith)
  have hX2 : Real.sqrt (X : ℝ) * Real.sqrt (X : ℝ) = (X : ℝ) :=
    Real.mul_self_sqrt (le_of_lt hXsign)
  have hKle : (K : ℝ) ≤ 4 * Real.sqrt (X : ℝ) := by
    have h2 : ((Nat.sqrt (2 * X) : ℕ) : ℝ) ≤ Real.sqrt (2 * (X : ℝ)) := by
      have h3 := Real.nat_sqrt_le_real_sqrt (a := 2 * X)
      have hcast : ((2 * X : ℕ) : ℝ) = 2 * (X : ℝ) := by push_cast; ring
      rw [hcast] at h3
      exact h3
    have h3 : Real.sqrt (2 * (X : ℝ)) ≤ 2 * Real.sqrt (X : ℝ) := by
      have hsq : Real.sqrt (2 * (X : ℝ)) * Real.sqrt (2 * (X : ℝ)) = 2 * (X : ℝ) :=
        Real.mul_self_sqrt (by positivity)
      have hsq2 : (2 * Real.sqrt (X : ℝ)) * (2 * Real.sqrt (X : ℝ)) = 4 * (X : ℝ) := by
        nlinarith [hX2]
      nlinarith [Real.sqrt_nonneg (2 * (X : ℝ)), Real.sqrt_nonneg (X : ℝ)]
    calc (K : ℝ) = (Nat.sqrt (2 * X) : ℝ) + 2 := by rw [hKdef]; push_cast; ring
      _ ≤ Real.sqrt (2 * (X : ℝ)) + 2 := by linarith
      _ ≤ 4 * Real.sqrt (X : ℝ) := by linarith
  have hKpos : (0 : ℝ) ≤ (K : ℝ) := Nat.cast_nonneg K
  have hQle : (Q : ℝ) ≤ Real.sqrt (X : ℝ) := by
    have h := Real.nat_sqrt_le_real_sqrt (a := X)
    rw [hQdef]
    simpa using h
  have hQle2 : (Q : ℝ) ^ 2 ≤ (X : ℝ) := by nlinarith [hQle, Real.sqrt_nonneg (X : ℝ), hX2]
  have hQnn : (0 : ℝ) ≤ (Q : ℝ) := Nat.cast_nonneg Q
  have hlogsqX : Real.log (X : ℝ) ^ 2 ≤ Real.sqrt (X : ℝ) := by
    have h1 : Real.log (X : ℝ) ^ 2 * (Real.sqrt (2 * (X : ℝ)) + 1) ≤ (X : ℝ) := hlsq
    have hpos : 0 < Real.sqrt (2 * (X : ℝ)) + 1 := by
      have := Real.sqrt_nonneg (2 * (X : ℝ)); linarith
    have h2 : Real.log (X : ℝ) ^ 2 ≤ (X : ℝ) / (Real.sqrt (2 * (X : ℝ)) + 1) := by
      rw [le_div_iff₀ hpos]; linarith
    have hge : (X : ℝ) ≤ Real.sqrt (X : ℝ) * Real.sqrt (2 * (X : ℝ)) := by
      rw [← Real.sqrt_mul (le_of_lt hXsign)]
      have h2 : (X : ℝ) * (2 * (X : ℝ)) = 2 * (X : ℝ) ^ 2 := by ring
      rw [h2, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
      have hs2 : (1 : ℝ) ≤ Real.sqrt 2 := by
        rw [show (1 : ℝ) = Real.sqrt 1 by rw [Real.sqrt_one]]
        exact Real.sqrt_le_sqrt (by norm_num)
      rw [Real.sqrt_sq (le_of_lt hXsign)]
      nlinarith [hs2, hXsign.le]
    have h3 : (X : ℝ) / (Real.sqrt (2 * (X : ℝ)) + 1) ≤ Real.sqrt (X : ℝ) := by
      rw [div_le_iff₀ hpos]
      nlinarith [hge, Real.sqrt_nonneg (X : ℝ), hXsign.le]
    linarith
  have hD : Real.log (X : ℝ) ^ 2 / 64 ≤ Real.log ((Q : ℝ) + 1) ^ 2 / 2 - 3 / 4 := by
    have h1 : Real.sqrt (X : ℝ) / 2 ≤ (Q : ℝ) + 1 := by
      have hlt : X < (Q + 1) * (Q + 1) := by
        rw [hQdef]; exact Nat.lt_succ_sqrt X
      have hcast : ((Q + 1) * (Q + 1) : ℕ) = ((Q : ℝ) + 1) ^ 2 := by push_cast; ring
      have hXlt : (X : ℝ) < ((Q : ℝ) + 1) ^ 2 := by rw [← hcast]; exact_mod_cast hlt
      nlinarith [Real.sqrt_nonneg (X : ℝ), hX2]
    have h2 : Real.log (Real.sqrt (X : ℝ) / 2) ≤ Real.log ((Q : ℝ) + 1) :=
      Real.log_le_log (by linarith) h1
    have h3 : Real.log (Real.sqrt (X : ℝ) / 2) = Real.log (X : ℝ) / 2 - Real.log 2 := by
      rw [Real.log_div (by linarith) (by norm_num), Real.log_sqrt (le_of_lt hXsign)]
    rw [h3] at h2
    have h4 : Real.log 2 ≤ 2 := by
      have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
      linarith
    have h5 : 0 ≤ Real.log ((Q : ℝ) + 1) := Real.log_nonneg (by linarith)
    nlinarith [hlog4, h2, h5]
  have hfil : ∑ n ∈ (Finset.Icc 1 X).filter (fun n => IsEuler (8 * n + 3)),
        (R n : ℝ) * ((R n : ℝ) - 1)
      ≤ ∑ n ∈ Finset.Icc 1 X, (R n : ℝ) * ((R n : ℝ) - 1) := by
    refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) ?_
    intro n _ _
    rcases Nat.eq_zero_or_pos (R n) with h | h
    · simp [h]
    · have h1 : (1 : ℝ) ≤ (R n : ℝ) := by exact_mod_cast h
      nlinarith
  refine (hfil.trans (offdiag_double_count R hRdef X)).trans ?_
  set N : ℕ → ℕ → ℝ := fun k l => (((Finset.Icc 1 X).filter (fun n =>
      (4 * n + 1 - 2 * k * (k + 1)).Prime ∧
      (4 * n + 1 - 2 * l * (l + 1)).Prime)).card : ℝ) with hN
  set hh : ℕ → ℕ → ℕ := fun k l => 2 * (if k ≤ l then l - k else k - l) * (k + l + 1) with hhh
  set W : ℕ → ℕ → ℝ := fun k l => (((hh k l : ℕ) : ℝ) / (((hh k l).totient : ℕ) : ℝ)) ^ 2 with hWdef
  set B : ℕ → ℕ → ℝ := fun k l => (Q : ℝ) +
    (((4 * X + 1 : ℕ) : ℝ) + 2 * (Q : ℝ) ^ 2) * W k l /
      (Real.log ((Q : ℝ) + 1) ^ 2 / 2 - 3 / 4) with hBdef
  set C : ℝ := (((4 * X + 1 : ℕ) : ℝ) + 2 * (Q : ℝ) ^ 2) /
      (Real.log ((Q : ℝ) + 1) ^ 2 / 2 - 3 / 4) with hCdef
  have hDpos : 0 < Real.log ((Q : ℝ) + 1) ^ 2 / 2 - 3 / 4 := by linarith [hD, hlogsq_pos]
  have hBsplit : ∀ k l, B k l = (Q : ℝ) + C * W k l := by
    intro k l
    rw [hBdef, hCdef]
    ring
  -- diagonal
  have hNdiag : ∀ k, N k k ≤ (X : ℝ) := by
    intro k
    simp only [hN]
    have hsub : (Finset.Icc 1 X).filter (fun n =>
        (4 * n + 1 - 2 * k * (k + 1)).Prime ∧
        (4 * n + 1 - 2 * k * (k + 1)).Prime) ⊆ Finset.Icc 1 X := Finset.filter_subset _ _
    have hcard := Finset.card_le_card hsub
    have hXcard : (Finset.Icc 1 X).card = X := by rw [Nat.card_Icc]; omega
    rw [hXcard] at hcard
    exact_mod_cast hcard
  have hNsym : ∀ k l, N k l = N l k := by
    intro k l
    simp only [hN]
    have hfl : (Finset.Icc 1 X).filter (fun n =>
        (4 * n + 1 - 2 * k * (k + 1)).Prime ∧ (4 * n + 1 - 2 * l * (l + 1)).Prime)
        = (Finset.Icc 1 X).filter (fun n =>
        (4 * n + 1 - 2 * l * (l + 1)).Prime ∧ (4 * n + 1 - 2 * k * (k + 1)).Prime) :=
      Finset.filter_congr fun n _ => and_comm
    rw [hfl]
  have hNB : ∀ k l, k < l → N k l ≤ B k l := by
    intro k l hkl
    have hstep : 2 * (if k ≤ l then l - k else k - l) * (k + l + 1)
        = 2 * (l - k) * (k + l + 1) := by rw [if_pos (le_of_lt hkl)]
    have hp := pair_count_le X Q hQ3 hkl
    simp only [hN, hBdef, hWdef, hhh]
    rw [hstep]
    exact hp
  have hhsym : ∀ k l, hh k l = hh l k := by
    intro k l
    simp only [hhh]
    by_cases h : k ≤ l
    · by_cases h2 : l ≤ k
      · have he : k = l := le_antisymm h h2
        subst he
        simp
      · rw [if_pos h, if_neg h2]
        ring
    · have h2 : l ≤ k := by omega
      rw [if_neg h, if_pos h2]
      ring
  have hWsym : ∀ k l, W k l = W l k := by
    intro k l
    simp only [hWdef]
    rw [hhsym k l]
  have hBsym : ∀ k l, B k l = B l k := by
    intro k l
    rw [hBsplit k l, hBsplit l k, hWsym k l]
  -- split the double sum into diagonal and off diagonal
  have hsplit : ∑ k ∈ Finset.range K, ∑ l ∈ Finset.range K, N k l
      ≤ (K : ℝ) * (X : ℝ) + 2 * ∑ k ∈ Finset.range K, ∑ l ∈ Finset.range K,
          (if k < l then B k l else 0) := by
    have hEq : ∑ k ∈ Finset.range K, ∑ l ∈ Finset.range K, N k l
        = ∑ k ∈ Finset.range K, ∑ l ∈ Finset.range K,
            ((if k = l then N k l else 0) + (if k ≠ l then N k l else 0)) := by
      refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
      by_cases h : k = l <;> simp [h]
    rw [hEq, double_sum_add]
    have h1 : ∑ k ∈ Finset.range K, ∑ l ∈ Finset.range K, (if k = l then N k l else 0)
        = ∑ k ∈ Finset.range K, N k k := by
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [Finset.sum_ite_eq, if_pos hk]
    have h2 : ∑ k ∈ Finset.range K, ∑ l ∈ Finset.range K, (if k ≠ l then N k l else 0)
        ≤ 2 * ∑ k ∈ Finset.range K, ∑ l ∈ Finset.range K, (if k < l then B k l else 0) := by
      have hpt : ∀ k l, (if k ≠ l then N k l else 0)
          ≤ (if k < l then B k l else 0) + (if l < k then B k l else 0) := by
        intro k l
        rcases lt_trichotomy k l with h | h | h
        · have h1 : ¬ l < k := by omega
          have h2 : k ≠ l := ne_of_lt h
          rw [if_neg h1, if_pos h, if_pos h2, add_zero]
          exact hNB k l h
        · subst h
          simp
        · have h1 : ¬ k < l := by omega
          have h2 : k ≠ l := by omega
          rw [if_neg h1, if_pos h, if_pos h2]
          have h3 : N k l = N l k := hNsym k l
          have h4 : N l k ≤ B l k := hNB l k h
          have h5 : B l k = B k l := hBsym l k
          rw [h5] at h4
          rw [h3]
          simpa using h4
      calc ∑ k ∈ Finset.range K, ∑ l ∈ Finset.range K, (if k ≠ l then N k l else 0)
          ≤ ∑ k ∈ Finset.range K, ∑ l ∈ Finset.range K,
              ((if k < l then B k l else 0) + (if l < k then B k l else 0)) :=
            Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun l _ => hpt k l
        _ = ∑ k ∈ Finset.range K, ∑ l ∈ Finset.range K, (if k < l then B k l else 0) +
            ∑ k ∈ Finset.range K, ∑ l ∈ Finset.range K, (if l < k then B k l else 0) :=
            double_sum_add _ _ _ _
        _ = 2 * ∑ k ∈ Finset.range K, ∑ l ∈ Finset.range K, (if k < l then B k l else 0) := by
            have hBA : ∑ k ∈ Finset.range K, ∑ l ∈ Finset.range K, (if l < k then B k l else 0)
                = ∑ k ∈ Finset.range K, ∑ l ∈ Finset.range K, (if k < l then B k l else 0) := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
              by_cases h : k < l
              · rw [if_pos h, if_pos h, hBsym l k]
              · rw [if_neg h, if_neg h]
            linarith [hBA]
    rw [h1] at *
    calc ∑ k ∈ Finset.range K, N k k + ∑ k ∈ Finset.range K, ∑ l ∈ Finset.range K,
          (if k ≠ l then N k l else 0)
        ≤ ∑ k ∈ Finset.range K, (X : ℝ) + 2 * ∑ k ∈ Finset.range K,
            ∑ l ∈ Finset.range K, (if k < l then B k l else 0) :=
          add_le_add (Finset.sum_le_sum fun k _ => hNdiag k) h2
      _ = (K : ℝ) * (X : ℝ) + 2 * ∑ k ∈ Finset.range K,
            ∑ l ∈ Finset.range K, (if k < l then B k l else 0) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  refine (hsplit.trans ?_)
  set Wle : ℝ := 4 * (Real.exp 16 * ((K : ℝ) + 1)) * (Real.exp 16 * (3 * (K : ℝ) + 2)) with hWledef
  have hWle : ∑ k ∈ Finset.range K, ∑ l ∈ Finset.range K, (if k < l then W k l else 0) ≤ Wle := by
    have hWcongr : ∀ k l, k < l → W k l = (((2 * (l - k) * (k + l + 1) : ℕ) : ℝ) /
        (((2 * (l - k) * (k + l + 1)).totient : ℕ) : ℝ)) ^ 2 := by
      intro k l hkl
      simp only [hWdef, hhh]
      rw [if_pos (le_of_lt hkl)]
    have hEq1 : ∑ k ∈ Finset.range K, ∑ l ∈ Finset.range K, (if k < l then W k l else 0)
        = ∑ k ∈ Finset.range K, ∑ l ∈ Finset.range K,
            (if k < l then (((2 * (l - k) * (k + l + 1) : ℕ) : ℝ) /
              (((2 * (l - k) * (k + l + 1)).totient : ℕ) : ℝ)) ^ 2 else 0) := by
      refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
      by_cases h : k < l
      · rw [if_pos h, if_pos h, hWcongr k l h]
      · rw [if_neg h, if_neg h]
    have hEq2 : ∑ k ∈ Finset.range K, ∑ l ∈ Finset.range K,
          (if k < l then (((2 * (l - k) * (k + l + 1) : ℕ) : ℝ) /
            (((2 * (l - k) * (k + l + 1)).totient : ℕ) : ℝ)) ^ 2 else 0)
        ≤ ∑ k ∈ Finset.range (K + 1), ∑ l ∈ Finset.range (K + 1),
          (if k < l then (((2 * (l - k) * (k + l + 1) : ℕ) : ℝ) /
            (((2 * (l - k) * (k + l + 1)).totient : ℕ) : ℝ)) ^ 2 else 0) := by
      have hinner : ∀ k, ∑ l ∈ Finset.range K,
            (if k < l then (((2 * (l - k) * (k + l + 1) : ℕ) : ℝ) /
              (((2 * (l - k) * (k + l + 1)).totient : ℕ) : ℝ)) ^ 2 else 0)
          ≤ ∑ l ∈ Finset.range (K + 1),
            (if k < l then (((2 * (l - k) * (k + l + 1) : ℕ) : ℝ) /
              (((2 * (l - k) * (k + l + 1)).totient : ℕ) : ℝ)) ^ 2 else 0) := by
        intro k
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun l _ _ => ?_)
        · intro l hl
          rw [Finset.mem_range] at hl ⊢
          omega
        · by_cases h : k < l
          · rw [if_pos h]; positivity
          · simp [if_neg h]
      calc ∑ k ∈ Finset.range K, ∑ l ∈ Finset.range K,
            (if k < l then (((2 * (l - k) * (k + l + 1) : ℕ) : ℝ) /
              (((2 * (l - k) * (k + l + 1)).totient : ℕ) : ℝ)) ^ 2 else 0)
          ≤ ∑ k ∈ Finset.range K, ∑ l ∈ Finset.range (K + 1),
            (if k < l then (((2 * (l - k) * (k + l + 1) : ℕ) : ℝ) /
              (((2 * (l - k) * (k + l + 1)).totient : ℕ) : ℝ)) ^ 2 else 0) :=
            Finset.sum_le_sum fun k _ => hinner k
        _ ≤ ∑ k ∈ Finset.range (K + 1), ∑ l ∈ Finset.range (K + 1),
            (if k < l then (((2 * (l - k) * (k + l + 1) : ℕ) : ℝ) /
              (((2 * (l - k) * (k + l + 1)).totient : ℕ) : ℝ)) ^ 2 else 0) := by
            refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun k _ _ => ?_)
            · intro k hk
              rw [Finset.mem_range] at hk ⊢
              omega
            · refine Finset.sum_nonneg fun l _ => ?_
              by_cases h : k < l
              · rw [if_pos h]; positivity
              · simp [if_neg h]
    rw [hEq1]
    exact hEq2.trans (pair_weight_sum_le K)
  have hBle : ∑ k ∈ Finset.range K, ∑ l ∈ Finset.range K, (if k < l then B k l else 0)
      ≤ (K : ℝ) * (K : ℝ) * (Q : ℝ) + C * Wle := by
    have hpt : ∀ k l, (if k < l then B k l else 0)
        = (Q : ℝ) * (if k < l then (1 : ℝ) else 0) + C * (if k < l then W k l else 0) := by
      intro k l
      by_cases h : k < l
      · rw [if_pos h, if_pos h, if_pos h, hBsplit k l]
        ring
      · rw [if_neg h, if_neg h, if_neg h, mul_zero, mul_zero, add_zero]
    have hconst : ∑ k ∈ Finset.range K, ∑ l ∈ Finset.range K, (if k < l then (1:ℝ) else 0)
        ≤ (K : ℝ) * (K : ℝ) := by
      have h1 : ∑ k ∈ Finset.range K, ∑ l ∈ Finset.range K, (if k < l then (1:ℝ) else 0)
          ≤ ∑ k ∈ Finset.range K, ∑ l ∈ Finset.range K, (1 : ℝ) :=
        Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun l _ => by
          by_cases h : k < l <;> simp [h]
      have h2 : ∑ k ∈ Finset.range K, ∑ _l ∈ Finset.range K, (1 : ℝ)
          = (K : ℝ) * (K : ℝ) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Finset.sum_const,
          Finset.card_range, nsmul_eq_mul]
        ring
      linarith [h1, h2.le, h2.ge]
    have hCnn : 0 ≤ C := by
      rw [hCdef]
      exact div_nonneg (by positivity) (le_of_lt hDpos)
    calc ∑ k ∈ Finset.range K, ∑ l ∈ Finset.range K, (if k < l then B k l else 0)
        = ∑ k ∈ Finset.range K, ∑ l ∈ Finset.range K,
            ((Q : ℝ) * (if k < l then (1 : ℝ) else 0) + C * (if k < l then W k l else 0)) :=
          Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => hpt k l
      _ = (Q : ℝ) * (∑ k ∈ Finset.range K, ∑ l ∈ Finset.range K,
            (if k < l then (1 : ℝ) else 0)) + C * (∑ k ∈ Finset.range K,
            ∑ l ∈ Finset.range K, (if k < l then W k l else 0)) := by
          rw [double_sum_add, double_sum_const_mul, double_sum_const_mul]
      _ ≤ (Q : ℝ) * ((K : ℝ) * (K : ℝ)) + C * Wle := by
          refine add_le_add ?_ ?_
          · exact mul_le_mul_of_nonneg_left hconst hQnn
          · exact mul_le_mul_of_nonneg_left hWle hCnn
      _ = (K : ℝ) * (K : ℝ) * (Q : ℝ) + C * Wle := by ring
  have hmain : (K : ℝ) * (X : ℝ) + 2 * ∑ k ∈ Finset.range K, ∑ l ∈ Finset.range K,
        (if k < l then B k l else 0)
      ≤ (K : ℝ) * (X : ℝ) + 2 * ((K : ℝ) * (K : ℝ) * (Q : ℝ) + C * Wle) := by
    have h2 : (2:ℝ) * (∑ k ∈ Finset.range K, ∑ l ∈ Finset.range K, (if k < l then B k l else 0))
        ≤ 2 * ((K : ℝ) * (K : ℝ) * (Q : ℝ) + C * Wle) :=
      mul_le_mul_of_nonneg_left hBle (by norm_num)
    linarith [h2]
  -- the final arithmetic
  have hKsq : (K : ℝ) ^ 2 ≤ 16 * (X : ℝ) := by nlinarith [hKle, hKpos, hX2]
  have hClog : C * Real.log (X : ℝ) ^ 2 ≤ 448 * (X : ℝ) := by
    rw [hCdef, div_mul_eq_mul_div, div_le_iff₀ hDpos]
    have hnum : (((4 * X + 1 : ℕ) : ℝ) + 2 * (Q : ℝ) ^ 2) ≤ 7 * (X : ℝ) := by
      push_cast
      nlinarith [hQle2]
    nlinarith [hD, hnum, hlogsq_pos]
  have hWle' : Wle ≤ 260 * Real.exp 32 * (X : ℝ) := by
    rw [hWledef]
    have h1 : (K : ℝ) + 1 ≤ 5 * Real.sqrt (X : ℝ) := by linarith
    have h2 : 3 * (K : ℝ) + 2 ≤ 13 * Real.sqrt (X : ℝ) := by linarith
    have h3 : 0 < Real.exp 16 := Real.exp_pos 16
    have h4 : Real.exp 16 * Real.exp 16 = Real.exp 32 := by
      rw [← Real.exp_add]; norm_num
    have hnn2 : (0:ℝ) ≤ 3 * (K : ℝ) + 2 := by positivity
    have hsnn : (0:ℝ) ≤ Real.sqrt (X : ℝ) := Real.sqrt_nonneg X
    calc 4 * (Real.exp 16 * ((K : ℝ) + 1)) * (Real.exp 16 * (3 * (K : ℝ) + 2))
        ≤ 4 * (Real.exp 16 * (5 * Real.sqrt (X : ℝ))) *
            (Real.exp 16 * (13 * Real.sqrt (X : ℝ))) := by
          have hA : Real.exp 16 * ((K : ℝ) + 1) ≤ Real.exp 16 * (5 * Real.sqrt (X : ℝ)) :=
            mul_le_mul_of_nonneg_left h1 (le_of_lt h3)
          have hB : Real.exp 16 * (3 * (K : ℝ) + 2) ≤ Real.exp 16 * (13 * Real.sqrt (X : ℝ)) :=
            mul_le_mul_of_nonneg_left h2 (le_of_lt h3)
          exact mul_le_mul (mul_le_mul_of_nonneg_left hA (by norm_num)) hB
            (mul_nonneg (le_of_lt h3) hnn2) (by positivity)
      _ = 260 * Real.exp 32 * (X : ℝ) := by
          rw [show 4 * (Real.exp 16 * (5 * Real.sqrt (X : ℝ))) *
              (Real.exp 16 * (13 * Real.sqrt (X : ℝ)))
              = 260 * (Real.exp 16 * Real.exp 16) *
                (Real.sqrt (X : ℝ) * Real.sqrt (X : ℝ)) from by ring]
          rw [h4, hX2]
  have g1 : (K : ℝ) * (X : ℝ) * Real.log (X : ℝ) ^ 2 ≤ 4 * (X : ℝ) ^ 2 := by
    have h0 : (0:ℝ) ≤ (X : ℝ) := le_of_lt hXsign
    calc (K : ℝ) * (X : ℝ) * Real.log (X : ℝ) ^ 2
        ≤ (4 * Real.sqrt (X : ℝ)) * (X : ℝ) * Real.log (X : ℝ) ^ 2 := by
          refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hKle h0) hlogsq_pos.le
      _ ≤ (4 * Real.sqrt (X : ℝ)) * (X : ℝ) * Real.sqrt (X : ℝ) := by
          refine mul_le_mul_of_nonneg_left hlogsqX ?_
          positivity
      _ = 4 * (X : ℝ) ^ 2 := by
          rw [show (4 * Real.sqrt (X : ℝ)) * (X : ℝ) * Real.sqrt (X : ℝ)
              = 4 * (X : ℝ) * (Real.sqrt (X : ℝ) * Real.sqrt (X : ℝ)) from by ring]
          rw [hX2]; ring
  have g2 : 2 * ((K : ℝ) ^ 2 * (Q : ℝ)) * Real.log (X : ℝ) ^ 2 ≤ 32 * (X : ℝ) ^ 2 := by
    have hA : (K : ℝ) ^ 2 * (Q : ℝ) ≤ 16 * (X : ℝ) * Real.sqrt (X : ℝ) := by
      refine mul_le_mul hKsq hQle hQnn (by positivity)
    calc 2 * ((K : ℝ) ^ 2 * (Q : ℝ)) * Real.log (X : ℝ) ^ 2
        ≤ 2 * (16 * (X : ℝ) * Real.sqrt (X : ℝ)) * Real.log (X : ℝ) ^ 2 := by
          refine mul_le_mul_of_nonneg_right ?_ hlogsq_pos.le
          linarith
      _ ≤ 2 * (16 * (X : ℝ) * Real.sqrt (X : ℝ)) * Real.sqrt (X : ℝ) := by
          refine mul_le_mul_of_nonneg_left hlogsqX ?_
          positivity
      _ = 32 * (X : ℝ) ^ 2 := by
          rw [show 2 * (16 * (X : ℝ) * Real.sqrt (X : ℝ)) * Real.sqrt (X : ℝ)
              = 32 * (X : ℝ) * (Real.sqrt (X : ℝ) * Real.sqrt (X : ℝ)) from by ring]
          rw [hX2]; ring
  have g3 : 2 * C * Wle * Real.log (X : ℝ) ^ 2 ≤ 2 * 448 * (260 * Real.exp 32) * (X : ℝ) ^ 2 := by
    have hCnn : 0 ≤ C := by
      rw [hCdef]; exact div_nonneg (by positivity) (le_of_lt hDpos)
    calc 2 * C * Wle * Real.log (X : ℝ) ^ 2
        = 2 * (C * Real.log (X : ℝ) ^ 2) * Wle := by ring
      _ ≤ 2 * (448 * (X : ℝ)) * (260 * Real.exp 32 * (X : ℝ)) := by
          refine mul_le_mul (mul_le_mul_of_nonneg_left hClog (by norm_num)) hWle' ?_ ?_
          · rw [hWledef]; positivity
          · positivity
      _ = 2 * 448 * (260 * Real.exp 32) * (X : ℝ) ^ 2 := by ring
  have hexp1 : (1 : ℝ) ≤ Real.exp 32 := Real.one_le_exp (by norm_num)
  have hnum : 36 + 2 * 448 * (260 * Real.exp 32) ≤ 1000000 * Real.exp 32 := by
    nlinarith [hexp1]
  refine hmain.trans ?_
  rw [le_div_iff₀ hlogsq_pos]
  nlinarith [g1, g2, g3, hnum, sq_nonneg (X : ℝ), hXsign.le]

/-- The repaired second moment, the statement of `leaf_second_moment_card` with `hRdef` added, as
`leaf_first_moment_card` carries it, proved from the off diagonal leaf and the diagonal bound. -/
theorem leaf_second_moment_card_def (R : ℕ → ℕ)
    (hRdef : ∀ n : ℕ, R n = ((Finset.range (4 * n + 2)).filter
        (fun k => (4 * n + 1 - 2 * k * (k + 1)).Prime)).card)
    (hR : ∀ n : ℕ, 1 ≤ n → (R n ≠ 0 ↔ IsEuler (8 * n + 3))) :
    ∃ b : ℝ, 0 < b ∧ ∀ᶠ X : ℕ in Filter.atTop,
      Finset.sum ((Finset.Icc 1 X).filter (fun n => IsEuler (8 * n + 3)))
          (fun n => (R n : ℝ) ^ 2)
        ≤ b * (X : ℝ) ^ 2 / (Real.log (X : ℝ)) ^ 2 :=
  second_of_offdiag R hRdef (leaf_offdiag_second_moment R hRdef)

/-- The statement of `route_euler_positive_density`, identical, assembled from the proved LEAF 1,
LEAF 2, LEAF 4 and LEAF 5 of `SPLIT_route_euler_positive_density.lean`, the proved diagonal bound,
and the off diagonal leaf above, with no use of the false `leaf_second_moment_card`. -/
theorem route_euler_positive_density_feed1122 :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ X : ℕ in Filter.atTop, c * X ≤ ((X - euExc X : ℕ) : ℝ) := by
  obtain ⟨R, hRdef, hR⟩ := leaf_representation_multiplicity
  obtain ⟨a, ha, hfirst⟩ := leaf_first_moment_card R hRdef hR
  obtain ⟨b, hb, hsecond⟩ := leaf_second_moment_card_def R hRdef hR
  obtain ⟨c, hc, hcard⟩ := leaf_cauchy_schwarz_density R hR a b ha hb hfirst hsecond
  refine ⟨c, hc, ?_⟩
  filter_upwards [hcard] with X hX
  rw [← leaf_card_eq_complement X]
  exact hX

end LeanLab.OpenProblems.State1612
