/-
P0069 Baker Harman Pintz 1997, Theorem 1, a twin route with a coprimality
support hypothesis on the short variable b of Theorem 2.
Background: Section2MS.leaf_minor_local_energy512 is false as stated, see
notes/burst-20261115/BHP1997-falsifier-theorem2.md. The paper's proof of Theorem 2
on pages 7 to 9 tacitly uses that b of m vanishes unless m is coprime to every
modulus q at most Q, true in the paper's only application, Section 5, where the
weights b0 and b1 are supported on m whose prime factors exceed a fixed power of Y.
This file adds that hypothesis, restates the corrected leaves, and threads it to a
twin of theorem1 with exactly the same conclusion. QUESTION for Steve: is this
the faithful reading. AI wrote the Lean code. CLOUD S72. Goldbach is open.
-/
import LeanLab.BHP1997.AssemblyC165

namespace LeanLab.BHP1997.Theorem1CoprimeTwinS72
open Classical Complex Thm2 Section2MS

/-- P0069 pages 7 and 9, the tacit support condition on the short variable b in the
proof of Theorem 2: eventually in x, b x m vanishes for m in the interval J of page 3
unless m is coprime to every modulus q with 1 ≤ q ≤ Q, Q as on page 3. In the paper's
application, Section 5, it holds because b0 and b1 are supported on m all of whose prime
factors exceed Y to a fixed positive power, while Q is below Y to the power 1/16. -/
def CoprimeSupport (ε : ℝ) (b : ℝ → ℕ → ℂ) : Prop :=
  ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ m ∈ Finset.Ioc ⌊length512 ε x⌋₊ ⌊2 * length512 ε x⌋₊,
    ∀ q : ℕ, 1 ≤ q → q ≤ order512 ε x → Nat.gcd m q ≠ 1 → b x m = 0

section S4Helpers
open MeasureTheory Set
open scoped ComplexConjugate

/- ===== S4LocalEnergyFarey ===== -/
/-- P0069 page 9 before display 2.12, helper: two distinct fractions with denominators
`b`, `d` differ by at least `1/(bd)`, the basic Farey spacing. -/
private theorem s4_farey_rat_gap (x y : ℚ) (h : x < y) :
    1 / ((x.den : ℝ) * (y.den : ℝ)) ≤ (y : ℝ) - (x : ℝ) := by
  have h1 : x.num * y.den + 1 ≤ y.num * x.den := (Rat.lt_iff x y).mp h
  have h2 : (x.num : ℝ) * (y.den : ℝ) + 1 ≤ (y.num : ℝ) * (x.den : ℝ) := by exact_mod_cast h1
  have hxd : (0 : ℝ) < x.den := by exact_mod_cast x.den_pos
  have hyd : (0 : ℝ) < y.den := by exact_mod_cast y.den_pos
  rw [Rat.cast_def x, Rat.cast_def y, div_sub_div _ _ hyd.ne' hxd.ne',
    div_le_div_iff₀ (mul_pos hxd hyd) (mul_pos hyd hxd)]
  nlinarith [mul_pos hxd hyd]

/-- P0069 page 9 before display 2.12, helper: among the fractions with denominator at most `Q`
there is a largest one not exceeding `ζ`, the left Farey neighbour of `ζ`. -/
private theorem s4_farey_lower_neighbour (Q : ℕ) (hQ : 1 ≤ Q) (ζ : ℝ) :
    ∃ L : ℚ, L.den ≤ Q ∧ (L : ℝ) ≤ ζ ∧ ∀ x : ℚ, x.den ≤ Q → (x : ℝ) ≤ ζ → x ≤ L := by
  have hne : (Finset.Icc 1 Q).Nonempty := ⟨1, Finset.mem_Icc.mpr ⟨le_refl 1, hQ⟩⟩
  obtain ⟨k, hk, hmax⟩ := Finset.exists_max_image (Finset.Icc 1 Q)
    (fun k : ℕ => ((⌊ζ * (k : ℝ)⌋ : ℤ) : ℚ) / ((k : ℤ) : ℚ)) hne
  rw [Finset.mem_Icc] at hk
  refine ⟨((⌊ζ * (k : ℝ)⌋ : ℤ) : ℚ) / ((k : ℤ) : ℚ), ?_, ?_, ?_⟩
  · have hd := Rat.den_dvd ⌊ζ * (k : ℝ)⌋ (k : ℤ)
    rw [Rat.divInt_eq_div] at hd
    have hd' : (((⌊ζ * (k : ℝ)⌋ : ℤ) : ℚ) / ((k : ℤ) : ℚ)).den ∣ k := by exact_mod_cast hd
    exact (Nat.le_of_dvd (by omega) hd').trans hk.2
  · have hk0 : (0 : ℝ) < k := by exact_mod_cast hk.1
    push_cast
    rw [div_le_iff₀ hk0]
    exact Int.floor_le _
  · intro x hx hxz
    have hxd : (0 : ℝ) < x.den := by exact_mod_cast x.den_pos
    have h1 : (x.num : ℝ) ≤ ζ * (x.den : ℝ) := by
      rw [Rat.cast_def x, div_le_iff₀ hxd] at hxz
      exact hxz
    have h2 : x.num ≤ ⌊ζ * (x.den : ℝ)⌋ := Int.le_floor.mpr h1
    have h3 := hmax x.den (Finset.mem_Icc.mpr ⟨x.den_pos, hx⟩)
    refine le_trans ?_ h3
    have hxdq : (0 : ℚ) < ((x.den : ℤ) : ℚ) := by exact_mod_cast x.den_pos
    have h4 : (x.num : ℚ) ≤ ((⌊ζ * (x.den : ℝ)⌋ : ℤ) : ℚ) := by exact_mod_cast h2
    calc x = (x.num : ℚ) / ((x.den : ℤ) : ℚ) := by
          have := Rat.num_div_den x
          push_cast
          exact this.symm
      _ ≤ _ := by gcongr

/-- P0069 page 9 before display 2.12 with page 5, helper: if `t` lies to the right of a
fraction `L` of denominator at most `Q`, and the Dirichlet approximation `x` of `t` of order
`Q` is not to the right of `L`, then `t` is within `1/(bQ)` of `L`, `b` the denominator of
`L`. -/
private theorem s4_farey_key (Q : ℕ) (hQ : 1 ≤ Q) (x L : ℚ) (hL : L.den ≤ Q)
    (hxL : x ≤ L) (t : ℝ) (ht : (L : ℝ) ≤ t)
    (happ : |t - (x : ℝ)| ≤ 1 / (((Q : ℝ) + 1) * (x.den : ℝ))) :
    |t - (L : ℝ)| ≤ 1 / ((L.den : ℝ) * (Q : ℝ)) := by
  have hQ0 : (0 : ℝ) < Q := by exact_mod_cast hQ
  have hxd : (0 : ℝ) < x.den := by exact_mod_cast x.den_pos
  have hLd : (0 : ℝ) < L.den := by exact_mod_cast L.den_pos
  have hLQ : (L.den : ℝ) ≤ Q := by exact_mod_cast hL
  rcases hxL.eq_or_lt with h | h
  · subst h
    refine happ.trans ?_
    apply one_div_le_one_div_of_le (mul_pos hxd hQ0)
    nlinarith
  · exfalso
    have hgap := s4_farey_rat_gap x L h
    have h1 : 1 / ((x.den : ℝ) * (Q : ℝ)) ≤ 1 / ((x.den : ℝ) * (L.den : ℝ)) :=
      one_div_le_one_div_of_le (mul_pos hxd hLd) (by nlinarith)
    have h2 : 1 / (((Q : ℝ) + 1) * (x.den : ℝ)) < 1 / ((x.den : ℝ) * (Q : ℝ)) :=
      one_div_lt_one_div_of_lt (mul_pos hxd hQ0) (by nlinarith)
    have h3 : t - (x : ℝ) ≤ |t - (x : ℝ)| := le_abs_self _
    linarith

/-- P0069 page 9 before display 2.12, helper: the pair of numerator and denominator of a
rational is an admissible reduced fraction. -/
private theorem s4_farey_pair_ok (Q : ℕ) (L : ℚ) (hL : L.den ≤ Q) :
    1 ≤ L.den ∧ L.den ≤ Q ∧ IsCoprime L.num (L.den : ℤ) := by
  refine ⟨L.den_pos, hL, ?_⟩
  rw [Int.isCoprime_iff_gcd_eq_one]
  have := L.reduced
  simpa [Int.gcd, Nat.Coprime] using this

/-- P0069 page 9 before display 2.12, "Since I_{q,r} has length at least 1/Q^2 > 2/H,
there are at most two punctured arcs with q ≤ Q and (r, q) = 1 which intersect
(ζ - 1/H, ζ + 1/H)", with the inclusion of the Farey arc I_{q,r} of order Q in
[r/q - 1/(qQ), r/q + 1/(qQ)] of page 5: a window of radius ρ with 2ρQ^2 ≤ 1 is covered by
at most two such neighbourhoods of reduced fractions. Class MEDIUM.
PROVED fable-20261129 S4. -/
private theorem s4_farey_two_arcs (Q : ℕ) (hQ : 1 ≤ Q) (ρ : ℝ) (hρ : 2 * ρ * (Q : ℝ) ^ 2 ≤ 1)
    (ζ : ℝ) :
    ∃ F : Finset (ℕ × ℤ), F.card ≤ 2 ∧
      (∀ p ∈ F, 1 ≤ p.1 ∧ p.1 ≤ Q ∧ IsCoprime p.2 (p.1 : ℤ)) ∧
      ∀ t ∈ Ioo (ζ - ρ) (ζ + ρ), ∃ p ∈ F,
        |t - (p.2 : ℝ) / (p.1 : ℝ)| ≤ 1 / ((p.1 : ℝ) * (Q : ℝ)) := by
  obtain ⟨L, hLd, hLz, hLmax⟩ := s4_farey_lower_neighbour Q hQ ζ
  obtain ⟨M, hMd, hMz, hMmax⟩ := s4_farey_lower_neighbour Q hQ (-ζ)
  have hQ0 : (0 : ℝ) < Q := by exact_mod_cast hQ
  -- a point of the window on the far side of a neighbour is within ρ of it
  have hfar : ∀ (b : ℕ), 1 ≤ b → b ≤ Q → ∀ s : ℝ, 0 ≤ s → s < ρ →
      s ≤ 1 / ((b : ℝ) * (Q : ℝ)) := by
    intro b hb1 hbQ s hs0 hsρ
    have hb0 : (0 : ℝ) < b := by exact_mod_cast hb1
    have hbQ' : (b : ℝ) ≤ Q := by exact_mod_cast hbQ
    rw [le_div_iff₀ (mul_pos hb0 hQ0)]
    have hρ0 : 0 < ρ := lt_of_le_of_lt hs0 hsρ
    nlinarith [mul_le_mul_of_nonneg_left hbQ' (mul_pos hρ0 hQ0).le,
      mul_le_mul_of_nonneg_right hsρ.le (mul_pos hb0 hQ0).le]
  refine ⟨{(L.den, L.num), (M.den, -M.num)}, Finset.card_le_two, ?_, ?_⟩
  · intro p hp
    rw [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl
    · exact s4_farey_pair_ok Q L hLd
    · obtain ⟨h1, h2, h3⟩ := s4_farey_pair_ok Q M hMd
      exact ⟨h1, h2, h3.neg_left⟩
  · intro t ht
    obtain ⟨x, hx, hxd⟩ := Real.exists_rat_abs_sub_le_and_den_le t (lt_of_lt_of_le one_pos hQ)
    rcases le_total (x : ℝ) ζ with hxz | hxz
    · refine ⟨(L.den, L.num), by simp, ?_⟩
      show |t - (L.num : ℝ) / (L.den : ℝ)| ≤ 1 / ((L.den : ℝ) * (Q : ℝ))
      rw [← Rat.cast_def L]
      rcases le_total (L : ℝ) t with h | h
      · exact s4_farey_key Q hQ x L hLd (hLmax x hxd hxz) t h hx
      · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr h)]
        exact hfar L.den L.den_pos hLd _ (sub_nonneg.mpr h) (by linarith [ht.1])
    · refine ⟨(M.den, -M.num), by simp, ?_⟩
      show |t - ((-M.num : ℤ) : ℝ) / (M.den : ℝ)| ≤ 1 / ((M.den : ℝ) * (Q : ℝ))
      have e : t - ((-M.num : ℤ) : ℝ) / (M.den : ℝ) = -(-t - (M : ℝ)) := by
        rw [Rat.cast_def M]; push_cast; ring
      rw [e, abs_neg]
      rcases le_total (M : ℝ) (-t) with h | h
      · have hx' : |(-t) - ((-x : ℚ) : ℝ)| ≤ 1 / (((Q : ℝ) + 1) * ((-x).den : ℝ)) := by
          have e2 : (-t) - ((-x : ℚ) : ℝ) = -(t - (x : ℝ)) := by push_cast; ring
          rw [e2, abs_neg, Rat.neg_den]
          exact hx
        refine s4_farey_key Q hQ (-x) M hMd (hMmax (-x) (by rw [Rat.neg_den]; exact hxd) ?_)
          (-t) h hx'
        push_cast; linarith
      · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr h)]
        exact hfar M.den M.den_pos hMd _ (sub_nonneg.mpr h) (by linarith [ht.2])


/- ===== S4LocalEnergyTotient ===== -/
/-- P0069 page 10, after display 2.15: for a finite set of integers each at least 2, the
product of p is at most (card + 1) times the product of p - 1, since the largest element is at
least card + 1 and m/(m-1) ≤ (k+2)/(k+1) for m ≥ k + 2. -/
private theorem s4_prod_le_card_succ_mul_prod_pred :
    ∀ (k : ℕ) (s : Finset ℕ), s.card = k → (∀ p ∈ s, 2 ≤ p) →
      ∏ p ∈ s, p ≤ (k + 1) * ∏ p ∈ s, (p - 1) := by
  intro k
  induction k with
  | zero =>
    intro s hs _
    rw [Finset.card_eq_zero] at hs
    subst hs
    simp
  | succ k ih =>
    intro s hs h2
    have hne : s.Nonempty := by
      rw [← Finset.card_pos]; omega
    obtain ⟨m, hmem, hmax⟩ : ∃ m, m ∈ s ∧ ∀ p ∈ s, p ≤ m :=
      ⟨s.max' hne, Finset.max'_mem s hne, fun p hp => Finset.le_max' s p hp⟩
    have hsub : s ⊆ Finset.Icc 2 m := by
      intro p hp
      rw [Finset.mem_Icc]
      exact ⟨h2 p hp, hmax p hp⟩
    have hcard := Finset.card_le_card hsub
    rw [Nat.card_Icc, hs] at hcard
    have hm2 : 2 ≤ m := h2 m hmem
    have hmk : k + 2 ≤ m := by omega
    have hec : (s.erase m).card = k := by
      rw [Finset.card_erase_of_mem hmem, hs]; rfl
    have ih' := ih (s.erase m) hec (fun p hp => h2 p (Finset.mem_of_mem_erase hp))
    rw [← Finset.mul_prod_erase s (fun p => p) hmem,
      ← Finset.mul_prod_erase s (fun p => p - 1) hmem]
    obtain ⟨d, rfl⟩ : ∃ d, m = d + 1 := ⟨m - 1, by omega⟩
    simp only [Nat.add_sub_cancel]
    calc (d + 1) * ∏ p ∈ s.erase (d + 1), p
        ≤ (d + 1) * ((k + 1) * ∏ p ∈ s.erase (d + 1), (p - 1)) :=
          Nat.mul_le_mul_left _ ih'
      _ = ((d + 1) * (k + 1)) * ∏ p ∈ s.erase (d + 1), (p - 1) := by ring
      _ ≤ ((k + 1 + 1) * d) * ∏ p ∈ s.erase (d + 1), (p - 1) := by
          apply Nat.mul_le_mul_right
          nlinarith
      _ = (k + 1 + 1) * (d * ∏ p ∈ s.erase (d + 1), (p - 1)) := by ring

/-- P0069 page 10, after display 2.15, the step q/φ(q)^2 ≪ q^(-1) L: the ratio
q/φ(q) is at most 1 + log q / log 2, since the i-th prime factor of q is at least i + 1 and
q has at most log q / log 2 prime factors. Class MEDIUM. PROVED fable-20261129 S4. -/
private theorem s4_totient_ratio (q : ℕ) (hq : 1 ≤ q) :
    (q : ℝ) ≤ (q.totient : ℝ) * (1 + Real.logb 2 q) := by
  have hkey := s4_prod_le_card_succ_mul_prod_pred q.primeFactors.card q.primeFactors rfl
    (fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le)
  have htot := Nat.totient_mul_prod_primeFactors q
  have hPpos : 0 < ∏ p ∈ q.primeFactors, p :=
    Finset.prod_pos (fun p hp => (Nat.prime_of_mem_primeFactors hp).pos)
  have hnat : q ≤ q.totient * (q.primeFactors.card + 1) := by
    apply Nat.le_of_mul_le_mul_right _ hPpos
    calc q * ∏ p ∈ q.primeFactors, p
        ≤ q * ((q.primeFactors.card + 1) * ∏ p ∈ q.primeFactors, (p - 1)) :=
          Nat.mul_le_mul_left _ hkey
      _ = (q.primeFactors.card + 1) * (q * ∏ p ∈ q.primeFactors, (p - 1)) := by ring
      _ = (q.primeFactors.card + 1) * (q.totient * ∏ p ∈ q.primeFactors, p) := by rw [htot]
      _ = q.totient * (q.primeFactors.card + 1) * ∏ p ∈ q.primeFactors, p := by ring
  have hpow : 2 ^ q.primeFactors.card ≤ q := by
    calc 2 ^ q.primeFactors.card ≤ ∏ p ∈ q.primeFactors, p :=
          Finset.pow_card_le_prod _ _ _ (fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le)
      _ ≤ q := Nat.le_of_dvd hq (Nat.prod_primeFactors_dvd q)
  have hlog : (q.primeFactors.card : ℝ) ≤ Real.logb 2 q := by
    rw [Real.le_logb_iff_rpow_le (by norm_num) (by exact_mod_cast hq), Real.rpow_natCast]
    exact_mod_cast hpow
  have hnatR : (q : ℝ) ≤ (q.totient : ℝ) * ((q.primeFactors.card : ℝ) + 1) := by
    exact_mod_cast hnat
  calc (q : ℝ) ≤ (q.totient : ℝ) * ((q.primeFactors.card : ℝ) + 1) := hnatR
    _ ≤ (q.totient : ℝ) * (1 + Real.logb 2 q) := by
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
        linarith


/- ===== S4LocalEnergyMoment ===== -/
/-- P0069 page 9, first display, long-sum form of the divisor moment: from the harmonic
bound `∑_{d ≤ N} τ(d)^k / d ≤ (1 + log N)^(2^k)` and `d ≤ N` one gets
`∑_{d ≤ N} τ(d)^k ≤ N (1 + log N)^(2^k)`. -/
private theorem s4_divisor_pow_sum_le (k N : ℕ) :
    ∑ d ∈ Finset.Icc 1 N, ((d.divisors.card : ℕ) : ℝ) ^ k
      ≤ (N : ℝ) * (1 + Real.log N) ^ (2 ^ k) := by
  have h := LeanLab.BHP1997.Route512.harmonic_divisor_pow_sum512m k N
  have hN : (0:ℝ) ≤ N := Nat.cast_nonneg N
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h hN)
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum (fun d hd => ?_)
  rw [Finset.mem_Icc] at hd
  have hd0 : (0:ℝ) < d := by exact_mod_cast hd.1
  have hdN : (d:ℝ) ≤ N := by exact_mod_cast hd.2
  have hp : (0:ℝ) ≤ ((d.divisors.card : ℕ) : ℝ) ^ k := by positivity
  rw [mul_div_assoc', le_div_iff₀ hd0]
  nlinarith

/-- P0069 page 9, first display, "and the corresponding bound for S2": the divisor
moment over the support J = (Y, 2Y] of the short variable is at most C Y (log Y)^c.
PROVED fable-20261129 S4. -/
private theorem s4_short_variable_moment (B : ℝ) :
    ∃ c C : ℝ, ∀ Y : ℝ, C ≤ Y →
      ∑ m ∈ Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊, ((m.divisors.card : ℕ) : ℝ) ^ (2 * B) ≤
        C * Y * Real.log Y ^ c := by
  set k : ℕ := ⌈2 * B⌉₊ with hk
  refine ⟨((2 ^ k : ℕ) : ℝ), max 3 (2 * 3 ^ (2 ^ k)), fun Y hY => ?_⟩
  have hY3 : (3:ℝ) ≤ Y := le_trans (le_max_left _ _) hY
  have hC2 : (2:ℝ) * 3 ^ (2 ^ k) ≤ max 3 (2 * 3 ^ (2 ^ k)) := le_max_right _ _
  have hY0 : (0:ℝ) < Y := by linarith
  have hlogY : (1:ℝ) ≤ Real.log Y := by
    rw [Real.le_log_iff_exp_le hY0]
    have := Real.exp_one_lt_d9
    linarith
  set N : ℕ := ⌊2 * Y⌋₊ with hN
  have hN1 : 1 ≤ N := by
    rw [hN]; apply Nat.le_floor; push_cast; linarith
  have hNle : (N:ℝ) ≤ 2 * Y := Nat.floor_le (by linarith)
  have hN0 : (0:ℝ) < N := by exact_mod_cast hN1
  have hlogN : Real.log N ≤ Real.log 2 + Real.log Y := by
    rw [← Real.log_mul (by norm_num) hY0.ne']
    exact Real.log_le_log hN0 hNle
  have hlog2 : Real.log 2 ≤ 1 := by
    have := Real.log_two_lt_d9; linarith
  have hlogN0 : 0 ≤ Real.log N := Real.log_nonneg (by exact_mod_cast hN1)
  have hterm : ∀ m ∈ Finset.Ioc ⌊Y⌋₊ N,
      ((m.divisors.card : ℕ) : ℝ) ^ (2 * B) ≤ ((m.divisors.card : ℕ) : ℝ) ^ k := by
    intro m hm
    have hm0 : m ≠ 0 := by
      rw [Finset.mem_Ioc] at hm; omega
    have h1 : (1:ℝ) ≤ ((m.divisors.card : ℕ) : ℝ) := by
      exact_mod_cast Finset.card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr hm0⟩
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le h1 (Nat.le_ceil _)
  have hsub : Finset.Ioc ⌊Y⌋₊ N ⊆ Finset.Icc 1 N := by
    intro m hm
    rw [Finset.mem_Ioc] at hm
    rw [Finset.mem_Icc]
    omega
  have hpow : (1 + Real.log N) ^ (2 ^ k) ≤ (3 * Real.log Y) ^ (2 ^ k) :=
    pow_le_pow_left₀ (by linarith) (by linarith) _
  have hLp : (0:ℝ) ≤ Real.log Y ^ (2 ^ k) := by positivity
  calc ∑ m ∈ Finset.Ioc ⌊Y⌋₊ N, ((m.divisors.card : ℕ) : ℝ) ^ (2 * B)
      ≤ ∑ m ∈ Finset.Ioc ⌊Y⌋₊ N, ((m.divisors.card : ℕ) : ℝ) ^ k := Finset.sum_le_sum hterm
    _ ≤ ∑ m ∈ Finset.Icc 1 N, ((m.divisors.card : ℕ) : ℝ) ^ k :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun m _ _ => by positivity)
    _ ≤ (N : ℝ) * (1 + Real.log N) ^ (2 ^ k) := s4_divisor_pow_sum_le k N
    _ ≤ (2 * Y) * (3 * Real.log Y) ^ (2 ^ k) :=
        mul_le_mul hNle hpow (by positivity) (by linarith)
    _ = (2 * 3 ^ (2 ^ k)) * (Y * Real.log Y ^ (2 ^ k)) := by rw [mul_pow]; ring
    _ ≤ max 3 (2 * 3 ^ (2 ^ k)) * (Y * Real.log Y ^ (2 ^ k)) :=
        mul_le_mul_of_nonneg_right hC2 (mul_nonneg hY0.le hLp)
    _ = max 3 (2 * 3 ^ (2 ^ k)) * Y * Real.log Y ^ (((2 ^ k : ℕ) : ℝ)) := by
        rw [Real.rpow_natCast]; ring


/- ===== S4LocalEnergyPrincipal ===== -/
/-- P0069 page 9 display 2.14, the antiderivative step: the integral of 1/(4 η^2) over
an interval [a, b] not containing zero is (1/4)(1/a - 1/b). -/
private theorem s4_integral_quarter_inv_sq (a b : ℝ) (hab : a ≤ b) (h0 : 0 < a ∨ b < 0) :
    IntegrableOn (fun η : ℝ => 1 / 4 * (η ^ 2)⁻¹) (Icc a b) ∧
      ∫ η in Icc a b, 1 / 4 * (η ^ 2)⁻¹ = 1 / 4 * (a⁻¹ - b⁻¹) := by
  have hne : ∀ η ∈ Icc a b, η ≠ 0 := by
    intro η hη
    rcases h0 with h | h
    · exact (lt_of_lt_of_le h hη.1).ne'
    · exact (lt_of_le_of_lt hη.2 h).ne
  have hcont : ContinuousOn (fun η : ℝ => 1 / 4 * (η ^ 2)⁻¹) (Icc a b) := by
    intro η hη
    have : η ^ 2 ≠ 0 := pow_ne_zero 2 (hne η hη)
    exact (continuousAt_const.mul
      ((continuousAt_id.pow 2).inv₀ this)).continuousWithinAt
  refine ⟨hcont.integrableOn_Icc, ?_⟩
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab]
  have hderiv : ∀ η ∈ uIcc a b,
      HasDerivAt (fun η : ℝ => -(1 / 4) * η⁻¹) (1 / 4 * (η ^ 2)⁻¹) η := by
    intro η hη
    rw [uIcc_of_le hab] at hη
    have h := (hasDerivAt_inv (hne η hη)).const_mul (-(1 / 4 : ℝ))
    convert h using 1
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (by
      have := hcont.intervalIntegrable_of_Icc (μ := volume) hab
      exact this)]
  ring

/-- P0069 page 9 display 2.14 with I(η) = [δ, 1/2], the case q ≤ L^(2A): the unweighted
exponential sum over J has norm at most 1/(2|η|), so its energy over any measurable set of η
with δ ≤ |η| ≤ 1/2 is at most 1/(2δ). Class MEDIUM. PROVED fable-20261129 S4. -/
private theorem s4_principal_far (Y δ : ℝ) (hδ : 0 < δ) (A : Set ℝ) (hA : MeasurableSet A)
    (hsub : ∀ η ∈ A, δ ≤ |η| ∧ |η| ≤ 1 / 2) :
    ∫ η in A, ‖polynomial512 ((fun (Y : ℝ) => Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊) Y) (fun _ => 1) η‖ ^ 2 ≤ 1 / (2 * δ) := by
  have hfc : Continuous (fun η : ℝ =>
      ‖polynomial512 ((fun (Y : ℝ) => Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊) Y) (fun _ => 1) η‖ ^ 2) :=
    (continuous_polynomial512 _ _).norm.pow 2
  by_cases hd : δ ≤ 1 / 2
  · have hpt : ∀ η ∈ A, ‖polynomial512 ((fun (Y : ℝ) => Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊) Y) (fun _ => 1) η‖ ^ 2 ≤
        1 / 4 * (η ^ 2)⁻¹ := by
      intro η hη
      obtain ⟨h1, h2⟩ := hsub η hη
      have hpos : 0 < |η| := lt_of_lt_of_le hδ h1
      have h0 : η ≠ 0 := abs_pos.mp hpos
      have hg := LeanLab.BHP1997.Route512.geom_norm_le512 η h0 h2 ⌊Y⌋₊ ⌊2 * Y⌋₊
      have hn : ‖polynomial512 ((fun (Y : ℝ) => Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊) Y) (fun _ => 1) η‖ ≤ 1 / (2 * |η|) := hg
      calc ‖polynomial512 ((fun (Y : ℝ) => Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊) Y) (fun _ => 1) η‖ ^ 2
          ≤ (1 / (2 * |η|)) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hn 2
        _ = 1 / 4 * (η ^ 2)⁻¹ := by
          rw [div_pow, mul_pow, sq_abs]
          field_simp
          norm_num
    obtain ⟨hi1, he1⟩ := s4_integral_quarter_inv_sq δ (1 / 2) hd (Or.inl hδ)
    obtain ⟨hi2, he2⟩ := s4_integral_quarter_inv_sq (-(1 / 2)) (-δ) (by linarith)
      (Or.inr (by linarith))
    have hAB : A ⊆ Icc (-(1 / 2)) (-δ) ∪ Icc δ (1 / 2) := by
      intro η hη
      obtain ⟨h1, h2⟩ := hsub η hη
      rcases le_abs'.mp h1 with h | h
      · exact Or.inl ⟨by linarith [(abs_le.mp h2).1], h⟩
      · exact Or.inr ⟨h, (abs_le.mp h2).2⟩
    have hiB : IntegrableOn (fun η : ℝ => 1 / 4 * (η ^ 2)⁻¹)
        (Icc (-(1 / 2)) (-δ) ∪ Icc δ (1 / 2)) := hi2.union hi1
    have hfA : IntegrableOn (fun η : ℝ =>
        ‖polynomial512 ((fun (Y : ℝ) => Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊) Y) (fun _ => 1) η‖ ^ 2) A := by
      refine (hfc.continuousOn.integrableOn_Icc (a := -(1 / 2)) (b := 1 / 2)).mono_set ?_
      intro η hη
      exact abs_le.mp (hsub η hη).2
    have hdisj : Disjoint (Icc (-(1 / 2)) (-δ)) (Icc δ (1 / 2)) := by
      rw [Set.disjoint_left]
      intro η h1 h2
      linarith [h1.2, h2.1]
    calc ∫ η in A, ‖polynomial512 ((fun (Y : ℝ) => Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊) Y) (fun _ => 1) η‖ ^ 2
        ≤ ∫ η in A, 1 / 4 * (η ^ 2)⁻¹ :=
          setIntegral_mono_on hfA (hiB.mono_set hAB) hA hpt
      _ ≤ ∫ η in Icc (-(1 / 2)) (-δ) ∪ Icc δ (1 / 2), 1 / 4 * (η ^ 2)⁻¹ :=
          setIntegral_mono_set hiB
            (Filter.Eventually.of_forall fun η => by
              show (0 : ℝ) ≤ 1 / 4 * (η ^ 2)⁻¹
              positivity)
            (Filter.Eventually.of_forall hAB)
      _ = 1 / 4 * ((-(1 / 2 : ℝ))⁻¹ - (-δ)⁻¹) + 1 / 4 * (δ⁻¹ - (1 / 2 : ℝ)⁻¹) := by
          rw [setIntegral_union hdisj measurableSet_Icc hi2 hi1, he1, he2]
      _ ≤ 1 / (2 * δ) := by
          have hδi : 0 < δ⁻¹ := inv_pos.mpr hδ
          have e : 1 / (2 * δ) = 1 / 2 * δ⁻¹ := by
            field_simp
          rw [e, inv_neg, inv_neg]
          norm_num
          nlinarith
  · have hAe : A = ∅ := by
      ext η
      simp only [mem_empty_iff_false, iff_false]
      intro hη
      obtain ⟨h1, h2⟩ := hsub η hη
      exact hd (h1.trans h2)
    rw [hAe, Measure.restrict_empty, integral_zero_measure]
    positivity

/-- P0069 page 9 display 2.14 with I(η) = [0, 1/2], the case q > L^(2A): the energy of
the unweighted exponential sum over J on any measurable subset of [-1/2, 1/2] is at most the
number of terms, by Parseval, which is the bound min(Y^2, η^(-2)) integrated. Class EASY.
PROVED fable-20261129 S4. -/
private theorem s4_principal_all (Y : ℝ) (A : Set ℝ) (hA : MeasurableSet A)
    (hsub : A ⊆ Icc (-1 / 2) (1 / 2)) :
    ∫ η in A, ‖polynomial512 ((fun (Y : ℝ) => Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊) Y) (fun _ => 1) η‖ ^ 2 ≤
      (((fun (Y : ℝ) => Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊) Y).card : ℝ) := by
  have hfc : Continuous (fun η : ℝ =>
      ‖polynomial512 ((fun (Y : ℝ) => Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊) Y) (fun _ => 1) η‖ ^ 2) :=
    (continuous_polynomial512 _ _).norm.pow 2
  have hint : IntegrableOn (fun η : ℝ =>
      ‖polynomial512 ((fun (Y : ℝ) => Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊) Y) (fun _ => 1) η‖ ^ 2) (Icc (-1 / 2) (1 / 2)) :=
    hfc.continuousOn.integrableOn_Icc
  have hpar := parseval512 ((fun (Y : ℝ) => Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊) Y) (fun _ => 1) (-1 / 2)
  have e : (-1 / 2 : ℝ) + 1 = 1 / 2 := by norm_num
  rw [e, intervalIntegral.integral_of_le (by norm_num), ← integral_Icc_eq_integral_Ioc] at hpar
  calc ∫ η in A, ‖polynomial512 ((fun (Y : ℝ) => Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊) Y) (fun _ => 1) η‖ ^ 2
      ≤ ∫ η in Icc (-1 / 2) (1 / 2),
          ‖polynomial512 ((fun (Y : ℝ) => Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊) Y) (fun _ => 1) η‖ ^ 2 :=
        setIntegral_mono_set hint
          (Filter.Eventually.of_forall fun η => by
            show (0 : ℝ) ≤ ‖polynomial512 ((fun (Y : ℝ) => Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊) Y) (fun _ => 1) η‖ ^ 2
            positivity)
          (Filter.Eventually.of_forall hsub)
    _ = (((fun (Y : ℝ) => Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊) Y).card : ℝ) := by
        rw [hpar]
        simp


/- ===== S4LocalEnergyExpansion ===== -/
/-- P0069 page 9, "By the analogue of (2.4) for S2": for b supported on units modulo q
and r a unit modulo q, S2 at r/q + η is the principal model S2' of page 7, with the Gauss sum
of the principal character equal to μ(q) by display 2.1, plus the Gauss sum weighted sum over
all characters of the centred polynomials W(χ, η) of page 9. Class EASY. PROVED fable-20261129 S4. -/
private theorem s4_arc_expansion (Y v : ℝ) (b : ℕ → ℂ) {q : ℕ} [NeZero q] (r : ℤ)
    (hr : IsUnit (r : ZMod q)) (η : ℝ)
    (hsupp : ∀ m ∈ (fun (Y : ℝ) => Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊) Y, b m ≠ 0 → IsUnit (m : ZMod q)) :
    polynomial512 ((fun (Y : ℝ) => Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊) Y) b ((r : ℝ) / q + η) =
      (q.totient : ℂ)⁻¹ * ((ArithmeticFunction.moebius q : ℂ) *
          ((v : ℂ) / (Real.log Y : ℂ)) *
          polynomial512 ((fun (Y : ℝ) => Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊) Y) (fun _ => 1) η) +
      (q.totient : ℂ)⁻¹ * ∑ χ : DirichletCharacter ℂ q,
        gaussSum χ⁻¹ ZMod.stdAddChar * χ (r : ZMod q) *
          polynomial512 ((fun (Y : ℝ) => Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊) Y) ((fun (Y : ℝ) (b : ℕ → ℂ) (v : ℝ) {q : ℕ} (χ : DirichletCharacter ℂ q) (m : ℕ) => b m * χ (m : ZMod q) - delta χ * v / Real.log Y) Y b v χ) η := by
  have hsplit : ∀ χ : DirichletCharacter ℂ q,
      polynomial512 ((fun (Y : ℝ) => Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊) Y) (fun k => b k * χ (k : ZMod q)) η =
        polynomial512 ((fun (Y : ℝ) => Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊) Y) ((fun (Y : ℝ) (b : ℕ → ℂ) (v : ℝ) {q : ℕ} (χ : DirichletCharacter ℂ q) (m : ℕ) => b m * χ (m : ZMod q) - delta χ * v / Real.log Y) Y b v χ) η +
          delta χ * ((v : ℂ) / (Real.log Y : ℂ)) *
            polynomial512 ((fun (Y : ℝ) => Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊) Y) (fun _ => 1) η := by
    intro χ
    simp only [polynomial512, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  have hdelta : ∑ χ : DirichletCharacter ℂ q,
      gaussSum χ⁻¹ ZMod.stdAddChar * χ (r : ZMod q) *
        (delta χ * ((v : ℂ) / (Real.log Y : ℂ)) *
          polynomial512 ((fun (Y : ℝ) => Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊) Y) (fun _ => 1) η) =
      (ArithmeticFunction.moebius q : ℂ) * ((v : ℂ) / (Real.log Y : ℂ)) *
        polynomial512 ((fun (Y : ℝ) => Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊) Y) (fun _ => 1) η := by
    rw [Finset.sum_eq_single (1 : DirichletCharacter ℂ q)]
    · have h1 : (1 : DirichletCharacter ℂ q) (r : ZMod q) = 1 := by
        rw [← hr.unit_spec]
        exact MulChar.one_apply_coe hr.unit
      rw [inv_one, LeanLab.BHP1997.Route512Major.gauss_principal512j, h1]
      simp [delta, mul_assoc]
    · intro χ _ hχ
      simp [delta, hχ]
    · intro h
      exact absurd (Finset.mem_univ _) h
  rw [shifted_character_expansion512 _ b r hr η hsupp, ← mul_add, ← hdelta,
    ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun χ _ => ?_
  rw [hsplit χ]
  ring

/-- P0069 page 9 displays 2.12 and 2.13 and page 10 before 2.15, pointwise form: by the
analogue of 2.4, the Gauss sum bound 2.1 and Cauchy's inequality applied to the subsums over
E and its complement, the square of S2 at r/q + η is at most twice the square of the
principal model plus the two weighted character energies. Class MEDIUM. PROVED fable-20261129 S4. -/
private theorem s4_arc_pointwise (Y v : ℝ) (b : ℕ → ℂ) {q : ℕ} [NeZero q] (r : ℤ)
    (hr : IsUnit (r : ZMod q)) (η : ℝ)
    (hsupp : ∀ m ∈ (fun (Y : ℝ) => Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊) Y, b m ≠ 0 → IsUnit (m : ZMod q))
    (E : Finset (DirichletCharacter ℂ q)) :
    ‖polynomial512 ((fun (Y : ℝ) => Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊) Y) b ((r : ℝ) / q + η)‖ ^ 2 ≤
      2 * (‖(v : ℂ) / (Real.log Y : ℂ)‖ ^ 2 / (q.totient : ℝ) ^ 2) *
          ‖polynomial512 ((fun (Y : ℝ) => Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊) Y) (fun _ => 1) η‖ ^ 2 +
        4 * ((q : ℝ) / (q.totient : ℝ) ^ 2) *
          ((E.card : ℝ) * ∑ χ ∈ E,
              ‖polynomial512 ((fun (Y : ℝ) => Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊) Y) ((fun (Y : ℝ) (b : ℕ → ℂ) (v : ℝ) {q : ℕ} (χ : DirichletCharacter ℂ q) (m : ℕ) => b m * χ (m : ZMod q) - delta χ * v / Real.log Y) Y b v χ) η‖ ^ 2 +
            ((Finset.univ \ E).card : ℝ) * ∑ χ ∈ Finset.univ \ E,
              ‖polynomial512 ((fun (Y : ℝ) => Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊) Y)
                ((fun (Y : ℝ) (b : ℕ → ℂ) (v : ℝ) {q : ℕ} (χ : DirichletCharacter ℂ q) (m : ℕ) => b m * χ (m : ZMod q) - delta χ * v / Real.log Y) Y b v χ) η‖ ^ 2) := by
  rw [s4_arc_expansion Y v b r hr η hsupp]
  set c : ℂ := (v : ℂ) / (Real.log Y : ℂ) with hc
  set P1 : ℂ := polynomial512 ((fun (Y : ℝ) => Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊) Y) (fun _ => 1) η with hP1
  set W : DirichletCharacter ℂ q → ℂ := fun χ =>
    polynomial512 ((fun (Y : ℝ) => Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊) Y) ((fun (Y : ℝ) (b : ℕ → ℂ) (v : ℝ) {q : ℕ} (χ : DirichletCharacter ℂ q) (m : ℕ) => b m * χ (m : ZMod q) - delta χ * v / Real.log Y) Y b v χ) η with hW
  have hφ : (0 : ℝ) < (q.totient : ℝ) := by
    exact_mod_cast Nat.totient_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne q))
  have hq : (0 : ℝ) ≤ (q : ℝ) := Nat.cast_nonneg q
  have hμ : ‖(ArithmeticFunction.moebius q : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_intCast]
    exact_mod_cast ArithmeticFunction.abs_moebius_le_one
  -- the principal term
  have hA : ‖(q.totient : ℂ)⁻¹ * ((ArithmeticFunction.moebius q : ℂ) * c * P1)‖ ≤
      (q.totient : ℝ)⁻¹ * (‖c‖ * ‖P1‖) := by
    rw [norm_mul, norm_inv, Complex.norm_natCast, norm_mul, norm_mul]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hφ.le)
    calc ‖(ArithmeticFunction.moebius q : ℂ)‖ * ‖c‖ * ‖P1‖
        ≤ 1 * ‖c‖ * ‖P1‖ := by gcongr
      _ = ‖c‖ * ‖P1‖ := by ring
  -- the character sum
  have hterm : ∀ χ : DirichletCharacter ℂ q,
      ‖gaussSum χ⁻¹ ZMod.stdAddChar * χ (r : ZMod q) * W χ‖ ≤ Real.sqrt q * ‖W χ‖ := by
    intro χ
    rw [norm_mul, norm_mul]
    have h1 : ‖χ (r : ZMod q)‖ ≤ 1 := DirichletCharacter.norm_le_one χ _
    have h2 := gauss_norm512 χ⁻¹
    calc ‖gaussSum χ⁻¹ ZMod.stdAddChar‖ * ‖χ (r : ZMod q)‖ * ‖W χ‖
        ≤ Real.sqrt q * 1 * ‖W χ‖ := by gcongr
      _ = Real.sqrt q * ‖W χ‖ := by ring
  have hB : ‖(q.totient : ℂ)⁻¹ * ∑ χ : DirichletCharacter ℂ q,
      gaussSum χ⁻¹ ZMod.stdAddChar * χ (r : ZMod q) * W χ‖ ≤
      (q.totient : ℝ)⁻¹ * (Real.sqrt q * ∑ χ : DirichletCharacter ℂ q, ‖W χ‖) := by
    rw [norm_mul, norm_inv, Complex.norm_natCast, Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hφ.le)
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun χ _ => hterm χ)
  have hcau := exceptional_cauchy512 E W
  set SE : ℝ := ∑ χ ∈ E, ‖W χ‖ ^ 2 with hSE
  set SC : ℝ := ∑ χ ∈ Finset.univ \ E, ‖W χ‖ ^ 2 with hSC
  set T1 : ℝ := ∑ χ : DirichletCharacter ℂ q, ‖W χ‖ with hT1
  have hcau' : T1 ^ 2 ≤
      2 * (E.card : ℝ) * SE + 2 * ((Finset.univ \ E).card : ℝ) * SC := by
    convert hcau
  have hA2 : ‖(q.totient : ℂ)⁻¹ * ((ArithmeticFunction.moebius q : ℂ) * c * P1)‖ ^ 2 ≤
      ‖c‖ ^ 2 / (q.totient : ℝ) ^ 2 * ‖P1‖ ^ 2 := by
    calc _ ≤ ((q.totient : ℝ)⁻¹ * (‖c‖ * ‖P1‖)) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hA 2
      _ = _ := by field_simp
  have hB2 : ‖(q.totient : ℂ)⁻¹ * ∑ χ : DirichletCharacter ℂ q,
      gaussSum χ⁻¹ ZMod.stdAddChar * χ (r : ZMod q) * W χ‖ ^ 2 ≤
      (q : ℝ) / (q.totient : ℝ) ^ 2 *
        (2 * (E.card : ℝ) * SE + 2 * ((Finset.univ \ E).card : ℝ) * SC) := by
    calc _ ≤ ((q.totient : ℝ)⁻¹ * (Real.sqrt q * T1)) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hB 2
      _ = (q : ℝ) / (q.totient : ℝ) ^ 2 * T1 ^ 2 := by
          rw [mul_pow, mul_pow, Real.sq_sqrt hq]
          field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left hcau' (div_nonneg hq (sq_nonneg _))
  have hadd := norm_add_le ((q.totient : ℂ)⁻¹ * ((ArithmeticFunction.moebius q : ℂ) * c * P1))
    ((q.totient : ℂ)⁻¹ * ∑ χ : DirichletCharacter ℂ q,
      gaussSum χ⁻¹ ZMod.stdAddChar * χ (r : ZMod q) * W χ)
  set a := ‖(q.totient : ℂ)⁻¹ * ((ArithmeticFunction.moebius q : ℂ) * c * P1)‖
  set d := ‖(q.totient : ℂ)⁻¹ * ∑ χ : DirichletCharacter ℂ q,
      gaussSum χ⁻¹ ZMod.stdAddChar * χ (r : ZMod q) * W χ‖
  have hsq : ‖(q.totient : ℂ)⁻¹ * ((ArithmeticFunction.moebius q : ℂ) * c * P1) +
      (q.totient : ℂ)⁻¹ * ∑ χ : DirichletCharacter ℂ q,
        gaussSum χ⁻¹ ZMod.stdAddChar * χ (r : ZMod q) * W χ‖ ^ 2 ≤ 2 * a ^ 2 + 2 * d ^ 2 := by
    calc _ ≤ (a + d) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hadd 2
      _ ≤ _ := by nlinarith [sq_nonneg (a - d)]
  calc _ ≤ 2 * a ^ 2 + 2 * d ^ 2 := hsq
    _ ≤ 2 * (‖c‖ ^ 2 / (q.totient : ℝ) ^ 2 * ‖P1‖ ^ 2) +
        2 * ((q : ℝ) / (q.totient : ℝ) ^ 2 *
          (2 * (E.card : ℝ) * SE + 2 * ((Finset.univ \ E).card : ℝ) * SC)) := by linarith
    _ = _ := by ring


/- ===== S4LocalEnergyArcIntegral ===== -/
/-- P0069 page 10 display 2.15: the integral of a nonnegative continuous function over a
measurable subset A of the arc of half width 1/T is at most its integral over the whole arc. -/
private theorem s4_set_le_arc {f : ℝ → ℝ} (hf : Continuous f) (hf0 : ∀ t, 0 ≤ f t) {T : ℝ}
    (hT : 2 ≤ T) {A : Set ℝ} (hAT : A ⊆ Icc (-1 / T) (1 / T)) :
    ∫ η in A, f η ≤ ∫ t in (-1 / T)..(1 / T), f t := by
  have hT0 : (0 : ℝ) < T := by linarith
  have hle : -1 / T ≤ 1 / T := by
    have : 0 ≤ 1 / T := by positivity
    have h2 : -1 / T = -(1 / T) := by ring
    linarith
  rw [intervalIntegral.integral_of_le hle, ← integral_Icc_eq_integral_Ioc]
  exact setIntegral_mono_set hf.integrableOn_Icc
    (Filter.Eventually.of_forall fun t => hf0 t) hAT.eventuallyLE

/-- P0069 page 10, the display after 2.15: Parseval over a full period bounds the energy of
one centred character polynomial over the arc of half width 1/T, T at least 2. -/
private theorem s4_exceptional_arc (Y T v : ℝ) (hT : 2 ≤ T) (b : ℕ → ℂ) {q : ℕ}
    (χ : DirichletCharacter ℂ q) :
    ∫ t in (-1 / T)..(1 / T),
        ‖polynomial512 ((fun (Y : ℝ) => Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊) Y) ((fun (Y : ℝ) (b : ℕ → ℂ) (v : ℝ) {q : ℕ} (χ : DirichletCharacter ℂ q) (m : ℕ) => b m * χ (m : ZMod q) - delta χ * v / Real.log Y) Y b v χ) t‖ ^ 2 ≤
      2 * ∑ m ∈ (fun (Y : ℝ) => Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊) Y, ‖b m‖ ^ 2 +
        2 * (((fun (Y : ℝ) => Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊) Y).card : ℝ) * ‖(v : ℂ) / (Real.log Y : ℂ)‖ ^ 2 := by
  have hT0 : (0 : ℝ) < T := by linarith
  have h1 : 1 / T ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hT
  have h2 : -1 / T = -(1 / T) := by ring
  have hpos : 0 ≤ 1 / T := by positivity
  have hc : ‖delta χ * (v : ℂ) / (Real.log Y : ℂ)‖ ≤ ‖(v : ℂ) / (Real.log Y : ℂ)‖ := by
    rw [mul_div_assoc, norm_mul]
    have : ‖delta χ‖ ≤ 1 := by
      unfold delta; split_ifs <;> simp
    exact mul_le_of_le_one_left (norm_nonneg _) this
  have hmono := intervalIntegral.integral_mono_interval (μ := volume)
    (f := fun t => ‖polynomial512 ((fun (Y : ℝ) => Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊) Y)
      ((fun (Y : ℝ) (b : ℕ → ℂ) (v : ℝ) {q : ℕ} (χ : DirichletCharacter ℂ q) (m : ℕ) => b m * χ (m : ZMod q) - delta χ * v / Real.log Y) Y b v χ) t‖ ^ 2)
    (a := -1 / T) (b := 1 / T) (c := -1 / 2) (d := -1 / 2 + 1)
    (by linarith) (by linarith) (by linarith)
    (Filter.Eventually.of_forall fun t => by positivity)
    (((continuous_polynomial512 _ _).norm.pow 2).intervalIntegrable _ _)
  have hpar := centered_character_parseval512 ((fun (Y : ℝ) => Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊) Y) b q χ
    (delta χ * (v : ℂ) / (Real.log Y : ℂ)) (-1 / 2)
  have hsq : ‖delta χ * (v : ℂ) / (Real.log Y : ℂ)‖ ^ 2 ≤ ‖(v : ℂ) / (Real.log Y : ℂ)‖ ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hc 2
  have hcard : (0 : ℝ) ≤ 2 * (((fun (Y : ℝ) => Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊) Y).card : ℝ) := by positivity
  calc _ ≤ _ := hmono
    _ ≤ _ := hpar
    _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_left hsq hcard]

/-- P0069 page 9 displays 2.12 and 2.13 and page 10 display 2.15: the energy of S2 over
a measurable subset r/q + A of the arc of half width 1/T, T at least 2, is at most the
principal energy of 2.12, plus the exceptional character part bounded by Parseval as in the
display after 2.15, plus q/φ(q) times the complementary character energy of 2.15, which is
(fun (Y T : ℝ) (b : ℕ → ℂ) (v : ℝ) (q : ℕ) (E : Finset (DirichletCharacter ℂ q)) =>
  ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)) \ E,
    ∫ t in (-1 / T)..(1 / T),
      ‖polynomial512 (Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊)
        (fun m : ℕ => b m * χ (m : ZMod q) - delta χ * v / Real.log Y) t‖ ^ 2). Class MEDIUM.
PROVED fable-20261129 S4. -/
private theorem s4_arc_integral (Y T v : ℝ) (hT : 2 ≤ T) (b : ℕ → ℂ) {q : ℕ} [NeZero q] (r : ℤ)
    (hr : IsUnit (r : ZMod q))
    (hsupp : ∀ m ∈ (fun (Y : ℝ) => Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊) Y, b m ≠ 0 → IsUnit (m : ZMod q))
    (E : Finset (DirichletCharacter ℂ q))
    (A : Set ℝ) (hA : MeasurableSet A) (hAT : A ⊆ Icc (-1 / T) (1 / T)) :
    ∫ η in A, ‖polynomial512 ((fun (Y : ℝ) => Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊) Y) b ((r : ℝ) / q + η)‖ ^ 2 ≤
      2 * (‖(v : ℂ) / (Real.log Y : ℂ)‖ ^ 2 / (q.totient : ℝ) ^ 2) *
          (∫ η in A, ‖polynomial512 ((fun (Y : ℝ) => Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊) Y) (fun _ => 1) η‖ ^ 2) +
        4 * ((q : ℝ) / (q.totient : ℝ) ^ 2) * (E.card : ℝ) ^ 2 *
          (2 * ∑ m ∈ (fun (Y : ℝ) => Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊) Y, ‖b m‖ ^ 2 +
            2 * (((fun (Y : ℝ) => Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊) Y).card : ℝ) *
              ‖(v : ℂ) / (Real.log Y : ℂ)‖ ^ 2) +
        4 * ((q : ℝ) / (q.totient : ℝ)) * (fun (Y T : ℝ) (b : ℕ → ℂ) (v : ℝ) (q : ℕ) (E : Finset (DirichletCharacter ℂ q)) =>
  ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)) \ E,
    ∫ t in (-1 / T)..(1 / T),
      ‖polynomial512 (Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊)
        (fun m : ℕ => b m * χ (m : ZMod q) - delta χ * v / Real.log Y) t‖ ^ 2) Y T b v q E := by
  set S := (fun (Y : ℝ) => Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊) Y with hS
  set P : DirichletCharacter ℂ q → ℝ → ℝ := fun χ η =>
    ‖polynomial512 S ((fun (Y : ℝ) (b : ℕ → ℂ) (v : ℝ) {q : ℕ} (χ : DirichletCharacter ℂ q) (m : ℕ) => b m * χ (m : ZMod q) - delta χ * v / Real.log Y) Y b v χ) η‖ ^ 2 with hP
  have hPc : ∀ χ, Continuous (P χ) := fun χ => (continuous_polynomial512 _ _).norm.pow 2
  have hP0 : ∀ χ t, 0 ≤ P χ t := fun χ t => by positivity
  have hT0 : (0 : ℝ) < T := by linarith
  have hAfin : volume A ≠ ⊤ :=
    ((measure_mono hAT).trans_lt (by simp)).ne
  have hint : ∀ {f : ℝ → ℝ}, Continuous f → IntegrableOn f A := fun hf =>
    hf.integrableOn_Icc.mono_set hAT
  have hGc : Continuous fun η : ℝ => ‖polynomial512 S (fun _ => 1) η‖ ^ 2 :=
    (continuous_polynomial512 _ _).norm.pow 2
  have hFc : Continuous fun η : ℝ => ‖polynomial512 S b ((r : ℝ) / q + η)‖ ^ 2 :=
    (((continuous_polynomial512 S b).comp (continuous_const.add continuous_id)).norm.pow 2)
  set c1 : ℝ := 2 * (‖(v : ℂ) / (Real.log Y : ℂ)‖ ^ 2 / (q.totient : ℝ) ^ 2) with hc1
  set c2 : ℝ := 4 * ((q : ℝ) / (q.totient : ℝ) ^ 2) with hc2
  have hc2nn : 0 ≤ c2 := by positivity
  set B : ℝ := 2 * ∑ m ∈ S, ‖b m‖ ^ 2 + 2 * (S.card : ℝ) * ‖(v : ℂ) / (Real.log Y : ℂ)‖ ^ 2
    with hB
  -- integrate the pointwise bound
  have hstep : ∫ η in A, ‖polynomial512 S b ((r : ℝ) / q + η)‖ ^ 2 ≤
      c1 * (∫ η in A, ‖polynomial512 S (fun _ => 1) η‖ ^ 2) +
        c2 * ((E.card : ℝ) * (∑ χ ∈ E, ∫ η in A, P χ η) +
          ((Finset.univ \ E).card : ℝ) * ∑ χ ∈ Finset.univ \ E, ∫ η in A, P χ η) := by
    have hEi : IntegrableOn (fun η => (E.card : ℝ) * ∑ χ ∈ E, P χ η) A :=
      hint (continuous_const.mul (continuous_finsetSum _ fun χ _ => hPc χ))
    have hCi : IntegrableOn (fun η => ((Finset.univ \ E).card : ℝ) *
        ∑ χ ∈ Finset.univ \ E, P χ η) A :=
      hint (continuous_const.mul (continuous_finsetSum _ fun χ _ => hPc χ))
    have hGi : IntegrableOn (fun η => c1 * ‖polynomial512 S (fun _ => 1) η‖ ^ 2) A :=
      hint (continuous_const.mul hGc)
    have hECi : IntegrableOn (fun η => c2 * ((E.card : ℝ) * ∑ χ ∈ E, P χ η +
        ((Finset.univ \ E).card : ℝ) * ∑ χ ∈ Finset.univ \ E, P χ η)) A :=
      hint (continuous_const.mul
        ((continuous_const.mul (continuous_finsetSum _ fun χ _ => hPc χ)).add
          (continuous_const.mul (continuous_finsetSum _ fun χ _ => hPc χ))))
    have hsE : ∫ η in A, ∑ χ ∈ E, P χ η = ∑ χ ∈ E, ∫ η in A, P χ η :=
      integral_finsetSum _ fun χ _ => hint (hPc χ)
    have hsC : ∫ η in A, ∑ χ ∈ Finset.univ \ E, P χ η =
        ∑ χ ∈ Finset.univ \ E, ∫ η in A, P χ η :=
      integral_finsetSum _ fun χ _ => hint (hPc χ)
    have hrhs : c1 * (∫ η in A, ‖polynomial512 S (fun _ => 1) η‖ ^ 2) +
        c2 * ((E.card : ℝ) * (∑ χ ∈ E, ∫ η in A, P χ η) +
          ((Finset.univ \ E).card : ℝ) * ∑ χ ∈ Finset.univ \ E, ∫ η in A, P χ η) =
        ∫ η in A, (c1 * ‖polynomial512 S (fun _ => 1) η‖ ^ 2 +
          c2 * ((E.card : ℝ) * ∑ χ ∈ E, P χ η +
            ((Finset.univ \ E).card : ℝ) * ∑ χ ∈ Finset.univ \ E, P χ η)) := by
      rw [integral_add hGi hECi, integral_const_mul,
        integral_const_mul, integral_add hEi hCi, integral_const_mul, integral_const_mul,
        hsE, hsC]
    rw [hrhs]
    apply setIntegral_mono_on (hint hFc) _ hA
    · intro η _
      exact s4_arc_pointwise Y v b r hr η hsupp E
    · exact hGi.add hECi
  -- the exceptional characters
  have hE : ∑ χ ∈ E, ∫ η in A, P χ η ≤ (E.card : ℝ) * B := by
    calc ∑ χ ∈ E, ∫ η in A, P χ η ≤ ∑ _χ ∈ E, B := by
          apply Finset.sum_le_sum
          intro χ _
          exact (s4_set_le_arc (hPc χ) (hP0 χ) hT hAT).trans
            (s4_exceptional_arc Y T v hT b χ)
      _ = (E.card : ℝ) * B := by rw [Finset.sum_const, nsmul_eq_mul]
  -- the complementary characters
  have hC : ∑ χ ∈ Finset.univ \ E, ∫ η in A, P χ η ≤
      (fun (Y T : ℝ) (b : ℕ → ℂ) (v : ℝ) (q : ℕ) (E : Finset (DirichletCharacter ℂ q)) =>
  ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)) \ E,
    ∫ t in (-1 / T)..(1 / T),
      ‖polynomial512 (Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊)
        (fun m : ℕ => b m * χ (m : ZMod q) - delta χ * v / Real.log Y) t‖ ^ 2) Y T b v q E := by
    have h := Finset.sum_le_sum (s := Finset.univ \ E)
      (fun χ _ => s4_set_le_arc (hPc χ) (hP0 χ) hT hAT)
    dsimp only
    convert h using 2 <;> congr!
  have hCnn : 0 ≤ ∑ χ ∈ Finset.univ \ E, ∫ η in A, P χ η :=
    Finset.sum_nonneg fun χ _ => setIntegral_nonneg hA fun t _ => hP0 χ t
  have hcard : ((Finset.univ \ E).card : ℝ) ≤ (q.totient : ℝ) := by
    have h1 : ((Finset.univ : Finset (DirichletCharacter ℂ q)) \ E).card ≤
        (Finset.univ : Finset (DirichletCharacter ℂ q)).card :=
      Finset.card_le_card Finset.sdiff_subset
    rw [Finset.card_univ, ← Nat.card_eq_fintype_card,
      DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ q] at h1
    exact_mod_cast h1
  have hφ : (0 : ℝ) < (q.totient : ℝ) := by
    exact_mod_cast Nat.totient_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne q))
  have hcomp : ((Finset.univ \ E).card : ℝ) * ∑ χ ∈ Finset.univ \ E, ∫ η in A, P χ η ≤
      (q.totient : ℝ) * (fun (Y T : ℝ) (b : ℕ → ℂ) (v : ℝ) (q : ℕ) (E : Finset (DirichletCharacter ℂ q)) =>
  ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)) \ E,
    ∫ t in (-1 / T)..(1 / T),
      ‖polynomial512 (Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊)
        (fun m : ℕ => b m * χ (m : ZMod q) - delta χ * v / Real.log Y) t‖ ^ 2) Y T b v q E :=
    mul_le_mul hcard hC hCnn hφ.le
  have hexc : (E.card : ℝ) * ∑ χ ∈ E, ∫ η in A, P χ η ≤ (E.card : ℝ) * ((E.card : ℝ) * B) :=
    mul_le_mul_of_nonneg_left hE (Nat.cast_nonneg _)
  have hfin : c2 * ((E.card : ℝ) * ((E.card : ℝ) * B) +
      (q.totient : ℝ) * (fun (Y T : ℝ) (b : ℕ → ℂ) (v : ℝ) (q : ℕ) (E : Finset (DirichletCharacter ℂ q)) =>
  ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)) \ E,
    ∫ t in (-1 / T)..(1 / T),
      ‖polynomial512 (Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊)
        (fun m : ℕ => b m * χ (m : ZMod q) - delta χ * v / Real.log Y) t‖ ^ 2) Y T b v q E) =
      c2 * (E.card : ℝ) ^ 2 * B +
        4 * ((q : ℝ) / (q.totient : ℝ)) * (fun (Y T : ℝ) (b : ℕ → ℂ) (v : ℝ) (q : ℕ) (E : Finset (DirichletCharacter ℂ q)) =>
  ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)) \ E,
    ∫ t in (-1 / T)..(1 / T),
      ‖polynomial512 (Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊)
        (fun m : ℕ => b m * χ (m : ZMod q) - delta χ * v / Real.log Y) t‖ ^ 2) Y T b v q E := by
    generalize (fun (Y T : ℝ) (b : ℕ → ℂ) (v : ℝ) (q : ℕ) (E : Finset (DirichletCharacter ℂ q)) =>
  ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)) \ E,
    ∫ t in (-1 / T)..(1 / T),
      ‖polynomial512 (Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊)
        (fun m : ℕ => b m * χ (m : ZMod q) - delta χ * v / Real.log Y) t‖ ^ 2) Y T b v q E = CE
    rw [hc2]; field_simp
  calc _ ≤ _ := hstep
    _ ≤ c1 * (∫ η in A, ‖polynomial512 S (fun _ => 1) η‖ ^ 2) +
        c2 * ((E.card : ℝ) * ((E.card : ℝ) * B) +
          (q.totient : ℝ) * (fun (Y T : ℝ) (b : ℕ → ℂ) (v : ℝ) (q : ℕ) (E : Finset (DirichletCharacter ℂ q)) =>
  ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)) \ E,
    ∫ t in (-1 / T)..(1 / T),
      ‖polynomial512 (Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊)
        (fun m : ℕ => b m * χ (m : ZMod q) - delta χ * v / Real.log Y) t‖ ^ 2) Y T b v q E) := by
      have := mul_le_mul_of_nonneg_left (add_le_add hexc hcomp) hc2nn
      linarith
    _ = _ := by rw [hfin]; ring


/- ===== S4LocalEnergyWindow ===== -/
/-- P0069 page 9 display 2.11 to 2.12, helper: finite union bound. The integral of a
nonnegative function over a set covered by finitely many measurable sets is at most the sum
of the integrals over the covering sets. -/
private theorem s4_setIntegral_le_sum_cover {ι : Type*} (F : Finset ι) (f : ℝ → ℝ)
    (hf : ∀ t, 0 ≤ f t) (S : Set ℝ) (Sp : ι → Set ℝ) (hSm : MeasurableSet S)
    (hSpm : ∀ p ∈ F, MeasurableSet (Sp p)) (hint : ∀ p ∈ F, IntegrableOn f (Sp p))
    (hcov : S ⊆ ⋃ p ∈ F, Sp p) :
    ∫ t in S, f t ≤ ∑ p ∈ F, ∫ t in Sp p, f t := by
  rw [← integral_indicator hSm]
  have hsum : ∑ p ∈ F, ∫ t in Sp p, f t = ∫ t, ∑ p ∈ F, (Sp p).indicator f t := by
    rw [integral_finsetSum _ (fun p hp => (hint p hp).integrable_indicator (hSpm p hp))]
    exact Finset.sum_congr rfl fun p hp => (integral_indicator (hSpm p hp)).symm
  rw [hsum]
  have hnn : ∀ (p : ι) (t : ℝ), 0 ≤ (Sp p).indicator f t :=
    fun p t => indicator_nonneg (fun t _ => hf t) t
  apply integral_mono_of_nonneg
  · exact Filter.Eventually.of_forall fun t => indicator_nonneg (fun t _ => hf t) t
  · exact integrable_finsetSum _ fun p hp => (hint p hp).integrable_indicator (hSpm p hp)
  · refine Filter.Eventually.of_forall fun t => ?_
    by_cases ht : t ∈ S
    · obtain ⟨p, hp, htp⟩ := mem_iUnion₂.mp (hcov ht)
      simp only [indicator_of_mem ht]
      calc f t = (Sp p).indicator f t := (indicator_of_mem htp f).symm
        _ ≤ ∑ p ∈ F, (Sp p).indicator f t :=
          Finset.single_le_sum (f := fun p => (Sp p).indicator f t) (fun i _ => hnn i t) hp
    · simp only [indicator_of_notMem ht]
      exact Finset.sum_nonneg fun i _ => hnn i t

/-- P0069 page 9 before display 2.12, helper: a point `t` of the complete period
`(1/Q, 1 + 1/Q]` within `1/(qQ)` of `r/q`, with `q + 1 < Q`, has `1 ≤ r ≤ q`, so the
fraction is one of the major arc centres. -/
private theorem s4_arc_numerator_range (Q q : ℕ) (r : ℤ) (t : ℝ) (hq1 : 1 ≤ q) (hqQ : q + 1 < Q)
    (ht : t ∈ Ioc (1 / (Q : ℝ)) (1 + 1 / (Q : ℝ)))
    (habs : |t - (r : ℝ) / (q : ℝ)| ≤ 1 / ((q : ℝ) * (Q : ℝ))) : 1 ≤ r ∧ r ≤ q := by
  have hq : (0 : ℝ) < q := by exact_mod_cast hq1
  have hq1' : (1 : ℝ) ≤ q := by exact_mod_cast hq1
  have hQ : (0 : ℝ) < Q := by exact_mod_cast (by omega : 0 < Q)
  have hqQ' : (q : ℝ) + 1 < Q := by exact_mod_cast hqQ
  have hpos : (0 : ℝ) < q * Q := mul_pos hq hQ
  obtain ⟨hlo, hhi⟩ := abs_le.mp habs
  have e1 : (1 / (Q : ℝ) - 1 / ((q : ℝ) * Q)) * ((q : ℝ) * Q) = q - 1 := by
    field_simp
  have e2 : (r : ℝ) / q * ((q : ℝ) * Q) = r * Q := by
    field_simp
  have e3 : (1 + 1 / (Q : ℝ) + 1 / ((q : ℝ) * Q)) * ((q : ℝ) * Q) = q * Q + q + 1 := by
    field_simp
  have h1 : (q : ℝ) - 1 < r * Q := by
    rw [← e1, ← e2]
    exact mul_lt_mul_of_pos_right (by linarith [ht.1]) hpos
  have h2 : (r : ℝ) * Q ≤ q * Q + q + 1 := by
    rw [← e2, ← e3]
    exact mul_le_mul_of_nonneg_right (by linarith [ht.2]) hpos.le
  constructor
  · by_contra hc
    have hr0 : (r : ℝ) ≤ 0 := by exact_mod_cast (by omega : r ≤ 0)
    nlinarith
  · by_contra hc
    have hr1 : (q : ℝ) + 1 ≤ r := by exact_mod_cast (by omega : (q : ℤ) + 1 ≤ r)
    nlinarith

/-- P0069 page 9 displays 2.12 to 2.14 and page 10 display 2.15, helper: on one arc around
`r/q` of half width `1/(qQ)`, with the major arc removed when `q` is small, the energy of S2
is at most the uniform bound `Bd`. This combines the arc expansion with the two principal
bounds. -/
private theorem s4_window_arc (ε D x : ℝ) (b : ℕ → ℂ) (v : ℝ)
    (E : (q : ℕ) → Finset (DirichletCharacter ℂ q)) (Bd : ℝ)
    (hx : 1 < x) (hQ : 2 ≤ order512 ε x)
    (hsupp : ∀ q : ℕ, 1 ≤ q → q ≤ order512 ε x →
      ∀ m ∈ (fun (Y : ℝ) => Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊) (length512 ε x), b m ≠ 0 → Nat.Coprime m q)
    (harc : ∀ q : ℕ, 1 ≤ q → q ≤ order512 ε x →
      2 * (‖(v : ℂ) / (Real.log (length512 ε x) : ℂ)‖ ^ 2 / (q.totient : ℝ) ^ 2) *
          (if q ≤ ⌊Real.log x ^ (2 * D)⌋₊ then
            (q : ℝ) * length512 ε x / (2 * Real.log x ^ (4 * D))
           else (((fun (Y : ℝ) => Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊) (length512 ε x)).card : ℝ)) +
        4 * ((q : ℝ) / (q.totient : ℝ) ^ 2) * ((E q).card : ℝ) ^ 2 *
          (2 * ∑ m ∈ (fun (Y : ℝ) => Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊) (length512 ε x), ‖b m‖ ^ 2 +
            2 * (((fun (Y : ℝ) => Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊) (length512 ε x)).card : ℝ) *
              ‖(v : ℂ) / (Real.log (length512 ε x) : ℂ)‖ ^ 2) +
        4 * ((q : ℝ) / (q.totient : ℝ)) *
          (fun (Y T : ℝ) (b : ℕ → ℂ) (v : ℝ) (q : ℕ) (E : Finset (DirichletCharacter ℂ q)) =>
  ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)) \ E,
    ∫ t in (-1 / T)..(1 / T),
      ‖polynomial512 (Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊)
        (fun m : ℕ => b m * χ (m : ZMod q) - delta χ * v / Real.log Y) t‖ ^ 2) (length512 ε x) ((q : ℝ) * order512 ε x) b v q (E q)
        ≤ Bd)
    (q : ℕ) (r : ℤ) (hq1 : 1 ≤ q) (hqQ : q ≤ order512 ε x) (hr : IsCoprime r (q : ℤ))
    (A : Set ℝ) (hA : MeasurableSet A)
    (hAT : A ⊆ Icc (-1 / ((q : ℝ) * order512 ε x)) (1 / ((q : ℝ) * order512 ε x)))
    (hfar : q ≤ ⌊Real.log x ^ (2 * D)⌋₊ → ∀ η ∈ A,
      Real.log x ^ (4 * D) / (q * length512 ε x) ≤ |η|) :
    ∫ η in A, ‖polynomial512 ((fun (Y : ℝ) => Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊) (length512 ε x)) b ((r : ℝ) / q + η)‖ ^ 2
      ≤ Bd := by
  have : NeZero q := ⟨by omega⟩
  have hq : (1 : ℝ) ≤ q := by exact_mod_cast hq1
  have hQr : (2 : ℝ) ≤ order512 ε x := by exact_mod_cast hQ
  have hT : (2 : ℝ) ≤ (q : ℝ) * order512 ε x := by nlinarith
  have hrU : IsUnit ((r : ℤ) : ZMod q) := by
    obtain ⟨a, c, hac⟩ := hr
    have h := congrArg (Int.cast : ℤ → ZMod q) hac
    push_cast at h
    rw [ZMod.natCast_self, mul_zero, add_zero] at h
    exact IsUnit.of_mul_eq_one_right _ h
  have hsU : ∀ m ∈ (fun (Y : ℝ) => Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊) (length512 ε x), b m ≠ 0 → IsUnit (m : ZMod q) :=
    fun m hm hbm => (ZMod.isUnit_iff_coprime m q).mpr (hsupp q hq1 hqQ m hm hbm)
  have h1 := s4_arc_integral (length512 ε x) ((q : ℝ) * order512 ε x) v hT b r hrU hsU (E q)
    A hA hAT
  have hhalf : ∀ η ∈ A, |η| ≤ 1 / 2 := by
    intro η hη
    have h := hAT hη
    have hle : 1 / ((q : ℝ) * order512 ε x) ≤ 1 / 2 :=
      one_div_le_one_div_of_le (by norm_num) hT
    rw [neg_div] at h
    exact abs_le.mpr ⟨by linarith [h.1], by linarith [h.2]⟩
  have hI : (∫ η in A, ‖polynomial512 ((fun (Y : ℝ) => Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊) (length512 ε x))
        (fun _ => 1) η‖ ^ 2) ≤
      (if q ≤ ⌊Real.log x ^ (2 * D)⌋₊ then
        (q : ℝ) * length512 ε x / (2 * Real.log x ^ (4 * D))
       else (((fun (Y : ℝ) => Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊) (length512 ε x)).card : ℝ)) := by
    split_ifs with hL
    · have hY : 0 < length512 ε x := Real.rpow_pos_of_pos (by linarith) _
      have hlog : 0 < Real.log x ^ (4 * D) := Real.rpow_pos_of_pos (Real.log_pos hx) _
      have hqp : (0 : ℝ) < q := by linarith
      have hδ : 0 < Real.log x ^ (4 * D) / (q * length512 ε x) := by positivity
      have h2 := s4_principal_far (length512 ε x) _ hδ A hA
        (fun η hη => ⟨hfar hL η hη, hhalf η hη⟩)
      refine h2.trans (le_of_eq ?_)
      field_simp
    · refine s4_principal_all (length512 ε x) A hA (fun η hη => ?_)
      have h := abs_le.mp (hhalf η hη)
      exact ⟨by linarith [h.1], h.2⟩
  have ha : 0 ≤ 2 * (‖(v : ℂ) / (Real.log (length512 ε x) : ℂ)‖ ^ 2 / (q.totient : ℝ) ^ 2) := by
    positivity
  linarith [mul_le_mul_of_nonneg_left hI ha, harc q hq1 hqQ]

/-- P0069 page 5, helper: the minor arcs form a measurable set. -/
private theorem s4_measurableSet_minor512 (ε D x : ℝ) : MeasurableSet (minor512 ε D x) := by
  unfold minor512 major512 period512
  refine measurableSet_Ioc.diff (measurableSet_Ioc.inter ?_)
  refine Finset.measurableSet_biUnion _ fun q _ => ?_
  exact Finset.measurableSet_biUnion _ fun r _ => measurableSet_Icc

/-- P0069 page 9 displays 2.11 to 2.14 and page 10 display 2.15, for one fixed x: the minor
arc part of the window (ζ - 1/H, ζ + 1/H) meets at most two punctured arcs, on each the
energy of S2 is at most the sum of the principal bound 2.14, the exceptional character bound
after 2.15 and q/φ(q) times the complementary character energy, so a uniform bound Bd for
that sum over q ≤ Q gives local energy at most 2 Bd. CONDITIONAL on the leaves of this
split. PROVED fable-20261129 S4. -/
private theorem s4_window_bound (ε D x : ℝ) (b : ℕ → ℂ) (v : ℝ)
    (E : (q : ℕ) → Finset (DirichletCharacter ℂ q)) (ζ Bd : ℝ)
    (hx : 1 < x) (hQ : 2 ≤ order512 ε x)
    (hQD : ⌊Real.log x ^ (2 * D)⌋₊ + 1 < order512 ε x)
    (hsupp : ∀ q : ℕ, 1 ≤ q → q ≤ order512 ε x →
      ∀ m ∈ (fun (Y : ℝ) => Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊) (length512 ε x), b m ≠ 0 → Nat.Coprime m q)
    (harc : ∀ q : ℕ, 1 ≤ q → q ≤ order512 ε x →
      2 * (‖(v : ℂ) / (Real.log (length512 ε x) : ℂ)‖ ^ 2 / (q.totient : ℝ) ^ 2) *
          (if q ≤ ⌊Real.log x ^ (2 * D)⌋₊ then
            (q : ℝ) * length512 ε x / (2 * Real.log x ^ (4 * D))
           else (((fun (Y : ℝ) => Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊) (length512 ε x)).card : ℝ)) +
        4 * ((q : ℝ) / (q.totient : ℝ) ^ 2) * ((E q).card : ℝ) ^ 2 *
          (2 * ∑ m ∈ (fun (Y : ℝ) => Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊) (length512 ε x), ‖b m‖ ^ 2 +
            2 * (((fun (Y : ℝ) => Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊) (length512 ε x)).card : ℝ) *
              ‖(v : ℂ) / (Real.log (length512 ε x) : ℂ)‖ ^ 2) +
        4 * ((q : ℝ) / (q.totient : ℝ)) *
          (fun (Y T : ℝ) (b : ℕ → ℂ) (v : ℝ) (q : ℕ) (E : Finset (DirichletCharacter ℂ q)) =>
  ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)) \ E,
    ∫ t in (-1 / T)..(1 / T),
      ‖polynomial512 (Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊)
        (fun m : ℕ => b m * χ (m : ZMod q) - delta χ * v / Real.log Y) t‖ ^ 2) (length512 ε x) ((q : ℝ) * order512 ε x) b v q (E q)
        ≤ Bd) :
    localMinorEnergy512 ε D x b ζ ≤ 2 * Bd := by
  have hx0 : 0 < x := by linarith
  set Y := length512 ε x with hYdef
  set Q := order512 ε x with hQdef
  set H : ℝ := x ^ ((11 / 20 + ε) * (2 * (1 / 16 - 1 / 10 ^ 5))) with hHdef
  have hHpos : 0 < H := Real.rpow_pos_of_pos hx0 _
  have hHY : H = Y ^ (2 * (1 / 16 - 1 / 10 ^ 5) : ℝ) := by
    rw [hHdef, hYdef, length512, Real.rpow_mul hx0.le]
  have hQle : (Q : ℝ) ≤ (Y ^ (2 * (1 / 16 - 1 / 10 ^ 5) : ℝ)) ^ (1 / 2 : ℝ) / 2 := by
    rw [hQdef, order512]
    exact Nat.floor_le (div_nonneg (Real.rpow_nonneg (Real.rpow_nonneg
      (Real.rpow_nonneg hx0.le _) _) _) (by norm_num))
  have hρ : 2 * (1 / H) * (Q : ℝ) ^ 2 ≤ 1 := by
    rw [← hHY, ← Real.sqrt_eq_rpow] at hQle
    have hs : Real.sqrt H ^ 2 = H := Real.sq_sqrt hHpos.le
    have hQ0 : (0 : ℝ) ≤ Q := Nat.cast_nonneg _
    rw [show 2 * (1 / H) * (Q : ℝ) ^ 2 = (2 * (Q : ℝ) ^ 2) / H by ring, div_le_one hHpos]
    nlinarith [Real.sqrt_nonneg H]
  obtain ⟨F, hcard, hF, hcov⟩ := s4_farey_two_arcs Q (by omega) (1 / H) hρ ζ
  set f : ℝ → ℝ := fun t => ‖polynomial512 ((fun (Y : ℝ) => Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊) Y) b t‖ ^ 2 with hfdef
  have hfc : Continuous f := (continuous_polynomial512 _ _).norm.pow 2
  have hf0 : ∀ t, 0 ≤ f t := fun t => by positivity
  set S : Set ℝ := Ioo (ζ - 1 / H) (ζ + 1 / H) ∩ minor512 ε D x with hSdef
  have hSm : MeasurableSet S := measurableSet_Ioo.inter (s4_measurableSet_minor512 ε D x)
  let Sp : ℕ × ℤ → Set ℝ := fun p =>
    S ∩ {t | |t - (p.2 : ℝ) / (p.1 : ℝ)| ≤ 1 / ((p.1 : ℝ) * (Q : ℝ))}
  have hSpm : ∀ p, MeasurableSet (Sp p) := fun p =>
    hSm.inter (isClosed_le (by fun_prop) continuous_const).measurableSet
  have hint : ∀ p, IntegrableOn f (Sp p) := fun p =>
    (hfc.integrableOn_Icc (a := ζ - 1 / H) (b := ζ + 1 / H)).mono_set
      (fun t ht => Ioo_subset_Icc_self ht.1.1)
  have hcover : S ⊆ ⋃ p ∈ F, Sp p := by
    intro t ht
    obtain ⟨p, hp, hpt⟩ := hcov t ht.1
    exact mem_iUnion₂.mpr ⟨p, hp, ht, hpt⟩
  have hunion := s4_setIntegral_le_sum_cover F f hf0 S Sp hSm (fun p _ => hSpm p)
    (fun p _ => hint p) hcover
  have hBd0 : 0 ≤ Bd := by
    have h := s4_window_arc ε D x b v E Bd hx hQ hsupp harc 1 1 le_rfl (by omega)
      isCoprime_one_left ∅ MeasurableSet.empty (empty_subset _)
      (fun _ η hη => absurd hη (notMem_empty η))
    simpa using h
  have hterm : ∀ p ∈ F, ∫ t in Sp p, f t ≤ Bd := by
    rintro ⟨q, r⟩ hp
    obtain ⟨hq1, hqQ, hr⟩ := hF (q, r) hp
    simp only at hq1 hqQ hr
    have hemb : MeasurableEmbedding (fun η : ℝ => (r : ℝ) / (q : ℝ) + η) :=
      measurableEmbedding_addLeft _
    have htr := (measurePreserving_add_left volume ((r : ℝ) / (q : ℝ))).setIntegral_preimage_emb
      hemb f (Sp (q, r))
    rw [← htr]
    refine s4_window_arc ε D x b v E Bd hx hQ hsupp harc q r hq1 hqQ hr _
      ((hSpm (q, r)).preimage hemb.measurable) ?_ ?_
    · intro η hη
      have h : |(r : ℝ) / (q : ℝ) + η - (r : ℝ) / (q : ℝ)| ≤ 1 / ((q : ℝ) * (Q : ℝ)) := hη.2
      rw [add_sub_cancel_left] at h
      rw [neg_div]
      exact abs_le.mp h
    · intro hL η hη
      have hmin : (r : ℝ) / (q : ℝ) + η ∈ minor512 ε D x := hη.1.2
      have habs : |(r : ℝ) / (q : ℝ) + η - (r : ℝ) / (q : ℝ)| ≤ 1 / ((q : ℝ) * (Q : ℝ)) := hη.2
      have hper : (r : ℝ) / (q : ℝ) + η ∈ Ioc (1 / (Q : ℝ)) (1 + 1 / (Q : ℝ)) := hmin.1
      obtain ⟨hr1, hrq⟩ := s4_arc_numerator_range Q q r _ hq1 (by omega) hper habs
      by_contra hlt
      rw [not_le] at hlt
      apply hmin.2
      have hrn : ((r.toNat : ℕ) : ℤ) = r := Int.toNat_of_nonneg (by omega)
      have hrR : ((r.toNat : ℕ) : ℝ) = (r : ℝ) := by
        exact_mod_cast congrArg (Int.cast : ℤ → ℝ) hrn
      have hcop : Nat.Coprime r.toNat q := Nat.isCoprime_iff_coprime.mp (by rw [hrn]; exact hr)
      refine ⟨hmin.1, ?_⟩
      simp only [mem_iUnion]
      refine ⟨q, Finset.mem_Icc.mpr ⟨hq1, le_min hqQ hL⟩, r.toNat,
        Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hcop⟩, ?_⟩
      rw [hrR]
      obtain ⟨h1, h2⟩ := abs_lt.mp hlt
      exact ⟨by linarith, by linarith⟩
  have hfinal : ∑ p ∈ F, ∫ t in Sp p, f t ≤ 2 * Bd := by
    have h := Finset.sum_le_card_nsmul F _ Bd hterm
    rw [nsmul_eq_mul] at h
    have hc : (F.card : ℝ) ≤ 2 := by exact_mod_cast hcard
    nlinarith
  exact hunion.trans hfinal


/- ===== S4LocalEnergyFinal ===== -/
/-- P0069 page 10, the principal term 2.14 for q ≤ L^(2D), pure real form: with φ ≥ 1,
q ≤ P = L^(2D) and 1/P ≤ w the bound 2 (c^2/φ^2) q Y / (2 P^2) is at most v^2 Y w.
PROVED fable-20261129 S4. -/
private theorem s4_principal_small_real (cn v φ q Y P w : ℝ) (hcn : 0 ≤ cn) (hcv : cn ≤ |v|)
    (hφ : 1 ≤ φ) (hq : 0 ≤ q) (hqP : q ≤ P) (hP : 0 < P) (hY : 0 ≤ Y)
    (hwP : 1 ≤ w * P) :
    2 * (cn ^ 2 / φ ^ 2) * (q * Y / (2 * P ^ 2)) ≤ v ^ 2 * Y * w := by
  have hcv2 : cn ^ 2 ≤ v ^ 2 := by rw [← sq_abs v]; exact pow_le_pow_left₀ hcn hcv 2
  have hφ2 : (1:ℝ) ≤ φ ^ 2 := by nlinarith
  have h1 : cn ^ 2 / φ ^ 2 ≤ v ^ 2 := by
    rw [div_le_iff₀ (by linarith)]
    nlinarith [mul_nonneg (sq_nonneg v) (sub_nonneg.mpr hφ2)]
  have h2 : q * Y / (2 * P ^ 2) ≤ Y * w / 2 := by
    rw [div_le_iff₀ (by positivity)]
    have h3 : q ≤ w * P ^ 2 := by nlinarith [mul_nonneg hP.le (sub_nonneg.mpr hwP)]
    nlinarith [mul_le_mul_of_nonneg_right h3 hY]
  have h0 : 0 ≤ q * Y / (2 * P ^ 2) := div_nonneg (mul_nonneg hq hY) (by positivity)
  have := mul_le_mul h1 h2 h0 (sq_nonneg v)
  linarith

/-- P0069 page 10, the principal term 2.14 for q > L^(2D), pure real form: with
q ≤ φ lg, lg ≤ 3 l, P ≤ q, card J ≤ 2 Y and l^2/P^2 ≤ w the bound 2 (c^2/φ^2) card J is at
most 36 v^2 Y w. PROVED fable-20261129 S4. -/
private theorem s4_principal_large_real (cn v φ q lg l Y P w cJ : ℝ) (hcn : 0 ≤ cn) (hcv : cn ≤ |v|)
    (hφ : 0 < φ) (hqφ : q ≤ φ * lg) (hlg : lg ≤ 3 * l) (hP : 0 < P) (hPq : P ≤ q)
    (hcJ0 : 0 ≤ cJ) (hcJ : cJ ≤ 2 * Y) (hw : 0 ≤ w) (hlw : l ^ 2 ≤ w * P ^ 2) :
    2 * (cn ^ 2 / φ ^ 2) * cJ ≤ 36 * v ^ 2 * Y * w := by
  have hcv2 : cn ^ 2 ≤ v ^ 2 := by rw [← sq_abs v]; exact pow_le_pow_left₀ hcn hcv 2
  have hPφ : P ≤ 3 * l * φ := by nlinarith [mul_le_mul_of_nonneg_left hlg hφ.le]
  have h1 : P ^ 2 ≤ (3 * l * φ) ^ 2 := pow_le_pow_left₀ hP.le hPφ 2
  have h2 : 1 ≤ 9 * w * φ ^ 2 := by
    have h3 : 1 * P ^ 2 ≤ (9 * w * φ ^ 2) * P ^ 2 := by
      nlinarith [mul_le_mul_of_nonneg_right hlw (sq_nonneg φ)]
    exact le_of_mul_le_mul_right h3 (pow_pos hP 2)
  have h4 : cn ^ 2 / φ ^ 2 ≤ 9 * v ^ 2 * w := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left h2 (sq_nonneg v)]
  have h5 : 0 ≤ 9 * v ^ 2 * w := by positivity
  have := mul_le_mul h4 hcJ hcJ0 h5
  linarith

/-- P0069 page 10, the exceptional character term after display 2.15, pure real form:
4 (q/φ^2) |E|^2 (2 S2 + 2 card J c^2) with |E|^2 ≤ C5^2 q e4, q/φ ≤ 3 l, S2 ≤ S Y lc is at
most 36 C5^2 (2 S + 4 v^2) Y l^2 e4 lc. PROVED fable-20261129 S4. -/
private theorem s4_exceptional_real (cn v φ q lg l Y w cJ cE C5 e4 S S2 lc : ℝ)
    (hcn : 0 ≤ cn) (hcv : cn ≤ |v|) (hφ : 0 < φ) (hq : 0 < q) (hqφ : q ≤ φ * lg)
    (hlg : lg ≤ 3 * l) (hcJ0 : 0 ≤ cJ) (hcJ : cJ ≤ 2 * Y) (hY : 0 ≤ Y)
    (hE : cE ^ 2 ≤ C5 ^ 2 * q * e4) (he4 : 0 ≤ e4) (hS : 0 ≤ S) (hS2 : S2 ≤ S * Y * lc)
    (hS20 : 0 ≤ S2) (hlc : 1 ≤ lc) (hw : l ^ 2 * e4 * lc ≤ w) :
    4 * (q / φ ^ 2) * cE ^ 2 * (2 * S2 + 2 * cJ * cn ^ 2) ≤
      36 * C5 ^ 2 * (2 * S + 4 * v ^ 2) * Y * w := by
  have hcv2 : cn ^ 2 ≤ v ^ 2 := by rw [← sq_abs v]; exact pow_le_pow_left₀ hcn hcv 2
  have hr : q / φ ≤ 3 * l := by
    rw [div_le_iff₀ hφ]; nlinarith [mul_le_mul_of_nonneg_left hlg hφ.le]
  have hr0 : 0 ≤ q / φ := div_nonneg hq.le hφ.le
  have hr2 : (q / φ) ^ 2 ≤ 9 * l ^ 2 := by
    have := pow_le_pow_left₀ hr0 hr 2; linarith
  have hin : 2 * S2 + 2 * cJ * cn ^ 2 ≤ (2 * S + 4 * v ^ 2) * Y * lc := by
    have h1 : cJ * cn ^ 2 ≤ 2 * Y * v ^ 2 := mul_le_mul hcJ hcv2 (sq_nonneg _) (by linarith)
    have h2 : Y * v ^ 2 ≤ Y * v ^ 2 * lc :=
      le_mul_of_one_le_right (mul_nonneg hY (sq_nonneg _)) hlc
    linarith
  have hin0 : 0 ≤ 2 * S2 + 2 * cJ * cn ^ 2 := by
    have := mul_nonneg hcJ0 (sq_nonneg cn); linarith
  have hqφ0 : 0 ≤ 4 * (q / φ ^ 2) := by
    have := div_nonneg hq.le (sq_nonneg φ); linarith
  have hC5e : 0 ≤ C5 ^ 2 * e4 := mul_nonneg (sq_nonneg _) he4
  have hout : 4 * (q / φ ^ 2) * cE ^ 2 ≤ 36 * l ^ 2 * C5 ^ 2 * e4 := by
    have h1 : 4 * (q / φ ^ 2) * cE ^ 2 ≤ 4 * (q / φ ^ 2) * (C5 ^ 2 * q * e4) :=
      mul_le_mul_of_nonneg_left hE hqφ0
    have h2 : 4 * (q / φ ^ 2) * (C5 ^ 2 * q * e4) = (q / φ) ^ 2 * (4 * (C5 ^ 2 * e4)) := by
      field_simp
    have h3 : (q / φ) ^ 2 * (4 * (C5 ^ 2 * e4)) ≤ (9 * l ^ 2) * (4 * (C5 ^ 2 * e4)) :=
      mul_le_mul_of_nonneg_right hr2 (by linarith)
    linarith
  have hout0 : 0 ≤ 36 * l ^ 2 * C5 ^ 2 * e4 := by
    have := mul_nonneg (sq_nonneg l) hC5e; linarith
  have hK0 : 0 ≤ 36 * C5 ^ 2 * (2 * S + 4 * v ^ 2) * Y := by
    have h1 : 0 ≤ 2 * S + 4 * v ^ 2 := by have := sq_nonneg v; linarith
    have := mul_nonneg (mul_nonneg (sq_nonneg C5) h1) hY; linarith
  calc 4 * (q / φ ^ 2) * cE ^ 2 * (2 * S2 + 2 * cJ * cn ^ 2)
      ≤ (36 * l ^ 2 * C5 ^ 2 * e4) * ((2 * S + 4 * v ^ 2) * Y * lc) :=
        mul_le_mul hout hin hin0 hout0
    _ = 36 * C5 ^ 2 * (2 * S + 4 * v ^ 2) * Y * (l ^ 2 * e4 * lc) := by ring
    _ ≤ 36 * C5 ^ 2 * (2 * S + 4 * v ^ 2) * Y * w := mul_le_mul_of_nonneg_left hw hK0

/-- P0069 page 10, the complementary character term of display 2.15, pure real form:
4 (q/φ) CE with q/φ ≤ 3 l and CE ≤ Cch Y eA is at most 12 |Cch| Y l eA.
PROVED fable-20261129 S4. -/
private theorem s4_complement_real (φ q lg l Y w CE Cch eA : ℝ)
    (hφ : 0 < φ) (hq : 0 < q) (hqφ : q ≤ φ * lg) (hlg : lg ≤ 3 * l) (hY : 0 ≤ Y)
    (hCE : CE ≤ Cch * Y * eA) (heA : 0 ≤ eA) (hw : l * eA ≤ w) :
    4 * (q / φ) * CE ≤ 12 * |Cch| * Y * w := by
  have hr : q / φ ≤ 3 * l := by
    rw [div_le_iff₀ hφ]; nlinarith [mul_le_mul_of_nonneg_left hlg hφ.le]
  have hr0 : 0 ≤ q / φ := div_nonneg hq.le hφ.le
  have hYe : 0 ≤ Y * eA := mul_nonneg hY heA
  have h1 : CE ≤ |Cch| * (Y * eA) := by
    have := mul_le_mul_of_nonneg_right (le_abs_self Cch) hYe; linarith
  have h10 : 0 ≤ |Cch| * (Y * eA) := mul_nonneg (abs_nonneg _) hYe
  have h2 : 4 * (q / φ) * CE ≤ 4 * (q / φ) * (|Cch| * (Y * eA)) :=
    mul_le_mul_of_nonneg_left h1 (by linarith)
  have h3 : (q / φ) * (|Cch| * (Y * eA)) ≤ (3 * l) * (|Cch| * (Y * eA)) :=
    mul_le_mul_of_nonneg_right hr h10
  have h4 : (|Cch| * Y) * (l * eA) ≤ (|Cch| * Y) * w :=
    mul_le_mul_of_nonneg_left hw (mul_nonneg (abs_nonneg _) hY)
  linarith

/-- P0069 page 10, displays 2.14 and 2.15 for one fixed large x: the three terms of the arc
bound, principal, exceptional and complementary, sum to at most K Y L^(-L) uniformly in
q ≤ Q, given the count of exceptional characters, the complementary energy and the
coefficient energy of S2. PROVED fable-20261129 S4. -/
private theorem s4_arc_sum_fixed (ε D L A c x v S C5 Cch : ℝ) (b : ℕ → ℂ)
    (E : (q : ℕ) → Finset (DirichletCharacter ℂ q))
    (hε : 0 < ε) (he : ε < 1 / 100) (hD : L / 2 + 2 ≤ D) (hL : 0 < L) (hc : 0 ≤ c)
    (hA1 : 2 + c + L ≤ 4 * A) (hA2 : L + 1 ≤ A) (hx1 : 1 < x) (hl : 2 ≤ Real.log x)
    (hS : 0 ≤ S)
    (hS2 : ∑ m ∈ (fun (Y : ℝ) => Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊) (length512 ε x), ‖b m‖ ^ 2 ≤
      S * length512 ε x * Real.log x ^ c)
    (h5 : ∀ q : ℕ, 1 ≤ q → q ≤ order512 ε x →
      ((E q).card : ℝ) ≤ C5 * (q : ℝ) ^ (1 / 2 : ℝ) * Real.log x ^ (-2 * A))
    (hch : ∀ q : ℕ, 1 ≤ q → q ≤ order512 ε x →
      (fun (Y T : ℝ) (b : ℕ → ℂ) (v : ℝ) (q : ℕ) (E : Finset (DirichletCharacter ℂ q)) =>
  ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)) \ E,
    ∫ t in (-1 / T)..(1 / T),
      ‖polynomial512 (Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊)
        (fun m : ℕ => b m * χ (m : ZMod q) - delta χ * v / Real.log Y) t‖ ^ 2) (length512 ε x) ((q : ℝ) * order512 ε x) b v q (E q) ≤
        Cch * length512 ε x * Real.log x ^ (-A)) :
    ∀ q : ℕ, 1 ≤ q → q ≤ order512 ε x →
      2 * (‖(v : ℂ) / (Real.log (length512 ε x) : ℂ)‖ ^ 2 / (q.totient : ℝ) ^ 2) *
          (if q ≤ ⌊Real.log x ^ (2 * D)⌋₊ then
            (q : ℝ) * length512 ε x / (2 * Real.log x ^ (4 * D))
           else (((fun (Y : ℝ) => Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊) (length512 ε x)).card : ℝ)) +
        4 * ((q : ℝ) / (q.totient : ℝ) ^ 2) * ((E q).card : ℝ) ^ 2 *
          (2 * ∑ m ∈ (fun (Y : ℝ) => Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊) (length512 ε x), ‖b m‖ ^ 2 +
            2 * (((fun (Y : ℝ) => Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊) (length512 ε x)).card : ℝ) *
              ‖(v : ℂ) / (Real.log (length512 ε x) : ℂ)‖ ^ 2) +
        4 * ((q : ℝ) / (q.totient : ℝ)) *
          (fun (Y T : ℝ) (b : ℕ → ℂ) (v : ℝ) (q : ℕ) (E : Finset (DirichletCharacter ℂ q)) =>
  ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)) \ E,
    ∫ t in (-1 / T)..(1 / T),
      ‖polynomial512 (Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊)
        (fun m : ℕ => b m * χ (m : ZMod q) - delta χ * v / Real.log Y) t‖ ^ 2) (length512 ε x) ((q : ℝ) * order512 ε x) b v q (E q)
        ≤ (36 * v ^ 2 + 36 * C5 ^ 2 * (2 * S + 4 * v ^ 2) + 12 * |Cch|) *
            length512 ε x * Real.log x ^ (-L) := by
  intro q hq1 hqQ
  have hx0 : 0 < x := by linarith
  have hθ : (order512 ε x : ℝ) ≤ x := by
    unfold order512 length512
    refine le_trans (Nat.floor_le (by positivity)) ?_
    rw [← Real.rpow_mul hx0.le, ← Real.rpow_mul hx0.le]
    refine le_trans (half_le_self (Real.rpow_nonneg hx0.le _)) ?_
    exact (Real.rpow_le_rpow_of_exponent_le hx1.le (by norm_num; nlinarith)).trans_eq
      (Real.rpow_one x)
  have hlogY : Real.log (length512 ε x) = (11 / 20 + ε) * Real.log x := by
    unfold length512; exact Real.log_rpow hx0 _
  have hY1 : 1 ≤ length512 ε x := by
    unfold length512; exact Real.one_le_rpow hx1.le (by linarith)
  have hch' := hch q hq1 hqQ
  have hE := h5 q hq1 hqQ
  generalize (fun (Y T : ℝ) (b : ℕ → ℂ) (v : ℝ) (q : ℕ) (E : Finset (DirichletCharacter ℂ q)) =>
  ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)) \ E,
    ∫ t in (-1 / T)..(1 / T),
      ‖polynomial512 (Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊)
        (fun m : ℕ => b m * χ (m : ZMod q) - delta χ * v / Real.log Y) t‖ ^ 2) (length512 ε x) ((q : ℝ) * order512 ε x) b v q (E q)
    = CE at hch' ⊢
  have hcJ : (((fun (Y : ℝ) => Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊) (length512 ε x)).card : ℝ) ≤ 2 * length512 ε x := by
    dsimp only; rw [Nat.card_Ioc]
    refine le_trans ?_ (Nat.floor_le (by linarith))
    exact_mod_cast Nat.sub_le _ _
  have hS20 : 0 ≤ ∑ m ∈ (fun (Y : ℝ) => Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊) (length512 ε x), ‖b m‖ ^ 2 :=
    Finset.sum_nonneg (fun m _ => sq_nonneg _)
  generalize ∑ m ∈ (fun (Y : ℝ) => Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊) (length512 ε x), ‖b m‖ ^ 2 = S2 at hS2 hS20 ⊢
  have hcJ0 : (0:ℝ) ≤ (((fun (Y : ℝ) => Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊) (length512 ε x)).card : ℝ) := Nat.cast_nonneg _
  generalize (((fun (Y : ℝ) => Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊) (length512 ε x)).card : ℝ) = cJ at hcJ hcJ0 ⊢
  have hlogY1 : 1 ≤ Real.log (length512 ε x) := by rw [hlogY]; nlinarith
  have hcn0 : 0 ≤ ‖(v : ℂ) / (Real.log (length512 ε x) : ℂ)‖ := norm_nonneg _
  have hcnv : ‖(v : ℂ) / (Real.log (length512 ε x) : ℂ)‖ ≤ |v| := by
    rw [norm_div, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
    exact div_le_self (abs_nonneg _) (le_trans hlogY1 (le_abs_self _))
  generalize ‖(v : ℂ) / (Real.log (length512 ε x) : ℂ)‖ = cn at hcn0 hcnv ⊢
  have hY0 : 0 ≤ length512 ε x := by linarith
  generalize length512 ε x = Y at *
  have hq0 : (0:ℝ) < q := by exact_mod_cast hq1
  have hφ1 : (1:ℝ) ≤ (q.totient : ℝ) := by
    exact_mod_cast Nat.totient_pos.mpr (by omega)
  have hφ0 : (0:ℝ) < (q.totient : ℝ) := by linarith
  have hqφ := s4_totient_ratio q hq1
  have hqx : (q:ℝ) ≤ x := le_trans (by exact_mod_cast hqQ) hθ
  have hl0 : 0 < Real.log x := by linarith
  have hl1 : 1 ≤ Real.log x := by linarith
  have hlg : 1 + Real.logb 2 q ≤ 3 * Real.log x := by
    have h2 : (1 / 2 : ℝ) < Real.log 2 := by have := Real.log_two_gt_d9; linarith
    have hlq : Real.log q ≤ Real.log x := Real.log_le_log hq0 hqx
    have : Real.logb 2 q ≤ 2 * Real.log x := by
      unfold Real.logb
      rw [div_le_iff₀ (by linarith)]
      nlinarith [mul_pos hl0 (sub_pos.mpr h2)]
    linarith
  generalize (1 + Real.logb 2 q) = lg at hqφ hlg
  generalize (q.totient : ℝ) = φ at *
  have hw0 : 0 ≤ Real.log x ^ (-L) := Real.rpow_nonneg hl0.le _
  have hP0 : 0 < Real.log x ^ (2 * D) := Real.rpow_pos_of_pos hl0 _
  have hP4 : Real.log x ^ (4 * D) = (Real.log x ^ (2 * D)) ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hl0.le]; congr 1; push_cast; ring
  have hwP : 1 ≤ Real.log x ^ (-L) * Real.log x ^ (2 * D) := by
    rw [← Real.rpow_add hl0]; exact Real.one_le_rpow hl1 (by linarith)
  have hlw : Real.log x ^ 2 ≤ Real.log x ^ (-L) * (Real.log x ^ (2 * D)) ^ 2 := by
    rw [← hP4, ← Real.rpow_add hl0]
    calc Real.log x ^ 2 = Real.log x ^ (2:ℝ) := (Real.rpow_two _).symm
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hl1 (by linarith)
  have he40 : 0 ≤ Real.log x ^ (-4 * A) := Real.rpow_nonneg hl0.le _
  have he4sq : (Real.log x ^ (-2 * A)) ^ 2 = Real.log x ^ (-4 * A) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hl0.le]; congr 1; push_cast; ring
  have hlc : 1 ≤ Real.log x ^ c := Real.one_le_rpow hl1 hc
  have hw2 : Real.log x ^ 2 * Real.log x ^ (-4 * A) * Real.log x ^ c ≤ Real.log x ^ (-L) := by
    calc Real.log x ^ 2 * Real.log x ^ (-4 * A) * Real.log x ^ c
        = Real.log x ^ ((2:ℝ) + -4 * A + c) := by
          rw [Real.rpow_add hl0, Real.rpow_add hl0, Real.rpow_two]
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hl1 (by linarith)
  have heA0 : 0 ≤ Real.log x ^ (-A) := Real.rpow_nonneg hl0.le _
  have hw3 : Real.log x * Real.log x ^ (-A) ≤ Real.log x ^ (-L) := by
    calc Real.log x * Real.log x ^ (-A) = Real.log x ^ ((1:ℝ) + -A) := by
          rw [Real.rpow_add hl0, Real.rpow_one]
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hl1 (by linarith)
  have hE2 : ((E q).card : ℝ) ^ 2 ≤ C5 ^ 2 * q * Real.log x ^ (-4 * A) := by
    have := pow_le_pow_left₀ (Nat.cast_nonneg _) hE 2
    rw [mul_pow, mul_pow, he4sq] at this
    have hs : ((q:ℝ) ^ (1 / 2 : ℝ)) ^ 2 = q := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hq0.le]; norm_num
    rw [hs] at this; exact this
  have T2 := s4_exceptional_real cn v φ q lg (Real.log x) Y (Real.log x ^ (-L)) cJ
    ((E q).card : ℝ) C5 (Real.log x ^ (-4 * A)) S S2 (Real.log x ^ c)
    hcn0 hcnv hφ0 hq0 hqφ hlg hcJ0 hcJ hY0 hE2 he40 hS hS2 hS20 hlc hw2
  have T3 := s4_complement_real φ q lg (Real.log x) Y (Real.log x ^ (-L)) CE Cch
    (Real.log x ^ (-A)) hφ0 hq0 hqφ hlg hY0 hch' heA0 hw3
  have hvYw : 0 ≤ v ^ 2 * Y * Real.log x ^ (-L) :=
    mul_nonneg (mul_nonneg (sq_nonneg _) hY0) hw0
  by_cases hsmall : q ≤ ⌊Real.log x ^ (2 * D)⌋₊
  · rw [ite_eq_left hsmall]
    have hqP : (q:ℝ) ≤ Real.log x ^ (2 * D) :=
      le_trans (by exact_mod_cast hsmall) (Nat.floor_le hP0.le)
    have T1 := s4_principal_small_real cn v φ q Y (Real.log x ^ (2 * D)) (Real.log x ^ (-L))
      hcn0 hcnv hφ1 hq0.le hqP hP0 hY0 hwP
    rw [hP4]; linarith
  · rw [ite_eq_right hsmall]
    have hPq : Real.log x ^ (2 * D) ≤ q := (Nat.lt_of_floor_lt (not_le.mp hsmall)).le
    have T1 := s4_principal_large_real cn v φ q lg (Real.log x) Y (Real.log x ^ (2 * D))
      (Real.log x ^ (-L)) cJ hcn0 hcnv hφ0 hqφ hlg hP0 hPq hcJ0 hcJ hw0 hlw
    linarith

/-- P0069 pages 9 and 10 displays 2.11 to 2.15: the statement of
S130CoprimeLocalEnergy.leaf_local_energy_from_characters_coprime with the definition
Theorem1CoprimeTwinS72.CoprimeSupport unfolded, from the window reduction, the totient ratio
and the coefficient energy of S2. CONDITIONAL on the leaves of this split.
PROVED fable-20261129 S4. -/
private theorem s4_local_energy_from_characters_coprime :
    ∀ B : ℝ, ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ →
      Theorem2With ε B (fun _ b _ v E =>
        (∃ C : ℝ, ∀ x : ℝ, C ≤ x →
          ∀ m ∈ Finset.Ioc ⌊length512 ε x⌋₊ ⌊2 * length512 ε x⌋₊,
            ∀ q : ℕ, 1 ≤ q → q ≤ order512 ε x → Nat.gcd m q ≠ 1 → b x m = 0) →
        (∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ x : ℝ, C ≤ x →
          ∀ q : ℕ, 1 ≤ q → q ≤ order512 ε x →
            (fun (Y T : ℝ) (b : ℕ → ℂ) (v : ℝ) (q : ℕ) (E : Finset (DirichletCharacter ℂ q)) =>
  ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)) \ E,
    ∫ t in (-1 / T)..(1 / T),
      ‖polynomial512 (Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊)
        (fun m : ℕ => b m * χ (m : ZMod q) - delta χ * v / Real.log Y) t‖ ^ 2) (length512 ε x) ((q : ℝ) * order512 ε x) (b x) v q
              (E A x q) ≤ C * length512 ε x * Real.log x ^ (-A)) →
        ∀ L : ℝ, 0 < L → ∃ D₀ : ℝ, ∀ D : ℝ, D₀ ≤ D →
          ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ ζ : ℝ,
            localMinorEnergy512 ε D x (b x) ζ ≤
              C * length512 ε x * Real.log x ^ (-L)) := by
  intro B
  obtain ⟨c1, C1, hmom⟩ := s4_short_variable_moment B
  refine ⟨1 / 100, by norm_num, fun ε hε he a b u v E h1 h2 h3 h4 h5 hcop hchar L hL => ?_⟩
  obtain ⟨C2, hC2⟩ := h2
  refine ⟨L / 2 + 2, fun D hD => ?_⟩
  have hA : 0 < L + 3 + |c1| := by have := abs_nonneg c1; linarith
  obtain ⟨C5, hC5⟩ := h5 _ hA
  obtain ⟨Cch, hCch⟩ := hchar _ hA
  obtain ⟨Ccop, hCcop⟩ := hcop
  obtain ⟨θ, hθ⟩ : ∃ θ : ℝ, θ = (11 / 20 + ε) * (2 * (1 / 16 - 1 / 10 ^ 5)) * (1 / 2) :=
    ⟨_, rfl⟩
  have hθ0 : 0 < θ := by
    rw [hθ]
    exact mul_pos (mul_pos (by linarith) (by norm_num)) (by norm_num)
  have ev1 : ∀ᶠ x : ℝ in Filter.atTop, 6 * Real.log x ^ (2 * D) ≤ x ^ θ := by
    have h := (isLittleO_log_rpow_rpow_atTop (2 * D) hθ0).bound (show (0:ℝ) < 1 / 6 by norm_num)
    filter_upwards [h, Filter.eventually_ge_atTop (1:ℝ)] with x hx hx2
    have hx0 : 0 < x := by linarith
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (Real.log_nonneg hx2) _),
      Real.norm_of_nonneg (Real.rpow_nonneg hx0.le _)] at hx
    linarith
  have ev2 : ∀ᶠ x : ℝ in Filter.atTop, C1 ≤ x ^ (11 / 20 + ε : ℝ) :=
    (tendsto_rpow_atTop (by linarith)).eventually_ge_atTop _
  obtain ⟨X0, hX0⟩ := Filter.eventually_atTop.mp (ev1.and ev2)
  refine ⟨max X0 (max (Real.exp 2) (max C5 (max Cch (max Ccop
    (2 * (36 * v ^ 2 + 36 * C5 ^ 2 * (2 * (C2 ^ 2 * |C1|) + 4 * v ^ 2) + 12 * |Cch|)))))),
    fun x hx ζ => ?_⟩
  have hx' := hx
  simp only [max_le_iff] at hx'
  obtain ⟨hxX0, hxe, hx5, hxch, hxcop, hxK⟩ := hx'
  obtain ⟨hev1, hev2⟩ := hX0 x hxX0
  have hx0 : 0 < x := lt_of_lt_of_le (Real.exp_pos 2) hxe
  have hx1 : 1 < x := by
    have := Real.add_one_lt_exp (show (2:ℝ) ≠ 0 by norm_num); linarith
  have hl : 2 ≤ Real.log x := by rw [Real.le_log_iff_exp_le hx0]; exact hxe
  have hlogY : Real.log (length512 ε x) = (11 / 20 + ε) * Real.log x := by
    unfold length512; exact Real.log_rpow hx0 _
  have hY1 : 1 ≤ length512 ε x := by
    unfold length512; exact Real.one_le_rpow hx1.le (by linarith)
  have hY0 : 0 ≤ length512 ε x := by linarith
  have hlogY1 : 1 ≤ Real.log (length512 ε x) := by rw [hlogY]; nlinarith
  have hlogYle : Real.log (length512 ε x) ≤ Real.log x := by rw [hlogY]; nlinarith
  have hS2 : ∑ m ∈ (fun (Y : ℝ) => Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊) (length512 ε x), ‖b x m‖ ^ 2 ≤
      C2 ^ 2 * |C1| * length512 ε x * Real.log x ^ |c1| := by
    have hm := hmom (length512 ε x) hev2
    have a1 : Real.log (length512 ε x) ^ c1 ≤ Real.log x ^ |c1| :=
      (Real.rpow_le_rpow_of_exponent_le hlogY1 (le_abs_self c1)).trans
        (Real.rpow_le_rpow (by linarith) hlogYle (abs_nonneg _))
    have a0 : 0 ≤ Real.log (length512 ε x) ^ c1 := Real.rpow_nonneg (by linarith) _
    have a2 : C1 * length512 ε x * Real.log (length512 ε x) ^ c1 ≤
        |C1| * length512 ε x * Real.log x ^ |c1| :=
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self C1) hY0) a0).trans
        (mul_le_mul_of_nonneg_left a1 (mul_nonneg (abs_nonneg _) hY0))
    calc ∑ m ∈ (fun (Y : ℝ) => Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊) (length512 ε x), ‖b x m‖ ^ 2
        ≤ ∑ m ∈ Finset.Ioc ⌊length512 ε x⌋₊ ⌊2 * length512 ε x⌋₊,
            C2 ^ 2 * ((m.divisors.card : ℕ) : ℝ) ^ (2 * B) := by
          refine Finset.sum_le_sum (fun m _ => ?_)
          have := pow_le_pow_left₀ (norm_nonneg _) (hC2 x m).2 2
          rw [mul_pow] at this
          have e : (((m.divisors.card : ℕ) : ℝ) ^ B) ^ 2 =
              ((m.divisors.card : ℕ) : ℝ) ^ (2 * B) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _)]
            congr 1; push_cast; ring
          rw [e] at this; exact this
      _ = C2 ^ 2 * ∑ m ∈ Finset.Ioc ⌊length512 ε x⌋₊ ⌊2 * length512 ε x⌋₊,
            ((m.divisors.card : ℕ) : ℝ) ^ (2 * B) := (Finset.mul_sum _ _ _).symm
      _ ≤ C2 ^ 2 * (C1 * length512 ε x * Real.log (length512 ε x) ^ c1) :=
          mul_le_mul_of_nonneg_left hm (sq_nonneg _)
      _ ≤ C2 ^ 2 * (|C1| * length512 ε x * Real.log x ^ |c1|) :=
          mul_le_mul_of_nonneg_left a2 (sq_nonneg _)
      _ = _ := by ring
  have harc := s4_arc_sum_fixed ε D L (L + 3 + |c1|) |c1| x v (C2 ^ 2 * |C1|) C5 Cch (b x)
    (E (L + 3 + |c1|) x) hε he hD hL (abs_nonneg _) (by linarith [abs_nonneg c1])
    (by linarith [abs_nonneg c1]) hx1 hl (mul_nonneg (sq_nonneg _) (abs_nonneg _)) hS2
    (fun q hq1 hqQ => (hC5 x hx5 q hq1 hqQ).1) (fun q hq1 hqQ => hCch x hxch q hq1 hqQ)
  have hQeq : order512 ε x = ⌊x ^ θ / 2⌋₊ := by
    unfold order512 length512
    rw [hθ, Real.rpow_mul hx0.le, Real.rpow_mul hx0.le]
  have hP1 : 1 ≤ Real.log x ^ (2 * D) := Real.one_le_rpow (by linarith) (by linarith)
  have hQD : ⌊Real.log x ^ (2 * D)⌋₊ + 1 < order512 ε x := by
    rw [hQeq, Nat.lt_iff_add_one_le]
    apply Nat.le_floor
    push_cast
    have := Nat.floor_le (le_trans zero_le_one hP1)
    linarith
  have hQ2 : 2 ≤ order512 ε x := by omega
  have hsupp : ∀ q : ℕ, 1 ≤ q → q ≤ order512 ε x →
      ∀ m ∈ (fun (Y : ℝ) => Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊) (length512 ε x), b x m ≠ 0 → Nat.Coprime m q := by
    intro q hq1 hqQ m hm hbm
    by_contra hc
    exact hbm (hCcop x hxcop m hm q hq1 hqQ hc)
  have hwin := s4_window_bound ε D x (b x) v (E (L + 3 + |c1|) x) ζ _ hx1 hQ2 hQD hsupp harc
  refine hwin.trans ?_
  have hYw : 0 ≤ length512 ε x * Real.log x ^ (-L) :=
    mul_nonneg hY0 (Real.rpow_nonneg (by linarith) _)
  have hKle := (le_max_right Ccop
      (2 * (36 * v ^ 2 + 36 * C5 ^ 2 * (2 * (C2 ^ 2 * |C1|) + 4 * v ^ 2) + 12 * |Cch|))).trans ((le_max_right Cch _).trans
    ((le_max_right C5 _).trans ((le_max_right (Real.exp 2) _).trans (le_max_right X0 _))))
  have := mul_le_mul_of_nonneg_right hKle hYw
  linarith


/- ===== Decomp561d.order_square_le_length561 ===== -/
/-- P0069 page 3 and page 9 before 2.12, the Farey order is short enough for
Gallagher windows. This is only the elementary square bound. -/
private theorem s561_order_square_le_length (ε x : ℝ) (hY : 1 ≤ length512 ε x) :
    (order512 ε x : ℝ) ^ 2 ≤ length512 ε x := by
  let H : ℝ := length512 ε x ^ (2 * (1 / 16 - 1 / 10 ^ 5) : ℝ)
  have hH0 : 0 ≤ H := Real.rpow_nonneg (by linarith) _
  have hHY : H ≤ length512 ε x :=
    Real.rpow_le_self_of_one_le hY (by norm_num)
  have hfloor : (order512 ε x : ℝ) ≤ Real.sqrt H / 2 := by
    unfold order512
    rw [← Real.sqrt_eq_rpow]
    exact Nat.floor_le (by positivity)
  have hs : Real.sqrt H ^ 2 = H := Real.sq_sqrt hH0
  have hn : (0 : ℝ) ≤ order512 ε x := Nat.cast_nonneg _
  nlinarith [Real.sqrt_nonneg H]

/- ===== Decomp561d.leaf_gallagher561 ===== -/
/-- LEAF. P0069 page 10 display 2.16, Gallagher Lemma 1.9 in reference 21.
Use window length T over 2 with frequency radius 1 over T. This is a
sufficient normalized Gallagher input, not the literal printed window of length T.
The short polynomial is supported in J. A positive T at most Y keeps every
nonzero fixed window inside the stated y integral. Sum the inequality over the
complementary characters. The constant is uniform in every displayed parameter. OPEN. -/
private theorem s561_leaf_gallagher :
    ∃ G : ℝ, 0 < G ∧ ∀ Y T : ℝ, 1 ≤ Y → 0 < T → T ≤ Y →
      ∀ (b : ℕ → ℂ) (v : ℝ) (q : ℕ) (E : Finset (DirichletCharacter ℂ q)),
        (fun (Y T : ℝ) (b : ℕ → ℂ) (v : ℝ) (q : ℕ) (E : Finset (DirichletCharacter ℂ q)) =>
  ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)) \ E,
    ∫ t in (-1 / T)..(1 / T),
      ‖polynomial512 (Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊)
        (fun m : ℕ => b m * χ (m : ZMod q) - delta χ * v / Real.log Y) t‖ ^ 2) Y T b v q E ≤ G / T ^ 2 * (fun (Y T : ℝ) (b : ℕ → ℂ) (v : ℝ) (q : ℕ) (E : Finset (DirichletCharacter ℂ q)) =>
  ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)) \ E,
    ∫ y in (Y / 2)..(3 * Y),
      ‖∑ m ∈ (Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊).filter
          (fun m : ℕ => y - T / 4 ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + T / 4),
        (fun m : ℕ => b m * χ (m : ZMod q) - delta χ * v / Real.log Y) m‖ ^ 2) Y T b v q E := by
  refine ⟨Real.pi ^ 2, sq_pos_of_pos Real.pi_pos, ?_⟩
  intro Y T hY hT hTY b v q E
  have hT0 : T ≠ 0 := ne_of_gt hT
  have hpoly (c : ℕ → ℂ) (t : ℝ) :
      (∑ m ∈ (fun (Y : ℝ) => Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊) Y, c m * LeanLab.PNTPort.LargeSieve.e ((m : ℝ) * t)) =
        polynomial512 ((fun (Y : ℝ) => Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊) Y) c t := by
    unfold polynomial512
    apply Finset.sum_congr rfl
    intro m hm
    congr 1
    rw [fourier_coe_apply]
    unfold LeanLab.PNTPort.LargeSieve.e
    congr 1
    push_cast
    ring
  have hwindow (c : ℕ → ℂ) (y : ℝ) :
      Gallagher605.frequencyWindow ((fun (Y : ℝ) => Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊) Y) c (fun m => (m : ℝ)) (T / 2) (y - T / 4) =
        ∑ m ∈ ((fun (Y : ℝ) => Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊) Y).filter
          (fun m : ℕ => y - T / 4 ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + T / 4), c m := by
    unfold Gallagher605.frequencyWindow
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro m hm
    rw [Set.indicator_apply]
    have he : (y - T / 4 ∈ Set.Icc ((m : ℝ) - T / 2) (m : ℝ)) ↔
        y - T / 4 ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + T / 4 := by
      simp only [Set.mem_Icc]
      constructor <;> rintro ⟨ha, hb⟩ <;> constructor <;> linarith
    simp only [he]
  have hwhole (c : ℕ → ℂ) :
      (∫ y : ℝ, ‖Gallagher605.frequencyWindow ((fun (Y : ℝ) => Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊) Y) c
        (fun m => (m : ℝ)) (T / 2) y‖ ^ 2) =
      ∫ y in (Y / 2)..(3 * Y),
        ‖∑ m ∈ ((fun (Y : ℝ) => Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊) Y).filter
          (fun m : ℕ => y - T / 4 ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + T / 4), c m‖ ^ 2 := by
    rw [← MeasureTheory.integral_sub_right_eq_self
      (fun y : ℝ => ‖Gallagher605.frequencyWindow ((fun (Y : ℝ) => Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊) Y) c
        (fun m => (m : ℝ)) (T / 2) y‖ ^ 2) (T / 4)]
    simp_rw [hwindow]
    rw [intervalIntegral.integral_of_le (by linarith : Y / 2 ≤ 3 * Y),
      ← MeasureTheory.integral_Icc_eq_integral_Ioc]
    symm
    apply MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero
    intro y hy
    have hz : ((fun (Y : ℝ) => Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊) Y).filter
        (fun m : ℕ => y - T / 4 ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + T / 4) = ∅ := by
      apply Finset.filter_eq_empty_iff.mpr
      intro m hm hw
      have hm' := Finset.mem_Ioc.mp hm
      have hmlo : Y < (m : ℝ) := by
        have hfloor := Nat.lt_floor_add_one Y
        have hcast : (⌊Y⌋₊ : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast hm'.1
        linarith
      have hmhi : (m : ℝ) ≤ 2 * Y :=
        (show (m : ℝ) ≤ (⌊2 * Y⌋₊ : ℝ) by exact_mod_cast hm'.2).trans
          (Nat.floor_le (by linarith))
      apply hy
      constructor <;> linarith [hw.1, hw.2]
    simp only [hz, Finset.sum_empty, norm_zero, zero_pow (by norm_num : 2 ≠ 0)]
  dsimp only
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro χ hχ
  have h := Gallagher605.gallagher_window_smoothing ((fun (Y : ℝ) => Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊) Y)
    ((fun (Y : ℝ) (b : ℕ → ℂ) (v : ℝ) {q : ℕ} (χ : DirichletCharacter ℂ q) (m : ℕ) => b m * χ (m : ZMod q) - delta χ * v / Real.log Y) Y b v χ) (fun m => (m : ℝ))
    (δ := T / 2) (T := 1 / T) (by positivity) (by positivity) (by
      field_simp
      linarith)
  simp_rw [hpoly] at h
  rw [hwhole] at h
  have hfactor : Real.pi ^ 2 / (4 * (T / 2) ^ 2) = Real.pi ^ 2 / T ^ 2 := by ring
  rw [hfactor] at h
  simpa only [neg_div] using h

/- ===== SPLIT_leaf_saffari_vaughan561 ===== -/
/-- The window integrand of the first leaf is interval integrable on every
interval. It is a finite sum of indicators of bounded intervals, so it is
measurable, and its modulus is bounded by the square of the sum of the
coefficient norms. -/
private lemma intervalIntegrable_window561 (Y T : ℝ) (b : ℕ → ℂ) (v : ℝ) {q : ℕ}
    (χ : DirichletCharacter ℂ q) (a c : ℝ) :
    IntervalIntegrable (fun y : ℝ =>
      ‖∑ m ∈ ((fun (Y : ℝ) => Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊) Y).filter
          (fun m : ℕ => y - T / 4 ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + T / 4),
        (fun (Y : ℝ) (b : ℕ → ℂ) (v : ℝ) {q : ℕ} (χ : DirichletCharacter ℂ q) (m : ℕ) => b m * χ (m : ZMod q) - delta χ * v / Real.log Y) Y b v χ m‖ ^ 2) volume a c := by
  rw [intervalIntegrable_iff]
  refine IntegrableOn.of_bound (C := (∑ m ∈ (fun (Y : ℝ) => Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊) Y, ‖(fun (Y : ℝ) (b : ℕ → ℂ) (v : ℝ) {q : ℕ} (χ : DirichletCharacter ℂ q) (m : ℕ) => b m * χ (m : ZMod q) - delta χ * v / Real.log Y) Y b v χ m‖) ^ 2) ?_ ?_ ?_
  · rw [Set.uIoc]
    exact measure_Ioc_lt_top
  · apply Measurable.aestronglyMeasurable
    have hrewrite : (fun y : ℝ =>
        ‖∑ m ∈ ((fun (Y : ℝ) => Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊) Y).filter
            (fun m : ℕ => y - T / 4 ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + T / 4),
          (fun (Y : ℝ) (b : ℕ → ℂ) (v : ℝ) {q : ℕ} (χ : DirichletCharacter ℂ q) (m : ℕ) => b m * χ (m : ZMod q) - delta χ * v / Real.log Y) Y b v χ m‖ ^ 2)
        = fun y : ℝ =>
          ‖∑ m ∈ (fun (Y : ℝ) => Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊) Y,
            (if y - T / 4 ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + T / 4
              then (fun (Y : ℝ) (b : ℕ → ℂ) (v : ℝ) {q : ℕ} (χ : DirichletCharacter ℂ q) (m : ℕ) => b m * χ (m : ZMod q) - delta χ * v / Real.log Y) Y b v χ m else 0)‖ ^ 2 := by
      funext y
      rw [Finset.sum_filter]
    rw [hrewrite]
    have hinner : Measurable (fun y : ℝ =>
        ∑ m ∈ (fun (Y : ℝ) => Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊) Y,
          (if y - T / 4 ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + T / 4
            then (fun (Y : ℝ) (b : ℕ → ℂ) (v : ℝ) {q : ℕ} (χ : DirichletCharacter ℂ q) (m : ℕ) => b m * χ (m : ZMod q) - delta χ * v / Real.log Y) Y b v χ m else 0)) := by
      refine Finset.measurable_sum _ (fun m _ => ?_)
      have hset : MeasurableSet {y : ℝ | y - T / 4 ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + T / 4} := by
        have h1 : MeasurableSet {y : ℝ | y - T / 4 ≤ (m : ℝ)} :=
          measurableSet_le (by fun_prop) measurable_const
        have h2 : MeasurableSet {y : ℝ | (m : ℝ) ≤ y + T / 4} :=
          measurableSet_le measurable_const (by fun_prop)
        exact h1.inter h2
      exact Measurable.ite hset measurable_const measurable_const
    exact (Measurable.norm hinner).pow_const 2
  · filter_upwards with y
    have hnn : (0 : ℝ) ≤ ‖∑ m ∈ ((fun (Y : ℝ) => Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊) Y).filter
        (fun m : ℕ => y - T / 4 ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + T / 4),
      (fun (Y : ℝ) (b : ℕ → ℂ) (v : ℝ) {q : ℕ} (χ : DirichletCharacter ℂ q) (m : ℕ) => b m * χ (m : ZMod q) - delta χ * v / Real.log Y) Y b v χ m‖ ^ 2 := by positivity
    rw [Real.norm_of_nonneg hnn]
    set B : ℝ := ∑ m ∈ (fun (Y : ℝ) => Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊) Y, ‖(fun (Y : ℝ) (b : ℕ → ℂ) (v : ℝ) {q : ℕ} (χ : DirichletCharacter ℂ q) (m : ℕ) => b m * χ (m : ZMod q) - delta χ * v / Real.log Y) Y b v χ m‖ with hB
    have hle : ‖∑ m ∈ ((fun (Y : ℝ) => Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊) Y).filter
        (fun m : ℕ => y - T / 4 ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + T / 4),
      (fun (Y : ℝ) (b : ℕ → ℂ) (v : ℝ) {q : ℕ} (χ : DirichletCharacter ℂ q) (m : ℕ) => b m * χ (m : ZMod q) - delta χ * v / Real.log Y) Y b v χ m‖ ≤ B :=
      (norm_sum_le _ _).trans (Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.filter_subset _ _) (fun x _ _ => norm_nonneg _))
    have hBnn : 0 ≤ B := Finset.sum_nonneg (fun _ _ => norm_nonneg _)
    have h1 : 0 ≤ B - ‖∑ m ∈ ((fun (Y : ℝ) => Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊) Y).filter
        (fun m : ℕ => y - T / 4 ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + T / 4),
      (fun (Y : ℝ) (b : ℕ → ℂ) (v : ℝ) {q : ℕ} (χ : DirichletCharacter ℂ q) (m : ℕ) => b m * χ (m : ZMod q) - delta χ * v / Real.log Y) Y b v χ m‖ := by linarith
    have h2 : 0 ≤ B + ‖∑ m ∈ ((fun (Y : ℝ) => Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊) Y).filter
        (fun m : ℕ => y - T / 4 ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + T / 4),
      (fun (Y : ℝ) (b : ℕ → ℂ) (v : ℝ) {q : ℕ} (χ : DirichletCharacter ℂ q) (m : ℕ) => b m * χ (m : ZMod q) - delta χ * v / Real.log Y) Y b v χ m‖ := add_nonneg hBnn (norm_nonneg _)
    nlinarith [mul_nonneg h1 h2]

/-- The covering count of the last leaf, the step its docstring leaves implicit.
With the step z0 = T over 6Y, which the printed range from T over 6Y to 6T over Y
contains, the geometric chain from any centre y of the translated interval reaches
the whole additive window of length T over 2 in twelve pieces, uniformly in y. -/
private lemma window_chain_reach561 {Y T y : ℝ} (hY : 1 ≤ Y) (hT : 0 < T) (hTY : T ≤ Y)
    (hy : Y / 2 ≤ y) :
    y + T / 2 ≤ y * (1 + T / (6 * Y)) ^ 12 := by
  have hYpos : (0 : ℝ) < Y := by linarith
  have hypos : (0 : ℝ) < y := by linarith
  have hbern : 1 + 12 * (T / (6 * Y)) ≤ (1 + T / (6 * Y)) ^ 12 := by
    have hz : (0 : ℝ) ≤ T / (6 * Y) := by positivity
    have h := one_add_mul_le_pow (a := T / (6 * Y)) (n := 12) (by linarith)
    simpa using h
  have htwelve : 12 * (T / (6 * Y)) = 2 * T / Y := by
    field_simp
    ring
  have hquot : T / 2 / y ≤ 2 * T / Y := by
    rw [div_le_div_iff₀ hypos hYpos]
    nlinarith [hT, hy]
  calc y + T / 2 = y * (1 + T / 2 / y) := by
        field_simp
    _ ≤ y * (1 + 2 * T / Y) := by
        apply mul_le_mul_of_nonneg_left _ (le_of_lt hypos)
        linarith
    _ = y * (1 + 12 * (T / (6 * Y))) := by rw [htwelve]
    _ ≤ y * (1 + T / (6 * Y)) ^ 12 :=
        mul_le_mul_of_nonneg_left hbern (le_of_lt hypos)

/-- The one piece of the tiling of the last leaf whose ratio is not z0. If a chain
point w sits at or above the bottom y of the additive window and the window still
reaches one step z0 beyond w, then the merged piece from w up to y plus T over 2 has
its ratio inside the printed range, so the hypothesis of the last leaf covers it. -/
private lemma window_top_piece561 {Y T y w : ℝ} (hY : 1 ≤ Y) (hT : 0 < T) (hTY : T ≤ Y)
    (hy : Y / 2 ≤ y) (hyw : y ≤ w) (hlo : w + w * (T / (6 * Y)) ≤ y + T / 2) :
    T / (6 * Y) ≤ (y + T / 2 - w) / w ∧ (y + T / 2 - w) / w ≤ 6 * T / Y := by
  have hYpos : (0 : ℝ) < Y := by linarith
  have hwpos : (0 : ℝ) < w := by linarith
  constructor
  · rw [le_div_iff₀ hwpos, mul_comm (T / (6 * Y)) w]
    linarith
  · rw [div_le_iff₀ hwpos, div_mul_eq_mul_div, le_div_iff₀ (by positivity : (0 : ℝ) < Y)]
    have h1 : (0 : ℝ) ≤ w - y := by linarith
    have h2 : (0 : ℝ) ≤ 6 * w - Y / 2 := by linarith
    nlinarith [mul_nonneg h1 (le_of_lt hYpos), mul_nonneg h2 (le_of_lt hT)]

/-- LEAF. First step of the comparison: the lower part of the y range carries no
fixed window at all. The short polynomial is supported above Y while the upper
end y plus T over 4 stays below Y once y is at most Y minus T over 4, so the
filtered sum vanishes there and only the truncated y interval remains. -/
private theorem leaf_fixed_window_empty_below561 :
    ∀ Y T : ℝ, 1 ≤ Y → 0 < T → T ≤ Y →
      ∀ (b : ℕ → ℂ) (v : ℝ) (q : ℕ) (E : Finset (DirichletCharacter ℂ q)),
        (fun (Y T : ℝ) (b : ℕ → ℂ) (v : ℝ) (q : ℕ) (E : Finset (DirichletCharacter ℂ q)) =>
  ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)) \ E,
    ∫ y in (Y / 2)..(3 * Y),
      ‖∑ m ∈ (Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊).filter
          (fun m : ℕ => y - T / 4 ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + T / 4),
        (fun m : ℕ => b m * χ (m : ZMod q) - delta χ * v / Real.log Y) m‖ ^ 2) Y T b v q E =
          ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)) \ E,
            ∫ y in (Y - T / 4)..(3 * Y),
              ‖∑ m ∈ ((fun (Y : ℝ) => Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊) Y).filter (fun m : ℕ => y - T / 4 ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + T / 4),
                (fun (Y : ℝ) (b : ℕ → ℂ) (v : ℝ) {q : ℕ} (χ : DirichletCharacter ℂ q) (m : ℕ) => b m * χ (m : ZMod q) - delta χ * v / Real.log Y) Y b v χ m‖ ^ 2 := by
  intro Y T hY hT hTY b v q E
  have h1 : Y / 2 ≤ Y - T / 4 := by linarith
  have h2 : Y - T / 4 ≤ 3 * Y := by linarith
  dsimp only
  refine Finset.sum_congr rfl (fun χ _ => ?_)
  set F : ℝ → ℝ := fun y =>
    ‖∑ m ∈ ((fun (Y : ℝ) => Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊) Y).filter
        (fun m : ℕ => y - T / 4 ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + T / 4),
      (fun (Y : ℝ) (b : ℕ → ℂ) (v : ℝ) {q : ℕ} (χ : DirichletCharacter ℂ q) (m : ℕ) => b m * χ (m : ZMod q) - delta χ * v / Real.log Y) Y b v χ m‖ ^ 2 with hF
  have hzero : ∀ y ∈ Set.uIoc (Y / 2) (Y - T / 4), F y = 0 := by
    intro y hy
    simp only [hF]
    rw [Set.uIoc_of_le h1] at hy
    have hyY : y ≤ Y - T / 4 := hy.2
    have hsum : (∑ m ∈ ((fun (Y : ℝ) => Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊) Y).filter
        (fun m : ℕ => y - T / 4 ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + T / 4),
        (fun (Y : ℝ) (b : ℕ → ℂ) (v : ℝ) {q : ℕ} (χ : DirichletCharacter ℂ q) (m : ℕ) => b m * χ (m : ZMod q) - delta χ * v / Real.log Y) Y b v χ m) = 0 := by
      refine Finset.sum_eq_zero (fun m hm => ?_)
      exfalso
      obtain ⟨hms, hp1, hp2⟩ := Finset.mem_filter.mp hm
      have hfloor : (⌊Y⌋₊ : ℝ) < (m : ℝ) := by
        exact_mod_cast (Finset.mem_Ioc.mp hms).1
      have hsucc : (⌊Y⌋₊ : ℝ) + 1 ≤ (m : ℝ) := by
        have hs : ⌊Y⌋₊ + 1 ≤ m := Nat.succ_le_of_lt (Finset.mem_Ioc.mp hms).1
        exact_mod_cast hs
      have hlty : Y < (⌊Y⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one Y
      have hmY : Y < (m : ℝ) := by linarith
      linarith
    rw [hsum]
    simp
  have hFint : ∀ a c : ℝ, IntervalIntegrable F volume a c := by
    intro a c
    rw [hF]
    exact intervalIntegrable_window561 Y T b v χ a c
  have hz : (∫ y in (Y / 2)..(Y - T / 4), F y) = 0 := by
    apply intervalIntegral.integral_zero_ae
    filter_upwards with y hy
    exact hzero y hy
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hFint (Y / 2) (Y - T / 4)) (hFint (Y - T / 4) (3 * Y)), hz, zero_add]

/-- LEAF. Second step: the two sided fixed window of half width T over 4 is the
one sided window of length T over 2 read at the translated centre. Shifting the
y variable by T over 4 turns y minus T over 4 into y and y plus T over 4 into
y plus T over 2, so the truncated fixed window integral is the one sided window
integral over the translated interval. -/
private theorem leaf_window_translation561 :
    ∀ Y T : ℝ, 1 ≤ Y → 0 < T → T ≤ Y →
      ∀ (b : ℕ → ℂ) (v : ℝ) (q : ℕ) (E : Finset (DirichletCharacter ℂ q)),
        (∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)) \ E,
            ∫ y in (Y - T / 4)..(3 * Y),
              ‖∑ m ∈ ((fun (Y : ℝ) => Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊) Y).filter (fun m : ℕ => y - T / 4 ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + T / 4),
                (fun (Y : ℝ) (b : ℕ → ℂ) (v : ℝ) {q : ℕ} (χ : DirichletCharacter ℂ q) (m : ℕ) => b m * χ (m : ZMod q) - delta χ * v / Real.log Y) Y b v χ m‖ ^ 2) =
          ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)) \ E,
            ∫ y in (Y - T / 2)..(3 * Y - T / 4),
              ‖∑ m ∈ ((fun (Y : ℝ) => Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊) Y).filter (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + T / 2),
                (fun (Y : ℝ) (b : ℕ → ℂ) (v : ℝ) {q : ℕ} (χ : DirichletCharacter ℂ q) (m : ℕ) => b m * χ (m : ZMod q) - delta χ * v / Real.log Y) Y b v χ m‖ ^ 2 := by
  intro Y T hY hT hTY b v q E
  refine Finset.sum_congr rfl (fun χ _ => ?_)
  set f : ℝ → ℝ := fun u =>
    ‖∑ m ∈ ((fun (Y : ℝ) => Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊) Y).filter
        (fun m : ℕ => u - T / 4 ≤ (m : ℝ) ∧ (m : ℝ) ≤ u + T / 4),
      (fun (Y : ℝ) (b : ℕ → ℂ) (v : ℝ) {q : ℕ} (χ : DirichletCharacter ℂ q) (m : ℕ) => b m * χ (m : ZMod q) - delta χ * v / Real.log Y) Y b v χ m‖ ^ 2 with hf
  have hfil : ∀ x : ℝ,
      ((fun (Y : ℝ) => Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊) Y).filter
          (fun m : ℕ => (x + T / 4) - T / 4 ≤ (m : ℝ) ∧ (m : ℝ) ≤ (x + T / 4) + T / 4)
        = ((fun (Y : ℝ) => Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊) Y).filter (fun m : ℕ => x ≤ (m : ℝ) ∧ (m : ℝ) ≤ x + T / 2) := by
    intro x
    congr 1
    funext m
    simp only [add_sub_cancel_right]
    have hshift : x + T / 4 + T / 4 = x + T / 2 := by ring
    rw [hshift]
  have hpt : ∀ x : ℝ,
      (‖∑ m ∈ ((fun (Y : ℝ) => Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊) Y).filter (fun m : ℕ => x ≤ (m : ℝ) ∧ (m : ℝ) ≤ x + T / 2),
        (fun (Y : ℝ) (b : ℕ → ℂ) (v : ℝ) {q : ℕ} (χ : DirichletCharacter ℂ q) (m : ℕ) => b m * χ (m : ZMod q) - delta χ * v / Real.log Y) Y b v χ m‖ ^ 2) = f (x + T / 4) := by
    intro x
    simp only [hf]
    rw [hfil x]
  have hconv : (∫ x in (Y - T / 2)..(3 * Y - T / 4),
      ‖∑ m ∈ ((fun (Y : ℝ) => Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊) Y).filter (fun m : ℕ => x ≤ (m : ℝ) ∧ (m : ℝ) ≤ x + T / 2),
        (fun (Y : ℝ) (b : ℕ → ℂ) (v : ℝ) {q : ℕ} (χ : DirichletCharacter ℂ q) (m : ℕ) => b m * χ (m : ZMod q) - delta χ * v / Real.log Y) Y b v χ m‖ ^ 2) =
      ∫ x in (Y - T / 2)..(3 * Y - T / 4), f (x + T / 4) := by
    apply intervalIntegral.integral_congr
    intro x _
    exact hpt x
  rw [hconv, intervalIntegral.integral_comp_add_right (f := f) (d := T / 4),
    show Y - T / 2 + T / 4 = Y - T / 4 by ring,
    show 3 * Y - T / 4 + T / 4 = 3 * Y by ring]

/-- LEAF. Third step: the one sided window of length T over 2 is the
multiplicative window of the printed shape with the parameter T over 2 y. On the
translated interval every centre y is positive, so y times T over 2 y is T over
2 and the two filtered sums agree term by term. -/
private theorem leaf_window_parameter_scale561 :
    ∀ Y T : ℝ, 1 ≤ Y → 0 < T → T ≤ Y →
      ∀ (b : ℕ → ℂ) (v : ℝ) (q : ℕ) (E : Finset (DirichletCharacter ℂ q)),
        (∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)) \ E,
            ∫ y in (Y - T / 2)..(3 * Y - T / 4),
              ‖∑ m ∈ ((fun (Y : ℝ) => Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊) Y).filter (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + T / 2),
                (fun (Y : ℝ) (b : ℕ → ℂ) (v : ℝ) {q : ℕ} (χ : DirichletCharacter ℂ q) (m : ℕ) => b m * χ (m : ZMod q) - delta χ * v / Real.log Y) Y b v χ m‖ ^ 2) ≤
          ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)) \ E,
            ∫ y in (Y - T / 2)..(3 * Y - T / 4),
              ‖∑ m ∈ ((fun (Y : ℝ) => Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊) Y).filter
                  (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + y * (T / (2 * y))),
                (fun (Y : ℝ) (b : ℕ → ℂ) (v : ℝ) {q : ℕ} (χ : DirichletCharacter ℂ q) (m : ℕ) => b m * χ (m : ZMod q) - delta χ * v / Real.log Y) Y b v χ m‖ ^ 2 := by
  intro Y T hY hT hTY b v q E
  refine Finset.sum_le_sum (fun χ _ => ?_)
  apply le_of_eq
  apply intervalIntegral.integral_congr
  intro y hy
  have hab : Y - T / 2 ≤ 3 * Y - T / 4 := by linarith
  rw [Set.uIcc_of_le hab] at hy
  have hypos : 0 < y := by linarith [hy.1]
  have hz : y * (T / (2 * y)) = T / 2 := by
    have hy0 : y ≠ 0 := ne_of_gt hypos
    field_simp
  simp only [hz]

/-
Bricks for the Saffari-Vaughan transfer leaf `leaf_multiplicative_windows_bound_diagonal561`.

Strategy: the exact identity  f(y + T/2) - f(y) = A(y, z) - A(y + T/2, z'),  z' = (z y - T/2)/(y + T/2),
with `A(u, w) = sum_{u <= m <= u(1+w)} c_m`, holds for every `z`; averaging it over `z in [D, 2D]`
with `D = 3T/(2Y)` and substituting `w = z'` turns the second term into an integral over the fixed
printed range `[T/(6Y), 6T/Y]`, at the cost of the Jacobian `(y + T/2)/y <= 2`.  Range conditions are
`zp_lower561` / `zp_upper561`; the resulting constant is `2 + 4 * (35/9) = 158/9 <= 18`.
Everything up to the final assembly (`saffari_core561`) is proved below.
-/
/-- The shifted parameter `z' = (z y - T/2) / (y + T/2)` is at least `T/(6Y)`. -/
private lemma zp_lower561 {Y T y z : ℝ} (hT : 0 < T) (hTY : T ≤ Y)
    (hy : Y / 2 ≤ y) (hz : 3 * T / (2 * Y) ≤ z) :
    T / (6 * Y) ≤ (z * y - T / 2) / (y + T / 2) := by
  have hYpos : (0 : ℝ) < Y := by linarith
  have hden : (0 : ℝ) < y + T / 2 := by linarith
  have hA : 9 * T * y ≤ 6 * Y * (z * y) := by
    have h1 : (3 * T / (2 * Y)) * y ≤ z * y :=
      mul_le_mul_of_nonneg_right hz (by linarith)
    have h2 : 6 * Y * ((3 * T / (2 * Y)) * y) = 9 * T * y := by
      field_simp
      ring
    nlinarith [h1, h2]
  have hC : 4 * T * Y ≤ 8 * T * y := by nlinarith
  have hD : T ^ 2 / 2 ≤ T * Y := by nlinarith
  rw [div_le_div_iff₀ (by positivity : (0 : ℝ) < 6 * Y) hden]
  nlinarith [hA, hC, hD]

/-- The shifted parameter is at most `6T/Y`. -/
private lemma zp_upper561 {Y T y z : ℝ} (hT : 0 < T) (hY : 1 ≤ Y)
    (hy : 0 < y) (hz : z ≤ 3 * T / Y) :
    (z * y - T / 2) / (y + T / 2) ≤ 6 * T / Y := by
  have hYpos : (0 : ℝ) < Y := by linarith
  have hden : (0 : ℝ) < y + T / 2 := by linarith
  have h1 : z * y ≤ (3 * T / Y) * y := mul_le_mul_of_nonneg_right hz (by linarith)
  have h1' : z * y * Y ≤ 3 * T * y := by
    have h := mul_le_mul_of_nonneg_right h1 (le_of_lt hYpos)
    have e : 3 * T / Y * y * Y = 3 * T * y := by field_simp
    linarith [h, e]
  rw [div_le_div_iff₀ hden hYpos]
  nlinarith [h1', hT, hYpos, hden]

section StageB

/-- `D = 3T/(2Y)` is positive. -/
private lemma hD_pos561 {Y T : ℝ} (hT : 0 < T) (hY : 1 ≤ Y) : 0 < 3 * T / (2 * Y) := by
  have : (0:ℝ) < Y := by linarith
  positivity

/-- `D` is above the bottom of the printed range. -/
private lemma hD_low561 {Y T : ℝ} (hT : 0 < T) (hY : 1 ≤ Y) :
    T / (6 * Y) ≤ 3 * T / (2 * Y) := by
  have hYpos : (0:ℝ) < Y := by linarith
  rw [div_le_div_iff₀ (by positivity : (0:ℝ) < 6 * Y) (by positivity : (0:ℝ) < 2 * Y)]
  nlinarith

/-- Twice `D` is below the top of the printed range. -/
private lemma hD_high561 {Y T : ℝ} (hT : 0 < T) (hY : 1 ≤ Y) :
    2 * (3 * T / (2 * Y)) ≤ 6 * T / Y := by
  have hYpos : (0:ℝ) < Y := by linarith
  have e : 2 * (3 * T / (2 * Y)) = 3 * T / Y := by field_simp
  rw [e, div_le_div_iff₀ hYpos hYpos]
  nlinarith

/-- The shift is available: `T/2 ≤ y * z` for `y ≥ Y/2` and `z ≥ D`. -/
private lemma hshift561 {Y T y z : ℝ} (hT : 0 < T) (hTY : T ≤ Y)
    (hy : Y / 2 ≤ y) (hz : 3 * T / (2 * Y) ≤ z) :
    T / 2 ≤ y * z := by
  have hYpos : (0:ℝ) < Y := by linarith
  have h1 : Y / 2 * (3 * T / (2 * Y)) ≤ y * z :=
    mul_le_mul hy hz (by positivity) (by linarith)
  have e : Y / 2 * (3 * T / (2 * Y)) = 3 * T / 4 := by field_simp; ring
  rw [e] at h1
  linarith

/-- The defining identity of the shifted parameter. -/
private lemma hzp_def561 {Y T y z : ℝ} (hy : 0 < y) (hT : 0 < T) :
    (y + T / 2) * (1 + (z * y - T / 2) / (y + T / 2)) = y * (1 + z) := by
  have hden : (0:ℝ) < y + T / 2 := by linarith
  field_simp
  ring

end StageB

section StageC

/-- The multiplicative window integrand is interval integrable on every interval. -/
private lemma intervalIntegrable_gen561 (Y z a c : ℝ) (g : ℕ → ℂ) :
    IntervalIntegrable (fun y : ℝ =>
      ‖∑ m ∈ ((fun (Y : ℝ) => Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊) Y).filter (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y * (1 + z)), g m‖ ^ 2)
      volume a c := by
  rw [intervalIntegrable_iff]
  refine IntegrableOn.of_bound (C := (∑ m ∈ (fun (Y : ℝ) => Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊) Y, ‖g m‖) ^ 2) ?_ ?_ ?_
  · rw [Set.uIoc]
    exact measure_Ioc_lt_top
  · apply Measurable.aestronglyMeasurable
    have hrewrite : (fun y : ℝ =>
        ‖∑ m ∈ ((fun (Y : ℝ) => Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊) Y).filter (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y * (1 + z)), g m‖ ^ 2)
        = fun y : ℝ =>
          ‖∑ m ∈ (fun (Y : ℝ) => Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊) Y, (if y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y * (1 + z) then g m else 0)‖ ^ 2 := by
      funext y
      rw [Finset.sum_filter]
    rw [hrewrite]
    have hinner : Measurable (fun y : ℝ =>
        ∑ m ∈ (fun (Y : ℝ) => Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊) Y,
          (if y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y * (1 + z) then g m else 0)) := by
      refine Finset.measurable_sum _ (fun m _ => ?_)
      have hset : MeasurableSet {y : ℝ | y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y * (1 + z)} := by
        have h1 : MeasurableSet {y : ℝ | y ≤ (m : ℝ)} :=
          measurableSet_le measurable_id measurable_const
        have h2 : MeasurableSet {y : ℝ | (m : ℝ) ≤ y * (1 + z)} :=
          measurableSet_le measurable_const (by fun_prop)
        exact h1.inter h2
      exact Measurable.ite hset measurable_const measurable_const
    exact (Measurable.norm hinner).pow_const 2
  · filter_upwards with y
    have hnn : (0 : ℝ) ≤ ‖∑ m ∈ ((fun (Y : ℝ) => Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊) Y).filter
        (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y * (1 + z)), g m‖ ^ 2 := by positivity
    rw [Real.norm_of_nonneg hnn]
    set B : ℝ := ∑ m ∈ (fun (Y : ℝ) => Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊) Y, ‖g m‖ with hB
    have hle : ‖∑ m ∈ ((fun (Y : ℝ) => Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊) Y).filter
        (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y * (1 + z)), g m‖ ≤ B :=
      (norm_sum_le _ _).trans (Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.filter_subset _ _) (fun x _ _ => norm_nonneg _))
    have hBnn : 0 ≤ B := Finset.sum_nonneg (fun _ _ => norm_nonneg _)
    have h1 : 0 ≤ B - ‖∑ m ∈ ((fun (Y : ℝ) => Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊) Y).filter
        (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y * (1 + z)), g m‖ := by linarith
    have h2 : 0 ≤ B + ‖∑ m ∈ ((fun (Y : ℝ) => Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊) Y).filter
        (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y * (1 + z)), g m‖ :=
      add_nonneg hBnn (norm_nonneg _)
    nlinarith [mul_nonneg h1 h2]

end StageC

section StageD

/-- Splitting a fixed window at `y + T/2`: away from the integer points where `y + T/2`
is an integer, the fixed window is the difference of the multiplicative window at `z`
and the multiplicative window at `z` read from `y + T/2`. -/
private lemma window_split561 {Y T y z : ℝ} (hT : 0 < T) (hy : 0 < y)
    (hint : ∀ n : ℤ, y + T / 2 ≠ (n : ℝ)) (hshift : T / 2 ≤ y * z) (g : ℕ → ℂ) :
    (∑ m ∈ ((fun (Y : ℝ) => Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊) Y).filter (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + T / 2), g m) =
      (∑ m ∈ ((fun (Y : ℝ) => Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊) Y).filter (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y * (1 + z)), g m) -
      (∑ m ∈ ((fun (Y : ℝ) => Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊) Y).filter
        (fun m : ℕ => y + T / 2 ≤ (m : ℝ) ∧ (m : ℝ) ≤ y * (1 + z)), g m) := by
  have htop : y + T / 2 ≤ y * (1 + z) := by nlinarith
  have hP2sub : ((fun (Y : ℝ) => Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊) Y).filter
        (fun m : ℕ => y + T / 2 ≤ (m : ℝ) ∧ (m : ℝ) ≤ y * (1 + z)) ⊆
      ((fun (Y : ℝ) => Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊) Y).filter (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y * (1 + z)) := by
    intro m hm
    rw [Finset.mem_filter] at hm ⊢
    exact ⟨hm.1, by linarith [hm.2.1], hm.2.2⟩
  have hEq : ((fun (Y : ℝ) => Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊) Y).filter (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y * (1 + z)) \
        ((fun (Y : ℝ) => Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊) Y).filter (fun m : ℕ => y + T / 2 ≤ (m : ℝ) ∧ (m : ℝ) ≤ y * (1 + z)) =
      ((fun (Y : ℝ) => Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊) Y).filter (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + T / 2) := by
    ext m
    rw [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_filter, Finset.mem_filter]
    constructor
    · rintro ⟨⟨hmS, h1, h2⟩, hnot⟩
      refine ⟨hmS, h1, ?_⟩
      by_contra hcon
      rw [not_le] at hcon
      exact hnot ⟨hmS, le_of_lt hcon, h2⟩
    · rintro ⟨hmS, h1, h3⟩
      refine ⟨⟨hmS, h1, by linarith⟩, ?_⟩
      rintro ⟨h4, _⟩
      exact hint m (by rw [Int.cast_natCast]; linarith)
  have hsdiff := Finset.sum_sdiff hP2sub (f := g)
  rw [hEq] at hsdiff
  rw [← hsdiff]
  ring

/-- The two term bound. -/
private lemma window_two_term561 {Y T y z : ℝ} (hT : 0 < T) (hy : 0 < y)
    (hint : ∀ n : ℤ, y + T / 2 ≠ (n : ℝ)) (hshift : T / 2 ≤ y * z) (g : ℕ → ℂ) :
    ‖∑ m ∈ ((fun (Y : ℝ) => Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊) Y).filter (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + T / 2), g m‖ ^ 2 ≤
      2 * ‖∑ m ∈ ((fun (Y : ℝ) => Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊) Y).filter
            (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y * (1 + z)), g m‖ ^ 2 +
      2 * ‖∑ m ∈ ((fun (Y : ℝ) => Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊) Y).filter
            (fun m : ℕ => y + T / 2 ≤ (m : ℝ) ∧ (m : ℝ) ≤ y * (1 + z)), g m‖ ^ 2 := by
  set A1 : ℂ := ∑ m ∈ ((fun (Y : ℝ) => Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊) Y).filter
    (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y * (1 + z)), g m with hA1
  set A2 : ℂ := ∑ m ∈ ((fun (Y : ℝ) => Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊) Y).filter
    (fun m : ℕ => y + T / 2 ≤ (m : ℝ) ∧ (m : ℝ) ≤ y * (1 + z)), g m with hA2
  have hsplit : (∑ m ∈ ((fun (Y : ℝ) => Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊) Y).filter
      (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + T / 2), g m) = A1 - A2 :=
    window_split561 hT hy hint hshift g
  rw [hsplit]
  have h1 : ‖A1 - A2‖ ≤ ‖A1‖ + ‖A2‖ := norm_sub_le _ _
  have h2 : (‖A1‖ + ‖A2‖) ^ 2 ≤ 2 * ‖A1‖ ^ 2 + 2 * ‖A2‖ ^ 2 := by
    nlinarith [sq_nonneg (‖A1‖ - ‖A2‖), norm_nonneg A1, norm_nonneg A2]
  calc ‖A1 - A2‖ ^ 2 ≤ (‖A1‖ + ‖A2‖) ^ 2 := by
        apply pow_le_pow_left₀ (norm_nonneg _) h1
    _ ≤ 2 * ‖A1‖ ^ 2 + 2 * ‖A2‖ ^ 2 := h2

end StageD

section StageE

/-- The two dimensional multiplicative window integrand is integrable on every bounded
rectangle.  `sh` shifts the centre, which lets the same statement serve the window read
from `y` and the window read from `y + T/2`. -/
private lemma integrableOn_gen2d561 (Y sh : ℝ) (g : ℕ → ℂ) (a b c d : ℝ) :
    IntegrableOn (fun p : ℝ × ℝ =>
        ‖∑ m ∈ ((fun (Y : ℝ) => Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊) Y).filter
          (fun m : ℕ => p.1 + sh ≤ (m : ℝ) ∧ (m : ℝ) ≤ (p.1 + sh) * (1 + p.2)), g m‖ ^ 2)
      (Set.uIoc a b ×ˢ Set.uIoc c d) (volume.prod volume) := by
  refine IntegrableOn.of_bound (C := (∑ m ∈ (fun (Y : ℝ) => Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊) Y, ‖g m‖) ^ 2) ?_ ?_ ?_
  · rcases le_total a b with hab | hab
    · rw [Set.uIoc_of_le hab, Measure.prod_prod]
      exact ENNReal.mul_lt_top measure_Ioc_lt_top measure_Ioc_lt_top
    · rw [Set.uIoc_of_ge hab, Measure.prod_prod]
      exact ENNReal.mul_lt_top measure_Ioc_lt_top measure_Ioc_lt_top
  · apply Measurable.aestronglyMeasurable
    have hrewrite : (fun p : ℝ × ℝ =>
        ‖∑ m ∈ ((fun (Y : ℝ) => Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊) Y).filter
          (fun m : ℕ => p.1 + sh ≤ (m : ℝ) ∧ (m : ℝ) ≤ (p.1 + sh) * (1 + p.2)), g m‖ ^ 2)
        = fun p : ℝ × ℝ =>
          ‖∑ m ∈ (fun (Y : ℝ) => Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊) Y,
            (if p.1 + sh ≤ (m : ℝ) ∧ (m : ℝ) ≤ (p.1 + sh) * (1 + p.2) then g m else 0)‖ ^ 2 := by
      funext p
      rw [Finset.sum_filter]
    rw [hrewrite]
    have hinner : Measurable (fun p : ℝ × ℝ =>
        ∑ m ∈ (fun (Y : ℝ) => Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊) Y,
          (if p.1 + sh ≤ (m : ℝ) ∧ (m : ℝ) ≤ (p.1 + sh) * (1 + p.2) then g m else 0)) := by
      refine Finset.measurable_sum _ (fun m _ => ?_)
      have hset : MeasurableSet
          {p : ℝ × ℝ | p.1 + sh ≤ (m : ℝ) ∧ (m : ℝ) ≤ (p.1 + sh) * (1 + p.2)} := by
        have h1 : MeasurableSet {p : ℝ × ℝ | p.1 + sh ≤ (m : ℝ)} :=
          measurableSet_le (by fun_prop) measurable_const
        have h2 : MeasurableSet {p : ℝ × ℝ | (m : ℝ) ≤ (p.1 + sh) * (1 + p.2)} :=
          measurableSet_le measurable_const (by fun_prop)
        exact h1.inter h2
      exact Measurable.ite hset measurable_const measurable_const
    exact (Measurable.norm hinner).pow_const 2
  · filter_upwards with p
    have hnn : (0 : ℝ) ≤ ‖∑ m ∈ ((fun (Y : ℝ) => Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊) Y).filter
        (fun m : ℕ => p.1 + sh ≤ (m : ℝ) ∧ (m : ℝ) ≤ (p.1 + sh) * (1 + p.2)), g m‖ ^ 2 := by
      positivity
    rw [Real.norm_of_nonneg hnn]
    set B : ℝ := ∑ m ∈ (fun (Y : ℝ) => Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊) Y, ‖g m‖ with hB
    have hle : ‖∑ m ∈ ((fun (Y : ℝ) => Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊) Y).filter
        (fun m : ℕ => p.1 + sh ≤ (m : ℝ) ∧ (m : ℝ) ≤ (p.1 + sh) * (1 + p.2)), g m‖ ≤ B :=
      (norm_sum_le _ _).trans (Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.filter_subset _ _) (fun x _ _ => norm_nonneg _))
    have hBnn : 0 ≤ B := Finset.sum_nonneg (fun _ _ => norm_nonneg _)
    have h1 : 0 ≤ B - ‖∑ m ∈ ((fun (Y : ℝ) => Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊) Y).filter
        (fun m : ℕ => p.1 + sh ≤ (m : ℝ) ∧ (m : ℝ) ≤ (p.1 + sh) * (1 + p.2)), g m‖ := by
      linarith
    have h2 : 0 ≤ B + ‖∑ m ∈ ((fun (Y : ℝ) => Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊) Y).filter
        (fun m : ℕ => p.1 + sh ≤ (m : ℝ) ∧ (m : ℝ) ≤ (p.1 + sh) * (1 + p.2)), g m‖ :=
      add_nonneg hBnn (norm_nonneg _)
    nlinarith [mul_nonneg h1 h2]

end StageE

section StageC2

/-- The fixed window integrand is interval integrable on every interval. -/
private lemma intervalIntegrable_fixed561 (Y T a c : ℝ) (g : ℕ → ℂ) :
    IntervalIntegrable (fun y : ℝ =>
      ‖∑ m ∈ ((fun (Y : ℝ) => Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊) Y).filter (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + T / 2), g m‖ ^ 2)
      volume a c := by
  rw [intervalIntegrable_iff]
  refine IntegrableOn.of_bound (C := (∑ m ∈ (fun (Y : ℝ) => Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊) Y, ‖g m‖) ^ 2) ?_ ?_ ?_
  · rw [Set.uIoc]
    exact measure_Ioc_lt_top
  · apply Measurable.aestronglyMeasurable
    have hrewrite : (fun y : ℝ =>
        ‖∑ m ∈ ((fun (Y : ℝ) => Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊) Y).filter (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + T / 2), g m‖ ^ 2)
        = fun y : ℝ =>
          ‖∑ m ∈ (fun (Y : ℝ) => Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊) Y, (if y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + T / 2 then g m else 0)‖ ^ 2 := by
      funext y
      rw [Finset.sum_filter]
    rw [hrewrite]
    have hinner : Measurable (fun y : ℝ =>
        ∑ m ∈ (fun (Y : ℝ) => Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊) Y,
          (if y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + T / 2 then g m else 0)) := by
      refine Finset.measurable_sum _ (fun m _ => ?_)
      have hset : MeasurableSet {y : ℝ | y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + T / 2} := by
        have h1 : MeasurableSet {y : ℝ | y ≤ (m : ℝ)} :=
          measurableSet_le measurable_id measurable_const
        have h2 : MeasurableSet {y : ℝ | (m : ℝ) ≤ y + T / 2} :=
          measurableSet_le measurable_const (by fun_prop)
        exact h1.inter h2
      exact Measurable.ite hset measurable_const measurable_const
    exact (Measurable.norm hinner).pow_const 2
  · filter_upwards with y
    have hnn : (0 : ℝ) ≤ ‖∑ m ∈ ((fun (Y : ℝ) => Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊) Y).filter
        (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + T / 2), g m‖ ^ 2 := by positivity
    rw [Real.norm_of_nonneg hnn]
    set B : ℝ := ∑ m ∈ (fun (Y : ℝ) => Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊) Y, ‖g m‖ with hB
    have hle : ‖∑ m ∈ ((fun (Y : ℝ) => Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊) Y).filter
        (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + T / 2), g m‖ ≤ B :=
      (norm_sum_le _ _).trans (Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.filter_subset _ _) (fun x _ _ => norm_nonneg _))
    have hBnn : 0 ≤ B := Finset.sum_nonneg (fun _ _ => norm_nonneg _)
    have h1 : 0 ≤ B - ‖∑ m ∈ ((fun (Y : ℝ) => Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊) Y).filter
        (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + T / 2), g m‖ := by linarith
    have h2 : 0 ≤ B + ‖∑ m ∈ ((fun (Y : ℝ) => Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊) Y).filter
        (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + T / 2), g m‖ :=
      add_nonneg hBnn (norm_nonneg _)
    nlinarith [mul_nonneg h1 h2]

/-- A nonnegative integrand has the interval integral monotone in the interval. -/
private lemma integral_le_of_subinterval561 {f : ℝ → ℝ}
    (hf : ∀ a c, IntervalIntegrable f volume a c) (hnn : ∀ x, 0 ≤ f x) {a b c d : ℝ}
    (h1 : a ≤ c) (h2 : c ≤ b) (h3 : b ≤ d) :
    (∫ x in c..b, f x) ≤ ∫ x in a..d, f x := by
  have e1 : (∫ x in a..d, f x) = (∫ x in a..c, f x) + (∫ x in c..d, f x) :=
    (intervalIntegral.integral_add_adjacent_intervals (hf a c) (hf c d)).symm
  have e2 : (∫ x in c..d, f x) = (∫ x in c..b, f x) + (∫ x in b..d, f x) :=
    (intervalIntegral.integral_add_adjacent_intervals (hf c b) (hf b d)).symm
  have h0a : 0 ≤ ∫ x in a..c, f x := intervalIntegral.integral_nonneg h1 (fun u _ => hnn u)
  have h0b : 0 ≤ ∫ x in b..d, f x := intervalIntegral.integral_nonneg h3 (fun u _ => hnn u)
  linarith

end StageC2

section StageG

private lemma integral_rect_prod561 (F : ℝ × ℝ → ℝ) {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d)
    (hF : IntegrableOn F (Set.uIoc a b ×ˢ Set.uIoc c d) (volume.prod volume)) :
    ∫ p in Set.uIoc a b ×ˢ Set.uIoc c d, F p = ∫ y in a..b, ∫ z in c..d, F (y, z) := by
  have h1 := MeasureTheory.setIntegral_prod (μ := volume) (ν := volume) F hF
  refine h1.trans ?_
  have hIoc : ∀ y : ℝ, (∫ z in Set.uIoc c d, F (y, z)) = ∫ z in c..d, F (y, z) := fun y => by
    rw [intervalIntegral.integral_of_le (f := fun z => F (y, z)) hcd, Set.uIoc_of_le hcd]
  rw [show Set.uIoc a b = Set.Ioc a b from Set.uIoc_of_le hab]
  simp only [hIoc]
  exact (intervalIntegral.integral_of_le (a := a) (b := b)
    (f := fun y => ∫ z in c..d, F (y, z)) hab).symm

private lemma integrand_sm2d561 (Y sh : ℝ) (g : ℕ → ℂ) :
    StronglyMeasurable (fun p : ℝ × ℝ =>
      ‖∑ m ∈ ((fun (Y : ℝ) => Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊) Y).filter
        (fun m : ℕ => (p.1 + sh) ≤ (m : ℝ) ∧ (m : ℝ) ≤ (p.1 + sh) * (1 + p.2)), g m‖ ^ 2) := by
  have hmeas : Measurable (fun p : ℝ × ℝ =>
      ‖∑ m ∈ ((fun (Y : ℝ) => Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊) Y).filter
        (fun m : ℕ => (p.1 + sh) ≤ (m : ℝ) ∧ (m : ℝ) ≤ (p.1 + sh) * (1 + p.2)), g m‖ ^ 2) := by
    have hrewrite : (fun p : ℝ × ℝ =>
        ‖∑ m ∈ ((fun (Y : ℝ) => Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊) Y).filter
          (fun m : ℕ => (p.1 + sh) ≤ (m : ℝ) ∧ (m : ℝ) ≤ (p.1 + sh) * (1 + p.2)), g m‖ ^ 2)
        = fun p : ℝ × ℝ =>
          ‖∑ m ∈ (fun (Y : ℝ) => Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊) Y,
            (if (p.1 + sh) ≤ (m : ℝ) ∧ (m : ℝ) ≤ (p.1 + sh) * (1 + p.2) then g m else 0)‖ ^ 2 := by
      funext p
      rw [Finset.sum_filter]
    rw [hrewrite]
    have hinner : Measurable (fun p : ℝ × ℝ =>
        ∑ m ∈ (fun (Y : ℝ) => Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊) Y,
          (if (p.1 + sh) ≤ (m : ℝ) ∧ (m : ℝ) ≤ (p.1 + sh) * (1 + p.2) then g m else 0)) := by
      refine Finset.measurable_sum _ (fun m _ => ?_)
      have hset : MeasurableSet
          {p : ℝ × ℝ | (p.1 + sh) ≤ (m : ℝ) ∧ (m : ℝ) ≤ (p.1 + sh) * (1 + p.2)} := by
        have h1 : MeasurableSet {p : ℝ × ℝ | (p.1 + sh) ≤ (m : ℝ)} :=
          measurableSet_le (by fun_prop) measurable_const
        have h2 : MeasurableSet {p : ℝ × ℝ | (m : ℝ) ≤ (p.1 + sh) * (1 + p.2)} :=
          measurableSet_le measurable_const (by fun_prop)
        exact h1.inter h2
      exact Measurable.ite hset measurable_const measurable_const
    exact (Measurable.norm hinner).pow_const 2
  exact hmeas.stronglyMeasurable

private lemma integrand_bound2d561 (Y sh : ℝ) (g : ℕ → ℂ) (p : ℝ × ℝ) :
    ‖‖∑ m ∈ ((fun (Y : ℝ) => Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊) Y).filter
        (fun m : ℕ => (p.1 + sh) ≤ (m : ℝ) ∧ (m : ℝ) ≤ (p.1 + sh) * (1 + p.2)), g m‖ ^ 2‖
      ≤ (∑ m ∈ (fun (Y : ℝ) => Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊) Y, ‖g m‖) ^ 2 := by
  have hnn : (0:ℝ) ≤ ‖∑ m ∈ ((fun (Y : ℝ) => Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊) Y).filter
      (fun m : ℕ => (p.1 + sh) ≤ (m : ℝ) ∧ (m : ℝ) ≤ (p.1 + sh) * (1 + p.2)), g m‖ ^ 2 := by
    positivity
  rw [Real.norm_of_nonneg hnn]
  set B : ℝ := ∑ m ∈ (fun (Y : ℝ) => Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊) Y, ‖g m‖ with hB
  have hle : ‖∑ m ∈ ((fun (Y : ℝ) => Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊) Y).filter
      (fun m : ℕ => (p.1 + sh) ≤ (m : ℝ) ∧ (m : ℝ) ≤ (p.1 + sh) * (1 + p.2)), g m‖ ≤ B :=
    (norm_sum_le _ _).trans (Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.filter_subset _ _) (fun x _ _ => norm_nonneg _))
  have hBnn : 0 ≤ B := Finset.sum_nonneg (fun _ _ => norm_nonneg _)
  have h1 : 0 ≤ B - ‖∑ m ∈ ((fun (Y : ℝ) => Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊) Y).filter
      (fun m : ℕ => (p.1 + sh) ≤ (m : ℝ) ∧ (m : ℝ) ≤ (p.1 + sh) * (1 + p.2)), g m‖ := by linarith
  have h2 : 0 ≤ B + ‖∑ m ∈ ((fun (Y : ℝ) => Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊) Y).filter
      (fun m : ℕ => (p.1 + sh) ≤ (m : ℝ) ∧ (m : ℝ) ≤ (p.1 + sh) * (1 + p.2)), g m‖ :=
    add_nonneg hBnn (norm_nonneg _)
  nlinarith [mul_nonneg h1 h2]

private lemma intervalIntegrable_param561 (Y sh : ℝ) (g : ℕ → ℂ) {a b c d : ℝ} (hcd : c ≤ d) :
    IntervalIntegrable (fun y : ℝ => ∫ w in c..d,
        ‖∑ m ∈ ((fun (Y : ℝ) => Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊) Y).filter
          (fun m : ℕ => (y + sh) ≤ (m : ℝ) ∧ (m : ℝ) ≤ (y + sh) * (1 + w)), g m‖ ^ 2)
      volume a b := by
  set F : ℝ × ℝ → ℝ := fun p =>
    ‖∑ m ∈ ((fun (Y : ℝ) => Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊) Y).filter
      (fun m : ℕ => (p.1 + sh) ≤ (m : ℝ) ∧ (m : ℝ) ≤ (p.1 + sh) * (1 + p.2)), g m‖ ^ 2 with hFdef
  have hFsm : StronglyMeasurable F := integrand_sm2d561 Y sh g
  have hFb : ∀ p : ℝ × ℝ, ‖F p‖ ≤ (∑ m ∈ (fun (Y : ℝ) => Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊) Y, ‖g m‖) ^ 2 := integrand_bound2d561 Y sh g
  set C : ℝ := (∑ m ∈ (fun (Y : ℝ) => Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊) Y, ‖g m‖) ^ 2 with hCdef
  have hsm : StronglyMeasurable (fun y : ℝ => ∫ w in c..d, F (y, w)) := by
    have hEq : (fun y : ℝ => ∫ w in c..d, F (y, w))
        = fun y => ∫ w, (Set.Ioc c d).indicator (fun w => F (y, w)) w := by
      funext y
      rw [intervalIntegral.integral_of_le (f := fun w => F (y, w)) hcd,
        ← MeasureTheory.integral_indicator measurableSet_Ioc]
    rw [hEq]
    have hpt : StronglyMeasurable (fun p : ℝ × ℝ =>
        (Set.Ioc c d).indicator (fun w => F (p.1, w)) p.2) := by
      have hEq2 : (fun p : ℝ × ℝ => (Set.Ioc c d).indicator (fun w => F (p.1, w)) p.2)
          = ((Set.univ : Set ℝ) ×ˢ Set.Ioc c d).indicator F := by
        funext p
        by_cases hp : p.2 ∈ Set.Ioc c d
        · have hp' : p ∈ (Set.univ : Set ℝ) ×ˢ Set.Ioc c d := ⟨trivial, hp⟩
          rw [Set.indicator_of_mem hp', Set.indicator_of_mem hp]
        · have hp' : p ∉ (Set.univ : Set ℝ) ×ˢ Set.Ioc c d := fun h => hp h.2
          rw [Set.indicator_of_notMem hp', Set.indicator_of_notMem hp]
      rw [hEq2]
      exact hFsm.indicator (MeasurableSet.univ.prod measurableSet_Ioc)
    exact hpt.integral_prod_right'
  rw [intervalIntegrable_iff]
  refine IntegrableOn.of_bound (C := C * (d - c)) ?_ hsm.aestronglyMeasurable ?_
  · rw [Set.uIoc]
    exact measure_Ioc_lt_top
  · filter_upwards with y
    have h2 : (0:ℝ) ≤ ∫ w in c..d, F (y, w) :=
      intervalIntegral.integral_nonneg hcd (fun w _ => by positivity)
    rw [Real.norm_of_nonneg h2]
    have h3 := intervalIntegral.norm_integral_le_of_norm_le_const (a := c) (b := d) (C := C)
      (f := fun w => F (y, w)) (fun w _ => hFb (y, w))
    rwa [Real.norm_of_nonneg h2, abs_of_nonneg (by linarith : (0:ℝ) ≤ d - c)] at h3

end StageG

section StageH

/-- Parameter integrability: the inner integral over the second variable is interval
integrable in the first variable, on a rectangle where the integrand is bounded. -/
private lemma intervalIntegrable_param2d561 (F : ℝ × ℝ → ℝ) (hF : StronglyMeasurable F)
    {a b c d C : ℝ} (hcd : c ≤ d) (hbd : ∀ y ∈ Set.uIoc a b, ∀ w, ‖F (y, w)‖ ≤ C) :
    IntervalIntegrable (fun y : ℝ => ∫ w in c..d, F (y, w)) volume a b := by
  have hsm : StronglyMeasurable (fun y : ℝ => ∫ w in c..d, F (y, w)) := by
    have hEq : (fun y : ℝ => ∫ w in c..d, F (y, w))
        = fun y => ∫ w, (Set.Ioc c d).indicator (fun w => F (y, w)) w := by
      funext y
      rw [intervalIntegral.integral_of_le (f := fun w => F (y, w)) hcd,
        ← MeasureTheory.integral_indicator measurableSet_Ioc]
    rw [hEq]
    have hpt : StronglyMeasurable (fun p : ℝ × ℝ =>
        (Set.Ioc c d).indicator (fun w => F (p.1, w)) p.2) := by
      have hEq2 : (fun p : ℝ × ℝ => (Set.Ioc c d).indicator (fun w => F (p.1, w)) p.2)
          = ((Set.univ : Set ℝ) ×ˢ Set.Ioc c d).indicator F := by
        funext p
        by_cases hp : p.2 ∈ Set.Ioc c d
        · have hp' : p ∈ (Set.univ : Set ℝ) ×ˢ Set.Ioc c d := ⟨trivial, hp⟩
          rw [Set.indicator_of_mem hp', Set.indicator_of_mem hp]
        · have hp' : p ∉ (Set.univ : Set ℝ) ×ˢ Set.Ioc c d := fun h => hp h.2
          rw [Set.indicator_of_notMem hp', Set.indicator_of_notMem hp]
      rw [hEq2]
      exact hF.indicator (MeasurableSet.univ.prod measurableSet_Ioc)
    exact hpt.integral_prod_right'
  rw [intervalIntegrable_iff]
  refine IntegrableOn.of_bound (C := C * (d - c)) ?_ hsm.aestronglyMeasurable ?_
  · rw [Set.uIoc]
    exact measure_Ioc_lt_top
  · rw [MeasureTheory.ae_restrict_iff' measurableSet_uIoc]
    filter_upwards with y hy
    have h3 := intervalIntegral.norm_integral_le_of_norm_le_const (a := c) (b := d) (C := C)
      (f := fun w => F (y, w)) (fun w _ => hbd y hy w)
    rwa [abs_of_nonneg (by linarith : (0:ℝ) ≤ d - c)] at h3

/-- The same in the other orientation: the inner integral over the first variable is
interval integrable in the second variable. -/
private lemma intervalIntegrable_param2d_swap561 (F : ℝ × ℝ → ℝ) (hF : StronglyMeasurable F)
    {a b c d C : ℝ} (hab : a ≤ b) (hbd : ∀ z ∈ Set.uIoc c d, ∀ y, ‖F (y, z)‖ ≤ C) :
    IntervalIntegrable (fun z : ℝ => ∫ y in a..b, F (y, z)) volume c d := by
  have hF' : StronglyMeasurable (fun p : ℝ × ℝ => F (p.2, p.1)) :=
    hF.comp_measurable measurable_swap
  have h := intervalIntegrable_param2d561 (fun p : ℝ × ℝ => F (p.2, p.1)) hF' (a := c) (b := d)
    (c := a) (d := b) (C := C) hab (fun z hz y => hbd z hz y)
  simpa only [Function.comp_apply] using h

/-- The raw mixed window integrand is integrable on every bounded rectangle. -/
private lemma integrableOn_B2d561 (Y T : ℝ) (g : ℕ → ℂ) (a b c d : ℝ) :
    IntegrableOn (fun p : ℝ × ℝ =>
        ‖∑ m ∈ ((fun (Y : ℝ) => Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊) Y).filter
          (fun m : ℕ => (p.1 + T / 2) ≤ (m : ℝ) ∧ (m : ℝ) ≤ p.1 * (1 + p.2)), g m‖ ^ 2)
      (Set.uIoc a b ×ˢ Set.uIoc c d) (volume.prod volume) := by
  refine IntegrableOn.of_bound (C := (∑ m ∈ (fun (Y : ℝ) => Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊) Y, ‖g m‖) ^ 2) ?_ ?_ ?_
  · rcases le_total a b with hab | hab
    · rw [Set.uIoc_of_le hab, Measure.prod_prod]
      exact ENNReal.mul_lt_top measure_Ioc_lt_top measure_Ioc_lt_top
    · rw [Set.uIoc_of_ge hab, Measure.prod_prod]
      exact ENNReal.mul_lt_top measure_Ioc_lt_top measure_Ioc_lt_top
  · apply Measurable.aestronglyMeasurable
    have hrewrite : (fun p : ℝ × ℝ =>
        ‖∑ m ∈ ((fun (Y : ℝ) => Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊) Y).filter
          (fun m : ℕ => (p.1 + T / 2) ≤ (m : ℝ) ∧ (m : ℝ) ≤ p.1 * (1 + p.2)), g m‖ ^ 2)
        = fun p : ℝ × ℝ =>
          ‖∑ m ∈ (fun (Y : ℝ) => Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊) Y,
            (if (p.1 + T / 2) ≤ (m : ℝ) ∧ (m : ℝ) ≤ p.1 * (1 + p.2) then g m else 0)‖ ^ 2 := by
      funext p
      rw [Finset.sum_filter]
    rw [hrewrite]
    have hinner : Measurable (fun p : ℝ × ℝ =>
        ∑ m ∈ (fun (Y : ℝ) => Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊) Y,
          (if (p.1 + T / 2) ≤ (m : ℝ) ∧ (m : ℝ) ≤ p.1 * (1 + p.2) then g m else 0)) := by
      refine Finset.measurable_sum _ (fun m _ => ?_)
      have hset : MeasurableSet
          {p : ℝ × ℝ | (p.1 + T / 2) ≤ (m : ℝ) ∧ (m : ℝ) ≤ p.1 * (1 + p.2)} := by
        have h1 : MeasurableSet {p : ℝ × ℝ | (p.1 + T / 2) ≤ (m : ℝ)} :=
          measurableSet_le (by fun_prop) measurable_const
        have h2 : MeasurableSet {p : ℝ × ℝ | (m : ℝ) ≤ p.1 * (1 + p.2)} :=
          measurableSet_le measurable_const (by fun_prop)
        exact h1.inter h2
      exact Measurable.ite hset measurable_const measurable_const
    exact (Measurable.norm hinner).pow_const 2
  · filter_upwards with p
    have hnn : (0 : ℝ) ≤ ‖∑ m ∈ ((fun (Y : ℝ) => Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊) Y).filter
        (fun m : ℕ => (p.1 + T / 2) ≤ (m : ℝ) ∧ (m : ℝ) ≤ p.1 * (1 + p.2)), g m‖ ^ 2 := by
      positivity
    rw [Real.norm_of_nonneg hnn]
    set B : ℝ := ∑ m ∈ (fun (Y : ℝ) => Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊) Y, ‖g m‖ with hB
    have hle : ‖∑ m ∈ ((fun (Y : ℝ) => Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊) Y).filter
        (fun m : ℕ => (p.1 + T / 2) ≤ (m : ℝ) ∧ (m : ℝ) ≤ p.1 * (1 + p.2)), g m‖ ≤ B :=
      (norm_sum_le _ _).trans (Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.filter_subset _ _) (fun x _ _ => norm_nonneg _))
    have hBnn : 0 ≤ B := Finset.sum_nonneg (fun _ _ => norm_nonneg _)
    have h1 : 0 ≤ B - ‖∑ m ∈ ((fun (Y : ℝ) => Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊) Y).filter
        (fun m : ℕ => (p.1 + T / 2) ≤ (m : ℝ) ∧ (m : ℝ) ≤ p.1 * (1 + p.2)), g m‖ := by linarith
    have h2 : 0 ≤ B + ‖∑ m ∈ ((fun (Y : ℝ) => Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊) Y).filter
        (fun m : ℕ => (p.1 + T / 2) ≤ (m : ℝ) ∧ (m : ℝ) ≤ p.1 * (1 + p.2)), g m‖ :=
      add_nonneg hBnn (norm_nonneg _)
    nlinarith [mul_nonneg h1 h2]

end StageH

section StageI

/-- The substitution `w = (z y - T/2)/(y + T/2)` at a fixed centre `y > 0`. -/
private lemma integral_comp_zp561 {T y : ℝ} (hT : 0 < T) (hy : 0 < y) (F : ℝ → ℝ) (a b : ℝ) :
    (∫ z in a..b, F ((z * y - T / 2) / (y + T / 2)))
      = ((y + T / 2) / y) *
        ∫ w in ((a * y - T / 2) / (y + T / 2))..((b * y - T / 2) / (y + T / 2)), F w := by
  have hden : (0:ℝ) < y + T / 2 := by linarith
  have hc : (y / (y + T / 2)) ≠ 0 := by positivity
  have key := intervalIntegral.integral_comp_mul_add (f := F) (a := a) (b := b)
    (c := y / (y + T / 2)) (d := -(T / 2) / (y + T / 2)) hc
  have hy : ((y / (y + T / 2))⁻¹ : ℝ) = (y + T / 2) / y := by
    rw [inv_div]
  rw [hy] at key
  have harg : ∀ z : ℝ, y / (y + T / 2) * z + -(T / 2) / (y + T / 2)
      = (z * y - T / 2) / (y + T / 2) := by
    intro z
    field_simp
    ring
  simp only [harg] at key
  rw [key]
  norm_num [smul_eq_mul]

/-- The shifted parameter is monotone in `z`. -/
private lemma zp_mono561 {T y : ℝ} (hT : 0 < T) (hy : 0 < y) {z z' : ℝ} (h : z ≤ z') :
    (z * y - T / 2) / (y + T / 2) ≤ (z' * y - T / 2) / (y + T / 2) := by
  have hden : (0:ℝ) < y + T / 2 := by linarith
  apply div_le_div_of_nonneg_right _ (le_of_lt hden)
  nlinarith

end StageI

section StageJ

/-- The window integrand with a **fixed centre** is interval integrable in the parameter. -/
private lemma intervalIntegrable_param561b (Y u a c : ℝ) (g : ℕ → ℂ) :
    IntervalIntegrable (fun w : ℝ =>
      ‖∑ m ∈ ((fun (Y : ℝ) => Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊) Y).filter (fun m : ℕ => u ≤ (m : ℝ) ∧ (m : ℝ) ≤ u * (1 + w)), g m‖ ^ 2)
      volume a c := by
  rw [intervalIntegrable_iff]
  refine IntegrableOn.of_bound (C := (∑ m ∈ (fun (Y : ℝ) => Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊) Y, ‖g m‖) ^ 2) ?_ ?_ ?_
  · rw [Set.uIoc]
    exact measure_Ioc_lt_top
  · apply Measurable.aestronglyMeasurable
    have hrewrite : (fun w : ℝ =>
        ‖∑ m ∈ ((fun (Y : ℝ) => Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊) Y).filter (fun m : ℕ => u ≤ (m : ℝ) ∧ (m : ℝ) ≤ u * (1 + w)), g m‖ ^ 2)
        = fun w : ℝ =>
          ‖∑ m ∈ (fun (Y : ℝ) => Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊) Y, (if u ≤ (m : ℝ) ∧ (m : ℝ) ≤ u * (1 + w) then g m else 0)‖ ^ 2 := by
      funext w
      rw [Finset.sum_filter]
    rw [hrewrite]
    have hinner : Measurable (fun w : ℝ =>
        ∑ m ∈ (fun (Y : ℝ) => Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊) Y, (if u ≤ (m : ℝ) ∧ (m : ℝ) ≤ u * (1 + w) then g m else 0)) := by
      refine Finset.measurable_sum _ (fun m _ => ?_)
      have hset : MeasurableSet {w : ℝ | u ≤ (m : ℝ) ∧ (m : ℝ) ≤ u * (1 + w)} := by
        have h1 : MeasurableSet {w : ℝ | u ≤ (m : ℝ)} :=
          measurableSet_le measurable_const measurable_const
        have h2 : MeasurableSet {w : ℝ | (m : ℝ) ≤ u * (1 + w)} :=
          measurableSet_le measurable_const (by fun_prop)
        exact h1.inter h2
      exact Measurable.ite hset measurable_const measurable_const
    exact (Measurable.norm hinner).pow_const 2
  · filter_upwards with w
    have hnn : (0 : ℝ) ≤ ‖∑ m ∈ ((fun (Y : ℝ) => Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊) Y).filter
        (fun m : ℕ => u ≤ (m : ℝ) ∧ (m : ℝ) ≤ u * (1 + w)), g m‖ ^ 2 := by positivity
    rw [Real.norm_of_nonneg hnn]
    set B : ℝ := ∑ m ∈ (fun (Y : ℝ) => Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊) Y, ‖g m‖ with hB
    have hle : ‖∑ m ∈ ((fun (Y : ℝ) => Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊) Y).filter
        (fun m : ℕ => u ≤ (m : ℝ) ∧ (m : ℝ) ≤ u * (1 + w)), g m‖ ≤ B :=
      (norm_sum_le _ _).trans (Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.filter_subset _ _) (fun x _ _ => norm_nonneg _))
    have hBnn : 0 ≤ B := Finset.sum_nonneg (fun _ _ => norm_nonneg _)
    have h1 : 0 ≤ B - ‖∑ m ∈ ((fun (Y : ℝ) => Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊) Y).filter
        (fun m : ℕ => u ≤ (m : ℝ) ∧ (m : ℝ) ≤ u * (1 + w)), g m‖ := by linarith
    have h2 : 0 ≤ B + ‖∑ m ∈ ((fun (Y : ℝ) => Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊) Y).filter
        (fun m : ℕ => u ≤ (m : ℝ) ∧ (m : ℝ) ≤ u * (1 + w)), g m‖ :=
      add_nonneg hBnn (norm_nonneg _)
    nlinarith [mul_nonneg h1 h2]

/-- Step (ii) of the `B` bound: at a fixed centre inside `[Y/2, 2Y]`, the window with the
shifted parameter is dominated by the window over the printed `z` range. -/
private lemma B_le_shifted561 (Y T : ℝ) (hY : 1 ≤ Y) (hT : 0 < T) (hTY : T ≤ Y)
    (g : ℕ → ℂ) {y : ℝ} (hy1 : Y / 2 ≤ y) (hy2 : y ≤ 2 * Y) :
    (∫ z in (3 * T / (2 * Y))..(2 * (3 * T / (2 * Y))),
        ‖∑ m ∈ ((fun (Y : ℝ) => Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊) Y).filter
          (fun m : ℕ => (y + T / 2) ≤ (m : ℝ) ∧ (m : ℝ) ≤ y * (1 + z)), g m‖ ^ 2)
      ≤ ((y + T / 2) / y) *
        (∫ w in (T / (6 * Y))..(6 * T / Y),
          ‖∑ m ∈ ((fun (Y : ℝ) => Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊) Y).filter
            (fun m : ℕ => (y + T / 2) ≤ (m : ℝ) ∧ (m : ℝ) ≤ (y + T / 2) * (1 + w)), g m‖ ^ 2) := by
  have hypos : 0 < y := by linarith
  have hstep : (∫ z in (3 * T / (2 * Y))..(2 * (3 * T / (2 * Y))),
        ‖∑ m ∈ ((fun (Y : ℝ) => Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊) Y).filter
          (fun m : ℕ => (y + T / 2) ≤ (m : ℝ) ∧ (m : ℝ) ≤ y * (1 + z)), g m‖ ^ 2)
      = ∫ z in (3 * T / (2 * Y))..(2 * (3 * T / (2 * Y))),
          (fun w : ℝ => ‖∑ m ∈ ((fun (Y : ℝ) => Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊) Y).filter
            (fun m : ℕ => (y + T / 2) ≤ (m : ℝ) ∧
              (m : ℝ) ≤ (y + T / 2) * (1 + w)), g m‖ ^ 2) ((z * y - T / 2) / (y + T / 2)) := by
    apply intervalIntegral.integral_congr
    intro z _
    dsimp only
    have h1 : y * (1 + z) = (y + T / 2) * (1 + ((z * y - T / 2) / (y + T / 2))) := by
      have hden : (0:ℝ) < y + T / 2 := by linarith
      field_simp
      ring
    rw [h1]
  rw [hstep]
  rw [integral_comp_zp561 (T := T) hT hypos
    (fun w : ℝ => ‖∑ m ∈ ((fun (Y : ℝ) => Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊) Y).filter
      (fun m : ℕ => (y + T / 2) ≤ (m : ℝ) ∧
        (m : ℝ) ≤ (y + T / 2) * (1 + w)), g m‖ ^ 2)
    (3 * T / (2 * Y)) (2 * (3 * T / (2 * Y)))]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hmono : ((3 * T / (2 * Y)) * y - T / 2) / (y + T / 2)
      ≤ ((2 * (3 * T / (2 * Y))) * y - T / 2) / (y + T / 2) := by
    apply zp_mono561 hT hypos
    have hD : (0:ℝ) < 3 * T / (2 * Y) := hD_pos561 hT hY
    linarith
  have hz2 : 2 * (3 * T / (2 * Y)) ≤ 3 * T / Y := by
    have e : 2 * (3 * T / (2 * Y)) = 3 * T / Y := by field_simp
    rw [e]
  exact integral_le_of_subinterval561
    (f := fun w : ℝ => ‖∑ m ∈ ((fun (Y : ℝ) => Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊) Y).filter
      (fun m : ℕ => (y + T / 2) ≤ (m : ℝ) ∧
        (m : ℝ) ≤ (y + T / 2) * (1 + w)), g m‖ ^ 2)
    (fun a c => intervalIntegrable_param561b Y (y + T / 2) a c g) (fun w => by positivity)
    (zp_lower561 (Y := Y) (T := T) (y := y) (z := 3 * T / (2 * Y)) hT hTY hy1
      (le_refl _)) hmono (zp_upper561 (Y := Y) (T := T) (y := y)
      (z := 2 * (3 * T / (2 * Y))) hT hY hypos hz2)

end StageJ

section StageK

/-- Measurability of the raw mixed window integrand in the pair `(centre, parameter)`. -/
private lemma integrand_sm_B561 (Y T : ℝ) (g : ℕ → ℂ) :
    StronglyMeasurable (fun p : ℝ × ℝ =>
      ‖∑ m ∈ ((fun (Y : ℝ) => Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊) Y).filter
        (fun m : ℕ => (p.1 + T / 2) ≤ (m : ℝ) ∧ (m : ℝ) ≤ p.1 * (1 + p.2)), g m‖ ^ 2) := by
  have hmeas : Measurable (fun p : ℝ × ℝ =>
      ‖∑ m ∈ ((fun (Y : ℝ) => Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊) Y).filter
        (fun m : ℕ => (p.1 + T / 2) ≤ (m : ℝ) ∧ (m : ℝ) ≤ p.1 * (1 + p.2)), g m‖ ^ 2) := by
    have hrewrite : (fun p : ℝ × ℝ =>
        ‖∑ m ∈ ((fun (Y : ℝ) => Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊) Y).filter
          (fun m : ℕ => (p.1 + T / 2) ≤ (m : ℝ) ∧ (m : ℝ) ≤ p.1 * (1 + p.2)), g m‖ ^ 2)
        = fun p : ℝ × ℝ =>
          ‖∑ m ∈ (fun (Y : ℝ) => Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊) Y,
            (if (p.1 + T / 2) ≤ (m : ℝ) ∧ (m : ℝ) ≤ p.1 * (1 + p.2) then g m else 0)‖ ^ 2 := by
      funext p
      rw [Finset.sum_filter]
    rw [hrewrite]
    have hinner : Measurable (fun p : ℝ × ℝ =>
        ∑ m ∈ (fun (Y : ℝ) => Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊) Y,
          (if (p.1 + T / 2) ≤ (m : ℝ) ∧ (m : ℝ) ≤ p.1 * (1 + p.2) then g m else 0)) := by
      refine Finset.measurable_sum _ (fun m _ => ?_)
      have hset : MeasurableSet
          {p : ℝ × ℝ | (p.1 + T / 2) ≤ (m : ℝ) ∧ (m : ℝ) ≤ p.1 * (1 + p.2)} := by
        have h1 : MeasurableSet {p : ℝ × ℝ | (p.1 + T / 2) ≤ (m : ℝ)} :=
          measurableSet_le (by fun_prop) measurable_const
        have h2 : MeasurableSet {p : ℝ × ℝ | (m : ℝ) ≤ p.1 * (1 + p.2)} :=
          measurableSet_le measurable_const (by fun_prop)
        exact h1.inter h2
      exact Measurable.ite hset measurable_const measurable_const
    exact (Measurable.norm hinner).pow_const 2
  exact hmeas.stronglyMeasurable

/-- The boundedness of the raw mixed window integrand. -/
private lemma integrand_bound_B561 (Y T : ℝ) (g : ℕ → ℂ) (p : ℝ × ℝ) :
    ‖‖∑ m ∈ ((fun (Y : ℝ) => Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊) Y).filter
        (fun m : ℕ => (p.1 + T / 2) ≤ (m : ℝ) ∧ (m : ℝ) ≤ p.1 * (1 + p.2)), g m‖ ^ 2‖
      ≤ (∑ m ∈ (fun (Y : ℝ) => Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊) Y, ‖g m‖) ^ 2 := by
  have hnn : (0:ℝ) ≤ ‖∑ m ∈ ((fun (Y : ℝ) => Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊) Y).filter
      (fun m : ℕ => (p.1 + T / 2) ≤ (m : ℝ) ∧ (m : ℝ) ≤ p.1 * (1 + p.2)), g m‖ ^ 2 := by
    positivity
  rw [Real.norm_of_nonneg hnn]
  set B : ℝ := ∑ m ∈ (fun (Y : ℝ) => Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊) Y, ‖g m‖ with hB
  have hle : ‖∑ m ∈ ((fun (Y : ℝ) => Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊) Y).filter
      (fun m : ℕ => (p.1 + T / 2) ≤ (m : ℝ) ∧ (m : ℝ) ≤ p.1 * (1 + p.2)), g m‖ ≤ B :=
    (norm_sum_le _ _).trans (Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.filter_subset _ _) (fun x _ _ => norm_nonneg _))
  have hBnn : 0 ≤ B := Finset.sum_nonneg (fun _ _ => norm_nonneg _)
  have h1 : 0 ≤ B - ‖∑ m ∈ ((fun (Y : ℝ) => Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊) Y).filter
      (fun m : ℕ => (p.1 + T / 2) ≤ (m : ℝ) ∧ (m : ℝ) ≤ p.1 * (1 + p.2)), g m‖ := by linarith
  have h2 : 0 ≤ B + ‖∑ m ∈ ((fun (Y : ℝ) => Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊) Y).filter
      (fun m : ℕ => (p.1 + T / 2) ≤ (m : ℝ) ∧ (m : ℝ) ≤ p.1 * (1 + p.2)), g m‖ :=
    add_nonneg hBnn (norm_nonneg _)
  nlinarith [mul_nonneg h1 h2]

end StageK

section StageL

/-- **The `B` term.** The shifted window, integrated against `z` over `[D, 2D]` and against the
centre over `[Y - T/2, 2Y]`, is bounded by `2 M` times the length of the printed `z` range. -/
private lemma saffari_T2_561 (Y T : ℝ) (hY : 1 ≤ Y) (hT : 0 < T) (hTY : T ≤ Y)
    (g : ℕ → ℂ) (M : ℝ)
    (hfam : ∀ z : ℝ, T / (6 * Y) ≤ z → z ≤ 6 * T / Y →
      (∫ y in (Y / 2)..(3 * Y),
        ‖∑ m ∈ ((fun (Y : ℝ) => Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊) Y).filter (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y * (1 + z)), g m‖ ^ 2) ≤ M) :
    (∫ y in (Y - T / 2)..(2 * Y), ∫ z in (3 * T / (2 * Y))..(2 * (3 * T / (2 * Y))),
        ‖∑ m ∈ ((fun (Y : ℝ) => Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊) Y).filter
          (fun m : ℕ => (y + T / 2) ≤ (m : ℝ) ∧ (m : ℝ) ≤ y * (1 + z)), g m‖ ^ 2)
      ≤ 2 * M * (6 * T / Y - T / (6 * Y)) := by
  have hYpos : (0 : ℝ) < Y := by linarith
  have hab : Y - T / 2 ≤ 2 * Y := by linarith
  have hDpos : (0 : ℝ) < 3 * T / (2 * Y) := hD_pos561 hT hY
  have hDle : 3 * T / (2 * Y) ≤ 2 * (3 * T / (2 * Y)) := by linarith
  have hcd : T / (6 * Y) ≤ 6 * T / Y := by
    rw [div_le_div_iff₀ (by positivity : (0:ℝ) < 6 * Y) (by linarith : (0:ℝ) < Y)]
    nlinarith
  -- the two integrands on the rectangle
  have hGsm : StronglyMeasurable (fun p : ℝ × ℝ =>
      ((p.1 + T / 2) / p.1) * ‖∑ m ∈ ((fun (Y : ℝ) => Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊) Y).filter
        (fun m : ℕ => (p.1 + T / 2) ≤ (m : ℝ) ∧
          (m : ℝ) ≤ (p.1 + T / 2) * (1 + p.2)), g m‖ ^ 2) := by
    have hfac : Measurable (fun p : ℝ × ℝ => (p.1 + T / 2) / p.1) := by fun_prop
    exact (hfac.mul (integrand_sm2d561 Y (T / 2) g).measurable).stronglyMeasurable
  have hGbd : ∀ y ∈ Set.uIoc (Y - T / 2) (2 * Y), ∀ w : ℝ,
      ‖((y + T / 2) / y) * ‖∑ m ∈ ((fun (Y : ℝ) => Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊) Y).filter
        (fun m : ℕ => (y + T / 2) ≤ (m : ℝ) ∧
          (m : ℝ) ≤ (y + T / 2) * (1 + w)), g m‖ ^ 2‖
        ≤ 2 * (∑ m ∈ (fun (Y : ℝ) => Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊) Y, ‖g m‖) ^ 2 := by
    intro y hy w
    rw [Set.uIoc_of_le hab] at hy
    have hy1 : T / 2 < y := by linarith [hy.1]
    have hfac : (y + T / 2) / y ≤ 2 := by
      rw [div_le_iff₀ (by linarith)]
      linarith
    have hfacnn : (0:ℝ) ≤ (y + T / 2) / y :=
      div_nonneg (by linarith) (le_of_lt (by linarith : (0:ℝ) < y))
    have hnn : (0:ℝ) ≤ ‖∑ m ∈ ((fun (Y : ℝ) => Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊) Y).filter
        (fun m : ℕ => (y + T / 2) ≤ (m : ℝ) ∧
          (m : ℝ) ≤ (y + T / 2) * (1 + w)), g m‖ ^ 2 := by positivity
    have hb := integrand_bound2d561 Y (T / 2) g (y, w)
    rw [Real.norm_of_nonneg (mul_nonneg hfacnn hnn)]
    have h2 : ‖∑ m ∈ ((fun (Y : ℝ) => Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊) Y).filter
        (fun m : ℕ => (y + T / 2) ≤ (m : ℝ) ∧
          (m : ℝ) ≤ (y + T / 2) * (1 + w)), g m‖ ^ 2 ≤ (∑ m ∈ (fun (Y : ℝ) => Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊) Y, ‖g m‖) ^ 2 := by
      rw [Real.norm_of_nonneg hnn] at hb
      exact hb
    nlinarith [hnn, h2, hfac, hfacnn]
  -- step 1: pointwise in the centre, factor pulled inside the parameter integral
  have hpt : ∀ y ∈ Set.uIoc (Y - T / 2) (2 * Y),
      (∫ z in (3 * T / (2 * Y))..(2 * (3 * T / (2 * Y))),
        ‖∑ m ∈ ((fun (Y : ℝ) => Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊) Y).filter
          (fun m : ℕ => (y + T / 2) ≤ (m : ℝ) ∧ (m : ℝ) ≤ y * (1 + z)), g m‖ ^ 2)
      ≤ ∫ w in (T / (6 * Y))..(6 * T / Y), ((y + T / 2) / y) *
          ‖∑ m ∈ ((fun (Y : ℝ) => Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊) Y).filter
            (fun m : ℕ => (y + T / 2) ≤ (m : ℝ) ∧
              (m : ℝ) ≤ (y + T / 2) * (1 + w)), g m‖ ^ 2 := by
    intro y hy
    rw [Set.uIoc_of_le hab] at hy
    refine (B_le_shifted561 Y T hY hT hTY g (by linarith [hy.1]) hy.2).trans_eq ?_
    exact (intervalIntegral.integral_const_mul _ _).symm
  -- step 2: monotone in the centre
  have hstep2 : (∫ y in (Y - T / 2)..(2 * Y), ∫ z in (3 * T / (2 * Y))..(2 * (3 * T / (2 * Y))),
        ‖∑ m ∈ ((fun (Y : ℝ) => Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊) Y).filter
          (fun m : ℕ => (y + T / 2) ≤ (m : ℝ) ∧ (m : ℝ) ≤ y * (1 + z)), g m‖ ^ 2)
      ≤ ∫ y in (Y - T / 2)..(2 * Y), ∫ w in (T / (6 * Y))..(6 * T / Y), ((y + T / 2) / y) *
          ‖∑ m ∈ ((fun (Y : ℝ) => Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊) Y).filter
            (fun m : ℕ => (y + T / 2) ≤ (m : ℝ) ∧
              (m : ℝ) ≤ (y + T / 2) * (1 + w)), g m‖ ^ 2 := by
    apply intervalIntegral.integral_mono_on_of_le_Ioo hab
    · exact intervalIntegrable_param2d561 (fun p : ℝ × ℝ =>
        ‖∑ m ∈ ((fun (Y : ℝ) => Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊) Y).filter
          (fun m : ℕ => (p.1 + T / 2) ≤ (m : ℝ) ∧ (m : ℝ) ≤ p.1 * (1 + p.2)), g m‖ ^ 2)
        (integrand_sm_B561 Y T g) hDle (fun y _ w => integrand_bound_B561 Y T g (y, w))
    · exact intervalIntegrable_param2d561 _ hGsm hcd hGbd
    · intro y hy
      rw [Set.mem_Ioo] at hy
      exact hpt y (by rw [Set.uIoc_of_le hab]; exact ⟨hy.1, le_of_lt hy.2⟩)
  -- step 3: the factor is at most two
  have hstep3 : (∫ y in (Y - T / 2)..(2 * Y), ∫ w in (T / (6 * Y))..(6 * T / Y),
        ((y + T / 2) / y) * ‖∑ m ∈ ((fun (Y : ℝ) => Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊) Y).filter
          (fun m : ℕ => (y + T / 2) ≤ (m : ℝ) ∧
            (m : ℝ) ≤ (y + T / 2) * (1 + w)), g m‖ ^ 2)
      ≤ ∫ y in (Y - T / 2)..(2 * Y), ∫ w in (T / (6 * Y))..(6 * T / Y), 2 *
          ‖∑ m ∈ ((fun (Y : ℝ) => Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊) Y).filter
            (fun m : ℕ => (y + T / 2) ≤ (m : ℝ) ∧
              (m : ℝ) ≤ (y + T / 2) * (1 + w)), g m‖ ^ 2 := by
    apply intervalIntegral.integral_mono_on_of_le_Ioo hab
    · exact intervalIntegrable_param2d561 _ hGsm hcd hGbd
    · exact intervalIntegrable_param2d561 _
        ((integrand_sm2d561 Y (T / 2) g).const_mul 2) hcd
        (fun y _ w => by
          have hb := integrand_bound2d561 Y (T / 2) g (y, w)
          have hnn : (0:ℝ) ≤ ‖∑ m ∈ ((fun (Y : ℝ) => Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊) Y).filter
              (fun m : ℕ => (y + T / 2) ≤ (m : ℝ) ∧
                (m : ℝ) ≤ (y + T / 2) * (1 + w)), g m‖ ^ 2 := by positivity
          have h2 : ‖∑ m ∈ ((fun (Y : ℝ) => Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊) Y).filter
              (fun m : ℕ => (y + T / 2) ≤ (m : ℝ) ∧
                (m : ℝ) ≤ (y + T / 2) * (1 + w)), g m‖ ^ 2
              ≤ (∑ m ∈ (fun (Y : ℝ) => Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊) Y, ‖g m‖) ^ 2 := by
            rw [Real.norm_of_nonneg hnn] at hb
            exact hb
          rw [Real.norm_of_nonneg (mul_nonneg (by norm_num) hnn)]
          exact mul_le_mul_of_nonneg_left h2 (by norm_num))
    · intro y hy
      rw [Set.mem_Ioo] at hy
      have hy1 : T / 2 < y := by linarith [hy.1]
      have hfac : (y + T / 2) / y ≤ 2 := by
        rw [div_le_iff₀ (by linarith)]
        linarith
      apply intervalIntegral.integral_mono_on_of_le_Ioo hcd
      · exact (intervalIntegrable_param561b Y (y + T / 2) _ _ g).const_mul _
      · exact (intervalIntegrable_param561b Y (y + T / 2) _ _ g).const_mul 2
      · intro w _
        exact mul_le_mul_of_nonneg_right hfac (by positivity)
  -- step 4: pull out the two
  have hstep4 : (∫ y in (Y - T / 2)..(2 * Y), ∫ w in (T / (6 * Y))..(6 * T / Y), 2 *
        ‖∑ m ∈ ((fun (Y : ℝ) => Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊) Y).filter
          (fun m : ℕ => (y + T / 2) ≤ (m : ℝ) ∧
            (m : ℝ) ≤ (y + T / 2) * (1 + w)), g m‖ ^ 2)
      = 2 * ∫ y in (Y - T / 2)..(2 * Y), ∫ w in (T / (6 * Y))..(6 * T / Y),
          ‖∑ m ∈ ((fun (Y : ℝ) => Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊) Y).filter
            (fun m : ℕ => (y + T / 2) ≤ (m : ℝ) ∧
              (m : ℝ) ≤ (y + T / 2) * (1 + w)), g m‖ ^ 2 := by
    simp_rw [intervalIntegral.integral_const_mul]
  -- step 5: Fubini
  have hswap : (∫ y in (Y - T / 2)..(2 * Y), ∫ w in (T / (6 * Y))..(6 * T / Y),
        ‖∑ m ∈ ((fun (Y : ℝ) => Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊) Y).filter
          (fun m : ℕ => (y + T / 2) ≤ (m : ℝ) ∧ (m : ℝ) ≤ (y + T / 2) * (1 + w)), g m‖ ^ 2)
      = ∫ w in (T / (6 * Y))..(6 * T / Y), ∫ y in (Y - T / 2)..(2 * Y),
          ‖∑ m ∈ ((fun (Y : ℝ) => Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊) Y).filter
            (fun m : ℕ => (y + T / 2) ≤ (m : ℝ) ∧ (m : ℝ) ≤ (y + T / 2) * (1 + w)), g m‖ ^ 2 :=
    intervalIntegral_intervalIntegral_swap
      (F := fun y w => ‖∑ m ∈ ((fun (Y : ℝ) => Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊) Y).filter
        (fun m : ℕ => (y + T / 2) ≤ (m : ℝ) ∧ (m : ℝ) ≤ (y + T / 2) * (1 + w)), g m‖ ^ 2)
      (integrableOn_gen2d561 Y (T / 2) g (Y - T / 2) (2 * Y) (T / (6 * Y)) (6 * T / Y))
  -- step 6: each slice is bounded by M
  have hstep6 : (∫ w in (T / (6 * Y))..(6 * T / Y), ∫ y in (Y - T / 2)..(2 * Y),
        ‖∑ m ∈ ((fun (Y : ℝ) => Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊) Y).filter
          (fun m : ℕ => (y + T / 2) ≤ (m : ℝ) ∧ (m : ℝ) ≤ (y + T / 2) * (1 + w)), g m‖ ^ 2)
      ≤ ∫ w in (T / (6 * Y))..(6 * T / Y), M := by
    apply intervalIntegral.integral_mono_on_of_le_Ioo hcd
    · exact intervalIntegrable_param2d_swap561 (fun p : ℝ × ℝ =>
        ‖∑ m ∈ ((fun (Y : ℝ) => Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊) Y).filter
          (fun m : ℕ => (p.1 + T / 2) ≤ (m : ℝ) ∧
            (m : ℝ) ≤ (p.1 + T / 2) * (1 + p.2)), g m‖ ^ 2)
        (integrand_sm2d561 Y (T / 2) g) hab (fun w _ y => integrand_bound2d561 Y (T / 2) g (y, w))
    · exact intervalIntegrable_const
    · intro w hw
      rw [Set.mem_Ioo] at hw
      have hsub : (∫ y in (Y - T / 2)..(2 * Y), ‖∑ m ∈ ((fun (Y : ℝ) => Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊) Y).filter
            (fun m : ℕ => (y + T / 2) ≤ (m : ℝ) ∧
              (m : ℝ) ≤ (y + T / 2) * (1 + w)), g m‖ ^ 2)
          = ∫ u in (Y - T / 2) + T / 2..(2 * Y) + T / 2, ‖∑ m ∈ ((fun (Y : ℝ) => Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊) Y).filter
            (fun m : ℕ => u ≤ (m : ℝ) ∧ (m : ℝ) ≤ u * (1 + w)), g m‖ ^ 2 :=
        intervalIntegral.integral_comp_add_right
          (fun u : ℝ => ‖∑ m ∈ ((fun (Y : ℝ) => Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊) Y).filter
            (fun m : ℕ => u ≤ (m : ℝ) ∧ (m : ℝ) ≤ u * (1 + w)), g m‖ ^ 2) (T / 2)
      rw [hsub]
      have hle := integral_le_of_subinterval561
        (f := fun u : ℝ => ‖∑ m ∈ ((fun (Y : ℝ) => Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊) Y).filter
          (fun m : ℕ => u ≤ (m : ℝ) ∧ (m : ℝ) ≤ u * (1 + w)), g m‖ ^ 2)
        (fun a c => intervalIntegrable_gen561 Y w a c g) (fun u => by positivity)
        (by linarith : Y / 2 ≤ Y) (by linarith : Y ≤ 2 * Y + T / 2)
        (by linarith [hTY] : 2 * Y + T / 2 ≤ 3 * Y)
      have hb1 : Y - T / 2 + T / 2 = Y := by ring
      rw [hb1]
      exact hle.trans (hfam w (le_of_lt hw.1) (le_of_lt hw.2))
  -- step 7: the constant
  have hstep7 : (∫ w in (T / (6 * Y))..(6 * T / Y), M) = M * (6 * T / Y - T / (6 * Y)) := by
    rw [intervalIntegral.integral_const]
    simp only [smul_eq_mul]
    ring
  calc (∫ y in (Y - T / 2)..(2 * Y), ∫ z in (3 * T / (2 * Y))..(2 * (3 * T / (2 * Y))),
        ‖∑ m ∈ ((fun (Y : ℝ) => Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊) Y).filter
          (fun m : ℕ => (y + T / 2) ≤ (m : ℝ) ∧ (m : ℝ) ≤ y * (1 + z)), g m‖ ^ 2)
      ≤ ∫ y in (Y - T / 2)..(2 * Y), ∫ w in (T / (6 * Y))..(6 * T / Y), ((y + T / 2) / y) *
          ‖∑ m ∈ ((fun (Y : ℝ) => Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊) Y).filter
            (fun m : ℕ => (y + T / 2) ≤ (m : ℝ) ∧
              (m : ℝ) ≤ (y + T / 2) * (1 + w)), g m‖ ^ 2 := hstep2
    _ ≤ ∫ y in (Y - T / 2)..(2 * Y), ∫ w in (T / (6 * Y))..(6 * T / Y), 2 *
          ‖∑ m ∈ ((fun (Y : ℝ) => Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊) Y).filter
            (fun m : ℕ => (y + T / 2) ≤ (m : ℝ) ∧
              (m : ℝ) ≤ (y + T / 2) * (1 + w)), g m‖ ^ 2 := hstep3
    _ = 2 * ∫ y in (Y - T / 2)..(2 * Y), ∫ w in (T / (6 * Y))..(6 * T / Y),
          ‖∑ m ∈ ((fun (Y : ℝ) => Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊) Y).filter
            (fun m : ℕ => (y + T / 2) ≤ (m : ℝ) ∧
              (m : ℝ) ≤ (y + T / 2) * (1 + w)), g m‖ ^ 2 := hstep4
    _ = 2 * ∫ w in (T / (6 * Y))..(6 * T / Y), ∫ y in (Y - T / 2)..(2 * Y),
          ‖∑ m ∈ ((fun (Y : ℝ) => Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊) Y).filter
            (fun m : ℕ => (y + T / 2) ≤ (m : ℝ) ∧
              (m : ℝ) ≤ (y + T / 2) * (1 + w)), g m‖ ^ 2 := by rw [hswap]
    _ ≤ 2 * ∫ w in (T / (6 * Y))..(6 * T / Y), M := by
        have := hstep6
        linarith
    _ = 2 * (M * (6 * T / Y - T / (6 * Y))) := by rw [hstep7]
    _ = 2 * M * (6 * T / Y - T / (6 * Y)) := by ring

end StageL

section StageM

/-- **The `A` term.** The window at the centre itself, integrated over the rectangle
`[Y - T/2, 2Y] x [D, 2D]`, is at most `M D`. -/
private lemma saffari_T1_561 (Y T : ℝ) (hY : 1 ≤ Y) (hT : 0 < T) (hTY : T ≤ Y)
    (g : ℕ → ℂ) (M : ℝ)
    (hfam : ∀ z : ℝ, T / (6 * Y) ≤ z → z ≤ 6 * T / Y →
      (∫ y in (Y / 2)..(3 * Y),
        ‖∑ m ∈ ((fun (Y : ℝ) => Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊) Y).filter (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y * (1 + z)), g m‖ ^ 2) ≤ M) :
    (∫ y in (Y - T / 2)..(2 * Y), ∫ z in (3 * T / (2 * Y))..(2 * (3 * T / (2 * Y))),
        ‖∑ m ∈ ((fun (Y : ℝ) => Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊) Y).filter
          (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y * (1 + z)), g m‖ ^ 2)
      ≤ M * (3 * T / (2 * Y)) := by
  have hYpos : (0 : ℝ) < Y := by linarith
  have hab : Y - T / 2 ≤ 2 * Y := by linarith
  have hDpos : (0 : ℝ) < 3 * T / (2 * Y) := hD_pos561 hT hY
  have hDle : 3 * T / (2 * Y) ≤ 2 * (3 * T / (2 * Y)) := by linarith
  have hDlow : T / (6 * Y) ≤ 3 * T / (2 * Y) := hD_low561 hT hY
  have hDhigh : 2 * (3 * T / (2 * Y)) ≤ 6 * T / Y := hD_high561 hT hY
  have hInt : IntegrableOn (fun p : ℝ × ℝ =>
      ‖∑ m ∈ ((fun (Y : ℝ) => Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊) Y).filter
        (fun m : ℕ => p.1 ≤ (m : ℝ) ∧ (m : ℝ) ≤ p.1 * (1 + p.2)), g m‖ ^ 2)
      (Set.uIoc (Y - T / 2) (2 * Y) ×ˢ Set.uIoc (3 * T / (2 * Y)) (2 * (3 * T / (2 * Y))))
      (volume.prod volume) := by
    simpa using integrableOn_gen2d561 Y 0 g (Y - T / 2) (2 * Y) (3 * T / (2 * Y))
      (2 * (3 * T / (2 * Y)))
  rw [intervalIntegral_intervalIntegral_swap
    (F := fun y z => ‖∑ m ∈ ((fun (Y : ℝ) => Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊) Y).filter
      (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y * (1 + z)), g m‖ ^ 2) hInt]
  have hle : (∫ z in (3 * T / (2 * Y))..(2 * (3 * T / (2 * Y))),
        ∫ y in (Y - T / 2)..(2 * Y), ‖∑ m ∈ ((fun (Y : ℝ) => Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊) Y).filter
          (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y * (1 + z)), g m‖ ^ 2)
      ≤ ∫ z in (3 * T / (2 * Y))..(2 * (3 * T / (2 * Y))), M := by
    apply intervalIntegral.integral_mono_on_of_le_Ioo hDle
    · exact intervalIntegrable_param2d_swap561 (fun p : ℝ × ℝ =>
        ‖∑ m ∈ ((fun (Y : ℝ) => Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊) Y).filter
          (fun m : ℕ => p.1 ≤ (m : ℝ) ∧ (m : ℝ) ≤ p.1 * (1 + p.2)), g m‖ ^ 2)
        (by simpa using integrand_sm2d561 Y 0 g) hab (fun z _ y => by
          simpa using integrand_bound2d561 Y 0 g (y, z))
    · exact intervalIntegrable_const
    · intro z hz
      rw [Set.mem_Ioo] at hz
      exact (integral_le_of_subinterval561
        (f := fun y : ℝ => ‖∑ m ∈ ((fun (Y : ℝ) => Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊) Y).filter
          (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y * (1 + z)), g m‖ ^ 2)
        (fun a c => intervalIntegrable_gen561 Y z a c g) (fun y => by positivity)
        (by linarith : Y / 2 ≤ Y - T / 2) (by linarith : Y - T / 2 ≤ 2 * Y)
        (by linarith : 2 * Y ≤ 3 * Y)).trans
        (hfam z (le_of_lt (lt_of_le_of_lt hDlow hz.1))
          (le_of_lt (lt_of_lt_of_le hz.2 hDhigh)))
  refine hle.trans (le_of_eq ?_)
  rw [intervalIntegral.integral_const]
  simp only [smul_eq_mul]
  ring

end StageM

section StageN

/-- The fixed window integrand, seen as a function on the rectangle (it ignores the second
coordinate), is integrable. -/
private lemma integrableOn_S2d561 (Y T : ℝ) (g : ℕ → ℂ) (a b c d : ℝ) :
    IntegrableOn (fun p : ℝ × ℝ =>
        ‖∑ m ∈ ((fun (Y : ℝ) => Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊) Y).filter
          (fun m : ℕ => p.1 ≤ (m : ℝ) ∧ (m : ℝ) ≤ p.1 + T / 2), g m‖ ^ 2)
      (Set.uIoc a b ×ˢ Set.uIoc c d) (volume.prod volume) := by
  refine IntegrableOn.of_bound (C := (∑ m ∈ (fun (Y : ℝ) => Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊) Y, ‖g m‖) ^ 2) ?_ ?_ ?_
  · rcases le_total a b with hab | hab
    · rw [Set.uIoc_of_le hab, Measure.prod_prod]
      exact ENNReal.mul_lt_top measure_Ioc_lt_top measure_Ioc_lt_top
    · rw [Set.uIoc_of_ge hab, Measure.prod_prod]
      exact ENNReal.mul_lt_top measure_Ioc_lt_top measure_Ioc_lt_top
  · apply Measurable.aestronglyMeasurable
    have hrewrite : (fun p : ℝ × ℝ =>
        ‖∑ m ∈ ((fun (Y : ℝ) => Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊) Y).filter
          (fun m : ℕ => p.1 ≤ (m : ℝ) ∧ (m : ℝ) ≤ p.1 + T / 2), g m‖ ^ 2)
        = fun p : ℝ × ℝ =>
          ‖∑ m ∈ (fun (Y : ℝ) => Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊) Y,
            (if p.1 ≤ (m : ℝ) ∧ (m : ℝ) ≤ p.1 + T / 2 then g m else 0)‖ ^ 2 := by
      funext p
      rw [Finset.sum_filter]
    rw [hrewrite]
    have hinner : Measurable (fun p : ℝ × ℝ =>
        ∑ m ∈ (fun (Y : ℝ) => Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊) Y,
          (if p.1 ≤ (m : ℝ) ∧ (m : ℝ) ≤ p.1 + T / 2 then g m else 0)) := by
      refine Finset.measurable_sum _ (fun m _ => ?_)
      have hset : MeasurableSet {p : ℝ × ℝ | p.1 ≤ (m : ℝ) ∧ (m : ℝ) ≤ p.1 + T / 2} := by
        have h1 : MeasurableSet {p : ℝ × ℝ | p.1 ≤ (m : ℝ)} :=
          measurableSet_le (by fun_prop) measurable_const
        have h2 : MeasurableSet {p : ℝ × ℝ | (m : ℝ) ≤ p.1 + T / 2} :=
          measurableSet_le measurable_const (by fun_prop)
        exact h1.inter h2
      exact Measurable.ite hset measurable_const measurable_const
    exact (Measurable.norm hinner).pow_const 2
  · filter_upwards with p
    have hnn : (0 : ℝ) ≤ ‖∑ m ∈ ((fun (Y : ℝ) => Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊) Y).filter
        (fun m : ℕ => p.1 ≤ (m : ℝ) ∧ (m : ℝ) ≤ p.1 + T / 2), g m‖ ^ 2 := by positivity
    rw [Real.norm_of_nonneg hnn]
    set B : ℝ := ∑ m ∈ (fun (Y : ℝ) => Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊) Y, ‖g m‖ with hB
    have hle : ‖∑ m ∈ ((fun (Y : ℝ) => Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊) Y).filter
        (fun m : ℕ => p.1 ≤ (m : ℝ) ∧ (m : ℝ) ≤ p.1 + T / 2), g m‖ ≤ B :=
      (norm_sum_le _ _).trans (Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.filter_subset _ _) (fun x _ _ => norm_nonneg _))
    have hBnn : 0 ≤ B := Finset.sum_nonneg (fun _ _ => norm_nonneg _)
    have h1 : 0 ≤ B - ‖∑ m ∈ ((fun (Y : ℝ) => Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊) Y).filter
        (fun m : ℕ => p.1 ≤ (m : ℝ) ∧ (m : ℝ) ≤ p.1 + T / 2), g m‖ := by linarith
    have h2 : 0 ≤ B + ‖∑ m ∈ ((fun (Y : ℝ) => Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊) Y).filter
        (fun m : ℕ => p.1 ≤ (m : ℝ) ∧ (m : ℝ) ≤ p.1 + T / 2), g m‖ :=
      add_nonneg hBnn (norm_nonneg _)
    nlinarith [mul_nonneg h1 h2]

/-- **The Saffari-Vaughan transfer**, fixed window moment bounded by the multiplicative window
moments over the printed range. -/
private lemma saffari_core561 (Y T : ℝ) (hY : 1 ≤ Y) (hT : 0 < T) (hTY : T ≤ Y)
    (g : ℕ → ℂ) (M : ℝ)
    (hfam : ∀ z : ℝ, T / (6 * Y) ≤ z → z ≤ 6 * T / Y →
      (∫ y in (Y / 2)..(3 * Y),
        ‖∑ m ∈ ((fun (Y : ℝ) => Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊) Y).filter (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y * (1 + z)), g m‖ ^ 2) ≤ M) :
    (∫ y in (Y - T / 2)..(3 * Y - T / 4),
      ‖∑ m ∈ ((fun (Y : ℝ) => Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊) Y).filter (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + T / 2), g m‖ ^ 2)
      ≤ 18 * M := by
  have hYpos : (0 : ℝ) < Y := by linarith
  have hab : Y - T / 2 ≤ 2 * Y := by linarith
  have hDpos : (0 : ℝ) < 3 * T / (2 * Y) := hD_pos561 hT hY
  have hDle : 3 * T / (2 * Y) ≤ 2 * (3 * T / (2 * Y)) := by linarith
  have hcd : T / (6 * Y) ≤ 6 * T / Y := by
    rw [div_le_div_iff₀ (by positivity : (0:ℝ) < 6 * Y) (by linarith : (0:ℝ) < Y)]
    nlinarith
  -- `M` is nonnegative
  have hM : 0 ≤ M := by
    have h := hfam (T / (6 * Y)) (le_refl _) hcd
    have hnn : (0:ℝ) ≤ ∫ y in (Y / 2)..(3 * Y),
        ‖∑ m ∈ ((fun (Y : ℝ) => Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊) Y).filter (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y * (1 + (T / (6 * Y)))), g m‖ ^ 2 :=
      intervalIntegral.integral_nonneg (by linarith) (fun y _ => by positivity)
    linarith
  -- almost surely `y + T/2` is not an integer
  have haeP : ∀ᵐ p ∂(volume.prod volume : Measure (ℝ × ℝ)), ∀ n : ℤ, p.1 + T / 2 ≠ (n : ℝ) := by
    rw [MeasureTheory.ae_all_iff]
    intro n
    have hzero : (volume.prod volume : Measure (ℝ × ℝ))
        {p : ℝ × ℝ | p.1 = (n:ℝ) - T / 2} = 0 := by
      have hset : {p : ℝ × ℝ | p.1 = (n:ℝ) - T / 2}
          = ({(n:ℝ) - T / 2} : Set ℝ) ×ˢ (Set.univ : Set ℝ) := by
        ext p
        simp
      rw [hset, Measure.prod_prod, measure_singleton]
      simp
    rw [MeasureTheory.measure_eq_zero_iff_ae_notMem] at hzero
    filter_upwards [hzero] with p hp hcon
    exact hp (show p.1 = (n:ℝ) - T / 2 by linarith)
  -- the rectangle
  have hrect : MeasurableSet (Set.uIoc (Y - T / 2) (2 * Y) ×ˢ
      Set.uIoc (3 * T / (2 * Y)) (2 * (3 * T / (2 * Y)))) :=
    measurableSet_uIoc.prod measurableSet_uIoc
  -- the almost everywhere two term comparison
  have hpt : ∀ᵐ p ∂(volume.prod volume : Measure (ℝ × ℝ)),
      p ∈ (Set.uIoc (Y - T / 2) (2 * Y) ×ˢ
        Set.uIoc (3 * T / (2 * Y)) (2 * (3 * T / (2 * Y)))) →
      ‖∑ m ∈ ((fun (Y : ℝ) => Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊) Y).filter
          (fun m : ℕ => p.1 ≤ (m : ℝ) ∧ (m : ℝ) ≤ p.1 + T / 2), g m‖ ^ 2 ≤
        2 * ‖∑ m ∈ ((fun (Y : ℝ) => Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊) Y).filter
          (fun m : ℕ => p.1 ≤ (m : ℝ) ∧ (m : ℝ) ≤ p.1 * (1 + p.2)), g m‖ ^ 2
        + 2 * ‖∑ m ∈ ((fun (Y : ℝ) => Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊) Y).filter
          (fun m : ℕ => (p.1 + T / 2) ≤ (m : ℝ) ∧ (m : ℝ) ≤ p.1 * (1 + p.2)), g m‖ ^ 2 := by
    filter_upwards [haeP] with p hint hp
    rw [Set.mem_prod] at hp
    obtain ⟨hp1, hp2⟩ := hp
    rw [Set.uIoc_of_le hab] at hp1
    rw [Set.uIoc_of_le hDle] at hp2
    have hy1 : Y / 2 ≤ p.1 := by linarith [hp1.1]
    have hypos : 0 < p.1 := by linarith
    have hzp : 3 * T / (2 * Y) ≤ p.2 := le_of_lt hp2.1
    exact window_two_term561 hT hypos hint (hshift561 hT hTY hy1 hzp) g
  -- integrability of the three integrands on the rectangle
  have hIS : IntegrableOn (fun p : ℝ × ℝ =>
      ‖∑ m ∈ ((fun (Y : ℝ) => Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊) Y).filter
        (fun m : ℕ => p.1 ≤ (m : ℝ) ∧ (m : ℝ) ≤ p.1 + T / 2), g m‖ ^ 2)
      (Set.uIoc (Y - T / 2) (2 * Y) ×ˢ
        Set.uIoc (3 * T / (2 * Y)) (2 * (3 * T / (2 * Y)))) (volume.prod volume) :=
    integrableOn_S2d561 Y T g _ _ _ _
  have hIA : IntegrableOn (fun p : ℝ × ℝ =>
      ‖∑ m ∈ ((fun (Y : ℝ) => Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊) Y).filter
        (fun m : ℕ => p.1 ≤ (m : ℝ) ∧ (m : ℝ) ≤ p.1 * (1 + p.2)), g m‖ ^ 2)
      (Set.uIoc (Y - T / 2) (2 * Y) ×ˢ
        Set.uIoc (3 * T / (2 * Y)) (2 * (3 * T / (2 * Y)))) (volume.prod volume) := by
    simpa using integrableOn_gen2d561 Y 0 g (Y - T / 2) (2 * Y)
      (3 * T / (2 * Y)) (2 * (3 * T / (2 * Y)))
  have hIB : IntegrableOn (fun p : ℝ × ℝ =>
      ‖∑ m ∈ ((fun (Y : ℝ) => Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊) Y).filter
        (fun m : ℕ => (p.1 + T / 2) ≤ (m : ℝ) ∧ (m : ℝ) ≤ p.1 * (1 + p.2)), g m‖ ^ 2)
      (Set.uIoc (Y - T / 2) (2 * Y) ×ˢ
        Set.uIoc (3 * T / (2 * Y)) (2 * (3 * T / (2 * Y)))) (volume.prod volume) :=
    integrableOn_B2d561 Y T g _ _ _ _
  have hsum : IntegrableOn (fun p : ℝ × ℝ =>
      2 * ‖∑ m ∈ ((fun (Y : ℝ) => Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊) Y).filter
          (fun m : ℕ => p.1 ≤ (m : ℝ) ∧ (m : ℝ) ≤ p.1 * (1 + p.2)), g m‖ ^ 2
      + 2 * ‖∑ m ∈ ((fun (Y : ℝ) => Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊) Y).filter
          (fun m : ℕ => (p.1 + T / 2) ≤ (m : ℝ) ∧ (m : ℝ) ≤ p.1 * (1 + p.2)), g m‖ ^ 2)
      (Set.uIoc (Y - T / 2) (2 * Y) ×ˢ
        Set.uIoc (3 * T / (2 * Y)) (2 * (3 * T / (2 * Y)))) (volume.prod volume) :=
    (hIA.const_mul 2).add (hIB.const_mul 2)
  have hcmp := MeasureTheory.setIntegral_mono_on_ae hIS hsum hrect hpt
  -- the left side as a rectangle integral
  have hleft : (3 * T / (2 * Y)) * (∫ y in (Y - T / 2)..(2 * Y),
      ‖∑ m ∈ ((fun (Y : ℝ) => Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊) Y).filter
        (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + T / 2), g m‖ ^ 2)
      = ∫ p in (Set.uIoc (Y - T / 2) (2 * Y) ×ˢ
          Set.uIoc (3 * T / (2 * Y)) (2 * (3 * T / (2 * Y)))),
          ‖∑ m ∈ ((fun (Y : ℝ) => Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊) Y).filter
            (fun m : ℕ => p.1 ≤ (m : ℝ) ∧ (m : ℝ) ≤ p.1 + T / 2), g m‖ ^ 2 := by
    rw [integral_rect_prod561 _ hab hDle hIS]
    have hinner : ∀ y : ℝ, (∫ z in (3 * T / (2 * Y))..(2 * (3 * T / (2 * Y))),
        ‖∑ m ∈ ((fun (Y : ℝ) => Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊) Y).filter
          (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + T / 2), g m‖ ^ 2)
        = (3 * T / (2 * Y)) *
          ‖∑ m ∈ ((fun (Y : ℝ) => Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊) Y).filter
            (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + T / 2), g m‖ ^ 2 := by
      intro y
      rw [intervalIntegral.integral_const]
      have h2D : 2 * (3 * T / (2 * Y)) - 3 * T / (2 * Y) = 3 * T / (2 * Y) := by ring
      rw [h2D, smul_eq_mul]
    simp only [hinner]
    rw [intervalIntegral.integral_const_mul]
  have hdist : (∫ p in (Set.uIoc (Y - T / 2) (2 * Y) ×ˢ
        Set.uIoc (3 * T / (2 * Y)) (2 * (3 * T / (2 * Y)))),
        (2 * ‖∑ m ∈ ((fun (Y : ℝ) => Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊) Y).filter
            (fun m : ℕ => p.1 ≤ (m : ℝ) ∧ (m : ℝ) ≤ p.1 * (1 + p.2)), g m‖ ^ 2
          + 2 * ‖∑ m ∈ ((fun (Y : ℝ) => Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊) Y).filter
            (fun m : ℕ => (p.1 + T / 2) ≤ (m : ℝ) ∧ (m : ℝ) ≤ p.1 * (1 + p.2)), g m‖ ^ 2))
      = 2 * (∫ p in (Set.uIoc (Y - T / 2) (2 * Y) ×ˢ
          Set.uIoc (3 * T / (2 * Y)) (2 * (3 * T / (2 * Y)))),
          ‖∑ m ∈ ((fun (Y : ℝ) => Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊) Y).filter
            (fun m : ℕ => p.1 ≤ (m : ℝ) ∧ (m : ℝ) ≤ p.1 * (1 + p.2)), g m‖ ^ 2)
        + 2 * (∫ p in (Set.uIoc (Y - T / 2) (2 * Y) ×ˢ
          Set.uIoc (3 * T / (2 * Y)) (2 * (3 * T / (2 * Y)))),
          ‖∑ m ∈ ((fun (Y : ℝ) => Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊) Y).filter
            (fun m : ℕ => (p.1 + T / 2) ≤ (m : ℝ) ∧ (m : ℝ) ≤ p.1 * (1 + p.2)), g m‖ ^ 2) := by
    have h1 := MeasureTheory.integral_add (μ := (volume.prod volume).restrict
      (Set.uIoc (Y - T / 2) (2 * Y) ×ˢ
        Set.uIoc (3 * T / (2 * Y)) (2 * (3 * T / (2 * Y)))))
      (hIA.const_mul 2) (hIB.const_mul 2)
    have h2 := MeasureTheory.integral_const_mul (μ := (volume.prod volume).restrict
      (Set.uIoc (Y - T / 2) (2 * Y) ×ˢ
        Set.uIoc (3 * T / (2 * Y)) (2 * (3 * T / (2 * Y))))) 2
      (fun p : ℝ × ℝ => ‖∑ m ∈ ((fun (Y : ℝ) => Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊) Y).filter
        (fun m : ℕ => p.1 ≤ (m : ℝ) ∧ (m : ℝ) ≤ p.1 * (1 + p.2)), g m‖ ^ 2)
    have h3 := MeasureTheory.integral_const_mul (μ := (volume.prod volume).restrict
      (Set.uIoc (Y - T / 2) (2 * Y) ×ˢ
        Set.uIoc (3 * T / (2 * Y)) (2 * (3 * T / (2 * Y))))) 2
      (fun p : ℝ × ℝ => ‖∑ m ∈ ((fun (Y : ℝ) => Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊) Y).filter
        (fun m : ℕ => (p.1 + T / 2) ≤ (m : ℝ) ∧ (m : ℝ) ≤ p.1 * (1 + p.2)), g m‖ ^ 2)
    refine h1.trans ?_
    rw [h2, h3]
    rfl
  -- the two rectangle bounds
  have hTA : (∫ p in (Set.uIoc (Y - T / 2) (2 * Y) ×ˢ
        Set.uIoc (3 * T / (2 * Y)) (2 * (3 * T / (2 * Y)))),
        ‖∑ m ∈ ((fun (Y : ℝ) => Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊) Y).filter
          (fun m : ℕ => p.1 ≤ (m : ℝ) ∧ (m : ℝ) ≤ p.1 * (1 + p.2)), g m‖ ^ 2) ≤ M * (3 * T / (2 * Y)) := by
    rw [integral_rect_prod561 _ hab hDle hIA]
    exact saffari_T1_561 Y T hY hT hTY g M hfam
  have hTB : (∫ p in (Set.uIoc (Y - T / 2) (2 * Y) ×ˢ
        Set.uIoc (3 * T / (2 * Y)) (2 * (3 * T / (2 * Y)))),
        ‖∑ m ∈ ((fun (Y : ℝ) => Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊) Y).filter
          (fun m : ℕ => (p.1 + T / 2) ≤ (m : ℝ) ∧ (m : ℝ) ≤ p.1 * (1 + p.2)), g m‖ ^ 2)
      ≤ 2 * M * (6 * T / Y - T / (6 * Y)) := by
    rw [integral_rect_prod561 _ hab hDle hIB]
    exact saffari_T2_561 Y T hY hT hTY g M hfam
  -- assemble
  have hkey : (3 * T / (2 * Y)) * (∫ y in (Y - T / 2)..(2 * Y),
      ‖∑ m ∈ ((fun (Y : ℝ) => Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊) Y).filter
        (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + T / 2), g m‖ ^ 2)
      ≤ 2 * (M * (3 * T / (2 * Y))) + 2 * (2 * M * (6 * T / Y - T / (6 * Y))) := by
    rw [hleft]
    calc (∫ p in (Set.uIoc (Y - T / 2) (2 * Y) ×ˢ
          Set.uIoc (3 * T / (2 * Y)) (2 * (3 * T / (2 * Y)))),
          ‖∑ m ∈ ((fun (Y : ℝ) => Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊) Y).filter
            (fun m : ℕ => p.1 ≤ (m : ℝ) ∧ (m : ℝ) ≤ p.1 + T / 2), g m‖ ^ 2)
        ≤ ∫ p in (Set.uIoc (Y - T / 2) (2 * Y) ×ˢ
          Set.uIoc (3 * T / (2 * Y)) (2 * (3 * T / (2 * Y)))),
            (2 * ‖∑ m ∈ ((fun (Y : ℝ) => Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊) Y).filter
              (fun m : ℕ => p.1 ≤ (m : ℝ) ∧ (m : ℝ) ≤ p.1 * (1 + p.2)), g m‖ ^ 2
            + 2 * ‖∑ m ∈ ((fun (Y : ℝ) => Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊) Y).filter
              (fun m : ℕ => (p.1 + T / 2) ≤ (m : ℝ) ∧ (m : ℝ) ≤ p.1 * (1 + p.2)), g m‖ ^ 2) := hcmp
      _ = 2 * (∫ p in (Set.uIoc (Y - T / 2) (2 * Y) ×ˢ
            Set.uIoc (3 * T / (2 * Y)) (2 * (3 * T / (2 * Y)))),
            ‖∑ m ∈ ((fun (Y : ℝ) => Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊) Y).filter
              (fun m : ℕ => p.1 ≤ (m : ℝ) ∧ (m : ℝ) ≤ p.1 * (1 + p.2)), g m‖ ^ 2)
          + 2 * (∫ p in (Set.uIoc (Y - T / 2) (2 * Y) ×ˢ
            Set.uIoc (3 * T / (2 * Y)) (2 * (3 * T / (2 * Y)))),
            ‖∑ m ∈ ((fun (Y : ℝ) => Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊) Y).filter
              (fun m : ℕ => (p.1 + T / 2) ≤ (m : ℝ) ∧ (m : ℝ) ≤ p.1 * (1 + p.2)), g m‖ ^ 2) := hdist
      _ ≤ 2 * (M * (3 * T / (2 * Y))) + 2 * (2 * M * (6 * T / Y - T / (6 * Y))) := by
          linarith [hTA, hTB]
  -- the tail
  have htail : (∫ y in (2 * Y)..(3 * Y - T / 4),
      ‖∑ m ∈ ((fun (Y : ℝ) => Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊) Y).filter (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + T / 2), g m‖ ^ 2)
      = 0 := by
    apply intervalIntegral.integral_zero_ae
    filter_upwards with y hy
    have hy2 : 2 * Y < y := by
      rw [Set.uIoc_of_le (by linarith : (2:ℝ) * Y ≤ 3 * Y - T / 4)] at hy
      exact hy.1
    have hz : (∑ m ∈ ((fun (Y : ℝ) => Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊) Y).filter (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + T / 2),
        g m) = 0 := by
      refine Finset.sum_eq_zero (fun m hm => ?_)
      rw [Finset.mem_filter] at hm
      obtain ⟨hms, hp1, -⟩ := hm
      have h1 : (m : ℝ) ≤ 2 * Y := by
        have h2 : m ≤ ⌊2 * Y⌋₊ := (Finset.mem_Ioc.mp hms).2
        have h3 : (⌊2 * Y⌋₊ : ℝ) ≤ 2 * Y := Nat.floor_le (by linarith)
        exact (Nat.cast_le.mpr h2).trans h3
      linarith
    rw [hz]
    simp
  -- finish
  have hsplit : (∫ y in (Y - T / 2)..(3 * Y - T / 4),
      ‖∑ m ∈ ((fun (Y : ℝ) => Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊) Y).filter (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + T / 2), g m‖ ^ 2)
      = ∫ y in (Y - T / 2)..(2 * Y),
        ‖∑ m ∈ ((fun (Y : ℝ) => Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊) Y).filter
          (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + T / 2), g m‖ ^ 2 := by
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_fixed561 Y T (Y - T / 2) (2 * Y) g)
      (intervalIntegrable_fixed561 Y T (2 * Y) (3 * Y - T / 4) g)]
    rw [htail, add_zero]
  rw [hsplit]
  have hbound : (∫ y in (Y - T / 2)..(2 * Y),
      ‖∑ m ∈ ((fun (Y : ℝ) => Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊) Y).filter
        (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + T / 2), g m‖ ^ 2) ≤ (158 / 9) * M := by
    have h1 : (3 * T / (2 * Y)) * (∫ y in (Y - T / 2)..(2 * Y),
        ‖∑ m ∈ ((fun (Y : ℝ) => Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊) Y).filter
          (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + T / 2), g m‖ ^ 2)
        ≤ (3 * T / (2 * Y)) * ((158 / 9) * M) := by
      refine hkey.trans ?_
      have hDval : (3 * T / (2 * Y)) * (158 / 9) = 2 * (3 * T / (2 * Y)) + 2 * (2 * (6 * T / Y - T / (6 * Y))) := by
        field_simp
        ring
      have hz1z0 : 2 * (6 * T / Y - T / (6 * Y)) = 2 * (35 * T / (6 * Y)) := by ring
      nlinarith [hDval, hz1z0]
    exact le_of_mul_le_mul_left h1 hDpos
  nlinarith [hbound, hM]

end StageN


section StageN2

private lemma saffari_mid561 (Y T : ℝ) (hY : 1 ≤ Y) (hT : 0 < T) (hTY : T ≤ Y)
    (g : ℕ → ℂ) :
    (∫ y in (Y - T / 2)..(3 * Y - T / 4),
      ‖∑ m ∈ ((fun (Y : ℝ) => Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊) Y).filter (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + T / 2), g m‖ ^ 2)
      ≤ (2 / (3 * T / (2 * Y))) *
        ((∫ p in (Set.uIoc (Y - T / 2) (2 * Y) ×ˢ
            Set.uIoc (3 * T / (2 * Y)) (2 * (3 * T / (2 * Y)))),
            ‖∑ m ∈ ((fun (Y : ℝ) => Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊) Y).filter
              (fun m : ℕ => p.1 ≤ (m : ℝ) ∧ (m : ℝ) ≤ p.1 * (1 + p.2)), g m‖ ^ 2)
          + (∫ p in (Set.uIoc (Y - T / 2) (2 * Y) ×ˢ
            Set.uIoc (3 * T / (2 * Y)) (2 * (3 * T / (2 * Y)))),
            ‖∑ m ∈ ((fun (Y : ℝ) => Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊) Y).filter
              (fun m : ℕ => (p.1 + T / 2) ≤ (m : ℝ) ∧ (m : ℝ) ≤ p.1 * (1 + p.2)), g m‖ ^ 2)) := by
  have hYpos : (0 : ℝ) < Y := by linarith
  have hab : Y - T / 2 ≤ 2 * Y := by linarith
  have hDpos : (0 : ℝ) < 3 * T / (2 * Y) := hD_pos561 hT hY
  have hDle : 3 * T / (2 * Y) ≤ 2 * (3 * T / (2 * Y)) := by linarith
  have hcd : T / (6 * Y) ≤ 6 * T / Y := by
    rw [div_le_div_iff₀ (by positivity : (0:ℝ) < 6 * Y) (by linarith : (0:ℝ) < Y)]
    nlinarith
  -- almost surely `y + T/2` is not an integer
  have haeP : ∀ᵐ p ∂(volume.prod volume : Measure (ℝ × ℝ)), ∀ n : ℤ, p.1 + T / 2 ≠ (n : ℝ) := by
    rw [MeasureTheory.ae_all_iff]
    intro n
    have hzero : (volume.prod volume : Measure (ℝ × ℝ))
        {p : ℝ × ℝ | p.1 = (n:ℝ) - T / 2} = 0 := by
      have hset : {p : ℝ × ℝ | p.1 = (n:ℝ) - T / 2}
          = ({(n:ℝ) - T / 2} : Set ℝ) ×ˢ (Set.univ : Set ℝ) := by
        ext p
        simp
      rw [hset, Measure.prod_prod, measure_singleton]
      simp
    rw [MeasureTheory.measure_eq_zero_iff_ae_notMem] at hzero
    filter_upwards [hzero] with p hp hcon
    exact hp (show p.1 = (n:ℝ) - T / 2 by linarith)
  -- the rectangle
  have hrect : MeasurableSet (Set.uIoc (Y - T / 2) (2 * Y) ×ˢ
      Set.uIoc (3 * T / (2 * Y)) (2 * (3 * T / (2 * Y)))) :=
    measurableSet_uIoc.prod measurableSet_uIoc
  -- the almost everywhere two term comparison
  have hpt : ∀ᵐ p ∂(volume.prod volume : Measure (ℝ × ℝ)),
      p ∈ (Set.uIoc (Y - T / 2) (2 * Y) ×ˢ
        Set.uIoc (3 * T / (2 * Y)) (2 * (3 * T / (2 * Y)))) →
      ‖∑ m ∈ ((fun (Y : ℝ) => Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊) Y).filter
          (fun m : ℕ => p.1 ≤ (m : ℝ) ∧ (m : ℝ) ≤ p.1 + T / 2), g m‖ ^ 2 ≤
        2 * ‖∑ m ∈ ((fun (Y : ℝ) => Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊) Y).filter
          (fun m : ℕ => p.1 ≤ (m : ℝ) ∧ (m : ℝ) ≤ p.1 * (1 + p.2)), g m‖ ^ 2
        + 2 * ‖∑ m ∈ ((fun (Y : ℝ) => Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊) Y).filter
          (fun m : ℕ => (p.1 + T / 2) ≤ (m : ℝ) ∧ (m : ℝ) ≤ p.1 * (1 + p.2)), g m‖ ^ 2 := by
    filter_upwards [haeP] with p hint hp
    rw [Set.mem_prod] at hp
    obtain ⟨hp1, hp2⟩ := hp
    rw [Set.uIoc_of_le hab] at hp1
    rw [Set.uIoc_of_le hDle] at hp2
    have hy1 : Y / 2 ≤ p.1 := by linarith [hp1.1]
    have hypos : 0 < p.1 := by linarith
    have hzp : 3 * T / (2 * Y) ≤ p.2 := le_of_lt hp2.1
    exact window_two_term561 hT hypos hint (hshift561 hT hTY hy1 hzp) g
  -- integrability of the three integrands on the rectangle
  have hIS : IntegrableOn (fun p : ℝ × ℝ =>
      ‖∑ m ∈ ((fun (Y : ℝ) => Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊) Y).filter
        (fun m : ℕ => p.1 ≤ (m : ℝ) ∧ (m : ℝ) ≤ p.1 + T / 2), g m‖ ^ 2)
      (Set.uIoc (Y - T / 2) (2 * Y) ×ˢ
        Set.uIoc (3 * T / (2 * Y)) (2 * (3 * T / (2 * Y)))) (volume.prod volume) :=
    integrableOn_S2d561 Y T g _ _ _ _
  have hIA : IntegrableOn (fun p : ℝ × ℝ =>
      ‖∑ m ∈ ((fun (Y : ℝ) => Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊) Y).filter
        (fun m : ℕ => p.1 ≤ (m : ℝ) ∧ (m : ℝ) ≤ p.1 * (1 + p.2)), g m‖ ^ 2)
      (Set.uIoc (Y - T / 2) (2 * Y) ×ˢ
        Set.uIoc (3 * T / (2 * Y)) (2 * (3 * T / (2 * Y)))) (volume.prod volume) := by
    simpa using integrableOn_gen2d561 Y 0 g (Y - T / 2) (2 * Y)
      (3 * T / (2 * Y)) (2 * (3 * T / (2 * Y)))
  have hIB : IntegrableOn (fun p : ℝ × ℝ =>
      ‖∑ m ∈ ((fun (Y : ℝ) => Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊) Y).filter
        (fun m : ℕ => (p.1 + T / 2) ≤ (m : ℝ) ∧ (m : ℝ) ≤ p.1 * (1 + p.2)), g m‖ ^ 2)
      (Set.uIoc (Y - T / 2) (2 * Y) ×ˢ
        Set.uIoc (3 * T / (2 * Y)) (2 * (3 * T / (2 * Y)))) (volume.prod volume) :=
    integrableOn_B2d561 Y T g _ _ _ _
  have hsum : IntegrableOn (fun p : ℝ × ℝ =>
      2 * ‖∑ m ∈ ((fun (Y : ℝ) => Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊) Y).filter
          (fun m : ℕ => p.1 ≤ (m : ℝ) ∧ (m : ℝ) ≤ p.1 * (1 + p.2)), g m‖ ^ 2
      + 2 * ‖∑ m ∈ ((fun (Y : ℝ) => Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊) Y).filter
          (fun m : ℕ => (p.1 + T / 2) ≤ (m : ℝ) ∧ (m : ℝ) ≤ p.1 * (1 + p.2)), g m‖ ^ 2)
      (Set.uIoc (Y - T / 2) (2 * Y) ×ˢ
        Set.uIoc (3 * T / (2 * Y)) (2 * (3 * T / (2 * Y)))) (volume.prod volume) :=
    (hIA.const_mul 2).add (hIB.const_mul 2)
  have hcmp := MeasureTheory.setIntegral_mono_on_ae hIS hsum hrect hpt
  -- the left side as a rectangle integral
  have hleft : (3 * T / (2 * Y)) * (∫ y in (Y - T / 2)..(2 * Y),
      ‖∑ m ∈ ((fun (Y : ℝ) => Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊) Y).filter
        (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + T / 2), g m‖ ^ 2)
      = ∫ p in (Set.uIoc (Y - T / 2) (2 * Y) ×ˢ
          Set.uIoc (3 * T / (2 * Y)) (2 * (3 * T / (2 * Y)))),
          ‖∑ m ∈ ((fun (Y : ℝ) => Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊) Y).filter
            (fun m : ℕ => p.1 ≤ (m : ℝ) ∧ (m : ℝ) ≤ p.1 + T / 2), g m‖ ^ 2 := by
    rw [integral_rect_prod561 _ hab hDle hIS]
    have hinner : ∀ y : ℝ, (∫ z in (3 * T / (2 * Y))..(2 * (3 * T / (2 * Y))),
        ‖∑ m ∈ ((fun (Y : ℝ) => Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊) Y).filter
          (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + T / 2), g m‖ ^ 2)
        = (3 * T / (2 * Y)) *
          ‖∑ m ∈ ((fun (Y : ℝ) => Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊) Y).filter
            (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + T / 2), g m‖ ^ 2 := by
      intro y
      rw [intervalIntegral.integral_const]
      have h2D : 2 * (3 * T / (2 * Y)) - 3 * T / (2 * Y) = 3 * T / (2 * Y) := by ring
      rw [h2D, smul_eq_mul]
    simp only [hinner]
    rw [intervalIntegral.integral_const_mul]
  have hdist : (∫ p in (Set.uIoc (Y - T / 2) (2 * Y) ×ˢ
        Set.uIoc (3 * T / (2 * Y)) (2 * (3 * T / (2 * Y)))),
        (2 * ‖∑ m ∈ ((fun (Y : ℝ) => Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊) Y).filter
            (fun m : ℕ => p.1 ≤ (m : ℝ) ∧ (m : ℝ) ≤ p.1 * (1 + p.2)), g m‖ ^ 2
          + 2 * ‖∑ m ∈ ((fun (Y : ℝ) => Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊) Y).filter
            (fun m : ℕ => (p.1 + T / 2) ≤ (m : ℝ) ∧ (m : ℝ) ≤ p.1 * (1 + p.2)), g m‖ ^ 2))
      = 2 * (∫ p in (Set.uIoc (Y - T / 2) (2 * Y) ×ˢ
          Set.uIoc (3 * T / (2 * Y)) (2 * (3 * T / (2 * Y)))),
          ‖∑ m ∈ ((fun (Y : ℝ) => Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊) Y).filter
            (fun m : ℕ => p.1 ≤ (m : ℝ) ∧ (m : ℝ) ≤ p.1 * (1 + p.2)), g m‖ ^ 2)
        + 2 * (∫ p in (Set.uIoc (Y - T / 2) (2 * Y) ×ˢ
          Set.uIoc (3 * T / (2 * Y)) (2 * (3 * T / (2 * Y)))),
          ‖∑ m ∈ ((fun (Y : ℝ) => Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊) Y).filter
            (fun m : ℕ => (p.1 + T / 2) ≤ (m : ℝ) ∧ (m : ℝ) ≤ p.1 * (1 + p.2)), g m‖ ^ 2) := by
    have h1 := MeasureTheory.integral_add (μ := (volume.prod volume).restrict
      (Set.uIoc (Y - T / 2) (2 * Y) ×ˢ
        Set.uIoc (3 * T / (2 * Y)) (2 * (3 * T / (2 * Y)))))
      (hIA.const_mul 2) (hIB.const_mul 2)
    have h2 := MeasureTheory.integral_const_mul (μ := (volume.prod volume).restrict
      (Set.uIoc (Y - T / 2) (2 * Y) ×ˢ
        Set.uIoc (3 * T / (2 * Y)) (2 * (3 * T / (2 * Y))))) 2
      (fun p : ℝ × ℝ => ‖∑ m ∈ ((fun (Y : ℝ) => Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊) Y).filter
        (fun m : ℕ => p.1 ≤ (m : ℝ) ∧ (m : ℝ) ≤ p.1 * (1 + p.2)), g m‖ ^ 2)
    have h3 := MeasureTheory.integral_const_mul (μ := (volume.prod volume).restrict
      (Set.uIoc (Y - T / 2) (2 * Y) ×ˢ
        Set.uIoc (3 * T / (2 * Y)) (2 * (3 * T / (2 * Y))))) 2
      (fun p : ℝ × ℝ => ‖∑ m ∈ ((fun (Y : ℝ) => Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊) Y).filter
        (fun m : ℕ => (p.1 + T / 2) ≤ (m : ℝ) ∧ (m : ℝ) ≤ p.1 * (1 + p.2)), g m‖ ^ 2)
    refine h1.trans ?_
    rw [h2, h3]
    rfl
  -- the tail
  have htail : (∫ y in (2 * Y)..(3 * Y - T / 4),
      ‖∑ m ∈ ((fun (Y : ℝ) => Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊) Y).filter (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + T / 2), g m‖ ^ 2)
      = 0 := by
    apply intervalIntegral.integral_zero_ae
    filter_upwards with y hy
    have hy2 : 2 * Y < y := by
      rw [Set.uIoc_of_le (by linarith : (2:ℝ) * Y ≤ 3 * Y - T / 4)] at hy
      exact hy.1
    have hz : (∑ m ∈ ((fun (Y : ℝ) => Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊) Y).filter (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + T / 2),
        g m) = 0 := by
      refine Finset.sum_eq_zero (fun m hm => ?_)
      rw [Finset.mem_filter] at hm
      obtain ⟨hms, hp1, -⟩ := hm
      have h1 : (m : ℝ) ≤ 2 * Y := by
        have h2 : m ≤ ⌊2 * Y⌋₊ := (Finset.mem_Ioc.mp hms).2
        have h3 : (⌊2 * Y⌋₊ : ℝ) ≤ 2 * Y := Nat.floor_le (by linarith)
        exact (Nat.cast_le.mpr h2).trans h3
      linarith
    rw [hz]
    simp
  have hsplit : (∫ y in (Y - T / 2)..(3 * Y - T / 4),
      ‖∑ m ∈ ((fun (Y : ℝ) => Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊) Y).filter (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + T / 2), g m‖ ^ 2)
      = ∫ y in (Y - T / 2)..(2 * Y),
        ‖∑ m ∈ ((fun (Y : ℝ) => Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊) Y).filter
          (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + T / 2), g m‖ ^ 2 := by
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_fixed561 Y T (Y - T / 2) (2 * Y) g)
      (intervalIntegrable_fixed561 Y T (2 * Y) (3 * Y - T / 4) g)]
    rw [htail, add_zero]

  rw [hsplit]
  have hkey : (3 * T / (2 * Y)) * (∫ y in (Y - T / 2)..(2 * Y),
      ‖∑ m ∈ ((fun (Y : ℝ) => Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊) Y).filter
        (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + T / 2), g m‖ ^ 2)
      ≤ 2 * (∫ p in (Set.uIoc (Y - T / 2) (2 * Y) ×ˢ
            Set.uIoc (3 * T / (2 * Y)) (2 * (3 * T / (2 * Y)))),
          ‖∑ m ∈ ((fun (Y : ℝ) => Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊) Y).filter
            (fun m : ℕ => p.1 ≤ (m : ℝ) ∧ (m : ℝ) ≤ p.1 * (1 + p.2)), g m‖ ^ 2)
        + 2 * (∫ p in (Set.uIoc (Y - T / 2) (2 * Y) ×ˢ
            Set.uIoc (3 * T / (2 * Y)) (2 * (3 * T / (2 * Y)))),
          ‖∑ m ∈ ((fun (Y : ℝ) => Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊) Y).filter
            (fun m : ℕ => (p.1 + T / 2) ≤ (m : ℝ) ∧ (m : ℝ) ≤ p.1 * (1 + p.2)), g m‖ ^ 2) := by
    have hstep : (∫ p in (Set.uIoc (Y - T / 2) (2 * Y) ×ˢ
          Set.uIoc (3 * T / (2 * Y)) (2 * (3 * T / (2 * Y)))),
          ‖∑ m ∈ ((fun (Y : ℝ) => Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊) Y).filter
            (fun m : ℕ => p.1 ≤ (m : ℝ) ∧ (m : ℝ) ≤ p.1 + T / 2), g m‖ ^ 2)
        ≤ 2 * (∫ p in (Set.uIoc (Y - T / 2) (2 * Y) ×ˢ
            Set.uIoc (3 * T / (2 * Y)) (2 * (3 * T / (2 * Y)))),
            ‖∑ m ∈ ((fun (Y : ℝ) => Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊) Y).filter
              (fun m : ℕ => p.1 ≤ (m : ℝ) ∧ (m : ℝ) ≤ p.1 * (1 + p.2)), g m‖ ^ 2)
          + 2 * (∫ p in (Set.uIoc (Y - T / 2) (2 * Y) ×ˢ
            Set.uIoc (3 * T / (2 * Y)) (2 * (3 * T / (2 * Y)))),
            ‖∑ m ∈ ((fun (Y : ℝ) => Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊) Y).filter
              (fun m : ℕ => (p.1 + T / 2) ≤ (m : ℝ) ∧ (m : ℝ) ≤ p.1 * (1 + p.2)), g m‖ ^ 2) :=
      hcmp.trans hdist.le
    calc (3 * T / (2 * Y)) * (∫ y in (Y - T / 2)..(2 * Y),
          ‖∑ m ∈ ((fun (Y : ℝ) => Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊) Y).filter
            (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + T / 2), g m‖ ^ 2)
        = ∫ p in (Set.uIoc (Y - T / 2) (2 * Y) ×ˢ
            Set.uIoc (3 * T / (2 * Y)) (2 * (3 * T / (2 * Y)))),
            ‖∑ m ∈ ((fun (Y : ℝ) => Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊) Y).filter
              (fun m : ℕ => p.1 ≤ (m : ℝ) ∧ (m : ℝ) ≤ p.1 + T / 2), g m‖ ^ 2 := hleft
      _ ≤ 2 * (∫ p in (Set.uIoc (Y - T / 2) (2 * Y) ×ˢ
            Set.uIoc (3 * T / (2 * Y)) (2 * (3 * T / (2 * Y)))),
            ‖∑ m ∈ ((fun (Y : ℝ) => Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊) Y).filter
              (fun m : ℕ => p.1 ≤ (m : ℝ) ∧ (m : ℝ) ≤ p.1 * (1 + p.2)), g m‖ ^ 2)
          + 2 * (∫ p in (Set.uIoc (Y - T / 2) (2 * Y) ×ˢ
            Set.uIoc (3 * T / (2 * Y)) (2 * (3 * T / (2 * Y)))),
            ‖∑ m ∈ ((fun (Y : ℝ) => Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊) Y).filter
              (fun m : ℕ => (p.1 + T / 2) ≤ (m : ℝ) ∧ (m : ℝ) ≤ p.1 * (1 + p.2)), g m‖ ^ 2) := hstep
  have hfin : (3 * T / (2 * Y)) * (∫ y in (Y - T / 2)..(2 * Y),
      ‖∑ m ∈ ((fun (Y : ℝ) => Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊) Y).filter
        (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + T / 2), g m‖ ^ 2)
      ≤ (3 * T / (2 * Y)) * ((2 / (3 * T / (2 * Y))) *
        ((∫ p in (Set.uIoc (Y - T / 2) (2 * Y) ×ˢ
            Set.uIoc (3 * T / (2 * Y)) (2 * (3 * T / (2 * Y)))),
            ‖∑ m ∈ ((fun (Y : ℝ) => Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊) Y).filter
              (fun m : ℕ => p.1 ≤ (m : ℝ) ∧ (m : ℝ) ≤ p.1 * (1 + p.2)), g m‖ ^ 2)
          + (∫ p in (Set.uIoc (Y - T / 2) (2 * Y) ×ˢ
            Set.uIoc (3 * T / (2 * Y)) (2 * (3 * T / (2 * Y)))),
            ‖∑ m ∈ ((fun (Y : ℝ) => Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊) Y).filter
              (fun m : ℕ => (p.1 + T / 2) ≤ (m : ℝ) ∧ (m : ℝ) ≤ p.1 * (1 + p.2)), g m‖ ^ 2))) := by
    have hDA : (3 * T / (2 * Y)) * (2 / (3 * T / (2 * Y))) = 2 := by field_simp
    rw [← mul_assoc, hDA]
    linarith [hkey]
  exact le_of_mul_le_mul_left hfin hDpos


end StageN2

section StageN3

/-- The `A` rectangle integral is bounded by the `z`-integral of the family moment. -/
private lemma saffari_T1mid561 (Y T : ℝ) (hY : 1 ≤ Y) (hT : 0 < T) (hTY : T ≤ Y)
    (g : ℕ → ℂ) :
    (∫ p in (Set.uIoc (Y - T / 2) (2 * Y) ×ˢ
        Set.uIoc (3 * T / (2 * Y)) (2 * (3 * T / (2 * Y)))),
        ‖∑ m ∈ ((fun (Y : ℝ) => Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊) Y).filter
          (fun m : ℕ => p.1 ≤ (m : ℝ) ∧ (m : ℝ) ≤ p.1 * (1 + p.2)), g m‖ ^ 2)
      ≤ ∫ z in (3 * T / (2 * Y))..(2 * (3 * T / (2 * Y))),
          ∫ y in (Y / 2)..(3 * Y),
            ‖∑ m ∈ ((fun (Y : ℝ) => Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊) Y).filter
              (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y * (1 + z)), g m‖ ^ 2 := by
  have hYpos : (0 : ℝ) < Y := by linarith
  have hab : Y - T / 2 ≤ 2 * Y := by linarith
  have hDle : 3 * T / (2 * Y) ≤ 2 * (3 * T / (2 * Y)) := by
    have hD0 : (0:ℝ) < 3 * T / (2 * Y) := hD_pos561 hT hY
    linarith
  have hIA : IntegrableOn (fun p : ℝ × ℝ =>
      ‖∑ m ∈ ((fun (Y : ℝ) => Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊) Y).filter
        (fun m : ℕ => p.1 ≤ (m : ℝ) ∧ (m : ℝ) ≤ p.1 * (1 + p.2)), g m‖ ^ 2)
      (Set.uIoc (Y - T / 2) (2 * Y) ×ˢ
        Set.uIoc (3 * T / (2 * Y)) (2 * (3 * T / (2 * Y)))) (volume.prod volume) := by
    simpa using integrableOn_gen2d561 Y 0 g (Y - T / 2) (2 * Y)
      (3 * T / (2 * Y)) (2 * (3 * T / (2 * Y)))
  rw [integral_rect_prod561 _ hab hDle hIA]
  rw [intervalIntegral_intervalIntegral_swap
    (F := fun y z => ‖∑ m ∈ ((fun (Y : ℝ) => Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊) Y).filter
      (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y * (1 + z)), g m‖ ^ 2) hIA]
  apply intervalIntegral.integral_mono_on_of_le_Ioo hDle
  · exact intervalIntegrable_param2d_swap561 (fun p : ℝ × ℝ =>
      ‖∑ m ∈ ((fun (Y : ℝ) => Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊) Y).filter
        (fun m : ℕ => p.1 ≤ (m : ℝ) ∧ (m : ℝ) ≤ p.1 * (1 + p.2)), g m‖ ^ 2)
      (by simpa using integrand_sm2d561 Y 0 g) hab (fun z _ y => by
        simpa using integrand_bound2d561 Y 0 g (y, z))
  · exact intervalIntegrable_param2d_swap561 (fun p : ℝ × ℝ =>
      ‖∑ m ∈ ((fun (Y : ℝ) => Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊) Y).filter
        (fun m : ℕ => p.1 ≤ (m : ℝ) ∧ (m : ℝ) ≤ p.1 * (1 + p.2)), g m‖ ^ 2)
      (by simpa using integrand_sm2d561 Y 0 g) (by linarith : Y / 2 ≤ 3 * Y) (fun z _ y => by
        simpa using integrand_bound2d561 Y 0 g (y, z))
  · intro z _
    exact integral_le_of_subinterval561
      (f := fun y : ℝ => ‖∑ m ∈ ((fun (Y : ℝ) => Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊) Y).filter
        (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y * (1 + z)), g m‖ ^ 2)
      (fun a c => intervalIntegrable_gen561 Y z a c g) (fun y => by positivity)
      (by linarith : Y / 2 ≤ Y - T / 2) (by linarith : Y - T / 2 ≤ 2 * Y)
      (by linarith : 2 * Y ≤ 3 * Y)

/-- The `B` term is bounded by twice the `w`-integral of the family moment. -/
private lemma saffari_T2mid561 (Y T : ℝ) (hY : 1 ≤ Y) (hT : 0 < T) (hTY : T ≤ Y)
    (g : ℕ → ℂ) :
    (∫ y in (Y - T / 2)..(2 * Y), ∫ z in (3 * T / (2 * Y))..(2 * (3 * T / (2 * Y))),
        ‖∑ m ∈ ((fun (Y : ℝ) => Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊) Y).filter
          (fun m : ℕ => (y + T / 2) ≤ (m : ℝ) ∧ (m : ℝ) ≤ y * (1 + z)), g m‖ ^ 2)
      ≤ 2 * (∫ w in (T / (6 * Y))..(6 * T / Y), ∫ y in (Y / 2)..(3 * Y),
          ‖∑ m ∈ ((fun (Y : ℝ) => Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊) Y).filter
            (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y * (1 + w)), g m‖ ^ 2) := by
  have hYpos : (0 : ℝ) < Y := by linarith
  have hab : Y - T / 2 ≤ 2 * Y := by linarith
  have hDpos : (0 : ℝ) < 3 * T / (2 * Y) := hD_pos561 hT hY
  have hDle : 3 * T / (2 * Y) ≤ 2 * (3 * T / (2 * Y)) := by linarith
  have hcd : T / (6 * Y) ≤ 6 * T / Y := by
    rw [div_le_div_iff₀ (by positivity : (0:ℝ) < 6 * Y) (by linarith : (0:ℝ) < Y)]
    nlinarith
  -- the two integrands on the rectangle
  have hGsm : StronglyMeasurable (fun p : ℝ × ℝ =>
      ((p.1 + T / 2) / p.1) * ‖∑ m ∈ ((fun (Y : ℝ) => Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊) Y).filter
        (fun m : ℕ => (p.1 + T / 2) ≤ (m : ℝ) ∧
          (m : ℝ) ≤ (p.1 + T / 2) * (1 + p.2)), g m‖ ^ 2) := by
    have hfac : Measurable (fun p : ℝ × ℝ => (p.1 + T / 2) / p.1) := by fun_prop
    exact (hfac.mul (integrand_sm2d561 Y (T / 2) g).measurable).stronglyMeasurable
  have hGbd : ∀ y ∈ Set.uIoc (Y - T / 2) (2 * Y), ∀ w : ℝ,
      ‖((y + T / 2) / y) * ‖∑ m ∈ ((fun (Y : ℝ) => Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊) Y).filter
        (fun m : ℕ => (y + T / 2) ≤ (m : ℝ) ∧
          (m : ℝ) ≤ (y + T / 2) * (1 + w)), g m‖ ^ 2‖
        ≤ 2 * (∑ m ∈ (fun (Y : ℝ) => Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊) Y, ‖g m‖) ^ 2 := by
    intro y hy w
    rw [Set.uIoc_of_le hab] at hy
    have hy1 : T / 2 < y := by linarith [hy.1]
    have hfac : (y + T / 2) / y ≤ 2 := by
      rw [div_le_iff₀ (by linarith)]
      linarith
    have hfacnn : (0:ℝ) ≤ (y + T / 2) / y :=
      div_nonneg (by linarith) (le_of_lt (by linarith : (0:ℝ) < y))
    have hnn : (0:ℝ) ≤ ‖∑ m ∈ ((fun (Y : ℝ) => Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊) Y).filter
        (fun m : ℕ => (y + T / 2) ≤ (m : ℝ) ∧
          (m : ℝ) ≤ (y + T / 2) * (1 + w)), g m‖ ^ 2 := by positivity
    have hb := integrand_bound2d561 Y (T / 2) g (y, w)
    rw [Real.norm_of_nonneg (mul_nonneg hfacnn hnn)]
    have h2 : ‖∑ m ∈ ((fun (Y : ℝ) => Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊) Y).filter
        (fun m : ℕ => (y + T / 2) ≤ (m : ℝ) ∧
          (m : ℝ) ≤ (y + T / 2) * (1 + w)), g m‖ ^ 2 ≤ (∑ m ∈ (fun (Y : ℝ) => Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊) Y, ‖g m‖) ^ 2 := by
      rw [Real.norm_of_nonneg hnn] at hb
      exact hb
    nlinarith [hnn, h2, hfac, hfacnn]
  -- step 1: pointwise in the centre, factor pulled inside the parameter integral
  have hpt : ∀ y ∈ Set.uIoc (Y - T / 2) (2 * Y),
      (∫ z in (3 * T / (2 * Y))..(2 * (3 * T / (2 * Y))),
        ‖∑ m ∈ ((fun (Y : ℝ) => Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊) Y).filter
          (fun m : ℕ => (y + T / 2) ≤ (m : ℝ) ∧ (m : ℝ) ≤ y * (1 + z)), g m‖ ^ 2)
      ≤ ∫ w in (T / (6 * Y))..(6 * T / Y), ((y + T / 2) / y) *
          ‖∑ m ∈ ((fun (Y : ℝ) => Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊) Y).filter
            (fun m : ℕ => (y + T / 2) ≤ (m : ℝ) ∧
              (m : ℝ) ≤ (y + T / 2) * (1 + w)), g m‖ ^ 2 := by
    intro y hy
    rw [Set.uIoc_of_le hab] at hy
    refine (B_le_shifted561 Y T hY hT hTY g (by linarith [hy.1]) hy.2).trans_eq ?_
    exact (intervalIntegral.integral_const_mul _ _).symm
  -- step 2: monotone in the centre
  have hstep2 : (∫ y in (Y - T / 2)..(2 * Y), ∫ z in (3 * T / (2 * Y))..(2 * (3 * T / (2 * Y))),
        ‖∑ m ∈ ((fun (Y : ℝ) => Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊) Y).filter
          (fun m : ℕ => (y + T / 2) ≤ (m : ℝ) ∧ (m : ℝ) ≤ y * (1 + z)), g m‖ ^ 2)
      ≤ ∫ y in (Y - T / 2)..(2 * Y), ∫ w in (T / (6 * Y))..(6 * T / Y), ((y + T / 2) / y) *
          ‖∑ m ∈ ((fun (Y : ℝ) => Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊) Y).filter
            (fun m : ℕ => (y + T / 2) ≤ (m : ℝ) ∧
              (m : ℝ) ≤ (y + T / 2) * (1 + w)), g m‖ ^ 2 := by
    apply intervalIntegral.integral_mono_on_of_le_Ioo hab
    · exact intervalIntegrable_param2d561 (fun p : ℝ × ℝ =>
        ‖∑ m ∈ ((fun (Y : ℝ) => Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊) Y).filter
          (fun m : ℕ => (p.1 + T / 2) ≤ (m : ℝ) ∧ (m : ℝ) ≤ p.1 * (1 + p.2)), g m‖ ^ 2)
        (integrand_sm_B561 Y T g) hDle (fun y _ w => integrand_bound_B561 Y T g (y, w))
    · exact intervalIntegrable_param2d561 _ hGsm hcd hGbd
    · intro y hy
      rw [Set.mem_Ioo] at hy
      exact hpt y (by rw [Set.uIoc_of_le hab]; exact ⟨hy.1, le_of_lt hy.2⟩)
  -- step 3: the factor is at most two
  have hstep3 : (∫ y in (Y - T / 2)..(2 * Y), ∫ w in (T / (6 * Y))..(6 * T / Y),
        ((y + T / 2) / y) * ‖∑ m ∈ ((fun (Y : ℝ) => Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊) Y).filter
          (fun m : ℕ => (y + T / 2) ≤ (m : ℝ) ∧
            (m : ℝ) ≤ (y + T / 2) * (1 + w)), g m‖ ^ 2)
      ≤ ∫ y in (Y - T / 2)..(2 * Y), ∫ w in (T / (6 * Y))..(6 * T / Y), 2 *
          ‖∑ m ∈ ((fun (Y : ℝ) => Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊) Y).filter
            (fun m : ℕ => (y + T / 2) ≤ (m : ℝ) ∧
              (m : ℝ) ≤ (y + T / 2) * (1 + w)), g m‖ ^ 2 := by
    apply intervalIntegral.integral_mono_on_of_le_Ioo hab
    · exact intervalIntegrable_param2d561 _ hGsm hcd hGbd
    · exact intervalIntegrable_param2d561 _
        ((integrand_sm2d561 Y (T / 2) g).const_mul 2) hcd
        (fun y _ w => by
          have hb := integrand_bound2d561 Y (T / 2) g (y, w)
          have hnn : (0:ℝ) ≤ ‖∑ m ∈ ((fun (Y : ℝ) => Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊) Y).filter
              (fun m : ℕ => (y + T / 2) ≤ (m : ℝ) ∧
                (m : ℝ) ≤ (y + T / 2) * (1 + w)), g m‖ ^ 2 := by positivity
          have h2 : ‖∑ m ∈ ((fun (Y : ℝ) => Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊) Y).filter
              (fun m : ℕ => (y + T / 2) ≤ (m : ℝ) ∧
                (m : ℝ) ≤ (y + T / 2) * (1 + w)), g m‖ ^ 2
              ≤ (∑ m ∈ (fun (Y : ℝ) => Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊) Y, ‖g m‖) ^ 2 := by
            rw [Real.norm_of_nonneg hnn] at hb
            exact hb
          rw [Real.norm_of_nonneg (mul_nonneg (by norm_num) hnn)]
          exact mul_le_mul_of_nonneg_left h2 (by norm_num))
    · intro y hy
      rw [Set.mem_Ioo] at hy
      have hy1 : T / 2 < y := by linarith [hy.1]
      have hfac : (y + T / 2) / y ≤ 2 := by
        rw [div_le_iff₀ (by linarith)]
        linarith
      apply intervalIntegral.integral_mono_on_of_le_Ioo hcd
      · exact (intervalIntegrable_param561b Y (y + T / 2) _ _ g).const_mul _
      · exact (intervalIntegrable_param561b Y (y + T / 2) _ _ g).const_mul 2
      · intro w _
        exact mul_le_mul_of_nonneg_right hfac (by positivity)
  -- step 4: pull out the two
  have hstep4 : (∫ y in (Y - T / 2)..(2 * Y), ∫ w in (T / (6 * Y))..(6 * T / Y), 2 *
        ‖∑ m ∈ ((fun (Y : ℝ) => Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊) Y).filter
          (fun m : ℕ => (y + T / 2) ≤ (m : ℝ) ∧
            (m : ℝ) ≤ (y + T / 2) * (1 + w)), g m‖ ^ 2)
      = 2 * ∫ y in (Y - T / 2)..(2 * Y), ∫ w in (T / (6 * Y))..(6 * T / Y),
          ‖∑ m ∈ ((fun (Y : ℝ) => Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊) Y).filter
            (fun m : ℕ => (y + T / 2) ≤ (m : ℝ) ∧
              (m : ℝ) ≤ (y + T / 2) * (1 + w)), g m‖ ^ 2 := by
    simp_rw [intervalIntegral.integral_const_mul]
  -- step 5: Fubini
  have hswap : (∫ y in (Y - T / 2)..(2 * Y), ∫ w in (T / (6 * Y))..(6 * T / Y),
        ‖∑ m ∈ ((fun (Y : ℝ) => Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊) Y).filter
          (fun m : ℕ => (y + T / 2) ≤ (m : ℝ) ∧ (m : ℝ) ≤ (y + T / 2) * (1 + w)), g m‖ ^ 2)
      = ∫ w in (T / (6 * Y))..(6 * T / Y), ∫ y in (Y - T / 2)..(2 * Y),
          ‖∑ m ∈ ((fun (Y : ℝ) => Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊) Y).filter
            (fun m : ℕ => (y + T / 2) ≤ (m : ℝ) ∧ (m : ℝ) ≤ (y + T / 2) * (1 + w)), g m‖ ^ 2 :=
    intervalIntegral_intervalIntegral_swap
      (F := fun y w => ‖∑ m ∈ ((fun (Y : ℝ) => Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊) Y).filter
        (fun m : ℕ => (y + T / 2) ≤ (m : ℝ) ∧ (m : ℝ) ≤ (y + T / 2) * (1 + w)), g m‖ ^ 2)
      (integrableOn_gen2d561 Y (T / 2) g (Y - T / 2) (2 * Y) (T / (6 * Y)) (6 * T / Y))
  -- bound the shifted moment by the printed one
  have hshift : (∫ w in (T / (6 * Y))..(6 * T / Y), ∫ y in (Y - T / 2)..(2 * Y),
        ‖∑ m ∈ ((fun (Y : ℝ) => Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊) Y).filter
          (fun m : ℕ => (y + T / 2) ≤ (m : ℝ) ∧ (m : ℝ) ≤ (y + T / 2) * (1 + w)), g m‖ ^ 2)
      ≤ ∫ w in (T / (6 * Y))..(6 * T / Y), ∫ y in (Y / 2)..(3 * Y),
          ‖∑ m ∈ ((fun (Y : ℝ) => Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊) Y).filter
            (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y * (1 + w)), g m‖ ^ 2 := by
    apply intervalIntegral.integral_mono_on_of_le_Ioo hcd
    · exact intervalIntegrable_param2d_swap561 (fun p : ℝ × ℝ =>
        ‖∑ m ∈ ((fun (Y : ℝ) => Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊) Y).filter
          (fun m : ℕ => (p.1 + T / 2) ≤ (m : ℝ) ∧
            (m : ℝ) ≤ (p.1 + T / 2) * (1 + p.2)), g m‖ ^ 2)
        (integrand_sm2d561 Y (T / 2) g) hab (fun w _ y => integrand_bound2d561 Y (T / 2) g (y, w))
    · exact intervalIntegrable_param2d_swap561 (fun p : ℝ × ℝ =>
        ‖∑ m ∈ ((fun (Y : ℝ) => Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊) Y).filter
          (fun m : ℕ => p.1 ≤ (m : ℝ) ∧ (m : ℝ) ≤ p.1 * (1 + p.2)), g m‖ ^ 2)
        (by simpa using integrand_sm2d561 Y 0 g) (by linarith : Y / 2 ≤ 3 * Y) (fun w _ y => by
          simpa using integrand_bound2d561 Y 0 g (y, w))
    · intro w _
      have hsub : (∫ y in (Y - T / 2)..(2 * Y), ‖∑ m ∈ ((fun (Y : ℝ) => Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊) Y).filter
            (fun m : ℕ => (y + T / 2) ≤ (m : ℝ) ∧
              (m : ℝ) ≤ (y + T / 2) * (1 + w)), g m‖ ^ 2)
          = ∫ u in (Y - T / 2) + T / 2..(2 * Y) + T / 2, ‖∑ m ∈ ((fun (Y : ℝ) => Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊) Y).filter
            (fun m : ℕ => u ≤ (m : ℝ) ∧ (m : ℝ) ≤ u * (1 + w)), g m‖ ^ 2 :=
        intervalIntegral.integral_comp_add_right
          (fun u : ℝ => ‖∑ m ∈ ((fun (Y : ℝ) => Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊) Y).filter
            (fun m : ℕ => u ≤ (m : ℝ) ∧ (m : ℝ) ≤ u * (1 + w)), g m‖ ^ 2) (T / 2)
      rw [hsub]
      have hb1 : Y - T / 2 + T / 2 = Y := by ring
      rw [hb1]
      exact integral_le_of_subinterval561
        (f := fun u : ℝ => ‖∑ m ∈ ((fun (Y : ℝ) => Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊) Y).filter
          (fun m : ℕ => u ≤ (m : ℝ) ∧ (m : ℝ) ≤ u * (1 + w)), g m‖ ^ 2)
        (fun a c => intervalIntegrable_gen561 Y w a c g) (fun u => by positivity)
        (by linarith : Y / 2 ≤ Y) (by linarith : Y ≤ 2 * Y + T / 2)
        (by linarith : 2 * Y + T / 2 ≤ 3 * Y)

  calc (∫ y in (Y - T / 2)..(2 * Y), ∫ z in (3 * T / (2 * Y))..(2 * (3 * T / (2 * Y))),
        ‖∑ m ∈ ((fun (Y : ℝ) => Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊) Y).filter
          (fun m : ℕ => (y + T / 2) ≤ (m : ℝ) ∧ (m : ℝ) ≤ y * (1 + z)), g m‖ ^ 2)
      ≤ ∫ y in (Y - T / 2)..(2 * Y), ∫ w in (T / (6 * Y))..(6 * T / Y), ((y + T / 2) / y) *
          ‖∑ m ∈ ((fun (Y : ℝ) => Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊) Y).filter
            (fun m : ℕ => (y + T / 2) ≤ (m : ℝ) ∧
              (m : ℝ) ≤ (y + T / 2) * (1 + w)), g m‖ ^ 2 := hstep2
    _ ≤ ∫ y in (Y - T / 2)..(2 * Y), ∫ w in (T / (6 * Y))..(6 * T / Y), 2 *
          ‖∑ m ∈ ((fun (Y : ℝ) => Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊) Y).filter
            (fun m : ℕ => (y + T / 2) ≤ (m : ℝ) ∧
              (m : ℝ) ≤ (y + T / 2) * (1 + w)), g m‖ ^ 2 := hstep3
    _ = 2 * ∫ y in (Y - T / 2)..(2 * Y), ∫ w in (T / (6 * Y))..(6 * T / Y),
          ‖∑ m ∈ ((fun (Y : ℝ) => Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊) Y).filter
            (fun m : ℕ => (y + T / 2) ≤ (m : ℝ) ∧
              (m : ℝ) ≤ (y + T / 2) * (1 + w)), g m‖ ^ 2 := hstep4
    _ = 2 * ∫ w in (T / (6 * Y))..(6 * T / Y), ∫ y in (Y - T / 2)..(2 * Y),
          ‖∑ m ∈ ((fun (Y : ℝ) => Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊) Y).filter
            (fun m : ℕ => (y + T / 2) ≤ (m : ℝ) ∧
              (m : ℝ) ≤ (y + T / 2) * (1 + w)), g m‖ ^ 2 := by rw [hswap]
    _ ≤ 2 * ∫ w in (T / (6 * Y))..(6 * T / Y), ∫ y in (Y / 2)..(3 * Y),
          ‖∑ m ∈ ((fun (Y : ℝ) => Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊) Y).filter
            (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y * (1 + w)), g m‖ ^ 2 := by
        linarith [hshift]

end StageN3

/-- LEAF. Fourth step, the comparison itself: a nonnegative uniform bound M for
every multiplicative window whose parameter lies in the printed z range bounds
the translated additive window moment by a universal constant times M. The
parameter T over 2 y stays inside the printed range on the translated interval,
and the additive windows of length T over 2 are covered by finitely many
multiplicative windows of the family, so no pointwise choice of z and no
character dependent constant is needed. OPEN. -/
private theorem leaf_multiplicative_windows_bound_diagonal561 :
    ∃ C : ℝ, 0 < C ∧ ∀ Y T : ℝ, 1 ≤ Y → 0 < T → T ≤ Y →
      ∀ (b : ℕ → ℂ) (v : ℝ) (q : ℕ) (E : Finset (DirichletCharacter ℂ q)) (M : ℝ),
        0 ≤ M →
        (∀ z : ℝ, T / (6 * Y) ≤ z → z ≤ 6 * T / Y →
          (fun (Y z : ℝ) (b : ℕ → ℂ) (v : ℝ) (q : ℕ) (E : Finset (DirichletCharacter ℂ q)) =>
  ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)) \ E,
    ∫ y in (Y / 2)..(3 * Y),
      ‖∑ m ∈ (Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊).filter
          (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + y * z),
        (fun m : ℕ => b m * χ (m : ZMod q) - delta χ * v / Real.log Y) m‖ ^ 2) Y z b v q E ≤ M) →
        (∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)) \ E,
            ∫ y in (Y - T / 2)..(3 * Y - T / 4),
              ‖∑ m ∈ ((fun (Y : ℝ) => Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊) Y).filter
                  (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + y * (T / (2 * y))),
                (fun (Y : ℝ) (b : ℕ → ℂ) (v : ℝ) {q : ℕ} (χ : DirichletCharacter ℂ q) (m : ℕ) => b m * χ (m : ZMod q) - delta χ * v / Real.log Y) Y b v χ m‖ ^ 2) ≤
          C * M := by
  refine ⟨18, by norm_num, ?_⟩
  intro Y T hY hT hTY b v q E M hM hfam
  have hYpos : (0 : ℝ) < Y := by linarith
  have hab : Y - T / 2 ≤ 2 * Y := by linarith
  have hDpos : (0 : ℝ) < 3 * T / (2 * Y) := hD_pos561 hT hY
  have hDle : 3 * T / (2 * Y) ≤ 2 * (3 * T / (2 * Y)) := by linarith
  have hcd : T / (6 * Y) ≤ 6 * T / Y := by
    rw [div_le_div_iff₀ (by positivity : (0:ℝ) < 6 * Y) (by linarith : (0:ℝ) < Y)]
    nlinarith
  have hDlow : T / (6 * Y) ≤ 3 * T / (2 * Y) := hD_low561 hT hY
  have hDhigh : 2 * (3 * T / (2 * Y)) ≤ 6 * T / Y := hD_high561 hT hY
  -- the hypothesis rewritten in the `y + y * z` shape of the definition
  have hfam' : ∀ z : ℝ, T / (6 * Y) ≤ z → z ≤ 6 * T / Y →
      (∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)) \ E,
        ∫ y in (Y / 2)..(3 * Y),
          ‖∑ m ∈ ((fun (Y : ℝ) => Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊) Y).filter
            (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y * (1 + z)),
            (fun (Y : ℝ) (b : ℕ → ℂ) (v : ℝ) {q : ℕ} (χ : DirichletCharacter ℂ q) (m : ℕ) => b m * χ (m : ZMod q) - delta χ * v / Real.log Y) Y b v χ m‖ ^ 2) ≤ M := by
    intro z h1 h2
    have hh := hfam z h1 h2
    dsimp only at hh
    have hyz : ∀ y : ℝ, y * (1 + z) = y + y * z := fun y => by ring
    have hEqz : (∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)) \ E,
          ∫ y in (Y / 2)..(3 * Y), ‖∑ m ∈ ((fun (Y : ℝ) => Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊) Y).filter (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y * (1 + z)), (fun (Y : ℝ) (b : ℕ → ℂ) (v : ℝ) {q : ℕ} (χ : DirichletCharacter ℂ q) (m : ℕ) => b m * χ (m : ZMod q) - delta χ * v / Real.log Y) Y b v χ m‖ ^ 2)
        = ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)) \ E,
          ∫ y in (Y / 2)..(3 * Y),
            ‖∑ m ∈ ((fun (Y : ℝ) => Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊) Y).filter
              (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + y * z),
              (fun (Y : ℝ) (b : ℕ → ℂ) (v : ℝ) {q : ℕ} (χ : DirichletCharacter ℂ q) (m : ℕ) => b m * χ (m : ZMod q) - delta χ * v / Real.log Y) Y b v χ m‖ ^ 2 := by
      refine Finset.sum_congr rfl (fun χ _ => ?_)
      apply intervalIntegral.integral_congr
      intro y _
      dsimp only
      rw [hyz y]
    rw [hEqz]
    exact hh
  -- z integrability of each character's slice
  have hzint : ∀ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)) \ E,
      IntervalIntegrable (fun z : ℝ => ∫ y in (Y / 2)..(3 * Y), ‖∑ m ∈ ((fun (Y : ℝ) => Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊) Y).filter (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y * (1 + z)), (fun (Y : ℝ) (b : ℕ → ℂ) (v : ℝ) {q : ℕ} (χ : DirichletCharacter ℂ q) (m : ℕ) => b m * χ (m : ZMod q) - delta χ * v / Real.log Y) Y b v χ m‖ ^ 2)
      volume (3 * T / (2 * Y)) (2 * (3 * T / (2 * Y))) := by
    intro χ _
    exact intervalIntegrable_param2d_swap561 (fun p : ℝ × ℝ => ‖∑ m ∈ ((fun (Y : ℝ) => Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊) Y).filter (fun m : ℕ => p.1 ≤ (m : ℝ) ∧ (m : ℝ) ≤ p.1 * (1 + p.2)), (fun (Y : ℝ) (b : ℕ → ℂ) (v : ℝ) {q : ℕ} (χ : DirichletCharacter ℂ q) (m : ℕ) => b m * χ (m : ZMod q) - delta χ * v / Real.log Y) Y b v χ m‖ ^ 2)
      (by simpa using integrand_sm2d561 Y 0 ((fun (Y : ℝ) (b : ℕ → ℂ) (v : ℝ) {q : ℕ} (χ : DirichletCharacter ℂ q) (m : ℕ) => b m * χ (m : ZMod q) - delta χ * v / Real.log Y) Y b v χ)) (by linarith)
      (fun z _ y => by simpa using integrand_bound2d561 Y 0 ((fun (Y : ℝ) (b : ℕ → ℂ) (v : ℝ) {q : ℕ} (χ : DirichletCharacter ℂ q) (m : ℕ) => b m * χ (m : ZMod q) - delta χ * v / Real.log Y) Y b v χ) (y, z))
  -- the `A` sum
  have hA : (∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)) \ E,
        ∫ p in (Set.uIoc (Y - T / 2) (2 * Y) ×ˢ
          Set.uIoc (3 * T / (2 * Y)) (2 * (3 * T / (2 * Y)))), ‖∑ m ∈ ((fun (Y : ℝ) => Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊) Y).filter (fun m : ℕ => p.1 ≤ (m : ℝ) ∧ (m : ℝ) ≤ p.1 * (1 + p.2)), (fun (Y : ℝ) (b : ℕ → ℂ) (v : ℝ) {q : ℕ} (χ : DirichletCharacter ℂ q) (m : ℕ) => b m * χ (m : ZMod q) - delta χ * v / Real.log Y) Y b v χ m‖ ^ 2)
      ≤ M * (3 * T / (2 * Y)) := by
    have h1 : ∀ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)) \ E,
        (∫ p in (Set.uIoc (Y - T / 2) (2 * Y) ×ˢ
          Set.uIoc (3 * T / (2 * Y)) (2 * (3 * T / (2 * Y)))), ‖∑ m ∈ ((fun (Y : ℝ) => Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊) Y).filter (fun m : ℕ => p.1 ≤ (m : ℝ) ∧ (m : ℝ) ≤ p.1 * (1 + p.2)), (fun (Y : ℝ) (b : ℕ → ℂ) (v : ℝ) {q : ℕ} (χ : DirichletCharacter ℂ q) (m : ℕ) => b m * χ (m : ZMod q) - delta χ * v / Real.log Y) Y b v χ m‖ ^ 2)
        ≤ ∫ z in (3 * T / (2 * Y))..(2 * (3 * T / (2 * Y))), ∫ y in (Y / 2)..(3 * Y), ‖∑ m ∈ ((fun (Y : ℝ) => Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊) Y).filter (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y * (1 + z)), (fun (Y : ℝ) (b : ℕ → ℂ) (v : ℝ) {q : ℕ} (χ : DirichletCharacter ℂ q) (m : ℕ) => b m * χ (m : ZMod q) - delta χ * v / Real.log Y) Y b v χ m‖ ^ 2 := by
      intro χ _
      exact saffari_T1mid561 Y T hY hT hTY ((fun (Y : ℝ) (b : ℕ → ℂ) (v : ℝ) {q : ℕ} (χ : DirichletCharacter ℂ q) (m : ℕ) => b m * χ (m : ZMod q) - delta χ * v / Real.log Y) Y b v χ)
    have h2 : (∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)) \ E,
          ∫ z in (3 * T / (2 * Y))..(2 * (3 * T / (2 * Y))), ∫ y in (Y / 2)..(3 * Y), ‖∑ m ∈ ((fun (Y : ℝ) => Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊) Y).filter (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y * (1 + z)), (fun (Y : ℝ) (b : ℕ → ℂ) (v : ℝ) {q : ℕ} (χ : DirichletCharacter ℂ q) (m : ℕ) => b m * χ (m : ZMod q) - delta χ * v / Real.log Y) Y b v χ m‖ ^ 2)
        = ∫ z in (3 * T / (2 * Y))..(2 * (3 * T / (2 * Y))),
            ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)) \ E, ∫ y in (Y / 2)..(3 * Y), ‖∑ m ∈ ((fun (Y : ℝ) => Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊) Y).filter (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y * (1 + z)), (fun (Y : ℝ) (b : ℕ → ℂ) (v : ℝ) {q : ℕ} (χ : DirichletCharacter ℂ q) (m : ℕ) => b m * χ (m : ZMod q) - delta χ * v / Real.log Y) Y b v χ m‖ ^ 2 :=
      (intervalIntegral.integral_finsetSum (fun χ hχ => hzint χ hχ)).symm
    have h3 : (∫ z in (3 * T / (2 * Y))..(2 * (3 * T / (2 * Y))),
          ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)) \ E, ∫ y in (Y / 2)..(3 * Y), ‖∑ m ∈ ((fun (Y : ℝ) => Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊) Y).filter (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y * (1 + z)), (fun (Y : ℝ) (b : ℕ → ℂ) (v : ℝ) {q : ℕ} (χ : DirichletCharacter ℂ q) (m : ℕ) => b m * χ (m : ZMod q) - delta χ * v / Real.log Y) Y b v χ m‖ ^ 2)
        ≤ ∫ z in (3 * T / (2 * Y))..(2 * (3 * T / (2 * Y))), M := by
      apply intervalIntegral.integral_mono_on_of_le_Ioo hDle
      · have hsum := IntervalIntegrable.sum (Finset.univ \ E) (fun χ hχ => hzint χ hχ)
        have hEqfun : ((∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)) \ E,
            fun z : ℝ => ∫ y in (Y / 2)..(3 * Y),
              ‖∑ m ∈ ((fun (Y : ℝ) => Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊) Y).filter
                (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y * (1 + z)),
                (fun (Y : ℝ) (b : ℕ → ℂ) (v : ℝ) {q : ℕ} (χ : DirichletCharacter ℂ q) (m : ℕ) => b m * χ (m : ZMod q) - delta χ * v / Real.log Y) Y b v χ m‖ ^ 2) : ℝ → ℝ)
            = fun u : ℝ => ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)) \ E,
                ∫ y in (Y / 2)..(3 * Y),
                  ‖∑ m ∈ ((fun (Y : ℝ) => Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊) Y).filter
                    (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y * (1 + u)),
                    (fun (Y : ℝ) (b : ℕ → ℂ) (v : ℝ) {q : ℕ} (χ : DirichletCharacter ℂ q) (m : ℕ) => b m * χ (m : ZMod q) - delta χ * v / Real.log Y) Y b v χ m‖ ^ 2 := by
          funext u
          rw [Finset.sum_apply]
        rw [hEqfun] at hsum
        exact hsum
      · exact intervalIntegrable_const
      · intro z hz
        rw [Set.mem_Ioo] at hz
        exact hfam' z (le_of_lt (lt_of_le_of_lt hDlow hz.1))
          (le_of_lt (lt_of_lt_of_le hz.2 hDhigh))
    have h4 : (∫ z in (3 * T / (2 * Y))..(2 * (3 * T / (2 * Y))), M)
        = M * (3 * T / (2 * Y)) := by
      rw [intervalIntegral.integral_const]
      simp only [smul_eq_mul]
      have h2D : 2 * (3 * T / (2 * Y)) - 3 * T / (2 * Y) = 3 * T / (2 * Y) := by ring
      rw [h2D]
      ring
    exact ((Finset.sum_le_sum h1).trans h2.le).trans (h3.trans h4.le)
  -- z integrability for the `B` side
  have hzint2 : ∀ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)) \ E,
      IntervalIntegrable (fun w : ℝ => ∫ y in (Y / 2)..(3 * Y),
        ‖∑ m ∈ ((fun (Y : ℝ) => Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊) Y).filter
          (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y * (1 + w)),
          (fun (Y : ℝ) (b : ℕ → ℂ) (v : ℝ) {q : ℕ} (χ : DirichletCharacter ℂ q) (m : ℕ) => b m * χ (m : ZMod q) - delta χ * v / Real.log Y) Y b v χ m‖ ^ 2) volume (T / (6 * Y)) (6 * T / Y) := by
    intro χ _
    exact intervalIntegrable_param2d_swap561 (fun p : ℝ × ℝ => ‖∑ m ∈ ((fun (Y : ℝ) => Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊) Y).filter (fun m : ℕ => p.1 ≤ (m : ℝ) ∧ (m : ℝ) ≤ p.1 * (1 + p.2)), (fun (Y : ℝ) (b : ℕ → ℂ) (v : ℝ) {q : ℕ} (χ : DirichletCharacter ℂ q) (m : ℕ) => b m * χ (m : ZMod q) - delta χ * v / Real.log Y) Y b v χ m‖ ^ 2)
      (by simpa using integrand_sm2d561 Y 0 ((fun (Y : ℝ) (b : ℕ → ℂ) (v : ℝ) {q : ℕ} (χ : DirichletCharacter ℂ q) (m : ℕ) => b m * χ (m : ZMod q) - delta χ * v / Real.log Y) Y b v χ)) (by linarith)
      (fun z _ y => by simpa using integrand_bound2d561 Y 0 ((fun (Y : ℝ) (b : ℕ → ℂ) (v : ℝ) {q : ℕ} (χ : DirichletCharacter ℂ q) (m : ℕ) => b m * χ (m : ZMod q) - delta χ * v / Real.log Y) Y b v χ) (y, z))
  -- the `B` sum
  have hB : (∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)) \ E,
        ∫ p in (Set.uIoc (Y - T / 2) (2 * Y) ×ˢ
          Set.uIoc (3 * T / (2 * Y)) (2 * (3 * T / (2 * Y)))), ‖∑ m ∈ ((fun (Y : ℝ) => Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊) Y).filter (fun m : ℕ => (p.1 + T / 2) ≤ (m : ℝ) ∧ (m : ℝ) ≤ p.1 * (1 + p.2)), (fun (Y : ℝ) (b : ℕ → ℂ) (v : ℝ) {q : ℕ} (χ : DirichletCharacter ℂ q) (m : ℕ) => b m * χ (m : ZMod q) - delta χ * v / Real.log Y) Y b v χ m‖ ^ 2)
      ≤ 2 * M * (6 * T / Y - T / (6 * Y)) := by
    have h1 : ∀ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)) \ E,
        (∫ p in (Set.uIoc (Y - T / 2) (2 * Y) ×ˢ
          Set.uIoc (3 * T / (2 * Y)) (2 * (3 * T / (2 * Y)))), ‖∑ m ∈ ((fun (Y : ℝ) => Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊) Y).filter (fun m : ℕ => (p.1 + T / 2) ≤ (m : ℝ) ∧ (m : ℝ) ≤ p.1 * (1 + p.2)), (fun (Y : ℝ) (b : ℕ → ℂ) (v : ℝ) {q : ℕ} (χ : DirichletCharacter ℂ q) (m : ℕ) => b m * χ (m : ZMod q) - delta χ * v / Real.log Y) Y b v χ m‖ ^ 2)
        ≤ 2 * (∫ w in (T / (6 * Y))..(6 * T / Y), ∫ y in (Y / 2)..(3 * Y),
              ‖∑ m ∈ ((fun (Y : ℝ) => Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊) Y).filter
                (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y * (1 + w)),
                (fun (Y : ℝ) (b : ℕ → ℂ) (v : ℝ) {q : ℕ} (χ : DirichletCharacter ℂ q) (m : ℕ) => b m * χ (m : ZMod q) - delta χ * v / Real.log Y) Y b v χ m‖ ^ 2) := by
      intro χ _
      rw [integral_rect_prod561 _ hab hDle (integrableOn_B2d561 Y T ((fun (Y : ℝ) (b : ℕ → ℂ) (v : ℝ) {q : ℕ} (χ : DirichletCharacter ℂ q) (m : ℕ) => b m * χ (m : ZMod q) - delta χ * v / Real.log Y) Y b v χ)
        (Y - T / 2) (2 * Y) (3 * T / (2 * Y)) (2 * (3 * T / (2 * Y))))]
      exact saffari_T2mid561 Y T hY hT hTY ((fun (Y : ℝ) (b : ℕ → ℂ) (v : ℝ) {q : ℕ} (χ : DirichletCharacter ℂ q) (m : ℕ) => b m * χ (m : ZMod q) - delta χ * v / Real.log Y) Y b v χ)
    have h2 : 2 * (∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)) \ E,
          ∫ w in (T / (6 * Y))..(6 * T / Y), ∫ y in (Y / 2)..(3 * Y),
            ‖∑ m ∈ ((fun (Y : ℝ) => Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊) Y).filter
              (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y * (1 + w)),
              (fun (Y : ℝ) (b : ℕ → ℂ) (v : ℝ) {q : ℕ} (χ : DirichletCharacter ℂ q) (m : ℕ) => b m * χ (m : ZMod q) - delta χ * v / Real.log Y) Y b v χ m‖ ^ 2)
        = 2 * (∫ w in (T / (6 * Y))..(6 * T / Y),
            ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)) \ E,
              ∫ y in (Y / 2)..(3 * Y),
                ‖∑ m ∈ ((fun (Y : ℝ) => Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊) Y).filter
                  (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y * (1 + w)),
                  (fun (Y : ℝ) (b : ℕ → ℂ) (v : ℝ) {q : ℕ} (χ : DirichletCharacter ℂ q) (m : ℕ) => b m * χ (m : ZMod q) - delta χ * v / Real.log Y) Y b v χ m‖ ^ 2) := by
      rw [intervalIntegral.integral_finsetSum (fun χ hχ => hzint2 χ hχ)]
    have h3 : (∫ w in (T / (6 * Y))..(6 * T / Y),
          ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)) \ E,
            ∫ y in (Y / 2)..(3 * Y),
              ‖∑ m ∈ ((fun (Y : ℝ) => Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊) Y).filter
                (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y * (1 + w)),
                (fun (Y : ℝ) (b : ℕ → ℂ) (v : ℝ) {q : ℕ} (χ : DirichletCharacter ℂ q) (m : ℕ) => b m * χ (m : ZMod q) - delta χ * v / Real.log Y) Y b v χ m‖ ^ 2)
        ≤ ∫ w in (T / (6 * Y))..(6 * T / Y), M := by
      apply intervalIntegral.integral_mono_on_of_le_Ioo hcd
      · have hsum := IntervalIntegrable.sum (Finset.univ \ E) (fun χ hχ => hzint2 χ hχ)
        have hEqfun : ((∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)) \ E,
            fun w : ℝ => ∫ y in (Y / 2)..(3 * Y),
              ‖∑ m ∈ ((fun (Y : ℝ) => Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊) Y).filter
                (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y * (1 + w)),
                (fun (Y : ℝ) (b : ℕ → ℂ) (v : ℝ) {q : ℕ} (χ : DirichletCharacter ℂ q) (m : ℕ) => b m * χ (m : ZMod q) - delta χ * v / Real.log Y) Y b v χ m‖ ^ 2) : ℝ → ℝ)
            = fun u : ℝ => ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)) \ E,
                ∫ y in (Y / 2)..(3 * Y),
                  ‖∑ m ∈ ((fun (Y : ℝ) => Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊) Y).filter
                    (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y * (1 + u)),
                    (fun (Y : ℝ) (b : ℕ → ℂ) (v : ℝ) {q : ℕ} (χ : DirichletCharacter ℂ q) (m : ℕ) => b m * χ (m : ZMod q) - delta χ * v / Real.log Y) Y b v χ m‖ ^ 2 := by
          funext u
          rw [Finset.sum_apply]
        rw [hEqfun] at hsum
        exact hsum
      · exact intervalIntegrable_const
      · intro w hw
        rw [Set.mem_Ioo] at hw
        exact hfam' w (le_of_lt hw.1) (le_of_lt hw.2)
    have h4 : (∫ w in (T / (6 * Y))..(6 * T / Y), M) = M * (6 * T / Y - T / (6 * Y)) := by
      rw [intervalIntegral.integral_const]
      simp only [smul_eq_mul]
      ring
    calc (∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)) \ E,
          ∫ p in (Set.uIoc (Y - T / 2) (2 * Y) ×ˢ
          Set.uIoc (3 * T / (2 * Y)) (2 * (3 * T / (2 * Y)))), ‖∑ m ∈ ((fun (Y : ℝ) => Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊) Y).filter (fun m : ℕ => (p.1 + T / 2) ≤ (m : ℝ) ∧ (m : ℝ) ≤ p.1 * (1 + p.2)), (fun (Y : ℝ) (b : ℕ → ℂ) (v : ℝ) {q : ℕ} (χ : DirichletCharacter ℂ q) (m : ℕ) => b m * χ (m : ZMod q) - delta χ * v / Real.log Y) Y b v χ m‖ ^ 2)
        ≤ 2 * (∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)) \ E,
            ∫ w in (T / (6 * Y))..(6 * T / Y), ∫ y in (Y / 2)..(3 * Y),
              ‖∑ m ∈ ((fun (Y : ℝ) => Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊) Y).filter
                (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y * (1 + w)),
                (fun (Y : ℝ) (b : ℕ → ℂ) (v : ℝ) {q : ℕ} (χ : DirichletCharacter ℂ q) (m : ℕ) => b m * χ (m : ZMod q) - delta χ * v / Real.log Y) Y b v χ m‖ ^ 2) := by
          have hs := Finset.sum_le_sum h1
          rw [← Finset.mul_sum] at hs
          exact hs
      _ = 2 * (∫ w in (T / (6 * Y))..(6 * T / Y),
            ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)) \ E,
              ∫ y in (Y / 2)..(3 * Y),
                ‖∑ m ∈ ((fun (Y : ℝ) => Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊) Y).filter
                  (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y * (1 + w)),
                  (fun (Y : ℝ) (b : ℕ → ℂ) (v : ℝ) {q : ℕ} (χ : DirichletCharacter ℂ q) (m : ℕ) => b m * χ (m : ZMod q) - delta χ * v / Real.log Y) Y b v χ m‖ ^ 2) := h2
      _ ≤ 2 * (∫ w in (T / (6 * Y))..(6 * T / Y), M) := by linarith [h3]
      _ = 2 * M * (6 * T / Y - T / (6 * Y)) := by rw [h4]; ring
  -- combine
  have hfin : (∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)) \ E,
        ∫ y in (Y - T / 2)..(3 * Y - T / 4), ‖∑ m ∈ ((fun (Y : ℝ) => Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊) Y).filter (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + T / 2), (fun (Y : ℝ) (b : ℕ → ℂ) (v : ℝ) {q : ℕ} (χ : DirichletCharacter ℂ q) (m : ℕ) => b m * χ (m : ZMod q) - delta χ * v / Real.log Y) Y b v χ m‖ ^ 2)
      ≤ (2 / (3 * T / (2 * Y))) *
        ((∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)) \ E,
            ∫ p in (Set.uIoc (Y - T / 2) (2 * Y) ×ˢ
          Set.uIoc (3 * T / (2 * Y)) (2 * (3 * T / (2 * Y)))), ‖∑ m ∈ ((fun (Y : ℝ) => Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊) Y).filter (fun m : ℕ => p.1 ≤ (m : ℝ) ∧ (m : ℝ) ≤ p.1 * (1 + p.2)), (fun (Y : ℝ) (b : ℕ → ℂ) (v : ℝ) {q : ℕ} (χ : DirichletCharacter ℂ q) (m : ℕ) => b m * χ (m : ZMod q) - delta χ * v / Real.log Y) Y b v χ m‖ ^ 2)
          + (∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)) \ E,
            ∫ p in (Set.uIoc (Y - T / 2) (2 * Y) ×ˢ
          Set.uIoc (3 * T / (2 * Y)) (2 * (3 * T / (2 * Y)))), ‖∑ m ∈ ((fun (Y : ℝ) => Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊) Y).filter (fun m : ℕ => (p.1 + T / 2) ≤ (m : ℝ) ∧ (m : ℝ) ≤ p.1 * (1 + p.2)), (fun (Y : ℝ) (b : ℕ → ℂ) (v : ℝ) {q : ℕ} (χ : DirichletCharacter ℂ q) (m : ℕ) => b m * χ (m : ZMod q) - delta χ * v / Real.log Y) Y b v χ m‖ ^ 2)) := by
    have h1 : ∀ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)) \ E,
        (∫ y in (Y - T / 2)..(3 * Y - T / 4), ‖∑ m ∈ ((fun (Y : ℝ) => Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊) Y).filter (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + T / 2), (fun (Y : ℝ) (b : ℕ → ℂ) (v : ℝ) {q : ℕ} (χ : DirichletCharacter ℂ q) (m : ℕ) => b m * χ (m : ZMod q) - delta χ * v / Real.log Y) Y b v χ m‖ ^ 2)
        ≤ (2 / (3 * T / (2 * Y))) *
          ((∫ p in (Set.uIoc (Y - T / 2) (2 * Y) ×ˢ
          Set.uIoc (3 * T / (2 * Y)) (2 * (3 * T / (2 * Y)))), ‖∑ m ∈ ((fun (Y : ℝ) => Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊) Y).filter (fun m : ℕ => p.1 ≤ (m : ℝ) ∧ (m : ℝ) ≤ p.1 * (1 + p.2)), (fun (Y : ℝ) (b : ℕ → ℂ) (v : ℝ) {q : ℕ} (χ : DirichletCharacter ℂ q) (m : ℕ) => b m * χ (m : ZMod q) - delta χ * v / Real.log Y) Y b v χ m‖ ^ 2)
            + (∫ p in (Set.uIoc (Y - T / 2) (2 * Y) ×ˢ
          Set.uIoc (3 * T / (2 * Y)) (2 * (3 * T / (2 * Y)))), ‖∑ m ∈ ((fun (Y : ℝ) => Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊) Y).filter (fun m : ℕ => (p.1 + T / 2) ≤ (m : ℝ) ∧ (m : ℝ) ≤ p.1 * (1 + p.2)), (fun (Y : ℝ) (b : ℕ → ℂ) (v : ℝ) {q : ℕ} (χ : DirichletCharacter ℂ q) (m : ℕ) => b m * χ (m : ZMod q) - delta χ * v / Real.log Y) Y b v χ m‖ ^ 2)) := by
      intro χ _
      exact saffari_mid561 Y T hY hT hTY ((fun (Y : ℝ) (b : ℕ → ℂ) (v : ℝ) {q : ℕ} (χ : DirichletCharacter ℂ q) (m : ℕ) => b m * χ (m : ZMod q) - delta χ * v / Real.log Y) Y b v χ)
    have hs := Finset.sum_le_sum h1
    rw [← Finset.mul_sum] at hs
    rw [Finset.sum_add_distrib] at hs
    exact hs
  have hAB : (∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)) \ E,
        ∫ p in (Set.uIoc (Y - T / 2) (2 * Y) ×ˢ
          Set.uIoc (3 * T / (2 * Y)) (2 * (3 * T / (2 * Y)))), ‖∑ m ∈ ((fun (Y : ℝ) => Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊) Y).filter (fun m : ℕ => p.1 ≤ (m : ℝ) ∧ (m : ℝ) ≤ p.1 * (1 + p.2)), (fun (Y : ℝ) (b : ℕ → ℂ) (v : ℝ) {q : ℕ} (χ : DirichletCharacter ℂ q) (m : ℕ) => b m * χ (m : ZMod q) - delta χ * v / Real.log Y) Y b v χ m‖ ^ 2)
      + (∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)) \ E,
        ∫ p in (Set.uIoc (Y - T / 2) (2 * Y) ×ˢ
          Set.uIoc (3 * T / (2 * Y)) (2 * (3 * T / (2 * Y)))), ‖∑ m ∈ ((fun (Y : ℝ) => Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊) Y).filter (fun m : ℕ => (p.1 + T / 2) ≤ (m : ℝ) ∧ (m : ℝ) ≤ p.1 * (1 + p.2)), (fun (Y : ℝ) (b : ℕ → ℂ) (v : ℝ) {q : ℕ} (χ : DirichletCharacter ℂ q) (m : ℕ) => b m * χ (m : ZMod q) - delta χ * v / Real.log Y) Y b v χ m‖ ^ 2)
      ≤ M * (3 * T / (2 * Y)) + 2 * M * (6 * T / Y - T / (6 * Y)) := by
    linarith [hA, hB]
  have hstep : (∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)) \ E,
        ∫ y in (Y - T / 2)..(3 * Y - T / 4), ‖∑ m ∈ ((fun (Y : ℝ) => Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊) Y).filter (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + T / 2), (fun (Y : ℝ) (b : ℕ → ℂ) (v : ℝ) {q : ℕ} (χ : DirichletCharacter ℂ q) (m : ℕ) => b m * χ (m : ZMod q) - delta χ * v / Real.log Y) Y b v χ m‖ ^ 2)
      ≤ (2 / (3 * T / (2 * Y))) *
        (M * (3 * T / (2 * Y)) + 2 * M * (6 * T / Y - T / (6 * Y))) := by
    have hpos : (0:ℝ) ≤ 2 / (3 * T / (2 * Y)) := by positivity
    have h1 : (2 / (3 * T / (2 * Y))) *
        ((∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)) \ E,
            ∫ p in (Set.uIoc (Y - T / 2) (2 * Y) ×ˢ
              Set.uIoc (3 * T / (2 * Y)) (2 * (3 * T / (2 * Y)))),
              ‖∑ m ∈ ((fun (Y : ℝ) => Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊) Y).filter
                (fun m : ℕ => p.1 ≤ (m : ℝ) ∧ (m : ℝ) ≤ p.1 * (1 + p.2)),
                (fun (Y : ℝ) (b : ℕ → ℂ) (v : ℝ) {q : ℕ} (χ : DirichletCharacter ℂ q) (m : ℕ) => b m * χ (m : ZMod q) - delta χ * v / Real.log Y) Y b v χ m‖ ^ 2)
          + (∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)) \ E,
            ∫ p in (Set.uIoc (Y - T / 2) (2 * Y) ×ˢ
              Set.uIoc (3 * T / (2 * Y)) (2 * (3 * T / (2 * Y)))),
              ‖∑ m ∈ ((fun (Y : ℝ) => Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊) Y).filter
                (fun m : ℕ => (p.1 + T / 2) ≤ (m : ℝ) ∧ (m : ℝ) ≤ p.1 * (1 + p.2)),
                (fun (Y : ℝ) (b : ℕ → ℂ) (v : ℝ) {q : ℕ} (χ : DirichletCharacter ℂ q) (m : ℕ) => b m * χ (m : ZMod q) - delta χ * v / Real.log Y) Y b v χ m‖ ^ 2))
        ≤ (2 / (3 * T / (2 * Y))) *
          (M * (3 * T / (2 * Y)) + 2 * M * (6 * T / Y - T / (6 * Y))) :=
      mul_le_mul_of_nonneg_left hAB hpos
    exact le_trans hfin h1
  have hconv : (∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)) \ E,
        ∫ y in (Y - T / 2)..(3 * Y - T / 4),
          ‖∑ m ∈ ((fun (Y : ℝ) => Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊) Y).filter
            (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + y * (T / (2 * y))),
            (fun (Y : ℝ) (b : ℕ → ℂ) (v : ℝ) {q : ℕ} (χ : DirichletCharacter ℂ q) (m : ℕ) => b m * χ (m : ZMod q) - delta χ * v / Real.log Y) Y b v χ m‖ ^ 2)
      = ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)) \ E,
        ∫ y in (Y - T / 2)..(3 * Y - T / 4),
          ‖∑ m ∈ ((fun (Y : ℝ) => Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊) Y).filter
            (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + T / 2),
            (fun (Y : ℝ) (b : ℕ → ℂ) (v : ℝ) {q : ℕ} (χ : DirichletCharacter ℂ q) (m : ℕ) => b m * χ (m : ZMod q) - delta χ * v / Real.log Y) Y b v χ m‖ ^ 2 := by
    refine Finset.sum_congr rfl (fun χ _ => ?_)
    apply intervalIntegral.integral_congr
    intro y hy
    rw [Set.uIcc_of_le (by linarith : Y - T / 2 ≤ 3 * Y - T / 4)] at hy
    have hypos : 0 < y := by linarith [hy.1]
    have hy0 : y ≠ 0 := ne_of_gt hypos
    have hz : y + y * (T / (2 * y)) = y + T / 2 := by
      field_simp
    dsimp only
    rw [hz]
  rw [hconv]
  refine hstep.trans ?_
  have hc : (2 / (3 * T / (2 * Y))) *
      (M * (3 * T / (2 * Y)) + 2 * M * (6 * T / Y - T / (6 * Y))) = (158 / 9) * M := by
    have hD : (3 * T / (2 * Y)) ≠ 0 := ne_of_gt hDpos
    have hTpos : T ≠ 0 := ne_of_gt hT
    have hYne : Y ≠ 0 := ne_of_gt hYpos
    field_simp
    ring
  rw [hc]
  nlinarith [hM]



/-- The sealed target, assembled from the four leaves above. Step one drops the
empty lower half of the y range, step two translates the two sided fixed window
to the one sided window, step three rewrites its length as a multiplicative
parameter at the centre, and step four applies the multiplicative window bound.
The constant is the one supplied by the last leaf. -/
private theorem leaf_saffari_vaughan561_split :
    ∃ V : ℝ, 0 < V ∧ ∀ Y T : ℝ, 1 ≤ Y → 0 < T → T ≤ Y →
      ∀ (b : ℕ → ℂ) (v : ℝ) (q : ℕ) (E : Finset (DirichletCharacter ℂ q)) (M : ℝ),
        0 ≤ M →
        (∀ z : ℝ, T / (6 * Y) ≤ z → z ≤ 6 * T / Y →
          (fun (Y z : ℝ) (b : ℕ → ℂ) (v : ℝ) (q : ℕ) (E : Finset (DirichletCharacter ℂ q)) =>
  ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)) \ E,
    ∫ y in (Y / 2)..(3 * Y),
      ‖∑ m ∈ (Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊).filter
          (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + y * z),
        (fun m : ℕ => b m * χ (m : ZMod q) - delta χ * v / Real.log Y) m‖ ^ 2) Y z b v q E ≤ M) →
        (fun (Y T : ℝ) (b : ℕ → ℂ) (v : ℝ) (q : ℕ) (E : Finset (DirichletCharacter ℂ q)) =>
  ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)) \ E,
    ∫ y in (Y / 2)..(3 * Y),
      ‖∑ m ∈ (Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊).filter
          (fun m : ℕ => y - T / 4 ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + T / 4),
        (fun m : ℕ => b m * χ (m : ZMod q) - delta χ * v / Real.log Y) m‖ ^ 2) Y T b v q E ≤ V * M := by
  obtain ⟨C, hCpos, hC⟩ := leaf_multiplicative_windows_bound_diagonal561
  refine ⟨C, hCpos, ?_⟩
  intro Y T hY hT hTY b v q E M hM hmulti
  exact (leaf_fixed_window_empty_below561 Y T hY hT hTY b v q E).trans_le
    ((leaf_window_translation561 Y T hY hT hTY b v q E).trans_le
      ((leaf_window_parameter_scale561 Y T hY hT hTY b v q E).trans
        (hC Y T hY hT hTY b v q E M hM hmulti)))

end S4Helpers


/-- LEAF: P0069 pages 9 and 10, display 2.11 reduced to 2.12, 2.13 and 2.15, the uniform
local minor arc energy of S2, now with the coprimality support of b used tacitly on
pages 7 to 9. Corrected form of Section2MS.leaf_minor_local_energy512, which is false
without the support condition. Class HARD. -/
theorem leaf_minor_local_energy512_coprime :
    ∀ B : ℝ, ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ →
      Theorem2With ε B (fun _ b _ _ _ => CoprimeSupport ε b →
        ∀ L : ℝ, 0 < L → ∃ D₀ : ℝ, ∀ D : ℝ, D₀ ≤ D →
          ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ ζ : ℝ,
            localMinorEnergy512 ε D x (b x) ζ ≤
              C * length512 ε x * Real.log x ^ (-L)) := by

  intro B
  obtain ⟨ε₀, hε₀, hlocal⟩ := s4_local_energy_from_characters_coprime B
  obtain ⟨G, hG, hGall⟩ := s561_leaf_gallagher
  obtain ⟨V, hV, hSV⟩ := leaf_saffari_vaughan561_split
  refine ⟨ε₀, hε₀, ?_⟩
  intro ε hε he a b u v E
  dsimp only
  intro h1 h2 h3 h4 h5 hcop
  apply hlocal ε hε he a b u v E h1 h2 h3 h4 h5 hcop
  intro A hA
  obtain ⟨C₀, hC₀⟩ := h5 A hA
  let C : ℝ := max (max C₀ 3) (G * V * |C₀|)
  refine ⟨C, fun x hx q hq hqQ => ?_⟩
  have hxC : C₀ ≤ x := (le_max_left _ _).trans ((le_max_left _ _).trans hx)
  have hx3 : 3 ≤ x := (le_max_right _ _).trans ((le_max_left _ _).trans hx)
  have hY : 1 ≤ length512 ε x :=
    Real.one_le_rpow (by linarith) (by linarith)
  have hQ : 1 ≤ order512 ε x := hq.trans hqQ
  let Y := length512 ε x
  let T : ℝ := (q : ℝ) * order512 ε x
  have hY0 : 0 ≤ Y := by dsimp [Y]; linarith
  have hT : 0 < T := by
    dsimp [T]
    exact mul_pos (by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hq))
      (by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hQ))
  have hTY : T ≤ Y := by
    calc
      T ≤ (order512 ε x : ℝ) ^ 2 := by
        dsimp [T]
        rw [pow_two]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hqQ) (Nat.cast_nonneg _)
      _ ≤ Y := s561_order_square_le_length ε x hY
  let M : ℝ := |C₀| * T ^ 2 * Y * Real.log x ^ (-A)
  have hlog0 : 0 < Real.log x := Real.log_pos (by linarith)
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hmulti (z : ℝ) (hz0 : T / (6 * Y) ≤ z) (hz1 : z ≤ 6 * T / Y) :
      (fun (Y z : ℝ) (b : ℕ → ℂ) (v : ℝ) (q : ℕ) (E : Finset (DirichletCharacter ℂ q)) =>
  ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)) \ E,
    ∫ y in (Y / 2)..(3 * Y),
      ‖∑ m ∈ (Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊).filter
          (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + y * z),
        (fun m : ℕ => b m * χ (m : ZMod q) - delta χ * v / Real.log Y) m‖ ^ 2) Y z (b x) v q (E A x q) ≤ M := by
    have hh := (hC₀ x hxC q hq hqQ).2 z hz0
      (by simpa [T, Y, length512, order512, mul_assoc] using hz1)
    change (fun (Y z : ℝ) (b : ℕ → ℂ) (v : ℝ) (q : ℕ) (E : Finset (DirichletCharacter ℂ q)) =>
  ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)) \ E,
    ∫ y in (Y / 2)..(3 * Y),
      ‖∑ m ∈ (Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊).filter
          (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + y * z),
        (fun m : ℕ => b m * χ (m : ZMod q) - delta χ * v / Real.log Y) m‖ ^ 2) Y z (b x) v q (E A x q) ≤
      C₀ * T ^ 2 * Y * Real.log x ^ (-A) at hh
    exact hh.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_abs_self C₀) (sq_nonneg T)) hY0)
      (Real.rpow_nonneg hlog0.le _))
  have hfixed := hSV Y T hY hT hTY (b x) v q (E A x q) M hM hmulti
  have henergy := hGall Y T hY hT hTY (b x) v q (E A x q)
  calc
    (fun (Y T : ℝ) (b : ℕ → ℂ) (v : ℝ) (q : ℕ) (E : Finset (DirichletCharacter ℂ q)) =>
  ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)) \ E,
    ∫ t in (-1 / T)..(1 / T),
      ‖polynomial512 (Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊)
        (fun m : ℕ => b m * χ (m : ZMod q) - delta χ * v / Real.log Y) t‖ ^ 2) Y T (b x) v q (E A x q) ≤
        G / T ^ 2 * (fun (Y T : ℝ) (b : ℕ → ℂ) (v : ℝ) (q : ℕ) (E : Finset (DirichletCharacter ℂ q)) =>
  ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)) \ E,
    ∫ y in (Y / 2)..(3 * Y),
      ‖∑ m ∈ (Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊).filter
          (fun m : ℕ => y - T / 4 ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + T / 4),
        (fun m : ℕ => b m * χ (m : ZMod q) - delta χ * v / Real.log Y) m‖ ^ 2) Y T (b x) v q (E A x q) := henergy
    _ ≤ G / T ^ 2 * (V * M) := mul_le_mul_of_nonneg_left hfixed (by positivity)
    _ = (G * V * |C₀|) * Y * Real.log x ^ (-A) := by
      dsimp [M]
      field_simp [ne_of_gt hT]
    _ ≤ C * Y * Real.log x ^ (-A) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_right _ _) hY0)
        (Real.rpow_nonneg hlog0.le _)


/-- P0069 page 6 display 2.3, proved on pages 8 to 10: the minor arc mean square under
the coprimality support of b. Same proof as Section2MS.leaf_minor_arc_mean_square512,
the proved kernel reduction plus the corrected local energy leaf. CONDITIONAL. -/
theorem minor_arc_mean_square512_coprime :
    ∀ B : ℝ, ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ →
      Theorem2With ε B (fun a b _ _ _ => CoprimeSupport ε b →
        ∀ A : ℝ, 0 < A → ∃ D₀ : ℝ, ∀ D : ℝ, D₀ ≤ D →
          ∃ C : ℝ, ∀ x : ℝ, C ≤ x →
            minorError512 ε D x (a x) (b x) ≤ C * scale512 ε A x) := by
  intro B
  obtain ⟨ε₁, hε₁, hkernel⟩ := leaf_minor_kernel_reduction512 B
  obtain ⟨ε₂, hε₂, hlocal⟩ := leaf_minor_local_energy512_coprime B
  refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, fun ε hε hε₀ a b u v E h1 h2 h3 h4 h5 hcop => ?_⟩
  exact (hkernel ε hε (lt_of_lt_of_le hε₀ (min_le_left _ _)) a b u v E h1 h2 h3 h4 h5)
    (hlocal ε hε (lt_of_lt_of_le hε₀ (min_le_right _ _)) a b u v E h1 h2 h3 h4 h5 hcop)

/-- P0069 page 6: the mean square display from the major arc leaf 2.2, unchanged, and the
corrected minor arc estimate 2.3. Twin of Section2MS.section2_mean_square. CONDITIONAL. -/
theorem section2_mean_square_coprime :
    ∀ B : ℝ, ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ →
      Theorem2With ε B (fun a b u v _ => CoprimeSupport ε b → MeanSquare ε a b u v) := by
  intro B
  obtain ⟨ε₁, hε₁, hmajor⟩ := leaf_major_arc_mean_square512 B
  obtain ⟨ε₂, hε₂, hminor⟩ := minor_arc_mean_square512_coprime B
  refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, fun ε hε hε₀ a b u v E h1 h2 h3 h4 h5 hcop => ?_⟩
  exact meanSquare_of_arcs512 ε a b u v
    (hmajor ε hε (lt_of_lt_of_le hε₀ (min_le_left _ _)) a b u v E h1 h2 h3 h4 h5)
    (hminor ε hε (lt_of_lt_of_le hε₀ (min_le_right _ _)) a b u v E h1 h2 h3 h4 h5 hcop)

/-- P0069 page 3, Theorem 2 with u v ≠ 0 and the coprimality support of b, by the page 6
reduction conclusion_of_meanSquare. Twin of Section2MS.theorem2_paper_nondegenerate.
CONDITIONAL. -/
theorem theorem2_coprime_nondegenerate :
    ∀ B : ℝ, ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ →
      Theorem2With ε B (fun a b u v _ =>
        CoprimeSupport ε b → u * v ≠ 0 → Conclusion ε a b u v) := by
  intro B
  obtain ⟨ε₀, hε₀, h⟩ := section2_mean_square_coprime B
  refine ⟨ε₀, hε₀, fun ε hε hεε a b u v E h1 h2 h3 h4 h5 hcop huv => ?_⟩
  exact conclusion_of_meanSquare ε hε a b u v huv (h ε hε hεε a b u v E h1 h2 h3 h4 h5 hcop)

/-- Corrected Theorem 2 of P0069 page 3: Section2Q2.Theorem2Pos with the added hypothesis
that b has the coprimality support used tacitly on pages 7 and 9. -/
def Theorem2PosCoprime (ε B : ℝ) : Prop :=
  Theorem2With ε B (fun a b u v _ => CoprimeSupport ε b → 0 < u → 0 < v → Conclusion ε a b u v)

/-- P0069 page 3, the corrected positive Theorem 2 in the window of ε. Twin of
Section2Q2.theorem2Pos_paper_of_leaf. CONDITIONAL on the corrected leaf. -/
theorem theorem2PosCoprime_paper :
    ∀ B : ℝ, ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ → Theorem2PosCoprime ε B := by
  intro B
  obtain ⟨ε₀, hε₀, h⟩ := theorem2_coprime_nondegenerate B
  refine ⟨ε₀, hε₀, fun ε hε hεε => ?_⟩
  exact theorem2With_mono (fun _ _ u v _ hc hs hu hv => hc hs (mul_ne_zero hu.ne' hv.ne'))
    (h ε hε hεε)

end LeanLab.BHP1997.Theorem1CoprimeTwinS72

namespace LeanLab.BHP1997.DecompC165b.CoprimeTwinS72
open Classical Complex Decomp132
open LeanLab.BHP1997.Theorem1CoprimeTwinS72

section
open LeanLab.BHP1997.DecompC165d LeanLab.BHP1997.Task308

/-- Page 53, a prime factor of n other than p1 is a prime factor of n / p1. -/
private theorem s130_mem_primeFactors_div {n p1 r : ℕ} (hp1 : p1 ∈ n.primeFactors)
    (hr : r ∈ n.primeFactors) (hne : r ≠ p1) : r ∈ (n / p1).primeFactors := by
  have hp' := Nat.mem_primeFactors.mp hp1
  have hr' := Nat.mem_primeFactors.mp hr
  have hn : n = p1 * (n / p1) := (Nat.mul_div_cancel' hp'.2.1).symm
  refine Nat.mem_primeFactors.mpr ⟨hr'.1, ?_, ?_⟩
  · have h1 : r ∣ p1 * (n / p1) := hn ▸ hr'.2.1
    rcases (Nat.Prime.dvd_mul hr'.1).mp h1 with h | h
    · exact absurd ((Nat.prime_dvd_prime_iff_eq hr'.1 hp'.1).mp h) hne
    · exact h
  · intro h0
    rw [h0, mul_zero] at hn
    exact hp'.2.2 hn

/-- Page 53, ψ(n, w) vanishes when n has a prime factor below w. -/
private theorem s130_upperRough_eq_zero {n p : ℕ} {w : ℝ} (hp : p ∈ n.primeFactors) (hpw : (p : ℝ) < w) :
    upperRough n w = 0 := by
  unfold upperRough
  rw [if_neg]
  intro h
  linarith [h p hp]

/-- Page 3 and page 53: the Farey order Q is below Y to the power c1, since Q is at most
Y to the power θ2/2 over 2 and θ2/2 < c1. -/
private theorem s130_order_lt_c1 {ε x : ℝ} (hε8 : ε ≤ 1 / 10 ^ 8) (hY : 1 ≤ x ^ (11 / 20 + ε)) :
    (Section2MS.order512 ε x : ℝ) < (x ^ (11 / 20 + ε)) ^ upperC1 ε := by
  have hY0 : 0 ≤ x ^ (11 / 20 + ε) := by linarith
  have hfl : (Section2MS.order512 ε x : ℝ) ≤
      ((x ^ (11 / 20 + ε)) ^ (2 * (1 / 16 - 1 / 10 ^ 5) : ℝ)) ^ (1 / 2 : ℝ) / 2 := by
    unfold Section2MS.order512 Section2MS.length512
    exact Nat.floor_le (by positivity)
  rw [← Real.rpow_mul hY0] at hfl
  have h1 : (x ^ (11 / 20 + ε)) ^ ((2 * (1 / 16 - 1 / 10 ^ 5) : ℝ) * (1 / 2)) ≤
      (x ^ (11 / 20 + ε)) ^ upperC1 ε :=
    Real.rpow_le_rpow_of_exponent_le hY (by unfold upperC1; norm_num; linarith)
  have h2 : 0 < (x ^ (11 / 20 + ε)) ^ upperC1 ε := Real.rpow_pos_of_pos (by linarith) _
  linarith

/-- Page 51: a prime p dividing m but not the product P of the removed primes divides
m / P. -/
private theorem s130_prime_dvd_div_of_not_dvd {p m P : ℕ} (hp : p.Prime) (hpm : p ∣ m) (hP : P ∣ m)
    (hpP : ¬ p ∣ P) : p ∣ m / P := by
  have hn : m = P * (m / P) := (Nat.mul_div_cancel' hP).symm
  have h1 : p ∣ P * (m / P) := hn ▸ hpm
  rcases (Nat.Prime.dvd_mul hp).mp h1 with h | h
  · exact absurd h hpP
  · exact h

/-- Page 51: a prime below every prime of a list of primes does not divide one of them. -/
private theorem s130_prime_not_dvd_of_lt {p r : ℕ} (hp : p.Prime) (hr : r.Prime) (hpr : p < r) :
    ¬ p ∣ r := by
  intro h
  have := (Nat.prime_dvd_prime_iff_eq hp hr).mp h
  omega

/-- Page 51 display 5.15: ψ(n, r) vanishes when a prime p < r divides n. -/
private theorem s130_rough_eq_zero {n r p : ℕ} (hp : p.Prime) (hpn : p ∣ n) (hpr : p < r) :
    LowerShortC165.rough n r = 0 := by
  unfold LowerShortC165.rough
  rw [if_neg]
  intro h
  have := h p hp hpn
  omega

/-- Pages 50 and 51: a prime whose exponent β = log r / log Z is at least c1 is at least
Z to the power c1. -/
private theorem s130_le_of_expo {ε x c : ℝ} {r : ℕ} (hZ : 1 < LowerShortC165.scaleZ ε x) (hr : 0 < r)
    (h : c ≤ LowerShortC165.expo ε x r) :
    LowerShortC165.scaleZ ε x ^ c ≤ (r : ℝ) := by
  unfold LowerShortC165.expo at h
  have hl : 0 < Real.log (LowerShortC165.scaleZ ε x) := Real.log_pos hZ
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  have h2 : c * Real.log (LowerShortC165.scaleZ ε x) ≤ Real.log r := by
    rwa [le_div_iff₀ hl] at h
  rw [← Real.log_le_log_iff (Real.rpow_pos_of_pos (by linarith) _) hr',
    Real.log_rpow (by linarith)]
  exact h2

/-- P0069 page 50 display 5.15 and page 51, the support of the raw lower coefficient:
the prime term and every deleted term of E2 and E4 carries the indicator ψ(n, p) with p at
least Z to the power c1, so for large x the raw coefficient vanishes on m in J sharing a
factor with some q ≤ Q, since Q is below Y to the power θ2/2 and c1 exceeds θ2/2.
PROVED. -/
private theorem s130_lower_raw_rough_support {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) :
    ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ m ∈ rightInterval ε x,
      ∀ q : ℕ, 1 ≤ q → q ≤ Section2MS.order512 ε x → Nat.gcd m q ≠ 1 →
        LowerShortC165.rawLower ε x m = 0 := by
  refine ⟨1, fun x hx m hm q hq hqQ hg => ?_⟩
  have hY : 1 ≤ x ^ (11 / 20 + ε) := Real.one_le_rpow hx (by linarith)
  have hQ := s130_order_lt_c1 hε8 hY
  have hZ : 1 < LowerShortC165.scaleZ ε x := by
    unfold LowerShortC165.scaleZ LowerShortC165.shortY
    linarith
  have hc1 : (0 : ℝ) ≤ upperC1 ε := by unfold upperC1; norm_num; linarith
  have hYZ : (x ^ (11 / 20 + ε)) ^ upperC1 ε ≤ LowerShortC165.scaleZ ε x ^ upperC1 ε := by
    apply Real.rpow_le_rpow (by linarith) _ hc1
    unfold LowerShortC165.scaleZ LowerShortC165.shortY
    linarith
  obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hg
  have hpm : p ∣ m := hpd.trans (Nat.gcd_dvd_left m q)
  have hpq : p ≤ q := Nat.le_of_dvd hq (hpd.trans (Nat.gcd_dvd_right m q))
  have hpY : (p : ℝ) < (x ^ (11 / 20 + ε)) ^ upperC1 ε := by
    have h1 : (p : ℝ) ≤ q := by exact_mod_cast hpq
    have h2 : (q : ℝ) ≤ Section2MS.order512 ε x := by exact_mod_cast hqQ
    linarith
  have hpZ : (p : ℝ) < LowerShortC165.scaleZ ε x ^ upperC1 ε := lt_of_lt_of_le hpY hYZ
  -- the prime term: m > Y > Y ^ c1 > p, so m is not prime
  have hW : primeWeight m = 0 := by
    unfold primeWeight
    rw [if_neg]
    intro hmp
    have hpe : p = m := ((Nat.prime_dvd_prime_iff_eq hp hmp).mp hpm)
    have hmY : x ^ (11 / 20 + ε) < (m : ℝ) :=
      (Nat.floor_lt (by linarith)).mp (Finset.mem_Ioc.mp hm).1
    have hc1' : upperC1 ε ≤ 1 := by unfold upperC1; norm_num; linarith
    have hY1 : (x ^ (11 / 20 + ε)) ^ upperC1 ε ≤ x ^ (11 / 20 + ε) :=
      Real.rpow_le_self_of_one_le hY hc1'
    have : (p : ℝ) = m := by exact_mod_cast hpe
    linarith
  -- the E2 terms: p2 ≥ Z ^ c1 > p, and ψ(m / (p1 p2), p2) = 0
  have h2 : LowerShortC165.lowerTwoTerms ε x m = 0 := by
    unfold LowerShortC165.lowerTwoTerms
    apply Finset.sum_eq_zero
    intro p1 _
    apply Finset.sum_eq_zero
    intro p2 _
    split_ifs with hc
    · obtain ⟨hp1, hp2, h21, hdvd, hdisc⟩ := hc
      have hb := s130_le_of_expo hZ hp2.pos hdisc.1
      have hpp2 : p < p2 := by
        have : (p : ℝ) < p2 := by unfold upperC1 at hpZ; linarith
        exact_mod_cast this
      have hnd : ¬ p ∣ p1 * p2 := by
        intro h
        rcases (Nat.Prime.dvd_mul hp).mp h with h | h
        · exact s130_prime_not_dvd_of_lt hp hp1 (by omega) h
        · exact s130_prime_not_dvd_of_lt hp hp2 hpp2 h
      exact s130_rough_eq_zero hp (s130_prime_dvd_div_of_not_dvd hp hpm hdvd hnd) hpp2
    · rfl
  -- the E4 terms: p4 ≥ Z ^ c1 > p, and ψ(m / (p1 p2 p3 p4), p4) = 0
  have h4 : LowerShortC165.lowerFourTerms ε x m = 0 := by
    unfold LowerShortC165.lowerFourTerms
    apply Finset.sum_eq_zero
    intro p1 _
    apply Finset.sum_eq_zero
    intro p2 _
    apply Finset.sum_eq_zero
    intro p3 _
    apply Finset.sum_eq_zero
    intro p4 _
    split_ifs with hc
    · obtain ⟨hp1, hp2, hp3, hp4, h21, h32, h43, hdvd, hreg⟩ := hc
      have hb := s130_le_of_expo hZ hp4.pos hreg.1
      have hpp4 : p < p4 := by
        have : (p : ℝ) < p4 := by unfold upperC1 at hpZ; linarith
        exact_mod_cast this
      have hnd : ¬ p ∣ p1 * p2 * p3 * p4 := by
        intro h
        rcases (Nat.Prime.dvd_mul hp).mp h with h | h
        · rcases (Nat.Prime.dvd_mul hp).mp h with h | h
          · rcases (Nat.Prime.dvd_mul hp).mp h with h | h
            · exact s130_prime_not_dvd_of_lt hp hp1 (by omega) h
            · exact s130_prime_not_dvd_of_lt hp hp2 (by omega) h
          · exact s130_prime_not_dvd_of_lt hp hp3 (by omega) h
        · exact s130_prime_not_dvd_of_lt hp hp4 hpp4 h
      exact s130_rough_eq_zero hp (s130_prime_dvd_div_of_not_dvd hp hpm hdvd hnd) hpp4
    · rfl
  unfold LowerShortC165.rawLower
  rw [hW, h2, h4]
  ring

/-- P0069 page 53, the support of the raw upper coefficient g - h + j - kept part of k:
each of the four terms carries ψ(n, w) with w at least Y to the power c1 and its primes p1,
p2, p3 at least Y to the power c1, so for large x the raw coefficient vanishes on m in J
sharing a factor with some q ≤ Q. PROVED. -/
private theorem s130_upper_raw_rough_support {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) :
    ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ m ∈ rightInterval ε x,
      ∀ q : ℕ, 1 ≤ q → q ≤ Section2MS.order512 ε x → Nat.gcd m q ≠ 1 →
        upperRawWeight ε (x ^ (11 / 20 + ε)) m = 0 := by
  refine ⟨1, fun x hx m hm q hq hqQ hg => ?_⟩
  have hY : 1 ≤ x ^ (11 / 20 + ε) := Real.one_le_rpow hx (by linarith)
  have hQ := s130_order_lt_c1 hε8 hY
  set Y := x ^ (11 / 20 + ε) with hYdef
  obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hg
  have hpm' : p ∣ m := hpd.trans (Nat.gcd_dvd_left m q)
  have hpq : p ≤ q := Nat.le_of_dvd hq (hpd.trans (Nat.gcd_dvd_right m q))
  have hm0 : m ≠ 0 := by
    have := (Finset.mem_Ioc.mp hm).1
    omega
  have hpm : p ∈ m.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpm', hm0⟩
  have hpY : (p : ℝ) < Y ^ upperC1 ε := by
    have h1 : (p : ℝ) ≤ q := by exact_mod_cast hpq
    have h2 : (q : ℝ) ≤ Section2MS.order512 ε x := by exact_mod_cast hqQ
    linarith
  have hG : upperG ε Y m = 0 := s130_upperRough_eq_zero hpm hpY
  have hH : upperH ε Y m = 0 := by
    unfold upperH
    apply Finset.sum_eq_zero
    intro p1 hp1
    have hp1' := Finset.mem_filter.mp hp1
    have hne1 : p ≠ p1 := by rintro rfl; linarith [hp1'.2.1]
    exact s130_upperRough_eq_zero (s130_mem_primeFactors_div hp1'.1 hpm hne1) hpY
  have hJ : upperJ ε Y m = 0 := by
    unfold upperJ
    apply Finset.sum_eq_zero
    intro p1 hp1
    have hp1' := Finset.mem_filter.mp hp1
    have hne1 : p ≠ p1 := by rintro rfl; linarith [hp1'.2.1]
    have hpm1 := s130_mem_primeFactors_div hp1'.1 hpm hne1
    apply Finset.sum_eq_zero
    intro p2 hp2
    have hp2' := Finset.mem_filter.mp hp2
    have hne2 : p ≠ p2 := by rintro rfl; linarith [hp2'.2.1]
    exact s130_upperRough_eq_zero (s130_mem_primeFactors_div hp2'.1 hpm1 hne2) hpY
  have hK : upperKept ε Y m = 0 := by
    unfold upperKept
    apply Finset.sum_eq_zero
    intro p1 hp1
    have hp1' := Finset.mem_filter.mp hp1
    have hne1 : p ≠ p1 := by rintro rfl; linarith [hp1'.2.1]
    have hpm1 := s130_mem_primeFactors_div hp1'.1 hpm hne1
    apply Finset.sum_eq_zero
    intro p2 hp2
    have hp2' := Finset.mem_filter.mp hp2
    have hne2 : p ≠ p2 := by rintro rfl; linarith [hp2'.2.1]
    have hpm2 := s130_mem_primeFactors_div hp2'.1 hpm1 hne2
    apply Finset.sum_eq_zero
    intro p3 hp3
    have hp3' := Finset.mem_filter.mp hp3
    have hne3 : p ≠ p3 := by rintro rfl; linarith [hp3'.2.1]
    have hpm3 := s130_mem_primeFactors_div hp3'.1 hpm2 hne3
    split_ifs
    · exact s130_upperRough_eq_zero hpm3 (lt_of_lt_of_le hpY hp3'.2.1)
    · rfl
  unfold upperRawWeight
  rw [hG, hH, hJ, hK]
  ring

/-- Page 51: the normalized lower weight b0 has the coprimality support. PROVED from
s130_lower_raw_rough_support. -/
private theorem s130_lower_coprime_support (ω : ℝ → ℝ) {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) :
    CoprimeSupport ε (fun x m => (LowerShortC165.lowerShortWeight ω ε x m : ℂ)) := by
  obtain ⟨C, hC⟩ := s130_lower_raw_rough_support hε hε8
  refine ⟨C, fun x hx m hm q hq hqQ hg => ?_⟩
  have h0 := hC x hx m hm q hq hqQ hg
  simp only [LowerShortC165.lowerShortWeight, h0, mul_zero, Complex.ofReal_zero]

/-- Page 53: the normalized upper weight b1 has the coprimality support, for every
rescaling factor lam. PROVED from s130_upper_raw_rough_support. -/
private theorem s130_upper_coprime_support (lam : ℝ → ℕ → ℝ) {ε : ℝ} (hε : 0 < ε)
    (hε8 : ε ≤ 1 / 10 ^ 8) :
    CoprimeSupport ε (fun x m => (upperNormCoeff ε lam x m : ℂ)) := by
  obtain ⟨C, hC⟩ := s130_upper_raw_rough_support hε hε8
  refine ⟨C, fun x hx m hm q hq hqQ hg => ?_⟩
  have h0 := hC x hx m hm q hq hqQ hg
  simp only [upperNormCoeff, h0, mul_zero, ite_self, Complex.ofReal_zero]

/-- Pages 43 to 52: twin of DecompC165d.lower_short_weight with the explicit weight
LowerShortC165.lowerShortWeight and its coprimality support. Same proof as
DecompC165d.lower_short_weight_analytic and DecompC165d.lower_short_weight. CONDITIONAL. -/
private theorem s130_lower_short_weight_coprime (h4 : Thm4.Theorem4Paper) (h9 : MeanValue132.Lemma9) :
    ∃ B0 η : ℝ, 0 < η ∧ ∀ B ε : ℝ, B0 ≤ B → 0 < ε → ε < η →
      ∃ (v0 : ℝ) (b0 : ℝ → ℕ → ℝ),
        0.05 < v0 ∧ RightConditions ε B v0 b0 ∧
        (∃ X : ℝ, ∀ x : ℝ, X ≤ x →
          ∀ m ∈ rightInterval ε x, b0 x m ≤ primeWeight m) ∧
        CoprimeSupport ε (fun x m => (b0 x m : ℂ)) := by
  obtain ⟨ω, hω, hz⟩ := Task308.buchstab_model_exists
  refine ⟨4, 1/10^8, by norm_num, ?_⟩
  intro B ε hB hε hεη
  have hε8 : ε ≤ 1/10^8 := hεη.le
  refine ⟨LowerShortC165.lowerV0 ω ε, LowerShortC165.lowerShortWeight ω ε,
    lower_density_of_e2_bound hω hz hε.le hε8
      (lower_two_integral_bound hω hz hε.le hε8) le_rfl,
    ⟨LowerShortC165.lowerShortWeight_divisor_bound ω ε hB,
      LowerShortC165.lower_short_distribution ω hω hz hε hε8,
      LowerShortC165.lower_exceptional_mean_square h4 h9 ω hω hz hε hε8⟩,
    ⟨0, fun x _ m _ => LowerShortC165.lowerShortWeight_le_primeWeight ω ε x m⟩,
    s130_lower_coprime_support ω hε hε8⟩

/-- Page 53: twin of DecompC165d.upper_short_weight with the explicit weight upperNormCoeff
and its coprimality support. Same proof as DecompC165d.upper_short_weight_of_slack_leaf.
CONDITIONAL. -/
private theorem s130_upper_short_weight_coprime (h4 : Thm4.Theorem4Paper) (h9 : MeanValue132.Lemma9) :
    ∃ B0 η : ℝ, 0 < η ∧ ∀ B ε : ℝ, B0 ≤ B → 0 < ε → ε < η →
      ∃ (v1 : ℝ) (b1 : ℝ → ℕ → ℝ),
        v1 < 2.2 ∧ RightConditions ε B v1 b1 ∧
        (∃ X : ℝ, ∀ x : ℝ, X ≤ x →
          ∀ m ∈ rightInterval ε x, primeWeight m ≤ b1 x m) ∧
        CoprimeSupport ε (fun x m => (b1 x m : ℂ)) := by
  obtain ⟨ω, hω, hz⟩ := Task308.buchstab_model_exists
  obtain ⟨B0, η, hη, hrange⟩ := upper_thresholds
  refine ⟨B0, η, hη, fun B ε hB hε hεη => ?_⟩
  obtain ⟨hB0, hε0, hε8⟩ := hrange B ε hB hε hεη
  set P := ω (1/(1/4+(2*(1/16-1/10^5))/8-ε)) / (1/4+(2*(1/16-1/10^5))/8-ε) +
    upperDeletedIntegral ω ε with hP
  have hP22 : P < 2.2 := upper_density_bound hω hz hε0.le hε8 le_rfl
  have hδ : 0 < (2.2 - P) / 2 := by linarith
  obtain ⟨lam, Λ, hlam, ⟨X, hX⟩, hdist, hms⟩ :=
    upper_normalized_raw_conditions_slack h4 h9 hω hz hε0 hε8 hδ
  refine ⟨P + (2.2 - P) / 2, upperNormCoeff ε lam, by linarith,
    Task308.right_conditions_of_parts (upper_norm_coeff_divisor_bound hB0 hε0 hε8 hlam)
      hdist hms, ⟨max X 4, fun x hx m hm => ?_⟩, s130_upper_coprime_support lam hε0 hε8⟩
  exact upper_prime_le_norm_coeff hε0 (le_of_max_le_right hx) hm
    (hX x (le_of_max_le_left hx) m hm)


end

/-- LEAF: P0069 Section 5, pages 25 to 40, the weights b0 and b1 of Section 5 with all the
properties of DecompC165b.section5_weights and in addition the support fact: b0 and b1
vanish on m with a prime factor below Y to the power c1, c1 about 1/8, so, since
Q < Y to the 1/16, b0 x m = b1 x m = 0 whenever m shares a factor with some q ≤ Q.
The lab states the Section 5 weights only existentially, so the support fact is carried
here together with them. Class HARD. -/
theorem section5_weights_coprime (h4 : Thm4.Theorem4Paper) (h9 : MeanValue132.Lemma9) :
    ∃ B0 η : ℝ, 0 < η ∧ ∀ B ε : ℝ, B0 ≤ B → 0 < ε → ε < η →
      ∃ (v0 v1 : ℝ) (b0 b1 : ℝ → ℕ → ℝ),
        0.05 < v0 ∧ v0 ≤ v1 ∧ v1 < 2.2 ∧
        RightConditions ε B v0 b0 ∧ RightConditions ε B v1 b1 ∧
        (∃ X : ℝ, ∀ x : ℝ, X ≤ x →
          ∀ m ∈ rightInterval ε x,
            b0 x m ≤ primeWeight m ∧ primeWeight m ≤ b1 x m) ∧
        CoprimeSupport ε (fun x m => (b0 x m : ℂ)) ∧
        CoprimeSupport ε (fun x m => (b1 x m : ℂ)) := by
  obtain ⟨B0, η0, hη0, h0⟩ := s130_lower_short_weight_coprime h4 h9
  obtain ⟨B1, η1, hη1, h1⟩ := s130_upper_short_weight_coprime h4 h9
  refine ⟨max B0 B1, min η0 η1, lt_min hη0 hη1, ?_⟩
  intro B ε hB hε hεη
  obtain ⟨v0, b0, hv0, hb0, ⟨X0, hs0⟩, hc0⟩ := h0 B ε
    (le_trans (le_max_left _ _) hB) hε (lt_of_lt_of_le hεη (min_le_left _ _))
  obtain ⟨v1, b1, hv1, hb1, ⟨X1, hs1⟩, hc1⟩ := h1 B ε
    (le_trans (le_max_right _ _) hB) hε (lt_of_lt_of_le hεη (min_le_right _ _))
  have hsand : ∀ x : ℝ, max X0 X1 ≤ x → ∀ m ∈ rightInterval ε x,
      b0 x m ≤ primeWeight m ∧ primeWeight m ≤ b1 x m := fun x hx m hm =>
    ⟨hs0 x (le_trans (le_max_left _ _) hx) m hm,
      hs1 x (le_trans (le_max_right _ _) hx) m hm⟩
  have hmono : v0 ≤ v1 := DecompC165b.right_density_mono hε hb0 hb1
    ⟨max X0 X1, fun x hx m hm => (hsand x hx m hm).1.trans (hsand x hx m hm).2⟩
  exact ⟨v0, v1, b0, b1, hv0, hmono, hv1, hb0, hb1, ⟨max X0 X1, hsand⟩, hc0, hc1⟩


/-- Page 3, the corrected Theorem 2 applied to one pair of real weights; copy of
DecompC165b.pair_correlation_pos with the coprimality support of b added. CONDITIONAL. -/
theorem pair_correlation_coprime {ε B u v : ℝ} {a b : ℝ → ℕ → ℝ}
    (h2 : Theorem2PosCoprime ε B) (hu : 0 < u) (hv : 0 < v) (ha : LeftConditions ε B u a)
    (hb : RightConditions ε B v b)
    (hsupp : CoprimeSupport ε (fun x m => (b x m : ℂ))) :
    ∀ A : ℝ, 0 < A → ∃ K C : ℝ, ∀ x : ℝ, C ≤ x →
      ((badSet ε u v K a b x).card : ℝ) <
        x ^ ((11 / 20 + ε) * (2 * (1 / 16 - 1 / 10 ^ 5))) / Real.log x ^ A := by
  obtain ⟨hai, ⟨Ca, hCa⟩, harough⟩ := ha
  obtain ⟨⟨Cb, hCb⟩, hbiii, E, hbiv⟩ := hb
  have hdiv : ∃ C : ℝ, ∀ x k,
      ‖(a x k : ℂ)‖ ≤ C * ((k.divisors.card : ℕ) : ℝ) ^ B ∧
      ‖(b x k : ℂ)‖ ≤ C * ((k.divisors.card : ℕ) : ℝ) ^ B := by
    refine ⟨max Ca Cb, ?_⟩
    intro x k
    have hpow : 0 ≤ ((k.divisors.card : ℕ) : ℝ) ^ B := Real.rpow_nonneg (by positivity) _
    constructor
    · simpa only [Complex.norm_real, Real.norm_eq_abs] using
        (hCa x k).trans (mul_le_mul_of_nonneg_right (le_max_left Ca Cb) hpow)
    · simpa only [Complex.norm_real, Real.norm_eq_abs] using
        (hCb x k).trans (mul_le_mul_of_nonneg_right (le_max_right Ca Cb) hpow)
  have hrough : ∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ k : ℕ,
      Nat.gcd k (Thm2.primorialBelow (Real.log x ^ A)) ≠ 1 → (a x k : ℂ) = 0 := by
    intro A hA
    obtain ⟨C, hC⟩ := harough A hA
    exact ⟨C, fun x hx k hk => by simp [hC x hx k hk]⟩
  have hout := h2 (fun x k => (a x k : ℂ)) (fun x k => (b x k : ℂ)) u v E
    hai hdiv hrough hbiii (by simpa only [sieveQ, rightInterval] using hbiv) hsupp hu hv
  intro A hA
  obtain ⟨K, C, hC⟩ := hout A hA
  refine ⟨K, C, fun x hx => ?_⟩
  have hc := hC x hx
  convert hc using 1
  congr 2
  apply Finset.filter_congr
  intro N hN
  have hconv : (∑ k ∈ leftInterval ε x, ∑ m ∈ rightInterval ε x,
      if k + m = N then (a x k : ℂ) * (b x m : ℂ) else 0) =
      (convolution (leftInterval ε x) (rightInterval ε x) (a x) (b x) N : ℂ) := by
    simp only [convolution, Complex.ofReal_sum]
    apply Finset.sum_congr rfl
    intro k hk
    apply Finset.sum_congr rfl
    intro m hm
    split_ifs <;> simp
  simp only [correlationScale, leftInterval, rightInterval] at *
  rw [hconv]
  simp only [← Complex.ofReal_mul, ← Complex.ofReal_div, ← Complex.ofReal_sub,
    Complex.norm_real, Real.norm_eq_abs]
  ring_nf
/-- Pages 2 to 4, the correlation transfer; copy of DecompC165b.correlation_transfer_pos
with the corrected Theorem 2 and the support of b0 and b1. CONDITIONAL. -/
theorem correlation_transfer_coprime
    {ε B u0 u1 v0 v1 : ℝ} {a0 a1 b0 b1 : ℝ → ℕ → ℝ}
    (h2 : Theorem2PosCoprime ε B)
    (hε : 0 < ε) (hε1 : ε < 8.8 / 10 ^ 5)
    (hu0 : 0.99 < u0) (hu : u0 ≤ u1) (hu1 : u1 < 1.01)
    (hv0 : 0.05 < v0) (hv : v0 ≤ v1) (hv1 : v1 < 2.2)
    (ha0 : LeftConditions ε B u0 a0) (ha1 : LeftConditions ε B u1 a1)
    (hb0 : RightConditions ε B v0 b0) (hb1 : RightConditions ε B v1 b1)
    (hsupp0 : CoprimeSupport ε (fun x m => (b0 x m : ℂ)))
    (hsupp1 : CoprimeSupport ε (fun x m => (b1 x m : ℂ)))
    (hsand : ∃ X : ℝ, ∀ x : ℝ, X ≤ x →
      (∀ k ∈ leftInterval ε x, a0 x k ≤ primeWeight k ∧ primeWeight k ≤ a1 x k) ∧
      (∀ m ∈ rightInterval ε x, b0 x m ≤ primeWeight m ∧ primeWeight m ≤ b1 x m)) :
    ∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ x : ℝ, C ≤ x →
        ∃ (I J : Finset ℕ) (a0 a1 b0 b1 : ℕ → ℝ) (E : Finset ℕ),
          (∀ k ∈ I, a0 k ≤ primeWeight k ∧ primeWeight k ≤ a1 k) ∧
          (∀ m ∈ J, b0 m ≤ primeWeight m ∧ primeWeight m ≤ b1 m) ∧
          (E.card : ℝ) < x ^ ((11 / 20 + ε) * (2 * (1 / 16 - 1 / 10 ^ 5))) /
            Real.log x ^ A ∧
          ∀ N ∈ Finset.Icc ⌈x⌉₊ ⌊x + x ^ ((11 / 20 + ε) * (2 * (1 / 16 - 1 / 10 ^ 5)))⌋₊,
            Even N → N ∉ E → ∃ r : ℝ, 0 < r ∧
              |convolution I J a0 b1 N - u0 * v1 * r| ≤
                (u0 * v1 + u1 * v0 - u1 * v1) * r / 6 ∧
              |convolution I J a1 b0 N - u1 * v0 * r| ≤
                (u0 * v1 + u1 * v0 - u1 * v1) * r / 6 ∧
              |convolution I J a1 b1 N - u1 * v1 * r| ≤
                (u0 * v1 + u1 * v0 - u1 * v1) * r / 6 := by
  have hpos_u0 : 0 < u0 := by linarith
  have hpos_u1 : 0 < u1 := by linarith
  have hpos_v0 : 0 < v0 := by linarith
  have hpos_v1 : 0 < v1 := by linarith
  intro A hA
  obtain ⟨K01, C01, h01⟩ := pair_correlation_coprime h2 hpos_u0 hpos_v1 ha0 hb1 hsupp1 (A + 1) (by linarith)
  obtain ⟨K10, C10, h10⟩ := pair_correlation_coprime h2 hpos_u1 hpos_v0 ha1 hb0 hsupp0 (A + 1) (by linarith)
  obtain ⟨K11, C11, h11⟩ := pair_correlation_coprime h2 hpos_u1 hpos_v1 ha1 hb1 hsupp1 (A + 1) (by linarith)
  obtain ⟨Xs, hs⟩ := hsand
  let m := u0 * v1 + u1 * v0 - u1 * v1
  have hm : 0 < m := constants15 hu0 hu hu1 hv0 hv hv1
  let D := max 1 (max (max (K01 * |u0 * v1|) (K10 * |u1 * v0|)) (K11 * |u1 * v1|))
  have hD : 0 < D := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have hD01 : K01 * |u0 * v1| ≤ D :=
    le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_right _ _)
  have hD10 : K10 * |u1 * v0| ≤ D :=
    le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_right _ _)
  have hD11 : K11 * |u1 * v1| ≤ D := le_trans (le_max_right _ _) (le_max_right _ _)
  let R := 4 + 6 * D / m
  let X := max (max Xs C01) (max (max C10 C11) (Real.exp (R + 1)))
  refine ⟨X, fun x hx => ?_⟩
  have hxS : Xs ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hx
  have hx01 : C01 ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hx
  have hx10 : C10 ≤ x :=
    le_trans (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_right _ _)) hx
  have hx11 : C11 ≤ x :=
    le_trans (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_right _ _)) hx
  have hxexp : Real.exp (R + 1) ≤ x :=
    le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hx
  have hR : 4 < R := by
    have hp : 0 < 6 * D / m := by positivity
    dsimp [R]
    linarith
  have hx1 : 1 < x := lt_of_lt_of_le
    (Real.one_lt_exp_iff.mpr (by linarith)) hxexp
  have hx0 : 0 < x := by linarith
  have hlogR : R + 1 ≤ Real.log x := by
    simpa using Real.log_le_log (Real.exp_pos _) hxexp
  have hlog : 0 < Real.log x := Real.log_pos hx1
  have hlog3 : 3 < Real.log x := by linarith
  have hDlog : 6 * D ≤ m * Real.log x := by
    have ht : 6 * D / m ≤ Real.log x := by dsimp [R] at hlogR; linarith
    have hh := (div_le_iff₀ hm).mp ht
    nlinarith
  let E01 := badSet ε u0 v1 K01 a0 b1 x
  let E10 := badSet ε u1 v0 K10 a1 b0 x
  let E11 := badSet ε u1 v1 K11 a1 b1 x
  let E := (E01 ∪ E10) ∪ E11
  refine ⟨leftInterval ε x, rightInterval ε x, a0 x, a1 x, b0 x, b1 x, E,
    (hs x hxS).1, (hs x hxS).2, ?_, ?_⟩
  · have hcard : E.card ≤ E01.card + E10.card + E11.card :=
      (Finset.card_union_le _ _).trans
        (Nat.add_le_add_right (Finset.card_union_le _ _) _)
    have hcast : (E.card : ℝ) ≤ (E01.card : ℝ) + (E10.card : ℝ) + (E11.card : ℝ) := by
      exact_mod_cast hcard
    have hc01 := h01 x hx01
    have hc10 := h10 x hx10
    have hc11 := h11 x hx11
    have hsmall : (E.card : ℝ) <
        3 * (x ^ ((11 / 20 + ε) * (2 * (1 / 16 - 1 / 10 ^ 5))) / Real.log x ^ (A + 1)) := by
      dsimp only [E01, E10, E11] at hcast
      linarith
    apply lt_trans hsmall
    rw [← mul_div_assoc, Real.rpow_add hlog, Real.rpow_one,
      div_lt_div_iff₀ (by positivity) (by positivity)]
    have hp : 0 < x ^ ((11 / 20 + ε) * (2 * (1 / 16 - 1 / 10 ^ 5))) * Real.log x ^ A := by
      positivity
    nlinarith [mul_lt_mul_of_pos_left hlog3 hp]
  · intro N hN hEven hNE
    let r := correlationScale ε x N
    have hr : 0 < r := by
      dsimp [r, correlationScale]
      have hlogY : 0 < Real.log (x ^ (11 / 20 + ε)) := by
        rw [Real.log_rpow hx0]
        positivity
      exact mul_pos (div_pos (Real.rpow_pos_of_pos hx0 _) (mul_pos hlog hlogY)) (Thm2.sing_pos _)
    refine ⟨r, hr, ?_, ?_, ?_⟩
    all_goals
      have hnot01 : N ∉ E01 := by
        intro hn
        apply hNE
        exact Finset.mem_union_left _ (Finset.mem_union_left _ hn)
      have hnot10 : N ∉ E10 := by
        intro hn
        apply hNE
        exact Finset.mem_union_left _ (Finset.mem_union_right _ hn)
      have hnot11 : N ∉ E11 := by
        intro hn
        apply hNE
        exact Finset.mem_union_right _ hn
      have hbound (u v K : ℝ) (a b : ℝ → ℕ → ℝ)
          (hn : N ∉ badSet ε u v K a b x) (hK : K * |u * v| ≤ D) :
          |convolution (leftInterval ε x) (rightInterval ε x) (a x) (b x) N - u * v * r| ≤ m * r / 6 := by
        have he : |convolution (leftInterval ε x) (rightInterval ε x) (a x) (b x) N - u * v * r| ≤
            K * |u * v| * r / Real.log x := by
          apply le_of_not_gt
          intro hbad
          exact hn (Finset.mem_filter.mpr ⟨hN, hEven, hbad⟩)
        apply he.trans
        apply (div_le_iff₀ hlog).mpr
        have h1 := mul_le_mul_of_nonneg_right hK hr.le
        have h2 := mul_le_mul_of_nonneg_right hDlog hr.le
        nlinarith
    · exact hbound u0 v1 K01 a0 b1 hnot01 hD01
    · exact hbound u1 v0 K10 a1 b0 hnot10 hD10
    · exact hbound u1 v1 K11 a1 b1 hnot11 hD11
/-- Pages 1 to 4 and Sections 2 to 5: twin of DecompC165b.sieve_data with the same
statement, using the corrected Theorem 2 and the Section 5 weights with their support
fact. CONDITIONAL on the two LEAFs of this file and the other named analytic inputs. -/
theorem sieve_data_coprime :
    ∃ ε u0 u1 v0 v1 : ℝ, 0 < ε ∧ ε < 8.8 / 10 ^ 5 ∧
      0.99 < u0 ∧ u0 ≤ u1 ∧ u1 < 1.01 ∧ 0.05 < v0 ∧ v0 ≤ v1 ∧ v1 < 2.2 ∧
      ∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ x : ℝ, C ≤ x →
        ∃ (I J : Finset ℕ) (a0 a1 b0 b1 : ℕ → ℝ) (E : Finset ℕ),
          (∀ k ∈ I, a0 k ≤ primeWeight k ∧ primeWeight k ≤ a1 k) ∧
          (∀ m ∈ J, b0 m ≤ primeWeight m ∧ primeWeight m ≤ b1 m) ∧
          (E.card : ℝ) < x ^ ((11 / 20 + ε) * (2 * (1 / 16 - 1 / 10 ^ 5))) /
            Real.log x ^ A ∧
          ∀ N ∈ Finset.Icc ⌈x⌉₊ ⌊x + x ^ ((11 / 20 + ε) * (2 * (1 / 16 - 1 / 10 ^ 5)))⌋₊,
            Even N → N ∉ E → ∃ r : ℝ, 0 < r ∧
              |convolution I J a0 b1 N - u0 * v1 * r| ≤
                (u0 * v1 + u1 * v0 - u1 * v1) * r / 6 ∧
              |convolution I J a1 b0 N - u1 * v0 * r| ≤
                (u0 * v1 + u1 * v0 - u1 * v1) * r / 6 ∧
              |convolution I J a1 b1 N - u1 * v1 * r| ≤
                (u0 * v1 + u1 * v0 - u1 * v1) * r / 6 := by
  have h4 := section3_mean_values
  obtain ⟨Bl, ηl, hηl, hl⟩ := section4_lower h4
  obtain ⟨Bu, ηu, hηu, hu⟩ := section4_upper h4
  obtain ⟨Br, ηr, hηr, hr⟩ := section5_weights_coprime h4 DecompC165a.lemma9
  obtain ⟨η2, hη2, h2⟩ := theorem2PosCoprime_paper (max Bl (max Bu Br))
  let η := min η2 (min ηl (min ηu (min ηr (8.8 / 10 ^ 5))))
  have hη : 0 < η := by dsimp [η]; positivity
  let ε := η / 2
  have hε : 0 < ε := by dsimp [ε]; positivity
  have hεη : ε < η := by dsimp [ε]; linarith
  have hε2 : ε < η2 := lt_of_lt_of_le hεη (min_le_left _ _)
  have hεl : ε < ηl := lt_of_lt_of_le hεη
    (le_trans (min_le_right _ _) (min_le_left _ _))
  have hεu : ε < ηu := lt_of_lt_of_le hεη
    (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _)))
  have hεr : ε < ηr := lt_of_lt_of_le hεη
    (le_trans (min_le_right _ _) (le_trans (min_le_right _ _)
      (le_trans (min_le_right _ _) (min_le_left _ _))))
  have hε1 : ε < 8.8 / 10 ^ 5 := lt_of_lt_of_le hεη
    (le_trans (min_le_right _ _) (le_trans (min_le_right _ _)
      (le_trans (min_le_right _ _) (min_le_right _ _))))
  let B := max Bl (max Bu Br)
  obtain ⟨u0, a0, hu0, hu01, ha0, X0, hs0⟩ := hl B ε (le_max_left _ _) hε hεl
  obtain ⟨u1, a1, hu11, hu1, ha1, X1, hs1⟩ := hu B ε
    (le_trans (le_max_left _ _) (le_max_right _ _)) hε hεu
  obtain ⟨v0, v1, b0, b1, hv0, hv, hv1, hb0, hb1, ⟨Xb, hsb⟩, hc0, hc1⟩ := hr B ε
    (le_trans (le_max_right _ _) (le_max_right _ _)) hε hεr
  have hu0' : 0.99 < u0 := by linarith
  have hu' : u0 ≤ u1 := le_trans hu01 hu11
  have hu1' : u1 < 1.01 := by linarith
  refine ⟨ε, u0, u1, v0, v1, hε, hε1, hu0', hu', hu1', hv0, hv, hv1, ?_⟩
  exact correlation_transfer_coprime (h2 ε hε hε2) hε hε1 hu0' hu' hu1' hv0 hv hv1
    ha0 ha1 hb0 hb1 hc0 hc1 ⟨max X0 (max X1 Xb), fun x hx =>
      ⟨fun k hk => ⟨hs0 x (le_trans (le_max_left _ _) hx) k hk,
        hs1 x (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hx) k hk⟩,
       hsb x (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hx)⟩⟩

end LeanLab.BHP1997.DecompC165b.CoprimeTwinS72

namespace LeanLab.BHP1997.Theorem1CoprimeTwinS72
open Classical Real Filter Decomp132

/-- P0069 Theorem 1, pages 1 to 4: twin of AssemblyC165.theorem1 with exactly its
conclusion, following the same finite deduction but from sieve_data_coprime, which avoids
the false leaf Section2MS.leaf_minor_local_energy512. CONDITIONAL on
leaf_minor_local_energy512_coprime, section5_weights_coprime and the other named inputs.
QUESTION for Steve: is the coprimality support the faithful reading of pages 7 and 9. -/
theorem theorem1_coprime_twin : Theorem1 := by
  obtain ⟨ε, u0, u1, v0, v1, hε, hε1, hu0, hu, hu1, hv0, hv, hv1, hdata⟩ :=
    DecompC165b.CoprimeTwinS72.sieve_data_coprime
  have hm := constants15 hu0 hu hu1 hv0 hv hv1
  have hδ := theta12 hε hε1
  intro θ hθ
  apply cover_short_intervals (by linarith : 0 < (11 / 20 + ε) * (2 * (1 / 16 - 1 / 10 ^ 5)))
    (by linarith : (11 / 20 + ε) * (2 * (1 / 16 - 1 / 10 ^ 5)) < 1)
    (lt_of_lt_of_le hδ.1 hθ)
  intro A hA
  obtain ⟨C, hC⟩ := hdata A hA
  refine ⟨C, fun x hx => ?_⟩
  obtain ⟨I, J, a0, a1, b0, b1, E, ha, hb, hE, hcorr⟩ := hC x hx
  have hsub : (Finset.Icc ⌈x⌉₊ ⌊x + x ^ ((11 / 20 + ε) * (2 * (1 / 16 - 1 / 10 ^ 5)))⌋₊).filter
      (fun N => Even N ∧ ¬ IsGoldbachSum N) ⊆ E := by
    intro N hN
    obtain ⟨hNI, hEven, hnot⟩ := Finset.mem_filter.mp hN
    by_contra hNE
    obtain ⟨r, hr, h01, h10, h11⟩ := hcorr N hNI hEven hNE
    have hpos := correlation_positive hm hr h01 h10 h11
    have hle := convolution_sandwich ha hb N
    rw [prime_convolution_zero I J hnot] at hle
    linarith
  exact lt_of_le_of_lt (by exact_mod_cast Finset.card_le_card hsub) hE


end LeanLab.BHP1997.Theorem1CoprimeTwinS72
