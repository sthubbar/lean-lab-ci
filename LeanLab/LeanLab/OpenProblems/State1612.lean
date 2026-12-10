import Mathlib
import LeanLab.Common.Goldbach
import LeanLab.PNTPort.PsiChi.SiegelWalfisz
import LeanLab.PNTPort.LargeSieve.MontgomeryTwin

/-!
# Two OPEN problems, sealed statements and small routes

Unit U-1612, run 20261103T0803Z-22341, 2026-11-03. AI wrote the Lean code. Targets for the network,
no claim of progress. Nothing here counts as progress on Goldbach. Neither is tagged ORIGINAL: both
have a prior statement, see the search record in the out folder, LITSEARCH-U1612-20261103.md.

1. `Euler8n3Statement`: every `8n + 3`, `n ≥ 1`, is an odd square plus twice a prime. Source sentence,
   primepuzzles.net Conjecture 68, reread 2026-11-05: any integer of the form 8n + 3 can be decomposed
   in the sum of a square and double of a prime, attributed to Euler in Pólya, Mathematics and
   Plausible Reasoning II. Pólya was never read here, so the Euler claim rests on this one secondary
   page. The page's own conjecture is Rodríguez's bound `x / (log N)^2 < 2`, the Euler decomposition
   is its premise, and the page carries no Unresolved label. MathOverflow 135608, page blocked for
   fetch, not worked around. POOL line 216. `n = 0` is false, `not_isEuler_three`, so `1 ≤ n` in the
   sealed form is a lab repair, not a transcription. The source and pool wording omit it.
2. `PowerfulPrimeStatement`: every powerful `N > 1` is a prime plus a powerful number. POOL line 194,
   MathOverflow 269080, page blocked for fetch, so the wording is the pool line's and cannot be
   checked against the page, status UNVERIFIED; three web searches found no resolution. `1` must
   count as powerful, `not_rep_four_of_one_excluded`.
-/

namespace LeanLab.OpenProblems.State1612

open LeanLab

/-! ### 1. Euler's 8n + 3 -/

/-- `m` is an odd square plus twice a prime. -/
def IsEuler (m : ℕ) : Prop := ∃ x p : ℕ, Odd x ∧ p.Prime ∧ m = x ^ 2 + 2 * p

/-- **OPEN, sealed.** Every `8n + 3` with `n ≥ 1` is `x² + 2p` with `x` odd, `p` prime. -/
def Euler8n3Statement : Prop := ∀ n : ℕ, 1 ≤ n → IsEuler (8 * n + 3)

/-- `n = 0` is a genuine exception, so `1 ≤ n` is needed. -/
theorem not_isEuler_three : ¬ IsEuler 3 := by
  rintro ⟨x, p, _, hp, e⟩
  have := hp.two_le
  have hx : x ^ 2 ≥ 0 := Nat.zero_le _
  omega

/-- Vacuity: `11 = 1 + 2·5`. -/
theorem isEuler_eleven : IsEuler 11 := ⟨1, 5, by decide, by norm_num, by norm_num⟩

/-- `x` odd gives `x² ≡ 1 mod 8`, so the prime is `1 mod 4`. -/
theorem prime_mod_four {n x p : ℕ} (hx : Odd x) (e : 8 * n + 3 = x ^ 2 + 2 * p) : p % 4 = 1 := by
  obtain ⟨k, rfl⟩ := hx
  have h : (2 * k + 1) ^ 2 = 4 * (k * (k + 1)) + 1 := by ring
  have h2 : Even (k * (k + 1)) := Nat.even_mul_succ_self k
  obtain ⟨j, hj⟩ := h2
  rw [h, hj] at e
  omega

/-- The triangular form: `4n + 1 - 2 k (k + 1)` is prime for some `k`, the form of Conjecture 68. -/
theorem isEuler_iff_triangular (n : ℕ) :
    IsEuler (8 * n + 3) ↔ ∃ k p : ℕ, p.Prime ∧ 4 * n + 1 = p + 2 * k * (k + 1) := by
  constructor
  · rintro ⟨x, p, ⟨k, rfl⟩, hp, e⟩
    refine ⟨k, p, hp, ?_⟩
    have h : (2 * k + 1) ^ 2 = 4 * k * (k + 1) + 1 := by ring
    have h' : 2 * k * (k + 1) * 2 = 4 * k * (k + 1) := by ring
    rw [h] at e
    omega
  · rintro ⟨k, p, hp, e⟩
    refine ⟨2 * k + 1, p, ⟨k, rfl⟩, hp, ?_⟩
    have h : (2 * k + 1) ^ 2 = 4 * k * (k + 1) + 1 := by ring
    have h' : 2 * k * (k + 1) * 2 = 4 * k * (k + 1) := by ring
    rw [h]
    omega

/-- `8n + 3` is never a square, so no algebraic factorisation blocks it, unlike `p + x²`. -/
theorem not_square_8n3 (n : ℕ) : ¬ IsSquare (8 * n + 3) := by
  rintro ⟨r, hr⟩
  have h : (r * r) % 8 = 0 ∨ (r * r) % 8 = 1 ∨ (r * r) % 8 = 4 := by
    have : r % 8 < 8 := Nat.mod_lt _ (by norm_num)
    rw [Nat.mul_mod]
    interval_cases (r % 8) <;> simp
  omega

/-- Finite search, `x` odd below the bound. -/
def euB (n : ℕ) : Bool :=
  (List.range 40).any fun k =>
    decide (2 * k * (k + 1) < 4 * n + 1) && primeB (4 * n + 1 - 2 * k * (k + 1))

theorem euB_sound {n : ℕ} (h : euB n = true) : IsEuler (8 * n + 3) := by
  rw [isEuler_iff_triangular]
  simp only [euB, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨k, _, h1, h2⟩ := h
  exact ⟨k, _, primeB_sound h2, by omega⟩

/-- A small range, for vacuity and a smoke test only. Vantieghem on Conjecture 68 gives a table of
record ratios and says no value above 1.57847 is found for `N ≤ 10⁹`. The page states this as a bound
on the ratio, so it is not cited here as a verification of the decomposition. KNOWN. -/
theorem euler_le_1000 : ∀ n, 1 ≤ n → n ≤ 1000 → IsEuler (8 * n + 3) := by
  have h : (List.range 1001).all (fun n => n == 0 || euB n) = true := by decide +kernel
  intro n h1 h2
  have := List.all_eq_true.mp h n (List.mem_range.mpr (by omega))
  simp only [Bool.or_eq_true, beq_iff_eq] at this
  rcases this with h0 | h0
  · omega
  · exact euB_sound h0

attribute [local instance] Classical.propDecidable in
/-- Number of `n ≤ X`, `n ≥ 1`, with no representation. -/
noncomputable def euExc (X : ℕ) : ℕ :=
  ((Finset.Icc 1 X).filter fun n => ¬ IsEuler (8 * n + 3)).card

/-- `euExc X` is a count of at most `X` integers, so the truncated `X - euExc X` in the density route
reads as a count. PROVED, U-1618. -/
theorem euExc_le (X : ℕ) : euExc X ≤ X := by
  classical
  unfold euExc
  refine (Finset.card_filter_le _ _).trans ?_
  simp

/-- The sealed statement says exactly that the exception count is always zero. -/
theorem statement_iff_euExc : Euler8n3Statement ↔ ∀ X, euExc X = 0 := by
  classical
  constructor
  · intro h X
    unfold euExc
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro n hn
    simpa using h n (Finset.mem_Icc.mp hn).1
  · intro h n hn
    have := h n
    unfold euExc at this
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff] at this
    simpa using this (Finset.mem_Icc.mpr ⟨hn, le_rfl⟩)


open scoped Classical

/-! ### The second-moment route to positive density, transplanted in from
`OpenProblems/SPLIT_route_euler_positive_density.lean` and
`OpenProblems/Feed1122State1612Split.lean` (both on main, sorry free). The four counting
leaves, the diagonal bound and the off diagonal second moment are private helpers; the
assembly is `route_euler_positive_density_aux` below. -/

/-- LEAF 1, the multiplicity.  There is a multiplicity `R`, computed from the list form as the
number of `k` with `4n + 1 - 2k(k+1)` prime, and for `1 ≤ n` it is nonzero exactly where `8n + 3`
has an odd square plus twice a prime.  The bound `4n + 2` on `k` is safe: a term with
`2k(k+1) > 4n + 1` truncates to `0`, which is not prime, and every true solution has `k ≤ n`. -/
private theorem leaf_representation_multiplicity :
    ∃ R : ℕ → ℕ,
      (∀ n : ℕ, R n = ((Finset.range (4 * n + 2)).filter
          (fun k => (4 * n + 1 - 2 * k * (k + 1)).Prime)).card) ∧
      ∀ n : ℕ, 1 ≤ n → (R n ≠ 0 ↔ IsEuler (8 * n + 3)) := by
  classical
  refine ⟨fun n => ((Finset.range (4 * n + 2)).filter
      (fun k => (4 * n + 1 - 2 * k * (k + 1)).Prime)).card, fun n => rfl, ?_⟩
  intro n _
  rw [isEuler_iff_triangular]
  constructor
  · intro hR
    obtain ⟨k, hk⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hR)
    rw [Finset.mem_filter, Finset.mem_range] at hk
    obtain ⟨-, hkprime⟩ := hk
    have h2 := hkprime.two_le
    have hle : 2 * k * (k + 1) ≤ 4 * n + 1 := by omega
    exact ⟨k, 4 * n + 1 - 2 * k * (k + 1), hkprime, by omega⟩
  · rintro ⟨k, p, hp, he⟩
    refine Finset.card_ne_zero.mpr ⟨k, ?_⟩
    rw [Finset.mem_filter, Finset.mem_range]
    have hp2 := hp.two_le
    have hbb : 2 * k * (k + 1) = 2 * (k * (k + 1)) := by ring
    have hsmall : k * (k + 1) ≤ 2 * n := by omega
    have hkk : k ≤ k * (k + 1) := by
      calc k = k * 1 := (Nat.mul_one k).symm
        _ ≤ k * (k + 1) := Nat.mul_le_mul_left k (by omega)
    refine ⟨by omega, ?_⟩
    have heq : 4 * n + 1 - 2 * k * (k + 1) = p := by omega
    rw [heq]
    exact hp

private lemma eight_mul_mul_self_le {X u : ℕ} (hu : u * u ≤ X / 8) : 8 * (u * u) ≤ X :=
  (Nat.mul_le_mul_left 8 hu).trans (Nat.mul_div_le X 8)

private lemma two_mul_succ_le_eight_mul_sq {u : ℕ} (hu1 : 1 ≤ u) :
    2 * u * (2 * u + 1) ≤ 8 * (u * u) := by
  have h1 : 2 * u + 1 ≤ 4 * u := by omega
  calc 2 * u * (2 * u + 1) ≤ 2 * u * (4 * u) := Nat.mul_le_mul_left _ h1
    _ = 8 * (u * u) := by ring

private lemma le_of_sq_le {X u : ℕ} (hu1 : 1 ≤ u) (hu : u * u ≤ X / 8) : u ≤ X := by
  have h8 := eight_mul_mul_self_le hu
  have h1 : u ≤ u * u := by
    calc u = u * 1 := (Nat.mul_one u).symm
      _ ≤ u * u := Nat.mul_le_mul_left u hu1
  have h2 : u * u ≤ 8 * (u * u) := by
    have h6 := Nat.mul_le_mul_left (u * u) (by norm_num : 1 ≤ 8)
    calc u * u = u * u * 1 := (Nat.mul_one _).symm
      _ ≤ u * u * 8 := h6
      _ = 8 * (u * u) := by ring
  exact (h1.trans h2).trans h8

private lemma mem_k_of {X u : ℕ} (hu1 : 1 ≤ u) (hu : u * u ≤ X / 8) :
    u ∈ (Finset.range (X + 1)).filter (fun u => 2 * u * (2 * u + 1) ≤ X) := by
  have hle := le_of_sq_le hu1 hu
  refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩
  exact (two_mul_succ_le_eight_mul_sq hu1).trans (eight_mul_mul_self_le hu)

private lemma card_k_lower_nat (X : ℕ) :
    Nat.sqrt (X / 8) ≤
      ((Finset.range (X + 1)).filter (fun u => 2 * u * (2 * u + 1) ≤ X)).card := by
  have hsub : Finset.Icc 1 (Nat.sqrt (X / 8)) ⊆
      (Finset.range (X + 1)).filter (fun u => 2 * u * (2 * u + 1) ≤ X) := by
    intro u hu
    have hu1 : 1 ≤ u := (Finset.mem_Icc.mp hu).1
    have hu2 : u ≤ Nat.sqrt (X / 8) := (Finset.mem_Icc.mp hu).2
    exact mem_k_of hu1 (Nat.le_sqrt.mp hu2)
  have hcard := Finset.card_le_card hsub
  rw [Nat.card_Icc] at hcard
  omega

private lemma card_k_ge (X : ℕ) (hX : 4096 ≤ X) :
    Real.sqrt (X : ℝ) / 16 ≤
      (((Finset.range (X + 1)).filter (fun u => 2 * u * (2 * u + 1) ≤ X)).card : ℝ) := by
  have hnat := card_k_lower_nat X
  have hcard : (Nat.sqrt (X / 8) : ℝ) ≤
      (((Finset.range (X + 1)).filter (fun u => 2 * u * (2 * u + 1) ≤ X)).card : ℝ) := by
    exact_mod_cast hnat
  refine le_trans ?_ hcard
  set m : ℕ := Nat.sqrt (X / 8) with hm
  have hsqrt_lt : X / 8 < (m + 1) ^ 2 := hm ▸ Nat.lt_succ_sqrt' (X / 8)
  have hexp : X < 8 * (m + 1) ^ 2 := by
    have h1 : X / 8 + 1 ≤ (m + 1) ^ 2 := by omega
    have h2 : 8 * (X / 8) + 8 ≤ 8 * ((m + 1) ^ 2) := by
      simpa [Nat.mul_add] using Nat.mul_le_mul_left 8 h1
    have h3 : X ≤ 8 * (X / 8) + 7 := by
      have h4 : X % 8 + 8 * (X / 8) = X := Nat.mod_add_div X 8
      have h5 : X % 8 < 8 := Nat.mod_lt X (by norm_num)
      omega
    omega
  have hXcast : (X : ℝ) < 8 * ((m : ℝ) + 1) ^ 2 := by
    have h6 : (X : ℝ) < ((8 * (m + 1) ^ 2 : ℕ) : ℝ) := by exact_mod_cast hexp
    push_cast at h6
    linarith
  have hpos8 : (0 : ℝ) < (X : ℝ) / 8 := by
    have h7 : (0 : ℕ) < X := by omega
    have h8 : (0 : ℝ) < (X : ℝ) := by exact_mod_cast h7
    positivity
  have hsqrt_lt' : Real.sqrt ((X : ℝ) / 8) < (m : ℝ) + 1 := by
    rw [Real.sqrt_lt (le_of_lt hpos8) (by positivity)]
    linarith
  have hmono : Real.sqrt ((X : ℝ) / 64) ≤ Real.sqrt ((X : ℝ) / 8) := by
    refine Real.sqrt_le_sqrt ?_
    have h8 : (0 : ℝ) ≤ (X : ℝ) := by positivity
    linarith
  have h64 : Real.sqrt ((X : ℝ) / 64) = Real.sqrt (X : ℝ) / 8 := by
    rw [Real.sqrt_div' (X : ℝ) (by norm_num : (0:ℝ) ≤ 64)]
    norm_num
  have h256 : (256 : ℝ) ≤ (X : ℝ) := by
    have h9 : (4096 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX
    linarith
  have hsqrt16 : (16 : ℝ) ≤ Real.sqrt (X : ℝ) := by
    have h10 : Real.sqrt (256 : ℝ) ≤ Real.sqrt (X : ℝ) := Real.sqrt_le_sqrt h256
    have h11 : Real.sqrt (256 : ℝ) = 16 := by
      rw [show (256 : ℝ) = 16 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [h11] at h10
    exact h10
  have hstep : Real.sqrt (X : ℝ) / 16 ≤ Real.sqrt ((X : ℝ) / 8) - 1 := by
    rw [h64] at hmono
    linarith
  linarith

/-- **The counting half of the repaired first moment** (carried).  Pairs `(j, u)` with `4j+1` prime
and `2u(2u+1) ≤ X` inject into the representation pairs of the representable `n ≤ X`. -/
private theorem first_moment_pairs (X : ℕ) :
    (((Finset.Icc 1 (X / 2)).filter (fun j => (4 * j + 1).Prime)).card
        * ((Finset.range (X + 1)).filter (fun u => 2 * u * (2 * u + 1) ≤ X)).card)
      ≤ ∑ n ∈ (Finset.Icc 1 X).filter (fun n => IsEuler (8 * n + 3)),
          ((Finset.range (4 * n + 2)).filter (fun k => (4 * n + 1 - 2 * k * (k + 1)).Prime)).card := by
  classical
  set s : Finset ℕ := (Finset.Icc 1 X).filter (fun n => IsEuler (8 * n + 3)) with hs
  set t : ℕ → Finset ℕ :=
    fun n => (Finset.range (4 * n + 2)).filter (fun k => (4 * n + 1 - 2 * k * (k + 1)).Prime)
    with ht
  set P : Finset ℕ := (Finset.Icc 1 (X / 2)).filter (fun j => (4 * j + 1).Prime) with hP
  set K : Finset ℕ := (Finset.range (X + 1)).filter (fun u => 2 * u * (2 * u + 1) ≤ X) with hK
  set Q : Finset (ℕ × ℕ) := s.biUnion (fun n => (t n).image (fun k => (n, k))) with hQ
  have h1 : (P ×ˢ K).card ≤ Q.card := by
    refine Finset.card_le_card_of_injOn
      (fun p : ℕ × ℕ => (p.1 + p.2 * (2 * p.2 + 1), 2 * p.2)) ?_ ?_
    · rintro ⟨j, u⟩ hp
      obtain ⟨hjp, huk⟩ := Finset.mem_product.mp hp
      obtain ⟨hj1, hj2⟩ := Finset.mem_Icc.mp (Finset.mem_filter.mp hjp).1
      have hprime : (4 * j + 1).Prime := (Finset.mem_filter.mp hjp).2
      have hu2 : 2 * u * (2 * u + 1) ≤ X := (Finset.mem_filter.mp huk).2
      have h2j : 2 * j ≤ X := by
        have hz := (Nat.le_div_iff_mul_le (by norm_num : 0 < 2)).mp hj2
        omega
      have hu_le : u * (2 * u + 1) ≤ X / 2 := by
        refine (Nat.le_div_iff_mul_le (by norm_num : 0 < 2)).mpr ?_
        have hring : 2 * u * (2 * u + 1) = (u * (2 * u + 1)) * 2 := by ring
        omega
      have hnX : j + u * (2 * u + 1) ≤ X := by
        have hsum : j + u * (2 * u + 1) ≤ X / 2 + X / 2 := by omega
        have h2X : X / 2 + X / 2 ≤ X := by
          have h := Nat.div_mul_le_self X 2
          omega
        exact hsum.trans h2X
      have hmem : (j + u * (2 * u + 1), 2 * u) ∈ Q := by
        rw [hQ]
        refine Finset.mem_biUnion.mpr ⟨j + u * (2 * u + 1), ?_, ?_⟩
        · refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hnX⟩, ?_⟩
          rw [isEuler_iff_triangular]
          exact ⟨2 * u, 4 * j + 1, hprime, by ring⟩
        · refine Finset.mem_image.mpr ⟨2 * u, ?_, rfl⟩
          refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, ?_⟩
          · rcases Nat.eq_zero_or_pos u with hu0 | hu1
            · subst hu0
              omega
            · have hle : 2 * u ≤ u * (2 * u + 1) := by
                calc 2 * u = u * 2 := by ring
                  _ ≤ u * (2 * u + 1) := Nat.mul_le_mul_left u (by omega)
              omega
          · have hsub : 4 * (j + u * (2 * u + 1)) + 1 - 2 * (2 * u) * (2 * u + 1) = 4 * j + 1 := by
              have hone : 4 * (j + u * (2 * u + 1)) + 1
                  = (4 * j + 1) + 2 * (2 * u) * (2 * u + 1) := by ring
              omega
            rw [hsub]
            exact hprime
      exact hmem
    · rintro ⟨j1, u1⟩ - ⟨j2, u2⟩ - heq
      simp only [Prod.mk.injEq] at heq
      obtain ⟨hne, hke⟩ := heq
      have hu : u1 = u2 := by omega
      have hj : j1 = j2 := by
        rw [hu] at hne
        omega
      rw [hj, hu]
  have h2 : Q.card ≤ ∑ n ∈ s, (t n).card := by
    rw [hQ]
    refine (Finset.card_biUnion_le).trans ?_
    refine Finset.sum_le_sum fun n _ => ?_
    exact le_of_eq (Finset.card_image_of_injOn (f := fun k => (n, k)) (by
      intro a _ b _ hab
      simpa using hab))
  rw [← Finset.card_product]
  exact h1.trans h2

/-! ### 2. The corrected forward reduction: the leaf follows from the prime count

The earlier pass's hypothesis here was `c * X ≤ #{j ≤ X / 2 : 4j + 1 prime}`, which is false: that
cardinality is `~ X / (2 log X)`.  The hypothesis below is the true shape of the missing input. -/

/-- **The repaired `leaf_first_moment_card`, from the prime count in the class `1 mod 4`.**  Given
`c * X / log X ≤ #{j ∈ [1, X/2] : (4j + 1).Prime}` and the cardinality form of `R` (the repair),
the first moment over the representable `n ≤ X` is at least `(c/16) * X * sqrt X / log X`: the
`k`-count is `sqrt X / 16` by `card_k_ge`, and the two factors multiply. -/
private theorem leaf_first_moment_card_of_prime_count (R : ℕ → ℕ)
    (hRdef : ∀ n : ℕ, R n = ((Finset.range (4 * n + 2)).filter
        (fun k => (4 * n + 1 - 2 * k * (k + 1)).Prime)).card)
    (hpi : ∃ c : ℝ, 0 < c ∧ ∀ᶠ X : ℕ in Filter.atTop,
      c * (X : ℝ) / Real.log (X : ℝ)
        ≤ (((Finset.Icc 1 (X / 2)).filter (fun j => (4 * j + 1).Prime)).card : ℝ)) :
    ∃ a : ℝ, 0 < a ∧ ∀ᶠ X : ℕ in Filter.atTop,
      a * (X : ℝ) * Real.sqrt (X : ℝ) / Real.log (X : ℝ) ≤
        Finset.sum ((Finset.Icc 1 X).filter (fun n => IsEuler (8 * n + 3)))
          (fun n => (R n : ℝ)) := by
  classical
  obtain ⟨c, hc, hpi⟩ := hpi
  refine ⟨c / 16, by positivity, ?_⟩
  filter_upwards [hpi, Filter.eventually_ge_atTop (4096 : ℕ)] with X hpiX hX
  have hsum : Finset.sum ((Finset.Icc 1 X).filter (fun n => IsEuler (8 * n + 3)))
        (fun n => (R n : ℝ))
      = ((∑ n ∈ (Finset.Icc 1 X).filter (fun n => IsEuler (8 * n + 3)),
            ((Finset.range (4 * n + 2)).filter
              (fun k => (4 * n + 1 - 2 * k * (k + 1)).Prime)).card : ℕ) : ℝ) := by
    rw [Nat.cast_sum]
    exact Finset.sum_congr rfl (fun n _ => by rw [hRdef n])
  rw [hsum]
  have hpairsR : (((Finset.Icc 1 (X / 2)).filter (fun j => (4 * j + 1).Prime)).card : ℝ)
        * (((Finset.range (X + 1)).filter (fun u => 2 * u * (2 * u + 1) ≤ X)).card : ℝ)
      ≤ ((∑ n ∈ (Finset.Icc 1 X).filter (fun n => IsEuler (8 * n + 3)),
            ((Finset.range (4 * n + 2)).filter
              (fun k => (4 * n + 1 - 2 * k * (k + 1)).Prime)).card : ℕ) : ℝ) := by
    exact_mod_cast first_moment_pairs X
  have hK := card_k_ge X hX
  have hprod : c * (X : ℝ) / Real.log (X : ℝ) * (Real.sqrt (X : ℝ) / 16)
      ≤ ((∑ n ∈ (Finset.Icc 1 X).filter (fun n => IsEuler (8 * n + 3)),
            ((Finset.range (4 * n + 2)).filter
              (fun k => (4 * n + 1 - 2 * k * (k + 1)).Prime)).card : ℕ) : ℝ) :=
    (mul_le_mul hpiX hK (by positivity) (by positivity)).trans hpairsR
  have hXpos : (0 : ℝ) < (X : ℝ) := by
    have h0 : (0 : ℕ) < X := by omega
    exact_mod_cast h0
  have hLpos : 0 < Real.log (X : ℝ) := by
    refine Real.log_pos ?_
    have : (1 : ℝ) < (X : ℝ) := by
      have h1 : (1 : ℕ) < X := by omega
      exact_mod_cast h1
    linarith
  have hid : c / 16 * (X : ℝ) * Real.sqrt (X : ℝ) / Real.log (X : ℝ)
      = c * (X : ℝ) / Real.log (X : ℝ) * (Real.sqrt (X : ℝ) / 16) := by
    field_simp
  rw [hid]
  exact hprod

/-- On primes `Λ n = log n`, which converts the class-`1 mod 4` theta into a `Λ`-sum. -/
private lemma classTheta_eq_sum_classPsi_prime (x : ℝ) :
    (∑ n ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun n => n % 4 = 1 % 4 ∧ n.Prime), Real.log n)
      = (∑ n ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun n => n % 4 = 1 % 4 ∧ n.Prime),
          ArithmeticFunction.vonMangoldt n) := by
  refine Finset.sum_congr rfl ?_
  intro n hn
  exact (ArithmeticFunction.vonMangoldt_apply_prime (Finset.mem_filter.mp hn).2.2).symm

/-- The class-`1 mod 4` theta is at most the class-`1 mod 4` psi. -/
private lemma classTheta_le_classPsi (x : ℝ) :
    (∑ n ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun n => n % 4 = 1 % 4 ∧ n.Prime), Real.log n)
      ≤ (∑ n ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun n => n % 4 = 1 % 4),
          ArithmeticFunction.vonMangoldt n) := by
  rw [classTheta_eq_sum_classPsi_prime]
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_
  · intro n hn
    simp only [Finset.mem_filter] at hn ⊢
    exact ⟨hn.1, hn.2.1⟩
  · intro n _ _
    exact ArithmeticFunction.vonMangoldt_nonneg

/-- Splitting the class-`1 mod 4` psi into its prime and non-prime parts. -/
private lemma classPsi_eq_add (x : ℝ) :
    (∑ n ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun n => n % 4 = 1 % 4),
        ArithmeticFunction.vonMangoldt n)
      = (∑ n ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun n => n % 4 = 1 % 4 ∧ n.Prime), Real.log n)
        + (∑ n ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun n => n % 4 = 1 % 4 ∧ ¬ n.Prime),
            ArithmeticFunction.vonMangoldt n) := by
  classical
  have hBB : ((Finset.Icc 1 ⌊x⌋₊).filter (fun n => n % 4 = 1 % 4)).filter (fun n => ¬ n.Prime)
      = (Finset.Icc 1 ⌊x⌋₊).filter (fun n => n % 4 = 1 % 4 ∧ ¬ n.Prime) := by
    rw [Finset.filter_filter]
  have hsplit := Finset.sum_filter_add_sum_filter_not
    (s := (Finset.Icc 1 ⌊x⌋₊).filter (fun n => n % 4 = 1 % 4)) (p := fun n => n.Prime)
    (f := fun n => ArithmeticFunction.vonMangoldt n)
  rw [Finset.filter_filter] at hsplit
  rw [← hsplit, ← classTheta_eq_sum_classPsi_prime, hBB]

/-- The class-`1 mod 4` theta is at least the class psi minus the whole `ψ - θ`. -/
private lemma classTheta_ge_classPsi_sub (x : ℝ) :
    (∑ n ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun n => n % 4 = 1 % 4),
        ArithmeticFunction.vonMangoldt n) - (Chebyshev.psi x - Chebyshev.theta x)
      ≤ (∑ n ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun n => n % 4 = 1 % 4 ∧ n.Prime), Real.log n) := by
  classical
  rw [classPsi_eq_add]
  have h2 : (∑ n ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun n => n % 4 = 1 % 4 ∧ ¬ n.Prime),
        ArithmeticFunction.vonMangoldt n) ≤ Chebyshev.psi x - Chebyshev.theta x := by
    rw [Chebyshev.psi_sub_theta_eq_sum_not_prime]
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_
    · intro n hn
      simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc] at hn ⊢
      exact ⟨by omega, hn.2.2⟩
    · intro n _ _
      exact ArithmeticFunction.vonMangoldt_nonneg
  linarith

/-- The prime count in the class `1 mod 4` up to `x`, multiplied by `log x`, dominates the class
theta: `θ₄ x ≤ #{p ≡ 1 (4), p ≤ x} · log x`. -/
private lemma classTheta_le_card_mul_log (x : ℝ) (hx : 2 ≤ x) :
    (∑ p ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun p => p % 4 = 1 % 4 ∧ p.Prime), Real.log p)
      ≤ (((Finset.Icc 1 ⌊x⌋₊).filter (fun p => p % 4 = 1 % 4 ∧ p.Prime)).card : ℝ)
          * Real.log x := by
  classical
  have hterm : ∀ p ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun p => p % 4 = 1 % 4 ∧ p.Prime),
      Real.log (p : ℝ) ≤ Real.log x := by
    intro p hp
    obtain ⟨hpI, -, _⟩ := Finset.mem_filter.mp hp
    obtain ⟨hp1, hpx⟩ := Finset.mem_Icc.mp hpI
    have hp1' : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
    have hle : (p : ℝ) ≤ x := by
      have h1 : (p : ℝ) ≤ (⌊x⌋₊ : ℝ) := by exact_mod_cast hpx
      have h2 : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le (by linarith)
      linarith
    exact Real.log_le_log hp1' hle
  calc (∑ p ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun p => p % 4 = 1 % 4 ∧ p.Prime), Real.log p)
      ≤ ∑ p ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun p => p % 4 = 1 % 4 ∧ p.Prime), Real.log x :=
        Finset.sum_le_sum hterm
    _ = (((Finset.Icc 1 ⌊x⌋₊).filter (fun p => p % 4 = 1 % 4 ∧ p.Prime)).card : ℝ)
          * Real.log x := by
        rw [Finset.sum_const, nsmul_eq_mul]

/-- `j ↦ 4j+1` is a bijection from the `j`-set of the prime count onto the primes `1 mod 4` up to
`2X + 1`. -/
private lemma image_four_mul_add_one (X : ℕ) :
    ((Finset.Icc 1 (X / 2)).filter (fun j => (4 * j + 1).Prime)).image (fun j => 4 * j + 1)
      = (Finset.Icc 1 (2 * X + 1)).filter (fun p => p % 4 = 1 % 4 ∧ p.Prime) := by
  classical
  ext p
  constructor
  · intro hp
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨hjI, hjp⟩ := Finset.mem_filter.mp hj
    obtain ⟨hj1, hjX⟩ := Finset.mem_Icc.mp hjI
    have hdiv : 4 * (X / 2) ≤ 2 * X := by
      have h := Nat.div_mul_le_self X 2
      omega
    have hle : 4 * j + 1 ≤ 2 * X + 1 := by
      have h1 : 4 * j ≤ 4 * (X / 2) := Nat.mul_le_mul_left 4 hjX
      omega
    refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hle⟩, ?_, hjp⟩
    simp [Nat.add_mod]
  · intro hp
    obtain ⟨hpI, hmod, hpp⟩ := Finset.mem_filter.mp hp
    obtain ⟨hp1, hpX⟩ := Finset.mem_Icc.mp hpI
    have hmod1 : p % 4 = 1 := by omega
    have hpform : p = 4 * (p / 4) + 1 := by omega
    have hp2 := hpp.two_le
    have hp5 : 5 ≤ p := by omega
    refine Finset.mem_image.mpr ⟨p / 4, ?_, by rw [← hpform]⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, ?_⟩, hpform ▸ hpp⟩
    rw [Nat.le_div_iff_mul_le (by norm_num : 0 < 2)]
    omega

/-- The cardinality of the `j`-set equals the number of primes `1 mod 4` up to `2X+1`. -/
private lemma card_four_mul_add_one (X : ℕ) :
    ((Finset.Icc 1 (X / 2)).filter (fun j => (4 * j + 1).Prime)).card
      = ((Finset.Icc 1 (2 * X + 1)).filter (fun p => p % 4 = 1 % 4 ∧ p.Prime)).card := by
  classical
  have hinj : Function.Injective (fun j : ℕ => 4 * j + 1) := by
    intro a b hab
    simp only at hab
    omega
  rw [← image_four_mul_add_one X, Finset.card_image_of_injective _ hinj]

/-- `exp (-c √log x) → 0`, in the explicit form needed below. -/
private lemma exp_neg_sqrt_log_le_of_le {c r : ℝ} (hc : 0 < c) (hr : 0 < r) :
    ∃ T : ℝ, ∀ x : ℝ, T ≤ x → Real.exp (-c * Real.sqrt (Real.log x)) ≤ r := by
  by_cases h1 : (1 : ℝ) ≤ r
  · refine ⟨1, fun x _ => ?_⟩
    have h0 : Real.exp (-c * Real.sqrt (Real.log x)) ≤ Real.exp 0 := by
      refine Real.exp_le_exp.mpr ?_
      have := Real.sqrt_nonneg (Real.log x)
      nlinarith
    calc Real.exp (-c * Real.sqrt (Real.log x)) ≤ Real.exp 0 := h0
      _ = 1 := Real.exp_zero
      _ ≤ r := h1
  · have hlogr : 0 < -Real.log r := by
      have hr1 : r < 1 := lt_of_not_ge h1
      have : Real.log r < Real.log 1 := by
        refine Real.log_lt_log hr hr1
      rw [Real.log_one] at this
      linarith
    refine ⟨max 1 (Real.exp (((-Real.log r) / c) ^ 2) + 1), fun x hx => ?_⟩
    have hx1 : (1 : ℝ) ≤ x := le_trans (le_max_left _ _) hx
    have hM : ((-Real.log r) / c) ^ 2 ≤ Real.log x := by
      have hxe : Real.exp (((-Real.log r) / c) ^ 2) < x := by
        have := le_max_right (1 : ℝ) (Real.exp (((-Real.log r) / c) ^ 2) + 1)
        linarith
      calc ((-Real.log r) / c) ^ 2 = Real.log (Real.exp (((-Real.log r) / c) ^ 2)) :=
            (Real.log_exp _).symm
        _ ≤ Real.log x := Real.log_le_log (Real.exp_pos _) hxe.le
    have hbase : 0 ≤ (-Real.log r) / c := by positivity
    have hsq : Real.sqrt (((-Real.log r) / c) ^ 2) = (-Real.log r) / c := Real.sqrt_sq hbase
    have hsqrt : (-Real.log r) / c ≤ Real.sqrt (Real.log x) := by
      rw [← hsq]
      exact Real.sqrt_le_sqrt hM
    have hstep : -c * Real.sqrt (Real.log x) ≤ Real.log r := by
      have hmul : c * ((-Real.log r) / c) ≤ c * Real.sqrt (Real.log x) :=
        mul_le_mul_of_nonneg_left hsqrt hc.le
      rw [mul_div_cancel₀ _ (ne_of_gt hc)] at hmul
      linarith
    calc Real.exp (-c * Real.sqrt (Real.log x)) ≤ Real.exp (Real.log r) :=
          Real.exp_le_exp.mpr hstep
      _ = r := Real.exp_log hr

/-- For `x ≥ 64⁴`, `2 √x log x ≤ x / 8`. -/
private lemma two_sqrt_mul_log_le {x : ℝ} (hx : (64 : ℝ) ^ 4 ≤ x) :
    2 * Real.sqrt x * Real.log x ≤ x / 8 := by
  have hx0 : 0 < x := by positivity
  have hlog : Real.log x ≤ 4 * x ^ ((1 : ℝ) / 4) := by
    have h := Real.log_le_rpow_div (x := x) (ε := (1 : ℝ) / 4) hx0.le (by norm_num)
    calc Real.log x ≤ x ^ ((1 : ℝ) / 4) / (1 / 4) := h
      _ = 4 * x ^ ((1 : ℝ) / 4) := by ring
  have hquarter : (64 : ℝ) ≤ x ^ ((1 : ℝ) / 4) := by
    have h64 : ((64 : ℝ) ^ 4) ^ ((1 : ℝ) / 4) = 64 := by
      have h1 : ((64 : ℝ) ^ 4 : ℝ) = (64 : ℝ) ^ (4 : ℝ) :=
        (Real.rpow_natCast (64 : ℝ) 4).symm
      rw [h1, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 64)]
      norm_num
    rw [← h64]
    exact Real.rpow_le_rpow (by positivity) hx (by norm_num)
  have hsqroot : Real.sqrt x = x ^ ((1 : ℝ) / 2) := Real.sqrt_eq_rpow x
  have hcomb : x ^ ((1 : ℝ) / 2) * x ^ ((1 : ℝ) / 4) = x ^ ((3 : ℝ) / 4) := by
    rw [← Real.rpow_add hx0]
    norm_num
  have hb : 0 < x ^ ((1 : ℝ) / 4) := Real.rpow_pos_of_pos hx0 _
  have hxeq : x ^ ((3 : ℝ) / 4) * x ^ ((1 : ℝ) / 4) = x := by
    rw [← Real.rpow_add hx0]
    norm_num
  have key : x ^ ((3 : ℝ) / 4) ≤ x / 64 := by
    have h1 : x ^ ((3 : ℝ) / 4) = x / x ^ ((1 : ℝ) / 4) := by
      rw [eq_div_iff (ne_of_gt hb)]
      linarith [hxeq]
    rw [h1]
    exact div_le_div_of_nonneg_left hx0.le (by norm_num) hquarter
  have hsqrt0 : 0 ≤ Real.sqrt x := Real.sqrt_nonneg x
  have h4 : 0 ≤ 4 * x ^ ((1 : ℝ) / 4) := by positivity
  calc 2 * Real.sqrt x * Real.log x
      ≤ 2 * Real.sqrt x * (4 * x ^ ((1 : ℝ) / 4)) := by nlinarith
    _ = 8 * (Real.sqrt x * x ^ ((1 : ℝ) / 4)) := by ring
    _ = 8 * x ^ ((3 : ℝ) / 4) := by rw [hsqroot, hcomb]
    _ ≤ 8 * (x / 64) := by linarith
    _ = x / 8 := by ring

/-- **The prime count in the class `1 mod 4`.**  From Siegel-Walfisz at modulus `4`: the class
`1 mod 4` theta at `2X + 1` is eventually at least `X / 2`, the prime-power part of the class psi is
at most `2 √(2X+1) log (2X+1)`, and hence the number of primes `1 mod 4` below `2X + 1` is at least
`X / (4 log X)`. -/
private lemma prime_count_mod_four_of_siegel :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ X : ℕ in Filter.atTop,
      c * (X : ℝ) / Real.log (X : ℝ)
        ≤ (((Finset.Icc 1 (X / 2)).filter (fun j => (4 * j + 1).Prime)).card : ℝ) := by
  classical
  obtain ⟨c₁, hc₁, K, hK⟩ := LeanLab.PNTPort.PsiChi.siegelWalfisz 2 (by norm_num)
  set K' : ℝ := max K 1 with hK'def
  have hK'pos : 0 < K' := lt_of_lt_of_le one_pos (le_max_right K 1)
  have hKle : K ≤ K' := le_max_left K 1
  obtain ⟨T, hT⟩ := exp_neg_sqrt_log_le_of_le hc₁ (r := 1 / (8 * K')) (by positivity)
  obtain ⟨N, hN⟩ := exists_nat_gt T
  refine ⟨1 / 8, by norm_num, Filter.eventually_atTop.mpr ⟨max N (max 8 (64 ^ 4)), ?_⟩⟩
  intro X hX
  set x : ℝ := ((2 * X + 1 : ℕ) : ℝ) with hxdef
  have hXN : N ≤ X := le_trans (le_max_left _ _) hX
  have hX8 : 8 ≤ X :=
    le_trans (le_trans (le_max_left 8 (64 ^ 4)) (le_max_right N (max 8 (64 ^ 4)))) hX
  have hX64 : 64 ^ 4 ≤ X :=
    le_trans (le_trans (le_max_right 8 (64 ^ 4)) (le_max_right N (max 8 (64 ^ 4)))) hX
  have hX0 : (0 : ℝ) ≤ (X : ℝ) := by positivity
  have hTx : T ≤ x := by
    have h1 : T ≤ (N : ℝ) := le_of_lt hN
    have h2 : (N : ℝ) ≤ (X : ℝ) := by exact_mod_cast hXN
    have h3 : (X : ℝ) ≤ x := by rw [hxdef]; push_cast; linarith
    linarith
  have hxX : (X : ℝ) ≤ x := by rw [hxdef]; push_cast; linarith
  have hx0 : (0 : ℝ) < x := by
    have : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
    linarith
  have hxbig : (64 : ℝ) ^ 4 ≤ x := by
    have h1 : (64 : ℝ) ^ 4 ≤ (X : ℝ) := by exact_mod_cast hX64
    linarith
  have hx2 : 2 ≤ x := by linarith
  have hfloor : ⌊x⌋₊ = 2 * X + 1 := by rw [hxdef, Nat.floor_natCast]
  have hlog_ge : (2 : ℝ) ≤ Real.log x := by
    have hmono : Real.log ((64 : ℝ) ^ 4) ≤ Real.log x := Real.log_le_log (by positivity) hxbig
    have h64 : (2 : ℝ) ≤ Real.log ((64 : ℝ) ^ 4) := by
      have hlog4 : Real.log ((64 : ℝ) ^ 4) = 24 * Real.log 2 := by
        calc Real.log ((64 : ℝ) ^ 4) = 4 * Real.log (64 : ℝ) := Real.log_pow (64 : ℝ) 4
          _ = 4 * Real.log ((2 : ℝ) ^ 6) := by norm_num
          _ = 4 * (6 * Real.log 2) := by rw [Real.log_pow]; norm_num
          _ = 24 * Real.log 2 := by ring
      rw [hlog4]
      nlinarith [Real.log_two_gt_d9]
    linarith
  have hlog4 : (4 : ℝ) ≤ Real.log x ^ (2 : ℝ) := by
    rw [Real.rpow_two]
    nlinarith
  have hpsi := hK x hx2 4 1 (by norm_num) (by norm_num) hlog4
  have htot : (Nat.totient 4 : ℝ) = 2 := by
    have h4 : Nat.totient 4 = 2 := by decide
    rw [h4]
    norm_num
  have hpsi' : |(∑ n ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun n => n % 4 = 1 % 4),
        ArithmeticFunction.vonMangoldt n) - x / 2|
      ≤ K * x * Real.exp (-c₁ * Real.sqrt (Real.log x)) := by
    simp only [LeanLab.HeathBrown1985.psi, htot] at hpsi
    exact hpsi
  have hdecay : Real.exp (-c₁ * Real.sqrt (Real.log x)) ≤ 1 / (8 * K') := hT x hTx
  have hKdecay : K * Real.exp (-c₁ * Real.sqrt (Real.log x)) ≤ 1 / 8 := by
    have h1 : K * Real.exp (-c₁ * Real.sqrt (Real.log x)) ≤ K' * (1 / (8 * K')) :=
      mul_le_mul hKle hdecay (Real.exp_pos _).le (by linarith)
    have h2 : K' * (1 / (8 * K')) = 1 / 8 := by
      field_simp
    linarith
  have herr : K * x * Real.exp (-c₁ * Real.sqrt (Real.log x)) ≤ x / 8 := by
    calc K * x * Real.exp (-c₁ * Real.sqrt (Real.log x))
        = x * (K * Real.exp (-c₁ * Real.sqrt (Real.log x))) := by ring
      _ ≤ x * (1 / 8) := mul_le_mul_of_nonneg_left hKdecay hx0.le
      _ = x / 8 := by ring
  have hpsi_lower : x / 2 - x / 8 ≤
      (∑ n ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun n => n % 4 = 1 % 4),
        ArithmeticFunction.vonMangoldt n) := by
    have h := (abs_le.mp hpsi').1
    linarith
  have htheta_lower : x / 4 ≤
      (∑ p ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun p => p % 4 = 1 % 4 ∧ p.Prime),
        Real.log (p : ℝ)) := by
    have h2 := classTheta_ge_classPsi_sub x
    have h3 : Chebyshev.psi x - Chebyshev.theta x ≤ 2 * Real.sqrt x * Real.log x :=
      Chebyshev.psi_sub_theta_le (by linarith)
    have h4 : 2 * Real.sqrt x * Real.log x ≤ x / 8 := two_sqrt_mul_log_le hxbig
    linarith
  have hcard_mul : (∑ p ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun p => p % 4 = 1 % 4 ∧ p.Prime),
        Real.log (p : ℝ))
      ≤ (((Finset.Icc 1 ⌊x⌋₊).filter (fun p => p % 4 = 1 % 4 ∧ p.Prime)).card : ℝ)
          * Real.log x := classTheta_le_card_mul_log x hx2
  have hlogpos : 0 < Real.log x := lt_of_lt_of_le (by norm_num) hlog_ge
  have hcard_ge : x / (4 * Real.log x)
      ≤ (((Finset.Icc 1 ⌊x⌋₊).filter (fun p => p % 4 = 1 % 4 ∧ p.Prime)).card : ℝ) := by
    have h : x / 4 ≤ (((Finset.Icc 1 ⌊x⌋₊).filter
        (fun p => p % 4 = 1 % 4 ∧ p.Prime)).card : ℝ) * Real.log x :=
      le_trans htheta_lower hcard_mul
    rw [div_le_iff₀ (by linarith : (0:ℝ) < 4 * Real.log x)]
    nlinarith [h]
  have hcard2 : (((Finset.Icc 1 ⌊x⌋₊).filter (fun p => p % 4 = 1 % 4 ∧ p.Prime)).card : ℝ)
      = (((Finset.Icc 1 (X / 2)).filter (fun j => (4 * j + 1).Prime)).card : ℝ) := by
    have h1 : ((Finset.Icc 1 ⌊x⌋₊).filter (fun p => p % 4 = 1 % 4 ∧ p.Prime)).card
        = ((Finset.Icc 1 (2 * X + 1)).filter (fun p => p % 4 = 1 % 4 ∧ p.Prime)).card := by
      rw [hfloor]
    rw [h1, ← card_four_mul_add_one X]
  have hlogX : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < X))
  have hlogx_le : Real.log x ≤ 2 * Real.log (X : ℝ) := by
    have hX3 : (3 : ℝ) ≤ (X : ℝ) := by exact_mod_cast (by omega : 3 ≤ X)
    have h3X : x ≤ 3 * (X : ℝ) := by rw [hxdef]; push_cast; linarith
    have hlog3X : Real.log x ≤ Real.log (3 * (X : ℝ)) :=
      Real.log_le_log (by linarith) h3X
    have hsplit : Real.log (3 * (X : ℝ)) = Real.log 3 + Real.log (X : ℝ) :=
      Real.log_mul (by norm_num) (by positivity)
    have hlog3 : Real.log 3 ≤ Real.log (X : ℝ) := Real.log_le_log (by norm_num) hX3
    linarith
  have hfinal : (1 / 8) * (X : ℝ) / Real.log (X : ℝ) ≤ x / (4 * Real.log x) := by
    rw [div_le_div_iff₀ hlogX (by linarith : (0:ℝ) < 4 * Real.log x)]
    have h1 : (1 / 8) * (X : ℝ) * (4 * Real.log x) ≤ (1 / 2) * (X : ℝ) * (2 * Real.log (X : ℝ)) :=
      by nlinarith [hlogx_le, hX0]
    have h2 : (1 / 2) * (X : ℝ) * (2 * Real.log (X : ℝ)) = (X : ℝ) * Real.log (X : ℝ) := by ring
    have h3 : (X : ℝ) * Real.log (X : ℝ) ≤ x * Real.log (X : ℝ) :=
      mul_le_mul_of_nonneg_right hxX hlogX.le
    linarith
  calc (1 / 8) * (X : ℝ) / Real.log (X : ℝ) ≤ x / (4 * Real.log x) := hfinal
    _ ≤ (((Finset.Icc 1 ⌊x⌋₊).filter (fun p => p % 4 = 1 % 4 ∧ p.Prime)).card : ℝ) := hcard_ge
    _ = (((Finset.Icc 1 (X / 2)).filter (fun j => (4 * j + 1).Prime)).card : ℝ) := hcard2

/-- LEAF 2, the first moment.  REPAIRED: as first written this leaf quantified over every `R`
whose vanishing set is the representable set, and that is false — the indicator of the representable
set meets the hypothesis with first moment `#A X ≤ X`, below `a * X * sqrt X / log X` for every
`a > 0`.  The hypothesis `hRdef` pins `R` to the cardinality of LEAF 1, which is what the assembly
gets from LEAF 1 and passes here; with it the leaf states a prime count.  The total multiplicity over
the representable `n ≤ X` is at least `a * X * sqrt X / log X` for a fixed `a > 0`, for all large
`X`.  For each `k` with `2k(k+1) ≤ X` the primes of the form `4n + 1 - 2k(k+1)` are a fixed fraction
of `X / log X`, and there are about `sqrt X` of those `k`; the count here is over pairs, so it does
not yet see how the pairs are spread over the values. -/
private theorem leaf_first_moment_card (R : ℕ → ℕ)
    (hRdef : ∀ n : ℕ, R n = ((Finset.range (4 * n + 2)).filter
        (fun k => (4 * n + 1 - 2 * k * (k + 1)).Prime)).card)
    (hR : ∀ n : ℕ, 1 ≤ n → (R n ≠ 0 ↔ IsEuler (8 * n + 3))) :
    ∃ a : ℝ, 0 < a ∧ ∀ᶠ X : ℕ in Filter.atTop,
      a * (X : ℝ) * Real.sqrt (X : ℝ) / Real.log (X : ℝ) ≤
        Finset.sum ((Finset.Icc 1 X).filter (fun n => IsEuler (8 * n + 3)))
          (fun n => (R n : ℝ)) :=
  leaf_first_moment_card_of_prime_count R hRdef prime_count_mod_four_of_siegel


/-- The algebra of the density step, isolated from the two moment inputs: Gauss's inequality
`(sum R) ^ 2 ≤ #A * (sum R ^ 2)` turns the two estimates into `a ^ 2 / b` times `X`, and the two
powers of the logarithm cancel. -/
private lemma cs_density_algebra {X a b L S T C : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hX : 0 < X) (hL : 0 < L) (hC : 0 ≤ C)
    (hCS : S ^ 2 ≤ C * T) (hS : a * X * Real.sqrt X / L ≤ S)
    (hT : T ≤ b * X ^ 2 / L ^ 2) : a ^ 2 / b * X ≤ C := by
  have hApos : 0 < a * X * Real.sqrt X / L := by
    have h1 : 0 < a * X := mul_pos ha hX
    have h2 : 0 < a * X * Real.sqrt X := mul_pos h1 (Real.sqrt_pos.mpr hX)
    exact div_pos h2 hL
  have hsq : Real.sqrt X ^ 2 = X := Real.sq_sqrt (le_of_lt hX)
  have hA2 : (a * X * Real.sqrt X / L) ^ 2 ≤ S ^ 2 :=
    pow_le_pow_left₀ (le_of_lt hApos) hS 2
  have hCT : 0 < C * T := lt_of_lt_of_le (pow_pos hApos 2) (hA2.trans hCS)
  have hTpos : 0 < T := pos_of_mul_pos_right hCT hC
  have hCB : (a * X * Real.sqrt X / L) ^ 2 ≤ C * (b * X ^ 2 / L ^ 2) :=
    hA2.trans (hCS.trans (mul_le_mul_of_nonneg_left hT hC))
  have hL2 : 0 < L ^ 2 := pow_pos hL 2
  have hL2ne : L ^ 2 ≠ 0 := ne_of_gt hL2
  have hmul := mul_le_mul_of_nonneg_right hCB (le_of_lt hL2)
  have hlhs : (a * X * Real.sqrt X / L) ^ 2 * L ^ 2 = a ^ 2 * X ^ 3 := by
    rw [div_pow, div_mul_cancel₀ _ hL2ne, mul_pow, mul_pow, hsq]
    ring
  have hrhs : C * (b * X ^ 2 / L ^ 2) * L ^ 2 = C * b * X ^ 2 := by
    rw [mul_assoc, div_mul_cancel₀ _ hL2ne]
    ring
  rw [hlhs, hrhs] at hmul
  have hX2 : 0 < X ^ 2 := pow_pos hX 2
  have hstep : a ^ 2 * X * X ^ 2 ≤ (C * b) * X ^ 2 := by nlinarith [hmul]
  have hfin : a ^ 2 * X ≤ C * b := le_of_mul_le_mul_right hstep hX2
  calc a ^ 2 / b * X = a ^ 2 * X / b := by ring
    _ ≤ C := (div_le_iff₀ hb).mpr (by linarith)

/-- The density step with the moments stated for an abstract family of finsets, so that the two
moment inputs enter exactly as they are given. -/
private theorem cs_density_of_moments (R : ℕ → ℕ) (s : ℕ → Finset ℕ) (a b : ℝ)
    (ha : 0 < a) (hb : 0 < b)
    (hfirst : ∀ᶠ X : ℕ in Filter.atTop,
      a * (X : ℝ) * Real.sqrt (X : ℝ) / Real.log (X : ℝ) ≤ (s X).sum (fun n => (R n : ℝ)))
    (hsecond : ∀ᶠ X : ℕ in Filter.atTop,
      (s X).sum (fun n => (R n : ℝ) ^ 2) ≤ b * (X : ℝ) ^ 2 / (Real.log (X : ℝ)) ^ 2) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ X : ℕ in Filter.atTop, c * X ≤ ((s X).card : ℝ) := by
  classical
  refine ⟨a ^ 2 / b, by positivity, ?_⟩
  filter_upwards [hfirst, hsecond, Filter.eventually_ge_atTop 2] with X h1 h2 hX
  have hX0 : (0 : ℝ) < (X : ℝ) := by
    have : (0 : ℕ) < X := by omega
    exact_mod_cast this
  have hL : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast hX)
  have hC : (0 : ℝ) ≤ ((s X).card : ℝ) := Nat.cast_nonneg _
  have hCS := sq_sum_le_card_mul_sum_sq (s := s X) (f := fun n => (R n : ℝ))
  exact cs_density_algebra ha hb hX0 hL hC hCS h1 h2

/-- LEAF 4, Cauchy-Schwarz.  Given a multiplicity `R` that is nonzero exactly on the representable
values, and the first and second moment estimates of LEAF 2 and LEAF 3 with constants `a` and `b`,
there is `c > 0` with `c * X ≤ #A X` for all large `X`.  On `A X` the multiplicity is at least
`1`, and Cauchy-Schwarz over `A X` gives `(sum R) ^ 2 ≤ (#A X) * (sum R ^ 2)`; dividing the
squared first moment by the second moment leaves `a ^ 2 / b` times `X`, since the two powers of the
logarithm cancel.  It bounds the number of representable values, and is weaker than the target,
which is about `X - euExc X`. -/
private theorem leaf_cauchy_schwarz_density (R : ℕ → ℕ)
    (hR : ∀ n : ℕ, 1 ≤ n → (R n ≠ 0 ↔ IsEuler (8 * n + 3)))
    (a b : ℝ) (ha : 0 < a) (hb : 0 < b)
    (hfirst : ∀ᶠ X : ℕ in Filter.atTop,
      a * (X : ℝ) * Real.sqrt (X : ℝ) / Real.log (X : ℝ) ≤
        Finset.sum ((Finset.Icc 1 X).filter (fun n => IsEuler (8 * n + 3)))
          (fun n => (R n : ℝ)))
    (hsecond : ∀ᶠ X : ℕ in Filter.atTop,
      Finset.sum ((Finset.Icc 1 X).filter (fun n => IsEuler (8 * n + 3)))
          (fun n => (R n : ℝ) ^ 2)
        ≤ b * (X : ℝ) ^ 2 / (Real.log (X : ℝ)) ^ 2) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ X : ℕ in Filter.atTop,
      c * X ≤ (((Finset.Icc 1 X).filter (fun n => IsEuler (8 * n + 3))).card : ℝ) :=
  cs_density_of_moments R (fun X => (Finset.Icc 1 X).filter (fun n => IsEuler (8 * n + 3)))
    a b ha hb hfirst hsecond

/-- LEAF 5, the complement identity.  The representable count inside `[1, X]` is `X - euExc X`:
the interval has `X` elements and `euExc X` counts the rest of it.  No estimate, and no
hypothesis.  At `X = 0` both sides are `0`. -/
private theorem leaf_card_eq_complement (X : ℕ) :
    ((Finset.Icc 1 X).filter (fun n => IsEuler (8 * n + 3))).card = X - euExc X := by
  classical
  have h := Finset.card_filter_add_card_filter_not (s := Finset.Icc 1 X)
    (p := fun n => IsEuler (8 * n + 3))
  have hcard : (Finset.Icc 1 X).card = X := by
    rw [Nat.card_Icc]
    omega
  unfold euExc
  omega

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
private theorem second_of_offdiag (R : ℕ → ℕ)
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
private theorem leaf_offdiag_second_moment (R : ℕ → ℕ)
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
private theorem leaf_second_moment_card_def (R : ℕ → ℕ)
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
private theorem route_euler_positive_density_aux :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ X : ℕ in Filter.atTop, c * X ≤ ((X - euExc X : ℕ) : ℝ) := by
  obtain ⟨R, hRdef, hR⟩ := leaf_representation_multiplicity
  obtain ⟨a, ha, hfirst⟩ := leaf_first_moment_card R hRdef hR
  obtain ⟨b, hb, hsecond⟩ := leaf_second_moment_card_def R hRdef hR
  obtain ⟨c, hc, hcard⟩ := leaf_cauchy_schwarz_density R hR a b ha hb hfirst hsecond
  refine ⟨c, hc, ?_⟩
  filter_upwards [hcard] with X hX
  rw [← leaf_card_eq_complement X]
  exact hX

/-- ROUTE ATTEMPT, BLOCKED. Almost all `8n + 3` are represented, the analogue for `2p + x²` of
Davenport and Heilbronn 1937 for `p + x²`. Weaker than the problem.

The target is `euExc X = o(X)`, i.e. almost all `8n + 3` are `x² + 2p`. This is an
analytic-number-theory statement (a square plus twice a prime, restricted to `3 mod 8`): proving
it requires Bombieri–Vinogradov / large-sieve / circle-method input for the prime values of
`4n + 1 - 2k(k + 1)`, none of which is available in Mathlib v4.35.0.

The unconditional inputs in this file go the wrong way or give no rate:
  - `euExc_le`        : `euExc X ≤ X`          (trivial upper bound, not `o(X)`)
  - `euler_represented_infinite` : infinitely many represented (no density rate)
  - `euB_sound`       : `euB n = true → represented`, but `euB` only checks `k < 40`; each fixed
    `k` gives primes of density 0, so the covered set has density 0.

No elementary proof of `euExc X = o(X)` is available from these lemmas, so the sorry is left
pending the missing analytic infrastructure. -/
theorem route_euler_almost_all :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ X : ℕ in Filter.atTop, (euExc X : ℝ) ≤ ε * X := by
  sorry

/-- ROUTE ATTEMPT, BLOCKED. A positive proportion of `8n + 3` are represented.
Expected by a second moment over `x`, as in Hua's sum of a prime and a square; weaker than the
problem.

`EulerDensity.positive_density_of_almost_all` reduces this to `route_euler_almost_all` with
`c = 1 / 2`, but that input is the blocked sorry above, so this route is also pending the missing
analytic infrastructure. No independent elementary positive-density proof is available from the
lemmas in this file (each fixed `k` in `euB` covers density 0). -/
theorem route_euler_positive_density :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ X : ℕ in Filter.atTop, c * X ≤ ((X - euExc X : ℕ) : ℝ) :=
  route_euler_positive_density_aux

/-! ### 2. Powerful number as a prime plus a powerful number -/

/-- `n` is powerful: every prime factor divides it at least twice. `1` counts. `0 < n` is built in, so
`0` is excluded, though the plain condition holds for it. Harmless for `PowerfulPrimeStatement`: it
has `1 < N`, and a summand `M = 0` would make `N` prime, which is not powerful. -/
def Powerful (n : ℕ) : Prop := 0 < n ∧ ∀ p : ℕ, p.Prime → p ∣ n → p ^ 2 ∣ n

/-- **OPEN, sealed.** Every powerful `N > 1` is a prime plus a powerful number. -/
def PowerfulPrimeStatement : Prop :=
  ∀ N : ℕ, Powerful N → 1 < N → ∃ p M : ℕ, p.Prime ∧ Powerful M ∧ N = p + M

theorem powerful_one : Powerful 1 :=
  ⟨one_pos, fun p hp h => absurd (Nat.dvd_one.mp h) hp.ne_one⟩

theorem powerful_sq {k : ℕ} (hk : 0 < k) : Powerful (k ^ 2) :=
  ⟨by positivity, fun _ hp h => pow_dvd_pow_of_dvd (hp.dvd_of_dvd_pow h) 2⟩

theorem powerful_eight_sq {a : ℕ} (ha : 0 < a) : Powerful (8 * a ^ 2) := by
  refine ⟨by positivity, fun p hp h => ?_⟩
  rcases (Nat.Prime.dvd_mul hp).mp h with h8 | h2
  · have : p ∣ 2 ^ 3 := by simpa using h8
    have h2' := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow this)
    subst h2'
    exact ⟨2 * a ^ 2, by ring⟩
  · exact Dvd.dvd.mul_left (pow_dvd_pow_of_dvd (hp.dvd_of_dvd_pow h2) 2) 8

theorem not_powerful_six : ¬ Powerful 6 := by
  rintro ⟨_, h⟩
  exact absurd (h 2 Nat.prime_two (by norm_num)) (by norm_num)

theorem not_powerful_two : ¬ Powerful 2 := by
  rintro ⟨_, h⟩
  exact absurd (h 2 Nat.prime_two (by norm_num)) (by norm_num)

/-- Vacuity: `4 = 3 + 1`, `9 = 5 + 4`. -/
theorem rep_four : ∃ p M : ℕ, p.Prime ∧ Powerful M ∧ 4 = p + M :=
  ⟨3, 1, Nat.prime_three, powerful_one, rfl⟩

theorem rep_nine : ∃ p M : ℕ, p.Prime ∧ Powerful M ∧ 9 = p + M :=
  ⟨5, 4, by norm_num, by simpa using powerful_sq (k := 2) (by norm_num), rfl⟩

/-- If `1` were excluded, `4` would fail, so the statement needs `1` powerful. -/
theorem not_rep_four_of_one_excluded :
    ¬ ∃ p M : ℕ, p.Prime ∧ Powerful M ∧ 1 < M ∧ 4 = p + M := by
  rintro ⟨p, M, hp, hM, h1, e⟩
  have := hp.two_le
  have hM2 : M = 2 := by omega
  subst hM2
  exact not_powerful_two hM

/-- The square route: if `2m - 1` is prime then `m² = (2m - 1) + (m - 1)²`. PROVED, elementary. -/
theorem sq_of_prime {m : ℕ} (hm : 2 ≤ m) (hp : (2 * m - 1).Prime) :
    ∃ p M : ℕ, p.Prime ∧ Powerful M ∧ m ^ 2 = p + M := by
  refine ⟨_, (m - 1) ^ 2, hp, powerful_sq (by omega), ?_⟩
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  have h1 : 2 * (k + 1) - 1 = 2 * k + 1 := by omega
  have h2 : k + 1 - 1 = k := by omega
  rw [h1, h2]
  ring

/-- With square `M`, `m²` is `p + M` only for `p = 2m - 1`, so the square route is exhausted when
`2m - 1` is composite and a nonsquare `M` is forced. PROVED, elementary. -/
theorem sq_route_exhausted {m p a : ℕ} (hp : p.Prime) (e : m ^ 2 = p + a ^ 2) : p = 2 * m - 1 := by
  have hp2 := hp.two_le
  have ham : a < m := by
    by_contra hc
    have : m ^ 2 ≤ a ^ 2 := Nat.pow_le_pow_left (not_lt.mp hc) 2
    omega
  obtain ⟨d, rfl⟩ : ∃ d, m = a + d := ⟨m - a, by omega⟩
  have hd : 0 < d := by omega
  have hpd : p = d * (2 * a + d) := by
    have : (a + d) ^ 2 = d * (2 * a + d) + a ^ 2 := by ring
    omega
  rcases (Nat.prime_mul_iff.mp (hpd ▸ hp)) with ⟨hd2, h⟩ | ⟨_, h⟩
  · have := hd2.two_le
    omega
  · subst h
    omega


mutual
def pellM : ℕ → ℕ
| 0 => 5
| (n+1) => 3 * pellM n + 8 * pellA n

def pellA : ℕ → ℕ
| 0 => 1
| (n+1) => pellM n + 3 * pellA n
end

def state (n : ℕ) : ℕ × ℕ := (pellM n % 5, pellA n % 5)

lemma state_succ (n : ℕ) : state (n + 1) = ((3 * (state n).1 + 8 * (state n).2) % 5, ((state n).1 + 3 * (state n).2) % 5) := by
  dsimp [state]
  have h1 : pellM (n + 1) = 3 * pellM n + 8 * pellA n := rfl
  have h2 : pellA (n + 1) = pellM n + 3 * pellA n := rfl
  rw [h1, h2]
  ext <;> dsimp <;> omega

lemma state_6n (n : ℕ) : state (6 * n) = (0, 1) := by
  induction' n with n ih
  · rfl
  · have h1 : 6 * (n + 1) = 6 * n + 6 := by ring
    rw [h1]
    have step1 : state (6 * n + 1) = (3, 3) := by rw [state_succ, ih]; rfl
    have step2 : state (6 * n + 2) = (3, 2) := by rw [state_succ, step1]; rfl
    have step3 : state (6 * n + 3) = (0, 4) := by rw [state_succ, step2]; rfl
    have step4 : state (6 * n + 4) = (2, 2) := by rw [state_succ, step3]; rfl
    have step5 : state (6 * n + 5) = (2, 3) := by rw [state_succ, step4]; rfl
    have step6 : state (6 * n + 6) = (0, 1) := by rw [state_succ, step5]; rfl
    exact step6

lemma state_6n_1 (n : ℕ) : state (6 * n + 1) = (3, 3) := by
  have step1 : state (6 * n + 1) = (3, 3) := by rw [state_succ, state_6n]; rfl
  exact step1

lemma pell_eq (n : ℕ) : (pellM n)^2 = 17 + 8 * (pellA n)^2 := by
  induction' n with n ih
  · rfl
  · have h1 : pellM (n+1) = 3 * pellM n + 8 * pellA n := rfl
    have h2 : pellA (n+1) = pellM n + 3 * pellA n := rfl
    rw [h1, h2]
    nlinarith

lemma div_5_2m_1 (n : ℕ) : (2 * pellM (6 * n + 1) - 1) % 5 = 0 := by
  have h : pellM (6 * n + 1) % 5 = 3 := by
    have h2 := state_6n_1 n
    exact congrArg Prod.fst h2
  omega

lemma pellM_ge (n : ℕ) : pellM n ≥ 5 := by
  induction' n with n ih
  · rfl
  · have h1 : pellM (n+1) = 3 * pellM n + 8 * pellA n := rfl
    rw [h1]
    omega

lemma pellM_ge_11 (n : ℕ) : pellM (n + 1) ≥ 23 := by
  induction' n with n ih
  · rfl
  · have h1 : pellM (n+2) = 3 * pellM (n+1) + 8 * pellA (n+1) := rfl
    rw [h1]
    omega

lemma not_prime_2m_1 (n : ℕ) : ¬ (2 * pellM (6 * n + 1) - 1).Prime := by
  intro h
  have h1 := div_5_2m_1 n
  have h2 : 5 ∣ 2 * pellM (6 * n + 1) - 1 := Nat.dvd_of_mod_eq_zero h1
  have h3 : 2 * pellM (6 * n + 1) - 1 = 5 := by
    have tmp := (Nat.prime_dvd_prime_iff_eq (by norm_num) h).mp h2
    exact tmp.symm
  have h4 : pellM (6 * n + 1) ≥ 23 := by
    have := pellM_ge_11 (6 * n)
    exact this
  omega

lemma pellA_ge_1 (n : ℕ) : pellA n ≥ 1 := by
  induction' n with n ih
  · rfl
  · have h2 : pellA (n+1) = pellM n + 3 * pellA n := rfl
    rw [h2]
    omega

lemma pellM_mono (n : ℕ) : pellM n < pellM (n + 1) := by
  have h1 : pellM (n+1) = 3 * pellM n + 8 * pellA n := rfl
  rw [h1]
  have hm := pellM_ge n
  omega

lemma pellM_ge_n (n : ℕ) : pellM n ≥ n := by
  induction' n with n ih
  · omega
  · have h := pellM_mono n
    omega

/-- ROUTE, PROVED. Infinitely many squares with `2m - 1` composite still work, through `M = 8 a²`:
the Pell family `m² - 8 a² = 17`, `(5, 1) ↦ (3m + 8a, m + 3a)`, plus a periodicity mod a small prime
to force `2m - 1` composite. -/
theorem route_powerful_nonsquare_family :
    ∀ K : ℕ, ∃ m > K, ¬ (2 * m - 1).Prime ∧ ∃ p a : ℕ, p.Prime ∧ 0 < a ∧ m ^ 2 = p + 8 * a ^ 2 := by
  intro K
  let N := K
  use pellM (6 * N + 1)
  constructor
  · have h1 := pellM_ge_n (6 * N + 1)
    omega
  · constructor
    · exact not_prime_2m_1 N
    · use 17, pellA (6 * N + 1)
      constructor
      · norm_num
      · constructor
        · have := pellA_ge_1 (6 * N + 1)
          omega
        · have := pell_eq (6 * N + 1)
          omega


/-! ### The logical geography of the two density statements -/

/-- `euExc` is monotone in the bound. -/
private theorem euExc_mono {X Y : ℕ} (h : X ≤ Y) : euExc X ≤ euExc Y := by
  classical
  unfold euExc
  refine Finset.card_le_card ?_
  intro n hn
  simp only [Finset.mem_filter, Finset.mem_Icc] at hn ⊢
  exact ⟨⟨hn.1.1, le_trans hn.1.2 h⟩, hn.2⟩

/-- The sealed statement is exactly "no exception past some threshold". `euExc X` counts only the
exceptions at or below `X`, so `euExc` vanishing eventually is the same as `euExc` vanishing
everywhere. This is the precise gap between the conjecture (`euExc X = 0`) and the almost-all route
(`euExc X = o(X)`). -/
theorem statement_iff_euExc_eventually_zero :
    Euler8n3Statement ↔ ∀ᶠ X : ℕ in Filter.atTop, euExc X = 0 := by
  constructor
  · intro h
    filter_upwards with X
    exact (statement_iff_euExc.mp h) X
  · intro h
    refine statement_iff_euExc.mpr (fun X => ?_)
    obtain ⟨X0, hX0⟩ := Filter.eventually_atTop.mp h
    have hle : euExc X ≤ euExc (max X X0) := euExc_mono (le_max_left X X0)
    have hz : euExc (max X X0) = 0 := hX0 (max X X0) (le_max_right X X0)
    omega

/-- The sealed statement implies the almost-all route, so that route is strictly weaker than the
problem. This is the direction that needs no analysis. -/
theorem euler_statement_implies_almost_all (h : Euler8n3Statement) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ X : ℕ in Filter.atTop, (euExc X : ℝ) ≤ ε * X := by
  intro ε hε
  have h0 : ∀ X : ℕ, euExc X = 0 := statement_iff_euExc.mp h
  filter_upwards with X
  rw [h0 X, Nat.cast_zero]
  exact mul_nonneg hε.le (Nat.cast_nonneg X)

/-- The almost-all bound is equivalent to its dyadic form, the form a second-moment or level-set
argument naturally produces. -/
theorem route_euler_almost_all_iff_dyadic :
    (∀ ε : ℝ, 0 < ε → ∀ᶠ X : ℕ in Filter.atTop, (euExc X : ℝ) ≤ ε * X) ↔
    (∀ ε : ℝ, 0 < ε → ∀ᶠ k : ℕ in Filter.atTop,
      (euExc (2 ^ k) : ℝ) ≤ ε * ((2 ^ k : ℕ) : ℝ)) := by
  constructor
  · intro h ε hε
    obtain ⟨X0, hX0⟩ := Filter.eventually_atTop.mp (h ε hε)
    rw [Filter.eventually_atTop]
    refine ⟨Nat.log 2 X0 + 1, fun k hk => ?_⟩
    refine hX0 (2 ^ k) (le_trans (le_of_lt (Nat.lt_pow_succ_log_self (b := 2) (by norm_num) X0)) ?_)
    exact pow_le_pow_right' (by norm_num) hk
  · intro h ε hε
    have hε2 : 0 < ε / 2 := by linarith
    obtain ⟨K, hK⟩ := Filter.eventually_atTop.mp (h (ε / 2) hε2)
    rw [Filter.eventually_atTop]
    refine ⟨2 ^ K, fun X hX => ?_⟩
    have hXpos : 0 < X := lt_of_lt_of_le (by positivity : (0 : ℕ) < 2 ^ K) hX
    have hXne : X ≠ 0 := by omega
    set k := Nat.log 2 X with hk
    have h1 : 2 ^ k ≤ X := Nat.pow_log_le_self 2 hXne
    have h2 : X < 2 ^ (k + 1) := by
      simpa [← hk] using Nat.lt_pow_succ_log_self (b := 2) (by norm_num) X
    have hKle : K ≤ k := by
      have h3 : 2 ^ K < 2 ^ (k + 1) := lt_of_le_of_lt hX h2
      have h4 : K < k + 1 := (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).mp h3
      omega
    have hstep : euExc X ≤ euExc (2 ^ (k + 1)) := euExc_mono (le_of_lt h2)
    have hb : (euExc (2 ^ (k + 1)) : ℝ) ≤ (ε / 2) * ((2 ^ (k + 1) : ℕ) : ℝ) :=
      hK (k + 1) (by omega)
    have hcast : ((2 ^ (k + 1) : ℕ) : ℝ) = 2 * ((2 ^ k : ℕ) : ℝ) := by
      rw [pow_succ]
      push_cast
      ring
    have hX' : ((2 ^ k : ℕ) : ℝ) ≤ (X : ℝ) := by exact_mod_cast h1
    calc (euExc X : ℝ) ≤ (euExc (2 ^ (k + 1)) : ℝ) := by exact_mod_cast hstep
      _ ≤ (ε / 2) * ((2 ^ (k + 1) : ℕ) : ℝ) := hb
      _ = ε * ((2 ^ k : ℕ) : ℝ) := by rw [hcast]; ring
      _ ≤ ε * (X : ℝ) := by nlinarith

end LeanLab.OpenProblems.State1612
