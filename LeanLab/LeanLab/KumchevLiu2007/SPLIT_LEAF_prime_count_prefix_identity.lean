/-
Split of the sealed OPEN leaf `LEAF_prime_count_prefix_identity` in
`LeanLab.KumchevLiu2007.SPLIT_LEAF_siegel_walfisz_subinterval`.  The statement
is kept verbatim in `LEAF_prime_count_prefix_identity_split`, proved from the
leaves below with no sorry of its own.  The leaves isolate the inclusion of
the two prefix prime sets, the set-difference identity expressing the
interval as the larger prefix minus the smaller prefix, the identification of
a prefix prime set with a finite ceiling filter, and the cardinality identity
for the difference of finite subsets.  No existing declaration is changed
and no new definition is added.
-/
import LeanLab.KumchevLiu2007.SPLIT_LEAF_siegel_walfisz_subinterval

namespace LeanLab.KumchevLiu2007.Task768e

open Real Complex MeasureTheory LeanLab.KumchevLiu2007 Task556a Task556d BlockSplit628
open scoped BigOperators Topology
attribute [local instance] Classical.propDecidable

/-- LEAF: Step 1, inclusion of prefix prime sets.  If u ≤ v then every prime
p below u in the residue class b modulo q is also a prime below v in the same
residue class, so the smaller prefix set is a subset of the larger one. -/
theorem LEAF_prime_prefix_subset (q b : ℕ) (u v : ℝ) (huv : u ≤ v) :
    {p : ℕ | p.Prime ∧ (p : ℝ) < u ∧ p ≡ b [ZMOD q]} ⊆
      {p : ℕ | p.Prime ∧ (p : ℝ) < v ∧ p ≡ b [ZMOD q]} := by
  intro p hp
  exact ⟨hp.1, lt_of_lt_of_le hp.2.1 huv, hp.2.2⟩

/-- LEAF: Step 2, set-difference identity for the prime-count interval.  The
primes p with u ≤ p < v in the residue class equal the set of such primes
below v with the set of such primes below u removed. -/
theorem LEAF_prime_prefix_diff_eq (q b : ℕ) (u v : ℝ) :
    {p : ℕ | p.Prime ∧ (u : ℝ) ≤ p ∧ p < v ∧ p ≡ b [ZMOD q]} =
      {p : ℕ | p.Prime ∧ (p : ℝ) < v ∧ p ≡ b [ZMOD q]} \
        {p : ℕ | p.Prime ∧ (p : ℝ) < u ∧ p ≡ b [ZMOD q]} := by
  ext p
  simp only [Set.mem_ofPred_eq, Set.mem_sdiff]
  constructor
  · rintro ⟨hp, hup, hpv, hmod⟩
    refine ⟨⟨hp, hpv, hmod⟩, ?_⟩
    rintro ⟨_, hpu, _⟩
    exact not_lt_of_ge hup hpu
  · rintro ⟨⟨hp, hpv, hmod⟩, hnot⟩
    refine ⟨hp, ?_, hpv, hmod⟩
    by_contra h
    exact hnot ⟨hp, not_le.mp h, hmod⟩

/-- LEAF: Step 3, prefix prime sets are finite ceiling filters.  For every
real bound v, the primes p < v in the residue class b modulo q are exactly
the elements of the finite range filter below ⌈v⌉₊. -/
theorem LEAF_prime_prefix_eq_filter (q b : ℕ) (v : ℝ) :
    {p : ℕ | p.Prime ∧ (p : ℝ) < v ∧ p ≡ b [ZMOD q]} =
      ↑((Finset.range ⌈v⌉₊).filter (fun p : ℕ => p.Prime ∧ p ≡ b [ZMOD q])) := by
  ext p
  simp only [Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_filter, Finset.mem_range]
  rw [Nat.lt_ceil]
  tauto

/-- LEAF: Step 4, cardinality identity for the difference of finite sets.
If t is a subset of a finite set s of naturals, then the cardinality of s \ t
is the natural difference of their cardinalities, and its real cast is the
difference of the real casts. -/
theorem LEAF_prime_prefix_card_sdiff_real (s t : Set ℕ) (hs : s.Finite) (hsub : t ⊆ s) :
    (Nat.card ↥(s \ t) : ℝ) = (Nat.card ↥s : ℝ) - (Nat.card ↥t : ℝ) := by
  simp only [Nat.card_coe_set_eq]
  exact Set.cast_ncard_sdiff hsub hs

/-- Exact sealed statement, assembled from the four leaves above with no
sorry of its own and without using the target theorem. -/
theorem LEAF_prime_count_prefix_identity_split (q b : ℕ) (u v : ℝ) (huv : u ≤ v) : (Nat.card {p : ℕ | p.Prime ∧ (u : ℝ) ≤ p ∧ p < v ∧ p ≡ b [ZMOD q]} : ℝ) = (Nat.card {p : ℕ | p.Prime ∧ (p : ℝ) < v ∧ p ≡ b [ZMOD q]} : ℝ) - (Nat.card {p : ℕ | p.Prime ∧ (p : ℝ) < u ∧ p ≡ b [ZMOD q]} : ℝ) := by
  classical
  have hfinEq := LEAF_prime_prefix_eq_filter q b v
  have hfin : {p : ℕ | p.Prime ∧ (p : ℝ) < v ∧ p ≡ b [ZMOD q]}.Finite := by
    rw [hfinEq]
    exact Finset.finite_toSet _
  have hsub : {p : ℕ | p.Prime ∧ (p : ℝ) < u ∧ p ≡ b [ZMOD q]} ⊆
      {p : ℕ | p.Prime ∧ (p : ℝ) < v ∧ p ≡ b [ZMOD q]} :=
    LEAF_prime_prefix_subset q b u v huv
  have hcard := LEAF_prime_prefix_card_sdiff_real
    {p : ℕ | p.Prime ∧ (p : ℝ) < v ∧ p ≡ b [ZMOD q]}
    {p : ℕ | p.Prime ∧ (p : ℝ) < u ∧ p ≡ b [ZMOD q]} hfin hsub
  rw [LEAF_prime_prefix_diff_eq q b u v]
  exact hcard

end LeanLab.KumchevLiu2007.Task768e

#print axioms LeanLab.KumchevLiu2007.Task768e.LEAF_prime_count_prefix_identity_split
