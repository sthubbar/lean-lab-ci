/-
Kumchev and Liu 2007, P0088. Leaves for the fourth term of display 28 on the low
theta2 slice, pages 4 to 6, hypothesis A1.2 and displays 25 and 26.

The leaf Task768e.leaf_termD_low_theta is split in SPLIT_low_theta_termD.lean into a
proved assembly, namely arc decomposition, display 22 for T2 and summation over q, and a
proved pointwise bound for the prime sum on each arc, from the two leaves stated here.

The existing route BlockSplit628.block_inner_prime_correction is closed only through the
refuted Task556a.prime_short_interval_character. Its smooth weight f1 of m is multiplied by
the character chi of m, and for a principal character of modulus above one that form of A1.2
is false, because chi of m is zero on the integers sharing a factor with the modulus while the
prime weight keeps them. The leaf D1a keeps the character on the prime indicator only and
subtracts D of chi times the plain smooth weight. That is the form that the Siegel Walfisz
argument gives and that display 25 needs. In the expansion of e of a m over q over the
characters, the principal term carries mu of q over phi of q times the sum of 1 over log m
over all of the window.

No paper error is claimed. AI wrote the Lean code. Goldbach is open.

Truth check of each leaf.
Leaf D1a. For a nonprincipal character modulo q at most log X to the power B this is the
Siegel Walfisz theorem in short intervals of length X^{7/12 + eps/2}, uniformly for
subintervals, that is Huxley type zero density together with Siegel's theorem. For the
principal character every prime of the window exceeds q once eps is below 5/6, so the sum is
the prime count minus the sum of 1 over log m, again a short interval prime number theorem
with error Y times log X to the power minus 5B. At eps equal to 5/6 the window is from 0 to X
and the at most q primes dividing q change the left side by at most q, below the right side.
The exponent minus 5 is the one of page 5 hypothesis A1.2. Subintervals are arbitrary reals
u at most v, which is the same claim as for subintervals of the window since the sum only
sees the part inside the window.
Leaf D25. For m coprime to q, e of a m over q is the sum over the characters chi modulo q of
c_chi times chi of m, with c_chi equal to 1 over phi q times the sum over units n of conj chi
of n times e of a n over q. For a coprime to q each c_chi has norm at most sqrt q over phi q,
because a Gauss sum of a character modulo q, primitive or not, has norm at most sqrt q.
The coefficient c_chi for the principal character is mu of q over phi of q. The right side has
the extra term q for the at most q primes dividing q, which the expansion misses. The claim
holds for every X and Y with no size assumption, and for q equal to 1 it is an identity.
The partial summation step after display 25 is proved in SPLIT_low_theta_termD.lean as
abel_exponential, with the hypothesis x0 at most x1 that its bound needs when the set is empty.
-/
import LeanLab.KumchevLiu2007.BlockMajorModels628

namespace LeanLab.KumchevLiu2007.Task768d

open Real Complex MeasureTheory LeanLab.KumchevLiu2007 Task556a Task556d BlockSplit628
open scoped BigOperators Topology
attribute [local instance] Classical.propDecidable

/-- LEAF: P0088 page 5 hypothesis A1.2 for the primes, in the true form: Siegel Walfisz in
every subinterval of the window, for every Dirichlet character chi of modulus q at most
log X to the power B, with the character on the prime indicator only and D of chi times the
plain weight 1 over log m. Class HARD. Cited, page 15 first paragraph of Section 4. -/
theorem leaf_D1a_prime_character_short :
    ∀ B : ℝ, 0 < B → ∀ ε : ℝ, 0 < ε → ε ≤ 5 / 6 →
      ∃ C X0 : ℝ, 0 < C ∧ ∀ X : ℝ, X0 ≤ X →
        ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ Real.log X ^ B →
        ∀ χ : DirichletCharacter ℂ q, ∀ u v : ℝ, u ≤ v →
          ‖∑ m ∈ (primeWindow X (windowY X ε)).filter
              (fun m : ℕ => u ≤ (m : ℝ) ∧ (m : ℝ) < v),
              ((if m.Prime then χ m else 0) -
                (if χ = 1 then ((1 / Real.log (m : ℝ) : ℝ) : ℂ) else 0))‖ ≤
            C * windowY X ε * (Real.log X ^ B) ^ (-5 : ℤ) := by
  sorry

/-- LEAF: P0088 page 6 display 25, orthogonality of the characters modulo q applied to
e of a m over q, with Gauss sums of norm at most sqrt q, in the form with the exponential factor
e of beta m kept inside the sums W1 of page 5 display 18, true form. The extra q on the right
is for primes of the window dividing q. Class MEDIUM. -/
theorem leaf_D25_character_expansion :
    ∀ (X Y : ℝ) (q a : ℕ) [NeZero q], Nat.Coprime a q → ∀ β : ℝ,
      ‖primeSum X Y ((a : ℝ) / q + β) -
          ((ArithmeticFunction.moebius q : ℤ) : ℂ) / (Nat.totient q : ℂ) * T1 X Y β‖ ≤
        Real.sqrt q / (Nat.totient q : ℝ) *
          (∑ χ : DirichletCharacter ℂ q,
            ‖∑ m ∈ primeWindow X Y,
              ((if m.Prime then χ m else 0) -
                (if χ = 1 then ((1 / Real.log (m : ℝ) : ℝ) : ℂ) else 0)) *
              fourier (m : ℤ) (β : AddCircle (1 : ℝ))‖) + q := by
  sorry

end LeanLab.KumchevLiu2007.Task768d
