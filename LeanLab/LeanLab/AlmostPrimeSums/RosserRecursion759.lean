/-
AI wrote this Lean code for CODEX task759. Goldbach is open.
Finite Rosser recursion ported from RosserFirst, Decomp326a and Decomp535a.
Only the finite prerequisites of the main sum comparison are included.
-/
import LeanLab.AlmostPrimeSums.RosserCore759
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

namespace LeanLab.AlmostPrimeSums.RosserRecursion759
open Finset Real ArithmeticFunction BoundingSieve LeanLab.AlmostPrimeSums.Decomp1527b
attribute [local instance] Classical.propDecidable

/-- The first stopping term at the prime threshold w. It is T1 at level
w cubed for nonnegative w. BJS p. 10 equation 28. -/
noncomputable def rosserFirstBoundary (s : BoundingSieve) (w : ℝ) : ℝ :=
  ∑ p ∈ s.prodPrimes.primeFactors.filter (fun p : ℕ => w ≤ (p : ℝ)),
    s.nu p * ∏ q ∈ s.prodPrimes.primeFactors.filter (fun q => q < p), (1 - s.nu q)

/-- The first stopping term is the lower cutoff product minus the full
sieve product. This is the T1 product difference on BJS p. 11. -/
theorem rosserFirstBoundary_eq_product_sub (s : BoundingSieve) (w : ℝ) :
    rosserFirstBoundary s w =
      (∏ p ∈ s.prodPrimes.primeFactors.filter (fun p : ℕ => (p : ℝ) < w), (1 - s.nu p)) -
        ∏ p ∈ s.prodPrimes.primeFactors, (1 - s.nu p) := by
  classical
  let P := s.prodPrimes.primeFactors
  let L := P.filter (fun p : ℕ => (p : ℝ) < w)
  let f : ℕ → ℝ := fun p => s.nu p * ∏ q ∈ P.filter (fun q => q < p), (1 - s.nu q)
  have hprefix : ∀ p ∈ L, L.filter (fun q => q < p) = P.filter (fun q => q < p) := by
    intro p hp
    have hpw := (Finset.mem_filter.mp hp).2
    ext q
    simp only [L, Finset.mem_filter]
    constructor
    · rintro ⟨⟨hq, _⟩, hqp⟩; exact ⟨hq, hqp⟩
    · rintro ⟨hq, hqp⟩
      exact ⟨⟨hq, (Nat.cast_lt.mpr hqp).trans hpw⟩, hqp⟩
  have hlow := Finset.prod_one_sub_ordered L s.nu
  have hsum : (∑ p ∈ L, s.nu p * ∏ q ∈ L.filter (fun q => q < p), (1 - s.nu q)) =
      ∑ p ∈ L, f p := by
    apply Finset.sum_congr rfl
    intro p hp
    rw [hprefix p hp]
  rw [hsum] at hlow
  have hfull := Finset.prod_one_sub_ordered P s.nu
  have hsplit := Finset.sum_filter_add_sum_filter_not P (fun p : ℕ => (p : ℝ) < w) f
  simp only [not_lt] at hsplit
  change (∑ p ∈ P.filter (fun p : ℕ => w ≤ (p : ℝ)), f p) =
    (∏ p ∈ L, (1 - s.nu p)) - ∏ p ∈ P, (1 - s.nu p)
  linarith

/-- The logarithmic threshold used for T1 has cube exactly D for positive
D. Derived change of parameter for BJS p. 11. -/
theorem rosser_first_threshold_cube (D : ℝ) (hD : 0 < D) :
    (exp (log D / 3)) ^ 3 = D := by
  rw [← exp_nat_mul]
  convert exp_log hD using 1 <;> congr 1 <;> ring

/-- The sieve product with a moving internal cutoff. Nathanson p. 241,
the definition of V used in equation 9.9. -/
noncomputable def rosserPrefixProduct326 (s : BoundingSieve) (z : ℝ) : ℝ :=
  ∏ p ∈ s.prodPrimes.primeFactors.filter (fun p : ℕ => (p : ℝ) < z), (1 - s.nu p)

/-- The first stopping boundary inside a moving prime prefix. Nathanson
p. 241 equation 9.9 and p. 245 equation 9.13. Unlike the existing full
boundary, this expression excludes primes at or above its upper cutoff. -/
noncomputable def rosserIntervalBoundary326 (s : BoundingSieve) (w z : ℝ) : ℝ :=
  ∑ p ∈ s.prodPrimes.primeFactors.filter
      (fun p : ℕ => w ≤ (p : ℝ) ∧ (p : ℝ) < z),
    s.nu p * ∏ q ∈ s.prodPrimes.primeFactors.filter (fun q => q < p), (1 - s.nu q)

/-- The internal boundary telescopes to the difference of prefix products.
Nathanson pp. 241 to 242 equation 9.9. This finite identity requires no
density estimate and works with primes above the upper cutoff present. -/
theorem rosserIntervalBoundary_eq_sub326 (s : BoundingSieve) (w z : ℝ) (hwz : w ≤ z) :
    rosserIntervalBoundary326 s w z =
      rosserPrefixProduct326 s w - rosserPrefixProduct326 s z := by
  classical
  have hdiff : rosserIntervalBoundary326 s w z =
      rosserFirstBoundary s w - rosserFirstBoundary s z := by
    unfold rosserIntervalBoundary326 rosserFirstBoundary
    simp_rw [Finset.sum_filter]
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro p hp
    by_cases hw : w ≤ (p : ℝ)
    · by_cases hz : z ≤ (p : ℝ)
      · simp [hw, not_lt.mpr hz, hz]
      · simp [hw, lt_of_not_ge hz, hz]
    · have hz : ¬z ≤ (p : ℝ) := by linarith
      simp [hw, hz]
  rw [hdiff, rosserFirstBoundary_eq_product_sub, rosserFirstBoundary_eq_product_sub]
  unfold rosserPrefixProduct326
  ring

/-- If the internal lower cutoff exceeds the upper one, the stopping
boundary is zero. Derived empty interval case of Nathanson equation 9.9. -/
theorem rosserIntervalBoundary_eq_zero326 (s : BoundingSieve) (w z : ℝ) (hzw : z ≤ w) :
    rosserIntervalBoundary326 s w z = 0 := by
  classical
  unfold rosserIntervalBoundary326
  apply Finset.sum_eq_zero
  intro p hp
  obtain ⟨_, hpw, hpz⟩ := Finset.mem_filter.mp hp
  exfalso
  linarith

/-- The moving boundary normalized by the upper prefix product is the
inverse interval product minus one. Nathanson pp. 241 to 242 equation 9.9,
combined with the finite product factorization defining V. -/
theorem rosserIntervalBoundary_eq_relative326 (s : BoundingSieve) (w z : ℝ)
    (hwz : w ≤ z) :
    rosserIntervalBoundary326 s w z = rosserPrefixProduct326 s z *
      ((∏ p ∈ s.prodPrimes.primeFactors.filter
        (fun p : ℕ => w ≤ (p : ℝ) ∧ (p : ℝ) < z), (1 - s.nu p)⁻¹) - 1) := by
  classical
  let P := s.prodPrimes.primeFactors
  let Q := P.filter (fun p : ℕ => w ≤ (p : ℝ) ∧ (p : ℝ) < z)
  have hlo : (P.filter (fun p : ℕ => (p : ℝ) < z)).filter
      (fun p : ℕ => (p : ℝ) < w) = P.filter (fun p : ℕ => (p : ℝ) < w) := by
    ext p
    simp only [Finset.mem_filter]
    constructor
    · exact fun h => ⟨h.1.1, h.2⟩
    · exact fun h => ⟨⟨h.1, h.2.trans_le hwz⟩, h.2⟩
  have hhi : (P.filter (fun p : ℕ => (p : ℝ) < z)).filter
      (fun p : ℕ => ¬(p : ℝ) < w) = Q := by
    ext p
    simp only [Q, Finset.mem_filter, not_lt]
    tauto
  have hsplit := Finset.prod_filter_mul_prod_filter_not
    (P.filter (fun p : ℕ => (p : ℝ) < z)) (fun p : ℕ => (p : ℝ) < w)
    (fun p => 1 - s.nu p)
  rw [hlo, hhi] at hsplit
  have hQ : (∏ p ∈ Q, (1 - s.nu p)) ≠ 0 :=
    (Finset.prod_pos fun p hp => sub_pos.mpr
      (s.nu_lt_one_of_prime p (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1)
        (Nat.dvd_of_mem_primeFactors (Finset.mem_filter.mp hp).1))).ne'
  rw [rosserIntervalBoundary_eq_sub326 s w z hwz]
  unfold rosserPrefixProduct326
  change _ = _ * ((∏ p ∈ Q, (1 - s.nu p)⁻¹) - 1)
  rw [Finset.prod_inv_distrib, ← hsplit]
  field_simp [hQ]
  dsimp [P]
  ring

/-- The density condition bounds a boundary within any moving prime
prefix. It does not require every prime of P below the upper cutoff.
Derived local input for Nathanson p. 245 equation 9.14 and BJS p. 11. -/
theorem rosserIntervalBoundary_le_density326 (s : BoundingSieve) (K w z : ℝ)
    (hden : LinearDensity s K) (hw : 2 ≤ w) (hwz : w < z) :
    rosserIntervalBoundary326 s w z ≤ rosserPrefixProduct326 s z *
      (log z / log w * (1 + K / log w) - 1) := by
  rw [rosserIntervalBoundary_eq_relative326 s w z hwz.le]
  apply mul_le_mul_of_nonneg_left (sub_le_sub_right (hden w z hw hwz) 1)
  exact Finset.prod_nonneg fun p hp =>
    (sub_pos.mpr (s.nu_lt_one_of_prime p
      (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1)
      (Nat.dvd_of_mem_primeFactors (Finset.mem_filter.mp hp).1))).le

/-- The paper stopping term T at index k plus one. The first term uses
its cube stopping boundary. Later odd terms require the first prime cube
strictly below D. Nathanson p. 242 and pp. 244 to 245 Lemma 9.4. -/
noncomputable def stopping535 (s : BoundingSieve) : ℕ → ℝ → ℝ → ℝ
  | 0, D, z =>
      ∑ p ∈ s.prodPrimes.primeFactors.filter (fun p : ℕ => (p : ℝ) < z),
        if D ≤ (p : ℝ) ^ 3 then
          s.nu p * ∏ q ∈ s.prodPrimes.primeFactors.filter (fun q => q < p), (1 - s.nu q)
        else 0
  | k + 1, D, z =>
      ∑ p ∈ s.prodPrimes.primeFactors.filter (fun p : ℕ => (p : ℝ) < z),
        if (k + 2) % 2 = 1 ∧ D ≤ (p : ℝ) ^ 3 then 0
        else s.nu p * stopping535 s k (D / p) p

/-- Every recursively defined stopping term is nonnegative. This is the
finite positivity statement in Nathanson p. 242 Lemma 9.3. -/
theorem stopping535_nonneg (s : BoundingSieve) (k : ℕ) (D z : ℝ) :
    0 ≤ stopping535 s k D z := by
  induction k generalizing D z with
  | zero =>
    unfold stopping535
    apply Finset.sum_nonneg
    intro p hp
    split_ifs
    · apply mul_nonneg
      · exact (s.nu_pos_of_prime p
          (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1)
          (Nat.dvd_of_mem_primeFactors (Finset.mem_filter.mp hp).1)).le
      · exact Finset.prod_nonneg fun q hq => (sub_pos.mpr
          (s.nu_lt_one_of_prime q
            (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1)
            (Nat.dvd_of_mem_primeFactors (Finset.mem_filter.mp hq).1))).le
    · exact le_rfl
  | succ k ih =>
    unfold stopping535
    apply Finset.sum_nonneg
    intro p hp
    split_ifs
    · exact le_rfl
    · exact mul_nonneg (s.nu_pos_of_prime p
        (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1)
        (Nat.dvd_of_mem_primeFactors (Finset.mem_filter.mp hp).1)).le (ih _ _)

/-- A prime prefix below p is strictly smaller than a prefix containing p.
This is the finite termination argument for Nathanson p. 242 equation 9.10. -/
theorem stopping535_prefix_card_lt (s : BoundingSieve) (z : ℝ) {p : ℕ}
    (hp : p ∈ s.prodPrimes.primeFactors) (hpz : (p : ℝ) < z) :
    (s.prodPrimes.primeFactors.filter (fun q : ℕ => (q : ℝ) < p)).card <
      (s.prodPrimes.primeFactors.filter (fun q : ℕ => (q : ℝ) < z)).card := by
  apply Finset.card_lt_card
  refine Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩
  · intro q hq
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hq).1,
      (Finset.mem_filter.mp hq).2.trans hpz⟩
  · intro heq
    have hmem : p ∈ s.prodPrimes.primeFactors.filter (fun q : ℕ => (q : ℝ) < z) :=
      Finset.mem_filter.mpr ⟨hp, hpz⟩
    rw [← heq] at hmem
    exact (lt_irrefl (p : ℝ)) (Finset.mem_filter.mp hmem).2

/-- A stopping chain longer than its available prime prefix has zero mass.
This makes the odd series in Nathanson p. 242 equation 9.10 finite for
an actual finite sieve. No analytic estimate or density condition is used. -/
theorem stopping535_eq_zero_of_card (s : BoundingSieve) (k : ℕ) (D z : ℝ)
    (hcard : (s.prodPrimes.primeFactors.filter (fun p : ℕ => (p : ℝ) < z)).card ≤ k) :
    stopping535 s k D z = 0 := by
  induction k generalizing D z with
  | zero =>
    have he : s.prodPrimes.primeFactors.filter (fun p : ℕ => (p : ℝ) < z) = ∅ :=
      Finset.card_eq_zero.mp (by omega)
    simp [stopping535, he]
  | succ k ih =>
    unfold stopping535
    apply Finset.sum_eq_zero
    intro p hp
    have hc := stopping535_prefix_card_lt s z
      (Finset.mem_filter.mp hp).1 (Finset.mem_filter.mp hp).2
    have he := ih (D / p) p (by omega)
    split_ifs <;> simp [he]

/-- The stopping term vanishes at and above its power support boundary.
Nathanson p. 244 equation 9.12 and the conclusion of Lemma 9.3. -/
theorem stopping535_eq_zero_of_level (s : BoundingSieve) (k : ℕ) (D z : ℝ)
    (hz : 2 ≤ z) (hD : z ^ (k + 3) ≤ D) : stopping535 s k D z = 0 := by
  induction k generalizing D z with
  | zero =>
    unfold stopping535
    apply Finset.sum_eq_zero
    intro p hp
    have hpz := (Finset.mem_filter.mp hp).2
    have hc : (p : ℝ) ^ 3 < z ^ 3 :=
      pow_lt_pow_left₀ hpz (Nat.cast_nonneg p) (by norm_num)
    have hn : ¬D ≤ (p : ℝ) ^ 3 := by norm_num at hD; linarith
    simp [hn]
  | succ k ih =>
    unfold stopping535
    apply Finset.sum_eq_zero
    intro p hp
    have hpP := (Finset.mem_filter.mp hp).1
    have hpz := (Finset.mem_filter.mp hp).2
    have hp2 : (2 : ℝ) ≤ p := by
      exact_mod_cast (Nat.prime_of_mem_primeFactors hpP).two_le
    have hp0 : 0 < (p : ℝ) := by linarith
    have hc : (p : ℝ) ^ (k + 4) ≤ D :=
      (pow_le_pow_left₀ hp0.le hpz.le _).trans (by simpa [Nat.add_assoc] using hD)
    have hd : (p : ℝ) ^ (k + 3) ≤ D / p := by
      apply (le_div_iff₀ hp0).mpr
      simpa [show k + 4 = (k + 3) + 1 by omega, pow_succ] using hc
    have he := ih (D / p) p hp2 hd
    split_ifs <;> simp [he]

/-- For an odd paper index at least three the first prime cube is below D.
Nathanson p. 245 equation 9.15, with both cutoff regimes retained. -/
theorem stopping535_succ_odd (s : BoundingSieve) (k : ℕ) (D z : ℝ)
    (hk : (k + 2) % 2 = 1) :
    stopping535 s (k + 1) D z =
      ∑ p ∈ s.prodPrimes.primeFactors.filter
        (fun p : ℕ => (p : ℝ) < z ∧ (p : ℝ) ^ 3 < D),
        s.nu p * stopping535 s k (D / p) p := by
  simp only [stopping535, hk, true_and, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro p hp
  by_cases hpz : (p : ℝ) < z <;> by_cases hpD : D ≤ (p : ℝ) ^ 3 <;>
    simp [hpz, hpD, lt_of_not_ge, not_lt_of_ge]

/-- Above the cube boundary each higher odd stopping term is independent
of the outer cutoff. This is the exact first equality used on Nathanson
p. 256. It concerns the unnormalized term, so no factor V is discarded. -/
theorem stopping535_odd_cutoff_stable (s : BoundingSieve) (k : ℕ) (D w z : ℝ)
    (hk : (k + 2) % 2 = 1) (hw : 0 ≤ w) (hz : 0 ≤ z)
    (hDw : D ≤ w ^ 3) (hDz : D ≤ z ^ 3) :
    stopping535 s (k + 1) D w = stopping535 s (k + 1) D z := by
  rw [stopping535_succ_odd s k D w hk, stopping535_succ_odd s k D z hk]
  congr 1
  ext p
  simp only [Finset.mem_filter]
  have hw' : (p : ℝ) ^ 3 < D → (p : ℝ) < w := by
    intro hp
    by_contra hn
    have hc := pow_le_pow_left₀ hw (le_of_not_gt hn) 3
    linarith
  have hz' : (p : ℝ) ^ 3 < D → (p : ℝ) < z := by
    intro hp
    by_contra hn
    have hc := pow_le_pow_left₀ hz (le_of_not_gt hn) 3
    linarith
  tauto

/-- A higher odd term can be evaluated exactly at the moving cube cutoff
throughout the range one through three. Nathanson p. 256 equation 9.15. -/
theorem stopping535_odd_eq_cube_cutoff (s : BoundingSieve) (k : ℕ) (D z : ℝ)
    (hk : (k + 2) % 2 = 1) (hD : 0 < D) (hz : 0 ≤ z) (hDz : D ≤ z ^ 3) :
    stopping535 s (k + 1) D z =
      stopping535 s (k + 1) D (exp (log D / 3)) := by
  exact stopping535_odd_cutoff_stable s k D z (exp (log D / 3)) hk hz
    (exp_pos _).le hDz (rosser_first_threshold_cube D hD).symm.le

/-- The finite higher odd stopping sum removes the first term from the
odd series of Nathanson p. 242 equation 9.10. Cardinal termination makes
the displayed upper bound on k exact for every finite sieve. -/
noncomputable def higherOdd535 (s : BoundingSieve) (D z : ℝ) : ℝ :=
  ∑ k ∈ Finset.range s.prodPrimes.primeFactors.card,
    if k % 2 = 0 ∧ 2 ≤ k then stopping535 s k D z else 0

/-- Every higher odd term stabilizes at the cube cutoff on the first
explicit F range, so their finite sum does too. Nathanson p. 256. -/
theorem higherOdd535_eq_cube_cutoff (s : BoundingSieve) (D z : ℝ)
    (hD : 0 < D) (hz : 0 ≤ z) (hDz : D ≤ z ^ 3) :
    higherOdd535 s D z = higherOdd535 s D (exp (log D / 3)) := by
  unfold higherOdd535
  apply Finset.sum_congr rfl
  intro k hk
  split_ifs with he
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    exact stopping535_odd_eq_cube_cutoff s j D z (by omega) hD hz hDz
  · rfl

/-- Multiplication by a new largest prime prepends that prime to the
ordered list. This is the finite reindexing in Nathanson p. 245, the
proof of the stopping recurrence. -/
theorem decPrimes_mul_largest535 {d p : ℕ} (hd : d ≠ 0) (hp : p.Prime)
    (hmax : ∀ q ∈ d.primeFactors, q < p) :
    decPrimes (p * d) = p :: decPrimes d := by
  have hnot : p ∉ d.primeFactors := fun hm => (lt_irrefl p) (hmax p hm)
  unfold decPrimes
  rw [Nat.primeFactors_mul hp.ne_zero hd, hp.primeFactors, Finset.singleton_union]
  exact Finset.sort_insert (· ≥ ·) (fun q hq => (hmax q hq).le) hnot

/-- Removing the largest prime toggles the Rosser parity and divides the
level by that prime. Only the upper weight has an initial cube test.
Nathanson pp. 243 to 245, the finite first prime decomposition used to
obtain equations 9.14 and 9.15. -/
theorem rosserWeight_mul_largest535 (D : ℝ) (b : Bool) {d p : ℕ}
    (hd : Squarefree d) (hp : p.Prime) (hmax : ∀ q ∈ d.primeFactors, q < p) :
    rosserWeight D b (p * d) =
      if b = true ∧ D ≤ (p : ℝ) ^ 3 then 0
      else -rosserWeight (D / p) (!b) d := by
  have hp0 : 0 < (p : ℝ) := by exact_mod_cast hp.pos
  have hnot : ¬p ∣ d := by
    intro hpd
    exact (lt_irrefl p) (hmax p (Nat.mem_primeFactors.mpr ⟨hp, hpd, hd.ne_zero⟩))
  have hcop : p.Coprime d := hp.coprime_iff_not_dvd.mpr hnot
  have hpd : Squarefree (p * d) := Nat.squarefree_mul_iff.mpr ⟨hcop, hp.squarefree, hd⟩
  have hmu : (ArithmeticFunction.moebius (p * d) : ℝ) =
      -(ArithmeticFunction.moebius d : ℝ) := by
    rw [ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop,
      ArithmeticFunction.moebius_apply_prime hp]
    push_cast
    ring
  let A : ℝ → Bool → List ℕ → Prop := fun L upper l =>
    ∀ m < l.length, (upper = true ↔ m % 2 = 0) →
      ((l.take m).prod : ℝ) * (l.getD m 0 : ℝ) ^ 3 < L
  have hiff : A D b (p :: decPrimes d) ↔
      (b = true → (p : ℝ) ^ 3 < D) ∧ A (D / p) (!b) (decPrimes d) := by
    constructor
    · intro h
      refine ⟨?_, ?_⟩
      · intro hb
        have hh := h 0 (by simp) (by simpa using hb)
        simpa using hh
      · intro m hm hb
        have hpar : b = true ↔ (m + 1) % 2 = 0 := by
          cases b <;> simp_all <;> omega
        have hh := h (m + 1) (by simpa using Nat.succ_lt_succ hm) hpar
        apply (lt_div_iff₀ hp0).mpr
        simpa [List.take_succ_cons, List.prod_cons, Nat.cast_mul,
          mul_comm, mul_left_comm, mul_assoc] using hh
    · rintro ⟨hzero, htail⟩ m hm hb
      cases m with
      | zero =>
        have hh := hzero (by simpa using hb)
        simpa using hh
      | succ m =>
        have hml : m < (decPrimes d).length := by simpa using hm
        have hpar : (!b) = true ↔ m % 2 = 0 := by
          cases b <;> simp_all <;> omega
        have hh := (lt_div_iff₀ hp0).mp (htail m hml hpar)
        simpa [List.take_succ_cons, List.prod_cons, Nat.cast_mul,
          mul_comm, mul_left_comm, mul_assoc] using hh
  change (if Squarefree (p * d) ∧ A D b (decPrimes (p * d)) then
      (ArithmeticFunction.moebius (p * d) : ℝ) else 0) =
    if _ then 0 else -(if Squarefree d ∧ A (D / p) (!b) (decPrimes d) then
      (ArithmeticFunction.moebius d : ℝ) else 0)
  rw [decPrimes_mul_largest535 hd.ne_zero hp hmax]
  simp only [hpd, hd, true_and, hiff, hmu]
  by_cases ht : A (D / p) (!b) (decPrimes d) <;>
    cases b <;> by_cases hc : (p : ℝ) ^ 3 < D <;> simp_all

/-- The original Rosser main sum restricted to a finite subset of the
sifting primes, expressed through its subsets. Nathanson p. 243 expansion
of G before the first failure partition. -/
noncomputable def subsetMain535 (s : BoundingSieve) (Q : Finset ℕ) (D : ℝ)
    (b : Bool) : ℝ :=
  ∑ T ∈ Q.powerset, rosserWeight D b (∏ p ∈ T, p) * ∏ p ∈ T, s.nu p

/-- The subset expression over the full prime set equals the original
Rosser divisor main sum. This reuses the existing squarefree divisor
bridge rather than introducing a replacement weight. Nathanson p. 243. -/
theorem subsetMain535_eq_mainSum (s : BoundingSieve) (D : ℝ) (b : Bool) :
    subsetMain535 s s.prodPrimes.primeFactors D b = s.mainSum (rosserWeight D b) := by
  have hh := mainSum_primeFactors_eq_block_main s
    (fun T => rosserWeight D b (∏ p ∈ T, p))
  change _ = subsetMain535 s s.prodPrimes.primeFactors D b at hh
  rw [← hh]
  apply Finset.sum_congr rfl
  intro d hd
  dsimp only
  rw [Nat.prod_primeFactors_of_squarefree
    (s.prodPrimes_squarefree.squarefree_of_dvd (Nat.mem_divisors.mp hd).1)]

/-- Peeling the largest prime from the actual subset main sum toggles
parity at level D over p. This is the finite first prime identity behind
Nathanson pp. 243 to 245 equations 9.14 and 9.15. -/
theorem subsetMain535_insert_largest (s : BoundingSieve) (Q : Finset ℕ)
    (D : ℝ) (b : Bool) {p : ℕ} (hp : p.Prime)
    (hQ : Q ⊆ s.prodPrimes.primeFactors) (hmax : ∀ q ∈ Q, q < p) :
    subsetMain535 s (insert p Q) D b = subsetMain535 s Q D b +
      if b = true ∧ D ≤ (p : ℝ) ^ 3 then 0
      else -s.nu p * subsetMain535 s Q (D / p) (!b) := by
  have hpQ : p ∉ Q := fun h => (lt_irrefl p) (hmax p h)
  unfold subsetMain535
  rw [Finset.sum_powerset_insert hpQ]
  congr 1
  calc
    _ = ∑ T ∈ Q.powerset, if b = true ∧ D ≤ (p : ℝ) ^ 3 then 0
        else -s.nu p * (rosserWeight (D / p) (!b) (∏ q ∈ T, q) *
          ∏ q ∈ T, s.nu q) := by
      apply Finset.sum_congr rfl
      intro T hT
      have hTQ : T ⊆ Q := Finset.mem_powerset.mp hT
      have hpT : p ∉ T := fun h => hpQ (hTQ h)
      have hTP : ∀ q ∈ T, q.Prime := fun q hq =>
        Nat.prime_of_mem_primeFactors (hQ (hTQ hq))
      have hdiv : (∏ q ∈ T, q) ∣ s.prodPrimes := by
        calc
          _ ∣ ∏ q ∈ s.prodPrimes.primeFactors, q :=
            Finset.prod_dvd_prod_of_subset T s.prodPrimes.primeFactors _ (hTQ.trans hQ)
          _ = s.prodPrimes := Nat.prod_primeFactors_of_squarefree s.prodPrimes_squarefree
      have hsq := s.prodPrimes_squarefree.squarefree_of_dvd hdiv
      have hmaxT : ∀ q ∈ (∏ r ∈ T, r).primeFactors, q < p := by
        rw [Nat.primeFactors_prod hTP]
        exact fun q hq => hmax q (hTQ hq)
      rw [Finset.prod_insert hpT, Finset.prod_insert hpT,
        rosserWeight_mul_largest535 D b hsq hp hmaxT]
      split_ifs <;> ring
    _ = _ := by
      split_ifs <;> simp [Finset.mul_sum]

/-- Partition the finite subset main sum by its first prime. Every
child is the original Rosser weight with toggled parity. Nathanson
p. 243 finite expansion and p. 245 first prime reindexing. -/
theorem subsetMain535_first_prime (s : BoundingSieve) (Q : Finset ℕ)
    (hQ : Q ⊆ s.prodPrimes.primeFactors) (D : ℝ) (b : Bool) :
    subsetMain535 s Q D b = 1 -
      ∑ p ∈ Q, if b = true ∧ D ≤ (p : ℝ) ^ 3 then 0
        else s.nu p * subsetMain535 s (Q.filter (fun q => q < p)) (D / p) (!b) := by
  induction Q using Finset.induction_on_max with
  | empty => simp [subsetMain535, rosserWeight, decPrimes]
  | insert p Q hmax ih =>
    have hpQ : p ∉ Q := fun h => (lt_irrefl p) (hmax p h)
    have hQ' : Q ⊆ s.prodPrimes.primeFactors := (Finset.subset_insert p Q).trans hQ
    have hp : p.Prime := Nat.prime_of_mem_primeFactors (hQ (Finset.mem_insert_self p Q))
    have hprefix : (insert p Q).filter (fun q => q < p) = Q := by
      simp only [Finset.filter_insert, lt_self_iff_false, ↓reduceIte]
      exact Finset.filter_eq_self.mpr hmax
    have hprefix' : ∀ q ∈ Q,
        (insert p Q).filter (fun r => r < q) = Q.filter (fun r => r < q) := by
      intro q hq
      simp [Finset.filter_insert, not_lt.mpr (hmax q hq).le]
    have hsum : (∑ q ∈ Q, if b = true ∧ D ≤ (q : ℝ) ^ 3 then 0
        else s.nu q * subsetMain535 s ((insert p Q).filter (fun r => r < q))
          (D / q) (!b)) =
        ∑ q ∈ Q, if b = true ∧ D ≤ (q : ℝ) ^ 3 then 0
        else s.nu q * subsetMain535 s (Q.filter (fun r => r < q)) (D / q) (!b) := by
      apply Finset.sum_congr rfl
      intro q hq
      rw [hprefix' q hq]
    rw [subsetMain535_insert_largest s Q D b hp hQ' hmax,
      Finset.sum_insert hpQ, hprefix, hsum, ih hQ']
    split_ifs <;> ring

/-- The complete parity selected stopping sum. For upper weights it
contains all odd paper indices. For lower weights it contains all even
paper indices. Nathanson p. 242 equations 9.10 and 9.11. -/
noncomputable def allStopping535 (s : BoundingSieve) (b : Bool) (D z : ℝ) : ℝ :=
  ∑ k ∈ Finset.range s.prodPrimes.primeFactors.card,
    if b = true ↔ k % 2 = 0 then stopping535 s k D z else 0

/-- Shifting the stopping index toggles parity. The last term is exactly
zero by cardinal termination, so the finite range incurs no tail error.
Derived finite summation step for Nathanson p. 244 equations 9.10 and 9.11. -/
theorem allStopping535_shift (s : BoundingSieve) (b : Bool) (D z : ℝ) :
    allStopping535 s b D z =
      (if b then stopping535 s 0 D z else 0) +
      ∑ k ∈ Finset.range s.prodPrimes.primeFactors.card,
        if (!b) = true ↔ k % 2 = 0 then stopping535 s (k + 1) D z else 0 := by
  let f : ℕ → ℝ := fun k =>
    if b = true ↔ k % 2 = 0 then stopping535 s k D z else 0
  have hlast : f s.prodPrimes.primeFactors.card = 0 := by
    dsimp [f]
    rw [stopping535_eq_zero_of_card s _ D z
      (Finset.card_filter_le _ _)]
    split_ifs <;> rfl
  calc
    _ = ∑ k ∈ Finset.range (s.prodPrimes.primeFactors.card + 1), f k := by
      rw [Finset.sum_range_succ, hlast, add_zero]
      rfl
    _ = f 0 + ∑ k ∈ Finset.range s.prodPrimes.primeFactors.card, f (k + 1) := by
      rw [Finset.sum_range_succ', add_comm]
    _ = _ := by
      congr 1
      · cases b <;> simp [f]
      · apply Finset.sum_congr rfl
        intro k hk
        have hpar : (b = true ↔ (k + 1) % 2 = 0) ↔
            ((!b) = true ↔ k % 2 = 0) := by
          cases b <;> simp <;> omega
        simp only [f, hpar]

/-- The complete stopping sums satisfy the same first prime recurrence
as the original upper and lower main sums, with the first boundary
separated. Nathanson pp. 244 to 245 equations 9.14 and 9.15. -/
theorem allStopping535_first_prime (s : BoundingSieve) (b : Bool) (D z : ℝ) :
    allStopping535 s b D z =
      (if b then stopping535 s 0 D z else 0) +
      ∑ p ∈ s.prodPrimes.primeFactors.filter (fun p : ℕ => (p : ℝ) < z),
        if b = true ∧ D ≤ (p : ℝ) ^ 3 then 0
        else s.nu p * allStopping535 s (!b) (D / p) p := by
  rw [allStopping535_shift]
  congr 1
  simp only [stopping535, allStopping535, Finset.mul_sum]
  simp_rw [Finset.ite_sum_zero, Finset.ite_zero_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro p hp
  apply Finset.sum_congr rfl
  intro k hk
  have hr : k % 2 = 0 ∨ k % 2 = 1 := by omega
  rcases hr with h | h <;> cases b <;> simp [h]

/-- The finite prefix product V at the current cutoff. Nathanson p. 241
Lemma 9.2. It is distinct from the full product when primes remain above z. -/
noncomputable def prefixVolume535 (s : BoundingSieve) (z : ℝ) : ℝ :=
  ∏ p ∈ s.prodPrimes.primeFactors.filter (fun p : ℕ => (p : ℝ) < z), (1 - s.nu p)

/-- Expanding the prefix product by its first prime gives the exact
boundary partition. Nathanson p. 241 equation 9.9. -/
theorem prefixVolume535_first_prime (s : BoundingSieve) (z : ℝ) :
    prefixVolume535 s z = 1 -
      ∑ p ∈ s.prodPrimes.primeFactors.filter (fun p : ℕ => (p : ℝ) < z),
        s.nu p * prefixVolume535 s p := by
  unfold prefixVolume535
  rw [Finset.prod_one_sub_ordered]
  congr 1
  apply Finset.sum_congr rfl
  intro p hp
  congr 1
  congr 1
  ext q
  simp only [Finset.mem_filter, Nat.cast_lt]
  have hpz := (Finset.mem_filter.mp hp).2
  have hqp : q < p → (q : ℝ) < z := fun hh => (Nat.cast_lt.mpr hh).trans hpz
  tauto

/-- The exact finite first failure expansion for the original Rosser
weights, in both parities and in every moving prime prefix. Nathanson
pp. 242 to 244 equations 9.10 and 9.11. This is a combinatorial identity,
with no continuous sieve estimate or density hypothesis. -/
theorem subsetMain535_eq_stopping (s : BoundingSieve) (D z : ℝ) (b : Bool) :
    subsetMain535 s
      (s.prodPrimes.primeFactors.filter (fun p : ℕ => (p : ℝ) < z)) D b =
      prefixVolume535 s z +
        if b then allStopping535 s b D z else -allStopping535 s b D z := by
  have haux : ∀ n : ℕ, ∀ z : ℝ,
      (s.prodPrimes.primeFactors.filter (fun p : ℕ => (p : ℝ) < z)).card ≤ n →
      ∀ D : ℝ, ∀ b : Bool,
        subsetMain535 s
          (s.prodPrimes.primeFactors.filter (fun p : ℕ => (p : ℝ) < z)) D b =
          prefixVolume535 s z +
            if b then allStopping535 s b D z else -allStopping535 s b D z := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro z hz D b
      let S := s.prodPrimes.primeFactors.filter (fun p : ℕ => (p : ℝ) < z)
      have hprefix : ∀ p ∈ S, S.filter (fun q => q < p) =
          s.prodPrimes.primeFactors.filter (fun q : ℕ => (q : ℝ) < p) := by
        intro p hp
        ext q
        simp only [S, Finset.mem_filter, Nat.cast_lt]
        have hpz := (Finset.mem_filter.mp hp).2
        have hqp : q < p → (q : ℝ) < z := fun hh => (Nat.cast_lt.mpr hh).trans hpz
        tauto
      have hchild : ∀ p ∈ S, ∀ b : Bool,
          subsetMain535 s (S.filter (fun q => q < p)) (D / p) b =
            prefixVolume535 s p +
              if b then allStopping535 s b (D / p) p else -allStopping535 s b (D / p) p := by
        intro p hp b
        rw [hprefix p hp]
        exact ih _ ((stopping535_prefix_card_lt s z
          (Finset.mem_filter.mp hp).1 (Finset.mem_filter.mp hp).2).trans_le hz)
          p le_rfl (D / p) b
      have hrec := subsetMain535_first_prime s S (Finset.filter_subset _ _) D b
      have hV := prefixVolume535_first_prime s z
      have hT := allStopping535_first_prime s b D z
      cases b with
      | false =>
        simp only [Bool.false_eq_true, false_and, ↓reduceIte, Bool.not_false,
          zero_add] at hrec hT ⊢
        have hsum : (∑ p ∈ S, s.nu p * subsetMain535 s
            (S.filter (fun q => q < p)) (D / p) true) =
            (∑ p ∈ S, s.nu p * prefixVolume535 s p) +
              ∑ p ∈ S, s.nu p * allStopping535 s true (D / p) p := by
          rw [← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl
          intro p hp
          rw [hchild p hp true]
          simp only [↓reduceIte]
          ring
        rw [hrec, hsum, hV, hT]
        change 1 - (_ + _) = 1 - _ + -_
        ring
      | true =>
        simp only [true_and, ↓reduceIte, Bool.not_true] at hrec hT ⊢
        have hsum : (∑ p ∈ S, if D ≤ (p : ℝ) ^ 3 then 0
            else s.nu p * subsetMain535 s (S.filter (fun q => q < p)) (D / p) false) =
            (∑ p ∈ S, s.nu p * prefixVolume535 s p) -
              (∑ p ∈ S, if D ≤ (p : ℝ) ^ 3 then s.nu p * prefixVolume535 s p else 0) -
              ∑ p ∈ S, if D ≤ (p : ℝ) ^ 3 then 0
                else s.nu p * allStopping535 s false (D / p) p := by
          rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
          apply Finset.sum_congr rfl
          intro p hp
          rw [hchild p hp false]
          simp only [Bool.false_eq_true, ↓reduceIte]
          split_ifs <;> ring
        have hbase : stopping535 s 0 D z =
            ∑ p ∈ S, if D ≤ (p : ℝ) ^ 3 then s.nu p * prefixVolume535 s p else 0 := by
          simp only [stopping535, prefixVolume535, Nat.cast_lt]
          rfl
        rw [hbase] at hT
        rw [hrec, hsum, hV, hT]
        change 1 - (_ - _ - _) = 1 - _ + (_ + _)
        ring
  exact haux _ z le_rfl D b

/-- Removing the first term from the complete upper stopping sum leaves
exactly the higher odd sum. Nathanson p. 242 equation 9.10. -/
theorem allStopping535_upper_eq_first_add (s : BoundingSieve) (D z : ℝ) :
    allStopping535 s true D z = stopping535 s 0 D z + higherOdd535 s D z := by
  have hpoint : ∀ k : ℕ,
      (if k % 2 = 0 then stopping535 s k D z else 0) =
        (if k = 0 then stopping535 s 0 D z else 0) +
          (if k % 2 = 0 ∧ 2 ≤ k then stopping535 s k D z else 0) := by
    intro k
    by_cases hk : k = 0
    · subst k
      simp
    · by_cases he : k % 2 = 0
      · have hk2 : 2 ≤ k := by omega
        simp [hk, he, hk2]
      · simp [hk, he]
  by_cases hn : s.prodPrimes.primeFactors.card = 0
  · have hstop : stopping535 s 0 D z = 0 :=
      stopping535_eq_zero_of_card s 0 D z (by
        have hh := Finset.card_filter_le s.prodPrimes.primeFactors
          (fun p : ℕ => (p : ℝ) < z)
        omega)
    simp [allStopping535, higherOdd535, hn, hstop]
  · simp only [allStopping535, true_iff, hpoint, Finset.sum_add_distrib]
    have hsum : (∑ k ∈ Finset.range s.prodPrimes.primeFactors.card,
        if k = 0 then stopping535 s 0 D z else 0) = stopping535 s 0 D z := by
      simp [Nat.pos_of_ne_zero hn]
    rw [hsum]
    rfl

end LeanLab.AlmostPrimeSums.RosserRecursion759
