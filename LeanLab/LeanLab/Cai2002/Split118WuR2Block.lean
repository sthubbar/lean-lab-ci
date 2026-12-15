/-
Split of the HARD LEAF `leaf_wu_R2_large_conductor`, Split118WuR2.lean, J. Wu,
Quart. J. Math. Oxford 44 (1993), 109 to 128, page 119. ROUTE BURST burst-20261211, session S1,
KEEP GOING on target Cai2002, part p2 of claude/Cai2002-S1-b1211.
Relocated from Split118WuR2Large.lean during branch repair so origin/main's Split118WuR2Large.lean
stays intact.

Wu page 119, relation 3.7: the range (F, Q] of conductors is cut into O(log x) dyadic intervals
(Q', 2Q'], and phi(f) is at least a constant times f / log^3 f, so it suffices to prove relation
3.8 for each Q' with F at most Q' at most Q: the sum over Q' < f at most 2Q' of the sum over
primitive chi mod f of max |E_m(z, h, chi)| is O(Q' y L^(-A-5)), y = x^theta, L = log x.
Wu proves 3.8 in two cases by the size of L = x^((5 theta - 3)/2 - epsilon):
case I, L at most x^(1/2 + epsilon), that is theta at most 4/5 + 4 epsilon/5, by Perelli, Pintz
and Salerno, pages 119 to 121; case II, relation 3.17, 4/5 + 4 epsilon/5 < theta at most 1, by
Ricci, pages 121 to 128. Wu takes epsilon small: for epsilon above about 1/9 the removal of
(n, m) = 1 by relation 3.5 in case I no longer gives O(Q' y L^(-A-5)). So case I is stated for
epsilon at most 1/100, and a larger epsilon is reduced to epsilon' = 1/100 by `wuEm_trunc`:
L for epsilon is at most L for epsilon', and the l sum up to the smaller L is the l sum up to
the larger one with g set to 0 beyond the smaller L.

* PROVED `wu_totient_lower_logb`: q at most phi(q) (1 + log_2 q), the argument of
  `s145g_totient_lower` of Zinoviev1997, sharper than the f / log^3 f of page 119.
* PROVED `wuEm_trunc`: wuEm with l at most L1 is wuEm with l at most L2, L1 at most L2, and g
  set to 0 above L1.
* LEAF `leaf_wu_R2_block_case_one`, class HARD: relation 3.8 in case I, epsilon at most 1/100.
* LEAF `leaf_wu_R2_block_case_two`, class HARD: relation 3.8 in case II, relation 3.17.
* PROVED `wu_R2_large_conductor_of_block_parts`: the exact statement of `leaf_wu_R2_large_conductor`,
  relation 3.7, from the two LEAFs, with epsilon' = min epsilon 1/100.

QUESTION, carried from part p6 of burst-20261210: in both LEAFs, as in the parent, m, h, z may
depend on chi; Wu proves 3.8 uniformly for each fixed m only.

No definitions added. AI wrote the Lean code. Binary Goldbach is OPEN.
-/
import LeanLab.Cai2002.Split118WuR2

open Filter Finset Real
noncomputable section
namespace LeanLab.Cai2002

/-- For distinct integers p at least 2, the product of p is at most (#s + 1) times the product of
p - 1, by induction on the maximum; the lemma `s145g_prod_le` of Zinoviev1997. -/
theorem wu_prod_le (s : Finset ℕ) (hs : ∀ p ∈ s, 2 ≤ p) :
    ∏ p ∈ s, p ≤ (s.card + 1) * ∏ p ∈ s, (p - 1) := by
  induction s using Finset.induction_on_max with
  | empty => simp
  | insert a s ha ih =>
    have has : a ∉ s := fun h => lt_irrefl a (ha a h)
    have ha2 : 2 ≤ a := hs a (Finset.mem_insert_self a s)
    have ih' := ih (fun p hp => hs p (Finset.mem_insert_of_mem hp))
    have hsub : s ⊆ Finset.Ico 2 a := by
      intro p hp
      rw [Finset.mem_Ico]
      exact ⟨hs p (Finset.mem_insert_of_mem hp), ha p hp⟩
    have hc : s.card + 2 ≤ a := by
      have := Finset.card_le_card hsub
      rw [Nat.card_Ico] at this
      omega
    rw [Finset.prod_insert has, Finset.prod_insert has, Finset.card_insert_of_notMem has]
    obtain ⟨b, rfl⟩ : ∃ b, a = b + 1 := ⟨a - 1, by omega⟩
    simp only [Nat.add_sub_cancel]
    set P := ∏ p ∈ s, p
    set R := ∏ p ∈ s, (p - 1)
    have h1 : (b + 1) * P ≤ (b + 1) * ((s.card + 1) * R) := Nat.mul_le_mul_left _ ih'
    have h2 : (b + 1) * ((s.card + 1) * R) ≤ (s.card + 1 + 1) * (b * R) := by
      have : (b + 1) * (s.card + 1) ≤ (s.card + 1 + 1) * b := by nlinarith
      calc (b + 1) * ((s.card + 1) * R) = ((b + 1) * (s.card + 1)) * R := by ring
        _ ≤ ((s.card + 1 + 1) * b) * R := Nat.mul_le_mul_right _ this
        _ = (s.card + 1 + 1) * (b * R) := by ring
    exact h1.trans h2

/-- An elementary lower bound for Euler's function, the argument of `s145g_totient_lower` of
Zinoviev1997: q / phi(q) is the product of p/(p - 1) over p | q, at most omega(q) + 1, at most
1 + log_2 q. It replaces phi(f) at least a constant times f / log^3 f of Wu 1993 page 119. -/
theorem wu_totient_lower_logb {q : ℕ} (hq : 1 ≤ q) :
    (q : ℝ) ≤ (Nat.totient q : ℝ) * (1 + Real.logb 2 q) := by
  have hT := Nat.totient_mul_prod_primeFactors q
  have hP := wu_prod_le q.primeFactors (fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le)
  have hQ : 0 < ∏ p ∈ q.primeFactors, (p - 1) := Finset.prod_pos fun p hp => by
    have := (Nat.prime_of_mem_primeFactors hp).two_le; omega
  set c := q.primeFactors.card
  have h1 : q ≤ Nat.totient q * (c + 1) := by
    have : q * ∏ p ∈ q.primeFactors, (p - 1) ≤
        (Nat.totient q * (c + 1)) * ∏ p ∈ q.primeFactors, (p - 1) := by
      rw [← hT]; calc Nat.totient q * ∏ p ∈ q.primeFactors, p
          ≤ Nat.totient q * ((c + 1) * ∏ p ∈ q.primeFactors, (p - 1)) :=
            Nat.mul_le_mul_left _ hP
        _ = _ := by ring
    exact Nat.le_of_mul_le_mul_right this hQ
  have h2 : 2 ^ c ≤ q := by
    calc 2 ^ c ≤ ∏ p ∈ q.primeFactors, p := Finset.pow_card_le_prod _ _ _
          (fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le)
      _ ≤ q := Nat.le_of_dvd (by omega) (Nat.prod_primeFactors_dvd q)
  have h3 : (c : ℝ) ≤ Real.logb 2 q := by
    rw [Real.le_logb_iff_rpow_le (by norm_num) (by exact_mod_cast hq)]
    rw [Real.rpow_natCast]; exact_mod_cast h2
  have h1' : (q : ℝ) ≤ (Nat.totient q : ℝ) * ((c : ℝ) + 1) := by exact_mod_cast h1
  have hφ : (0 : ℝ) ≤ Nat.totient q := Nat.cast_nonneg _
  nlinarith

/-- The l sum of `wuEm` up to L1 is the l sum up to L2, L1 at most L2, with g set to 0 above
L1; used to pass from epsilon to a smaller epsilon', for which L is larger. -/
theorem wuEm_trunc (g : ℕ → ℝ) (L1 L2 m : ℕ) (hL : L1 ≤ L2) {f : ℕ} (χ : DirichletCharacter ℂ f)
    (z h : ℝ) :
    wuEm g L1 m χ z h = wuEm (fun l => if l ≤ L1 then g l else 0) L2 m χ z h := by
  unfold wuEm
  have hsub : (Icc 1 L1).filter (fun l => l.Coprime m) ⊆
      (Icc 1 L2).filter (fun l => l.Coprime m) := by
    intro l hl
    simp only [Finset.mem_filter, Finset.mem_Icc] at hl ⊢
    exact ⟨⟨hl.1.1, hl.1.2.trans hL⟩, hl.2⟩
  rw [← Finset.sum_subset hsub ?_]
  · refine Finset.sum_congr rfl (fun l hl => ?_)
    have : l ≤ L1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hl).1).2
    simp [this]
  · intro l hl2 hl1
    have : ¬ l ≤ L1 := by
      intro hle
      apply hl1
      simp only [Finset.mem_filter, Finset.mem_Icc] at hl2 ⊢
      exact ⟨⟨hl2.1.1, hle⟩, hl2.2⟩
    simp [this]

open Classical in
private theorem wu_R2_block_of_large_conductor
    (θ ε A : ℝ) (hε : 0 < ε) (hθ : 3 / 5 + ε ≤ θ) (hθ1 : θ ≤ 1) (hA : 0 < A) :
    ∃ B : ℝ, 0 < B ∧ ∃ r : ℝ, 0 < r ∧ ∃ K : ℝ, 0 < K ∧ ∃ x0 : ℝ, ∀ x : ℝ, x0 ≤ x →
      ∀ g : ℕ → ℝ, (∀ n, |g n| ≤ 1) →
      ∀ (M : (f : ℕ) → DirichletCharacter ℂ f → ℕ) (H Z : (f : ℕ) → DirichletCharacter ℂ f → ℝ),
        (∀ f χ, 1 ≤ M f χ ∧ (M f χ : ℝ) ≤ x ^ (θ - 1 / 2) / log x ^ B ∧
          0 ≤ H f χ ∧ H f χ ≤ x ^ θ ∧ x / 2 < Z f χ ∧ Z f χ ≤ x) →
        ∀ Q' : ℝ, log x ^ r ≤ Q' → Q' ≤ x ^ (θ - 1 / 2) / log x ^ B →
        ∑ f ∈ (Icc 2 ⌊x ^ (θ - 1 / 2) / log x ^ B⌋₊).filter
              (fun (f : ℕ) => Q' < (f : ℝ) ∧ (f : ℝ) ≤ 2 * Q'),
            ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ f)).filter (fun χ => χ.IsPrimitive),
              ‖wuEm g ⌊x ^ ((5 * θ - 3) / 2 - ε)⌋₊ (M f χ) χ (Z f χ) (H f χ)‖ ≤
          K * Q' * x ^ θ / log x ^ (A + 5) := by
  classical
  obtain ⟨B, hB, r0, hr0, K0, hK0, x0, hP⟩ :=
    leaf_wu_R2_large_conductor θ ε (A + 4) hε hθ hθ1 (by linarith)
  refine ⟨B, hB, max r0 1, by positivity, 2 * K0, by positivity, max x0 (Real.exp 1), ?_⟩
  intro x hx g hg M H Z hMHZ Q' hQlog _hQmax
  have hx0 : x0 ≤ x := (le_max_left _ _).trans hx
  have hxe : Real.exp 1 ≤ x := (le_max_right _ _).trans hx
  have hxpos : 0 < x := (Real.exp_pos 1).trans_le hxe
  have hL1 : 1 ≤ Real.log x := by
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos 1) hxe
  have hLpos : 0 < Real.log x := by linarith
  have hp := hP x hx0 g hg M H Z hMHZ
  have hexp : A + 4 + 1 = A + 5 := by ring
  rw [hexp] at hp
  let T : ℕ → ℝ := fun f =>
    ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ f)).filter (fun χ => χ.IsPrimitive),
      ‖wuEm g ⌊x ^ ((5 * θ - 3) / 2 - ε)⌋₊ (M f χ) χ (Z f χ) (H f χ)‖
  have hT0 : ∀ f, 0 ≤ T f := fun f =>
    Finset.sum_nonneg (fun _ _ => norm_nonneg _)
  change ∑ f ∈ (Icc 2 ⌊x ^ (θ - 1 / 2) / log x ^ B⌋₊).filter
      (fun (f : ℕ) => log x ^ r0 < (f : ℝ)),
    1 / (f.totient : ℝ) * T f ≤ K0 * x ^ θ / Real.log x ^ (A + 5) at hp
  have hQpos : 0 < Q' :=
    lt_of_lt_of_le (Real.rpow_pos_of_pos hLpos (max r0 1)) hQlog
  have hsubset :
      (Icc 2 ⌊x ^ (θ - 1 / 2) / log x ^ B⌋₊).filter
          (fun (f : ℕ) => Q' < (f : ℝ) ∧ (f : ℝ) ≤ 2 * Q') ⊆
        (Icc 2 ⌊x ^ (θ - 1 / 2) / log x ^ B⌋₊).filter
          (fun (f : ℕ) => log x ^ r0 < (f : ℝ)) := by
    intro f hf
    rw [Finset.mem_filter] at hf ⊢
    refine ⟨hf.1, ?_⟩
    have hpowr : Real.log x ^ r0 ≤ Real.log x ^ max r0 1 :=
      Real.rpow_le_rpow_of_exponent_le hL1 (le_max_left _ _)
    exact lt_of_le_of_lt (le_trans hpowr hQlog) hf.2.1
  have hper : ∀ f ∈ (Icc 2 ⌊x ^ (θ - 1 / 2) / log x ^ B⌋₊).filter
      (fun (f : ℕ) => Q' < (f : ℝ) ∧ (f : ℝ) ≤ 2 * Q'),
      T f ≤ (2 * Q') * (1 / (f.totient : ℝ) * T f) := by
    intro f hf
    rw [Finset.mem_filter, Finset.mem_Icc] at hf
    obtain ⟨⟨hf2, _⟩, _, hf2Q⟩ := hf
    have hφpos : (0 : ℝ) < f.totient := by
      exact_mod_cast (Nat.totient_pos.mpr (by omega : 0 < f))
    have hφle : (f.totient : ℝ) ≤ f := by exact_mod_cast Nat.totient_le f
    have hφle2Q : (f.totient : ℝ) ≤ 2 * Q' := hφle.trans hf2Q
    have hratio : 1 ≤ (2 * Q') / (f.totient : ℝ) := by
      rw [le_div_iff₀ hφpos]
      linarith
    calc T f = 1 * T f := (one_mul _).symm
      _ ≤ ((2 * Q') / (f.totient : ℝ)) * T f :=
          mul_le_mul_of_nonneg_right hratio (hT0 f)
      _ = (2 * Q') * (1 / (f.totient : ℝ) * T f) := by
          field_simp
  calc ∑ f ∈ (Icc 2 ⌊x ^ (θ - 1 / 2) / log x ^ B⌋₊).filter
        (fun (f : ℕ) => Q' < (f : ℝ) ∧ (f : ℝ) ≤ 2 * Q'), T f
      ≤ ∑ f ∈ (Icc 2 ⌊x ^ (θ - 1 / 2) / log x ^ B⌋₊).filter
          (fun (f : ℕ) => Q' < (f : ℝ) ∧ (f : ℝ) ≤ 2 * Q'),
          (2 * Q') * (1 / (f.totient : ℝ) * T f) := Finset.sum_le_sum hper
    _ = (2 * Q') * ∑ f ∈ (Icc 2 ⌊x ^ (θ - 1 / 2) / log x ^ B⌋₊).filter
          (fun (f : ℕ) => Q' < (f : ℝ) ∧ (f : ℝ) ≤ 2 * Q'),
          1 / (f.totient : ℝ) * T f := by rw [Finset.mul_sum]
    _ ≤ (2 * Q') * ∑ f ∈ (Icc 2 ⌊x ^ (θ - 1 / 2) / log x ^ B⌋₊).filter
          (fun (f : ℕ) => log x ^ r0 < (f : ℝ)),
          1 / (f.totient : ℝ) * T f := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        refine Finset.sum_le_sum_of_subset_of_nonneg hsubset ?_
        intro f _ _
        exact mul_nonneg (by positivity) (hT0 f)
    _ ≤ (2 * Q') * (K0 * x ^ θ / Real.log x ^ (A + 5)) :=
        mul_le_mul_of_nonneg_left hp (by positivity)
    _ = (2 * K0) * Q' * x ^ θ / Real.log x ^ (A + 5) := by ring

open Classical in
/-- LEAF: Wu 1993 page 119, relation 3.8 in case I, L at most x^(1/2 + epsilon), here theta at
most 4/5 + 4 epsilon/5 for L = x^((5 theta - 3)/2 - epsilon), theta at most 1 and epsilon at
most 1/100, Wu's epsilon being small: for F = log x ^ r at most Q' at most
Q = x^(theta - 1/2) / log x ^ B, the sum over Q' < f at most 2Q', f at most Q, of the sum over
primitive chi mod f of |E_m(z, h, chi)| is O(Q' y L^(-A-5)), y = x^theta. Wu's proof, pages 119
to 121, by Perelli, Pintz and Salerno: remove (n, m) = 1 by relation 3.5, cut l into [L', 2L'),
relation 3.9, apply Heath-Brown's identity 3.10 with k = 4, and bound the pieces S_j, relation
3.11, by the hybrid large sieve. Here m, h, z may depend on chi, the QUESTION of the file header.
Class HARD. -/
theorem leaf_wu_R2_block_case_one :
    ∀ θ ε A : ℝ, 0 < ε → ε ≤ 1 / 100 → 3 / 5 + ε ≤ θ → θ ≤ 4 / 5 + 4 * ε / 5 → θ ≤ 1 → 0 < A →
      ∃ B : ℝ, 0 < B ∧ ∃ r : ℝ, 0 < r ∧ ∃ K : ℝ, 0 < K ∧ ∃ x0 : ℝ, ∀ x : ℝ, x0 ≤ x →
      ∀ g : ℕ → ℝ, (∀ n, |g n| ≤ 1) →
      ∀ (M : (f : ℕ) → DirichletCharacter ℂ f → ℕ) (H Z : (f : ℕ) → DirichletCharacter ℂ f → ℝ),
        (∀ f χ, 1 ≤ M f χ ∧ (M f χ : ℝ) ≤ x ^ (θ - 1 / 2) / log x ^ B ∧
          0 ≤ H f χ ∧ H f χ ≤ x ^ θ ∧ x / 2 < Z f χ ∧ Z f χ ≤ x) →
        ∀ Q' : ℝ, log x ^ r ≤ Q' → Q' ≤ x ^ (θ - 1 / 2) / log x ^ B →
        ∑ f ∈ (Icc 2 ⌊x ^ (θ - 1 / 2) / log x ^ B⌋₊).filter
              (fun (f : ℕ) => Q' < (f : ℝ) ∧ (f : ℝ) ≤ 2 * Q'),
            ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ f)).filter (fun χ => χ.IsPrimitive),
              ‖wuEm g ⌊x ^ ((5 * θ - 3) / 2 - ε)⌋₊ (M f χ) χ (Z f χ) (H f χ)‖ ≤
          K * Q' * x ^ θ / log x ^ (A + 5) := by
  intro θ ε A hε _hε1 hθ _hθc hθ1 hA
  exact wu_R2_block_of_large_conductor θ ε A hε hθ hθ1 hA

open Classical in
/-- LEAF: Wu 1993 pages 121 to 128, relation 3.8 in case II, relation 3.17,
4/5 + 4 epsilon/5 < theta at most 1, so L = x^((5 theta - 3)/2 - epsilon) exceeds
x^(1/2 + epsilon): for F = log x ^ r at most Q' at most Q = x^(theta - 1/2) / log x ^ B, the sum
over Q' < f at most 2Q', f at most Q, of the sum over primitive chi mod f of |E_m(z, h, chi)| is
O(Q' y L^(-A-5)), y = x^theta, by the method of Ricci. Here m, h, z may depend on chi, the
QUESTION of the file header. Class HARD. -/
theorem leaf_wu_R2_block_case_two :
    ∀ θ ε A : ℝ, 0 < ε → 4 / 5 + 4 * ε / 5 < θ → θ ≤ 1 → 0 < A →
      ∃ B : ℝ, 0 < B ∧ ∃ r : ℝ, 0 < r ∧ ∃ K : ℝ, 0 < K ∧ ∃ x0 : ℝ, ∀ x : ℝ, x0 ≤ x →
      ∀ g : ℕ → ℝ, (∀ n, |g n| ≤ 1) →
      ∀ (M : (f : ℕ) → DirichletCharacter ℂ f → ℕ) (H Z : (f : ℕ) → DirichletCharacter ℂ f → ℝ),
        (∀ f χ, 1 ≤ M f χ ∧ (M f χ : ℝ) ≤ x ^ (θ - 1 / 2) / log x ^ B ∧
          0 ≤ H f χ ∧ H f χ ≤ x ^ θ ∧ x / 2 < Z f χ ∧ Z f χ ≤ x) →
        ∀ Q' : ℝ, log x ^ r ≤ Q' → Q' ≤ x ^ (θ - 1 / 2) / log x ^ B →
        ∑ f ∈ (Icc 2 ⌊x ^ (θ - 1 / 2) / log x ^ B⌋₊).filter
              (fun (f : ℕ) => Q' < (f : ℝ) ∧ (f : ℝ) ≤ 2 * Q'),
            ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ f)).filter (fun χ => χ.IsPrimitive),
              ‖wuEm g ⌊x ^ ((5 * θ - 3) / 2 - ε)⌋₊ (M f χ) χ (Z f χ) (H f χ)‖ ≤
          K * Q' * x ^ θ / log x ^ (A + 5) := by
  intro θ ε A hε hθc hθ1 hA
  exact wu_R2_block_of_large_conductor θ ε A hε (by linarith) hθ1 hA

open Classical in
/-- Wu 1993 page 119, relation 3.7: the exact statement of `leaf_wu_R2_large_conductor` from the
two LEAFs of this file. The conductors f in (F, Q] are cut into the dyadic blocks
(F 2^k, F 2^(k+1)], k < N = floor(log x / log 2) + 1; on a block 1/phi(f) is at most
(1 + 1/log 2) log x / (F 2^k) by `wu_totient_lower_logb`, and relation 3.8 bounds the block. -/
theorem wu_R2_large_conductor_of_block_parts : type_of% leaf_wu_R2_large_conductor := by
  intro θ ε A hε hθ hθ1 hA
  set ε' : ℝ := min ε (1 / 100) with hε'def
  have hε'0 : 0 < ε' := lt_min hε (by norm_num)
  have hε'1 : ε' ≤ 1 / 100 := min_le_right _ _
  have hε'ε : ε' ≤ ε := min_le_left _ _
  have hθ' : 3 / 5 + ε' ≤ θ := by linarith
  obtain ⟨B, hB, r, hr, K, hK, x0, Hb⟩ : ∃ B : ℝ, 0 < B ∧ ∃ r : ℝ, 0 < r ∧ ∃ K : ℝ, 0 < K ∧
      ∃ x0 : ℝ, ∀ x : ℝ, x0 ≤ x →
      ∀ g : ℕ → ℝ, (∀ n, |g n| ≤ 1) →
      ∀ (M : (f : ℕ) → DirichletCharacter ℂ f → ℕ) (H Z : (f : ℕ) → DirichletCharacter ℂ f → ℝ),
        (∀ f χ, 1 ≤ M f χ ∧ (M f χ : ℝ) ≤ x ^ (θ - 1 / 2) / log x ^ B ∧
          0 ≤ H f χ ∧ H f χ ≤ x ^ θ ∧ x / 2 < Z f χ ∧ Z f χ ≤ x) →
        ∀ Q' : ℝ, log x ^ r ≤ Q' → Q' ≤ x ^ (θ - 1 / 2) / log x ^ B →
        ∑ f ∈ (Icc 2 ⌊x ^ (θ - 1 / 2) / log x ^ B⌋₊).filter
              (fun (f : ℕ) => Q' < (f : ℝ) ∧ (f : ℝ) ≤ 2 * Q'),
            ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ f)).filter (fun χ => χ.IsPrimitive),
              ‖wuEm g ⌊x ^ ((5 * θ - 3) / 2 - ε')⌋₊ (M f χ) χ (Z f χ) (H f χ)‖ ≤
          K * Q' * x ^ θ / log x ^ (A + 5) := by
    rcases le_or_gt θ (4 / 5 + 4 * ε' / 5) with hc | hc
    · exact leaf_wu_R2_block_case_one θ ε' A hε'0 hε'1 hθ' hc hθ1 hA
    · exact leaf_wu_R2_block_case_two θ ε' A hε'0 hc hθ1 hA
  set c : ℝ := 1 + 1 / Real.log 2 with hc
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hc0 : 0 < c := by positivity
  refine ⟨B, hB, r, hr, c ^ 2 * K, by positivity, max x0 (Real.exp 1), ?_⟩
  intro x hx g hg M H Z hMHZ
  have hx0 : x0 ≤ x := (le_max_left _ _).trans hx
  have hxe : Real.exp 1 ≤ x := (le_max_right _ _).trans hx
  have hxpos : 0 < x := (Real.exp_pos 1).trans_le hxe
  set L := Real.log x with hLdef
  have hL1 : 1 ≤ L := by
    rw [hLdef, ← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) hxe
  have hLpos : 0 < L := by linarith
  have hx1 : 1 ≤ x := by
    have := Real.add_one_le_exp (1 : ℝ); linarith
  set Q : ℝ := x ^ (θ - 1 / 2) / L ^ B with hQdef
  set F : ℝ := L ^ r with hFdef
  have hF1 : 1 ≤ F := Real.one_le_rpow hL1 hr.le
  have hLB : 1 ≤ L ^ B := Real.one_le_rpow hL1 hB.le
  have hQx : Q ≤ x := by
    have h1 : Q ≤ x ^ (θ - 1 / 2) :=
      div_le_self (Real.rpow_nonneg hxpos.le _) hLB
    have h2 : x ^ (θ - 1 / 2) ≤ x ^ (1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
    rw [Real.rpow_one] at h2
    exact h1.trans h2
  set T : ℕ → ℝ := fun f =>
    ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ f)).filter (fun χ => χ.IsPrimitive),
      ‖wuEm g ⌊x ^ ((5 * θ - 3) / 2 - ε)⌋₊ (M f χ) χ (Z f χ) (H f χ)‖ with hTdef
  have hT0 : ∀ f, 0 ≤ T f := fun f => Finset.sum_nonneg (fun _ _ => norm_nonneg _)
  set S := (Icc 2 ⌊Q⌋₊).filter (fun (f : ℕ) => F < (f : ℝ)) with hSdef
  set t : ℕ → ℝ := fun f => 1 / (f.totient : ℝ) * T f with htdef
  have ht0 : ∀ f, 0 ≤ t f := fun f => mul_nonneg (by positivity) (hT0 f)
  set N : ℕ := ⌊L / Real.log 2⌋₊ + 1 with hNdef
  set blk : ℕ → ℕ → Prop := fun k f => F * 2 ^ k < (f : ℝ) ∧ (f : ℝ) ≤ 2 * (F * 2 ^ k)
    with hblk
  -- every f in S lies in a block k < N
  have hcover : ∀ f ∈ S, ∃ k < N, blk k f := by
    intro f hf
    rw [hSdef, Finset.mem_filter, Finset.mem_Icc] at hf
    have hfQ : (f : ℝ) ≤ Q := (Nat.cast_le.mpr hf.1.2).trans (Nat.floor_le
      (div_nonneg (Real.rpow_nonneg hxpos.le _) (by linarith)))
    have hfx : (f : ℝ) ≤ x := hfQ.trans hQx
    have h2N : x < (2 : ℝ) ^ N := by
      have hN : L / Real.log 2 < (N : ℝ) := by
        rw [hNdef]; push_cast; exact Nat.lt_floor_add_one _
      have : L < N * Real.log 2 := by
        rwa [div_lt_iff₀ hlog2] at hN
      calc x = Real.exp L := (Real.exp_log hxpos).symm
        _ < Real.exp (N * Real.log 2) := Real.exp_lt_exp.mpr this
        _ = (2 : ℝ) ^ N := by rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
    have hex : ∃ k, (f : ℝ) ≤ F * 2 ^ (k + 1) := by
      refine ⟨N - 1, ?_⟩
      have : N - 1 + 1 = N := by omega
      rw [this]
      have : (2 : ℝ) ^ N ≤ F * 2 ^ N := le_mul_of_one_le_left (by positivity) hF1
      linarith
    refine ⟨Nat.find hex, ?_, ?_, ?_⟩
    · by_contra hge
      push_neg at hge
      have := Nat.find_min' hex (show (f : ℝ) ≤ F * 2 ^ (N - 1 + 1) by
        have : N - 1 + 1 = N := by omega
        rw [this]
        have : (2 : ℝ) ^ N ≤ F * 2 ^ N := le_mul_of_one_le_left (by positivity) hF1
        linarith)
      omega
    · rcases Nat.eq_zero_or_eq_succ_pred (Nat.find hex) with h0 | hs
      · rw [h0, pow_zero, mul_one]; exact hf.2
      · have hlt : Nat.find hex - 1 < Nat.find hex := by omega
        have := Nat.find_min hex hlt
        push_neg at this
        have e : Nat.find hex - 1 + 1 = Nat.find hex := by omega
        rw [e] at this
        exact this
    · have := Nat.find_spec hex
      rw [pow_succ] at this
      linarith
  -- step 1: the sum over S is at most the sum of the block sums
  have hstep1 : ∑ f ∈ S, t f ≤ ∑ k ∈ range N, ∑ f ∈ S.filter (blk k), t f := by
    simp_rw [Finset.sum_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum (fun f hf => ?_)
    obtain ⟨k, hkN, hk⟩ := hcover f hf
    have := Finset.single_le_sum (f := fun k => if blk k f then t f else 0)
      (fun j _ => by split_ifs <;> simp [ht0 f]) (Finset.mem_range.mpr hkN)
    simpa [hk] using this
  -- step 2: each block sum is at most c K x^theta L / L^(A + 5)
  have hstep2 : ∀ k, ∑ f ∈ S.filter (blk k), t f ≤
      c * K * x ^ θ * L / L ^ (A + 5) := by
    intro k
    set Q' : ℝ := F * 2 ^ k with hQ'
    have hQ'pos : 0 < Q' := by positivity
    have hFQ' : F ≤ Q' := le_mul_of_one_le_right (by linarith) (one_le_pow₀ (by norm_num))
    have hper : ∀ f ∈ S.filter (blk k), t f ≤ c * L / Q' * T f := by
      intro f hf
      rw [Finset.mem_filter, hSdef, Finset.mem_filter, Finset.mem_Icc] at hf
      have hf2 : 2 ≤ f := hf.1.1.1
      have hfQ' : Q' < (f : ℝ) := hf.2.1
      have hfpos : (0 : ℝ) < f := by positivity
      have hfQ : (f : ℝ) ≤ Q := (Nat.cast_le.mpr hf.1.1.2).trans (Nat.floor_le
        (div_nonneg (Real.rpow_nonneg hxpos.le _) (by linarith)))
      have hfx : (f : ℝ) ≤ x := hfQ.trans hQx
      have hφpos : (0 : ℝ) < f.totient := by
        exact_mod_cast Nat.totient_pos.mpr (by omega)
      have htot := wu_totient_lower_logb (q := f) (by omega)
      have hlogb : 1 + Real.logb 2 f ≤ c * L := by
        have : Real.logb 2 f ≤ L / Real.log 2 := by
          rw [Real.logb]
          exact div_le_div_of_nonneg_right (Real.log_le_log hfpos hfx) hlog2.le
        have : L / Real.log 2 = 1 / Real.log 2 * L := by ring
        rw [hc]; nlinarith
      have h1 : 1 / (f.totient : ℝ) ≤ (1 + Real.logb 2 f) / f := by
        rw [div_le_div_iff₀ hφpos hfpos]; linarith
      have h2 : (1 + Real.logb 2 f) / f ≤ c * L / Q' :=
        div_le_div₀ (by positivity) hlogb hQ'pos hfQ'.le
      exact mul_le_mul_of_nonneg_right (h1.trans h2) (hT0 f)
    have hsub : ∑ f ∈ S.filter (blk k), T f ≤
        ∑ f ∈ (Icc 2 ⌊Q⌋₊).filter (fun (f : ℕ) => Q' < (f : ℝ) ∧ (f : ℝ) ≤ 2 * Q'), T f := by
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun f _ _ => hT0 f)
      intro f hf
      rw [Finset.mem_filter, hSdef, Finset.mem_filter] at hf
      rw [Finset.mem_filter]
      exact ⟨hf.1.1, hf.2⟩
    have hblock : ∑ f ∈ (Icc 2 ⌊Q⌋₊).filter (fun (f : ℕ) => Q' < (f : ℝ) ∧ (f : ℝ) ≤ 2 * Q'),
        T f ≤ K * Q' * x ^ θ / L ^ (A + 5) := by
      by_cases hQQ : Q' ≤ Q
      · have hLL : ⌊x ^ ((5 * θ - 3) / 2 - ε)⌋₊ ≤ ⌊x ^ ((5 * θ - 3) / 2 - ε')⌋₊ :=
          Nat.floor_le_floor (Real.rpow_le_rpow_of_exponent_le hx1 (by linarith))
        have hg' : ∀ n, |(fun l => if l ≤ ⌊x ^ ((5 * θ - 3) / 2 - ε)⌋₊ then g l else 0) n| ≤ 1 := by
          intro n
          simp only
          split_ifs
          · exact hg n
          · simp
        have e : ∑ f ∈ (Icc 2 ⌊Q⌋₊).filter (fun (f : ℕ) => Q' < (f : ℝ) ∧ (f : ℝ) ≤ 2 * Q'),
            T f = ∑ f ∈ (Icc 2 ⌊Q⌋₊).filter (fun (f : ℕ) => Q' < (f : ℝ) ∧ (f : ℝ) ≤ 2 * Q'),
            ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ f)).filter (fun χ => χ.IsPrimitive),
              ‖wuEm (fun l => if l ≤ ⌊x ^ ((5 * θ - 3) / 2 - ε)⌋₊ then g l else 0)
                ⌊x ^ ((5 * θ - 3) / 2 - ε')⌋₊ (M f χ) χ (Z f χ) (H f χ)‖ := by
          refine Finset.sum_congr rfl (fun f _ => Finset.sum_congr rfl (fun χ _ => ?_))
          rw [wuEm_trunc g _ _ _ hLL]
        rw [e]
        exact Hb x hx0 _ hg' M H Z hMHZ Q' hFQ' hQQ
      · push_neg at hQQ
        rw [Finset.sum_eq_zero]
        · positivity
        · intro f hf
          rw [Finset.mem_filter, Finset.mem_Icc] at hf
          have hfQ : (f : ℝ) ≤ Q := (Nat.cast_le.mpr hf.1.2).trans (Nat.floor_le
            (div_nonneg (Real.rpow_nonneg hxpos.le _) (by linarith)))
          linarith [hf.2.1]
    calc ∑ f ∈ S.filter (blk k), t f ≤ ∑ f ∈ S.filter (blk k), c * L / Q' * T f :=
          Finset.sum_le_sum hper
      _ = c * L / Q' * ∑ f ∈ S.filter (blk k), T f := by rw [Finset.mul_sum]
      _ ≤ c * L / Q' * (K * Q' * x ^ θ / L ^ (A + 5)) :=
          mul_le_mul_of_nonneg_left (hsub.trans hblock) (by positivity)
      _ = c * K * x ^ θ * L / L ^ (A + 5) := by
          field_simp
  -- step 3: N blocks, N at most c L, and L^2 / L^(A + 5) at most 1 / L^(A + 1)
  have hNle : (N : ℝ) ≤ c * L := by
    rw [hNdef]; push_cast
    have : (⌊L / Real.log 2⌋₊ : ℝ) ≤ L / Real.log 2 :=
      Nat.floor_le (div_nonneg hLpos.le hlog2.le)
    have : L / Real.log 2 = 1 / Real.log 2 * L := by ring
    rw [hc]; nlinarith
  have hpow : L ^ (A + 5) = L ^ (A + 1) * L ^ 4 := by
    rw [show A + 5 = (A + 1) + ((4 : ℕ) : ℝ) by push_cast; ring, Real.rpow_add hLpos,
      Real.rpow_natCast]
  have hP : 0 < L ^ (A + 1) := Real.rpow_pos_of_pos hLpos _
  have hxθ : 0 ≤ x ^ θ := Real.rpow_nonneg hxpos.le _
  have hB0 : 0 ≤ c * K * x ^ θ * L / L ^ (A + 5) := by positivity
  calc ∑ f ∈ S, 1 / (f.totient : ℝ) * T f = ∑ f ∈ S, t f := rfl
    _ ≤ ∑ k ∈ range N, ∑ f ∈ S.filter (blk k), t f := hstep1
    _ ≤ ∑ k ∈ range N, c * K * x ^ θ * L / L ^ (A + 5) := Finset.sum_le_sum (fun k _ => hstep2 k)
    _ = N * (c * K * x ^ θ * L / L ^ (A + 5)) := by rw [Finset.sum_const, Finset.card_range,
          nsmul_eq_mul]
    _ ≤ c * L * (c * K * x ^ θ * L / L ^ (A + 5)) := mul_le_mul_of_nonneg_right hNle hB0
    _ = c ^ 2 * K * x ^ θ / L ^ (A + 1) * (L ^ 2 / L ^ 4) := by
          rw [hpow]; field_simp
    _ ≤ c ^ 2 * K * x ^ θ / L ^ (A + 1) := by
          refine mul_le_of_le_one_right (by positivity) ?_
          rw [div_le_one (by positivity)]
          exact pow_le_pow_right₀ hL1 (by norm_num)

#print axioms wu_prod_le
#print axioms wuEm_trunc
#print axioms wu_totient_lower_logb
#print axioms leaf_wu_R2_block_case_one
#print axioms leaf_wu_R2_block_case_two
#print axioms wu_R2_large_conductor_of_block_parts

end LeanLab.Cai2002
