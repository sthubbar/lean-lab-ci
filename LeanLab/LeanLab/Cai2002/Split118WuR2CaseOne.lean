/-
Split of the HARD LEAF `leaf_wu_R2_block_case_one`, Split118WuR2Large.lean, J. Wu,
Quart. J. Math. Oxford 44 (1993), 109 to 128, pages 119 and 120. ROUTE BURST burst-20261211,
session S1, KEEP GOING on target Cai2002, part p3 of claude/Cai2002-S1-b1211.

Case I of relation 3.8, L at most x^(1/2 + epsilon), epsilon small. Wu page 119 first removes the
restriction (n, m) = 1 in E_m by relation 3.5, giving E'_m, the same sum without (n, m) = 1, at a
cost O(Q' y L^(-A-5)); then cuts l into O(log x) dyadic ranges [L', 2L'), relation 3.9, the sum
E''_m with L' at most l < 2L'; page 120 bounds each E''_m by Heath-Brown's identity 3.10 with
k = 4 and the sums S_j, relation 3.11.

* LEAF `leaf_wu_R2_case_one_coprime_removal`, class MEDIUM: the removal by relation 3.5.
* LEAF `leaf_wu_R2_case_one_dyadic_l`, class HARD: the bound for the l range 2^j at most l below
  2^(j+1), L' = 2^j, Q' y L^(-A-6), Wu pages 120 and 121, relations 3.10 and 3.11.
* PROVED `wu_R2_case_one_of_parts`: the exact statement of `leaf_wu_R2_block_case_one`, relation
  3.9, from the two LEAFs.

QUESTION, carried from part p6 of burst-20261210: m, h, z may depend on chi.

No definitions added; E'_m and E''_m are written out. AI wrote the Lean code.
Binary Goldbach is OPEN.
-/
import LeanLab.Cai2002.Split118WuR2Large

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
  sorry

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
  sorry


open Classical in
/-- LEAF: Wu 1993 page 119, case I, the removal of (n, m) = 1 by relation 3.5: for each l the
n sum over z < l n at most z + h with (n, m) = 1 differs from the sum without that restriction
only on prime powers n = p^k with p | m, and for each such p^k there are at most h / p^k + 1
values of l with z < l p^k at most z + h; since p^k > z / L at least x / (2L), the total over the
block of conductors Q' < f at most 2Q' and the primitive chi mod f is
O(Q'^2 log^3 x (y L / x + 1)), which is O(Q' y L^(-A-5)) as Q' L is at most x^(1 - delta) for
theta at most 4/5 + 4 epsilon/5 and epsilon at most 1/100. Holds for every B > 0. Class MEDIUM. -/
theorem leaf_wu_R2_case_one_coprime_removal :
    ∀ θ ε A : ℝ, 0 < ε → ε ≤ 1 / 100 → 3 / 5 + ε ≤ θ → θ ≤ 4 / 5 + 4 * ε / 5 → θ ≤ 1 → 0 < A →
      ∀ B : ℝ, 0 < B → ∃ K : ℝ, 0 < K ∧ ∃ x0 : ℝ, ∀ x : ℝ, x0 ≤ x →
      ∀ g : ℕ → ℝ, (∀ n, |g n| ≤ 1) →
      ∀ (M : (f : ℕ) → DirichletCharacter ℂ f → ℕ) (H Z : (f : ℕ) → DirichletCharacter ℂ f → ℝ),
        (∀ f χ, 1 ≤ M f χ ∧ (M f χ : ℝ) ≤ x ^ (θ - 1 / 2) / log x ^ B ∧
          0 ≤ H f χ ∧ H f χ ≤ x ^ θ ∧ x / 2 < Z f χ ∧ Z f χ ≤ x) →
        ∀ Q' : ℝ, 1 ≤ Q' → Q' ≤ x ^ (θ - 1 / 2) / log x ^ B →
        ∑ f ∈ (Icc 2 ⌊x ^ (θ - 1 / 2) / log x ^ B⌋₊).filter
              (fun (f : ℕ) => Q' < (f : ℝ) ∧ (f : ℝ) ≤ 2 * Q'),
            ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ f)).filter (fun χ => χ.IsPrimitive),
              ‖wuEm g ⌊x ^ ((5 * θ - 3) / 2 - ε)⌋₊ (M f χ) χ (Z f χ) (H f χ)‖ ≤
          ∑ f ∈ (Icc 2 ⌊x ^ (θ - 1 / 2) / log x ^ B⌋₊).filter
              (fun (f : ℕ) => Q' < (f : ℝ) ∧ (f : ℝ) ≤ 2 * Q'),
            ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ f)).filter (fun χ => χ.IsPrimitive),
              ‖∑ l ∈ (Icc 1 ⌊x ^ ((5 * θ - 3) / 2 - ε)⌋₊).filter (fun l => l.Coprime (M f χ)),
                (g l : ℂ) * χ (l : ZMod f) *
                ∑ n ∈ (range (⌊Z f χ + H f χ⌋₊ + 1)).filter (fun n =>
                    Z f χ < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ Z f χ + H f χ),
                  (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod f)‖ +
          K * Q' * x ^ θ / log x ^ (A + 5) := by
  sorry

open Classical in
/-- LEAF: Wu 1993 pages 120 and 121, case I, the dyadic piece E''_m of relation 3.9 with
L' = 2^j at most L: the sum over the block Q' < f at most 2Q', f at most Q, F at most Q' at most
Q, and the primitive chi mod f of |E''_m(z, h, chi)|, l in [L', 2L') with (l, m) = 1, no
restriction on n, is O(Q' y L^(-A-6)). Wu's proof: Heath-Brown's identity 3.10 with k = 4 and
X = (2x/L')^(1/4) writes the n sum as a combination of the sums S_j, j = 1 to 4, with the
coefficient g_m(l) = g(l) 1_{(l, m) = 1}, and relation 3.11 bounds each S_j by the hybrid large
sieve, Perelli, Pintz and Salerno. Here m, h, z may depend on chi, the QUESTION of the file
header. Class HARD. -/
theorem leaf_wu_R2_case_one_dyadic_l :
    ∀ θ ε A : ℝ, 0 < ε → ε ≤ 1 / 100 → 3 / 5 + ε ≤ θ → θ ≤ 4 / 5 + 4 * ε / 5 → θ ≤ 1 → 0 < A →
      ∃ B : ℝ, 0 < B ∧ ∃ r : ℝ, 0 < r ∧ ∃ K : ℝ, 0 < K ∧ ∃ x0 : ℝ, ∀ x : ℝ, x0 ≤ x →
      ∀ g : ℕ → ℝ, (∀ n, |g n| ≤ 1) →
      ∀ (M : (f : ℕ) → DirichletCharacter ℂ f → ℕ) (H Z : (f : ℕ) → DirichletCharacter ℂ f → ℝ),
        (∀ f χ, 1 ≤ M f χ ∧ (M f χ : ℝ) ≤ x ^ (θ - 1 / 2) / log x ^ B ∧
          0 ≤ H f χ ∧ H f χ ≤ x ^ θ ∧ x / 2 < Z f χ ∧ Z f χ ≤ x) →
        ∀ Q' : ℝ, log x ^ r ≤ Q' → Q' ≤ x ^ (θ - 1 / 2) / log x ^ B →
        ∀ j : ℕ, 2 ^ j ≤ ⌊x ^ ((5 * θ - 3) / 2 - ε)⌋₊ →
        ∑ f ∈ (Icc 2 ⌊x ^ (θ - 1 / 2) / log x ^ B⌋₊).filter
              (fun (f : ℕ) => Q' < (f : ℝ) ∧ (f : ℝ) ≤ 2 * Q'),
            ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ f)).filter (fun χ => χ.IsPrimitive),
              ‖∑ l ∈ (Icc 1 ⌊x ^ ((5 * θ - 3) / 2 - ε)⌋₊).filter
                  (fun l => l.Coprime (M f χ) ∧ Nat.log 2 l = j),
                (g l : ℂ) * χ (l : ZMod f) *
                ∑ n ∈ (range (⌊Z f χ + H f χ⌋₊ + 1)).filter (fun n =>
                    Z f χ < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ Z f χ + H f χ),
                  (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod f)‖ ≤
          K * Q' * x ^ θ / log x ^ (A + 6) := by
  sorry

open Classical in
/-- Wu 1993 page 119, relation 3.9: the exact statement of `leaf_wu_R2_block_case_one` from the
two LEAFs of this file. The l range is the disjoint union over j at most log_2 L of the ranges
2^j at most l below 2^(j+1), so |E'_m| is at most the sum over j of |E''_m|; there are at most
(1 + 1/log 2) log x values of j, as L is at most x. -/
theorem wu_R2_case_one_of_parts : type_of% leaf_wu_R2_block_case_one := by
  intro θ ε A hε hε1 hθ hθc hθ1 hA
  obtain ⟨B, hB, r, hr, K1, hK1, x1, H1⟩ :=
    leaf_wu_R2_case_one_dyadic_l θ ε A hε hε1 hθ hθc hθ1 hA
  obtain ⟨K2, hK2, x2, H2⟩ :=
    leaf_wu_R2_case_one_coprime_removal θ ε A hε hε1 hθ hθc hθ1 hA B hB
  set c : ℝ := 1 + 1 / Real.log 2 with hc
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hc0 : 0 < c := by positivity
  refine ⟨B, hB, r, hr, K2 + c * K1, by positivity, max (max x1 x2) (Real.exp 1), ?_⟩
  intro x hx g hg M H Z hMHZ Q' hFQ' hQQ
  have hx1' : x1 ≤ x := (le_max_left _ _).trans ((le_max_left _ _).trans hx)
  have hx2' : x2 ≤ x := (le_max_right _ _).trans ((le_max_left _ _).trans hx)
  have hxe : Real.exp 1 ≤ x := (le_max_right _ _).trans hx
  have hxpos : 0 < x := (Real.exp_pos 1).trans_le hxe
  have hL1 : 1 ≤ Real.log x := by
    rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) hxe
  have hLpos : 0 < Real.log x := by linarith
  have hx1 : 1 ≤ x := by
    have := Real.add_one_le_exp (1 : ℝ); linarith
  have hQ'1 : 1 ≤ Q' := (Real.one_le_rpow hL1 hr.le).trans hFQ'
  set LL : ℕ := ⌊x ^ ((5 * θ - 3) / 2 - ε)⌋₊ with hLL
  set J : ℕ := Nat.log 2 LL + 1 with hJ
  -- the n sum of E'_m and E''_m
  set Sn : (f : ℕ) → DirichletCharacter ℂ f → ℕ → ℂ := fun f χ l =>
    (g l : ℂ) * χ (l : ZMod f) *
      ∑ n ∈ (range (⌊Z f χ + H f χ⌋₊ + 1)).filter (fun n =>
          Z f χ < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ Z f χ + H f χ),
        (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod f) with hSn
  have hrem := H2 x hx2' g hg M H Z hMHZ Q' hQ'1 hQQ
  -- |E'_m| is at most the sum over j < J of |E''_m|
  have hsplit : ∀ (f : ℕ) (χ : DirichletCharacter ℂ f),
      ‖∑ l ∈ (Icc 1 LL).filter (fun l => l.Coprime (M f χ)), Sn f χ l‖ ≤
        ∑ j ∈ range J, ‖∑ l ∈ (Icc 1 LL).filter
            (fun l => l.Coprime (M f χ) ∧ Nat.log 2 l = j), Sn f χ l‖ := by
    intro f χ
    have hmaps : ∀ l ∈ (Icc 1 LL).filter (fun l => l.Coprime (M f χ)),
        Nat.log 2 l ∈ range J := by
      intro l hl
      rw [Finset.mem_filter, Finset.mem_Icc] at hl
      rw [Finset.mem_range, hJ]
      have := Nat.log_mono_right (b := 2) hl.1.2
      omega
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    refine (norm_sum_le _ _).trans (le_of_eq ?_)
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [Finset.filter_filter]
  -- each j gives at most K1 Q' x^theta / log x ^ (A + 6)
  have hj : ∀ j ∈ range J,
      ∑ f ∈ (Icc 2 ⌊x ^ (θ - 1 / 2) / log x ^ B⌋₊).filter
            (fun (f : ℕ) => Q' < (f : ℝ) ∧ (f : ℝ) ≤ 2 * Q'),
        ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ f)).filter (fun χ => χ.IsPrimitive),
          ‖∑ l ∈ (Icc 1 LL).filter (fun l => l.Coprime (M f χ) ∧ Nat.log 2 l = j), Sn f χ l‖ ≤
        K1 * Q' * x ^ θ / log x ^ (A + 6) := by
    intro j _
    by_cases h2j : 2 ^ j ≤ LL
    · exact H1 x hx1' g hg M H Z hMHZ Q' hFQ' hQQ j h2j
    · rw [Finset.sum_eq_zero]
      · positivity
      · intro f _
        refine Finset.sum_eq_zero (fun χ _ => ?_)
        rw [Finset.sum_eq_zero, norm_zero]
        intro l hl
        exfalso
        rw [Finset.mem_filter, Finset.mem_Icc] at hl
        have hl0 : l ≠ 0 := by omega
        have := Nat.pow_log_le_self 2 hl0
        rw [hl.2.2] at this
        exact h2j (this.trans hl.1.2)
  -- J is at most c log x
  have hJle : (J : ℝ) ≤ c * Real.log x := by
    have hlog : (Nat.log 2 LL : ℝ) ≤ Real.log x / Real.log 2 := by
      rcases Nat.eq_zero_or_pos LL with h0 | hpos
      · rw [h0, Nat.log_zero_right]; simp only [Nat.cast_zero]; positivity
      · have hp : 2 ^ Nat.log 2 LL ≤ LL := Nat.pow_log_le_self 2 (by omega)
        have hLLx : (LL : ℝ) ≤ x := by
          refine (Nat.floor_le (Real.rpow_nonneg hxpos.le _)).trans ?_
          calc x ^ ((5 * θ - 3) / 2 - ε) ≤ x ^ (1 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
            _ = x := Real.rpow_one x
        have h2 : ((2 : ℝ) ^ Nat.log 2 LL) ≤ x := by
          exact_mod_cast (show ((2 ^ Nat.log 2 LL : ℕ) : ℝ) ≤ x from
            (Nat.cast_le.mpr hp).trans hLLx)
        have := Real.log_le_log (by positivity) h2
        rw [Real.log_pow] at this
        rw [le_div_iff₀ hlog2]; exact this
    rw [hJ]; push_cast
    have : Real.log x / Real.log 2 = 1 / Real.log 2 * Real.log x := by ring
    rw [hc]; nlinarith
  have hP : 0 < Real.log x ^ (A + 5) := Real.rpow_pos_of_pos hLpos _
  have hpow : Real.log x ^ (A + 6) = Real.log x ^ (A + 5) * Real.log x := by
    rw [show A + 6 = (A + 5) + 1 by ring, Real.rpow_add hLpos, Real.rpow_one]
  have hxθ : 0 ≤ x ^ θ := Real.rpow_nonneg hxpos.le _
  refine hrem.trans ?_
  have hmain : ∑ f ∈ (Icc 2 ⌊x ^ (θ - 1 / 2) / log x ^ B⌋₊).filter
        (fun (f : ℕ) => Q' < (f : ℝ) ∧ (f : ℝ) ≤ 2 * Q'),
      ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ f)).filter (fun χ => χ.IsPrimitive),
        ‖∑ l ∈ (Icc 1 LL).filter (fun l => l.Coprime (M f χ)), Sn f χ l‖ ≤
      c * K1 * Q' * x ^ θ / log x ^ (A + 5) := by
    calc _ ≤ ∑ f ∈ (Icc 2 ⌊x ^ (θ - 1 / 2) / log x ^ B⌋₊).filter
          (fun (f : ℕ) => Q' < (f : ℝ) ∧ (f : ℝ) ≤ 2 * Q'),
        ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ f)).filter (fun χ => χ.IsPrimitive),
          ∑ j ∈ range J, ‖∑ l ∈ (Icc 1 LL).filter
            (fun l => l.Coprime (M f χ) ∧ Nat.log 2 l = j), Sn f χ l‖ :=
          Finset.sum_le_sum (fun f _ => Finset.sum_le_sum (fun χ _ => hsplit f χ))
      _ = ∑ j ∈ range J, ∑ f ∈ (Icc 2 ⌊x ^ (θ - 1 / 2) / log x ^ B⌋₊).filter
          (fun (f : ℕ) => Q' < (f : ℝ) ∧ (f : ℝ) ≤ 2 * Q'),
        ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ f)).filter (fun χ => χ.IsPrimitive),
          ‖∑ l ∈ (Icc 1 LL).filter
            (fun l => l.Coprime (M f χ) ∧ Nat.log 2 l = j), Sn f χ l‖ := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl (fun f _ => ?_)
          rw [Finset.sum_comm]
      _ ≤ ∑ j ∈ range J, K1 * Q' * x ^ θ / log x ^ (A + 6) := Finset.sum_le_sum hj
      _ = J * (K1 * Q' * x ^ θ / log x ^ (A + 6)) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ c * Real.log x * (K1 * Q' * x ^ θ / log x ^ (A + 6)) :=
          mul_le_mul_of_nonneg_right hJle (by positivity)
      _ = c * K1 * Q' * x ^ θ / log x ^ (A + 5) := by
          rw [hpow]; field_simp
  have := add_le_add hmain (le_refl (K2 * Q' * x ^ θ / log x ^ (A + 5)))
  calc _ ≤ c * K1 * Q' * x ^ θ / log x ^ (A + 5) + K2 * Q' * x ^ θ / log x ^ (A + 5) := this
    _ = (K2 + c * K1) * Q' * x ^ θ / log x ^ (A + 5) := by ring

#print axioms leaf_wu_R2_case_one_coprime_removal
#print axioms leaf_wu_R2_case_one_dyadic_l
#print axioms wu_R2_case_one_of_parts

end LeanLab.Cai2002
