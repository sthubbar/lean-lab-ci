/-
P0068 Zhan 1991, the LEAF `hb_tuple_leaf` of DyadicSplit1122d.lean, page 263, split into one
finer cited LEAF, the pointwise ordered convolution identity, plus a PROVED assembly: the sum
over `n` regrouped as a sum over tuples by fibres of the product, with `χ` completely
multiplicative. Source: papers/P0068.pdf, pdf page 5.
AI-written Lean code, Claude. Checked only by the Lean kernel. Binary Goldbach is OPEN.
-/
import LeanLab.Zhan1991.DyadicSplit1122d

namespace LeanLab.Zhan1991
open Finset Real
open scoped ArithmeticFunction.vonMangoldt ArithmeticFunction.Moebius

noncomputable section

/-! ### Private helpers transplanted verbatim from `DyadicSplit1122d` (they are `private` there) -/

private lemma sum_piFinset_succ_const {β : Type*} [AddCommMonoid β] (d M : ℕ)
    (h : (Fin (d + 1) → ℕ) → β) :
    (∑ g ∈ Fintype.piFinset (fun _ : Fin (d + 1) => Finset.Icc 1 M), h g)
      = ∑ a ∈ Finset.Icc 1 M,
          ∑ g' ∈ Fintype.piFinset (fun _ : Fin d => Finset.Icc 1 M), h (Fin.cons a g') := by
  rw [← Finset.sum_product (s := Finset.Icc 1 M)
    (t := Fintype.piFinset (fun _ : Fin d => Finset.Icc 1 M))
    (f := fun p : ℕ × (Fin d → ℕ) => h (Fin.cons p.1 p.2))]
  refine Finset.sum_bij (fun g _ => (g 0, Fin.tail g)) ?_ ?_ ?_ ?_
  · intro g hg
    simp only [Finset.mem_product]
    exact ⟨(Fintype.mem_piFinset.mp hg) 0,
      Fintype.mem_piFinset.mpr (fun i => (Fintype.mem_piFinset.mp hg) i.succ)⟩
  · intro g1 _ g2 _ heq
    simp only [Prod.mk.injEq] at heq
    rw [← Fin.cons_self_tail g1, ← Fin.cons_self_tail g2, heq.1, heq.2]
  · intro p hp
    obtain ⟨a, g'⟩ := p
    simp only [Finset.mem_product] at hp
    refine ⟨Fin.cons a g', ?_, rfl⟩
    refine Fintype.mem_piFinset.mpr (fun i => ?_)
    induction i using Fin.cases with
    | zero => simpa using hp.1
    | succ j => simpa using Fintype.mem_piFinset.mp hp.2 j
  · intro g _
    exact (congrArg h (Fin.cons_self_tail g)).symm

private lemma prod_apply_tuple_aux (d M : ℕ) (F : Fin d → ArithmeticFunction ℝ) :
    ∀ n ∈ Finset.Icc 1 M,
      (∏ i, F i) n
        = ∑ g ∈ (Fintype.piFinset (fun _ : Fin d => Finset.Icc 1 M)).filter
            (fun g => ∏ i, g i = n), ∏ i, F i (g i) := by
  induction d with
  | zero =>
    intro n hn
    have h1 : (∏ i : Fin 0, F i) = (1 : ArithmeticFunction ℝ) := by simp
    rw [h1, ArithmeticFunction.one_apply,
      Fintype.piFinset_of_isEmpty (s := fun _ : Fin 0 => Finset.Icc 1 M), Finset.sum_filter]
    by_cases hc : n = 1 <;> simp [hc, eq_comm]
  | succ d ih =>
    intro n hn
    have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
    have hnM : n ≤ M := (Finset.mem_Icc.mp hn).2
    rw [Fin.prod_univ_succ, ArithmeticFunction.mul_apply, Finset.sum_filter,
      sum_piFinset_succ_const d M
        (fun g => if (∏ i : Fin (d + 1), g i) = n then ∏ i : Fin (d + 1), F i (g i) else 0)]
    have hcons : ∀ (a : ℕ) (g' : Fin d → ℕ),
        (∏ i : Fin (d + 1), (Fin.cons a g' : Fin (d + 1) → ℕ) i) = a * ∏ i, g' i := by
      intro a g'
      rw [Fin.prod_univ_succ (f := fun i : Fin (d + 1) => (Fin.cons a g' : Fin (d + 1) → ℕ) i)]
      simp
    have hconsF : ∀ (a : ℕ) (g' : Fin d → ℕ),
        (∏ i : Fin (d + 1), F i ((Fin.cons a g' : Fin (d + 1) → ℕ) i))
          = F 0 a * ∏ i : Fin d, F i.succ (g' i) := by
      intro a g'
      rw [Fin.prod_univ_succ (f := fun i : Fin (d + 1) =>
        F i ((Fin.cons a g' : Fin (d + 1) → ℕ) i))]
      simp
    simp only [hcons, hconsF]
    have hIH : ∀ x ∈ n.divisorsAntidiagonal,
        ((∏ i : Fin d, F i.succ) : ArithmeticFunction ℝ) x.2
          = ∑ g' ∈ (Fintype.piFinset (fun _ : Fin d => Finset.Icc 1 M)).filter
              (fun g' => ∏ i, g' i = x.2), ∏ i : Fin d, F i.succ (g' i) := by
      intro x hx
      obtain ⟨hxa, -⟩ := Nat.mem_divisorsAntidiagonal.mp hx
      have hx2 : 1 ≤ x.2 := by
        rcases Nat.eq_zero_or_pos x.2 with h | h
        · rw [h, Nat.mul_zero] at hxa; omega
        · exact h
      have hx2M : x.2 ≤ M := by
        have hx1 : 1 ≤ x.1 := by
          rcases Nat.eq_zero_or_pos x.1 with h | h
          · rw [h, Nat.zero_mul] at hxa; omega
          · exact h
        have : x.2 ≤ x.1 * x.2 := Nat.le_mul_of_pos_left _ hx1
        omega
      exact ih (fun i => F i.succ) x.2 (Finset.mem_Icc.mpr ⟨hx2, hx2M⟩)
    set P := Fintype.piFinset (fun _ : Fin d => Finset.Icc 1 M) with hP
    have hLHS : (∑ x ∈ n.divisorsAntidiagonal, F 0 x.1 * (∏ i : Fin d, F i.succ) x.2)
        = ∑ p ∈ (n.divisorsAntidiagonal ×ˢ P).filter (fun p => ∏ i, p.2 i = p.1.2),
            F 0 p.1.1 * ∏ i : Fin d, F i.succ (p.2 i) := by
      rw [Finset.sum_filter]
      rw [Finset.sum_product (s := n.divisorsAntidiagonal) (t := P)
        (f := fun p : (ℕ × ℕ) × (Fin d → ℕ) =>
          if ∏ i, p.2 i = p.1.2 then F 0 p.1.1 * ∏ i : Fin d, F i.succ (p.2 i) else 0)]
      refine Finset.sum_congr rfl ?_
      intro x hx
      rw [hIH x hx, Finset.mul_sum, Finset.sum_filter]
    have hRHS : (∑ a ∈ Finset.Icc 1 M,
          ∑ g' ∈ P, if a * ∏ i, g' i = n then F 0 a * ∏ i : Fin d, F i.succ (g' i) else 0)
        = ∑ q ∈ (Finset.Icc 1 M ×ˢ P).filter (fun q => q.1 * ∏ i, q.2 i = n),
            F 0 q.1 * ∏ i : Fin d, F i.succ (q.2 i) := by
      rw [Finset.sum_filter]
      rw [← Finset.sum_product (s := Finset.Icc 1 M) (t := P)
        (f := fun q : ℕ × (Fin d → ℕ) =>
          if q.1 * ∏ i, q.2 i = n then F 0 q.1 * ∏ i : Fin d, F i.succ (q.2 i) else 0)]
    rw [hLHS, hRHS]
    refine Finset.sum_bij (fun p _ => (p.1.1, p.2)) ?_ ?_ ?_ ?_
    · intro p hp
      rw [Finset.mem_filter] at hp
      obtain ⟨hpp, hpf⟩ := hp
      rw [Finset.mem_product] at hpp
      obtain ⟨hpd, hpg⟩ := hpp
      obtain ⟨hp1, -⟩ := Nat.mem_divisorsAntidiagonal.mp hpd
      have hnpos : 0 < n := by omega
      have hdvd : p.1.1 ∣ n := ⟨p.1.2, hp1.symm⟩
      have hpos : 0 < p.1.1 := Nat.pos_of_dvd_of_pos hdvd hnpos
      refine Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr
          ⟨Nat.succ_le_of_lt hpos, (Nat.le_of_dvd hnpos hdvd).trans hnM⟩, hpg⟩, ?_⟩
      rw [hpf]; exact hp1
    · intro p1 h1p p2 h2p heq
      obtain ⟨⟨a1, b1⟩, g1⟩ := p1
      obtain ⟨⟨a2, b2⟩, g2⟩ := p2
      simp only [Finset.mem_filter, Finset.mem_product, Prod.mk.injEq] at h1p h2p heq
      obtain ⟨-, hf1⟩ := h1p
      obtain ⟨-, hf2⟩ := h2p
      obtain ⟨h1, h2⟩ := heq
      rw [h2] at hf1
      have hb : b1 = b2 := by rw [← hf1, hf2]
      rw [h1, hb, h2]
    · intro q hq
      rw [Finset.mem_filter] at hq
      obtain ⟨hqp, hqf⟩ := hq
      rw [Finset.mem_product] at hqp
      obtain ⟨hqa, hqg⟩ := hqp
      refine ⟨((q.1, ∏ i, q.2 i), q.2), ?_, rfl⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨?_, hqg⟩, rfl⟩
      exact Nat.mem_divisorsAntidiagonal.mpr ⟨hqf, by omega⟩
    · intro p _
      rfl

private lemma prod_range_twenty (j : ℕ) (hj1 : 1 ≤ j) (hj10 : j ≤ 10) {X : ℝ}
    (g : ℕ → ArithmeticFunction ℝ)
    (h0 : g 0 = ArithmeticFunction.log)
    (h1 : ∀ m, 1 ≤ m → m ≤ j - 1 → g m = ArithmeticFunction.zeta)
    (h2 : ∀ m, j ≤ m → m ≤ 9 → g m = 1)
    (h3 : ∀ m, 10 ≤ m → m ≤ 9 + j → g m = muTrunc X)
    (h4 : ∀ m, 10 + j ≤ m → g m = 1) :
    ∏ m ∈ Finset.range 20, g m
      = ArithmeticFunction.log * ArithmeticFunction.zeta ^ (j - 1) * muTrunc X ^ j := by
  set U : Finset ℕ := ({0} : Finset ℕ) ∪ (Finset.Icc 1 (j - 1) ∪ Finset.Icc 10 (9 + j)) with hU
  have hsub : U ⊆ Finset.range 20 := by
    intro m hm
    rw [hU] at hm
    simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_Icc, Finset.mem_range] at hm ⊢
    rcases hm with rfl | hm | hm
    · omega
    · omega
    · omega
  have hoff : ∀ m ∈ Finset.range 20, m ∉ U → g m = 1 := by
    intro m hm20 hmU
    rw [hU] at hmU
    simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_Icc] at hmU
    push_neg at hmU
    obtain ⟨hm0, hm1, hm2⟩ := hmU
    rcases Nat.lt_or_ge m j with hj | hj
    · exact absurd (hm1 (by omega)) (by omega)
    rcases Nat.lt_or_ge m 10 with h10 | h10
    · exact h2 m hj (by omega)
    · exact h4 m (by omega)
  rw [← Finset.prod_subset hsub hoff]
  have hd1 : Disjoint ({0} : Finset ℕ) (Finset.Icc 1 (j - 1) ∪ Finset.Icc 10 (9 + j)) := by
    rw [Finset.disjoint_union_right]
    constructor
    · rw [Finset.disjoint_singleton_left, Finset.mem_Icc]; omega
    · rw [Finset.disjoint_singleton_left, Finset.mem_Icc]; omega
  have hd2 : Disjoint (Finset.Icc 1 (j - 1)) (Finset.Icc 10 (9 + j)) := by
    rw [Finset.disjoint_left]
    intro m h1 h2
    simp only [Finset.mem_Icc] at h1 h2
    omega
  rw [hU, Finset.prod_union hd1, Finset.prod_union hd2, Finset.prod_singleton, h0]
  have hA : ∏ m ∈ Finset.Icc 1 (j - 1), g m = ArithmeticFunction.zeta ^ (j - 1) := by
    rw [Finset.prod_congr rfl (fun m hm => by
      simp only [Finset.mem_Icc] at hm
      exact h1 m hm.1 hm.2), Finset.prod_const, Nat.card_Icc]
    congr 1 <;> omega
  have hB : ∏ m ∈ Finset.Icc 10 (9 + j), g m = muTrunc X ^ j := by
    rw [Finset.prod_congr rfl (fun m hm => by
      simp only [Finset.mem_Icc] at hm
      exact h3 m hm.1 hm.2), Finset.prod_const, Nat.card_Icc]
    congr 1 <;> omega
  rw [hA, hB, mul_assoc]

/-! ### Small evaluation lemmas for the coefficients (private, above their use site) -/

private lemma zeta_real_apply {n : ℕ} (hn : n ≠ 0) :
    (ArithmeticFunction.zeta : ArithmeticFunction ℝ) n = 1 := by
  rw [ArithmeticFunction.natCoe_apply, ArithmeticFunction.zeta_apply, if_neg hn]
  norm_num

private lemma aj_one (n : ℕ) : aj 1 n = (Real.log n : ℂ) := by
  simp [aj]

private lemma aj_le_ten {j : ℕ} (n : ℕ) (h1 : j ≠ 1) (h2 : j ≤ 10) : aj j n = 1 := by
  simp [aj, h1, h2]

private lemma aj_gt_ten {j : ℕ} (n : ℕ) (h1 : j ≠ 1) (h2 : ¬ j ≤ 10) : aj j n = (μ n : ℂ) := by
  simp [aj, h1, h2]

private lemma muTrunc_of_le {X : ℝ} {n : ℕ} (h : (n : ℝ) ≤ X) : muTrunc X n = (μ n : ℝ) := by
  simp [muTrunc, h]

private lemma muTrunc_of_lt {X : ℝ} {n : ℕ} (h : ¬ (n : ℝ) ≤ X) : muTrunc X n = 0 := by
  simp [muTrunc, h]

private lemma one_real_apply {n : ℕ} : ((1 : ArithmeticFunction ℝ) n : ℂ) = if n = 1 then 1 else 0 := by
  rw [ArithmeticFunction.one_apply]
  split <;> norm_num


open Classical in
/-- LEAF: page 263, the `j`-th Heath-Brown term at one integer `n`, `1 ≤ n ≤ N`, as an ordered
convolution sum: `(log * ζ^{j-1} * M_X^j)(n) = Σ_{n₁⋯n₂₀ = n} Π a_k(n_k)`, the variables at the
20 positions of `aj`, unused positions fixed at `1`, the `μ` variables cut at `X = N^{1/10}`,
and every variable cut at `N`, harmless since `n_k ∣ n ≤ N`. Class MEDIUM. -/
theorem hb_conv_tuple_leaf (N : ℕ) (j : ℕ) (hj : j ∈ Finset.Icc 1 10) (n : ℕ) (hn1 : 1 ≤ n)
    (hnN : n ≤ N) :
    (((ArithmeticFunction.log * (ArithmeticFunction.zeta : ArithmeticFunction ℝ) ^ (j - 1) *
      muTrunc ((N : ℝ) ^ (1 / 10 : ℝ)) ^ j) n : ℝ) : ℂ) =
      ∑ t ∈ (Fintype.piFinset fun _ : Fin 20 => Finset.Icc 1 N).filter
        (fun t => ∏ k, t k = n ∧ (∀ k, ¬ usedPos_dy j k → t k = 1) ∧
          (∀ k : Fin 20, 10 ≤ k.val → (t k : ℝ) ≤ (N : ℝ) ^ (1 / 10 : ℝ))),
        ∏ k : Fin 20, aj (k.val + 1) (t k) := by
  classical
  obtain ⟨hj1, hj10⟩ := Finset.mem_Icc.mp hj
  set X : ℝ := (N : ℝ) ^ (1 / 10 : ℝ) with hX
  set g : ℕ → ArithmeticFunction ℝ := (fun m =>
    if m = 0 then ArithmeticFunction.log
    else if m ≤ j - 1 then ArithmeticFunction.zeta
    else if 10 ≤ m ∧ m ≤ 9 + j then muTrunc X else 1) with hg
  set F : Fin 20 → ArithmeticFunction ℝ := (fun k => g k.val) with hF
  set P : Finset (Fin 20 → ℕ) := Fintype.piFinset (fun _ : Fin 20 => Finset.Icc 1 N) with hP
  let Q : Finset (Fin 20 → ℕ) := P.filter (fun t => ∏ k, t k = n)
  have hQ : Q = P.filter (fun t => ∏ k, t k = n) := rfl
  set R : Finset (Fin 20 → ℕ) := P.filter (fun t => ∏ k, t k = n ∧
    (∀ k, ¬ usedPos_dy j k → t k = 1) ∧
    (∀ k : Fin 20, 10 ≤ k.val → (t k : ℝ) ≤ X)) with hR
  set Bf : (Fin 20 → ℕ) → ℂ := (fun t => ∏ k, ((F k (t k) : ℝ) : ℂ)) with hBf
  have hX1 : 1 ≤ X := by
    rw [hX]
    have hN1 : (1 : ℝ) ≤ (N : ℝ) := by
      have : 1 ≤ N := le_trans hn1 hnN
      exact_mod_cast this
    exact Real.one_le_rpow hN1 (by norm_num)
  have hg0 : g 0 = ArithmeticFunction.log := by rw [hg]; simp
  have hg1 : ∀ m, 1 ≤ m → m ≤ j - 1 → g m = ArithmeticFunction.zeta := by
    intro m h1 h2
    rw [hg]
    simp [show ¬ (m = 0) from by omega, h2]
  have hg2 : ∀ m, j ≤ m → m ≤ 9 → g m = 1 := by
    intro m h1 h2
    rw [hg]
    simp [show ¬ (m = 0) from by omega, show ¬ (m ≤ j - 1) from by omega,
      show ¬ (10 ≤ m ∧ m ≤ 9 + j) from by omega]
  have hg3 : ∀ m, 10 ≤ m → m ≤ 9 + j → g m = muTrunc X := by
    intro m h1 h2
    rw [hg]
    simp [show ¬ (m = 0) from by omega, show ¬ (m ≤ j - 1) from by omega, h1, h2]
  have hg4 : ∀ m, 10 + j ≤ m → g m = 1 := by
    intro m h1
    rw [hg]
    simp [show ¬ (m = 0) from by omega, show ¬ (m ≤ j - 1) from by omega,
      show ¬ (10 ≤ m ∧ m ≤ 9 + j) from by omega]
  have hprod : (∏ k : Fin 20, F k)
      = ArithmeticFunction.log * ArithmeticFunction.zeta ^ (j - 1) * muTrunc X ^ j := by
    have h1 : ∏ k : Fin 20, F k = ∏ m ∈ Finset.range 20, g m := by
      rw [hF]
      simpa using Fin.prod_univ_eq_prod_range (fun m => g m) 20
    rw [h1]
    exact prod_range_twenty j hj1 hj10 (X := X) g hg0 hg1 hg2 hg3 hg4
  have hcoef : (∏ k : Fin 20, F k) n = ∑ t ∈ Q, ∏ k, F k (t k) := by
    rw [hQ]
    exact prod_apply_tuple_aux 20 N F n (Finset.mem_Icc.mpr ⟨hn1, hnN⟩)
  -- the coefficient at one position, under the filter's side conditions
  have key : ∀ (t : Fin 20 → ℕ) (k : Fin 20), (∀ i, t i ∈ Finset.Icc 1 N) →
      ((F k (t k) : ℝ) : ℂ) =
        (if (¬ usedPos_dy j k → t k = 1) ∧ (10 ≤ k.val → (t k : ℝ) ≤ X)
          then aj (k.val + 1) (t k) else 0) := by
    intro t k htI
    have ha1 : 1 ≤ t k := (Finset.mem_Icc.mp (htI k)).1
    have hFk : F k = g k.val := by rw [hF]
    by_cases hm0 : k.val = 0
    · have huse : usedPos_dy j k := by
        rw [usedPos_dy]; exact Or.inl hm0
      have hcond : (¬ usedPos_dy j k → t k = 1) ∧ (10 ≤ k.val → (t k : ℝ) ≤ X) :=
        ⟨fun h => absurd huse h, fun h => absurd h (by omega)⟩
      rw [if_pos hcond, hFk, show k.val = 0 from hm0, hg0, aj_one]
      simp
    · have hm1 : 1 ≤ k.val := by omega
      by_cases hA : k.val ≤ j - 1
      · have huse : usedPos_dy j k := by
          rw [usedPos_dy]; exact Or.inr (Or.inl ⟨hm1, hA⟩)
        have hcond : (¬ usedPos_dy j k → t k = 1) ∧ (10 ≤ k.val → (t k : ℝ) ≤ X) :=
          ⟨fun h => absurd huse h, fun h => absurd h (by omega)⟩
        rw [if_pos hcond, hFk, hg1 k.val hm1 hA, zeta_real_apply (by omega)]
        rw [aj_le_ten _ (by omega) (by omega)]
        norm_num
      · by_cases hB : 10 ≤ k.val ∧ k.val ≤ 9 + j
        · have huse : usedPos_dy j k := by
            rw [usedPos_dy]; exact Or.inr (Or.inr hB)
          by_cases hx : (t k : ℝ) ≤ X
          · have hcond : (¬ usedPos_dy j k → t k = 1) ∧ (10 ≤ k.val → (t k : ℝ) ≤ X) :=
              ⟨fun h => absurd huse h, fun _ => hx⟩
            rw [if_pos hcond, hFk, hg3 k.val hB.1 hB.2, muTrunc_of_le hx,
              aj_gt_ten _ (by omega) (by omega)]
            norm_num
          · have hneg : ¬ ((¬ usedPos_dy j k → t k = 1) ∧ (10 ≤ k.val → (t k : ℝ) ≤ X)) :=
              fun h => hx (h.2 hB.1)
            rw [if_neg hneg, hFk, hg3 k.val hB.1 hB.2, muTrunc_of_lt hx]
            norm_num
        · have hnu : ¬ usedPos_dy j k := by
            intro h
            have h' : k.val = 0 ∨ (1 ≤ k.val ∧ k.val ≤ j - 1) ∨
                (10 ≤ k.val ∧ k.val ≤ 9 + j) := h
            rcases h' with h0 | ⟨h1, h2⟩ | ⟨h1, h2⟩
            · exact hm0 h0
            · exact hA h2
            · exact hB ⟨h1, h2⟩
          have hgval : g k.val = 1 := by
            rcases Nat.lt_or_ge k.val 10 with h10 | h10
            · exact hg2 k.val (by omega) (by omega)
            · exact hg4 k.val (by omega)
          by_cases ht1 : t k = 1
          · have hcond : (¬ usedPos_dy j k → t k = 1) ∧ (10 ≤ k.val → (t k : ℝ) ≤ X) :=
              ⟨fun _ => ht1, fun _ => by rw [ht1]; simpa using hX1⟩
            rw [if_pos hcond, hFk, hgval, one_real_apply, if_pos ht1]
            rcases Nat.lt_or_ge (k.val + 1) 11 with h10 | h10
            · rw [aj_le_ten _ (by omega) (by omega)]
            · rw [aj_gt_ten _ (by omega) (by omega), ht1]
              simp
          · have hneg : ¬ ((¬ usedPos_dy j k → t k = 1) ∧ (10 ≤ k.val → (t k : ℝ) ≤ X)) :=
              fun h => ht1 (h.1 hnu)
            rw [if_neg hneg, hFk, hgval, one_real_apply, if_neg ht1]
  have hstep1 : (((∏ k : Fin 20, F k) n : ℝ) : ℂ) = ∑ t ∈ Q, Bf t := by
    rw [hcoef, Complex.ofReal_sum]
    refine Finset.sum_congr rfl (fun t _ => ?_)
    rw [hBf]
    exact Complex.ofReal_prod Finset.univ (fun k => F k (t k))
  have hsub : R ⊆ Q := by
    intro t ht
    rw [hQ, hR] at *
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp ht).1, (Finset.mem_filter.mp ht).2.1⟩
  have hzero : ∀ t ∈ Q, t ∉ R → Bf t = 0 := by
    intro t htQ htR
    rw [hQ] at htQ
    rw [hR] at htR
    have htP : t ∈ P := (Finset.mem_filter.mp htQ).1
    have hI : ∀ i, t i ∈ Finset.Icc 1 N := fun i => Fintype.mem_piFinset.mp htP i
    have hnot : ¬ ((∀ k, ¬ usedPos_dy j k → t k = 1) ∧
        (∀ k : Fin 20, 10 ≤ k.val → (t k : ℝ) ≤ X)) := by
      intro h
      exact htR (Finset.mem_filter.mpr ⟨htP, (Finset.mem_filter.mp htQ).2, h.1, h.2⟩)
    have hex : ∃ k : Fin 20,
        ¬ ((¬ usedPos_dy j k → t k = 1) ∧ (10 ≤ k.val → (t k : ℝ) ≤ X)) := by
      by_contra hcon
      push Not at hcon
      exact hnot ⟨fun k => (hcon k).1, fun k => (hcon k).2⟩
    obtain ⟨k, hk⟩ := hex
    rw [hBf]
    dsimp only
    rw [Finset.prod_eq_zero_iff]
    exact ⟨k, Finset.mem_univ k, by rw [key t k hI, if_neg hk]⟩
  have hstep2 : ∑ t ∈ Q, Bf t = ∑ t ∈ R, Bf t :=
    (Finset.sum_subset hsub hzero).symm
  have hstep3 : ∑ t ∈ R, Bf t = ∑ t ∈ R, ∏ k : Fin 20, aj (k.val + 1) (t k) := by
    refine Finset.sum_congr rfl (fun t ht => ?_)
    rw [hR] at ht
    obtain ⟨htP, -, h1, h2⟩ := Finset.mem_filter.mp ht
    have hI : ∀ i, t i ∈ Finset.Icc 1 N := fun i => Fintype.mem_piFinset.mp htP i
    rw [hBf]
    refine Finset.prod_congr rfl (fun k _ => ?_)
    rw [key t k hI, if_pos ⟨h1 k, h2 k⟩]
  rw [← hprod, hstep1, hstep2, hstep3]

/-- PROVED from `hb_conv_tuple_leaf`: the statement of `hb_tuple_leaf`, page 263. -/
theorem hb_tuple_split (N : ℕ) (A : ℝ) (j : ℕ) (hj : j ∈ Finset.Icc 1 10) (hN : 2 ≤ N)
    (q : ℕ) (χ : DirichletCharacter ℂ q) (u : ℝ) (hu : u ≤ N) :
    HBsum_dy j χ N A u = Tsum_dy j χ N A u := by
  classical
  have hfloor : ⌊u⌋₊ ≤ N := by
    have := Nat.floor_le_floor (R := ℝ) hu
    simpa using this
  -- left side, rewritten pointwise by the LEAF
  have hL : HBsum_dy j χ N A u = ∑ n ∈ ((Finset.Icc 1 ⌊u⌋₊).filter (fun n : ℕ => (N : ℝ) - A < n)), ∑ t ∈ (Fintype.piFinset fun _ : Fin 20 => Finset.Icc 1 N).filter (fun t => ∏ k, t k = n ∧ ((∀ k, ¬ usedPos_dy j k → t k = 1) ∧ (∀ k : Fin 20, 10 ≤ k.val → (t k : ℝ) ≤ (N : ℝ) ^ (1 / 10 : ℝ)))),
      ∏ k : Fin 20, aj (k.val + 1) (t k) * χ (t k) := by
    unfold HBsum_dy
    refine Finset.sum_congr rfl (fun n hn => ?_)
    have hn' := Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1
    rw [hb_conv_tuple_leaf N j hj n hn'.1 (hn'.2.trans hfloor), Finset.sum_mul]
    refine Finset.sum_congr (by rfl) (fun t ht => ?_)
    have htn : ∏ k, t k = n := (Finset.mem_filter.mp ht).2.1
    rw [Finset.prod_mul_distrib, ← htn, Nat.cast_prod, map_prod]
  rw [hL]
  -- regroup by fibres of the product
  have hR : Tsum_dy j χ N A u = ∑ t ∈ (Fintype.piFinset fun _ : Fin 20 => Finset.Icc 1 N).filter (fun t => (∏ k, t k) ∈ ((Finset.Icc 1 ⌊u⌋₊).filter (fun n : ℕ => (N : ℝ) - A < n)) ∧ ((∀ k, ¬ usedPos_dy j k → t k = 1) ∧ (∀ k : Fin 20, 10 ≤ k.val → (t k : ℝ) ≤ (N : ℝ) ^ (1 / 10 : ℝ)))),
      ∏ k : Fin 20, aj (k.val + 1) (t k) * χ (t k) := by
    unfold Tsum_dy
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext t
    simp only [Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨hT', h1, h2, h3, h4⟩
      have hpos : ∀ k, 1 ≤ t k := fun k =>
        (Finset.mem_Icc.mp (Fintype.mem_piFinset.mp hT' k)).1
      have hp1 : 1 ≤ ∏ k, t k := by
        calc 1 = ∏ _k : Fin 20, (1 : ℕ) := by simp
          _ ≤ ∏ k, t k := Finset.prod_le_prod (fun k _ => hpos k)
      refine ⟨hT', ⟨⟨hp1, ?_⟩, by push_cast; exact h1⟩, h3, h4⟩
      apply Nat.le_floor
      push_cast; exact h2
    · rintro ⟨hT', ⟨⟨hp1, hp2⟩, h1⟩, h3, h4⟩
      refine ⟨hT', by push_cast at h1; exact h1, ?_, h3, h4⟩
      have hu0 : 0 ≤ u := by
        by_contra hneg
        replace hneg := lt_of_not_ge hneg
        have : ⌊u⌋₊ = 0 := Nat.floor_eq_zero.mpr (by linarith)
        omega
      have := (Nat.le_floor_iff hu0).mp hp2
      push_cast at this; exact this
  rw [hR]
  have hmap : ∀ t ∈ (Fintype.piFinset fun _ : Fin 20 => Finset.Icc 1 N).filter (fun t => (∏ k, t k) ∈ ((Finset.Icc 1 ⌊u⌋₊).filter (fun n : ℕ => (N : ℝ) - A < n)) ∧ ((∀ k, ¬ usedPos_dy j k → t k = 1) ∧ (∀ k : Fin 20, 10 ≤ k.val → (t k : ℝ) ≤ (N : ℝ) ^ (1 / 10 : ℝ)))), (∏ k, t k) ∈ ((Finset.Icc 1 ⌊u⌋₊).filter (fun n : ℕ => (N : ℝ) - A < n)) :=
    fun t ht => (Finset.mem_filter.mp ht).2.1
  rw [← Finset.sum_fiberwise_of_maps_to hmap]
  refine Finset.sum_congr rfl (fun n hn => ?_)
  refine Finset.sum_congr ?_ (fun _ _ => rfl)
  ext t
  simp only [Finset.mem_filter]
  constructor
  · rintro ⟨hT', h1, h2⟩
    exact ⟨⟨hT', h1 ▸ Finset.mem_filter.mp hn, h2⟩, h1⟩
  · rintro ⟨⟨hT', _, h2⟩, h1⟩
    exact ⟨hT', h1, h2⟩

end

end LeanLab.Zhan1991
