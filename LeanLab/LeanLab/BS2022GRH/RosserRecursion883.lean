/- AI wrote this Lean code for CODEX task883. Goldbach is open.
The largest prime recurrence of Nathanson, Additive Number Theory,
Lemma 9.4 p. 244 display 9.14. https://doi.org/10.1007/978-1-4757-3845-2 -/
import LeanLab.BS2022GRH.Decomp327a

namespace LeanLab.BS2022GRH.RosserRecursion883

open Finset Classical Decomp327a

/-- Remove the largest prime from a stopping prefix of length at least two.
For odd parity the first cube test must pass before the recursion continues. -/
theorem stoppingTerm_recursion (S : Finset ℕ) (D : ℝ) (g : ℕ → ℝ) (n : ℕ)
    (hpos : ∀ p ∈ S, 0 < p) :
    stoppingTerm S D g (n + 2) =
      ∑ p ∈ S.filter (fun p : ℕ => (n + 2) % 2 = 0 ∨ (p : ℝ) ^ 3 < D),
        g p * stoppingTerm (S.filter (fun q => q < p)) (D / (p : ℝ)) g (n + 1) := by
  let pass (p : ℕ) : Prop := (n + 2) % 2 = 0 ∨ (p : ℝ) ^ 3 < D
  let stop (T : Finset ℕ) (L : ℝ) (m : ℕ) : Prop :=
    0 < m ∧ T.card = m ∧
      L ≤ ((∏ p ∈ T, p : ℕ) : ℝ) * (((T.sort (· ≥ ·)).getD (m - 1) 0 : ℝ) ^ 2) ∧
      ∀ k < m - 1, k % 2 = (m - 1) % 2 →
        ((((T.sort (· ≥ ·)).take k).prod : ℕ) : ℝ) *
          (((T.sort (· ≥ ·)).getD k 0 : ℝ) ^ 3) < L
  let weight (A T : Finset ℕ) (m : ℕ) : ℝ :=
    (∏ p ∈ T, g p) * ∏ p ∈ A.filter (fun p => p < (T.sort (· ≥ ·)).getD (m - 1) 0), (1 - g p)
  let smaller (p : ℕ) := S.filter (fun q => q < p)
  let choices (p : ℕ) := (smaller p).powerset.filter (fun U => stop U (D / (p : ℝ)) (n + 1))
  have hsort (p : ℕ) (U : Finset ℕ) (hpU : p ∉ U) (hup : ∀ q ∈ U, q < p) :
      (insert p U).sort (· ≥ ·) = p :: U.sort (· ≥ ·) :=
    sort_insert (· ≥ ·) (fun q hq => (hup q hq).le) hpU
  have hstop (p : ℕ) (U : Finset ℕ) (hp : p ∈ S) (hpU : p ∉ U) (hup : ∀ q ∈ U, q < p) :
      stop (insert p U) D (n + 2) ↔ pass p ∧ stop U (D / (p : ℝ)) (n + 1) := by
    have hp0 : (0 : ℝ) < p := by exact_mod_cast hpos p hp
    have htop :
        D ≤ (p : ℝ) * ((∏ q ∈ U, q : ℕ) : ℝ) * (((U.sort (· ≥ ·)).getD n 0 : ℝ) ^ 2) ↔
          D / (p : ℝ) ≤ ((∏ q ∈ U, q : ℕ) : ℝ) * (((U.sort (· ≥ ·)).getD n 0 : ℝ) ^ 2) := by
      rw [div_le_iff₀ hp0]
      ring_nf
    have hprior (k : ℕ) :
        (((((p :: U.sort (· ≥ ·)).take (k + 1)).prod : ℕ) : ℝ)) *
          (((p :: U.sort (· ≥ ·)).getD (k + 1) 0 : ℝ) ^ 3) < D ↔
        ((((U.sort (· ≥ ·)).take k).prod : ℕ) : ℝ) *
          (((U.sort (· ≥ ·)).getD k 0 : ℝ) ^ 3) < D / (p : ℝ) := by
      rw [lt_div_iff₀ hp0]
      simp only [List.take_succ_cons, List.prod_cons, List.getD_cons_succ, Nat.cast_mul]
      ring_nf
    simp only [stop, hsort p U hpU hup, card_insert_of_notMem hpU, prod_insert hpU,
      Nat.cast_mul, show n + 2 - 1 = n + 1 by omega, show n + 1 - 1 = n by omega,
      List.getD_cons_succ, htop]
    constructor
    · rintro ⟨_, hc, hd, htests⟩
      have hfirst : pass p := by
        unfold pass
        by_cases he : (n + 2) % 2 = 0
        · exact Or.inl he
        · exact Or.inr (by
            have h := htests 0 (by omega) (by omega)
            simpa [List.getD_cons_zero] using h)
      refine ⟨hfirst, by omega, by omega, hd, ?_⟩
      intro k hk hpar
      exact (hprior k).mp (htests (k + 1) (by omega) (by omega))
    · rintro ⟨hfirst, _, hc, hd, htests⟩
      refine ⟨by omega, by omega, hd, ?_⟩
      intro k hk hpar
      cases k with
      | zero =>
        rcases hfirst with he | hc
        · omega
        · simpa [List.getD_cons_zero] using hc
      | succ k =>
        exact (hprior k).mpr (htests k (by omega) (by omega))
  have hweight (p : ℕ) (U : Finset ℕ) (hpU : p ∉ U) (hup : ∀ q ∈ U, q < p)
      (hc : U.card = n + 1) :
      weight S (insert p U) (n + 2) = g p * weight (smaller p) U (n + 1) := by
    let q := (U.sort (· ≥ ·)).getD n 0
    have hqn : n < (U.sort (· ≥ ·)).length := by simp [hc]
    have hq : q ∈ U := by
      dsimp [q]
      rw [List.getD_eq_getElem _ _ hqn]
      exact (Finset.mem_sort (· ≥ ·)).mp (List.getElem_mem hqn)
    have hfilter : (smaller p).filter (fun t => t < q) = S.filter (fun t => t < q) := by
      ext t
      simp only [smaller, mem_filter]
      exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, h.2.trans (hup q hq)⟩, h.2⟩⟩
    simp only [weight, hsort p U hpU hup, prod_insert hpU, show n + 2 - 1 = n + 1 by omega,
      show n + 1 - 1 = n by omega, List.getD_cons_succ]
    change _ = g p * ((∏ t ∈ U, g t) * ∏ t ∈ (smaller p).filter (fun t => t < q), (1 - g t))
    rw [hfilter]
    ring
  let A := (S.filter pass).sigma choices
  change (∑ T ∈ S.powerset.filter (fun T => stop T D (n + 2)), weight S T (n + 2)) =
    ∑ p ∈ S.filter pass, g p * ∑ U ∈ choices p, weight (smaller p) U (n + 1)
  trans ∑ x ∈ A, g x.1 * weight (smaller x.1) x.2 (n + 1)
  · symm
    have hm (x : Σ _ : ℕ, Finset ℕ) (hx : x ∈ A) :
        x.1 ∈ S ∧ pass x.1 ∧ x.2 ⊆ smaller x.1 ∧ stop x.2 (D / (x.1 : ℝ)) (n + 1) := by
      obtain ⟨hp, hU⟩ := mem_sigma.mp hx
      exact ⟨(mem_filter.mp hp).1, (mem_filter.mp hp).2,
        mem_powerset.mp (mem_filter.mp hU).1, (mem_filter.mp hU).2⟩
    have hlt (x : Σ _ : ℕ, Finset ℕ) (hx : x ∈ A) (q : ℕ) (hq : q ∈ x.2) : q < x.1 :=
      (mem_filter.mp ((hm x hx).2.2.1 hq)).2
    have hnmem (x : Σ _ : ℕ, Finset ℕ) (hx : x ∈ A) : x.1 ∉ x.2 :=
      fun h => (lt_irrefl _ (hlt x hx _ h))
    apply sum_bij (fun x _ => insert x.1 x.2)
    · intro x hx
      obtain ⟨hp, hpass, hsub, hU⟩ := hm x hx
      exact mem_filter.mpr ⟨mem_powerset.mpr (insert_subset_iff.mpr
        ⟨hp, hsub.trans (filter_subset _ _)⟩),
        (hstop x.1 x.2 hp (hnmem x hx) (hlt x hx)).mpr ⟨hpass, hU⟩⟩
    · rintro ⟨p, U⟩ hx ⟨q, V⟩ hy he
      have hs := congrArg (fun T : Finset ℕ => T.sort (· ≥ ·)) he
      rw [hsort p U (hnmem ⟨p, U⟩ hx) (hlt ⟨p, U⟩ hx),
        hsort q V (hnmem ⟨q, V⟩ hy) (hlt ⟨q, V⟩ hy)] at hs
      injection hs with hpq hsortEq
      subst q
      have hUV : U = V := by simpa using congrArg List.toFinset hsortEq
      subst V
      rfl
    · intro T hT
      obtain ⟨hsub, hT'⟩ := mem_filter.mp hT
      have hne : T.Nonempty := card_pos.mp (by have := hT'.2.1; omega)
      let p := T.max' hne
      let U := T.erase p
      have hpT : p ∈ T := max'_mem T hne
      have hp : p ∈ S := mem_powerset.mp hsub hpT
      have he : insert p U = T := insert_erase hpT
      have hpU : p ∉ U := notMem_erase _ _
      have hup (q : ℕ) (hq : q ∈ U) : q < p := by
        have hq' := mem_erase.mp hq
        exact lt_of_le_of_ne (le_max' T q hq'.2) hq'.1
      have hUS : U ⊆ smaller p := fun q hq =>
        mem_filter.mpr ⟨mem_powerset.mp hsub (mem_erase.mp hq).2, hup q hq⟩
      have hh := (hstop p U hp hpU hup).mp (he ▸ hT')
      exact ⟨⟨p, U⟩, mem_sigma.mpr
        ⟨mem_filter.mpr ⟨hp, hh.1⟩, mem_filter.mpr ⟨mem_powerset.mpr hUS, hh.2⟩⟩, he⟩
    · intro x hx
      exact (hweight x.1 x.2 (hnmem x hx) (hlt x hx) (hm x hx).2.2.2.2.1).symm
  · rw [show A = (S.filter pass).sigma choices from rfl, Finset.sum_sigma]
    apply sum_congr rfl
    intro p _
    change (∑ U ∈ choices p, g p * weight (smaller p) U (n + 1)) =
      g p * ∑ U ∈ choices p, weight (smaller p) U (n + 1)
    rw [mul_sum]

#print axioms stoppingTerm_recursion

/-- Higher odd stopping terms depend only on primes whose cubes are below the level.
This is the cutoff used in BJS v6 display 39. -/
theorem stoppingTerm_odd_restrict (S : Finset ℕ) (D : ℝ) (g : ℕ → ℝ) (n : ℕ)
    (hn : (n + 2) % 2 = 1) (hpos : ∀ p ∈ S, 0 < p) :
    stoppingTerm (S.filter (fun p : ℕ => (p : ℝ) ^ 3 < D)) D g (n + 2) =
      stoppingTerm S D g (n + 2) := by
  let R := S.filter (fun p : ℕ => (p : ℝ) ^ 3 < D)
  change stoppingTerm R D g (n + 2) = _
  have hR (p : ℕ) (hp : p ∈ R) : 0 < p := hpos p (mem_filter.mp hp).1
  rw [stoppingTerm_recursion R D g n hR, stoppingTerm_recursion S D g n hpos]
  simp only [hn, one_ne_zero, false_or]
  have hfilter : R.filter (fun p : ℕ => (p : ℝ) ^ 3 < D) = R := by
    exact filter_eq_self.mpr (fun p hp => (mem_filter.mp hp).2)
  rw [hfilter]
  apply sum_congr rfl
  intro p hp
  have hsmall : R.filter (fun q => q < p) = S.filter (fun q => q < p) := by
    ext q
    simp only [R, mem_filter]
    constructor
    · rintro ⟨⟨hq, _⟩, hqp⟩
      exact ⟨hq, hqp⟩
    · rintro ⟨hq, hqp⟩
      have hqcast : (q : ℝ) < p := by exact_mod_cast hqp
      have hcube := pow_lt_pow_left₀ hqcast (Nat.cast_nonneg q) (by norm_num : (3 : ℕ) ≠ 0)
      exact ⟨⟨hq, hcube.trans (mem_filter.mp hp).2⟩, hqp⟩
  rw [hsmall]

#print axioms stoppingTerm_odd_restrict

/-- The fixed endpoint hypothesis gives a smaller endpoint hypothesis with
the constant adjusted by the actual inverse Euler product of the removed tail. -/
theorem prefix_product_guard (S : Finset ℕ) (g : ℕ → ℝ) (z w K : ℝ)
    (hw : 1 < w) (hwz : w < z) (hg : ∀ p ∈ S, g p < 1)
    (hprod : ∀ u, 1 < u → u < z →
      ∏ p ∈ S.filter (fun p : ℕ => u ≤ (p : ℝ)), (1 - g p)⁻¹ ≤ K * (Real.log z / Real.log u)) :
    let A := ∏ p ∈ S.filter (fun p : ℕ => w ≤ (p : ℝ)), (1 - g p)⁻¹
    let C := K * (Real.log z / Real.log w) / A
    1 ≤ C ∧ ∀ u, 1 < u → u < w →
      ∏ p ∈ S.filter (fun p : ℕ => u ≤ (p : ℝ) ∧ (p : ℝ) < w), (1 - g p)⁻¹ ≤
        C * (Real.log w / Real.log u) := by
  dsimp only
  let A := ∏ p ∈ S.filter (fun p : ℕ => w ≤ (p : ℝ)), (1 - g p)⁻¹
  let C := K * (Real.log z / Real.log w) / A
  have hA : 0 < A := prod_pos (fun p hp => inv_pos.mpr (sub_pos.mpr (hg p (mem_filter.mp hp).1)))
  have hlogw := Real.log_pos hw
  change 1 ≤ C ∧ ∀ u, 1 < u → u < w → _
  refine ⟨(one_le_div hA).mpr (hprod w hw hwz), ?_⟩
  intro u hu huw
  have hlogu := Real.log_pos hu
  let T := S.filter (fun p : ℕ => u ≤ (p : ℝ))
  have hfirst : T.filter (fun p : ℕ => (p : ℝ) < w) =
      S.filter (fun p : ℕ => u ≤ (p : ℝ) ∧ (p : ℝ) < w) := by
    ext p
    simp only [T, mem_filter, and_assoc]
  have htail : T.filter (fun p : ℕ => ¬ (p : ℝ) < w) = S.filter (fun p : ℕ => w ≤ (p : ℝ)) := by
    ext p
    simp only [T, mem_filter, not_lt]
    exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, huw.le.trans h.2⟩, h.2⟩⟩
  have hsplit := prod_filter_mul_prod_filter_not T (fun p : ℕ => (p : ℝ) < w)
    (fun p => (1 - g p)⁻¹)
  rw [hfirst, htail] at hsplit
  change _ ≤ C * (Real.log w / Real.log u)
  calc
    _ = (∏ p ∈ T, (1 - g p)⁻¹) / A := by
      rw [← hsplit]
      exact (mul_div_cancel_right₀ _ hA.ne').symm
    _ ≤ (K * (Real.log z / Real.log u)) / A :=
      div_le_div_of_nonneg_right (hprod u hu (huw.trans hwz)) hA.le
    _ = _ := by
      dsimp [C]
      field_simp [hA.ne', hlogw.ne', hlogu.ne']

/-- The stopping term vanishes at the geometric endpoint of its finite domain. -/
theorem stoppingTerm_zero_of_level (S : Finset ℕ) (D z : ℝ) (g : ℕ → ℝ) (n : ℕ)
    (hz : 0 < z) (hSz : ∀ p ∈ S, (p : ℝ) < z) (hD : z ^ (n + 2) ≤ D) :
    stoppingTerm S D g n = 0 := by
  unfold stoppingTerm
  apply sum_eq_zero
  intro T hT
  obtain ⟨hsub, hn, hcard, hstop, _⟩ := mem_filter.mp hT
  have hTS := mem_powerset.mp hsub
  let q := (T.sort (· ≥ ·)).getD (n - 1) 0
  have hi : n - 1 < (T.sort (· ≥ ·)).length := by rw [length_sort, hcard]; omega
  have hq : q ∈ T := by
    dsimp [q]
    rw [List.getD_eq_getElem _ _ hi]
    exact (mem_sort (· ≥ ·)).mp (List.getElem_mem hi)
  have hprod : ((∏ p ∈ T, p : ℕ) : ℝ) ≤ z ^ n := by
    rw [Nat.cast_prod, ← hcard, ← prod_const]
    exact prod_le_prod₀ (fun p _ => Nat.cast_nonneg p) (fun p hp => (hSz p (hTS hp)).le)
  have hq2 : (q : ℝ) ^ 2 < z ^ 2 :=
    pow_lt_pow_left₀ (hSz q (hTS hq)) (Nat.cast_nonneg q) (by norm_num)
  have hcut : ((∏ p ∈ T, p : ℕ) : ℝ) * (q : ℝ) ^ 2 < z ^ (n + 2) := by
    rw [pow_add z n 2]
    exact (mul_le_mul_of_nonneg_right hprod (by positivity)).trans_lt
      (mul_lt_mul_of_pos_left hq2 (pow_pos hz n))
  exact False.elim (not_lt_of_ge (hD.trans hstop) hcut)

#print axioms prefix_product_guard
#print axioms stoppingTerm_zero_of_level

end LeanLab.BS2022GRH.RosserRecursion883
