import LeanLab.ExceptionalSet.KnapowskiSplit1129
import LeanLab.ExceptionalSet.KnapowskiDisplay72Base1150
import LeanLab.PNTSieve.MertensLower

/-!
Knapowski sections 7 and 8, the LEAF `leaf_knapowski_sections7to8_1129`,
split in three along the printed proof.

Source read on the rendered page images, pages 176 and 177: S. Knapowski, On
Linnik's theorem concerning exceptional L-zeros, Publ. Math. Debrecen 9 (1962)
168 to 178, https://publi.math.unideb.hu/paper/2861 .

Printed steps.
* Page 176, display (7.1): one may assume `1 - p^(-m δ₁) ≤ exp (- c₃₄ λ)` for
  `p^m ≤ (kU)^c₃₂`, since otherwise (2.1) holds at once.
* Page 176, unnumbered display after (7.1): the part of the sum (6.4) with
  `χ₁(p^m) = -1` is below `c₃₅ exp (- c₃₄ λ)`. This uses a bound for the sum
  of `1/p` over `(kU)^c₃₁ ≤ p ≤ (kU)^c₃₂`, a Mertens type estimate.
* Page 176, display (7.2): hence the sum of `1/p^m` over the prime powers with
  `χ₁(p^m) = 1` in the same range exceeds `exp (- c₃₆ λ)`.
* Page 176 bottom and page 177 display (7.3): with `S` the sum of `a_n / n`
  over `n ≤ (kU)^2`, `a_n` the sum of `χ₁(d)` over `d ∣ n`, a counting argument
  and the divisor sum formula cited to Prachar page 362 give
  `L(1, χ₁) + 1/(kU) > S exp (- c₃₈ λ) / log kU`.
* Page 177, section 8, displays (8.1) and (8.2): a Mellin integral of
  `Γ(s - β₁) ζ(s) L(s, χ₁)` moved from `σ = 2` to `σ = -1/2` gives
  `S > c₄₁ L(1, χ₁) / δ₁ - c₄₂ / (kU)^(1/2)`, then (7.3) and (1.4)' give (2.1).

So the second half is NOT free of complex analysis: (8.1) is a contour shift
and the formula before (7.3) is the hyperbola method for `ζ(s) L(s, χ₁)`.

Contents.
* `posPrimePowSum1129`: the sum of display (7.2).
* `display71_dichotomy1129`, PROVED: the printed argument for (7.1).
* `leaf_knapowski_c35_1129`, LEAF MEDIUM: the constant `c₃₅` on page 176, a
  Mertens type bound for the sum of `1/n` over prime powers `X^a ≤ n ≤ X^b`.
* `leaf_knapowski_ramified_1129`, LEAF EASY: the prime powers with
  `χ₁(p^m) = 0` contribute at most `X^(-5)`. A repair step, not in the print.
* `Display72_1129` and `display72_of_pieces1129`, PROVED from those two and the
  lab's (1.4)', `page_real_zero_lower1129`: (6.4) gives (2.1) or (7.2).
* `leaf_knapowski_display72_to_21_1129`, LEAF HARD: (7.2) gives (2.1).
* `knapowski_sections7to8_of_pieces1129`, PROVED: its conclusion is `type_of%`
  of the parent LEAF, so the three pieces are shown sufficient.

The QUESTION of the parent notes, the prime powers with `χ₁(p^m) = 0`: the
print omits them. The parent LEAF as stated in Lean is still TRUE and needs no
new hypothesis, because it has `X ≥ m` and the lab has (1.4)'. The compiled
proof `display72_of_pieces1129` handles them as in NOTE A, CONDITIONAL ON the
bound `leaf_knapowski_ramified_1129`.

NOTE A, on `Display72_1129` and its proof. The Lean proof has three cases.
1. The printed one: (7.1) fails, so `exp (- c₃₄ λ) < b δ₁ log X`, which is
   (2.1). Here `c₃₄ = c + log (4 c₃₅ + 4) / c₈`.
2. Not printed: the prime powers with `χ₁(p^m) = 0`, that is `p ∣ m`. There are
   at most `log m / log 2` such primes and each contributes at most `2 / X^a`,
   so their part of (6.4) is at most `2 log X / (X^a log 2) ≤ X^(-5)` for
   `X ≥ 4`, as `a ≥ 6`. If `X^(-5)` exceeds a quarter of `exp (- c λ)` then
   `(c₅ / 4) exp (- c λ) < c₅ / X ≤ δ₁ ≤ δ₁ log X` by (1.4)', which is (2.1).
3. Otherwise the part with `χ₁ = -1` is at most `c₃₅ exp (- c₃₄ λ)`, a quarter
   of `exp (- c λ)` by the choice of `c₃₄` and `λ ≥ c₈`, the part with `χ₁ = 0`
   is at most another quarter, and the part with `χ₁ = 1`, each term at most
   `2 / p^m`, gives (7.2) with `c₃₆ = c + log 4 / c₈`.

NOTE B, on `leaf_knapowski_display72_to_21_1129`.
Printed route: with `a_n` the sum of `χ₁(d)` over `d ∣ n` and `S` the sum of
`a_n / n` over `n ≤ X^2`, the counting argument on page 176 and the divisor sum
formula cited to Prachar page 362 give (7.3); the Mellin integral of
`Γ(s - β₁) ζ(s) L(s, χ₁)` gives (8.1), and with (8.2)
`S > c₄₁ L(1, χ₁) / δ₁ - c₄₂ / X^(1/2)`. The print needs `δ₁ log X` small
there; when it is not small (2.1) is immediate, and this covers `β₁ ≤ 0` too.

AI wrote the Lean code. Binary Goldbach is open.
-/

namespace LeanLab.ExceptionalSet.UpJ200.KnapowskiSections78_1129

open Real Finset DirichletCharacter
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSplit1129

open scoped Classical in
/-- The prime power sum of Knapowski display (7.2), page 176: the sum of `1/n`
over the prime powers `n = p^j` with `X^a ≤ n ≤ X^b` and `χ₁(n) = 1`.
AI wrote the Lean code. Binary Goldbach is open. -/
noncomputable def posPrimePowSum1129 {m : ℕ} (χ₁ : DirichletCharacter ℂ m)
    (a b X : ℝ) : ℝ :=
  ∑ n ∈ (Finset.Icc ⌈X ^ a⌉₊ ⌊X ^ b⌋₊).filter
      (fun n : ℕ => IsPrimePow n ∧ χ₁ ((n : ℕ) : ZMod m) = 1),
    1 / (n : ℝ)

/-- Knapowski 1962 page 176, display (7.1) and the three lines after it: either
`E < b δ log X`, which with `E = exp (- c₃₄ λ)` is (2.1), or
`1 - n^(-δ) ≤ E` for every `n ≤ X^b`, which is (7.1). PROVED.
AI wrote the Lean code. Binary Goldbach is open. -/
theorem display71_dichotomy1129 {δ b X E : ℝ} (hδ : 0 ≤ δ) (hX : 1 ≤ X) :
    E < b * δ * Real.log X ∨
      ∀ n : ℕ, 1 ≤ n → (n : ℝ) ≤ X ^ b → 1 - (n : ℝ) ^ (-δ) ≤ E := by
  by_cases h : E < b * δ * Real.log X
  · exact Or.inl h
  · right
    intro n hn hnX
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    have hX0 : (0 : ℝ) < X := by linarith
    have h1 : Real.log n ≤ b * Real.log X := by
      have := Real.log_le_log hn0 hnX
      rwa [Real.log_rpow hX0] at this
    have h2 : (n : ℝ) ^ (-δ) = Real.exp (Real.log n * (-δ)) :=
      Real.rpow_def_of_pos hn0 _
    have h3 : Real.log n * (-δ) + 1 ≤ Real.exp (Real.log n * (-δ)) :=
      Real.add_one_le_exp _
    have h4 : Real.log n * δ ≤ b * Real.log X * δ :=
      mul_le_mul_of_nonneg_right h1 hδ
    rw [h2]
    nlinarith [not_lt.mp h]


/-- `Σ 1/p^2 ≤ 1` over a finset of primes, by comparison with the telescoping
`1/(n(n-1)) = 1/(n-1) - 1/n`. -/
private lemma sum_inv_sq_primes_le_one (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) :
    ∑ p ∈ P, 1 / (p : ℝ) ^ 2 ≤ 1 := by
  have htel : ∀ N : ℕ, ∑ n ∈ Finset.range (N + 2),
      (1:ℝ) / ((n:ℝ) * ((n:ℝ) - 1)) = 1 - 1/((N:ℝ) + 1) := by
    intro N
    induction N with
    | zero => norm_num
    | succ M ih =>
      rw [show M + 1 + 2 = (M + 2) + 1 by ring, Finset.sum_range_succ, ih]
      push_cast
      have hkey : (1:ℝ)/((M:ℝ)+1) - 1/((M:ℝ)+2) = 1/(((M:ℝ)+2)*((M:ℝ)+1)) := by
        have h1 : ((M:ℝ)+1) ≠ 0 := by positivity
        have h2 : ((M:ℝ)+2) ≠ 0 := by positivity
        field_simp
        ring
      have e1 : ((M:ℝ)+2-1) = (M:ℝ)+1 := by ring
      have e2 : ((M:ℝ)+1+1) = (M:ℝ)+2 := by ring
      rw [e1, e2, ← hkey]
      ring
  have hterm : ∀ p ∈ P, 1 / (p : ℝ) ^ 2 ≤ 1 / ((p:ℝ) * ((p:ℝ) - 1)) := by
    intro p hp
    have hp2 : (2:ℝ) ≤ (p:ℝ) := by exact_mod_cast (hP p hp).two_le
    have h0 : (0:ℝ) < (p:ℝ) * ((p:ℝ) - 1) := by nlinarith
    have hle : (p:ℝ) * ((p:ℝ) - 1) ≤ (p:ℝ)^2 := by nlinarith
    have := one_div_le_one_div_of_le h0 hle
    simpa using this
  set N : ℕ := P.sup id with hN
  have hnonneg : ∀ n ∈ Finset.range (N + 3), n ∉ P →
      (0:ℝ) ≤ 1 / ((n:ℝ) * ((n:ℝ) - 1)) := by
    intro n _ _
    rcases Nat.eq_zero_or_pos n with h | h
    · subst h; norm_num
    · rcases Nat.eq_or_lt_of_le (Nat.one_le_iff_ne_zero.mpr (by omega : n ≠ 0)) with h1 | h1
      · subst h1; norm_num
      · have h2 : (2:ℝ) ≤ (n:ℝ) := by exact_mod_cast h1
        have : (0:ℝ) < (n:ℝ) * ((n:ℝ) - 1) := by nlinarith
        positivity
  have hsub : P ⊆ Finset.range (N + 3) := by
    intro p hp
    have h1 : p ≤ N := by
      have := Finset.le_sup (f := id) hp
      simpa [hN] using this
    simp only [Finset.mem_range]
    omega
  calc ∑ p ∈ P, 1 / (p : ℝ) ^ 2
      ≤ ∑ p ∈ P, 1 / ((p:ℝ) * ((p:ℝ) - 1)) := Finset.sum_le_sum hterm
    _ ≤ ∑ p ∈ Finset.range (N + 3), 1 / ((p:ℝ) * ((p:ℝ) - 1)) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub hnonneg
    _ ≤ 1 := by
        have h2N : N + 3 = (N + 1) + 2 := by ring
        rw [h2N, htel (N + 1)]
        have hpos : (0:ℝ) < 1/((N : ℝ) + 1 + 1) := by positivity
        push_cast
        linarith

private lemma sum_half_pow_le_two (K : Finset ℕ) :
    ∑ k ∈ K, (1/2:ℝ)^k ≤ 2 := by
  have hsum : Summable (fun k : ℕ => (1/2:ℝ)^k) :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  have h1 : ∑ k ∈ K, (1/2:ℝ)^k ≤ ∑' k, (1/2:ℝ)^k :=
    hsum.sum_le_tsum K (fun k _ => by positivity)
  have h2 : (∑' k : ℕ, (1/2:ℝ)^k) = 2 := by
    rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
    norm_num
  linarith

private lemma four_half_pow_mul {p : ℝ} (hp : 2 ≤ p) {k : ℕ} (hk : 1 ≤ k) :
    (1:ℝ) ≤ 4 * (1/2)^k * p^(k-1) := by
  have hpk : (1:ℝ) ≤ (p/2)^(k-1) := one_le_pow₀ (by linarith)
  have hm : (1/2 : ℝ)^(k-1) * p^(k-1) = (p/2)^(k-1) := by
    rw [← mul_pow]; ring_nf
  have key : 4 * (1/2:ℝ)^k * p^(k-1) = 2 * ((1/2:ℝ)^(k-1) * p^(k-1)) := by
    have hk2 : (1/2:ℝ)^k = (1/2)^(k-1) * (1/2) := by
      conv_lhs => rw [show k = (k-1)+1 by omega]
      rw [pow_succ]
    rw [hk2]
    ring
  rw [key, hm]
  linarith

private lemma inv_pow_le_four {p : ℝ} (hp : 2 ≤ p) {k : ℕ} (hk : 1 ≤ k) :
    1 / p^(k+1) ≤ 4 * (1 / p^2) * (1/2)^k := by
  have hp0 : (0:ℝ) < p := by linarith
  have hpos : (0:ℝ) < p^(k+1) := pow_pos hp0 _
  rw [div_le_iff₀ hpos]
  have hsplit : p^(k+1) = p^2 * p^(k-1) := by
    have : k + 1 = 2 + (k-1) := by omega
    rw [this, pow_add]
  have h1 : (1:ℝ) ≤ 4 * (1/2)^k * p^(k-1) := four_half_pow_mul hp hk
  have h2 : 4 * (1/p^2) * (1/2)^k * p^(k+1) = 4 * (1/2)^k * p^(k-1) := by
    rw [hsplit]
    field_simp
  rw [h2]
  linarith

private lemma sum_primePow_eq {S : Finset ℕ} (hS : ∀ n ∈ S, IsPrimePow n) (F : ℕ → ℝ) :
    ∃ T : Finset (ℕ × ℕ), (∑ n ∈ S, F n) = ∑ x ∈ T, F (x.1 ^ (x.2+1))
      ∧ ∀ x ∈ T, x.1.Prime ∧ x.1 ^ (x.2+1) ∈ S := by
  classical
  set g : {n // n ∈ S} → Nat.Primes × ℕ :=
    fun n => Nat.Primes.prodNatEquiv.symm ⟨n.val, hS n.val n.property⟩ with hg
  have hgoal : ∀ n : {n // n ∈ S}, (g n).1.val ^ ((g n).2 + 1) = n.val := by
    intro n
    have h2 : (↑(Nat.Primes.prodNatEquiv (g n)) : ℕ) = (g n).1.val ^ ((g n).2 + 1) :=
      Nat.Primes.coe_prodNatEquiv_apply (g n).1 (g n).2
    have h3 : (↑(Nat.Primes.prodNatEquiv (g n)) : ℕ) = n.val := by
      have h4 : Nat.Primes.prodNatEquiv (g n) = ⟨n.val, hS n.val n.property⟩ :=
        Equiv.apply_symm_apply _ _
      rw [h4]
    rw [h3] at h2
    exact h2.symm
  set g' : {n // n ∈ S} → ℕ × ℕ := fun n => ((g n).1.val, (g n).2) with hg'
  have hinj : Set.InjOn g' ↑S.attach := by
    intro x _ y _ hxy
    have hxy' : ((g x).1.val, (g x).2) = ((g y).1.val, (g y).2) := by
      simpa [hg'] using hxy
    have h1 : (g x).1.val = (g y).1.val := congrArg (fun t : ℕ × ℕ => t.1) hxy'
    have h2 : (g x).2 = (g y).2 := congrArg (fun t : ℕ × ℕ => t.2) hxy'
    have h3 : (g x).1 = (g y).1 := Nat.Primes.coe_nat_injective h1
    have h4 : g x = g y := Prod.ext h3 h2
    have h5 : Nat.Primes.prodNatEquiv (g x) = Nat.Primes.prodNatEquiv (g y) := by rw [h4]
    have h6 : (⟨x.val, hS x.val x.property⟩ : {n // IsPrimePow n}) = ⟨y.val, hS y.val y.property⟩ := by
      rw [← Equiv.apply_symm_apply Nat.Primes.prodNatEquiv ⟨x.val, hS x.val x.property⟩,
        ← Equiv.apply_symm_apply Nat.Primes.prodNatEquiv ⟨y.val, hS y.val y.property⟩]
      exact h5
    exact Subtype.ext (congrArg (fun t : {n // IsPrimePow n} => t.val) h6)
  refine ⟨S.attach.image g', ?_, ?_⟩
  · have himg : ∑ x ∈ S.attach.image g', F (x.1 ^ (x.2+1))
        = ∑ n ∈ S.attach, F ((g' n).1 ^ ((g' n).2+1)) := Finset.sum_image hinj
    rw [himg, show ∑ n ∈ S.attach, F ((g' n).1 ^ ((g' n).2+1)) = ∑ n ∈ S.attach, F n.val from
      Finset.sum_congr rfl (fun n _ => by rw [hg']; exact congrArg F (hgoal n))]
    exact (Finset.sum_attach S F).symm
  · intro x hx
    rw [Finset.mem_image] at hx
    obtain ⟨n, -, rfl⟩ := hx
    refine ⟨(g n).1.property, ?_⟩
    rw [hg']
    exact (hgoal n).symm ▸ n.property

private lemma prod_primes_dvd {m : ℕ} (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime ∧ p ∣ m) :
    (∏ p ∈ P, p) ∣ m := by
  classical
  induction P using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have hs : ∀ p ∈ s, p.Prime ∧ p ∣ m := fun p hp => hP p (Finset.mem_insert_of_mem hp)
    have h1 := ih hs
    have ha' : a ∣ m := (hP a (Finset.mem_insert_self a s)).2
    have hp : a.Prime := (hP a (Finset.mem_insert_self a s)).1
    have hcop : Nat.Coprime a (∏ p ∈ s, p) := by
      apply Nat.Coprime.prod_right
      intro p hp'
      have hne : a ≠ p := by
        intro h
        exact ha (h ▸ hp')
      exact (Nat.coprime_primes hp (hs p hp').1).mpr hne
    exact Nat.Coprime.mul_dvd_of_dvd_of_dvd hcop ha' h1

private lemma card_primes_le {m : ℕ} (hm : m ≠ 0) (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime ∧ p ∣ m) : (P.card : ℝ) ≤ 2 * Real.log (m : ℝ) := by
  have h1 : (2:ℕ)^P.card ≤ ∏ p ∈ P, p := by
    rw [← Finset.prod_const]
    exact Finset.prod_le_prod (fun p hp => (hP p hp).1.two_le)
  have h2 : (∏ p ∈ P, p) ∣ m := prod_primes_dvd P hP
  have h3 : (2:ℕ)^P.card ≤ m := h1.trans (Nat.le_of_dvd (Nat.pos_of_ne_zero hm) h2)
  have h4 : ((2:ℝ)^P.card) ≤ (m:ℝ) := by exact_mod_cast h3
  have hlog2 : (0:ℝ) < Real.log 2 := Real.log_pos one_lt_two
  have h5 : (P.card : ℝ) * Real.log 2 ≤ Real.log (m:ℝ) := by
    have hpos : (0:ℝ) < (2:ℝ)^P.card := by positivity
    have := Real.log_le_log hpos h4
    rwa [Real.log_pow] at this
  have h6 : (P.card : ℝ) ≤ 1 / Real.log 2 * Real.log (m:ℝ) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hlog2]; linarith
  have h7 : (1:ℝ) / Real.log 2 ≤ 2 := by
    rw [div_le_iff₀ hlog2]; nlinarith [Real.log_two_gt_d9]
  have h8 : (0:ℝ) ≤ Real.log (m:ℝ) := by
    apply Real.log_nonneg
    have : 0 < m := Nat.pos_of_ne_zero hm
    exact_mod_cast this
  nlinarith

private lemma geom_tail_half {A : ℕ} {J : Finset ℕ} (hJ : ∀ j ∈ J, A < j) :
    ∑ j ∈ J, ((1/2:ℝ))^j ≤ (1/2)^A := by
  have hinj : Set.InjOn (fun j => j - (A+1)) ↑J := by
    intro a ha b hb hab
    have h1 : A + 1 ≤ a := by have := hJ a ha; omega
    have h2 : A + 1 ≤ b := by have := hJ b hb; omega
    have hab' : a - (A+1) = b - (A+1) := hab
    omega
  have h1 : ∑ j ∈ J, ((1/2:ℝ))^j
      = (1/2)^(A+1) * ∑ t ∈ J.image (fun j => j - (A+1)), (1/2)^t := by
    rw [Finset.mul_sum,
      Finset.sum_image (f := fun t => (1/2:ℝ)^(A+1) * (1/2)^t) (g := fun j => j - (A+1)) hinj]
    refine Finset.sum_congr rfl (fun j hj => ?_)
    have h2 : A + 1 ≤ j := by have := hJ j hj; omega
    conv_lhs => rw [show j = (A+1) + (j - (A+1)) by omega]
    rw [pow_add]
  rw [h1]
  have h2 : ∑ t ∈ J.image (fun j => j - (A+1)), ((1/2:ℝ))^t ≤ 2 := sum_half_pow_le_two _
  have h3 : (0:ℝ) < (1/2:ℝ)^A := by positivity
  have h5 : ((1/2:ℝ))^(A+1) * 2 = ((1/2:ℝ))^A := by
    rw [pow_succ]; ring
  have h4 : (0:ℝ) ≤ (1/2:ℝ)^(A+1) := by positivity
  nlinarith

/-- LEAF: Knapowski 1962 page 176, the unnumbered display between (7.1) and
(7.2), its last inequality `< c₃₅`. Class MEDIUM. The sum of `1/n` over the
prime powers `X^a ≤ n ≤ X^b` is bounded by a constant depending on `a` and `b`
only. In the print: the sum of `1/p` over the primes of the range, a Mertens
type bound, plus the sum of `1/p^m` over all `p` and `m ≥ 2`.
AI wrote the Lean code. Binary Goldbach is open. -/
theorem leaf_knapowski_c35_1129 : ∀ a b : ℝ, 6 ≤ a → a ≤ b →
    ∃ C K : ℝ, 0 < C ∧ ∀ X : ℝ, K ≤ X →
      ∑ n ∈ (Finset.Icc ⌈X ^ a⌉₊ ⌊X ^ b⌋₊).filter IsPrimePow, 1 / (n : ℝ) ≤ C := by
  intro a b ha hab
  have ham1 : (0:ℝ) < a - 1 := by linarith
  have hC0 : (0:ℝ) < (b - a + 1)/(a - 1) + 15/(a - 1) + 10 := by
    have h1 : 0 ≤ (b - a + 1)/(a - 1) := div_nonneg (by linarith) ham1.le
    have h2 : 0 ≤ 15/(a - 1) := by positivity
    linarith
  refine ⟨(b - a + 1)/(a - 1) + 15/(a - 1) + 10, 100, hC0, ?_⟩
  intro X hX
  classical
  have hX2 : (2:ℝ) ≤ X := by linarith
  have hX1 : (1:ℝ) ≤ X := by linarith
  have hX0 : (0:ℝ) < X := by linarith
  have hlogX : 1 ≤ Real.log X := by
    rw [Real.le_log_iff_exp_le hX0]
    linarith [Real.exp_one_lt_d9]
  set A : ℕ := ⌈X ^ a⌉₊ with hAdef
  set B : ℕ := ⌊X ^ b⌋₊ with hBdef
  set S : Finset ℕ := (Finset.Icc A B).filter IsPrimePow with hSdef
  have hAceil : X ^ a ≤ (A:ℝ) := Nat.le_ceil (X ^ a)
  have hAceil2 : (A:ℝ) < X ^ a + 1 := Nat.ceil_lt_add_one (by positivity)
  have hBfloor : (B:ℝ) ≤ X ^ b := Nat.floor_le (by positivity)
  have hrp : X ^ a = X ^ (a-1) * X := by
    conv_lhs => rw [show a = (a-1) + 1 by ring]
    rw [Real.rpow_add hX0, Real.rpow_one]
  have hXa1 : (1:ℝ) ≤ X ^ (a-1) := Real.one_le_rpow hX1 (by linarith)
  have hA1ge : X ^ (a-1) ≤ (A:ℝ) - 1 := by
    have h1 : X^(a-1) ≤ X^a - 1 := by rw [hrp]; nlinarith
    linarith
  have hA3 : (3:ℝ) ≤ (A:ℝ) := by
    have h2 : X^(5:ℝ) ≤ X^(a-1) := Real.rpow_le_rpow_of_exponent_le hX1 (by linarith)
    have h3 : (100:ℝ)^(5:ℝ) ≤ X^(5:ℝ) := Real.rpow_le_rpow (by norm_num) hX (by norm_num)
    have h4 : (100:ℝ)^(5:ℝ) = 100^5 := Real.rpow_natCast (100 : ℝ) 5
    have h5 : (3:ℝ) ≤ (100:ℝ)^5 := by norm_num
    rw [h4] at h3
    linarith
  have hlogy : (a-1) * Real.log X ≤ Real.log ((A:ℝ) - 1) := by
    have hp : (0:ℝ) < X ^ (a-1) := Real.rpow_pos_of_pos hX0 _
    have := Real.log_le_log hp hA1ge
    rwa [Real.log_rpow hX0] at this
  have hymin : 2 ≤ A - 1 := by
    have h2 : 3 ≤ A := by
      have h3 : (3:ℝ) ≤ (A:ℝ) := hA3
      exact_mod_cast h3
    omega
  have hnotmem : ∀ n ∈ (S: Finset ℕ), IsPrimePow n := fun n hn => (Finset.mem_filter.mp hn).2
  have hSrange : ∀ n ∈ (S: Finset ℕ), A ≤ n ∧ n ≤ B := fun n hn => by
    have := (Finset.mem_filter.mp hn).1
    simpa using this
  have hAB : A - 1 ≤ B := by
    have h1 : (A:ℝ) - 1 ≤ X ^ a := by linarith
    have h2 : A - 1 ≤ ⌊X ^ a⌋₊ := by
      rw [Nat.le_floor_iff (by positivity)]
      have hcast : ((A - 1 : ℕ) : ℝ) = (A:ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ A)]
        norm_num
      rw [hcast]
      linarith
    have h3 : ⌊X ^ a⌋₊ ≤ ⌊X ^ b⌋₊ := Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le hX1 hab)
    rw [hBdef]
    omega
  obtain ⟨T, hTsum, hTpair⟩ := sum_primePow_eq (S := S) hnotmem (fun n => 1/(n:ℝ))
  have hsum1 : ∑ n ∈ S, (1:ℝ)/(n:ℝ) = ∑ x ∈ T, 1/((x.1 : ℝ)^(x.2+1)) := by
    rw [hTsum]
    exact Finset.sum_congr rfl (fun x _ => by rw [Nat.cast_pow])
  set T0 : Finset (ℕ × ℕ) := T.filter (fun x => x.2 = 0) with hT0def
  set T1 : Finset (ℕ × ℕ) := T.filter (fun x => ¬ x.2 = 0) with hT1def
  have hsplit : ∑ x ∈ T0, 1/((x.1 : ℝ)^(x.2+1)) + ∑ x ∈ T1, 1/((x.1 : ℝ)^(x.2+1))
      = ∑ x ∈ T, 1/((x.1 : ℝ)^(x.2+1)) := by
    rw [hT0def, hT1def]
    exact Finset.sum_filter_add_sum_filter_not T (fun x => x.2 = 0) _
  -- PART 1: composite prime powers
  have hpart1 : ∑ x ∈ T1, 1/((x.1 : ℝ)^(x.2+1)) ≤ 8 := by
    have hpt : ∀ x ∈ T1, 1/((x.1 : ℝ)^(x.2+1)) ≤ 4 * (1/(x.1:ℝ)^2) * (1/2)^x.2 := by
      intro x hx
      have hk1 : 1 ≤ x.2 := by
        have h := (Finset.mem_filter.mp hx).2
        omega
      have hp2 : (2:ℝ) ≤ (x.1:ℝ) := by
        have := (hTpair x (Finset.mem_filter.mp hx).1).1.two_le
        exact_mod_cast this
      exact inv_pow_le_four hp2 hk1
    have hsum_le : ∑ x ∈ T1, 4 * (1/(x.1:ℝ)^2) * (1/2)^x.2
        ≤ ∑ x ∈ (T1.image Prod.fst) ×ˢ (T1.image Prod.snd), 4 * (1/(x.1:ℝ)^2) * (1/2)^x.2 := by
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro x hx
        exact Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ hx, Finset.mem_image_of_mem _ hx⟩
      · intro x _ _; positivity
    have hprod : ∑ x ∈ (T1.image Prod.fst) ×ˢ (T1.image Prod.snd), 4 * (1/(x.1:ℝ)^2) * (1/2)^x.2
        = 4 * (∑ p ∈ T1.image Prod.fst, 1/(p:ℝ)^2) * (∑ k ∈ T1.image Prod.snd, (1/2:ℝ)^k) := by
      rw [Finset.sum_product]
      have hinner : ∀ p ∈ T1.image Prod.fst,
          (∑ k ∈ T1.image Prod.snd, 4 * (1/((p,k).1:ℝ)^2) * (1/2)^(p,k).2)
            = 4 * (1/(p:ℝ)^2) * (∑ k ∈ T1.image Prod.snd, (1/2:ℝ)^k) := by
        intro p _
        rw [Finset.mul_sum]
      rw [Finset.sum_congr rfl hinner]
      rw [← Finset.sum_mul]
      conv_rhs => rw [show (4:ℝ) * (∑ p ∈ T1.image Prod.fst, 1/(p:ℝ)^2)
          = ∑ p ∈ T1.image Prod.fst, 4 * (1/(p:ℝ)^2) from by rw [Finset.mul_sum]]
    have hpbound : ∑ p ∈ T1.image Prod.fst, (1:ℝ)/(p:ℝ)^2 ≤ 1 := by
      apply sum_inv_sq_primes_le_one
      intro p hp
      rw [Finset.mem_image] at hp
      obtain ⟨x, hx, rfl⟩ := hp
      exact (hTpair x (Finset.mem_filter.mp hx).1).1
    have hkbound : ∑ k ∈ T1.image Prod.snd, (1/2:ℝ)^k ≤ 2 := sum_half_pow_le_two _
    calc ∑ x ∈ T1, 1/((x.1 : ℝ)^(x.2+1))
        ≤ ∑ x ∈ T1, 4 * (1/(x.1:ℝ)^2) * (1/2)^x.2 := Finset.sum_le_sum hpt
      _ ≤ ∑ x ∈ (T1.image Prod.fst) ×ˢ (T1.image Prod.snd), 4 * (1/(x.1:ℝ)^2) * (1/2)^x.2 := hsum_le
      _ = 4 * (∑ p ∈ T1.image Prod.fst, 1/(p:ℝ)^2) * (∑ k ∈ T1.image Prod.snd, (1/2:ℝ)^k) := hprod
      _ ≤ 4 * 1 * 2 := by
          apply mul_le_mul (mul_le_mul_of_nonneg_left hpbound (by norm_num)) hkbound (by positivity)
          nlinarith
      _ = 8 := by norm_num
  -- PART 0: primes
  have hpart0 : ∑ x ∈ T0, 1/((x.1 : ℝ)^(x.2+1))
      ≤ (Real.log (B:ℝ) - Real.log ((A:ℝ) - 1) + 14) / Real.log ((A:ℝ) - 1) := by
    have hT0eq : ∑ x ∈ T0, 1/((x.1 : ℝ)^(x.2+1)) = ∑ p ∈ T0.image Prod.fst, (1:ℝ)/(p:ℝ) := by
      have hinj0 : Set.InjOn (Prod.fst : ℕ × ℕ → ℕ) ↑T0 := by
        intro x hx y hy hxy
        have h1 : x.2 = 0 := (Finset.mem_filter.mp hx).2
        have h2 : y.2 = 0 := (Finset.mem_filter.mp hy).2
        exact Prod.ext hxy (by rw [h1, h2])
      refine Eq.trans ?_ (Finset.sum_image (f := fun p : ℕ => (1:ℝ)/(p:ℝ)) (g := Prod.fst) hinj0).symm
      refine Finset.sum_congr rfl (fun x hx => ?_)
      have h2 : x.2 = 0 := (Finset.mem_filter.mp hx).2
      have heq : ((x.1 : ℝ)^(x.2+1)) = (x.1 : ℝ) := by
        rw [h2]; simp
      rw [heq]
    rw [hT0eq]
    have hsub : T0.image Prod.fst ⊆ (Finset.Ioc (A-1) B).filter Nat.Prime := by
      intro q hq
      rw [Finset.mem_image] at hq
      obtain ⟨x, hx0, rfl⟩ := hq
      have hxT : x ∈ T := (Finset.mem_filter.mp hx0).1
      obtain ⟨hpq, hmem⟩ := hTpair x hxT
      obtain ⟨h1, h2⟩ := hSrange _ hmem
      have h20 : x.2 = 0 := (Finset.mem_filter.mp hx0).2
      have hval : x.1 ^ (x.2+1) = x.1 := by rw [h20]; simp
      have h2' : x.1 ≤ B := by rw [← hval]; exact h2
      rw [Finset.mem_filter, Finset.mem_Ioc]
      refine ⟨⟨?_, h2'⟩, hpq⟩
      omega
    calc ∑ p ∈ T0.image Prod.fst, (1:ℝ)/(p:ℝ)
        ≤ ∑ q ∈ (Finset.Ioc (A-1) B).filter Nat.Prime, (1:ℝ)/(q:ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun q _ _ => by positivity)
      _ ≤ (Real.log (B:ℝ) - Real.log ((A-1:ℕ):ℝ) + 14) / Real.log ((A-1:ℕ):ℝ) :=
          LeanLab.PNTSieve.Mertens.sum_inv_primes_block (A-1) B hymin hAB
      _ = (Real.log (B:ℝ) - Real.log ((A:ℝ) - 1) + 14) / Real.log ((A:ℝ) - 1) := by
          have hcast : ((A - 1 : ℕ) : ℝ) = (A:ℝ) - 1 := by
            rw [Nat.cast_sub (by omega : 1 ≤ A)]
            norm_num
          rw [hcast]
  have hlogbound : (Real.log (B:ℝ) - Real.log ((A:ℝ) - 1) + 14) / Real.log ((A:ℝ) - 1)
      ≤ (b - a + 1)/(a - 1) + 15/(a - 1) + 10 - 8 := by
    have hBpos : (0:ℝ) < (B:ℝ) := by
      have hA2 : 2 ≤ A := by
        have h2 : (2:ℝ) ≤ (A:ℝ) := by linarith
        exact_mod_cast h2
      have h3 : 1 ≤ B := by omega
      exact_mod_cast h3
    have hlogB : Real.log (B:ℝ) ≤ b * Real.log X := by
      have := Real.log_le_log hBpos hBfloor
      rwa [Real.log_rpow hX0] at this
    have hden : (0:ℝ) < Real.log ((A:ℝ) - 1) := by
      have h6 : (100:ℝ)^(5:ℝ) = 100^5 := Real.rpow_natCast (100 : ℝ) 5
      have h7 : (1:ℝ) < (100:ℝ)^(5:ℝ) := by rw [h6]; norm_num
      have h3 : (100:ℝ)^(5:ℝ) ≤ X^(a-1) := by
        have h4 : X^(5:ℝ) ≤ X^(a-1) := Real.rpow_le_rpow_of_exponent_le hX1 (by linarith)
        have h5 : (100:ℝ)^(5:ℝ) ≤ X^(5:ℝ) := Real.rpow_le_rpow (by norm_num) hX (by norm_num)
        rw [h6] at h5
        linarith
      have h8 : (1:ℝ) < X^(a-1) := lt_of_lt_of_le h7 h3
      exact Real.log_pos (lt_of_lt_of_le h8 hA1ge)
    rw [div_le_iff₀ hden]
    have key : ((b - a + 1)/(a - 1) + 15/(a - 1) + 10 - 8) * ((a-1) * Real.log X)
        = ((b - a + 1) + 15 + 2 * (a - 1)) * Real.log X := by
      field_simp
      ring
    have hden2 : (a-1) * Real.log X ≤ Real.log ((A:ℝ) - 1) := hlogy
    have ht : (1:ℝ) ≤ Real.log X := hlogX
    have hnum : Real.log (B:ℝ) - Real.log ((A:ℝ)-1) + 14
        ≤ (b - a + 1) * Real.log X + 14 := by linarith
    have hstep : (b - a + 1) * Real.log X + 14
        ≤ ((b - a + 1) + 15 + 2 * (a - 1)) * Real.log X := by
      have h2 : (14:ℝ) ≤ (15 + 2 * (a - 1)) * Real.log X := by nlinarith
      nlinarith
    have hcoef : (0:ℝ) ≤ (b - a + 1)/(a - 1) + 15/(a - 1) + 10 - 8 := by
      have h1 : 0 ≤ (b - a + 1)/(a - 1) := div_nonneg (by linarith) ham1.le
      have h2 : 0 ≤ 15/(a - 1) := by positivity
      linarith
    have hCY : ((b - a + 1)/(a - 1) + 15/(a - 1) + 10 - 8) * ((a-1) * Real.log X)
        ≤ ((b - a + 1)/(a - 1) + 15/(a - 1) + 10 - 8) * Real.log ((A:ℝ) - 1) := by
      have := mul_le_mul_of_nonneg_left hden2 hcoef
      linarith
    rw [key] at hCY
    linarith
  calc ∑ n ∈ S, (1:ℝ)/(n:ℝ)
      = ∑ x ∈ T0, 1/((x.1 : ℝ)^(x.2+1)) + ∑ x ∈ T1, 1/((x.1 : ℝ)^(x.2+1)) := by
        rw [hsum1]; exact hsplit.symm
    _ ≤ (Real.log (B:ℝ) - Real.log ((A:ℝ) - 1) + 14) / Real.log ((A:ℝ) - 1) + 8 := by
        linarith [hpart0, hpart1]
    _ ≤ (b - a + 1)/(a - 1) + 15/(a - 1) + 10 - 8 + 8 := by linarith [hlogbound]
    _ = (b - a + 1)/(a - 1) + 15/(a - 1) + 10 := by ring

open scoped Classical in
/-- LEAF: Knapowski 1962 page 176, repair step for display (7.2), NOT in the
print, which passes over the prime powers with `χ₁(p^m) = 0`. Class EASY. For
`m ≤ X`, `m` large, the sum of `1/n` over the prime powers `n ≥ X^a` with
`χ₁(n) = 0` is at most `X^(-5)`. Reason: these are powers of primes `p ∣ m`,
at most `log m / log 2` primes, each giving at most `2 / X^a`, and `a ≥ 6`.
AI wrote the Lean code. Binary Goldbach is open. -/
theorem leaf_knapowski_ramified_1129 : ∀ a : ℝ, 6 ≤ a → ∃ K : ℝ,
    ∀ (m : ℕ) (_ : NeZero m) (χ₁ : DirichletCharacter ℂ m) (b X : ℝ),
      K ≤ (m : ℝ) → (m : ℝ) ≤ X →
      ∑ n ∈ (Finset.Icc ⌈X ^ a⌉₊ ⌊X ^ b⌋₊).filter
          (fun n : ℕ => IsPrimePow n ∧ χ₁ ((n : ℕ) : ZMod m) = 0),
        1 / (n : ℝ) ≤ X ^ (-5 : ℝ) := by
  intro a ha
  refine ⟨(1300 * a + 500)^2, ?_⟩
  intro m hm0 χ₁ b X hm mX
  classical
  set S : Finset ℕ := (Finset.Icc ⌈X ^ a⌉₊ ⌊X ^ b⌋₊).filter
      (fun n : ℕ => IsPrimePow n ∧ χ₁ ((n : ℕ) : ZMod m) = 0) with hSdef
  obtain ⟨T, hTsum, hTpair⟩ := sum_primePow_eq (S := S)
    (fun n hn => (Finset.mem_filter.mp hn).2.1) (fun n => 1/(n:ℝ))
  rw [hTsum]
  simp only [Nat.cast_pow]
  have hmpos : (0:ℝ) < (m:ℝ) := by
    have := NeZero.pos m
    exact_mod_cast this
  have hm1 : (1:ℝ) ≤ (m:ℝ) := by
    have hK1 : (1:ℝ) ≤ (1300*a+500)^2 := by nlinarith
    exact le_trans hK1 hm
  have hX0 : (0:ℝ) < X := lt_of_lt_of_le hmpos mX
  have hX1 : (1:ℝ) ≤ X := le_trans hm1 mX
  have hlogX0 : (0:ℝ) ≤ Real.log X := Real.log_nonneg hX1
  have hlogm : Real.log (m:ℝ) ≤ Real.log X := Real.log_le_log hmpos mX
  -- the base primes divide the modulus
  have hpdiv : ∀ x ∈ T, x.1 ∣ m := by
    intro x hx
    obtain ⟨hpp, hmem⟩ := hTpair x hx
    have hchi : χ₁ (((x.1 ^ (x.2+1) : ℕ)) : ZMod m) = 0 := (Finset.mem_filter.mp hmem).2.2
    have hnonunit : ¬ IsUnit (((x.1 ^ (x.2+1) : ℕ)) : ZMod m) := by
      intro hu
      have hne : χ₁ (((x.1 ^ (x.2+1) : ℕ)) : ZMod m) ≠ 0 := by
        obtain ⟨u, hu'⟩ := hu
        rw [← hu', ← MulChar.coe_toUnitHom]
        exact Units.ne_zero _
      exact hne hchi
    have hnc : ¬ Nat.Coprime (x.1 ^ (x.2+1)) m := by
      intro hc
      exact hnonunit ((ZMod.isUnit_iff_coprime (x.1 ^ (x.2+1)) m).mpr hc)
    have hg1 : Nat.gcd (x.1 ^ (x.2+1)) m ≠ 1 := by
      intro h
      exact hnc (Nat.coprime_iff_gcd_eq_one.mpr h)
    obtain ⟨q, hq, hqd⟩ := Nat.exists_prime_and_dvd hg1
    have hqn : q ∣ x.1 ^ (x.2+1) := dvd_trans hqd (Nat.gcd_dvd_left _ _)
    have hqm : q ∣ m := dvd_trans hqd (Nat.gcd_dvd_right _ _)
    have hqp : q ∣ x.1 := hq.dvd_of_dvd_pow hqn
    have hxq : x.1 = q := (hpp.dvd_iff_eq hq.ne_one).mp hqp
    rw [hxq]; exact hqm
  set A0 : ℕ := ⌈a * (Real.log X / Real.log 2)⌉₊ with hA0def
  have hlog2 : (0:ℝ) < Real.log 2 := Real.log_pos one_lt_two
  have h2A0 : X^a ≤ (2:ℝ)^A0 := by
    have hA0ge : a * (Real.log X / Real.log 2) ≤ (A0:ℝ) :=
      Nat.le_ceil (a * (Real.log X / Real.log 2))
    have h1 : a * Real.log X ≤ (A0:ℝ) * Real.log 2 := by
      have h3 : a * (Real.log X / Real.log 2) * Real.log 2 ≤ (A0:ℝ) * Real.log 2 :=
        mul_le_mul_of_nonneg_right hA0ge hlog2.le
      have h4 : a * (Real.log X / Real.log 2) * Real.log 2 = a * Real.log X := by
        field_simp
      linarith
    have h4 : X^a = Real.exp (a * Real.log X) := by
      rw [Real.rpow_def_of_pos hX0]; ring_nf
    have h5 : (2:ℝ)^A0 = Real.exp ((A0:ℝ) * Real.log 2) := by
      have h6 : (2:ℝ) = Real.exp (Real.log 2) := (Real.exp_log (by norm_num)).symm
      rw [h6, ← Real.exp_nat_mul]
      norm_num
    rw [h4, h5]
    exact Real.exp_le_exp.mpr h1
  -- pointwise bound
  have hpt : ∀ x ∈ T, 1/(((x.1 : ℝ))^(x.2+1)) ≤ min ((1/2:ℝ)^(x.2+1)) (X^(-a)) := by
    intro x hx
    obtain ⟨hpp, hmem⟩ := hTpair x hx
    have hp2 : (2:ℝ) ≤ (x.1 : ℝ) := by
      have h := hpp.two_le
      exact_mod_cast h
    have hge : X^a ≤ ((x.1 : ℝ))^(x.2+1) := by
      have h1 : ⌈X^a⌉₊ ≤ x.1^(x.2+1) := (Finset.mem_Icc.mp (Finset.mem_filter.mp hmem).1).1
      have h2 : X^a ≤ ((⌈X^a⌉₊ : ℕ) : ℝ) := Nat.le_ceil (X ^ a)
      have h3 : ((⌈X^a⌉₊ : ℕ) : ℝ) ≤ ((x.1^(x.2+1) : ℕ) : ℝ) := by exact_mod_cast h1
      push_cast at h3
      linarith
    refine le_min ?_ ?_
    · have h2e : (2:ℝ)^(x.2+1) ≤ (x.1:ℝ)^(x.2+1) := pow_le_pow_left₀ (by norm_num) hp2 _
      have h3 := one_div_le_one_div_of_le (by positivity : (0:ℝ) < (2:ℝ)^(x.2+1)) h2e
      rw [one_div_pow]
      exact h3
    · rw [div_le_iff₀ (by positivity), Real.rpow_neg hX0.le, inv_mul_eq_div, le_div_iff₀ (by positivity)]
      linarith
  set P := T.image Prod.fst with hPdef
  set K := T.image Prod.snd with hKdef
  have hsub : T ⊆ P ×ˢ K := fun x hx =>
    Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ hx, Finset.mem_image_of_mem _ hx⟩
  have hstep1 : ∑ x ∈ T, 1/(((x.1 : ℝ))^(x.2+1))
      ≤ ∑ x ∈ P ×ˢ K, min ((1/2:ℝ)^(x.2+1)) (X^(-a)) := by
    refine (Finset.sum_le_sum hpt).trans ?_
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub (fun x _ _ => by positivity)
  have hstep2 : ∑ x ∈ P ×ˢ K, min ((1/2:ℝ)^(x.2+1)) (X^(-a))
      = (P.card : ℝ) * ∑ k ∈ K, min ((1/2:ℝ)^(k+1)) (X^(-a)) := by
    rw [Finset.sum_product]
    have hc : ∀ p : ℕ, (∑ k ∈ K, min ((1/2:ℝ)^((p,k).2+1)) (X^(-a)))
        = ∑ k ∈ K, min ((1/2:ℝ)^(k+1)) (X^(-a)) := fun p => rfl
    rw [Finset.sum_congr rfl (fun p _ => hc p)]
    rw [Finset.sum_const, nsmul_eq_mul]
  set K1 : Finset ℕ := K.filter (fun k => k+1 ≤ A0) with hK1def
  set K2 : Finset ℕ := K.filter (fun k => ¬ k+1 ≤ A0) with hK2def
  have hXapos : (0:ℝ) ≤ X^(-a) := Real.rpow_nonneg hX0.le _
  have hK1 : ∑ k ∈ K1, min ((1/2:ℝ)^(k+1)) (X^(-a)) ≤ ((A0:ℝ)+1) * X^(-a) := by
    have h1 : ∑ k ∈ K1, min ((1/2:ℝ)^(k+1)) (X^(-a)) ≤ ∑ k ∈ K1, X^(-a) :=
      Finset.sum_le_sum (fun k _ => min_le_right _ _)
    have h2 : ∑ k ∈ K1, X^(-a) = (K1.card : ℝ) * X^(-a) := by
      rw [Finset.sum_const, nsmul_eq_mul]
    have h3 : K1.card ≤ A0 + 1 := by
      have hsub1 : K1 ⊆ Finset.range (A0+1) := by
        intro k hk
        have h4 := (Finset.mem_filter.mp hk).2
        simp only [Finset.mem_range]
        omega
      have := Finset.card_le_card hsub1
      simpa using this
    have h4 : (K1.card : ℝ) ≤ (A0:ℝ) + 1 := by
      have h5 : (K1.card : ℝ) ≤ ((A0+1 : ℕ) : ℝ) := by exact_mod_cast h3
      push_cast at h5
      linarith
    rw [h2] at h1
    calc ∑ k ∈ K1, min ((1/2:ℝ)^(k+1)) (X^(-a)) ≤ (K1.card : ℝ) * X^(-a) := h1
      _ ≤ ((A0:ℝ)+1) * X^(-a) := mul_le_mul_of_nonneg_right h4 hXapos
  have hK2 : ∑ k ∈ K2, min ((1/2:ℝ)^(k+1)) (X^(-a)) ≤ X^(-a) := by
    have h1 : ∑ k ∈ K2, min ((1/2:ℝ)^(k+1)) (X^(-a)) ≤ ∑ k ∈ K2, (1/2:ℝ)^(k+1) :=
      Finset.sum_le_sum (fun k _ => min_le_left _ _)
    have h2 : ∑ k ∈ K2, (1/2:ℝ)^(k+1) = ∑ j ∈ K2.image (fun k => k+1), (1/2:ℝ)^j :=
      (Finset.sum_image (f := fun j => (1/2:ℝ)^j) (g := fun k => k+1) Nat.succ_injective.injOn).symm
    have h3 : ∑ j ∈ K2.image (fun k => k+1), (1/2:ℝ)^j ≤ (1/2:ℝ)^A0 := by
      apply geom_tail_half
      intro j hj
      rw [Finset.mem_image] at hj
      obtain ⟨k, hk, rfl⟩ := hj
      have h4 := (Finset.mem_filter.mp hk).2
      omega
    have h4 : (1/2:ℝ)^A0 ≤ X^(-a) := by
      rw [one_div_pow, show X^(-a) = 1/(X^a) from by rw [Real.rpow_neg hX0.le, one_div]]
      apply one_div_le_one_div_of_le (by positivity)
      linarith [h2A0]
    calc ∑ k ∈ K2, min ((1/2:ℝ)^(k+1)) (X^(-a)) ≤ ∑ k ∈ K2, (1/2:ℝ)^(k+1) := h1
      _ = ∑ j ∈ K2.image (fun k => k+1), (1/2:ℝ)^j := h2
      _ ≤ (1/2:ℝ)^A0 := h3
      _ ≤ X^(-a) := h4
  have hPcard : (P.card : ℝ) ≤ 2 * Real.log (m:ℝ) := by
    apply card_primes_le (NeZero.ne m) P
    intro p hp
    rw [Finset.mem_image] at hp
    obtain ⟨x, hx, rfl⟩ := hp
    exact ⟨(hTpair x hx).1, hpdiv x hx⟩
  have hKsplit : ∑ k ∈ K, min ((1/2:ℝ)^(k+1)) (X^(-a))
      = ∑ k ∈ K1, min ((1/2:ℝ)^(k+1)) (X^(-a))
        + ∑ k ∈ K2, min ((1/2:ℝ)^(k+1)) (X^(-a)) := by
    rw [hK1def, hK2def, Finset.sum_filter_add_sum_filter_not]
  have htotal : ∑ x ∈ T, 1/(((x.1 : ℝ))^(x.2+1))
      ≤ (2 * Real.log (m:ℝ)) * ((A0:ℝ)+2) * X^(-a) := by
    have hsum0 : (0:ℝ) ≤ ∑ k ∈ K, min ((1/2:ℝ)^(k+1)) (X^(-a)) := by positivity
    have hb0 : (0:ℝ) ≤ 2 * Real.log (m:ℝ) := by
      have := Real.log_nonneg hm1
      linarith
    calc ∑ x ∈ T, 1/(((x.1 : ℝ))^(x.2+1))
        ≤ ∑ x ∈ P ×ˢ K, min ((1/2:ℝ)^(x.2+1)) (X^(-a)) := hstep1
      _ = (P.card : ℝ) * ∑ k ∈ K, min ((1/2:ℝ)^(k+1)) (X^(-a)) := hstep2
      _ = (P.card : ℝ) * (∑ k ∈ K1, min ((1/2:ℝ)^(k+1)) (X^(-a))
            + ∑ k ∈ K2, min ((1/2:ℝ)^(k+1)) (X^(-a))) := by rw [hKsplit]
      _ ≤ (2 * Real.log (m:ℝ)) * (((A0:ℝ)+1) * X^(-a) + X^(-a)) := by
          apply mul_le_mul hPcard (b := (2 * Real.log (m:ℝ)))
          · linarith
          · positivity
          · exact hb0
      _ = (2 * Real.log (m:ℝ)) * ((A0:ℝ)+2) * X^(-a) := by ring
  have hfinal : (2 * Real.log (m:ℝ)) * ((A0:ℝ)+2) * X^(-a) ≤ X^(-5:ℝ) := by
    have hL0 : 0 ≤ Real.log (m:ℝ) := Real.log_nonneg hm1
    have hA0le : (A0:ℝ) ≤ 2 * a * Real.log X + 1 := by
      have h1 : (A0:ℝ) ≤ a * (Real.log X / Real.log 2) + 1 := by
        have ha' : (0:ℝ) ≤ a * (Real.log X / Real.log 2) := by
          have h3 : 0 ≤ Real.log X / Real.log 2 := div_nonneg hlogX0 hlog2.le
          have h4 : 0 ≤ a := by linarith
          exact mul_nonneg h4 h3
        have h2 := Nat.ceil_lt_add_one (a := a * (Real.log X / Real.log 2)) ha'
        linarith
      have h3 : a * (Real.log X / Real.log 2) ≤ 2 * a * Real.log X := by
        have h5 : Real.log X / Real.log 2 ≤ 2 * Real.log X := by
          rw [div_le_iff₀ hlog2]; nlinarith [Real.log_two_gt_d9]
        have ha0 : (0:ℝ) ≤ a := by linarith
        calc a * (Real.log X / Real.log 2) ≤ a * (2 * Real.log X) :=
              mul_le_mul_of_nonneg_left h5 ha0
          _ = 2 * a * Real.log X := by ring
      linarith
    have hsqrt : 64 * a + 24 ≤ X^(1/2:ℝ) := by
      have hb : (0:ℝ) ≤ 1300 * a + 500 := by linarith
      have h1 : ((1300*a+500)^2 : ℝ) ≤ X := le_trans hm mX
      have h2 : (((1300*a+500)^2 : ℝ))^(1/2:ℝ) ≤ X^(1/2:ℝ) :=
        Real.rpow_le_rpow (by positivity) h1 (by norm_num)
      have h3 : (((1300*a+500)^2 : ℝ))^(1/2:ℝ) = 1300*a+500 := by
        rw [← Real.rpow_natCast (1300*a+500) 2, ← Real.rpow_mul hb]
        norm_num
      linarith
    have hLle : 2 * Real.log (m:ℝ) ≤ 2 * Real.log X := by linarith
    have hAle : (A0:ℝ) + 2 ≤ 2 * a * Real.log X + 3 := by linarith
    have hprod : (2 * Real.log (m:ℝ)) * ((A0:ℝ)+2) ≤ (64*a+24) * X^(1/2:ℝ) := by
      set u := X^(1/4:ℝ) with hu
      have hu0 : (0:ℝ) ≤ u := by positivity
      have hu2' : u^2 = X^(1/2:ℝ) := by
        rw [hu, ← Real.rpow_natCast (X^(1/4:ℝ)) 2, ← Real.rpow_mul hX0.le]
        norm_num
      have hlogu : Real.log X ≤ 4*u := by
        have h2 := Real.log_le_rpow_div hX0.le (show (0:ℝ) < 1/4 by norm_num)
        have h3 : X^(1/4:ℝ) / (1/4) = 4 * u := by rw [hu]; ring
        linarith
      have hstep : (2 * Real.log X) * (2 * a * Real.log X + 3) ≤ (8*u) * (8*a*u + 3) := by
        have h3 : 2 * Real.log X ≤ 8*u := by linarith
        have h4 : 2 * a * Real.log X + 3 ≤ 8*a*u + 3 := by nlinarith
        exact mul_le_mul h3 h4 (by linarith) (by linarith)
      have hident : (8*u) * (8*a*u + 3) = 64*a*u^2 + 24*u := by ring
      have hfin : (8*u) * (8*a*u + 3) ≤ (64*a+24) * X^(1/2:ℝ) := by
        rw [hident, hu2']
        have h5 : u ≤ X^(1/2:ℝ) := by
          have h6 : X^(1/4:ℝ) ≤ X^(1/2:ℝ) := Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num)
          rw [hu]; exact h6
        nlinarith
      have h1 : (2 * Real.log (m:ℝ)) * ((A0:ℝ)+2) ≤ (2 * Real.log X) * (2*a*Real.log X + 3) := by
        apply mul_le_mul hLle hAle (by linarith) (by linarith)
      linarith
    calc (2 * Real.log (m:ℝ)) * ((A0:ℝ)+2) * X^(-a)
        ≤ (64*a+24) * X^(1/2:ℝ) * X^(-a) := by
          apply mul_le_mul_of_nonneg_right hprod hXapos
      _ ≤ X^(1/2:ℝ) * X^(1/2:ℝ) * X^(-a) := by
          have h1 : (0:ℝ) ≤ X^(1/2:ℝ) := by positivity
          have h3 : (64*a+24) * X^(1/2:ℝ) ≤ X^(1/2:ℝ) * X^(1/2:ℝ) :=
            mul_le_mul_of_nonneg_right hsqrt h1
          exact mul_le_mul_of_nonneg_right h3 hXapos
      _ = X^(1-a:ℝ) := by
          rw [← Real.rpow_add hX0, ← Real.rpow_add hX0]
          congr 1
          ring
      _ ≤ X^(-5:ℝ) := Real.rpow_le_rpow_of_exponent_le hX1 (by linarith)
  linarith

/-- Knapowski 1962 page 176, displays (7.1) to (7.2), as a statement: (6.4)
gives (2.1) at once or it gives (7.2). See NOTE A of the file header.
AI wrote the Lean code. Binary Goldbach is open. -/
def Display72_1129 : Prop := ∀ c₈ a b c : ℝ,
    0 < c₈ → 6 ≤ a → a ≤ b → 0 < c →
    ∃ c₆ c₇ c₃₆ K : ℝ, 0 < c₆ ∧ 0 < c₇ ∧ 0 < c₃₆ ∧
    ∀ (m : ℕ) (_ : NeZero m) (χ₁ : DirichletCharacter ℂ m) (β₁ : ℝ),
      K ≤ (m : ℝ) → β₁ < 1 → χ₁ ≠ 1 → χ₁ * χ₁ = 1 →
      χ₁.LFunction (β₁ : ℂ) = 0 →
        ∀ X lam : ℝ, (m : ℝ) ≤ X → c₈ ≤ lam →
          Real.exp (-(c * lam)) < primePowSum1129 χ₁ (1 - β₁) a b X →
          c₆ * Real.exp (-(c₇ * lam)) < (1 - β₁) * Real.log X ∨
            Real.exp (-(c₃₆ * lam)) < posPrimePowSum1129 χ₁ a b X

/-- The choice of `c₃₄` against `c₈`, page 176 "with `c₃₄` sufficiently large".
AI wrote the Lean code. Binary Goldbach is open. -/
theorem exp_shift1129 {c c₈ lam D : ℝ} (hc₈ : 0 < c₈) (hlam : c₈ ≤ lam) (hD : 1 ≤ D) :
    Real.exp (-((c + Real.log D / c₈) * lam)) * D ≤ Real.exp (-(c * lam)) := by
  have hL : 0 ≤ Real.log D := Real.log_nonneg hD
  have h1 : Real.log D ≤ Real.log D / c₈ * lam := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hc₈]; nlinarith
  have h2 : Real.exp (-((c + Real.log D / c₈) * lam)) =
      Real.exp (-(c * lam)) * Real.exp (-(Real.log D / c₈ * lam)) := by
    rw [← Real.exp_add]; ring_nf
  have h3 : Real.exp (-(Real.log D / c₈ * lam)) ≤ D⁻¹ := by
    have h : Real.exp (-(Real.log D / c₈ * lam)) ≤ Real.exp (-Real.log D) :=
      Real.exp_le_exp.mpr (by linarith)
    have h' : Real.exp (-Real.log D) = D⁻¹ := by
      rw [Real.exp_neg, Real.exp_log (by linarith)]
    linarith
  have hD0 : 0 < D := by linarith
  rw [h2]
  calc Real.exp (-(c * lam)) * Real.exp (-(Real.log D / c₈ * lam)) * D
      ≤ Real.exp (-(c * lam)) * D⁻¹ * D := by gcongr
    _ = Real.exp (-(c * lam)) := by field_simp

/-- Displays (7.1) to (7.2), page 176, from the bound `c₃₅`, the repair step
for the primes dividing the modulus, and (1.4)' which the lab has as
`page_real_zero_lower1129`. CONDITIONAL ON the two LEAF statements.
AI wrote the Lean code. Binary Goldbach is open. -/
theorem display72_of_pieces1129
    (hM : type_of% @leaf_knapowski_c35_1129)
    (hZ : type_of% @leaf_knapowski_ramified_1129) : Display72_1129 := by
  classical
  intro c₈ a b c hc₈ ha hab hc
  obtain ⟨C, K₁, hC, hM⟩ := hM a b ha hab
  obtain ⟨K₂, hZ⟩ := hZ a ha
  obtain ⟨c₅, hc₅, hpage⟩ := page_real_zero_lower1129
  have hb : 0 < b := by linarith
  have hD1 : (1 : ℝ) ≤ 4 * C + 4 := by linarith
  have hL1 : 0 ≤ Real.log (4 * C + 4) / c₈ := div_nonneg (Real.log_nonneg hD1) hc₈.le
  have hL2 : 0 ≤ Real.log 4 / c₈ := div_nonneg (Real.log_nonneg (by norm_num)) hc₈.le
  refine ⟨min (c₅ / 4) (1 / b), c + Real.log (4 * C + 4) / c₈, c + Real.log 4 / c₈,
    max (max K₁ K₂) 3, lt_min (by positivity) (by positivity), by linarith, by linarith, ?_⟩
  intro m hm0 χ₁ β₁ hK hβ1 hχ₁ hq hz X lam hX hlam hs
  have hK₁ : K₁ ≤ X := ((le_max_left _ _).trans (le_max_left _ _)).trans (hK.trans hX)
  have hK₂ : K₂ ≤ (m : ℝ) := ((le_max_right _ _).trans (le_max_left _ _)).trans hK
  have hm3 : (3 : ℝ) ≤ m := (le_max_right _ _).trans hK
  have hX3 : (3 : ℝ) ≤ X := hm3.trans hX
  have hX0 : 0 < X := by linarith
  have hlam0 : 0 < lam := lt_of_lt_of_le hc₈ hlam
  have hδ : 0 < 1 - β₁ := by linarith
  have hlogX : 1 ≤ Real.log X := by
    rw [Real.le_log_iff_exp_le hX0]; linarith [Real.exp_one_lt_d9]
  set E : ℝ := Real.exp (-((c + Real.log (4 * C + 4) / c₈) * lam)) with hE
  have hE0 : 0 < E := Real.exp_pos _
  have hEc : E ≤ Real.exp (-(c * lam)) :=
    Real.exp_le_exp.mpr (by nlinarith)
  have hEC : E * C ≤ Real.exp (-(c * lam)) / 4 := by
    have := exp_shift1129 (c := c) hc₈ hlam hD1
    rw [← hE] at this
    nlinarith
  have h36 : Real.exp (-((c + Real.log 4 / c₈) * lam)) ≤ Real.exp (-(c * lam)) / 4 := by
    have := exp_shift1129 (c := c) (D := 4) hc₈ hlam (by norm_num)
    linarith
  rcases display71_dichotomy1129 (δ := 1 - β₁) (b := b) (X := X) (E := E) hδ.le
    (by linarith) with h71 | h71
  · left
    have h1 : 1 / b * E < (1 - β₁) * Real.log X := by
      rw [one_div, inv_mul_lt_iff₀ hb]; linarith
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (min_le_right _ _) hE0.le) h1
  · -- the pointwise bound and the three sums
    have hpt : ∀ n ∈ (Finset.Icc ⌈X ^ a⌉₊ ⌊X ^ b⌋₊).filter IsPrimePow,
        (1 + (χ₁ ((n : ℕ) : ZMod m)).re * (n : ℝ) ^ (-(1 - β₁))) / (n : ℝ) ≤
          2 * (if χ₁ ((n : ℕ) : ZMod m) = 1 then 1 / (n : ℝ) else 0) + E * (1 / (n : ℝ)) +
            (if χ₁ ((n : ℕ) : ZMod m) = 0 then 1 / (n : ℝ) else 0) := by
      intro n hn
      rw [Finset.mem_filter, Finset.mem_Icc] at hn
      have hn1 : 1 ≤ n := hn.2.pos
      have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
      have hnX : (n : ℝ) ≤ X ^ b :=
        (Nat.le_floor_iff (Real.rpow_nonneg hX0.le _)).mp hn.1.2
      have hy0 : 0 < (n : ℝ) ^ (-(1 - β₁)) := Real.rpow_pos_of_pos hn0 _
      have hy1 : (n : ℝ) ^ (-(1 - β₁)) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hn1) (by linarith)
      have hyE : 1 - (n : ℝ) ^ (-(1 - β₁)) ≤ E := h71 n hn1 hnX
      have hin : 0 < 1 / (n : ℝ) := by positivity
      by_cases hu : IsUnit ((n : ℕ) : ZMod m)
      · have h2 : χ₁ ((n : ℕ) : ZMod m) * χ₁ ((n : ℕ) : ZMod m) = 1 := by
          rw [← MulChar.mul_apply, hq, MulChar.one_apply hu]
        rcases mul_self_eq_one_iff.mp h2 with h | h
        · rw [h]; simp only [Complex.one_re, ite_true, one_ne_zero, ite_false]
          have e : (1 + 1 * (n : ℝ) ^ (-(1 - β₁))) / (n : ℝ) =
              (1 + (n : ℝ) ^ (-(1 - β₁))) * (1 / (n : ℝ)) := by ring
          have := mul_le_mul_of_nonneg_right (show 1 + (n : ℝ) ^ (-(1 - β₁)) ≤ 2 by linarith)
            hin.le
          rw [e]; linarith [mul_pos hE0 hin]
        · rw [h]
          have e1 : ¬ ((-1 : ℂ) = 1) := by norm_num
          have e0 : ¬ ((-1 : ℂ) = 0) := by norm_num
          simp only [Complex.neg_re, Complex.one_re, e1, e0, ite_false]
          have e : (1 + -1 * (n : ℝ) ^ (-(1 - β₁))) / (n : ℝ) =
              (1 - (n : ℝ) ^ (-(1 - β₁))) * (1 / (n : ℝ)) := by ring
          have := mul_le_mul_of_nonneg_right hyE hin.le
          rw [e]; linarith
      · rw [MulChar.map_nonunit χ₁ hu]
        simp only [Complex.zero_re, zero_ne_one, ite_true, ite_false, zero_mul, add_zero]
        linarith [mul_pos hE0 hin]
    have hsum := Finset.sum_le_sum hpt
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      ← Finset.sum_filter, ← Finset.sum_filter, Finset.filter_filter, Finset.filter_filter] at hsum
    have hpos : ∑ n ∈ (Finset.Icc ⌈X ^ a⌉₊ ⌊X ^ b⌋₊).filter
        (fun n : ℕ => IsPrimePow n ∧ χ₁ ((n : ℕ) : ZMod m) = 1), 1 / (n : ℝ) =
        posPrimePowSum1129 χ₁ a b X := by
      unfold posPrimePowSum1129; congr!
    have hzero := hZ m hm0 χ₁ b X hK₂ hX
    have hzero' : ∑ n ∈ (Finset.Icc ⌈X ^ a⌉₊ ⌊X ^ b⌋₊).filter
        (fun n : ℕ => IsPrimePow n ∧ χ₁ ((n : ℕ) : ZMod m) = 0), 1 / (n : ℝ) ≤ X ^ (-5 : ℝ) := by
      convert hzero using 2
    have hMX := hM X hK₁
    have hmain : Real.exp (-(c * lam)) <
        2 * posPrimePowSum1129 χ₁ a b X + E * C + X ^ (-5 : ℝ) := by
      have h1 : primePowSum1129 χ₁ (1 - β₁) a b X ≤ _ := hsum
      rw [hpos] at h1
      nlinarith [mul_le_mul_of_nonneg_left hMX hE0.le]
    by_cases hz4 : X ^ (-5 : ℝ) ≤ Real.exp (-(c * lam)) / 4
    · right; linarith
    · left
      have hm0' : (0 : ℝ) < m := by linarith
      have h1 : c₅ / X ≤ 1 - β₁ :=
        (div_le_div_of_nonneg_left hc₅.le hm0' hX).trans (hpage m hm0 χ₁ β₁ hχ₁ hβ1 hz)
      have h2 : X ^ (-5 : ℝ) ≤ 1 / X := by
        have := Real.rpow_le_rpow_of_exponent_le (x := X) (by linarith)
          (show (-5 : ℝ) ≤ -1 by norm_num)
        rwa [Real.rpow_neg_one, ← one_div] at this
      have h3 : c₅ / 4 * Real.exp (-(c * lam)) < c₅ / X := by
        rw [div_eq_mul_one_div c₅ X]; nlinarith
      have h4 : (1 - β₁) ≤ (1 - β₁) * Real.log X := le_mul_of_one_le_right hδ.le hlogX
      calc min (c₅ / 4) (1 / b) * E ≤ c₅ / 4 * E :=
            mul_le_mul_of_nonneg_right (min_le_left _ _) hE0.le
        _ ≤ c₅ / 4 * Real.exp (-(c * lam)) := mul_le_mul_of_nonneg_left hEc (by positivity)
        _ < c₅ / X := h3
        _ ≤ (1 - β₁) * Real.log X := h1.trans h4

/-- LEAF: Knapowski 1962 page 176 from display (7.2) on, page 177 display (7.3)
and section 8 with displays (8.1), (8.2) and the last two lines, which use
(1.4)'. Class HARD. For a real nonprincipal `χ₁` mod `m`, `m` large, with a real
zero `β₁ = 1 - δ₁`, any `X ≥ m` and `λ ≥ c₈`: if the sum (7.2) exceeds
`exp (- c₃₆ λ)` then `δ₁ log X > c₆ exp (- c₇ λ)`, display (2.1). The printed
route is in NOTE B of the file header.
AI wrote the Lean code. Binary Goldbach is open. -/
theorem leaf_knapowski_display72_to_21_1129 : ∀ c₈ a b c₃₆ : ℝ,
    0 < c₈ → 6 ≤ a → a ≤ b → 0 < c₃₆ →
    ∃ c₆ c₇ K : ℝ, 0 < c₆ ∧ 0 < c₇ ∧
    ∀ (m : ℕ) (_ : NeZero m) (χ₁ : DirichletCharacter ℂ m) (β₁ : ℝ),
      K ≤ (m : ℝ) → β₁ < 1 → χ₁ ≠ 1 → χ₁ * χ₁ = 1 →
      χ₁.LFunction (β₁ : ℂ) = 0 →
        ∀ X lam : ℝ, (m : ℝ) ≤ X → c₈ ≤ lam →
          Real.exp (-(c₃₆ * lam)) < posPrimePowSum1129 χ₁ a b X →
          c₆ * Real.exp (-(c₇ * lam)) < (1 - β₁) * Real.log X := by
  -- The proof is the direct route of Knapowski pages 176 and 177 assembled in
  -- `SPLIT_KnapowskiSections78_1129_814.lean`, carried one step lower in
  -- `KnapowskiDisplay72Base1150.lean` because that route sits above this file
  -- in the import order. The base file carries a definitionally equal copy of
  -- `posPrimePowSum1129`, so the transport is `rfl`.
  intro c₈ a b c₃₆ hc₈ ha hab hc₃₆
  have hcopy : LeanLab.ExceptionalSet.UpJ200.KnapowskiDisplay72Base1150.posPrimePowSum1129
      = posPrimePowSum1129 := rfl
  obtain ⟨c₆, c₇, K, h6, h7, hmain⟩ :=
    LeanLab.ExceptionalSet.UpJ200.KnapowskiDisplay72Base1150.display72_to_21_of_window_task814
      LeanLab.ExceptionalSet.UpJ200.KnapowskiDisplay72Base1150.leaf_display73_window_direct_task814
      c₈ a b c₃₆ hc₈ ha hab hc₃₆
  refine ⟨c₆, c₇, K, h6, h7, ?_⟩
  intro m hm0 χ₁ β₁ hK hβ1 hχ₁ hq hz X lam hX hlam hs
  rw [← hcopy] at hs
  exact hmain m hm0 χ₁ β₁ hK hβ1 hχ₁ hq hz X lam hX hlam hs

/-- Sections 7 and 8 from the pieces: (6.4) gives (2.1) or (7.2), and (7.2)
gives (2.1). The constants are the smaller `c₆`, the larger `c₇` and the larger
`K`. CONDITIONAL ON the three LEAF statements; the conclusion is `type_of%` of the
parent LEAF. AI wrote the Lean code. Binary Goldbach is open. -/
theorem knapowski_sections7to8_of_pieces1129
    (hM : type_of% @leaf_knapowski_c35_1129)
    (hZ : type_of% @leaf_knapowski_ramified_1129)
    (h21 : type_of% @leaf_knapowski_display72_to_21_1129) :
    type_of% @leaf_knapowski_sections7to8_1129 := by
  have h72 : Display72_1129 := display72_of_pieces1129 hM hZ
  intro c₈ a b c hc₈ ha hab hc
  obtain ⟨d₆, d₇, c₃₆, K₁, hd₆, hd₇, hc₃₆, hA⟩ := h72 c₈ a b c hc₈ ha hab hc
  obtain ⟨e₆, e₇, K₂, he₆, he₇, hB⟩ := h21 c₈ a b c₃₆ hc₈ ha hab hc₃₆
  refine ⟨min d₆ e₆, max d₇ e₇, max K₁ K₂, lt_min hd₆ he₆,
    lt_of_lt_of_le hd₇ (le_max_left _ _), ?_⟩
  intro m hm0 χ₁ β₁ hK hβ1 hχ₁ hq hz X lam hX hlam hs
  have hlam0 : 0 ≤ lam := le_trans hc₈.le hlam
  have key : ∀ g₆ g₇ : ℝ, 0 < g₆ → min d₆ e₆ ≤ g₆ → g₇ ≤ max d₇ e₇ →
      min d₆ e₆ * Real.exp (-(max d₇ e₇ * lam)) ≤ g₆ * Real.exp (-(g₇ * lam)) := by
    intro g₆ g₇ hg₆ h1 h2
    have h3 : Real.exp (-(max d₇ e₇ * lam)) ≤ Real.exp (-(g₇ * lam)) :=
      Real.exp_le_exp.mpr (by nlinarith)
    calc min d₆ e₆ * Real.exp (-(max d₇ e₇ * lam))
        ≤ g₆ * Real.exp (-(max d₇ e₇ * lam)) :=
          mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
      _ ≤ g₆ * Real.exp (-(g₇ * lam)) := mul_le_mul_of_nonneg_left h3 hg₆.le
  rcases hA m hm0 χ₁ β₁ ((le_max_left _ _).trans hK) hβ1 hχ₁ hq hz X lam hX hlam hs
    with h | h
  · exact lt_of_le_of_lt (key d₆ d₇ hd₆ (min_le_left _ _) (le_max_left _ _)) h
  · exact lt_of_le_of_lt (key e₆ e₇ he₆ (min_le_right _ _) (le_max_right _ _))
      (hB m hm0 χ₁ β₁ ((le_max_right _ _).trans hK) hβ1 hχ₁ hq hz X lam hX hlam h)

end LeanLab.ExceptionalSet.UpJ200.KnapowskiSections78_1129
