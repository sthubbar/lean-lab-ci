import LeanLab.ExceptionalSet.KnapowskiSplit1129
import LeanLab.PNTSieve.MertensLower
import LeanLab.HelfgottMajor.StripBound123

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

/-! Auxiliary lemmas for the leaf `leaf_knapowski_display72_to_21_1129`. -/
private lemma aux_chi_re_abs_le_one {m : ℕ} (χ : DirichletCharacter ℂ m) (x : ZMod m) : |(χ x).re| ≤ 1 := (Complex.abs_re_le_norm (χ x)).trans (DirichletCharacter.norm_le_one χ x)
private lemma aux_chi_trichotomy {m : ℕ} (χ : DirichletCharacter ℂ m) (hq : χ * χ = 1) (x : ZMod m) : χ x = 0 ∨ χ x = 1 ∨ χ x = -1 := by
  by_cases hu : IsUnit x
  · have h2 : χ x * χ x = 1 := by
      rw [← MulChar.mul_apply, hq, MulChar.one_apply hu]
    rcases mul_self_eq_one_iff.mp h2 with h | h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
  · exact Or.inl (MulChar.map_nonunit χ hu)
private lemma aux_chi_re_mul {m : ℕ} (χ : DirichletCharacter ℂ m) (hq : χ * χ = 1) (a b : ZMod m) : (χ (a * b)).re = (χ a).re * (χ b).re := by
  rw [map_mul]
  rcases aux_chi_trichotomy χ hq a with h | h | h <;> rcases aux_chi_trichotomy χ hq b with h' | h' | h' <;> simp [h, h']
private lemma aux_geom_sum_nonneg {r : ℝ} (hr : r = 0 ∨ r = 1 ∨ r = -1) (n : ℕ) : 0 ≤ ∑ i ∈ Finset.range n, r ^ i := by
  rcases hr with h | h | h
  · exact Finset.sum_nonneg fun i _ => by rw [h]; positivity
  · exact Finset.sum_nonneg fun i _ => by rw [h]; positivity
  · rw [h, geom_sum_eq (by norm_num)]
    rcases neg_one_pow_eq_or ℝ n with h' | h' <;> rw [h'] <;> norm_num
private lemma aux_knapSum_nonneg {m : ℕ} (χ : DirichletCharacter ℂ m) (hq : χ * χ = 1) (n : ℕ) : 0 ≤ ∑ d ∈ n.divisors, (χ ((d : ℕ) : ZMod m)).re := by
  have htri := aux_chi_trichotomy χ hq
  have hre : ∀ x y : ZMod m, (χ (x * y)).re = (χ x).re * (χ y).re := aux_chi_re_mul χ hq
  let f : ArithmeticFunction ℝ := ⟨fun d => if d = 0 then 0 else (χ ((d : ℕ) : ZMod m)).re, by simp⟩
  have hf : f.IsMultiplicative := by
    refine ⟨by simp [f], ?_⟩
    intro a b _
    by_cases ha : a = 0
    · simp [f, ha]
    by_cases hb : b = 0
    · simp [f, hb]
    simp only [f, ArithmeticFunction.coe_mk, mul_eq_zero, ha, hb, or_self, ite_false]
    push_cast
    exact hre ((a : ℕ) : ZMod m) ((b : ℕ) : ZMod m)
  have hfz : (f * (ArithmeticFunction.zeta : ArithmeticFunction ℝ)).IsMultiplicative := hf.mul ArithmeticFunction.isMultiplicative_zeta.natCast
  have hA : (∑ d ∈ n.divisors, (χ ((d : ℕ) : ZMod m)).re) =
      (f * (ArithmeticFunction.zeta : ArithmeticFunction ℝ)) n := by
    rw [ArithmeticFunction.coe_mul_zeta_apply]
    refine Finset.sum_congr rfl fun d hd => ?_
    have hd0 : d ≠ 0 := Nat.ne_of_gt (Nat.pos_of_mem_divisors hd)
    simp [f, hd0]
  rw [hA]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  rw [ArithmeticFunction.IsMultiplicative.multiplicative_factorization _ hfz hn.ne']
  unfold Finsupp.prod
  refine Finset.prod_nonneg fun p hp => ?_
  have hpp : p.Prime := Nat.prime_of_mem_primeFactors (by simpa using hp)
  show 0 ≤ (f * (ArithmeticFunction.zeta : ArithmeticFunction ℝ)) (p ^ n.factorization p)
  rw [ArithmeticFunction.coe_mul_zeta_apply, Nat.sum_divisors_prime_pow hpp]
  have hterm : ∀ i : ℕ, f (p ^ i) = (χ ((p : ℕ) : ZMod m)).re ^ i := by
    intro i
    have hpi : p ^ i ≠ 0 := pow_ne_zero _ hpp.ne_zero
    simp only [f, ArithmeticFunction.coe_mk, hpi, ite_false, Nat.cast_pow, map_pow]
    have hpow : ∀ r : ℝ, ((r : ℂ) ^ i).re = r ^ i := fun r => by
      rw [← Complex.ofReal_pow, Complex.ofReal_re]
    rcases htri ((p : ℕ) : ZMod m) with h | h | h
    · rw [show χ ((p : ℕ) : ZMod m) = ((0 : ℝ) : ℂ) by simp [h], hpow, Complex.ofReal_re]
    · rw [show χ ((p : ℕ) : ZMod m) = ((1 : ℝ) : ℂ) by simp [h], hpow, Complex.ofReal_re]
    · rw [show χ ((p : ℕ) : ZMod m) = ((-1 : ℝ) : ℂ) by simp [h], hpow, Complex.ofReal_re]
  simp only [hterm]
  apply aux_geom_sum_nonneg
  rcases htri ((p : ℕ) : ZMod m) with h | h | h <;> simp [h]
private lemma aux_knapSum_one {m : ℕ} (χ : DirichletCharacter ℂ m) : ∑ d ∈ (1 : ℕ).divisors, (χ ((d : ℕ) : ZMod m)).re = 1 := by
  simp
private lemma aux_knapSum_coprime_mul {m : ℕ} (χ : DirichletCharacter ℂ m) (hq : χ * χ = 1) {a b : ℕ} (hab : Nat.Coprime a b) : ∑ d ∈ (a * b).divisors, (χ ((d : ℕ) : ZMod m)).re = (∑ d ∈ a.divisors, (χ ((d : ℕ) : ZMod m)).re) * (∑ d ∈ b.divisors, (χ ((d : ℕ) : ZMod m)).re) := by
  let f : ArithmeticFunction ℝ := ⟨fun d => if d = 0 then 0 else (χ ((d : ℕ) : ZMod m)).re, by simp⟩
  have hf : f.IsMultiplicative := by
    refine ⟨by simp [f], ?_⟩
    intro x y _
    by_cases hx : x = 0
    · simp [f, hx]
    by_cases hy : y = 0
    · simp [f, hy]
    simp only [f, ArithmeticFunction.coe_mk, mul_eq_zero, hx, hy, or_self, ite_false]
    push_cast
    exact aux_chi_re_mul χ hq ((x : ℕ) : ZMod m) ((y : ℕ) : ZMod m)
  have hfz : (f * (ArithmeticFunction.zeta : ArithmeticFunction ℝ)).IsMultiplicative := hf.mul ArithmeticFunction.isMultiplicative_zeta.natCast
  have hA : ∀ n : ℕ, (∑ d ∈ n.divisors, (χ ((d : ℕ) : ZMod m)).re) =
      (f * (ArithmeticFunction.zeta : ArithmeticFunction ℝ)) n := by
    intro n
    rw [ArithmeticFunction.coe_mul_zeta_apply]
    refine Finset.sum_congr rfl fun d hd => ?_
    have hd0 : d ≠ 0 := Nat.ne_of_gt (Nat.pos_of_mem_divisors hd)
    simp [f, hd0]
  rw [hA a, hA b, hA (a * b), hfz.map_mul_of_coprime hab]
private lemma aux_knapSum_prime {m : ℕ} (χ : DirichletCharacter ℂ m) {p : ℕ} (hp : p.Prime) : ∑ d ∈ p.divisors, (χ ((d : ℕ) : ZMod m)).re = 1 + (χ ((p : ℕ) : ZMod m)).re := by
  have h := Nat.sum_divisors_prime_pow (f := fun d : ℕ => (χ ((d : ℕ) : ZMod m)).re)
    (k := 1) hp
  simpa [Finset.sum_range_succ] using h
private lemma aux_sum_range_shift (f : ℕ → ℝ) (N : ℕ) : ∑ n ∈ Finset.range N, f (n + 1) = ∑ n ∈ Finset.Icc 1 N, f n := by
  induction N with
  | zero => simp
  | succ M ih => rw [Finset.sum_range_succ, ih, Finset.sum_Icc_succ_top (by omega : 1 ≤ M + 1)]
private lemma aux_re_mul_ofReal (z : ℂ) (r : ℝ) : (z * (r : ℂ)).re = z.re * r := by
  rw [mul_comm, Complex.re_ofReal_mul]
  ring
private lemma aux_cpow_neg_one_eq {n : ℕ} (hn : 0 < n) : ((n : ℕ) : ℂ) ^ (-(1 : ℂ)) = (((n : ℝ)⁻¹ : ℝ) : ℂ) := by
  have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hc : ((n : ℕ) : ℂ) = (((n : ℝ)) : ℂ) := by push_cast; norm_num
  rw [hc, show (-(1 : ℂ)) = (((-1 : ℝ)) : ℂ) by norm_num, ← Complex.ofReal_cpow hn0.le, Real.rpow_neg_one]
private lemma aux_cpow_neg_beta_eq {n : ℕ} (hn : 0 < n) (β : ℝ) : ((n : ℕ) : ℂ) ^ (-(β : ℂ)) = (((n : ℝ) ^ (-β) : ℝ) : ℂ) := by
  have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hc : ((n : ℕ) : ℂ) = (((n : ℝ)) : ℂ) := by push_cast; norm_num
  rw [hc, show (-(β : ℂ)) = (((-β : ℝ)) : ℂ) by push_cast; ring, ← Complex.ofReal_cpow hn0.le]
private lemma aux_head_one_re {m : ℕ} (χ : DirichletCharacter ℂ m) (N : ℕ) : (∑ n ∈ Finset.range N, χ ((n + 1 : ℕ) : ZMod m) * ((n + 1 : ℕ) : ℂ) ^ (-(1 : ℂ))).re = ∑ n ∈ Finset.Icc 1 N, (χ ((n : ℕ) : ZMod m)).re / (n : ℝ) := by
  rw [Complex.re_sum, ← aux_sum_range_shift (fun n => (χ ((n : ℕ) : ZMod m)).re / (n : ℝ)) N]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [aux_cpow_neg_one_eq (by omega : 0 < n + 1), aux_re_mul_ofReal, div_eq_mul_inv]
private lemma aux_head_beta_re {m : ℕ} (χ : DirichletCharacter ℂ m) (β : ℝ) (N : ℕ) : (∑ n ∈ Finset.range N, χ ((n + 1 : ℕ) : ZMod m) * ((n + 1 : ℕ) : ℂ) ^ (-(β : ℂ))).re = ∑ n ∈ Finset.Icc 1 N, (χ ((n : ℕ) : ZMod m)).re * (n : ℝ) ^ (-β) := by
  rw [Complex.re_sum, ← aux_sum_range_shift
    (fun n => (χ ((n : ℕ) : ZMod m)).re * (n : ℝ) ^ (-β)) N]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [aux_cpow_neg_beta_eq (by omega : 0 < n + 1), aux_re_mul_ofReal]
private lemma aux_tail_one_bound {m : ℕ} [NeZero m] (χ : DirichletCharacter ℂ m) (hχ : χ ≠ 1) (N : ℕ) : |(χ.LFunction 1).re - ∑ n ∈ Finset.Icc 1 N, (χ ((n : ℕ) : ZMod m)).re / (n : ℝ)| ≤ 2 * (m : ℝ) / ((N : ℝ) + 1) := by
  have hs : (0 : ℂ).re < (1 : ℂ).re := by norm_num
  have hmain := LeanLab.HelfgottMajor.StripBound123.LFunction_eq_head_add_tail χ hχ hs N
  set A : ℕ → ℂ := fun k => ∑ i ∈ Finset.Icc 1 k, χ ((i : ℕ) : ZMod m) with hA
  have htail := LeanLab.HelfgottMajor.StripBound123.norm_tail_le
    (A := A) (M := (m : ℝ))
    (fun k => LeanLab.HelfgottMajor.StripBound123.norm_partialSum_le_modulus χ hχ k) hs N
  have htail' : ‖∑' (n : ℕ), A (n + N + 1) * (((n + N + 1 : ℕ) : ℂ) ^ (-(1 : ℂ)) - ((n + N + 2 : ℕ) : ℂ) ^ (-(1 : ℂ)))‖ ≤ (m : ℝ) / ((N : ℝ) + 1) := by
    refine htail.trans ?_
    have hpow : (((N + 1 : ℕ) : ℝ)) ^ (-(1 : ℂ).re) = ((N : ℝ) + 1)⁻¹ := by
      simp [Real.rpow_neg_one]
    have : (m : ℝ) * (‖(1 : ℂ)‖ / (1 : ℂ).re) * (((N + 1 : ℕ) : ℝ)) ^ (-(1 : ℂ).re) =
        (m : ℝ) / ((N : ℝ) + 1) := by
      rw [hpow]; norm_num; ring
    rw [← this]
  have hnormpow : ‖((N + 1 : ℕ) : ℂ) ^ (-(1 : ℂ))‖ = 1 / ((N : ℝ) + 1) := by
    rw [Complex.norm_natCast_cpow_of_pos (by omega : 0 < N + 1)]
    have hre : (-(1 : ℂ)).re = -1 := by norm_num
    rw [hre, Real.rpow_neg_one]
    push_cast
    norm_num
  have hmid : ‖A N * ((N + 1 : ℕ) : ℂ) ^ (-(1 : ℂ))‖ ≤ (m : ℝ) / ((N : ℝ) + 1) := by
    rw [norm_mul, hnormpow]
    have hA_bound : ‖A N‖ ≤ (m : ℝ) := LeanLab.HelfgottMajor.StripBound123.norm_partialSum_le_modulus χ hχ N
    calc ‖A N‖ * (1 / ((N : ℝ) + 1)) ≤ (m : ℝ) * (1 / ((N : ℝ) + 1)) := by
          gcongr
      _ = (m : ℝ) / ((N : ℝ) + 1) := by ring
  have hdiff : (χ.LFunction 1) -
      ∑ n ∈ Finset.range N, χ ((n + 1 : ℕ) : ZMod m) * ((n + 1 : ℕ) : ℂ) ^ (-(1 : ℂ)) =
      -(A N * ((N + 1 : ℕ) : ℂ) ^ (-(1 : ℂ))) + ∑' (n : ℕ), A (n + N + 1) * (((n + N + 1 : ℕ) : ℂ) ^ (-(1 : ℂ)) - ((n + N + 2 : ℕ) : ℂ) ^ (-(1 : ℂ))) := by
    rw [hmain]; ring
  have hnorm : ‖(χ.LFunction 1) -
      ∑ n ∈ Finset.range N, χ ((n + 1 : ℕ) : ZMod m) * ((n + 1 : ℕ) : ℂ) ^ (-(1 : ℂ))‖ ≤ 2 * (m : ℝ) / ((N : ℝ) + 1) := by
    rw [hdiff]
    calc ‖-(A N * ((N + 1 : ℕ) : ℂ) ^ (-(1 : ℂ))) + _‖
        ≤ ‖-(A N * ((N + 1 : ℕ) : ℂ) ^ (-(1 : ℂ)))‖ + ‖_‖ := norm_add_le _ _
      _ = ‖A N * ((N + 1 : ℕ) : ℂ) ^ (-(1 : ℂ))‖ + ‖_‖ := by rw [norm_neg]
      _ ≤ (m : ℝ) / ((N : ℝ) + 1) + (m : ℝ) / ((N : ℝ) + 1) := add_le_add hmid htail'
      _ = 2 * (m : ℝ) / ((N : ℝ) + 1) := by ring
  have hre : |(χ.LFunction 1).re -
      (∑ n ∈ Finset.range N, χ ((n + 1 : ℕ) : ZMod m) * ((n + 1 : ℕ) : ℂ) ^ (-(1 : ℂ))).re| ≤ 2 * (m : ℝ) / ((N : ℝ) + 1) := by
    have := Complex.abs_re_le_norm ((χ.LFunction 1) -
      ∑ n ∈ Finset.range N, χ ((n + 1 : ℕ) : ZMod m) * ((n + 1 : ℕ) : ℂ) ^ (-(1 : ℂ)))
    rw [Complex.sub_re] at this
    exact this.trans hnorm
  rw [aux_head_one_re] at hre
  simpa [abs_sub_comm] using hre
private lemma aux_tail_beta_bound {m : ℕ} [NeZero m] (χ : DirichletCharacter ℂ m) (hχ : χ ≠ 1) {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hzero : χ.LFunction (β : ℂ) = 0) (N : ℕ) : |∑ n ∈ Finset.Icc 1 N, (χ ((n : ℕ) : ZMod m)).re * (n : ℝ) ^ (-β)| ≤ 2 * (m : ℝ) * ((N : ℝ) + 1) ^ (-β) := by
  have hs : (0 : ℂ).re < (β : ℂ).re := by simpa using hβ0
  have hmain := LeanLab.HelfgottMajor.StripBound123.LFunction_eq_head_add_tail χ hχ hs N
  set A : ℕ → ℂ := fun k => ∑ i ∈ Finset.Icc 1 k, χ ((i : ℕ) : ZMod m) with hA
  have htail := LeanLab.HelfgottMajor.StripBound123.norm_tail_le
    (A := A) (M := (m : ℝ))
    (fun k => LeanLab.HelfgottMajor.StripBound123.norm_partialSum_le_modulus χ hχ k) hs N
  have htail' : ‖∑' (n : ℕ), A (n + N + 1) * (((n + N + 1 : ℕ) : ℂ) ^ (-(β : ℂ)) - ((n + N + 2 : ℕ) : ℂ) ^ (-(β : ℂ)))‖ ≤ (m : ℝ) * ((N : ℝ) + 1) ^ (-β) := by
    refine htail.trans ?_
    have hnormβ : ‖(β : ℂ)‖ / (β : ℂ).re = 1 := by
      rw [Complex.norm_real, Complex.ofReal_re, Real.norm_eq_abs, abs_of_pos hβ0]
      field_simp [ne_of_gt hβ0]
    have hpow : (((N + 1 : ℕ) : ℝ)) ^ (-(β : ℂ).re) = ((N : ℝ) + 1) ^ (-β) := by
      simp
    rw [hnormβ, mul_one, hpow]
  have hnormpow : ‖((N + 1 : ℕ) : ℂ) ^ (-(β : ℂ))‖ = ((N : ℝ) + 1) ^ (-β) := by
    rw [Complex.norm_natCast_cpow_of_pos (by omega : 0 < N + 1)]
    have hre : (-(β : ℂ)).re = -β := by simp
    rw [hre]
    push_cast
    rfl
  have hmid : ‖A N * ((N + 1 : ℕ) : ℂ) ^ (-(β : ℂ))‖ ≤ (m : ℝ) * ((N : ℝ) + 1) ^ (-β) := by
    rw [norm_mul, hnormpow]
    exact mul_le_mul_of_nonneg_right
      (LeanLab.HelfgottMajor.StripBound123.norm_partialSum_le_modulus χ hχ N)
      (by positivity)
  have hhead : ‖∑ n ∈ Finset.range N, χ ((n + 1 : ℕ) : ZMod m) * ((n + 1 : ℕ) : ℂ) ^ (-(β : ℂ))‖ ≤ 2 * (m : ℝ) * ((N : ℝ) + 1) ^ (-β) := by
    have h0 : (∑ n ∈ Finset.range N, χ ((n + 1 : ℕ) : ZMod m) * ((n + 1 : ℕ) : ℂ) ^ (-(β : ℂ))) -
        A N * ((N + 1 : ℕ) : ℂ) ^ (-(β : ℂ)) + ∑' (n : ℕ), A (n + N + 1) * (((n + N + 1 : ℕ) : ℂ) ^ (-(β : ℂ)) - ((n + N + 2 : ℕ) : ℂ) ^ (-(β : ℂ))) = 0 := by
      rw [← hmain, hzero]
    have heq : ∑ n ∈ Finset.range N, χ ((n + 1 : ℕ) : ZMod m) * ((n + 1 : ℕ) : ℂ) ^ (-(β : ℂ)) =
        A N * ((N + 1 : ℕ) : ℂ) ^ (-(β : ℂ)) -
        ∑' (n : ℕ), A (n + N + 1) * (((n + N + 1 : ℕ) : ℂ) ^ (-(β : ℂ)) - ((n + N + 2 : ℕ) : ℂ) ^ (-(β : ℂ))) := by
      linear_combination h0
    rw [heq]
    calc ‖A N * ((N + 1 : ℕ) : ℂ) ^ (-(β : ℂ)) - _‖
        ≤ ‖A N * ((N + 1 : ℕ) : ℂ) ^ (-(β : ℂ))‖ + ‖_‖ := norm_sub_le _ _
      _ ≤ _ := by linarith
  have hre : |(∑ n ∈ Finset.range N, χ ((n + 1 : ℕ) : ZMod m) * ((n + 1 : ℕ) : ℂ) ^ (-(β : ℂ))).re| ≤ 2 * (m : ℝ) * ((N : ℝ) + 1) ^ (-β) := (Complex.abs_re_le_norm _).trans hhead
  rw [aux_head_beta_re] at hre
  exact hre
private lemma aux_rpow_sub_ge {δ : ℝ} (h0 : 0 < δ) (h1 : δ ≤ 1) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) : δ * b ^ (δ - 1) * (b - a) ≤ b ^ δ - a ^ δ := by
  rcases lt_or_eq_of_le hab with hlt | rfl
  · have hcont : ContinuousOn (fun x : ℝ => x ^ δ) (Set.Icc a b) := (Real.continuous_rpow_const (q := δ)).continuousOn
    have hdiff : DifferentiableOn ℝ (fun x : ℝ => x ^ δ) (Set.Ioo a b) := fun x hx => (Real.differentiableAt_rpow_const_of_ne δ
        (ne_of_gt (lt_trans ha hx.1))).differentiableWithinAt
    obtain ⟨c, hc, hder⟩ := exists_deriv_eq_slope (f := fun x : ℝ => x ^ δ) hlt hcont hdiff
    rw [Real.deriv_rpow_const] at hder
    have hcb : c ≤ b := hc.2.le
    have hcpos : 0 < c := lt_trans ha hc.1
    have hpow : b ^ (δ - 1) ≤ c ^ (δ - 1) := Real.rpow_le_rpow_of_nonpos hcpos hcb (by linarith)
    have hden : 0 < b - a := sub_pos.mpr hlt
    have hslope : (b ^ δ - a ^ δ) / (b - a) = δ * c ^ (δ - 1) := hder.symm
    have hle : δ * b ^ (δ - 1) ≤ (b ^ δ - a ^ δ) / (b - a) := by
      rw [hslope]
      exact mul_le_mul_of_nonneg_left hpow h0.le
    calc δ * b ^ (δ - 1) * (b - a)
        = (δ * b ^ (δ - 1)) * (b - a) := by ring
      _ ≤ ((b ^ δ - a ^ δ) / (b - a)) * (b - a) := mul_le_mul_of_nonneg_right hle hden.le
      _ = b ^ δ - a ^ δ := div_mul_cancel₀ _ hden.ne'
  · simp
private lemma aux_rpow_sub_le {δ : ℝ} (h0 : 0 < δ) (h1 : δ ≤ 1) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) : b ^ δ - a ^ δ ≤ δ * a ^ (δ - 1) * (b - a) := by
  rcases lt_or_eq_of_le hab with hlt | rfl
  · have hcont : ContinuousOn (fun x : ℝ => x ^ δ) (Set.Icc a b) := (Real.continuous_rpow_const (q := δ)).continuousOn
    have hdiff : DifferentiableOn ℝ (fun x : ℝ => x ^ δ) (Set.Ioo a b) := fun x hx => (Real.differentiableAt_rpow_const_of_ne δ
        (ne_of_gt (lt_trans ha hx.1))).differentiableWithinAt
    obtain ⟨c, hc, hder⟩ := exists_deriv_eq_slope (f := fun x : ℝ => x ^ δ) hlt hcont hdiff
    rw [Real.deriv_rpow_const] at hder
    have hac : a ≤ c := hc.1.le
    have hpow : c ^ (δ - 1) ≤ a ^ (δ - 1) := by
      rcases eq_or_lt_of_le hac with h | h
      · rw [h]
      · exact Real.rpow_le_rpow_of_nonpos ha h.le (by linarith)
    have hden : 0 < b - a := sub_pos.mpr hlt
    have hslope : (b ^ δ - a ^ δ) / (b - a) = δ * c ^ (δ - 1) := hder.symm
    have hle : (b ^ δ - a ^ δ) / (b - a) ≤ δ * a ^ (δ - 1) := by
      rw [hslope]
      exact mul_le_mul_of_nonneg_left hpow h0.le
    calc b ^ δ - a ^ δ = ((b ^ δ - a ^ δ) / (b - a)) * (b - a) := by
          field_simp [hden.ne']
      _ ≤ (δ * a ^ (δ - 1)) * (b - a) := mul_le_mul_of_nonneg_right hle hden.le
      _ = δ * a ^ (δ - 1) * (b - a) := by ring
  · simp
private lemma aux_D_step {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (N : ℕ) (hN : 1 ≤ N) : 0 ≤ ((∑ k ∈ Finset.Icc 1 N, (k : ℝ) ^ (-β)) - (N : ℝ) ^ (1 - β) / (1 - β)) - ((∑ k ∈ Finset.Icc 1 (N + 1), (k : ℝ) ^ (-β)) - ((N + 1 : ℕ) : ℝ) ^ (1 - β) / (1 - β)) ∧ ((∑ k ∈ Finset.Icc 1 N, (k : ℝ) ^ (-β)) - (N : ℝ) ^ (1 - β) / (1 - β)) - ((∑ k ∈ Finset.Icc 1 (N + 1), (k : ℝ) ^ (-β)) - ((N + 1 : ℕ) : ℝ) ^ (1 - β) / (1 - β)) ≤ (N : ℝ) ^ (-β) - ((N + 1 : ℕ) : ℝ) ^ (-β) := by
  set δ := 1 - β with hδ
  have hδ0 : 0 < δ := by linarith
  have hδ1 : δ ≤ 1 := by linarith
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hNle : (N : ℝ) ≤ ((N + 1 : ℕ) : ℝ) := by push_cast; linarith
  have hexp : δ - 1 = -β := by dsimp [δ]; ring
  have hsum : ∑ k ∈ Finset.Icc 1 (N + 1), (k : ℝ) ^ (-β) =
      (∑ k ∈ Finset.Icc 1 N, (k : ℝ) ^ (-β)) + ((N + 1 : ℕ) : ℝ) ^ (-β) := by
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ N + 1)]
  have hlo := aux_rpow_sub_ge hδ0 hδ1 hNpos hNle (a := (N : ℝ)) (b := ((N + 1 : ℕ) : ℝ))
  have hhi := aux_rpow_sub_le hδ0 hδ1 hNpos hNle (a := (N : ℝ)) (b := ((N + 1 : ℕ) : ℝ))
  rw [hexp] at hlo hhi
  have hdiffcast : (((N + 1 : ℕ) : ℝ) - (N : ℝ)) = 1 := by push_cast; ring
  rw [hdiffcast, mul_one] at hlo hhi
  have hcast1 : ((N : ℝ) ^ (1 - β)) = (N : ℝ) ^ δ := by rw [hδ]
  have hcast2 : (((N + 1 : ℕ) : ℝ) ^ (1 - β)) = ((N + 1 : ℕ) : ℝ) ^ δ := by rw [hδ]
  rw [hcast1, hcast2, hsum]
  have hdiffeq : ((∑ k ∈ Finset.Icc 1 N, (k : ℝ) ^ (-β)) - (N : ℝ) ^ δ / δ) -
      ((∑ k ∈ Finset.Icc 1 N, (k : ℝ) ^ (-β)) + ((N + 1 : ℕ) : ℝ) ^ (-β) -
        ((N + 1 : ℕ) : ℝ) ^ δ / δ) =
      ((((N + 1 : ℕ) : ℝ) ^ δ - (N : ℝ) ^ δ) / δ) - ((N + 1 : ℕ) : ℝ) ^ (-β) := by ring
  rw [hdiffeq]
  constructor
  · have h1 : ((N + 1 : ℕ) : ℝ) ^ (-β) ≤ ((((N + 1 : ℕ) : ℝ) ^ δ - (N : ℝ) ^ δ) / δ) := by
      rw [le_div_iff₀ hδ0]; linarith
    linarith
  · have h1 : ((((N + 1 : ℕ) : ℝ) ^ δ - (N : ℝ) ^ δ) / δ) ≤ (N : ℝ) ^ (-β) := by
      rw [div_le_iff₀ hδ0]; linarith
    linarith
private lemma aux_D_lower {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) {N : ℕ} (hN : 1 ≤ N) : - (1 / (1 - β)) ≤ (∑ k ∈ Finset.Icc 1 N, (k : ℝ) ^ (-β)) - (N : ℝ) ^ (1 - β) / (1 - β) := by
  set δ := 1 - β with hδ
  have hδ0 : 0 < δ := by linarith
  have hanti : AntitoneOn (fun x : ℝ => x ^ (-β))
      (Set.Icc ((1 : ℕ) : ℝ) ((N + 1 : ℕ) : ℝ)) := by
    intro x hx y hy hxy
    exact Real.rpow_le_rpow_of_nonpos (by have h := hx.1; norm_num at h; linarith) hxy (by linarith)
  have hint := AntitoneOn.integral_le_sum_Ico (f := fun x : ℝ => x ^ (-β))
    (a := 1) (b := N + 1) (by omega) hanti
  have hintval : ∫ x : ℝ in (1 : ℕ)..((N + 1 : ℕ) : ℝ), x ^ (-β) =
      ((((N + 1 : ℕ) : ℝ) ^ δ - 1) / δ) := by
    rw [integral_rpow (Or.inl (by linarith : (-1 : ℝ) < -β))]
    have hexp : -β + 1 = δ := by dsimp [δ]; ring
    rw [hexp]
    simp [Real.one_rpow]
  have hsumIco : ∑ x ∈ Finset.Ico 1 (N + 1), (x : ℝ) ^ (-β) =
      ∑ k ∈ Finset.Icc 1 N, (k : ℝ) ^ (-β) := by
    rw [Finset.Ico_add_one_right_eq_Icc]
  have hint' : ((((N + 1 : ℕ) : ℝ) ^ δ - 1) / δ) ≤ ∑ k ∈ Finset.Icc 1 N, (k : ℝ) ^ (-β) := by
    rw [← hintval, ← hsumIco]
    exact hint
  have hcastN : (N : ℝ) ^ δ = (N : ℝ) ^ (1 - β) := by rw [hδ]
  rw [hcastN]
  have h2 : (1 : ℝ) ≤ ((N + 1 : ℕ) : ℝ) ^ δ := by
    apply Real.one_le_rpow
    · exact_mod_cast (by omega : 1 ≤ N + 1)
    · exact hδ0.le
  have h3 : (N : ℝ) ^ δ ≤ ((N + 1 : ℕ) : ℝ) ^ δ := by
    apply Real.rpow_le_rpow (by positivity)
    · push_cast; linarith
    · exact hδ0.le
  have h4 : (((N + 1 : ℕ) : ℝ) ^ δ - 1) / δ - (N : ℝ) ^ δ / δ ≥ - (1 / δ) := by
    have heq : (((N + 1 : ℕ) : ℝ) ^ δ - 1) / δ - (N : ℝ) ^ δ / δ =
        ((((N + 1 : ℕ) : ℝ) ^ δ - (N : ℝ) ^ δ) - 1) / δ := by
      field_simp [hδ0.ne']
      ring
    rw [heq]
    have hnum : (-1 : ℝ) ≤ ((N + 1 : ℕ) : ℝ) ^ δ - (N : ℝ) ^ δ - 1 := by linarith
    calc -(1 / δ) = (-1) / δ := by ring
      _ ≤ ((((N + 1 : ℕ) : ℝ) ^ δ - (N : ℝ) ^ δ) - 1) / δ := div_le_div_of_nonneg_right hnum hδ0.le
  have hδeq : (1 / δ) = 1 / (1 - β) := by rw [← hδ]
  rw [← hδeq]
  linarith
private lemma aux_D_limit {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) : ∃ Z : ℝ, (∀ N : ℕ, 1 ≤ N → |(∑ k ∈ Finset.Icc 1 N, (k : ℝ) ^ (-β)) - (N : ℝ) ^ (1 - β) / (1 - β) - Z| ≤ (N : ℝ) ^ (-β)) ∧ Filter.Tendsto (fun N : ℕ => (∑ k ∈ Finset.Icc 1 (N + 1), (k : ℝ) ^ (-β)) - ((N + 1 : ℕ) : ℝ) ^ (1 - β) / (1 - β)) Filter.atTop (nhds Z) := by
  set δ := 1 - β with hδ
  have hδ0 : 0 < δ := by linarith
  let D : ℕ → ℝ := fun N => (∑ k ∈ Finset.Icc 1 N, (k : ℝ) ^ (-β)) - (N : ℝ) ^ (1 - β) / (1 - β)
  have hDsucc : ∀ N : ℕ, 1 ≤ N → D (N + 1) ≤ D N := by
    intro N hN
    have h := (aux_D_step hβ0 hβ1 N hN).1
    dsimp [D]
    linarith
  have hDbound : ∀ N : ℕ, 1 ≤ N → D N - D (N + 1) ≤ (N : ℝ) ^ (-β) - ((N + 1 : ℕ) : ℝ) ^ (-β) := by
    intro N hN
    have h := (aux_D_step hβ0 hβ1 N hN).2
    dsimp [D]
    exact h
  let Dseq : ℕ → ℝ := fun N => D (N + 1)
  have hanti : Antitone Dseq := by
    intro a b hab
    induction b, hab using Nat.le_induction with
    | base => exact le_rfl
    | succ n hn ih =>
      have hstep : Dseq (n + 1) ≤ Dseq n := by
        dsimp [Dseq]
        exact hDsucc (n + 1) (by omega)
      exact hstep.trans ih
  have hbdd : BddBelow (Set.range Dseq) := by
    refine ⟨-(1 / (1 - β)), ?_⟩
    rintro _ ⟨N, rfl⟩
    dsimp [Dseq, D]
    exact aux_D_lower hβ0 hβ1 (N := N + 1) (by omega)
  let Z : ℝ := ⨅ i, Dseq i
  have hlim : Filter.Tendsto Dseq Filter.atTop (nhds Z) := tendsto_atTop_ciInf hanti hbdd
  refine ⟨Z, ?_, ?_⟩
  · intro N hN
    obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
    have hZle : Z ≤ Dseq M := ciInf_le hbdd M
    have hstep2 : ∀ K : ℕ, Dseq M - Dseq (M + K) ≤ ((M + 1 : ℕ) : ℝ) ^ (-β) - ((M + K + 1 : ℕ) : ℝ) ^ (-β) := by
      intro K
      induction K with
      | zero => simp
      | succ J ih =>
        have hb := hDbound (M + J + 1) (by omega)
        have hb' : Dseq (M + J) - Dseq (M + J + 1) ≤ (((M + J + 1 : ℕ) : ℝ) ^ (-β) - ((M + J + 2 : ℕ) : ℝ) ^ (-β)) := by
          dsimp [Dseq]
          have harg : M + J + 1 + 1 = M + J + 2 := by omega
          rw [← harg]
          exact hb
        have hsum := add_le_add ih hb'
        calc Dseq M - Dseq (M + (J + 1))
            = (Dseq M - Dseq (M + J)) + (Dseq (M + J) - Dseq (M + J + 1)) := by ring
          _ ≤ (((M + 1 : ℕ) : ℝ) ^ (-β) - ((M + J + 1 : ℕ) : ℝ) ^ (-β)) + (((M + J + 1 : ℕ) : ℝ) ^ (-β) - ((M + J + 2 : ℕ) : ℝ) ^ (-β)) := hsum
          _ = ((M + 1 : ℕ) : ℝ) ^ (-β) - ((M + J + 1 + 1 : ℕ) : ℝ) ^ (-β) := by ring
    have hlim' : Filter.Tendsto (fun K : ℕ => Dseq M - Dseq (M + K)) Filter.atTop (nhds (Dseq M - Z)) := by
      have hcomp : Filter.Tendsto (fun K : ℕ => M + K) Filter.atTop Filter.atTop := by
        have h : Filter.Tendsto (fun K : ℕ => K + M) Filter.atTop Filter.atTop := Filter.tendsto_add_atTop_nat M
        simpa [add_comm] using h
      exact tendsto_const_nhds.sub (hlim.comp hcomp)
    have hbound : Dseq M - Z ≤ ((M + 1 : ℕ) : ℝ) ^ (-β) := by
      refine le_of_tendsto' hlim' (fun K => ?_)
      have hle := hstep2 K
      have hpos : (0 : ℝ) ≤ ((M + K + 1 : ℕ) : ℝ) ^ (-β) := Real.rpow_nonneg (by positivity) _
      linarith
    have habs : |Dseq M - Z| ≤ ((M + 1 : ℕ) : ℝ) ^ (-β) := by
      rw [abs_of_nonneg (sub_nonneg.mpr hZle)]
      exact hbound
    simpa [Dseq, D] using habs
  · simpa [Dseq, D] using hlim
private lemma aux_D_real_bound {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) : ∃ Z : ℝ, ∀ u : ℝ, 1 ≤ u → |(∑ k ∈ Finset.Icc 1 ⌊u⌋₊, (k : ℝ) ^ (-β)) - u ^ (1 - β) / (1 - β) - Z| ≤ 4 * u ^ (-β) := by
  set δ := 1 - β with hδ
  have hδ0 : 0 < δ := by linarith
  have hδ1 : δ ≤ 1 := by linarith
  obtain ⟨Z, hZ, -⟩ := aux_D_limit hβ0 hβ1
  refine ⟨Z, ?_⟩
  intro u hu
  have hu0 : 0 < u := lt_of_lt_of_le zero_lt_one hu
  let N := ⌊u⌋₊
  have hN : 1 ≤ N := Nat.le_floor (by simpa using hu)
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hNle : (N : ℝ) ≤ u := Nat.floor_le (by linarith)
  have hNu : u ≤ (N : ℝ) + 1 := by
    have := Nat.lt_floor_add_one u
    linarith
  have hNZ := hZ N hN
  have hcast : u ^ δ = u ^ (1 - β) := by rw [hδ]
  have hcastN : (N : ℝ) ^ δ = (N : ℝ) ^ (1 - β) := by rw [hδ]
  have hup : 0 ≤ u ^ δ - (N : ℝ) ^ δ := by
    apply sub_nonneg.mpr
    exact Real.rpow_le_rpow (le_of_lt hNpos) hNle hδ0.le
  have hup2 : u ^ δ - (N : ℝ) ^ δ ≤ δ * (N : ℝ) ^ (-β) := by
    have h := aux_rpow_sub_le hδ0 hδ1 hNpos hNle (a := (N : ℝ)) (b := u)
    have hexp : δ - 1 = -β := by dsimp [δ]; ring
    rw [hexp] at h
    have hdiff : u - (N : ℝ) ≤ 1 := by linarith
    calc u ^ δ - (N : ℝ) ^ δ ≤ δ * (N : ℝ) ^ (-β) * (u - (N : ℝ)) := h
      _ ≤ δ * (N : ℝ) ^ (-β) * 1 := by gcongr
      _ = δ * (N : ℝ) ^ (-β) := by ring
  have hdiffeq : (∑ k ∈ Finset.Icc 1 N, (k : ℝ) ^ (-β)) - u ^ (1 - β) / (1 - β) - Z =
      ((∑ k ∈ Finset.Icc 1 N, (k : ℝ) ^ (-β)) - (N : ℝ) ^ (1 - β) / (1 - β) - Z) -
        (u ^ (1 - β) - (N : ℝ) ^ (1 - β)) / (1 - β) := by
    field_simp
    ring
  rw [hdiffeq]
  have hquot : (u ^ (1 - β) - (N : ℝ) ^ (1 - β)) / (1 - β) = (u ^ δ - (N : ℝ) ^ δ) / δ := by
    rw [← hcast, ← hcastN, ← hδ]
  have hquot_le : (u ^ δ - (N : ℝ) ^ δ) / δ ≤ (N : ℝ) ^ (-β) := by
    rw [div_le_iff₀ hδ0]
    linarith
  have hquot0 : 0 ≤ (u ^ δ - (N : ℝ) ^ δ) / δ := div_nonneg hup hδ0.le
  have hNge : u / 2 ≤ (N : ℝ) := by
    rcases le_or_gt 2 u with hu2 | hu2
    · have hfloor : u - 1 ≤ (N : ℝ) := by linarith [hNu]
      linarith
    · have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
      linarith
  have hpow_le : (N : ℝ) ^ (-β) ≤ 2 * u ^ (-β) := by
    have hpos2 : (0 : ℝ) < u / 2 := by positivity
    have hpow : (N : ℝ) ^ (-β) ≤ (u / 2) ^ (-β) := Real.rpow_le_rpow_of_nonpos hpos2 hNge (by linarith : -β ≤ 0)
    have hhalf : (u / 2) ^ (-β) ≤ 2 * u ^ (-β) := by
      rw [Real.div_rpow (le_of_lt hu0) (by norm_num : (0 : ℝ) ≤ 2) (-β), Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), div_inv_eq_mul]
      have h2β : (2 : ℝ) ^ β ≤ 2 := by
        simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hβ1.le
      have huβ : (0 : ℝ) ≤ u ^ (-β) := Real.rpow_nonneg hu0.le _
      calc u ^ (-β) * (2 : ℝ) ^ β ≤ u ^ (-β) * 2 := by gcongr
        _ = 2 * u ^ (-β) := by ring
    exact hpow.trans hhalf
  have hNge2 : |(∑ k ∈ Finset.Icc 1 N, (k : ℝ) ^ (-β)) - (N : ℝ) ^ (1 - β) / (1 - β) - Z| ≤ 2 * u ^ (-β) := hNZ.trans hpow_le
  rw [hquot, abs_le]
  constructor
  · have := (abs_le.mp hNge2).1
    linarith
  · have := (abs_le.mp hNge2).2
    linarith
private lemma aux_sum_dvd_eq_sum_div (f g : ℕ → ℝ) (M : ℕ) : (∑ n ∈ Finset.Icc 1 M, ∑ d ∈ n.divisors, f d * g (n / d)) = ∑ d ∈ Finset.Icc 1 M, f d * (∑ k ∈ Finset.Icc 1 (M / d), g k) := by
  classical
  simp_rw [Finset.mul_sum]
  rw [← Finset.sum_sigma (s := Finset.Icc 1 M) (t := fun n : ℕ => n.divisors)
    (f := fun x : Sigma fun _ : ℕ => ℕ => f x.2 * g (x.1 / x.2))]
  rw [← Finset.sum_sigma (s := Finset.Icc 1 M) (t := fun d : ℕ => Finset.Icc 1 (M / d))
    (f := fun x : Sigma fun _ : ℕ => ℕ => f x.1 * g x.2)]
  refine Finset.sum_bij (fun x _ => (⟨x.2, x.1 / x.2⟩ : Sigma fun _ : ℕ => ℕ)) ?_ ?_ ?_ ?_
  · intro x hx
    simp only [Finset.mem_sigma, Finset.mem_Icc, Nat.mem_divisors] at hx ⊢
    obtain ⟨⟨hx1, hxM⟩, hdvd, hxn⟩ := hx
    have hdpos : 0 < x.2 := by
      rcases Nat.eq_zero_or_pos x.2 with h | h
      · exfalso
        have hz : x.1 = 0 := by
          have hh := hdvd
          rw [h] at hh
          exact Nat.zero_dvd.mp hh
        omega
      · exact h
    obtain ⟨k, hk⟩ := hdvd
    have hk1 : 1 ≤ k := by
      rcases Nat.eq_zero_or_pos k with h | h
      · rw [h, mul_zero] at hk
        omega
      · exact h
    have hx2le : x.2 ≤ x.1 := by
      rw [hk]
      exact Nat.le_mul_of_pos_right x.2 (by omega : 0 < k)
    refine ⟨⟨hdpos, hx2le.trans hxM⟩, ?_, ?_⟩
    · exact (Nat.le_div_iff_mul_le hdpos).mpr (by simpa using hx2le)
    · exact Nat.div_le_div_right hxM
  · intro x1 hx1 x2 hx2 heq
    simp only [Finset.mem_sigma, Finset.mem_Icc, Nat.mem_divisors] at hx1 hx2
    obtain ⟨h2, h1⟩ := Sigma.mk.inj_iff.mp heq
    have hx1pos : 0 < x1.2 := by
      rcases Nat.eq_zero_or_pos x1.2 with h | h
      · exfalso
        have hz : x1.1 = 0 := by
          have hh := hx1.2.1
          rw [h] at hh
          exact Nat.zero_dvd.mp hh
        omega
      · exact h
    have hn1 : x1.1 = x1.2 * (x1.1 / x1.2) := (Nat.mul_div_cancel' hx1.2.1).symm
    have hn2 : x2.1 = x2.2 * (x2.1 / x2.2) := (Nat.mul_div_cancel' hx2.2.1).symm
    have hq : x1.1 / x1.2 = x2.1 / x2.2 := eq_of_heq h1
    cases x1 with | mk n1 d1 =>
      cases x2 with | mk n2 d2 =>
        simp only at h2 hq hn1 hn2 ⊢
        subst h2
        have h12 : n1 = n2 := by rw [hn1, hn2, hq]
        subst h12
        rfl
  · intro y hy
    simp only [Finset.mem_sigma, Finset.mem_Icc] at hy
    obtain ⟨⟨hd1, hdM⟩, ⟨hk1, hkM⟩⟩ := hy
    have hdpos : 0 < y.1 := by omega
    have hprod : y.1 * y.2 ≤ M := by
      have := (Nat.le_div_iff_mul_le hdpos).mp hkM
      rwa [mul_comm] at this
    have hprod1 : 1 ≤ y.1 * y.2 := Nat.one_le_iff_ne_zero.mpr (mul_ne_zero (by omega) (by omega))
    refine ⟨⟨y.1 * y.2, y.1⟩, ?_, ?_⟩
    · rw [Finset.mem_sigma]
      exact ⟨Finset.mem_Icc.mpr ⟨hprod1, hprod⟩,
        by rw [Nat.mem_divisors]; exact ⟨dvd_mul_right y.1 y.2, mul_ne_zero (by omega) (by omega)⟩⟩
    · cases y with | mk m d =>
        simp only
        congr 1
        exact Nat.mul_div_cancel_left d hdpos
  · intro x hx
    simp
private lemma aux_hyperbola (f g : ℕ → ℝ) (M : ℕ) (hM : 1 ≤ M) : (∑ n ∈ Finset.Icc 1 M, ∑ d ∈ n.divisors, f d * g (n / d)) = (∑ d ∈ Finset.Icc 1 (Nat.sqrt M), f d * (∑ k ∈ Finset.Icc 1 (M / d), g k)) + (∑ k ∈ Finset.Icc 1 (Nat.sqrt M), g k * (∑ d ∈ Finset.Icc 1 (M / k), f d)) - (∑ d ∈ Finset.Icc 1 (Nat.sqrt M), f d) * (∑ k ∈ Finset.Icc 1 (Nat.sqrt M), g k) := by
  classical
  rw [aux_sum_dvd_eq_sum_div f g M]
  set y := Nat.sqrt M with hy
  have hyM : y ≤ M := Nat.sqrt_le_self M
  have hsplit : (∑ d ∈ Finset.Icc 1 M, f d * (∑ k ∈ Finset.Icc 1 (M / d), g k)) =
      (∑ d ∈ Finset.Icc 1 y, f d * (∑ k ∈ Finset.Icc 1 (M / d), g k)) + (∑ d ∈ Finset.Ioc y M, f d * (∑ k ∈ Finset.Icc 1 (M / d), g k)) := by
    have h := Finset.sum_Ioc_consecutive (fun d : ℕ => f d * (∑ k ∈ Finset.Icc 1 (M / d), g k))
      (Nat.zero_le y) hyM
    have h0y : Finset.Ioc 0 y = Finset.Icc 1 y := by
      rw [← Finset.Icc_add_one_left_eq_Ioc (0 : ℕ) y]; simp
    have h0M : Finset.Ioc 0 M = Finset.Icc 1 M := by
      rw [← Finset.Icc_add_one_left_eq_Ioc (0 : ℕ) M]; simp
    rw [h0y, h0M] at h
    linarith
  have hypos : 0 < y := by
    have hMpos : 0 < M := by omega
    by_contra h
    have hy0 : y = 0 := by omega
    have : M < (y + 1) ^ 2 := Nat.lt_succ_sqrt' M
    rw [hy0] at this
    norm_num at this
    omega
  have hquot_le : ∀ d ∈ Finset.Ioc y M, M / d ≤ y := by
    intro d hd
    obtain ⟨hdy, hdM⟩ := Finset.mem_Ioc.mp hd
    have hdpos : 0 < d := by omega
    by_contra h
    have h1 : y + 1 ≤ M / d := by omega
    have h2 : d * (y + 1) ≤ M := by
      have h2' := (Nat.le_div_iff_mul_le hdpos).mp h1
      rwa [mul_comm] at h2'
    have h3 : (y + 1) ^ 2 ≤ d * (y + 1) := by
      rw [pow_two]
      exact Nat.mul_le_mul_right (y + 1) (by omega)
    have h4 : M < (y + 1) ^ 2 := by
      simpa [hy, pow_two] using Nat.lt_succ_sqrt' M
    omega
  have hsecond : (∑ d ∈ Finset.Ioc y M, f d * (∑ k ∈ Finset.Icc 1 (M / d), g k)) =
      (∑ k ∈ Finset.Icc 1 y, g k * (∑ d ∈ Finset.Icc 1 (M / k), f d)) -
      (∑ k ∈ Finset.Icc 1 y, g k) * (∑ d ∈ Finset.Icc 1 y, f d) := by
    have hFilt : ∀ d ∈ Finset.Ioc y M, (∑ k ∈ Finset.Icc 1 (M / d), g k) =
          ∑ k ∈ Finset.Icc 1 y, (if k ≤ M / d then g k else 0) := by
      intro d hd
      have hq := hquot_le d hd
      rw [← Finset.sum_filter]
      congr 1
      ext k
      simp only [Finset.mem_filter, Finset.mem_Icc]
      constructor
      · intro hk; exact ⟨⟨hk.1, le_trans hk.2 hq⟩, hk.2⟩
      · intro hk; exact ⟨hk.1.1, hk.2⟩
    have hswap : (∑ d ∈ Finset.Ioc y M, f d * (∑ k ∈ Finset.Icc 1 (M / d), g k)) =
        ∑ k ∈ Finset.Icc 1 y, g k * (∑ d ∈ Finset.Ioc y M, if k ≤ M / d then f d else 0) := by
      calc (∑ d ∈ Finset.Ioc y M, f d * (∑ k ∈ Finset.Icc 1 (M / d), g k))
          = ∑ d ∈ Finset.Ioc y M, f d * (∑ k ∈ Finset.Icc 1 y, (if k ≤ M / d then g k else 0)) := by
            refine Finset.sum_congr rfl fun d hd => ?_
            rw [hFilt d hd]
        _ = ∑ d ∈ Finset.Ioc y M, ∑ k ∈ Finset.Icc 1 y, f d * (if k ≤ M / d then g k else 0) := by
            refine Finset.sum_congr rfl fun d _ => ?_
            rw [Finset.mul_sum]
        _ = ∑ k ∈ Finset.Icc 1 y, ∑ d ∈ Finset.Ioc y M, f d * (if k ≤ M / d then g k else 0) := Finset.sum_comm
        _ = ∑ k ∈ Finset.Icc 1 y, g k * (∑ d ∈ Finset.Ioc y M, if k ≤ M / d then f d else 0) := by
            refine Finset.sum_congr rfl fun k hk => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun d hd => ?_
            by_cases hle : k ≤ M / d <;> simp [hle, mul_comm]
    have hinner : ∀ k ∈ Finset.Icc 1 y, (∑ d ∈ Finset.Ioc y M, if k ≤ M / d then f d else 0) =
          (∑ d ∈ Finset.Icc 1 (M / k), f d) - (∑ d ∈ Finset.Icc 1 y, f d) := by
      intro k hk
      have hkpos : 0 < k := by have := (Finset.mem_Icc.mp hk).1; omega
      have hky : k ≤ y := (Finset.mem_Icc.mp hk).2
      have hMk : y ≤ M / k := by
        rw [Nat.le_div_iff_mul_le hkpos]
        calc y * k ≤ y * y := Nat.mul_le_mul_left y hky
          _ = y ^ 2 := by ring
          _ ≤ M := by simpa [hy, pow_two] using Nat.sqrt_le' M
      have hMkle : M / k ≤ M := Nat.div_le_self M k
      have heq : (∑ d ∈ Finset.Ioc y M, if k ≤ M / d then f d else 0) =
          ∑ d ∈ (Finset.Ioc y M).filter (fun d => k ≤ M / d), f d := by
        rw [Finset.sum_filter]
      rw [heq]
      have hset : (Finset.Ioc y M).filter (fun d => k ≤ M / d) = Finset.Ioc y (M / k) := by
        ext d
        simp only [Finset.mem_filter, Finset.mem_Ioc]
        constructor
        · intro hd
          have hdpos : 0 < d := by omega
          have hkd : k ≤ M / d := hd.2
          have h1 : k * d ≤ M := (Nat.le_div_iff_mul_le hdpos).mp hkd
          refine ⟨hd.1.1, ?_⟩
          exact (Nat.le_div_iff_mul_le hkpos).mpr (by
            calc d * k = k * d := mul_comm d k
              _ ≤ M := h1)
        · intro hd
          have hdpos : 0 < d := by omega
          have h1 : d * k ≤ M := (Nat.le_div_iff_mul_le hkpos).mp hd.2
          refine ⟨⟨hd.1, le_trans hd.2 hMkle⟩, ?_⟩
          exact (Nat.le_div_iff_mul_le hdpos).mpr (by
            calc k * d = d * k := mul_comm k d
              _ ≤ M := h1)
      rw [hset]
      have hIoc0y : Finset.Ioc 0 y = Finset.Icc 1 y := by
        rw [← Finset.Icc_add_one_left_eq_Ioc (0 : ℕ) y]; simp
      have hIoc0Mk : Finset.Ioc 0 (M / k) = Finset.Icc 1 (M / k) := by
        rw [← Finset.Icc_add_one_left_eq_Ioc (0 : ℕ) (M / k)]; simp
      have hcons := Finset.sum_Ioc_consecutive f (Nat.zero_le y) hMk
      rw [hIoc0y, hIoc0Mk] at hcons
      linarith
    rw [hswap]
    calc (∑ k ∈ Finset.Icc 1 y, g k * (∑ d ∈ Finset.Ioc y M, if k ≤ M / d then f d else 0))
        = ∑ k ∈ Finset.Icc 1 y, g k * ((∑ d ∈ Finset.Icc 1 (M / k), f d) -
            (∑ d ∈ Finset.Icc 1 y, f d)) := by
          refine Finset.sum_congr rfl fun k hk => ?_
          rw [hinner k hk]
      _ = (∑ k ∈ Finset.Icc 1 y, g k * (∑ d ∈ Finset.Icc 1 (M / k), f d)) -
          (∑ k ∈ Finset.Icc 1 y, g k) * (∑ d ∈ Finset.Icc 1 y, f d) := by
          rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun k _ => ?_
          ring
  rw [hsplit, hsecond]
  ring
set_option maxHeartbeats 1000000 in
private lemma aux_T_approx {m : ℕ} [NeZero m] (χ : DirichletCharacter ℂ m) (hχ : χ ≠ 1) (hq : χ * χ = 1) {β : ℝ} (hβ0 : 0 < β) (hβhalf : 1 / 2 ≤ β) (hβ1 : β < 1) (hzero : χ.LFunction (β : ℂ) = 0) {x : ℝ} (hx : 8 ≤ x) : |(∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (∑ d ∈ n.divisors, (χ ((d : ℕ) : ZMod m)).re) * (n : ℝ) ^ (-β)) - (χ.LFunction 1).re * x ^ (1 - β) / (1 - β)| ≤ 100 * (m : ℝ) * x ^ ((1 - β) - 1 / 2) / (1 - β) := by
  classical
  have hδ0 : 0 < 1 - β := by linarith
  have hx0 : 0 < x := by linarith
  set M := ⌊x⌋₊ with hM
  have hM1 : 1 ≤ M := Nat.le_floor (by norm_num; linarith)
  have hMx : (M : ℝ) ≤ x := Nat.floor_le (by linarith)
  have hxM : x < (M : ℝ) + 1 := Nat.lt_floor_add_one x
  set y := Nat.sqrt M with hy
  have hM8 : 8 ≤ M := Nat.le_floor (by push_cast; linarith)
  have hy2 : 2 ≤ y := by
    rw [hy, Nat.le_sqrt]
    omega
  have hypos : 0 < y := by omega
  have hyM : y ≤ M := Nat.sqrt_le_self M
  have hy_le_sqrt : (y : ℝ) ≤ Real.sqrt x := by
    rw [Real.le_sqrt (by positivity) (by positivity)]
    have hsq : ((y : ℕ) : ℝ) ^ 2 ≤ (M : ℝ) := by
      have := Nat.sqrt_le' M
      exact_mod_cast (by simpa [hy, pow_two] using this)
    linarith
  have hy_ge : Real.sqrt x / 2 ≤ (y : ℝ) := by
    have hx_le : x ≤ (2 * (y : ℝ)) ^ 2 := by
      have hMlt : M < (y + 1) ^ 2 := by
        simpa [hy, pow_two] using Nat.lt_succ_sqrt' M
      have hMltR : (M : ℝ) + 1 ≤ (2 * (y : ℝ)) ^ 2 := by
        have h1 : M + 1 ≤ (y + 1) ^ 2 := by omega
        have h2 : ((M : ℝ) + 1) ≤ (((y + 1) ^ 2 : ℕ) : ℝ) := by exact_mod_cast h1
        have h3 : (((y + 1) ^ 2 : ℕ) : ℝ) = ((y : ℝ) + 1) ^ 2 := by push_cast; ring
        have hy2r : (2 : ℝ) ≤ (y : ℝ) := by exact_mod_cast hy2
        have h4 : ((y : ℝ) + 1) ^ 2 ≤ (2 * (y : ℝ)) ^ 2 := by nlinarith
        linarith
      linarith
    have hsqrt := Real.sqrt_le_sqrt hx_le
    rw [Real.sqrt_sq_eq_abs, abs_of_nonneg (by positivity)] at hsqrt
    linarith
  let f : ℕ → ℝ := fun d => (χ ((d : ℕ) : ZMod m)).re * (d : ℝ) ^ (-β)
  let g : ℕ → ℝ := fun k => (k : ℝ) ^ (-β)
  let A : ℕ → ℝ := fun u => ∑ d ∈ Finset.Icc 1 u, f d
  let B : ℕ → ℝ := fun u => ∑ k ∈ Finset.Icc 1 u, g k
  let σ : ℕ → ℝ := fun u => ∑ d ∈ Finset.Icc 1 u, (χ ((d : ℕ) : ZMod m)).re / (d : ℝ)
  let ℓ : ℝ := (χ.LFunction 1).re
  have hTeq : (∑ n ∈ Finset.Icc 1 M, (∑ d ∈ n.divisors, (χ ((d : ℕ) : ZMod m)).re) * (n : ℝ) ^ (-β)) =
      ∑ n ∈ Finset.Icc 1 M, ∑ d ∈ n.divisors, f d * g (n / d) := by
    refine Finset.sum_congr rfl fun n hn => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun d hd => ?_
    have hdvd : d ∣ n := Nat.dvd_of_mem_divisors hd
    have hdpos : 0 < d := Nat.pos_of_mem_divisors hd
    have hcast : (n : ℝ) = (d : ℝ) * ((n / d : ℕ) : ℝ) := by
      have h := Nat.mul_div_cancel' hdvd
      calc (n : ℝ) = ((d * (n / d) : ℕ) : ℝ) := by rw [h]
        _ = (d : ℝ) * ((n / d : ℕ) : ℝ) := by push_cast; ring
    show (χ ((d : ℕ) : ZMod m)).re * (n : ℝ) ^ (-β) =
      f d * g (n / d)
    dsimp [f, g]
    rw [hcast, Real.mul_rpow (by positivity) (by positivity)]
    ring
  have hT := hTeq
  rw [aux_hyperbola f g M hM1] at hT
  obtain ⟨Z, hZ⟩ := aux_D_real_bound hβ0 hβ1
  have hfloor : ∀ d : ℕ, ⌊x / (d : ℝ)⌋₊ = M / d := by
    intro d
    rw [hM]
    exact Nat.floor_div_natCast x d
  have hxd_ge : ∀ d ∈ Finset.Icc 1 y, 1 ≤ x / (d : ℝ) := by
    intro d hd
    have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
    have hdy : d ≤ y := (Finset.mem_Icc.mp hd).2
    have hdpos : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
    rw [le_div_iff₀ hdpos]
    have hd_le : (d : ℝ) ≤ Real.sqrt x := by
      have : (d : ℝ) ≤ (y : ℝ) := by exact_mod_cast hdy
      exact this.trans hy_le_sqrt
    have h1 : (1 : ℝ) ≤ Real.sqrt x := by
      rw [Real.le_sqrt (by norm_num) (by positivity)]; linarith
    calc (1 : ℝ) * (d : ℝ) = d := by ring
      _ ≤ Real.sqrt x := hd_le
      _ ≤ Real.sqrt x * Real.sqrt x := by nlinarith [Real.sqrt_nonneg x]
      _ = x := Real.mul_self_sqrt hx0.le
  have hZxd : ∀ d ∈ Finset.Icc 1 y,
      |B (M / d) - (x / d) ^ (1 - β) / (1 - β) - Z| ≤ 4 * (x / d) ^ (-β) := by
    intro d hd
    have h := hZ (x / d) (hxd_ge d hd)
    have hfl : ⌊x / (d : ℝ)⌋₊ = M / d := hfloor d
    have hBeq : B (M / d) = ∑ k ∈ Finset.Icc 1 ⌊x / (d : ℝ)⌋₊, (k : ℝ) ^ (-β) := by
      dsimp [B, g]; rw [hfl]
    rw [hBeq]
    exact h
  have hS1 : (∑ d ∈ Finset.Icc 1 y, f d * B (M / d)) =
      (x ^ (1 - β) / (1 - β)) * σ y + Z * A y + ∑ d ∈ Finset.Icc 1 y, f d * (B (M / d) - (x / d) ^ (1 - β) / (1 - β) - Z) := by
    have hsumA : Z * A y = ∑ d ∈ Finset.Icc 1 y, Z * f d := by
      dsimp [A]; rw [Finset.mul_sum]
    have hsumσ : (x ^ (1 - β) / (1 - β)) * σ y =
        ∑ d ∈ Finset.Icc 1 y, (x ^ (1 - β) / (1 - β)) * ((χ ((d : ℕ) : ZMod m)).re / (d : ℝ)) := by
      dsimp [σ]; rw [Finset.mul_sum]
    rw [hsumA, hsumσ, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun d hd => ?_
    have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
    have hdpos : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
    have hxd : (x / d) ^ (1 - β) = x ^ (1 - β) / (d : ℝ) ^ (1 - β) := Real.div_rpow (le_of_lt hx0) (le_of_lt hdpos) (1 - β)
    have hprod : (d : ℝ) ^ (-β) * ((d : ℝ) ^ (1 - β))⁻¹ = (d : ℝ)⁻¹ := by
      rw [← Real.rpow_neg hdpos.le (1 - β), ← Real.rpow_add hdpos]
      have hexp : -β + -(1 - β) = -1 := by ring
      rw [hexp, Real.rpow_neg_one]
    have hkey : (x ^ (1 - β) / (1 - β)) * ((χ ((d : ℕ) : ZMod m)).re / (d : ℝ)) =
        f d * ((x / d) ^ (1 - β) / (1 - β)) := by
      rw [hxd]
      dsimp [f]
      calc (x ^ (1 - β) / (1 - β)) * ((χ ((d : ℕ) : ZMod m)).re / (d : ℝ))
          = (x ^ (1 - β) / (1 - β)) * (χ ((d : ℕ) : ZMod m)).re * (d : ℝ)⁻¹ := by ring
        _ = (x ^ (1 - β) / (1 - β)) * (χ ((d : ℕ) : ZMod m)).re * ((d : ℝ) ^ (-β) * ((d : ℝ) ^ (1 - β))⁻¹) := by rw [hprod]
        _ = ((χ ((d : ℕ) : ZMod m)).re * (d : ℝ) ^ (-β)) * ((x ^ (1 - β) / (d : ℝ) ^ (1 - β)) / (1 - β)) := by ring
    calc f d * B (M / d)
        = f d * ((x / d) ^ (1 - β) / (1 - β) + Z + (B (M / d) - (x / d) ^ (1 - β) / (1 - β) - Z)) := by ring
      _ = f d * ((x / d) ^ (1 - β) / (1 - β)) + Z * f d + f d * (B (M / d) - (x / d) ^ (1 - β) / (1 - β) - Z) := by ring
      _ = (x ^ (1 - β) / (1 - β)) * ((χ ((d : ℕ) : ZMod m)).re / (d : ℝ)) + Z * f d + f d * (B (M / d) - (x / d) ^ (1 - β) / (1 - β) - Z) := by rw [← hkey]
  have hTdec : (∑ n ∈ Finset.Icc 1 M, (∑ d ∈ n.divisors, (χ ((d : ℕ) : ZMod m)).re) * (n : ℝ) ^ (-β)) -
        ℓ * x ^ (1 - β) / (1 - β) =
      -(x ^ (1 - β) / (1 - β)) * (ℓ - σ y) + (∑ d ∈ Finset.Icc 1 y, f d * (B (M / d) - (x / d) ^ (1 - β) / (1 - β) - Z)) + (∑ k ∈ Finset.Icc 1 y, g k * A (M / k)) + A y * (Z - B y) := by
    rw [hT]
    rw [show (∑ d ∈ Finset.Icc 1 (Nat.sqrt M), f d * (∑ k ∈ Finset.Icc 1 (M / d), g k)) =
        ∑ d ∈ Finset.Icc 1 y, f d * B (M / d) from by rw [hy]]
    rw [show (∑ k ∈ Finset.Icc 1 (Nat.sqrt M), g k * (∑ d ∈ Finset.Icc 1 (M / k), f d)) =
        ∑ k ∈ Finset.Icc 1 y, g k * A (M / k) from by rw [hy]]
    rw [show (∑ d ∈ Finset.Icc 1 (Nat.sqrt M), f d) * (∑ k ∈ Finset.Icc 1 (Nat.sqrt M), g k) =
        A y * B y from by rw [hy]]
    rw [hS1]
    dsimp [ℓ]
    ring
  have hchi : ∀ x : ZMod m, |(χ x).re| ≤ 1 := aux_chi_re_abs_le_one χ
  have hR1 : |∑ d ∈ Finset.Icc 1 y, f d * (B (M / d) - (x / d) ^ (1 - β) / (1 - β) - Z)| ≤ 4 * x ^ ((1 - β) - 1 / 2) := by
    have hpt : ∀ d ∈ Finset.Icc 1 y,
        |f d * (B (M / d) - (x / d) ^ (1 - β) / (1 - β) - Z)| ≤ 4 * x ^ (-β) := by
      intro d hd
      have hdpos : (0 : ℝ) < d := by
        have := (Finset.mem_Icc.mp hd).1; exact_mod_cast (by omega : 0 < d)
      have hxd : 1 ≤ x / (d : ℝ) := hxd_ge d hd
      have hE := hZxd d hd
      have hdf : |f d| ≤ (d : ℝ) ^ (-β) := by
        dsimp [f]
        rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos hdpos _)]
        simpa using mul_le_mul_of_nonneg_right (aux_chi_re_abs_le_one χ ((d : ℕ) : ZMod m))
          (Real.rpow_nonneg hdpos.le (-β))
      calc |f d * (B (M / d) - (x / d) ^ (1 - β) / (1 - β) - Z)|
          = |f d| * |B (M / d) - (x / d) ^ (1 - β) / (1 - β) - Z| := abs_mul _ _
        _ ≤ (d : ℝ) ^ (-β) * (4 * (x / d) ^ (-β)) := by gcongr
        _ = 4 * ((d : ℝ) ^ (-β) * (x / d) ^ (-β)) := by ring
        _ = 4 * x ^ (-β) := by
            have hdx : (x / d) ^ (-β) = x ^ (-β) * (d : ℝ) ^ β := by
              rw [Real.div_rpow (le_of_lt hx0) (le_of_lt hdpos) (-β), Real.rpow_neg (le_of_lt hdpos)]
              rw [div_eq_mul_inv, inv_inv]
            rw [hdx]
            have hdd : (d : ℝ) ^ (-β) * (d : ℝ) ^ β = 1 := by
              rw [← Real.rpow_add hdpos]
              simp
            calc 4 * ((d : ℝ) ^ (-β) * (x ^ (-β) * (d : ℝ) ^ β))
                = 4 * x ^ (-β) * ((d : ℝ) ^ (-β) * (d : ℝ) ^ β) := by ring
              _ = 4 * x ^ (-β) := by rw [hdd]; ring
    calc |∑ d ∈ Finset.Icc 1 y, f d * (B (M / d) - (x / d) ^ (1 - β) / (1 - β) - Z)|
        ≤ ∑ d ∈ Finset.Icc 1 y, |f d * (B (M / d) - (x / d) ^ (1 - β) / (1 - β) - Z)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ d ∈ Finset.Icc 1 y, (4 * x ^ (-β)) := Finset.sum_le_sum hpt
      _ = (y : ℝ) * (4 * x ^ (-β)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
          congr 1
          simp [Nat.card_Icc]
      _ ≤ Real.sqrt x * (4 * x ^ (-β)) := by gcongr
      _ = 4 * x ^ ((1 - β) - 1 / 2) := by
          have hsq : Real.sqrt x = x ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow x
          rw [hsq, show (1 - β) - 1 / 2 = 1 / 2 - β by ring]
          calc x ^ (1 / 2 : ℝ) * (4 * x ^ (-β)) = 4 * (x ^ (1 / 2 : ℝ) * x ^ (-β)) := by ring
            _ = 4 * x ^ (1 / 2 - β) := by rw [← Real.rpow_add hx0]; ring_nf
  have hS2b : |∑ k ∈ Finset.Icc 1 y, g k * A (M / k)| ≤ 2 * (m : ℝ) * x ^ ((1 - β) - 1 / 2) := by
    have hpt : ∀ k ∈ Finset.Icc 1 y,
        |g k * A (M / k)| ≤ 2 * (m : ℝ) * x ^ (-β) := by
      intro k hk
      have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
      have hky : k ≤ y := (Finset.mem_Icc.mp hk).2
      have hkpos : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
      have hAb := aux_tail_beta_bound χ hχ hβ0 hβ1 hzero (M / k)
      have hfl : ⌊x / (k : ℝ)⌋₊ = M / k := hfloor k
      have hxover : x / (k : ℝ) < ((M / k : ℕ) : ℝ) + 1 := by
        have := Nat.lt_floor_add_one (x / (k : ℝ))
        rw [hfl] at this
        exact this
      have hpow := Real.rpow_le_rpow_of_nonpos
        (show (0 : ℝ) < x / k by positivity) (le_of_lt hxover) (by linarith : -β ≤ 0)
      have hA' : |A (M / k)| ≤ 2 * (m : ℝ) * (x / k) ^ (-β) := by
        calc |A (M / k)| ≤ 2 * (m : ℝ) * (((M / k : ℕ) : ℝ) + 1) ^ (-β) := hAb
          _ ≤ 2 * (m : ℝ) * (x / k) ^ (-β) := by gcongr
      have hgk : |g k| = (k : ℝ) ^ (-β) := by
        dsimp [g]; exact abs_of_pos (Real.rpow_pos_of_pos hkpos _)
      calc |g k * A (M / k)| = |g k| * |A (M / k)| := abs_mul _ _
        _ ≤ (k : ℝ) ^ (-β) * (2 * (m : ℝ) * (x / k) ^ (-β)) := by
            rw [hgk]; exact mul_le_mul_of_nonneg_left hA' (by positivity)
        _ = 2 * (m : ℝ) * ((k : ℝ) ^ (-β) * (x / k) ^ (-β)) := by ring
        _ = 2 * (m : ℝ) * x ^ (-β) := by
            have hdx : (x / k) ^ (-β) = x ^ (-β) * (k : ℝ) ^ β := by
              rw [Real.div_rpow (le_of_lt hx0) (le_of_lt hkpos) (-β), Real.rpow_neg (le_of_lt hkpos)]
              rw [div_eq_mul_inv, inv_inv]
            rw [hdx]
            have hkk : (k : ℝ) ^ (-β) * (k : ℝ) ^ β = 1 := by
              rw [← Real.rpow_add hkpos]; simp
            calc 2 * (m : ℝ) * ((k : ℝ) ^ (-β) * (x ^ (-β) * (k : ℝ) ^ β))
                = 2 * (m : ℝ) * x ^ (-β) * ((k : ℝ) ^ (-β) * (k : ℝ) ^ β) := by ring
              _ = 2 * (m : ℝ) * x ^ (-β) := by rw [hkk]; ring
    calc |∑ k ∈ Finset.Icc 1 y, g k * A (M / k)|
        ≤ ∑ k ∈ Finset.Icc 1 y, |g k * A (M / k)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k ∈ Finset.Icc 1 y, (2 * (m : ℝ) * x ^ (-β)) := Finset.sum_le_sum hpt
      _ = (y : ℝ) * (2 * (m : ℝ) * x ^ (-β)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
          congr 1
          simp [Nat.card_Icc]
      _ ≤ Real.sqrt x * (2 * (m : ℝ) * x ^ (-β)) := by gcongr
      _ = 2 * (m : ℝ) * x ^ ((1 - β) - 1 / 2) := by
          have hsq : Real.sqrt x = x ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow x
          rw [hsq, show (1 - β) - 1 / 2 = 1 / 2 - β by ring]
          calc x ^ (1 / 2 : ℝ) * (2 * (m : ℝ) * x ^ (-β))
              = 2 * (m : ℝ) * (x ^ (1 / 2 : ℝ) * x ^ (-β)) := by ring
            _ = 2 * (m : ℝ) * x ^ (1 / 2 - β) := by rw [← Real.rpow_add hx0]; ring_nf
  have hAyb : |A y| ≤ 2 * (m : ℝ) * (y : ℝ) ^ (-β) := by
    have h := aux_tail_beta_bound χ hχ hβ0 hβ1 hzero y
    have hy1 : (y : ℝ) + 1 ≥ (y : ℝ) := by linarith
    have hpos : (0 : ℝ) < (y : ℝ) := by exact_mod_cast hypos
    have hle : ((y : ℝ) + 1) ^ (-β) ≤ (y : ℝ) ^ (-β) := Real.rpow_le_rpow_of_nonpos hpos hy1 (by linarith : -β ≤ 0)
    have hAeq : A y = ∑ d ∈ Finset.Icc 1 y, (χ ((d : ℕ) : ZMod m)).re * (d : ℝ) ^ (-β) := rfl
    rw [hAeq]
    calc |∑ d ∈ Finset.Icc 1 y, (χ ((d : ℕ) : ZMod m)).re * (d : ℝ) ^ (-β)|
        ≤ 2 * (m : ℝ) * ((y : ℝ) + 1) ^ (-β) := h
      _ ≤ 2 * (m : ℝ) * (y : ℝ) ^ (-β) := by gcongr
  have hByZ : |B y - Z| ≤ (y : ℝ) ^ (1 - β) / (1 - β) + 4 * (y : ℝ) ^ (-β) := by
    have hy1 : 1 ≤ (y : ℝ) := by exact_mod_cast hypos
    have h := hZ (y : ℝ) hy1
    have hfl : ⌊(y : ℝ)⌋₊ = y := by simp
    rw [hfl] at h
    have hB : B y = ∑ k ∈ Finset.Icc 1 y, (k : ℝ) ^ (-β) := rfl
    rw [hB]
    have hposa : 0 ≤ (y : ℝ) ^ (1 - β) / (1 - β) := by positivity
    have h' := abs_le.mp h
    rw [abs_le]
    constructor <;> linarith [h'.1, h'.2]
  have hthird : |A y * (Z - B y)| ≤ 36 * (m : ℝ) * x ^ ((1 - β) - 1 / 2) / (1 - β) := by
    have h1 : |A y * (Z - B y)| = |A y| * |B y - Z| := by
      rw [abs_mul, abs_sub_comm]
    have hZle : |B y - Z| ≤ (y : ℝ) ^ (1 - β) / (1 - β) + 4 * (y : ℝ) ^ (-β) := hByZ
    have hprod := mul_le_mul hAyb hZle (abs_nonneg _) (by positivity)
    have hyposR : (0 : ℝ) < (y : ℝ) := by exact_mod_cast hypos
    have hexp1 : (2 * (m : ℝ) * (y : ℝ) ^ (-β)) * ((y : ℝ) ^ (1 - β) / (1 - β)) =
        2 * (m : ℝ) * ((y : ℝ) ^ (1 - 2 * β)) / (1 - β) := by
      have hy1 : (y : ℝ) ^ (-β) * (y : ℝ) ^ (1 - β) = (y : ℝ) ^ (1 - 2 * β) := by
        rw [← Real.rpow_add hyposR]
        congr 1
        ring
      calc 2 * (m : ℝ) * (y : ℝ) ^ (-β) * ((y : ℝ) ^ (1 - β) / (1 - β))
          = (2 * (m : ℝ) / (1 - β)) * ((y : ℝ) ^ (-β) * (y : ℝ) ^ (1 - β)) := by ring
        _ = (2 * (m : ℝ) / (1 - β)) * (y : ℝ) ^ (1 - 2 * β) := by rw [hy1]
        _ = 2 * (m : ℝ) * (y : ℝ) ^ (1 - 2 * β) / (1 - β) := by ring
    have hexp2 : (2 * (m : ℝ) * (y : ℝ) ^ (-β)) * (4 * (y : ℝ) ^ (-β)) =
        8 * (m : ℝ) * (y : ℝ) ^ (-2 * β) := by
      have hy2 : (y : ℝ) ^ (-β) * (y : ℝ) ^ (-β) = (y : ℝ) ^ (-2 * β) := by
        rw [← Real.rpow_add hyposR]
        congr 1
        ring
      calc 2 * (m : ℝ) * (y : ℝ) ^ (-β) * (4 * (y : ℝ) ^ (-β))
          = 8 * (m : ℝ) * ((y : ℝ) ^ (-β) * (y : ℝ) ^ (-β)) := by ring
        _ = 8 * (m : ℝ) * (y : ℝ) ^ (-2 * β) := by rw [hy2]
    have hsqrtX_ge1 : 1 ≤ Real.sqrt x := by
      rw [Real.le_sqrt (by norm_num) (by positivity)]; linarith
    have h1le : (y : ℝ) ^ (1 - 2 * β) ≤ 2 * x ^ ((1 - β) - 1 / 2) := by
      have hbase : (0 : ℝ) < Real.sqrt x / 2 := by positivity
      have hle := Real.rpow_le_rpow_of_nonpos hbase hy_ge (show 1 - 2 * β ≤ 0 by linarith)
      have hrew : (Real.sqrt x / 2) ^ (1 - 2 * β) =
          x ^ ((1 - β) - 1 / 2) * 2 ^ (2 * β - 1) := by
        rw [Real.div_rpow (le_of_lt (Real.sqrt_pos.mpr hx0)) (by norm_num : (0:ℝ) ≤ 2) (1 - 2 * β)]
        rw [Real.sqrt_eq_rpow]
        rw [← Real.rpow_mul hx0.le]
        rw [show (1 / 2 : ℝ) * (1 - 2 * β) = (1 - β) - 1 / 2 by ring]
        rw [div_eq_mul_inv]
        rw [show 1 - 2 * β = -(2 * β - 1) by ring, Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2)]
        rw [inv_inv]
      have h2le : (2 : ℝ) ^ (2 * β - 1) ≤ 2 := by
        have h21 : (1 : ℝ) ≤ 2 := by norm_num
        have hexp : 2 * β - 1 ≤ 1 := by linarith
        simpa using Real.rpow_le_rpow_of_exponent_le h21 hexp
      rw [hrew] at hle
      calc (y : ℝ) ^ (1 - 2 * β) ≤ x ^ ((1 - β) - 1 / 2) * 2 ^ (2 * β - 1) := hle
        _ ≤ x ^ ((1 - β) - 1 / 2) * 2 := by gcongr
        _ = 2 * x ^ ((1 - β) - 1 / 2) := by ring
    have h2le : (y : ℝ) ^ (-2 * β) ≤ 4 * x ^ ((1 - β) - 1 / 2) := by
      have hbase : (0 : ℝ) < Real.sqrt x / 2 := by positivity
      have hle := Real.rpow_le_rpow_of_nonpos hbase hy_ge (by linarith : -2 * β ≤ 0)
      have hrew : (Real.sqrt x / 2) ^ (-2 * β) =
          x ^ (-β) * 2 ^ (2 * β) := by
        rw [Real.div_rpow (le_of_lt (Real.sqrt_pos.mpr hx0)) (by norm_num : (0:ℝ) ≤ 2) (-2 * β)]
        rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hx0.le]
        rw [show (1 / 2 : ℝ) * (-2 * β) = -β by ring]
        rw [div_eq_mul_inv]
        rw [show -2 * β = -(2 * β) by ring, Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2)]
        rw [inv_inv]
      have h2le : (2 : ℝ) ^ (2 * β) ≤ 4 := by
        have h2β : (2 : ℝ) ^ (2 * β) ≤ (2 : ℝ) ^ (2 : ℝ) := by
          apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
          linarith
        have h22 : (2 : ℝ) ^ (2 : ℝ) = 4 := by norm_num
        rw [h22] at h2β
        exact h2β
      have hxle : x ^ (-β) ≤ x ^ ((1 - β) - 1 / 2) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
      rw [hrew] at hle
      calc (y : ℝ) ^ (-2 * β) ≤ x ^ (-β) * 2 ^ (2 * β) := hle
        _ ≤ x ^ ((1 - β) - 1 / 2) * 4 := by gcongr
        _ = 4 * x ^ ((1 - β) - 1 / 2) := by ring
    have hAynonneg : (0 : ℝ) ≤ |A y| := abs_nonneg _
    have hprod2 : |A y| * |B y - Z| ≤ (2 * (m : ℝ) * (y : ℝ) ^ (-β)) * ((y : ℝ) ^ (1 - β) / (1 - β) + 4 * (y : ℝ) ^ (-β)) := hprod
    rw [h1]
    calc |A y| * |B y - Z|
        ≤ (2 * (m : ℝ) * (y : ℝ) ^ (-β)) * ((y : ℝ) ^ (1 - β) / (1 - β) + 4 * (y : ℝ) ^ (-β)) := hprod2
      _ = (2 * (m : ℝ) * (y : ℝ) ^ (1 - 2 * β)) / (1 - β) + 8 * (m : ℝ) * (y : ℝ) ^ (-2 * β) := by
          rw [mul_add, hexp1, hexp2]
      _ ≤ (2 * (m : ℝ) * (2 * x ^ ((1 - β) - 1 / 2))) / (1 - β) + 8 * (m : ℝ) * (4 * x ^ ((1 - β) - 1 / 2)) := by
          gcongr
      _ = 4 * (m : ℝ) * x ^ ((1 - β) - 1 / 2) / (1 - β) + 32 * (m : ℝ) * x ^ ((1 - β) - 1 / 2) := by ring
      _ ≤ 4 * (m : ℝ) * x ^ ((1 - β) - 1 / 2) / (1 - β) + 32 * (m : ℝ) * x ^ ((1 - β) - 1 / 2) / (1 - β) := by
          have hge1 : (1 : ℝ) ≤ 1 / (1 - β) := by
            rw [le_div_iff₀ hδ0]; linarith
          have hpos : 0 ≤ 32 * (m : ℝ) * x ^ ((1 - β) - 1 / 2) := by positivity
          have h2 := mul_le_mul_of_nonneg_left hge1 hpos
          rw [mul_one] at h2
          have h2' : 32 * (m : ℝ) * x ^ ((1 - β) - 1 / 2) ≤ 32 * (m : ℝ) * x ^ ((1 - β) - 1 / 2) / (1 - β) := by
            simpa [div_eq_mul_inv] using h2
          linarith
      _ = 36 * (m : ℝ) * x ^ ((1 - β) - 1 / 2) / (1 - β) := by ring
  have htail1 : |(x ^ (1 - β) / (1 - β)) * (ℓ - σ y)| ≤ 4 * (m : ℝ) * x ^ ((1 - β) - 1 / 2) / (1 - β) := by
    have htail := aux_tail_one_bound χ hχ y
    have hℓeq : ℓ = (χ.LFunction 1).re := rfl
    rw [hℓeq]
    have hσ : σ y = ∑ d ∈ Finset.Icc 1 y, (χ ((d : ℕ) : ZMod m)).re / (d : ℝ) := rfl
    rw [hσ]
    have hpos : (0 : ℝ) < x ^ (1 - β) / (1 - β) := by positivity
    calc |(x ^ (1 - β) / (1 - β)) * (ℓ - σ y)|
        = (x ^ (1 - β) / (1 - β)) * |ℓ - σ y| := by rw [abs_mul, abs_of_pos hpos]
      _ ≤ (x ^ (1 - β) / (1 - β)) * (2 * (m : ℝ) / ((y : ℝ) + 1)) := by gcongr
      _ ≤ (x ^ (1 - β) / (1 - β)) * (2 * (m : ℝ) / (y : ℝ)) := by gcongr; linarith
      _ ≤ (x ^ (1 - β) / (1 - β)) * (2 * (m : ℝ) / (Real.sqrt x / 2)) := by
          gcongr
      _ = 4 * (m : ℝ) * x ^ ((1 - β) - 1 / 2) / (1 - β) := by
          rw [Real.sqrt_eq_rpow]
          have h1 : (2 * (m : ℝ) / (x ^ (1 / 2 : ℝ) / 2)) =
              4 * (m : ℝ) * x ^ (-(1 / 2 : ℝ)) := by
            rw [Real.rpow_neg hx0.le]
            field_simp
            ring
          rw [h1]
          have h2 : x ^ (1 - β) * x ^ (-(1 / 2 : ℝ)) = x ^ ((1 - β) - 1 / 2) := by
            rw [← Real.rpow_add hx0]
            congr 1
          rw [show (x ^ (1 - β) / (1 - β)) * (4 * (m : ℝ) * x ^ (-(1 / 2 : ℝ))) =
              (4 * (m : ℝ) / (1 - β)) * (x ^ (1 - β) * x ^ (-(1 / 2 : ℝ))) by ring, h2]
          ring
  have habs : |(∑ n ∈ Finset.Icc 1 M, (∑ d ∈ n.divisors, (χ ((d : ℕ) : ZMod m)).re) * (n : ℝ) ^ (-β)) -
        ℓ * x ^ (1 - β) / (1 - β)| ≤
      |(x ^ (1 - β) / (1 - β)) * (ℓ - σ y)| +
        |∑ d ∈ Finset.Icc 1 y, f d * (B (M / d) - (x / d) ^ (1 - β) / (1 - β) - Z)| +
        |∑ k ∈ Finset.Icc 1 y, g k * A (M / k)| +
        |A y * (Z - B y)| := by
    rw [hTdec]
    have h1 := abs_add_le (-(x ^ (1 - β) / (1 - β)) * (ℓ - σ y) + (∑ d ∈ Finset.Icc 1 y, f d * (B (M / d) - (x / d) ^ (1 - β) / (1 - β) - Z)) + (∑ k ∈ Finset.Icc 1 y, g k * A (M / k))) (A y * (Z - B y))
    have h2 := abs_add_le (-(x ^ (1 - β) / (1 - β)) * (ℓ - σ y) + (∑ d ∈ Finset.Icc 1 y, f d * (B (M / d) - (x / d) ^ (1 - β) / (1 - β) - Z)))
      (∑ k ∈ Finset.Icc 1 y, g k * A (M / k))
    have h3 := abs_add_le (-(x ^ (1 - β) / (1 - β)) * (ℓ - σ y))
      (∑ d ∈ Finset.Icc 1 y, f d * (B (M / d) - (x / d) ^ (1 - β) / (1 - β) - Z))
    have hneg : |-(x ^ (1 - β) / (1 - β)) * (ℓ - σ y)| =
        |(x ^ (1 - β) / (1 - β)) * (ℓ - σ y)| := by rw [neg_mul, abs_neg]
    linarith
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne m)
  have hsum := habs
  have hδpos := hδ0
  have hA1 := htail1
  have hA2 := hR1
  have hA3 := hS2b
  have hA4 := hthird
  have hinvδ : (1 : ℝ) ≤ 1 / (1 - β) := by rw [le_div_iff₀ hδ0]; linarith
  have hxpospow : (0 : ℝ) ≤ x ^ ((1 - β) - 1 / 2) := Real.rpow_nonneg hx0.le _
  have hR1' : 4 * x ^ ((1 - β) - 1 / 2) ≤ 4 * (m : ℝ) * x ^ ((1 - β) - 1 / 2) / (1 - β) := by
    have hmul : x ^ ((1 - β) - 1 / 2) ≤ (m : ℝ) * x ^ ((1 - β) - 1 / 2) := by
      simpa using mul_le_mul_of_nonneg_right hm1 hxpospow
    have h2 := mul_le_mul_of_nonneg_left hmul (by norm_num : (0 : ℝ) ≤ 4)
    rw [div_eq_mul_inv]
    have h4 : 4 * x ^ ((1 - β) - 1 / 2) ≤ 4 * ((m : ℝ) * x ^ ((1 - β) - 1 / 2)) := by
      simpa [mul_assoc] using h2
    have h0 : 0 ≤ 4 * ((m : ℝ) * x ^ ((1 - β) - 1 / 2)) := by positivity
    calc 4 * x ^ ((1 - β) - 1 / 2)
        ≤ 4 * ((m : ℝ) * x ^ ((1 - β) - 1 / 2)) := h4
      _ = 4 * ((m : ℝ) * x ^ ((1 - β) - 1 / 2)) * 1 := by ring
      _ ≤ 4 * ((m : ℝ) * x ^ ((1 - β) - 1 / 2)) * (1 - β)⁻¹ := by
          exact mul_le_mul_of_nonneg_left (by rw [← one_div]; exact hinvδ) h0
      _ = 4 * (m : ℝ) * x ^ ((1 - β) - 1 / 2) / (1 - β) := by rw [div_eq_mul_inv]; ring
  have hS2' : 2 * (m : ℝ) * x ^ ((1 - β) - 1 / 2) ≤ 2 * (m : ℝ) * x ^ ((1 - β) - 1 / 2) / (1 - β) := by
    have h0 : 0 ≤ 2 * (m : ℝ) * x ^ ((1 - β) - 1 / 2) := by positivity
    rw [div_eq_mul_inv]
    calc 2 * (m : ℝ) * x ^ ((1 - β) - 1 / 2)
        = 2 * (m : ℝ) * x ^ ((1 - β) - 1 / 2) * 1 := by ring
      _ ≤ 2 * (m : ℝ) * x ^ ((1 - β) - 1 / 2) * (1 - β)⁻¹ := by
          exact mul_le_mul_of_nonneg_left (by rw [← one_div]; exact hinvδ) h0
  have hA2' : |∑ d ∈ Finset.Icc 1 y, f d * (B (M / d) - (x / d) ^ (1 - β) / (1 - β) - Z)| ≤ 4 * (m : ℝ) * x ^ ((1 - β) - 1 / 2) / (1 - β) := hA2.trans hR1'
  have hA3' : |∑ k ∈ Finset.Icc 1 y, g k * A (M / k)| ≤ 2 * (m : ℝ) * x ^ ((1 - β) - 1 / 2) / (1 - β) := hA3.trans hS2'
  have hfac : 0 ≤ (m : ℝ) * x ^ ((1 - β) - 1 / 2) / (1 - β) := by positivity
  have h46 : |∑ n ∈ Finset.Icc 1 M, (∑ d ∈ n.divisors, (χ ((d : ℕ) : ZMod m)).re) * (n : ℝ) ^ (-β) -
        ℓ * x ^ (1 - β) / (1 - β)| ≤ 46 * (m : ℝ) * x ^ ((1 - β) - 1 / 2) / (1 - β) := by
    have hsum4 := add_le_add (add_le_add (add_le_add hA1 hA2') hA3') hA4
    refine habs.trans (hsum4.trans ?_)
    have heq : 4 * (m : ℝ) * x ^ ((1 - β) - 1 / 2) / (1 - β) +
        4 * (m : ℝ) * x ^ ((1 - β) - 1 / 2) / (1 - β) +
        2 * (m : ℝ) * x ^ ((1 - β) - 1 / 2) / (1 - β) +
        36 * (m : ℝ) * x ^ ((1 - β) - 1 / 2) / (1 - β) =
        46 * (m : ℝ) * x ^ ((1 - β) - 1 / 2) / (1 - β) := by ring
    linarith [heq]
  have h46le : 46 * (m : ℝ) * x ^ ((1 - β) - 1 / 2) / (1 - β) ≤ 100 * (m : ℝ) * x ^ ((1 - β) - 1 / 2) / (1 - β) := by
    have hmul := mul_le_mul_of_nonneg_right (show (46 : ℝ) ≤ 100 by norm_num) hfac
    have e1 : 46 * ((m : ℝ) * x ^ ((1 - β) - 1 / 2) / (1 - β)) =
        46 * (m : ℝ) * x ^ ((1 - β) - 1 / 2) / (1 - β) := by ring
    have e2 : 100 * ((m : ℝ) * x ^ ((1 - β) - 1 / 2) / (1 - β)) =
        100 * (m : ℝ) * x ^ ((1 - β) - 1 / 2) / (1 - β) := by ring
    linarith
  exact h46.trans h46le
private lemma aux_geom_exp_sum_le {p : ℕ} (hp : 2 ≤ p) (K : Finset ℕ) (hK : ∀ k ∈ K, 2 ≤ k) : ∑ k ∈ K, ((p : ℝ)⁻¹) ^ k ≤ 2 / (p : ℝ) ^ 2 := by
  have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 1 < p)
  have hp0 : (0 : ℝ) < (p : ℝ) := by linarith
  have hr0 : 0 ≤ (p : ℝ)⁻¹ := by positivity
  have hr1 : (p : ℝ)⁻¹ < 1 := by
    rw [inv_eq_one_div]
    simpa using one_div_lt_one_div_of_lt zero_lt_one hp1
  have hterm : ∀ k ∈ K, ((p : ℝ)⁻¹) ^ k ≤ ((p : ℝ)⁻¹) ^ 2 * ((p : ℝ)⁻¹) ^ (k - 2) := by
    intro k hk
    have hk2 : 2 ≤ k := hK k hk
    conv_lhs => rw [show k = 2 + (k - 2) by omega]
    rw [pow_add]
  have hinj : Set.InjOn (fun k : ℕ => k - 2) ↑K := by
    intro a ha b hb hab
    have ha2 := hK a (by simpa using ha)
    have hb2 := hK b (by simpa using hb)
    simp only at hab
    omega
  have himg : ∑ k ∈ K, ((p : ℝ)⁻¹) ^ (k - 2) =
      ∑ j ∈ K.image (fun k => k - 2), ((p : ℝ)⁻¹) ^ j := (Finset.sum_image (f := fun j : ℕ => ((p : ℝ)⁻¹) ^ j)
      (g := fun k : ℕ => k - 2) hinj).symm
  have hgeo : ∑ j ∈ K.image (fun k => k - 2), ((p : ℝ)⁻¹) ^ j ≤ (1 - (p : ℝ)⁻¹)⁻¹ := by
    rw [← tsum_geometric_of_lt_one hr0 hr1]
    exact (summable_geometric_of_lt_one hr0 hr1).sum_le_tsum _ (fun j _ => by positivity)
  calc ∑ k ∈ K, ((p : ℝ)⁻¹) ^ k
      ≤ ∑ k ∈ K, ((p : ℝ)⁻¹) ^ 2 * ((p : ℝ)⁻¹) ^ (k - 2) := Finset.sum_le_sum hterm
    _ = ((p : ℝ)⁻¹) ^ 2 * ∑ k ∈ K, ((p : ℝ)⁻¹) ^ (k - 2) := by rw [Finset.mul_sum]
    _ = ((p : ℝ)⁻¹) ^ 2 * ∑ j ∈ K.image (fun k => k - 2), ((p : ℝ)⁻¹) ^ j := by rw [himg]
    _ ≤ ((p : ℝ)⁻¹) ^ 2 * (1 - (p : ℝ)⁻¹)⁻¹ := by
        gcongr
    _ ≤ 2 / (p : ℝ) ^ 2 := by
        have h1 : ((p : ℝ)⁻¹) ^ 2 * (1 - (p : ℝ)⁻¹)⁻¹ =
            1 / ((p : ℝ) * ((p : ℝ) - 1)) := by
          field_simp [hp0.ne']
        have hp2R : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
        have h2 : (1 : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) ≤ 2 / (p : ℝ) ^ 2 := by
          rw [div_le_div_iff₀ (by nlinarith) (by positivity)]
          nlinarith [hp2R]
        linarith
private lemma aux_inv_sq_tail_le {L : ℝ} (hL : 2 ≤ L) (P : Finset ℕ) (hP : ∀ p ∈ P, Nat.Prime p ∧ L < (p : ℝ)) : ∑ p ∈ P, 1 / (p : ℝ) ^ 2 ≤ 2 / L := by
  classical
  by_cases hPe : P = ∅
  · rw [hPe]; simp
    exact div_nonneg (by norm_num) (by linarith)
  have hne : P.Nonempty := Finset.nonempty_iff_ne_empty.mpr hPe
  let a := ⌊L⌋₊
  have ha2 : 2 ≤ a := by
    have : (2 : ℕ) ≤ ⌊L⌋₊ := Nat.le_floor (by exact_mod_cast hL)
    simpa [a] using this
  let M := P.sup id
  have hMge : a + 1 ≤ M := by
    obtain ⟨p, hp⟩ := hne
    have hpge : a + 1 ≤ p := by
      have hfloor : (a : ℝ) ≤ L := Nat.floor_le (by linarith)
      have := lt_of_le_of_lt hfloor (hP p hp).2
      have : a < p := by exact_mod_cast this
      omega
    exact le_trans hpge (Finset.le_sup (f := id) hp)
  have hsub : P ⊆ Finset.Icc (a + 1) M := by
    intro p hp
    refine Finset.mem_Icc.mpr ⟨?_, Finset.le_sup (f := id) hp⟩
    have hfloor : (a : ℝ) ≤ L := Nat.floor_le (by linarith)
    have := lt_of_le_of_lt hfloor (hP p hp).2
    have : a < p := by exact_mod_cast this
    omega
  have hterm : ∀ n ∈ Finset.Icc (a + 1) M, 1 / (n : ℝ) ^ 2 ≤ 1 / ((n : ℝ) - 1) - 1 / (n : ℝ) := by
    intro n hn
    have hn2 : 2 ≤ n := by have := (Finset.mem_Icc.mp hn).1; omega
    have hn2r : (2 : ℝ) ≤ n := by exact_mod_cast hn2
    have hnpos : (0 : ℝ) < n := by linarith
    have h1 : 1 / (n : ℝ) ^ 2 ≤ 1 / ((n : ℝ) * ((n : ℝ) - 1)) := by
      apply one_div_le_one_div_of_le (by nlinarith)
      nlinarith
    have h2 : 1 / ((n : ℝ) * ((n : ℝ) - 1)) = 1 / ((n : ℝ) - 1) - 1 / (n : ℝ) := by
      field_simp [hnpos.ne', show (n : ℝ) - 1 ≠ 0 by linarith]
      ring
    linarith
  have htel : ∑ n ∈ Finset.Icc (a + 1) M, (1 / ((n : ℝ) - 1) - 1 / (n : ℝ)) =
      1 / (a : ℝ) - 1 / (M : ℝ) := by
    have htel' : ∀ k : ℕ, a + 1 ≤ k → ∑ n ∈ Finset.Icc (a + 1) k, (1 / ((n : ℝ) - 1) - 1 / (n : ℝ)) =
          1 / (a : ℝ) - 1 / (k : ℝ) := by
      intro k hk
      induction k, hk using Nat.le_induction with
      | base =>
        rw [Finset.Icc_self, Finset.sum_singleton]
        have hapos : (0 : ℝ) < a := by exact_mod_cast (by omega : 0 < a)
        have hne1 : (a : ℝ) + 1 - 1 ≠ 0 := by ring_nf; exact ne_of_gt hapos
        have hne2 : (a : ℝ) + 1 ≠ 0 := by positivity
        push_cast
        rw [show ((a : ℝ) + 1) - 1 = (a : ℝ) by ring]
      | succ k hk ih =>
        rw [Finset.sum_Icc_succ_top (by omega : a + 1 ≤ k + 1), ih]
        have hkpos : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
        have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
        push_cast
        rw [show ((k : ℝ) + 1) - 1 = (k : ℝ) by ring]
        field_simp [hkpos.ne', hk1.ne']
        ring
    exact htel' M hMge
  have hsum1 : ∑ p ∈ P, 1 / (p : ℝ) ^ 2 ≤ ∑ n ∈ Finset.Icc (a + 1) M, 1 / (n : ℝ) ^ 2 := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun n _ _ => by positivity)
  have hsum2 : ∑ n ∈ Finset.Icc (a + 1) M, 1 / (n : ℝ) ^ 2 ≤ ∑ n ∈ Finset.Icc (a + 1) M, (1 / ((n : ℝ) - 1) - 1 / (n : ℝ)) := Finset.sum_le_sum hterm
  have hMpos : (0 : ℝ) < M := by exact_mod_cast (by omega : 0 < M)
  have hLle : L ≤ 2 * (a : ℝ) := by
    have h1 : (a : ℝ) ≤ L := Nat.floor_le (by linarith)
    have h2 : L < (a : ℝ) + 1 := Nat.lt_floor_add_one L
    have ha1 : (1 : ℝ) ≤ a := by exact_mod_cast (by omega : 1 ≤ a)
    linarith
  have hapos : (0 : ℝ) < a := by exact_mod_cast (by omega : 0 < a)
  have hfin : 1 / (a : ℝ) ≤ 2 / L := by
    rw [div_le_div_iff₀ hapos (by linarith)]
    linarith
  calc ∑ p ∈ P, 1 / (p : ℝ) ^ 2
      ≤ ∑ n ∈ Finset.Icc (a + 1) M, 1 / (n : ℝ) ^ 2 := hsum1
    _ ≤ ∑ n ∈ Finset.Icc (a + 1) M, (1 / ((n : ℝ) - 1) - 1 / (n : ℝ)) := hsum2
    _ = 1 / (a : ℝ) - 1 / (M : ℝ) := htel
    _ ≤ 1 / (a : ℝ) := by linarith [one_div_pos.mpr hMpos]
    _ ≤ 2 / L := hfin
private lemma aux_composite_bound {X : ℝ} (hX : 3 ≤ X) {a b : ℝ} (ha : 6 ≤ a) (hab : a ≤ b) : ∑ n ∈ (Finset.Icc ⌈X ^ a⌉₊ ⌊X ^ b⌋₊).filter (fun n : ℕ => IsPrimePow n ∧ ¬ Nat.Prime n), 1 / (n : ℝ) ≤ 10 * b / X := by
  classical
  have hX0 : 0 < X := by linarith
  have hX1 : 1 ≤ X := by linarith
  have hb0 : 0 < b := by linarith
  have hlogX1 : 1 ≤ Real.log X := by
    rw [Real.le_log_iff_exp_le hX0]; linarith [Real.exp_one_lt_d9]
  let S0 := (Finset.Icc ⌈X ^ a⌉₊ ⌊X ^ b⌋₊).filter
      (fun n : ℕ => IsPrimePow n ∧ ¬ Nat.Prime n)
  obtain ⟨T, hTsum, hTpair⟩ := sum_primePow_eq (S := S0)
      (fun n hn => (Finset.mem_filter.mp hn).2.1) (fun n => 1 / (n : ℝ))
  have hsum1 : ∑ n ∈ S0, 1 / (n : ℝ) = ∑ x ∈ T, 1 / ((x.1 : ℝ) ^ (x.2 + 1)) := by
    rw [hTsum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Nat.cast_pow]
  rw [hsum1]
  have hprop : ∀ x ∈ T, x.1.Prime ∧ 2 ≤ x.2 + 1 ∧ X ^ a ≤ (x.1 : ℝ) ^ (x.2 + 1) ∧ (x.1 : ℝ) ^ (x.2 + 1) ≤ X ^ b := by
    intro x hx
    obtain ⟨hp, hmem⟩ := hTpair x hx
    obtain ⟨hIcc, hIP, hnotp⟩ := Finset.mem_filter.mp hmem
    have hbounds := Finset.mem_Icc.mp hIcc
    have hlow : X ^ a ≤ ((x.1 ^ (x.2 + 1) : ℕ) : ℝ) := (Nat.le_ceil (X ^ a)).trans (by exact_mod_cast hbounds.1)
    have hhigh : ((x.1 ^ (x.2 + 1) : ℕ) : ℝ) ≤ X ^ b := (Nat.le_floor_iff (Real.rpow_nonneg hX0.le b)).mp hbounds.2
    have hk2 : 2 ≤ x.2 + 1 := by
      by_contra h
      have hk1 : x.2 + 1 = 1 := by omega
      have hval : x.1 ^ (x.2 + 1) = x.1 := by rw [hk1, pow_one]
      have hp' : Nat.Prime (x.1 ^ (x.2 + 1)) := by rw [hval]; exact hp
      exact hnotp hp'
    refine ⟨hp, hk2, by simpa [Nat.cast_pow] using hlow, by simpa [Nat.cast_pow] using hhigh⟩
  let L : ℝ := X ^ (a / 2)
  let Tsmall := T.filter (fun x => (x.1 : ℝ) ≤ L)
  let Tbig := T.filter (fun x => ¬ (x.1 : ℝ) ≤ L)
  have hsplit : (∑ x ∈ Tsmall, 1 / ((x.1 : ℝ) ^ (x.2 + 1))) + ∑ x ∈ Tbig, 1 / ((x.1 : ℝ) ^ (x.2 + 1)) =
      ∑ x ∈ T, 1 / ((x.1 : ℝ) ^ (x.2 + 1)) := by
    simpa [Tsmall, Tbig] using (Finset.sum_filter_add_sum_filter_not T
      (fun x => (x.1 : ℝ) ≤ L) (fun x => 1 / ((x.1 : ℝ) ^ (x.2 + 1))))
  have hsmall : ∑ x ∈ Tsmall, 1 / ((x.1 : ℝ) ^ (x.2 + 1)) ≤ 4 * b / X := by
    have hpt : ∀ x ∈ Tsmall, 1 / ((x.1 : ℝ) ^ (x.2 + 1)) ≤ X ^ (-a) := by
      intro x hx
      have hp := hprop x (Finset.mem_filter.mp hx).1
      have h1 : 1 / ((x.1 : ℝ) ^ (x.2 + 1)) ≤ 1 / X ^ a := one_div_le_one_div_of_le (Real.rpow_pos_of_pos hX0 a) hp.2.2.1
      have h2 : 1 / X ^ a = X ^ (-a) := by rw [Real.rpow_neg hX0.le, one_div]
      linarith
    have hcard : (Tsmall.card : ℝ) ≤ 4 * b * L * X := by
      have hsub_prod : Tsmall ⊆ (Tsmall.image Prod.fst) ×ˢ (Tsmall.image Prod.snd) := by
        intro x hx
        exact Finset.mem_product.mpr
          ⟨Finset.mem_image_of_mem _ hx, Finset.mem_image_of_mem _ hx⟩
      have hc1 : ((Tsmall.image Prod.fst).card : ℝ) ≤ 2 * L := by
        have hsub : Tsmall.image Prod.fst ⊆ Finset.range (⌊L⌋₊ + 1) := by
          intro p hp
          obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hp
          have hxle : (x.1 : ℝ) ≤ L := (Finset.mem_filter.mp hx).2
          simp only [Finset.mem_range]
          exact Nat.lt_succ_of_le (Nat.le_floor hxle)
        have hcardrange : (Finset.range (⌊L⌋₊ + 1)).card = ⌊L⌋₊ + 1 := by simp
        have h1 : (Tsmall.image Prod.fst).card ≤ ⌊L⌋₊ + 1 := by
          simpa [hcardrange] using Finset.card_le_card hsub
        have h2 : ((⌊L⌋₊ + 1 : ℕ) : ℝ) ≤ 2 * L := by
          have hL2 : 1 ≤ L := by
            dsimp [L]; exact Real.one_le_rpow hX1 (by linarith : 0 ≤ a / 2)
          have hfl : (⌊L⌋₊ : ℝ) ≤ L := Nat.floor_le (by linarith)
          push_cast; linarith
        exact (by exact_mod_cast h1 : ((Tsmall.image Prod.fst).card : ℝ) ≤ ((⌊L⌋₊ + 1 : ℕ) : ℝ)).trans h2
      have hc2 : ((Tsmall.image Prod.snd).card : ℝ) ≤ 2 * b * X := by
        have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos one_lt_two
        have hsub : Tsmall.image Prod.snd ⊆
            Finset.range (⌊b * Real.log X / Real.log 2⌋₊ + 1) := by
          intro k hk
          obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hk
          have hp := hprop x (Finset.mem_filter.mp hx).1
          have h2le : (2 : ℝ) ≤ x.1 := by exact_mod_cast hp.1.two_le
          have hpow2 : (2 : ℝ) ^ (x.2 + 1) ≤ (x.1 : ℝ) ^ (x.2 + 1) := pow_le_pow_left₀ (by norm_num) h2le _
          have hleXb : (2 : ℝ) ^ (x.2 + 1) ≤ X ^ b := hpow2.trans hp.2.2.2
          have htakes : ((x.2 + 1 : ℕ) : ℝ) * Real.log 2 ≤ b * Real.log X := by
            have hlog := Real.log_le_log (by positivity) hleXb
            rw [Real.log_pow, Real.log_rpow hX0] at hlog
            linarith
          have hk_le : (x.2 : ℝ) ≤ b * Real.log X / Real.log 2 := by
            rw [le_div_iff₀ hlog2]
            have hx2 : (x.2 : ℝ) ≤ ((x.2 + 1 : ℕ) : ℝ) := by push_cast; linarith
            have := mul_le_mul_of_nonneg_right hx2 hlog2.le
            linarith
          simp only [Finset.mem_range]
          exact Nat.lt_succ_of_le (Nat.le_floor hk_le)
        have hcardrange : (Finset.range (⌊b * Real.log X / Real.log 2⌋₊ + 1)).card =
            ⌊b * Real.log X / Real.log 2⌋₊ + 1 := by simp
        have h1 : (Tsmall.image Prod.snd).card ≤ ⌊b * Real.log X / Real.log 2⌋₊ + 1 := by
          simpa [hcardrange] using Finset.card_le_card hsub
        have hlog_le : Real.log X ≤ X := by
          have := Real.log_le_sub_one_of_pos hX0
          linarith
        have hb6 : 6 ≤ b := by linarith
        have hlogX_nonneg : 0 ≤ Real.log X := by linarith
        have hfl : (⌊b * Real.log X / Real.log 2⌋₊ : ℝ) ≤ b * Real.log X / Real.log 2 := Nat.floor_le (by positivity)
        have hlog_sub : Real.log X ≤ X - 1 := Real.log_le_sub_one_of_pos hX0
        have hdiv : b * Real.log X / Real.log 2 ≤ 2 * b * X - 1 := by
          have hl2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
            have := Real.log_two_gt_d9; linarith
          have hinv2 : 1 / Real.log 2 ≤ 2 := by
            rw [div_le_iff₀ hlog2]; linarith
          have hbX1 : b * Real.log X ≤ b * (X - 1) :=
            mul_le_mul_of_nonneg_left hlog_sub hb0.le
          calc b * Real.log X / Real.log 2 = (b * Real.log X) * (1 / Real.log 2) := by ring
            _ ≤ (b * (X - 1)) * 2 := by
                apply mul_le_mul hbX1 hinv2 (by positivity) (by positivity)
            _ = 2 * b * X - 2 * b := by ring
            _ ≤ 2 * b * X - 1 := by linarith
        have h2 : ((⌊b * Real.log X / Real.log 2⌋₊ + 1 : ℕ) : ℝ) ≤ 2 * b * X := by
          push_cast
          linarith [hfl, hdiv]
        exact (by exact_mod_cast h1 : ((Tsmall.image Prod.snd).card : ℝ) ≤ ((⌊b * Real.log X / Real.log 2⌋₊ + 1 : ℕ) : ℝ)).trans h2
      calc (Tsmall.card : ℝ)
          ≤ (((Tsmall.image Prod.fst) ×ˢ (Tsmall.image Prod.snd)).card : ℝ) := by
            exact_mod_cast Finset.card_le_card hsub_prod
        _ = ((Tsmall.image Prod.fst).card : ℝ) * ((Tsmall.image Prod.snd).card : ℝ) := by
            rw [Finset.card_product]; push_cast; ring
        _ ≤ (2 * L) * (2 * b * X) := mul_le_mul hc1 hc2 (by positivity) (by positivity)
        _ = 4 * b * L * X := by ring
    calc ∑ x ∈ Tsmall, 1 / ((x.1 : ℝ) ^ (x.2 + 1))
        ≤ ∑ x ∈ Tsmall, X ^ (-a) := Finset.sum_le_sum hpt
      _ = (Tsmall.card : ℝ) * X ^ (-a) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (4 * b * L * X) * X ^ (-a) := by gcongr
      _ = 4 * b * X ^ (1 - a / 2) := by
          have hLpow : L = X ^ (a / 2) := rfl
          rw [show 4 * b * L * X * X ^ (-a) = 4 * b * (X ^ (a / 2) * X * X ^ (-a)) by rw [hLpow]; ring]
          have hcomb : X ^ (a / 2) * X * X ^ (-a) = X ^ (1 - a / 2) := by
            calc X ^ (a / 2) * X * X ^ (-a) = X ^ (a / 2) * X ^ (1 : ℝ) * X ^ (-a) := by rw [Real.rpow_one]
              _ = X ^ (a / 2 + 1) * X ^ (-a) := by rw [← Real.rpow_add hX0]
              _ = X ^ (a / 2 + 1 + -a) := by rw [← Real.rpow_add hX0]
              _ = X ^ (1 - a / 2) := by congr 1; ring
          rw [hcomb]
      _ ≤ 4 * b / X := by
          have hexp : (1 - a / 2 : ℝ) ≤ -1 := by linarith
          have hpow : X ^ (1 - a / 2) ≤ X ^ (-1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hX1 hexp
          rw [Real.rpow_neg_one] at hpow
          have h1 : 4 * b * X ^ (1 - a / 2) ≤ 4 * b * X⁻¹ := by gcongr
          have h2 : 4 * b * X⁻¹ = 4 * b / X := by rw [div_eq_mul_inv]
          linarith
  have hbig : ∑ x ∈ Tbig, 1 / ((x.1 : ℝ) ^ (x.2 + 1)) ≤ 4 * b / X := by
    let Pbig := Tbig.image Prod.fst
    have hfib := Finset.sum_fiberwise_of_maps_to (s := Tbig) (t := Pbig) (g := Prod.fst)
      (f := fun x : ℕ × ℕ => 1 / ((x.1 : ℝ) ^ (x.2 + 1)))
      (fun x hx => Finset.mem_image_of_mem _ hx)
    rw [← hfib]
    have hbound_f : ∀ p ∈ Pbig, (∑ x ∈ Tbig.filter (fun x => x.1 = p), 1 / ((x.1 : ℝ) ^ (x.2 + 1))) ≤ 2 / (p : ℝ)^2 := by
      intro p hp
      obtain ⟨xs, hxs, hxs_eq⟩ := Finset.mem_image.mp hp
      have hpprime := (hprop xs (Finset.mem_filter.mp hxs).1).1
      have hp2 : 2 ≤ p := by rw [← hxs_eq]; exact hpprime.two_le
      have hinj : Set.InjOn (fun x : ℕ × ℕ => x.2 + 1)
          ↑(Tbig.filter (fun x => x.1 = p)) := by
        intro x hx y hy hxy
        simp only [Finset.mem_coe, Finset.mem_filter] at hx hy
        exact Prod.ext (by rw [hx.2, hy.2]) (Nat.add_right_cancel hxy)
      have hrew : (∑ x ∈ Tbig.filter (fun x => x.1 = p), 1 / ((x.1 : ℝ) ^ (x.2 + 1))) =
          ∑ k ∈ (Tbig.filter (fun x => x.1 = p)).image (fun x => x.2 + 1), ((p : ℝ)⁻¹)^k := by
        rw [Finset.sum_image (f := fun k : ℕ => ((p : ℝ)⁻¹)^k)
          (g := fun x : ℕ × ℕ => x.2 + 1) hinj]
        refine Finset.sum_congr rfl fun x hx => ?_
        have hx1 : x.1 = p := (Finset.mem_filter.mp hx).2
        rw [hx1, one_div, inv_pow]
      rw [hrew]
      apply aux_geom_exp_sum_le hp2
      intro k hk
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hk
      exact (hprop x (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1).2.1
    calc ∑ p ∈ Pbig, ∑ x ∈ Tbig.filter (fun x => x.1 = p), 1 / ((x.1 : ℝ) ^ (x.2 + 1))
        ≤ ∑ p ∈ Pbig, 2 / (p : ℝ)^2 := Finset.sum_le_sum hbound_f
      _ = 2 * ∑ p ∈ Pbig, 1 / (p : ℝ)^2 := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun p _ => by ring
      _ ≤ 2 * (2 / L) := by
          gcongr
          apply aux_inv_sq_tail_le
          · dsimp [L]
            have h1 : (2 : ℝ) ≤ X ^ (3 : ℝ) := by
              have h := Real.rpow_le_rpow (by norm_num : (0:ℝ) ≤ 2)
                (by linarith : (2:ℝ) ≤ X) (by norm_num : (0:ℝ) ≤ 3)
              have h23 : (2 : ℝ) ^ (3 : ℝ) = 8 := by norm_num [Real.rpow_natCast]
              rw [h23] at h
              linarith
            exact h1.trans (Real.rpow_le_rpow_of_exponent_le hX1 (by linarith))
          · intro p hp
            obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hp
            exact ⟨(hprop x (Finset.mem_filter.mp hx).1).1, not_le.mp (Finset.mem_filter.mp hx).2⟩
      _ = 4 / L := by ring
      _ ≤ 4 * b / X := by
          have hLge : X ≤ L := by
            dsimp [L]
            simpa using Real.rpow_le_rpow_of_exponent_le hX1 (by linarith : (1 : ℝ) ≤ a / 2)
          have hinv : L⁻¹ ≤ X⁻¹ := by
            rw [inv_le_inv₀ (by linarith) hX0]; exact hLge
          have h4 : 4 / L = 4 * L⁻¹ := by ring
          rw [h4]
          have := mul_le_mul_of_nonneg_left hinv (by norm_num : (0 : ℝ) ≤ 4)
          have hb1 : (1 : ℝ) ≤ b := by linarith
          calc 4 * L⁻¹ ≤ 4 * X⁻¹ := this
            _ = 4 / X := by rw [div_eq_mul_inv]
            _ ≤ 4 * b / X := by
              have h4b : (4 : ℝ) ≤ 4 * b := by nlinarith [hb1]
              gcongr
  calc ∑ x ∈ T, 1 / ((x.1 : ℝ) ^ (x.2 + 1))
      = (∑ x ∈ Tsmall, 1 / ((x.1 : ℝ) ^ (x.2 + 1))) + ∑ x ∈ Tbig, 1 / ((x.1 : ℝ) ^ (x.2 + 1)) := hsplit.symm
    _ ≤ 4 * b / X + 4 * b / X := add_le_add hsmall hbig
    _ = 8 * b / X := by ring
    _ ≤ 10 * b / X := by
        have hnx : (0 : ℝ) ≤ b / X := by positivity
        have hle : (8 : ℝ) * (b / X) ≤ 10 * (b / X) := by nlinarith
        have e1 : (8 : ℝ) * (b / X) = 8 * b / X := by ring
        have e2 : (10 : ℝ) * (b / X) = 10 * b / X := by ring
        linarith [hle, e1, e2]
private lemma aux_knapSum_prime_two {m : ℕ} (χ : DirichletCharacter ℂ m) (hq : χ * χ = 1) {p : ℕ} (hp : p.Prime) (hχp : χ ((p : ℕ) : ZMod m) = 1) : ∑ d ∈ p.divisors, (χ ((d : ℕ) : ZMod m)).re = 2 := by
  rw [aux_knapSum_prime χ hp, hχp]
  norm_num
private lemma aux_knapSum_mul_prime {m : ℕ} (χ : DirichletCharacter ℂ m) (hq : χ * χ = 1) {p n : ℕ} (hp : p.Prime) (hcop : Nat.Coprime n p) (hχp : χ ((p : ℕ) : ZMod m) = 1) : ∑ d ∈ (n * p).divisors, (χ ((d : ℕ) : ZMod m)).re = 2 * ∑ d ∈ n.divisors, (χ ((d : ℕ) : ZMod m)).re := by
  rw [aux_knapSum_coprime_mul χ hq hcop, aux_knapSum_prime_two χ hq hp hχp]
  ring
private lemma aux_ratio_ineq {Tx Tz Mx Mz Rx Rz ρ : ℝ} (hTz : 1 ≤ Tz) (hρ : 0 < ρ) (hMx : Mx = ρ * Mz) (hTx : Tx ≤ Mx + Rx) (hMz : Mz ≤ Tz + Rz) (hRz : 0 ≤ Rz) (hRx : 0 ≤ Rx) : Tx / Tz ≤ ρ * (1 + Rz) + Rx := by
  have hTzpos : 0 < Tz := lt_of_lt_of_le zero_lt_one hTz
  rw [div_le_iff₀ hTzpos]
  calc Tx ≤ Mx + Rx := hTx
    _ = ρ * Mz + Rx := by rw [hMx]
    _ ≤ ρ * (Tz + Rz) + Rx := by gcongr
    _ = ρ * Tz + ρ * Rz + Rx := by ring
    _ ≤ ρ * Tz + ρ * Tz * Rz + Rx * Tz := by
        have h1 : ρ * Rz ≤ ρ * Tz * Rz := by
          have := mul_le_mul_of_nonneg_left hTz (mul_nonneg hρ.le hRz)
          linarith [show ρ * Tz * Rz = ρ * Rz * Tz by ring]
        have h2 : Rx ≤ Rx * Tz := by
          have := mul_le_mul_of_nonneg_left hTz hRx
          simpa using this
        linarith
    _ = (ρ * (1 + Rz) + Rx) * Tz := by ring
private lemma aux_shift_ineq {m : ℕ} [NeZero m] (χ : DirichletCharacter ℂ m) (hq : χ * χ = 1) {a b X β : ℝ} (ha : 6 ≤ a) (hab : a ≤ b) (hX : 3 ≤ X) (hβ1 : β < 1) : (∑ n ∈ Finset.Icc 1 ⌊X ^ a / 2⌋₊, (∑ d ∈ n.divisors, (χ ((d : ℕ) : ZMod m)).re) * (n : ℝ) ^ (-β)) * (1 + 2 * ∑ p ∈ (Finset.Icc ⌈X ^ a⌉₊ ⌊X ^ b⌋₊).filter (fun p : ℕ => Nat.Prime p ∧ χ ((p : ℕ) : ZMod m) = 1), (p : ℝ) ^ (-β)) ≤ ∑ n ∈ Finset.Icc 1 ⌊X ^ (a + b) / 2⌋₊, (∑ d ∈ n.divisors, (χ ((d : ℕ) : ZMod m)).re) * (n : ℝ) ^ (-β) := by
  classical
  have hX0 : 0 < X := by linarith
  have hX1 : 1 ≤ X := by linarith
  have hb0 : 0 < b := by linarith
  have ha0 : 0 < a := by linarith
  set z : ℝ := X ^ a / 2 with hz
  set x : ℝ := X ^ (a + b) / 2 with hx
  have hXa_pos : 0 < X ^ a := Real.rpow_pos_of_pos hX0 a
  have hXb_ge1 : 1 ≤ X ^ b := Real.one_le_rpow hX1 hb0.le
  have hXb_pos : 0 < X ^ b := by linarith
  have hz_pos : 0 < z := by positivity
  have hx_pos : 0 < x := by positivity
  have hzx : x = X ^ b * z := by
    rw [hx, hz, Real.rpow_add hX0 a b]
    ring
  have hle_zx : z ≤ x := by
    rw [hzx]; nlinarith
  have hMz1 : 1 ≤ ⌊z⌋₊ := by
    apply Nat.le_floor
    have h1 : (3 : ℝ) ^ (6 : ℝ) ≤ X ^ (6 : ℝ) := Real.rpow_le_rpow (by norm_num) hX (by norm_num)
    have h2 : (3 : ℝ) ^ (6 : ℝ) = 729 := by
      rw [show (6 : ℝ) = ((6 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; norm_num
    have h3 : X ^ (6 : ℝ) ≤ X ^ a := Real.rpow_le_rpow_of_exponent_le hX1 ha
    have h4 : (8 : ℝ) ≤ X ^ a := by linarith
    dsimp [z]; linarith
  have hMzMx : ⌊z⌋₊ ≤ ⌊x⌋₊ := Nat.floor_mono hle_zx
  let Q := (Finset.Icc ⌈X ^ a⌉₊ ⌊X ^ b⌋₊).filter
      (fun p : ℕ => Nat.Prime p ∧ χ ((p : ℕ) : ZMod m) = 1)
  let aM : ℕ → ℝ := fun n => ∑ d ∈ n.divisors, (χ ((d : ℕ) : ZMod m)).re
  let Tz : ℝ := ∑ n ∈ Finset.Icc 1 ⌊z⌋₊, aM n * (n : ℝ) ^ (-β)
  let Tx : ℝ := ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, aM n * (n : ℝ) ^ (-β)
  have hQprop : ∀ p ∈ Q, p.Prime ∧ X ^ a ≤ (p : ℝ) ∧ (p : ℝ) ≤ X ^ b ∧ χ ((p : ℕ) : ZMod m) = 1 := by
    intro p hp
    obtain ⟨hI, hpr, hχp⟩ := Finset.mem_filter.mp hp
    have hI' := Finset.mem_Icc.mp hI
    refine ⟨hpr, ?_, ?_, hχp⟩
    · exact (Nat.le_ceil (X ^ a)).trans (by exact_mod_cast hI'.1)
    · exact (Nat.le_floor_iff (Real.rpow_nonneg hX0.le b)).mp hI'.2
  have hnonneg : ∀ n : ℕ, 0 ≤ aM n := fun n => aux_knapSum_nonneg χ hq n
  have hpair_le : (2 * Tz) * (∑ p ∈ Q, (p : ℝ) ^ (-β)) ≤ ∑ n ∈ Finset.Ioc ⌊z⌋₊ ⌊x⌋₊, aM n * (n : ℝ) ^ (-β) := by
    let pairs := Finset.Icc 1 ⌊z⌋₊ ×ˢ Q
    let val : ℕ × ℕ → ℕ := fun q => q.1 * q.2
    have hmap : ∀ q ∈ pairs, val q ∈ Finset.Ioc ⌊z⌋₊ ⌊x⌋₊ := by
      intro q hq
      obtain ⟨hm, hp⟩ := Finset.mem_product.mp hq
      have hm' := Finset.mem_Icc.mp hm
      have hp' := hQprop q.2 hp
      have hmm : (q.1 : ℝ) ≤ z := le_trans (by exact_mod_cast hm'.2) (Nat.floor_le hz_pos.le)
      have hmp_le : (q.1 : ℝ) * (q.2 : ℝ) ≤ x := by
        calc (q.1 : ℝ) * (q.2 : ℝ) ≤ z * X ^ b := by
              exact mul_le_mul hmm hp'.2.2.1 (by positivity) hz_pos.le
          _ = x := by rw [hzx]; ring
      have hmp_gt : z < (val q : ℝ) := by
        have hq1 : (1 : ℝ) ≤ q.1 := by exact_mod_cast hm'.1
        have hq2 : X ^ a ≤ (q.2 : ℝ) := hp'.2.1
        have h1 : (q.2 : ℝ) ≤ (q.1 : ℝ) * (q.2 : ℝ) := by
          calc (q.2 : ℝ) = 1 * (q.2 : ℝ) := by ring
            _ ≤ (q.1 : ℝ) * (q.2 : ℝ) := by gcongr
        have hval : (val q : ℝ) = (q.1 : ℝ) * (q.2 : ℝ) := by
          dsimp [val]; push_cast; ring
        rw [hval]; dsimp [z]; linarith
      refine Finset.mem_Ioc.mpr ⟨?_, ?_⟩
      · have hfloorz : ((⌊z⌋₊ : ℕ) : ℝ) ≤ z := Nat.floor_le hz_pos.le
        exact_mod_cast lt_of_le_of_lt hfloorz hmp_gt
      · have hvalq : (val q : ℝ) = (q.1 : ℝ) * (q.2 : ℝ) := by
          dsimp [val]; push_cast; ring
        exact Nat.le_floor (by rw [hvalq]; exact hmp_le)
    have hinj : Set.InjOn val ↑pairs := by
      rintro ⟨m1, p1⟩ hx ⟨m2, p2⟩ hy he
      simp only [Finset.mem_coe, pairs, Finset.mem_product] at hx hy
      have hp1 := hQprop p1 hx.2
      have hp2 := hQprop p2 hy.2
      have hfloorz : ((⌊z⌋₊ : ℕ) : ℝ) ≤ z := Nat.floor_le hz_pos.le
      have hp1_gt : ⌊z⌋₊ < p1 := by
        have h1 : z < (p1 : ℝ) := by have := hp1.2.1; dsimp [z]; linarith
        exact_mod_cast lt_of_le_of_lt hfloorz h1
      have hp2_gt : ⌊z⌋₊ < p2 := by
        have h1 : z < (p2 : ℝ) := by have := hp2.2.1; dsimp [z]; linarith
        exact_mod_cast lt_of_le_of_lt hfloorz h1
      have hp_eq : p1 = p2 := by
        by_contra hne
        have hdiv : p1 ∣ m2 * p2 := by
          have he' : m1 * p1 = m2 * p2 := he
          rw [← he']
          exact dvd_mul_left p1 m1
        rcases hp1.1.dvd_mul.mp hdiv with h | h
        · have hm2pos : 0 < m2 := (Finset.mem_Icc.mp hy.1).1
          have hle : p1 ≤ m2 := Nat.le_of_dvd hm2pos h
          have hm2le : m2 ≤ ⌊z⌋₊ := (Finset.mem_Icc.mp hy.1).2
          omega
        · exact hne ((Nat.prime_dvd_prime_iff_eq hp1.1 hp2.1).mp h)
      have hmeq : m1 = m2 := by
        have hpos : 0 < p2 := hp2.1.pos
        rw [hp_eq] at he
        exact Nat.eq_of_mul_eq_mul_right hpos he
      exact Prod.ext hmeq hp_eq
    have hpair_eq : (2 * Tz) * (∑ p ∈ Q, (p : ℝ) ^ (-β)) =
        ∑ q ∈ pairs, (2 * aM q.1 * (q.1 : ℝ) ^ (-β)) * (q.2 : ℝ) ^ (-β) := by
      have hTz : Tz = ∑ m ∈ Finset.Icc 1 ⌊z⌋₊, aM m * (m : ℝ) ^ (-β) := rfl
      rw [hTz]
      calc (2 * (∑ m ∈ Finset.Icc 1 ⌊z⌋₊, aM m * (m : ℝ) ^ (-β))) * (∑ p ∈ Q, (p : ℝ) ^ (-β))
          = 2 * ((∑ m ∈ Finset.Icc 1 ⌊z⌋₊, aM m * (m : ℝ) ^ (-β)) * (∑ p ∈ Q, (p : ℝ) ^ (-β))) := by ring
        _ = 2 * ∑ m ∈ Finset.Icc 1 ⌊z⌋₊, ∑ p ∈ Q, (aM m * (m : ℝ) ^ (-β)) * (p : ℝ) ^ (-β) := by rw [Finset.sum_mul_sum]
        _ = ∑ m ∈ Finset.Icc 1 ⌊z⌋₊, ∑ p ∈ Q, (2 * aM m * (m : ℝ) ^ (-β)) * (p : ℝ) ^ (-β) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun m _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun p _ => ?_
            ring
        _ = ∑ q ∈ pairs, (2 * aM q.1 * (q.1 : ℝ) ^ (-β)) * (q.2 : ℝ) ^ (-β) := by
            dsimp only [pairs]; rw [Finset.sum_product]
    have hpair_image : (∑ q ∈ pairs, (2 * aM q.1 * (q.1 : ℝ) ^ (-β)) * (q.2 : ℝ) ^ (-β)) =
        ∑ n ∈ pairs.image val, aM n * (n : ℝ) ^ (-β) := by
      rw [Finset.sum_image (f := fun n : ℕ => aM n * (n : ℝ) ^ (-β)) (g := val) hinj]
      calc ∑ q ∈ pairs, (2 * aM q.1 * (q.1 : ℝ) ^ (-β)) * (q.2 : ℝ) ^ (-β)
          = ∑ m ∈ Finset.Icc 1 ⌊z⌋₊, ∑ p ∈ Q, (2 * aM m * (m : ℝ) ^ (-β)) * (p : ℝ) ^ (-β) := by
              dsimp only [pairs]; rw [Finset.sum_product]
        _ = ∑ m ∈ Finset.Icc 1 ⌊z⌋₊, ∑ p ∈ Q, aM (m * p) * ((m * p : ℕ) : ℝ) ^ (-β) := by
              refine Finset.sum_congr rfl fun m hm => Finset.sum_congr rfl fun p hp => ?_
              have hp' := hQprop p hp
              have hmle : m ≤ ⌊z⌋₊ := (Finset.mem_Icc.mp hm).2
              have hmleR : (m : ℝ) ≤ z := le_trans (by exact_mod_cast hmle) (Nat.floor_le hz_pos.le)
              have hpz : z < (p : ℝ) := by have := hp'.2.1; dsimp [z]; linarith
              have hmpos : 0 < m := (Finset.mem_Icc.mp hm).1
              have hcop : Nat.Coprime m p := by
                refine ((hp'.1.coprime_iff_not_dvd).mpr ?_).symm
                intro hd
                have hle : p ≤ m := Nat.le_of_dvd hmpos hd
                have hleR : (p : ℝ) ≤ (m : ℝ) := by exact_mod_cast hle
                linarith [hpz, hmleR, hleR]
              have hkp := aux_knapSum_mul_prime χ hq hp'.1 hcop hp'.2.2.2
              dsimp only [aM]
              rw [hkp, Nat.cast_mul, Real.mul_rpow (by positivity) (by positivity)]
              ring
        _ = ∑ q ∈ pairs, aM (val q) * ((val q : ℕ) : ℝ) ^ (-β) := by
              dsimp only [pairs]; rw [Finset.sum_product]
    have himage_sub : pairs.image val ⊆ Finset.Ioc ⌊z⌋₊ ⌊x⌋₊ := by
      intro n hn
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hn
      exact hmap q hq
    have hsuble : ∑ n ∈ pairs.image val, aM n * (n : ℝ) ^ (-β) ≤ ∑ n ∈ Finset.Ioc ⌊z⌋₊ ⌊x⌋₊, aM n * (n : ℝ) ^ (-β) := by
      apply Finset.sum_le_sum_of_subset_of_nonneg himage_sub
      intro n hn _
      have hnpos : (0 : ℝ) < n := by
        have := (Finset.mem_Ioc.mp hn).1
        exact_mod_cast (by omega : 0 < n)
      exact mul_nonneg (hnonneg n) (Real.rpow_nonneg hnpos.le _)
    linarith [hpair_eq, hpair_image, hsuble]
  have hTsplit : Tx = Tz + ∑ n ∈ Finset.Ioc ⌊z⌋₊ ⌊x⌋₊, aM n * (n : ℝ) ^ (-β) := by
    have hcons := Finset.sum_Ioc_consecutive (fun n : ℕ => aM n * (n : ℝ) ^ (-β))
      (Nat.zero_le ⌊z⌋₊) hMzMx
    have h0z : Finset.Ioc 0 ⌊z⌋₊ = Finset.Icc 1 ⌊z⌋₊ := by
      rw [← Finset.Icc_add_one_left_eq_Ioc (0 : ℕ)]; simp
    have h0x : Finset.Ioc 0 ⌊x⌋₊ = Finset.Icc 1 ⌊x⌋₊ := by
      rw [← Finset.Icc_add_one_left_eq_Ioc (0 : ℕ)]; simp
    rw [h0z, h0x] at hcons
    dsimp [Tx, Tz]
    linarith
  have hfinal : (∑ n ∈ Finset.Icc 1 ⌊X ^ a / 2⌋₊, (∑ d ∈ n.divisors, (χ ((d : ℕ) : ZMod m)).re) * (n : ℝ) ^ (-β)) * (1 + 2 * ∑ p ∈ Q, (p : ℝ) ^ (-β)) ≤ ∑ n ∈ Finset.Icc 1 ⌊X ^ (a + b) / 2⌋₊, (∑ d ∈ n.divisors, (χ ((d : ℕ) : ZMod m)).re) * (n : ℝ) ^ (-β) := by
    have hrew : Tz * (1 + 2 * ∑ p ∈ Q, (p : ℝ) ^ (-β)) =
        Tz + (2 * Tz) * (∑ p ∈ Q, (p : ℝ) ^ (-β)) := by ring
    have := hTsplit
    have h1 := hpair_le
    have h2 : Tz * (1 + 2 * ∑ p ∈ Q, (p : ℝ) ^ (-β)) ≤ Tx := by linarith
    dsimp [Tz, Tx, z, x, Q, aM] at h2 ⊢
    exact h2
  simpa [Q, z, x, aM] using hfinal
private lemma aux_invsqrt_bound {X t : ℝ} (hX0 : 0 < X) (ht : X ^ (6 : ℝ) / 4 ≤ t) : t ^ (-(1 / 2 : ℝ)) ≤ 2 * X ^ (-3 : ℝ) := by
  have ht0 : (0 : ℝ) < X ^ (6 : ℝ) / 4 := by positivity
  have hle := Real.rpow_le_rpow_of_nonpos ht0 ht (by norm_num : -(1 / 2 : ℝ) ≤ 0)
  have h1 : (X ^ (6 : ℝ)) ^ (-(1 / 2 : ℝ)) = X ^ (-3 : ℝ) := by
    rw [← Real.rpow_mul hX0.le]; norm_num
  have h2 : (4 : ℝ) ^ (-(1 / 2 : ℝ)) = 1 / 2 := by
    have hs : Real.sqrt 4 = 2 := by
      rw [Real.sqrt_eq_iff_eq_sq (by norm_num)] <;> norm_num
    rw [Real.rpow_neg (by norm_num), show (1 / 2 : ℝ) = ((1 : ℝ) / 2) by norm_num, ← Real.sqrt_eq_rpow, hs]
    norm_num
  have hdiv : (X ^ (6 : ℝ) / 4) ^ (-(1 / 2 : ℝ)) =
      (X ^ (6 : ℝ)) ^ (-(1 / 2 : ℝ)) / 4 ^ (-(1 / 2 : ℝ)) := Real.div_rpow (le_of_lt (Real.rpow_pos_of_pos hX0 6))
      (by norm_num : (0 : ℝ) ≤ 4) (-(1 / 2 : ℝ))
  calc t ^ (-(1 / 2 : ℝ)) ≤ (X ^ (6 : ℝ) / 4) ^ (-(1 / 2 : ℝ)) := hle
    _ = X ^ (-3 : ℝ) / (1 / 2) := by rw [hdiv, h1, h2]
    _ = 2 * X ^ (-3 : ℝ) := by ring
set_option maxHeartbeats 4000000 in
private lemma aux_final_bound {m : ℕ} [NeZero m] (χ : DirichletCharacter ℂ m) (hχ : χ ≠ 1) (hq : χ * χ = 1) {a b c₅ β : ℝ} (ha : 6 ≤ a) (hab : a ≤ b) (hc₅ : 0 < c₅) (hβ1 : β < 1) (hzero : χ.LFunction (β : ℂ) = 0) (hpage : c₅ / (m : ℝ) ≤ 1 - β) {X : ℝ} (hmX : (m : ℝ) ≤ X) (hX : 3 ≤ X) (hsmall : b * (1 - β) * Real.log X ≤ 1) : posPrimePowSum1129 χ a b X ≤ (2 * b + 4000 / c₅ ^ 2 + 10 * b / c₅) * ((1 - β) * Real.log X) := by
  classical
  have hb6 : 6 ≤ b := by linarith
  have hb0 : 0 < b := by linarith
  have hX0 : 0 < X := by linarith
  have hX1 : 1 ≤ X := by linarith
  have hmpos : 0 < (m : ℝ) := by exact_mod_cast NeZero.pos m
  have hm1 : 1 ≤ (m : ℝ) := by exact_mod_cast NeZero.pos m
  have hlogX1 : 1 ≤ Real.log X := by
    rw [Real.le_log_iff_exp_le hX0]; linarith [Real.exp_one_lt_d9]
  have hδ0 : 0 < 1 - β := by linarith
  have hδle : 1 - β ≤ 1 / 6 := by
    have hbXpos : 0 < b * Real.log X := by positivity
    have h1 : 1 - β ≤ 1 / (b * Real.log X) := by rw [le_div_iff₀ hbXpos]; linarith
    have hden : 6 ≤ b * Real.log X := by nlinarith [hb6, hlogX1]
    have h2 : 1 / (b * Real.log X) ≤ 1 / 6 := by
      simpa using one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 6) hden
    linarith
  have hβ0 : 0 < β := by linarith
  have hβhalf : 1 / 2 ≤ β := by linarith
  set z : ℝ := X ^ a / 2 with hzdef
  set x : ℝ := X ^ (a + b) / 2 with hxdef
  have hXa729 : (729 : ℝ) ≤ X ^ a := by
    have h1 : (3 : ℝ) ^ (6 : ℝ) ≤ X ^ (6 : ℝ) := Real.rpow_le_rpow (by norm_num) hX (by norm_num)
    have h2 : (3 : ℝ) ^ (6 : ℝ) = 729 := by
      rw [show (6 : ℝ) = ((6 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; norm_num
    have h3 : X ^ (6 : ℝ) ≤ X ^ a := Real.rpow_le_rpow_of_exponent_le hX1 ha
    linarith
  have hXb1 : 1 ≤ X ^ b := Real.one_le_rpow hX1 hb0.le
  have hzx_ge : z ≤ x := by
    have hxeq : x = X ^ b * z := by rw [hxdef, hzdef, Real.rpow_add hX0 a b]; ring
    rw [hxeq]; nlinarith
  have hz8 : 8 ≤ z := by rw [hzdef]; linarith
  have hx8 : 8 ≤ x := le_trans hz8 hzx_ge
  have hzpos : 0 < z := by linarith
  have hxpos : 0 < x := by linarith
  have hinvδ : 1 / (1 - β) ≤ X / c₅ := by
    have h1 : c₅ ≤ (1 - β) * (m : ℝ) := by
      have := (div_le_iff₀ hmpos).mp hpage; linarith [mul_comm (1 - β) (m : ℝ)]
    rw [div_le_div_iff₀ hδ0 hc₅]; nlinarith [hδ0, hmX, h1]
  have hloga : Real.log z ≤ a * Real.log X := by
    have := Real.log_le_log hzpos (by rw [hzdef]; linarith : z ≤ X ^ a)
    rwa [Real.log_rpow hX0] at this
  have hlogx : Real.log x ≤ (a + b) * Real.log X := by
    have := Real.log_le_log hxpos (by rw [hxdef]; linarith : x ≤ X ^ (a + b))
    rwa [Real.log_rpow hX0] at this
  have hzδ_le : z ^ (1 - β) ≤ 3 := by
    have h1 : z ^ (1 - β) = Real.exp ((1 - β) * Real.log z) := by
      rw [Real.rpow_def_of_pos hzpos]; ring_nf
    rw [h1]
    have hexp : (1 - β) * Real.log z ≤ 1 := by
      have := mul_le_mul_of_nonneg_left hloga hδ0.le; nlinarith
    calc Real.exp ((1 - β) * Real.log z) ≤ Real.exp 1 := Real.exp_le_exp.mpr hexp
      _ ≤ 3 := by have := Real.exp_one_lt_d9; linarith
  have hxδ_le : x ^ (1 - β) ≤ 9 := by
    have h1 : x ^ (1 - β) = Real.exp ((1 - β) * Real.log x) := by
      rw [Real.rpow_def_of_pos hxpos]; ring_nf
    rw [h1]
    have hexp : (1 - β) * Real.log x ≤ 2 := by
      have := mul_le_mul_of_nonneg_left hlogx hδ0.le
      nlinarith [hδ0, hsmall, hlogX1, hb0]
    calc Real.exp ((1 - β) * Real.log x) ≤ Real.exp 2 := Real.exp_le_exp.mpr hexp
      _ ≤ 9 := by
          rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
          have he1 : Real.exp 1 ≤ 3 := by have := Real.exp_one_lt_d9; linarith
          have hpos : 0 < Real.exp 1 := Real.exp_pos 1
          nlinarith
  have hzq : X ^ (6 : ℝ) / 4 ≤ z := by
    have h1 : X ^ (6 : ℝ) ≤ X ^ a := Real.rpow_le_rpow_of_exponent_le hX1 ha
    rw [hzdef]; linarith
  have hxq : X ^ (6 : ℝ) / 4 ≤ x := le_trans hzq hzx_ge
  have hXpow : X * X ^ (-3 : ℝ) * X = X ^ (-1 : ℝ) := by
    calc X * X ^ (-3 : ℝ) * X = X ^ (1 : ℝ) * X ^ (-3 : ℝ) * X ^ (1 : ℝ) := by
          rw [Real.rpow_one]
      _ = X ^ ((1 : ℝ) + -3) * X ^ (1 : ℝ) := by rw [← Real.rpow_add hX0]
      _ = X ^ ((1 : ℝ) + -3 + 1) := by rw [← Real.rpow_add hX0]
      _ = X ^ (-1 : ℝ) := by congr 1; norm_num
  have hTx := aux_T_approx χ hχ hq hβ0 hβhalf hβ1 hzero (x := x) hx8
  have hTz := aux_T_approx χ hχ hq hβ0 hβhalf hβ1 hzero (x := z) hz8
  set Tz : ℝ := ∑ n ∈ Finset.Icc 1 ⌊z⌋₊, (∑ d ∈ n.divisors, (χ ((d : ℕ) : ZMod m)).re) * (n : ℝ) ^ (-β) with hTzdef
  set Tx : ℝ := ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (∑ d ∈ n.divisors, (χ ((d : ℕ) : ZMod m)).re) * (n : ℝ) ^ (-β) with hTxdef
  set ℓ : ℝ := (χ.LFunction 1).re with hℓdef
  set Rz : ℝ := 100 * (m : ℝ) * z ^ ((1 - β) - 1 / 2) / (1 - β) with hRzdef
  set Rx : ℝ := 100 * (m : ℝ) * x ^ ((1 - β) - 1 / 2) / (1 - β) with hRxdef
  have hTx' : |Tx - ℓ * x ^ (1 - β) / (1 - β)| ≤ Rx := by simpa [Tx, ℓ, Rx] using hTx
  have hTz' : |Tz - ℓ * z ^ (1 - β) / (1 - β)| ≤ Rz := by simpa [Tz, ℓ, Rz] using hTz
  have hTz_ge1 : 1 ≤ Tz := by
    rw [hTzdef]
    have hmem1 : 1 ∈ Finset.Icc 1 ⌊z⌋₊ := by
      refine Finset.mem_Icc.mpr ⟨le_rfl, Nat.le_floor ?_⟩
      push_cast
      linarith [hz8]
    have hterm1 : (∑ d ∈ (1 : ℕ).divisors, (χ ((d : ℕ) : ZMod m)).re) * ((1 : ℕ) : ℝ) ^ (-β) = 1 := by
      rw [aux_knapSum_one]; norm_num
    have hnonneg : ∀ n ∈ Finset.Icc 1 ⌊z⌋₊, 0 ≤ (∑ d ∈ n.divisors, (χ ((d : ℕ) : ZMod m)).re) * (n : ℝ) ^ (-β) := by
      intro n hn
      have hnpos : (0 : ℝ) < n := by
        have := (Finset.mem_Icc.mp hn).1; exact_mod_cast (by omega : 0 < n)
      exact mul_nonneg (aux_knapSum_nonneg χ hq n) (Real.rpow_nonneg hnpos.le _)
    have h1le := Finset.single_le_sum hnonneg hmem1
    exact le_trans (le_of_eq hterm1.symm) h1le
  have hRz_nonneg : 0 ≤ Rz := by rw [hRzdef]; positivity
  have hRx_nonneg : 0 ≤ Rx := by rw [hRxdef]; positivity
  have hMz_le : ℓ * z ^ (1 - β) / (1 - β) ≤ Tz + Rz := by
    have := (abs_le.mp hTz').1; linarith
  have hTx_le : Tx ≤ ℓ * x ^ (1 - β) / (1 - β) + Rx := by
    have := (abs_le.mp hTx').2; linarith
  set ρ : ℝ := X ^ (b * (1 - β)) with hρdef
  have hρpos : 0 < ρ := by rw [hρdef]; positivity
  have hMx_eq : ℓ * x ^ (1 - β) / (1 - β) = ρ * (ℓ * z ^ (1 - β) / (1 - β)) := by
    have hxz : x / z = X ^ b := by
      rw [hxdef, hzdef, Real.rpow_add hX0 a b]; field_simp
    have hpow : x ^ (1 - β) = ρ * z ^ (1 - β) := by
      rw [show x = (x / z) * z by field_simp]
      rw [Real.mul_rpow (by positivity) (le_of_lt hzpos), hxz, hρdef, ← Real.rpow_mul hX0.le]
    rw [hpow]; ring
  have hratio := aux_ratio_ineq (Tx := Tx) (Tz := Tz)
    (Mx := ℓ * x ^ (1 - β) / (1 - β)) (Mz := ℓ * z ^ (1 - β) / (1 - β))
    (Rx := Rx) (Rz := Rz) (ρ := ρ) hTz_ge1 hρpos hMx_eq hTx_le hMz_le hRz_nonneg hRx_nonneg
  have hRz_le : Rz ≤ 600 / (c₅ * X) := by
    rw [hRzdef]
    have h1 : z ^ ((1 - β) - 1 / 2) = z ^ (1 - β) * z ^ (-(1 / 2 : ℝ)) := by
      rw [← Real.rpow_add hzpos, sub_eq_add_neg]
    rw [h1, div_eq_mul_inv]
    have h2 : z ^ (1 - β) * z ^ (-(1 / 2 : ℝ)) ≤ 3 * (2 * X ^ (-3 : ℝ)) := by
      exact mul_le_mul hzδ_le (aux_invsqrt_bound hX0 hzq) (by positivity) (by norm_num)
    have hnn : 0 ≤ z ^ (1 - β) * z ^ (-(1 / 2 : ℝ)) := by positivity
    have hmul : (m : ℝ) * (z ^ (1 - β) * z ^ (-(1 / 2 : ℝ))) ≤ X * (3 * (2 * X ^ (-3 : ℝ))) :=
      mul_le_mul hmX h2 hnn (by positivity)
    have hstep : X * (3 * (2 * X ^ (-3 : ℝ))) = 6 * (X * X ^ (-3 : ℝ)) := by ring
    have hA : 100 * (m : ℝ) * (z ^ (1 - β) * z ^ (-(1 / 2 : ℝ))) ≤ 600 * (X * X ^ (-3 : ℝ)) := by
      have := mul_le_mul_of_nonneg_left (hmul.trans_eq hstep) (by norm_num : (0:ℝ) ≤ 100)
      linarith
    have hB : (1 - β)⁻¹ ≤ X / c₅ := by
      rw [inv_eq_one_div]; exact hinvδ
    calc 100 * (m : ℝ) * (z ^ (1 - β) * z ^ (-(1 / 2 : ℝ))) * (1 - β)⁻¹
        ≤ (600 * (X * X ^ (-3 : ℝ))) * (X / c₅) :=
          mul_le_mul hA hB (by positivity) (by positivity)
      _ = 600 / (c₅ * X) := by
          rw [show (600 * (X * X ^ (-3 : ℝ))) * (X / c₅) = 600 * (X * X ^ (-3 : ℝ) * X) / c₅ by ring,
            hXpow, Real.rpow_neg_one]
          field_simp [hc₅.ne', hX0.ne']
  have hRx_le : Rx ≤ 2000 / (c₅ * X) := by
    rw [hRxdef]
    have h1 : x ^ ((1 - β) - 1 / 2) = x ^ (1 - β) * x ^ (-(1 / 2 : ℝ)) := by
      rw [← Real.rpow_add hxpos, sub_eq_add_neg]
    rw [h1, div_eq_mul_inv]
    have h2 : x ^ (1 - β) * x ^ (-(1 / 2 : ℝ)) ≤ 9 * (2 * X ^ (-3 : ℝ)) := by
      exact mul_le_mul hxδ_le (aux_invsqrt_bound hX0 hxq) (by positivity) (by norm_num)
    have hnn : 0 ≤ x ^ (1 - β) * x ^ (-(1 / 2 : ℝ)) := by positivity
    have hmul : (m : ℝ) * (x ^ (1 - β) * x ^ (-(1 / 2 : ℝ))) ≤ X * (9 * (2 * X ^ (-3 : ℝ))) :=
      mul_le_mul hmX h2 hnn (by positivity)
    have hstep : X * (9 * (2 * X ^ (-3 : ℝ))) = 18 * (X * X ^ (-3 : ℝ)) := by ring
    have hA : 100 * (m : ℝ) * (x ^ (1 - β) * x ^ (-(1 / 2 : ℝ))) ≤ 1800 * (X * X ^ (-3 : ℝ)) := by
      have := mul_le_mul_of_nonneg_left (hmul.trans_eq hstep) (by norm_num : (0:ℝ) ≤ 100)
      linarith
    have hB : (1 - β)⁻¹ ≤ X / c₅ := by
      rw [inv_eq_one_div]; exact hinvδ
    calc 100 * (m : ℝ) * (x ^ (1 - β) * x ^ (-(1 / 2 : ℝ))) * (1 - β)⁻¹
        ≤ (1800 * (X * X ^ (-3 : ℝ))) * (X / c₅) :=
          mul_le_mul hA hB (by positivity) (by positivity)
      _ = 1800 / (c₅ * X) := by
          rw [show (1800 * (X * X ^ (-3 : ℝ))) * (X / c₅) = 1800 * (X * X ^ (-3 : ℝ) * X) / c₅ by ring,
            hXpow, Real.rpow_neg_one]
          field_simp [hc₅.ne', hX0.ne']
      _ ≤ 2000 / (c₅ * X) := by
          apply div_le_div_of_nonneg_right _ (by positivity)
          norm_num
  have hρ_le : ρ ≤ 3 := by
    rw [hρdef, Real.rpow_def_of_pos hX0]
    have hexp : Real.log X * (b * (1 - β)) ≤ 1 := by nlinarith
    calc Real.exp (Real.log X * (b * (1 - β))) ≤ Real.exp 1 := Real.exp_le_exp.mpr hexp
      _ ≤ 3 := by have := Real.exp_one_lt_d9; linarith
  have hρ_sub : ρ - 1 ≤ 3 * (b * (1 - β) * Real.log X) := by
    rw [hρdef, Real.rpow_def_of_pos hX0]
    have hexp : Real.log X * (b * (1 - β)) ≤ 1 := by nlinarith
    have hnonneg : 0 ≤ Real.log X * (b * (1 - β)) := by positivity
    have hbound : Real.exp (Real.log X * (b * (1 - β))) - 1 ≤ 3 * (Real.log X * (b * (1 - β))) := by
      rcases eq_or_lt_of_le hnonneg with h0 | hpos
      · rw [← h0]; simp
      · have hcont : ContinuousOn Real.exp (Set.Icc 0 (Real.log X * (b * (1 - β)))) := Real.continuous_exp.continuousOn
        have hdiff : DifferentiableOn ℝ Real.exp
            (Set.Ioo 0 (Real.log X * (b * (1 - β)))) := Real.differentiable_exp.differentiableOn
        obtain ⟨c, hc, hder⟩ := exists_deriv_eq_slope (f := Real.exp) hpos hcont hdiff
        rw [Real.deriv_exp] at hder
        have hc_le : c ≤ 1 := le_trans hc.2.le hexp
        have hexpc : Real.exp c ≤ 3 := by
          have := Real.exp_le_exp.mpr hc_le
          have h1 : Real.exp 1 ≤ 3 := by have := Real.exp_one_lt_d9; linarith
          linarith
        have hsu : (Real.exp (Real.log X * (b * (1 - β))) - Real.exp 0) / (Real.log X * (b * (1 - β)) - 0) = Real.exp c := by rw [← hder]
        have hmul := congrArg (fun z => z * (Real.log X * (b * (1 - β)) - 0)) hsu
        simp only [div_mul_cancel₀ _ (ne_of_gt hpos), Real.exp_zero, sub_zero] at hmul
        have h3 := mul_le_mul_of_nonneg_right hexpc hnonneg
        nlinarith
    linarith
  have hshift := aux_shift_ineq χ hq ha hab hX hβ1
  have hshift' : Tz * (1 + 2 * ∑ p ∈ (Finset.Icc ⌈X ^ a⌉₊ ⌊X ^ b⌋₊).filter
      (fun p : ℕ => Nat.Prime p ∧ χ ((p : ℕ) : ZMod m) = 1), (p : ℝ) ^ (-β)) ≤ Tx := by
    simpa [Tz, Tx, z, x] using hshift
  set S : ℝ := ∑ p ∈ (Finset.Icc ⌈X ^ a⌉₊ ⌊X ^ b⌋₊).filter
      (fun p : ℕ => Nat.Prime p ∧ χ ((p : ℕ) : ZMod m) = 1), (p : ℝ) ^ (-β) with hSdef
  have hS_bound : S ≤ (2 * b + 2500 / c₅ ^ 2) * ((1 - β) * Real.log X) := by
    have hTzS : Tz * (1 + 2 * S) ≤ Tx := by simpa [S] using hshift'
    have hden : 0 < Tz := by linarith
    have h1 : 1 + 2 * S ≤ ρ * (1 + Rz) + Rx := by
      have hle : 1 + 2 * S ≤ Tx / Tz := by
        rw [le_div_iff₀ hden]
        linarith [hTzS]
      linarith [hle, hratio]
    have h2 : 2 * S ≤ (ρ - 1) + ρ * Rz + Rx := by linarith
    have h3 : ρ * Rz ≤ 3 * (600 / (c₅ * X)) := by
      exact mul_le_mul hρ_le hRz_le (by positivity) (by norm_num)
    have h4 : 2 * S ≤ 3 * (b * (1 - β) * Real.log X) + 3800 / (c₅ * X) := by
      have h3' : ρ * Rz ≤ 1800 / (c₅ * X) := by
        have := h3
        rw [show 3 * (600 / (c₅ * X)) = 1800 / (c₅ * X) by ring] at this
        exact this
      have hsum : (1800 : ℝ) / (c₅ * X) + 2000 / (c₅ * X) = 3800 / (c₅ * X) := by ring
      linarith [h2, hρ_sub, h3', hRx_le, hsum]
    have hpageX' : c₅ ≤ (1 - β) * X := by
      have hpageX : c₅ / X ≤ 1 - β :=
        (div_le_div_of_nonneg_left hc₅.le hmpos hmX).trans hpage
      rwa [div_le_iff₀ hX0] at hpageX
    have h5 : 1 / X ≤ (1 - β) * Real.log X / c₅ := by
      rw [div_le_div_iff₀ hX0 hc₅]
      nlinarith [hpageX', hδ0, hlogX1, hc₅, hX0]
    have h6 : 3800 / (c₅ * X) ≤ 3800 * ((1 - β) * Real.log X) / c₅ ^ 2 := by
      have hscale : (0 : ℝ) ≤ 3800 / c₅ := by positivity
      have := mul_le_mul_of_nonneg_left h5 hscale
      have e1 : (3800 / c₅) * (1 / X) = 3800 / (c₅ * X) := by ring
      have e2 : (3800 / c₅) * ((1 - β) * Real.log X / c₅) =
          3800 * ((1 - β) * Real.log X) / c₅ ^ 2 := by ring
      linarith [this, e1, e2]
    have h7 : 2 * S ≤ (3 * b + 3800 / c₅ ^ 2) * ((1 - β) * Real.log X) := by
      have h4b : 2 * S ≤ 3 * (b * (1 - β) * Real.log X) +
          3800 * ((1 - β) * Real.log X) / c₅ ^ 2 := by linarith [h4, h6]
      have heq : (3 * b + 3800 / c₅ ^ 2) * ((1 - β) * Real.log X) =
          3 * (b * (1 - β) * Real.log X) + 3800 * ((1 - β) * Real.log X) / c₅ ^ 2 := by ring
      linarith [h4b, heq]
    have ht_nonneg : 0 ≤ (1 - β) * Real.log X := by positivity
    have hcoef_le : 3 * b + 3800 / c₅ ^ 2 ≤ 2 * (2 * b + 2500 / c₅ ^ 2) := by
      have hc : 0 ≤ 1 / c₅ ^ 2 := by positivity
      have e : 2 * (2 * b + 2500 / c₅ ^ 2) - (3 * b + 3800 / c₅ ^ 2) = b + 1200 * (1 / c₅ ^ 2) := by ring
      have hpos : 0 ≤ b + 1200 * (1 / c₅ ^ 2) := by positivity
      linarith [e, hpos]
    calc S = (2 * S) / 2 := by ring
      _ ≤ ((3 * b + 3800 / c₅ ^ 2) * ((1 - β) * Real.log X)) / 2 :=
          div_le_div_of_nonneg_right h7 (by norm_num)
      _ ≤ ((2 * (2 * b + 2500 / c₅ ^ 2)) * ((1 - β) * Real.log X)) / 2 := by
          apply div_le_div_of_nonneg_right _ (by norm_num)
          exact mul_le_mul_of_nonneg_right hcoef_le ht_nonneg
      _ = (2 * b + 2500 / c₅ ^ 2) * ((1 - β) * Real.log X) := by ring
  have hQeq : (Finset.Icc ⌈X ^ a⌉₊ ⌊X ^ b⌋₊).filter
      (fun p : ℕ => Nat.Prime p ∧ χ ((p : ℕ) : ZMod m) = 1) =
      ((Finset.Icc ⌈X ^ a⌉₊ ⌊X ^ b⌋₊).filter
        (fun n : ℕ => IsPrimePow n ∧ χ ((n : ℕ) : ZMod m) = 1)).filter Nat.Prime := by
    ext p; simp only [Finset.mem_filter]
    constructor
    · rintro ⟨hpI, hpp, hχp⟩
      exact ⟨⟨hpI, (isPrimePow_nat_iff p).mpr ⟨p, 1, hpp, by norm_num, by simp⟩, hχp⟩, hpp⟩
    · rintro ⟨⟨hpI, -, hχp⟩, hpp⟩
      exact ⟨hpI, hpp, hχp⟩
  have hP_split : posPrimePowSum1129 χ a b X =
      (∑ p ∈ (Finset.Icc ⌈X ^ a⌉₊ ⌊X ^ b⌋₊).filter
        (fun p : ℕ => Nat.Prime p ∧ χ ((p : ℕ) : ZMod m) = 1), 1 / (p : ℝ)) +
      ∑ n ∈ ((Finset.Icc ⌈X ^ a⌉₊ ⌊X ^ b⌋₊).filter
        (fun n : ℕ => IsPrimePow n ∧ χ ((n : ℕ) : ZMod m) = 1)).filter (fun n => ¬ Nat.Prime n), 1 / (n : ℝ) := by
    unfold posPrimePowSum1129
    rw [← Finset.sum_filter_add_sum_filter_not
      ((Finset.Icc ⌈X ^ a⌉₊ ⌊X ^ b⌋₊).filter (fun n : ℕ => IsPrimePow n ∧ χ ((n : ℕ) : ZMod m) = 1))
      Nat.Prime (fun n => 1 / (n : ℝ))]
    congr 1
    rw [← hQeq]
  have hprime_le_S : (∑ p ∈ (Finset.Icc ⌈X ^ a⌉₊ ⌊X ^ b⌋₊).filter
      (fun p : ℕ => Nat.Prime p ∧ χ ((p : ℕ) : ZMod m) = 1), 1 / (p : ℝ)) ≤ S := by
    refine Finset.sum_le_sum fun p hp => ?_
    have hpp : p.Prime := (Finset.mem_filter.mp hp).2.1
    have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hpp.one_le
    have h1 : 1 / (p : ℝ) = (p : ℝ) ^ (-1 : ℝ) := by rw [Real.rpow_neg_one, one_div]
    have h2 : (p : ℝ) ^ (-1 : ℝ) ≤ (p : ℝ) ^ (-β) :=
      Real.rpow_le_rpow_of_exponent_le hp1 (by linarith : (-1 : ℝ) ≤ -β)
    exact h1.le.trans h2
  have hP_le : posPrimePowSum1129 χ a b X ≤ S + 10 * b / X := by
    rw [hP_split]
    have hcomp := aux_composite_bound hX ha hab
    have hsub : ((Finset.Icc ⌈X ^ a⌉₊ ⌊X ^ b⌋₊).filter
        (fun n : ℕ => IsPrimePow n ∧ χ ((n : ℕ) : ZMod m) = 1)).filter (fun n => ¬ Nat.Prime n) ⊆
        (Finset.Icc ⌈X ^ a⌉₊ ⌊X ^ b⌋₊).filter (fun n : ℕ => IsPrimePow n ∧ ¬ Nat.Prime n) := by
      intro n hn
      simp only [Finset.mem_filter] at hn ⊢
      exact ⟨hn.1.1, hn.1.2.1, hn.2⟩
    have hcomp' : ∑ n ∈ ((Finset.Icc ⌈X ^ a⌉₊ ⌊X ^ b⌋₊).filter
        (fun n : ℕ => IsPrimePow n ∧ χ ((n : ℕ) : ZMod m) = 1)).filter (fun n => ¬ Nat.Prime n),
        1 / (n : ℝ) ≤ 10 * b / X :=
      (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun n _ _ => by positivity)).trans hcomp
    linarith [hprime_le_S, hcomp']
  have hbX : 10 * b / X ≤ 10 * b / c₅ * ((1 - β) * Real.log X) := by
    have hpageX : c₅ / X ≤ 1 - β :=
      (div_le_div_of_nonneg_left hc₅.le hmpos hmX).trans hpage
    have hpageX' : c₅ ≤ (1 - β) * X := by rwa [div_le_iff₀ hX0] at hpageX
    have h1 : 1 / X ≤ (1 - β) * Real.log X / c₅ := by
      rw [div_le_div_iff₀ hX0 hc₅]
      nlinarith [hpageX', hδ0, hlogX1, hc₅, hX0]
    have := mul_le_mul_of_nonneg_left h1 (by positivity : (0:ℝ) ≤ 10 * b)
    have e1 : 10 * b * (1 / X) = 10 * b / X := by ring
    have e2 : 10 * b * ((1 - β) * Real.log X / c₅) =
        10 * b / c₅ * ((1 - β) * Real.log X) := by ring
    linarith [this, e1, e2]
  have hfinal : posPrimePowSum1129 χ a b X ≤ (2 * b + 4000 / c₅ ^ 2 + 10 * b / c₅) * ((1 - β) * Real.log X) := by
    have hS' := hS_bound
    have hP := hP_le
    have hcoef : 2 * b + 4000 / c₅ ^ 2 + 10 * b / c₅ =
        (2 * b + 2500 / c₅ ^ 2) + 1500 / c₅ ^ 2 + 10 * b / c₅ := by ring
    have hposfac : 0 ≤ (1 - β) * Real.log X := by positivity
    have h1500 : 0 ≤ 1500 / c₅ ^ 2 * ((1 - β) * Real.log X) := by positivity
    have hcomb : S + 10 * b / X ≤ ((2 * b + 2500 / c₅ ^ 2) + 10 * b / c₅) * ((1 - β) * Real.log X) := by
      have heq : ((2 * b + 2500 / c₅ ^ 2) + 10 * b / c₅) * ((1 - β) * Real.log X) =
          (2 * b + 2500 / c₅ ^ 2) * ((1 - β) * Real.log X) +
            (10 * b / c₅) * ((1 - β) * Real.log X) := by ring
      linarith [hS', hbX, heq]
    rw [hcoef]
    have hrew : ((2 * b + 2500 / c₅ ^ 2) + 1500 / c₅ ^ 2 + 10 * b / c₅) * ((1 - β) * Real.log X) =
        ((2 * b + 2500 / c₅ ^ 2) + 10 * b / c₅) * ((1 - β) * Real.log X) +
          1500 / c₅ ^ 2 * ((1 - β) * Real.log X) := by ring
    linarith [hP, hcomb, hrew, h1500]
  exact hfinal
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
  intro c₈ a b c₃₆ hc₈ ha hab hc₃₆
  obtain ⟨c₅, hc₅, hpage⟩ := page_real_zero_lower1129
  have hb0 : 0 < b := by linarith
  let Cstar : ℝ := 2 * b + 4000 / c₅ ^ 2 + 10 * b / c₅
  have hCpos : 0 < Cstar := by
    dsimp [Cstar]
    have h1 : 0 < 2 * b := by positivity
    have h2 : 0 < 4000 / c₅ ^ 2 := by positivity
    have h3 : 0 < 10 * b / c₅ := by positivity
    linarith
  refine ⟨min (1 / 8) (min (1 / (2 * b)) (1 / Cstar)), c₃₆, 4, ?_, hc₃₆, ?_⟩
  · exact lt_min (by norm_num) (lt_min (by positivity) (by positivity))
  · intro m hm0 χ β hK hβ1 hχ hq hzero X lam hmX hlam hs
    have hmpos : 0 < (m : ℝ) := by linarith
    have hX3 : 3 ≤ X := by linarith
    have hX0 : 0 < X := by linarith
    have hlogX1 : 1 ≤ Real.log X := by
      rw [Real.le_log_iff_exp_le hX0]; linarith [Real.exp_one_lt_d9]
    have hlam0 : 0 < lam := by linarith
    set c6 : ℝ := min (1 / 8) (min (1 / (2 * b)) (1 / Cstar)) with hc6
    have hc6pos : 0 < c6 :=
      lt_min (by norm_num) (lt_min (by positivity) (by positivity))
    have hc6_le1 : c6 ≤ 1 / (2 * b) := le_trans (min_le_right _ _) (min_le_left _ _)
    have hc6_leC : c6 ≤ 1 / Cstar := le_trans (min_le_right _ _) (min_le_right _ _)
    have hexp_le1 : Real.exp (-(c₃₆ * lam)) ≤ 1 := by
      apply Real.exp_le_one_iff.mpr
      nlinarith [hc₃₆, hc₈, hlam]
    have hexp_pos : 0 < Real.exp (-(c₃₆ * lam)) := Real.exp_pos _
    by_cases hbig : 1 < b * (1 - β) * Real.log X
    · have hδ0 : 0 < 1 - β := by linarith
      have h1 : (1 : ℝ) / (2 * b) < (1 - β) * Real.log X := by
        rw [div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * b)]
        have hbl : 0 < b * ((1 - β) * Real.log X) := by positivity
        have hbig' : 1 < b * ((1 - β) * Real.log X) := by linarith [hbig]
        nlinarith [hbig', hbl]
      calc c6 * Real.exp (-(c₃₆ * lam)) ≤ c6 * 1 :=
            mul_le_mul_of_nonneg_left hexp_le1 hc6pos.le
        _ = c6 := by ring
        _ ≤ 1 / (2 * b) := hc6_le1
        _ < (1 - β) * Real.log X := h1
    · push_neg at hbig
      have hpage_m : c₅ / (m : ℝ) ≤ 1 - β := hpage m hm0 χ β hχ hβ1 hzero
      have hP := aux_final_bound χ hχ hq ha hab hc₅ hβ1 hzero hpage_m hmX hX3 hbig
      have hP' : Real.exp (-(c₃₆ * lam)) < Cstar * ((1 - β) * Real.log X) := by
        refine lt_of_lt_of_le hs ?_
        simpa [Cstar] using hP
      have hdiv : Real.exp (-(c₃₆ * lam)) / Cstar < (1 - β) * Real.log X := by
        rw [div_lt_iff₀ hCpos]; linarith
      have h1 : c6 * Real.exp (-(c₃₆ * lam)) ≤
          (1 / Cstar) * Real.exp (-(c₃₆ * lam)) :=
        mul_le_mul_of_nonneg_right hc6_leC hexp_pos.le
      have h2 : (1 / Cstar) * Real.exp (-(c₃₆ * lam)) =
          Real.exp (-(c₃₆ * lam)) / Cstar := by ring
      linarith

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
