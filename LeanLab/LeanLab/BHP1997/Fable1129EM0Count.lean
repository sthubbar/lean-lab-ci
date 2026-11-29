/-
CLOUD S5, burst fable-20261129, BHP1997, unit em0-split, layer 2, stacked on layer 1.
SPLIT of `Fable1129EM0Split.leaf_518_E_M0_prefix`, P0069 Baker Harman Pintz 1997, page 19
and page 43 display 5.1.

Page 19, read from the page image: "Let E_q consist of those characters χ (mod q) for which
L(s, χ) has a zero β + iγ with β ≥ 1 - ε / L^(4/5), |γ| ≤ x." Then "|E_q| = 0 if q ≤ L^(2A),
|E_q| ≤ 1 if L^(2A) < q ≤ exp(L^(4/5))", from Prachar [25], and for q > exp(L^(4/5)), from
Montgomery [21] Theorem 12.1 with 1 - σ = ε / L^(4/5), "|E_q| ≪ exp(7 ε L^(1/5))".

* `excSet`, the ONE new definition: the page 19 set, one fixed set for every coefficient family.
* `leaf_page19_zero_count`, LEAF, HARD, a citation wall: the three printed size statements.
  CITED Prachar 1957 and Montgomery 1971 Theorem 12.1. WAITING COPY: neither book is in papers/.
* `excSet_count`, the page 3 count `card E_q ≤ C q^(1/2) L^(-2A)`, from that leaf by the proved
  absorption arithmetic of Task670ExceptionalCount. No sorry of its own.
* `prefix_cont`, `prefix_int_add`, `count_union`, `prefix51_add`, `prefix51_neg`, PROVED: prefix
  forms of `DecompC165d.l34s_add` and `l34s_neg`, display 5.1 over prefixes closed under sums
  and sign, with the union of the exceptional sets or any larger set.
* `leaf_prefix51_rawLower`, LEAF, HARD: display 5.1 for every prefix of the raw b0 off `excSet`.
* `leaf_518_E_M0_prefix_of_count`, the assembly, with the exact type of the layer 1 leaf.

AI wrote the Lean code. Binary Goldbach is open; nothing here changes that.
-/
import LeanLab.BHP1997.Fable1129EM0Split
import LeanLab.BHP1997.Task670ExceptionalCount
import LeanLab.BHP1997.Prep1122Lemma34Split51

namespace LeanLab.BHP1997.Fable1129EM0Count
open Classical Complex DecompC165b LowerShortC165
open scoped BigOperators
open MeasureTheory

/-- P0069 Baker Harman Pintz 1997, page 19: `E_q`, the characters `χ` mod `q` for which
`L(s, χ)` has a zero `β + iγ` with `β ≥ 1 - ε / L^(4/5)` and `|γ| ≤ x`, where `L = log x`.
The clause `β < 1` is tacit in the paper, where a zero means a zero in the critical strip; it
is spelled out because Mathlib gives `LFunction 1 1` a junk value at the pole. The modulus
`q = 0`, which the paper does not have and Mathlib's `LFunction` excludes, gets the empty set. -/
noncomputable def excSet (ε x : ℝ) (q : ℕ) : Finset (DirichletCharacter ℂ q) :=
  if h : q = 0 then ∅ else
    haveI : NeZero q := ⟨h⟩
    (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (fun χ =>
      ∃ ρ : ℂ, DirichletCharacter.LFunction χ ρ = 0 ∧
        1 - ε / Real.log x ^ (4 / 5 : ℝ) ≤ ρ.re ∧ ρ.re < 1 ∧ |ρ.im| ≤ x)

/-- LEAF: page 19, the three size statements for `E_q`. P0069 Baker Harman Pintz 1997: for
every `B > 0` and large x, `E_q` is empty if `q ≤ L^B`, has at most one element if
`q ≤ exp(L^(4/5))`, and has at most `C exp(7 ε L^(1/5))` elements. The first two are CITED from
Prachar [25], Primzahlverteilung 1957: the zero free region with `max(log q, L^(4/5))`, at most
one exceptional real character, and the Siegel bound for its conductor, so the constant is not
effective. The third is CITED from Montgomery [21], Topics in Multiplicative Number Theory 1971,
Theorem 12.1, `Σ_χ N(σ, x, χ) ≪ (qx)^(3(1-σ)) L^14` at `1 - σ = ε / L^(4/5)`. Class HARD, a
citation wall. WAITING COPY: no copy of either book is in papers/. -/
theorem leaf_page19_zero_count {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1/10^8) :
    ∀ B : ℝ, 0 < B → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ q : ℕ, 1 ≤ q → q ≤ sieveQ ε x →
      ((q : ℝ) ≤ Real.log x ^ B → excSet ε x q = ∅) ∧
      ((q : ℝ) ≤ Real.exp (Real.log x ^ (4 / 5 : ℝ)) → (excSet ε x q).card ≤ 1) ∧
      ((excSet ε x q).card : ℝ) ≤ C * Real.exp (7 * ε * Real.log x ^ (1 / 5 : ℝ)) := by
  sorry

/-- P0069 page 19 last line and page 3 display 1.9: `card E_q ≤ C q^(1/2) L^(-2A)`, from the
three cases of page 19 used with the free exponent `4A`. No sorry of its own; CONDITIONAL ON
`leaf_page19_zero_count`. -/
theorem excSet_count {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1/10^8) :
    ∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ q : ℕ, 1 ≤ q → q ≤ sieveQ ε x →
      ((excSet ε x q).card : ℝ) ≤ C * (q : ℝ) ^ (1 / 2 : ℝ) * Real.log x ^ (-2 * A) := by
  intro A hA
  obtain ⟨C0, h0⟩ := leaf_page19_zero_count hε hε8 (4 * A) (by positivity)
  obtain ⟨L0, hL0⟩ := Filter.eventually_atTop.mp
    (Task670ExceptionalCount.eventually_large_modulus_scale ε A)
  refine ⟨max (max C0 (Real.exp (max L0 1))) (|C0| + 1), fun x hx q hq1 hq2 => ?_⟩
  have hx0 : C0 ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hx
  have hxe : Real.exp (max L0 1) ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hx
  have hxpos : 0 < x := lt_of_lt_of_le (Real.exp_pos _) hxe
  have hLm : max L0 1 ≤ Real.log x := (Real.le_log_iff_exp_le hxpos).mpr hxe
  have hLL0 : L0 ≤ Real.log x := le_trans (le_max_left _ _) hLm
  have hL1 : (1 : ℝ) ≤ Real.log x := le_trans (le_max_right _ _) hLm
  have hLpos : 0 < Real.log x := by linarith
  have hCf : |C0| + 1 ≤ max (max C0 (Real.exp (max L0 1))) (|C0| + 1) := le_max_right _ _
  have habs : 0 ≤ |C0| := abs_nonneg _
  have hK : 0 ≤ (q : ℝ) ^ (1 / 2 : ℝ) * Real.log x ^ (-2 * A) :=
    mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) (Real.rpow_nonneg hLpos.le _)
  obtain ⟨ha, hb, hc⟩ := h0 x hx0 q hq1 hq2
  rw [mul_assoc]
  by_cases h1 : (q : ℝ) ≤ Real.log x ^ (4 * A)
  · rw [ha h1, Finset.card_empty, Nat.cast_zero]
    exact mul_nonneg (by linarith) hK
  · by_cases h2 : (q : ℝ) ≤ Real.exp (Real.log x ^ (4 / 5 : ℝ))
    · have hm := Task670ExceptionalCount.middle_modulus_card hLpos (le_of_not_ge h1)
        (excSet ε x q) (hb h2)
      calc ((excSet ε x q).card : ℝ) ≤ 1 * ((q : ℝ) ^ (1 / 2 : ℝ) * Real.log x ^ (-2 * A)) := by
            rw [one_mul]; exact hm
        _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) hK
    · have hs := hL0 (Real.log x) hLL0 (q : ℝ) (le_of_not_ge h2)
      calc ((excSet ε x q).card : ℝ) ≤ C0 * Real.exp (7 * ε * Real.log x ^ (1 / 5 : ℝ)) := hc
        _ ≤ |C0| * Real.exp (7 * ε * Real.log x ^ (1 / 5 : ℝ)) :=
            mul_le_mul_of_nonneg_right (le_abs_self _) (Real.exp_pos _).le
        _ ≤ |C0| * ((q : ℝ) ^ (1 / 2 : ℝ) * Real.log x ^ (-2 * A)) :=
            mul_le_mul_of_nonneg_left hs habs
        _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) hK

/-- The integrand of display 5.1 over any finite set of positive integers is continuous.
Prefix form of `DecompC165d.l34s_cont`. PROVED. -/
theorem prefix_cont (s : Finset ℕ) (hs : ∀ m ∈ s, m ≠ 0) (q : ℕ) (χ : DirichletCharacter ℂ q)
    (c : ℕ → ℝ) {k : ℝ} (hk : 0 < k) :
    Continuous (fun t : ℝ => ‖∑ m ∈ s, (c m : ℂ) * χ (m : ZMod q) /
        (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 / (k ^ 2 + t ^ 2)) := by
  refine Continuous.div ?_ ((continuous_const.pow 2).add (continuous_id.pow 2))
    (fun t => (add_pos_of_pos_of_nonneg (pow_pos hk 2) (sq_nonneg t)).ne')
  refine (Continuous.norm ?_).pow 2
  refine continuous_finsetSum _ (fun m hm => ?_)
  have hm0 : (m : ℂ) ≠ 0 := by exact_mod_cast hs m hm
  refine continuous_const.div ?_ (fun t h => hm0 ((Complex.cpow_eq_zero_iff _ _).mp h).1)
  exact Continuous.const_cpow
    (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)) (Or.inl hm0)

/-- P0069 page 43 display 5.1, one character: the weighted mean square of a sum of two
Dirichlet polynomials over the same finite set is at most twice the sum of the two. PROVED. -/
theorem prefix_int_add (s : Finset ℕ) (hs : ∀ m ∈ s, m ≠ 0) (q : ℕ) (χ : DirichletCharacter ℂ q)
    (u v w : ℕ → ℝ) (hw : ∀ m ∈ s, w m = u m + v m) {k Y : ℝ} (hk : 0 < k) (hY : 0 ≤ Y) :
    (∫ t in (-Y)..Y, ‖∑ m ∈ s, (w m : ℂ) * χ (m : ZMod q) /
        (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 / (k ^ 2 + t ^ 2)) ≤
      2 * (∫ t in (-Y)..Y, ‖∑ m ∈ s, (u m : ℂ) * χ (m : ZMod q) /
        (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 / (k ^ 2 + t ^ 2)) +
      2 * (∫ t in (-Y)..Y, ‖∑ m ∈ s, (v m : ℂ) * χ (m : ZMod q) /
        (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 / (k ^ 2 + t ^ 2)) := by
  refine DecompC165d.l34s_int_le hY _ _ _ (prefix_cont s hs q χ w hk) (prefix_cont s hs q χ u hk)
    (prefix_cont s hs q χ v hk) (fun t => ?_)
  have hsum : ∑ m ∈ s, (w m : ℂ) * χ (m : ZMod q) / (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I) =
      ∑ m ∈ s, (u m : ℂ) * χ (m : ZMod q) / (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I) +
      ∑ m ∈ s, (v m : ℂ) * χ (m : ZMod q) / (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun m hm => ?_)
    rw [hw m hm]; push_cast; ring
  have hd : 0 < k ^ 2 + t ^ 2 := add_pos_of_pos_of_nonneg (pow_pos hk 2) (sq_nonneg t)
  rw [hsum, mul_div_assoc', mul_div_assoc', ← add_div]
  refine div_le_div_of_nonneg_right ?_ hd.le
  set a := ∑ m ∈ s, (u m : ℂ) * χ (m : ZMod q) / (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)
  set b := ∑ m ∈ s, (v m : ℂ) * χ (m : ZMod q) / (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)
  have h1 : ‖a + b‖ ^ 2 ≤ (‖a‖ + ‖b‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le a b) 2
  nlinarith [sq_nonneg (‖a‖ - ‖b‖)]

/-- P0069 page 19 and page 3: the count `C q^(1/2) L^(-2A)` passes to the union of two
exceptional sets. PROVED. -/
theorem count_union {ε : ℝ} (Eu Ev : ℝ → ℝ → (q : ℕ) → Finset (DirichletCharacter ℂ q))
    (hu : ∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ q : ℕ, 1 ≤ q → q ≤ sieveQ ε x →
      ((Eu A x q).card : ℝ) ≤ C * (q : ℝ) ^ (1 / 2 : ℝ) * Real.log x ^ (-2 * A))
    (hv : ∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ q : ℕ, 1 ≤ q → q ≤ sieveQ ε x →
      ((Ev A x q).card : ℝ) ≤ C * (q : ℝ) ^ (1 / 2 : ℝ) * Real.log x ^ (-2 * A)) :
    ∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ q : ℕ, 1 ≤ q → q ≤ sieveQ ε x →
      ((Eu A x q ∪ Ev A x q).card : ℝ) ≤ C * (q : ℝ) ^ (1 / 2 : ℝ) * Real.log x ^ (-2 * A) := by
  intro A hA
  obtain ⟨Cu, hCu⟩ := hu A hA
  obtain ⟨Cv, hCv⟩ := hv A hA
  refine ⟨max (max Cu Cv) (max 1 (|Cu| + |Cv|)), fun x hx q hq1 hq2 => ?_⟩
  have hxu : Cu ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hx
  have hxv : Cv ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hx
  have hx1 : (1 : ℝ) ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hx
  have hCC : |Cu| + |Cv| ≤ max (max Cu Cv) (max 1 (|Cu| + |Cv|)) :=
    le_trans (le_max_right _ _) (le_max_right _ _)
  have hK : 0 ≤ (q : ℝ) ^ (1 / 2 : ℝ) * Real.log x ^ (-2 * A) :=
    mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) (Real.rpow_nonneg (Real.log_nonneg hx1) _)
  have habs : Cu + Cv ≤ |Cu| + |Cv| := add_le_add (le_abs_self _) (le_abs_self _)
  calc ((Eu A x q ∪ Ev A x q).card : ℝ) ≤ (Eu A x q).card + (Ev A x q).card := by
        exact_mod_cast Finset.card_union_le _ _
    _ ≤ Cu * (q : ℝ) ^ (1 / 2 : ℝ) * Real.log x ^ (-2 * A) +
        Cv * (q : ℝ) ^ (1 / 2 : ℝ) * Real.log x ^ (-2 * A) :=
      add_le_add (hCu x hxu q hq1 hq2) (hCv x hxv q hq1 hq2)
    _ = (Cu + Cv) * ((q : ℝ) ^ (1 / 2 : ℝ) * Real.log x ^ (-2 * A)) := by ring
    _ ≤ max (max Cu Cv) (max 1 (|Cu| + |Cv|)) *
        ((q : ℝ) ^ (1 / 2 : ℝ) * Real.log x ^ (-2 * A)) :=
      mul_le_mul_of_nonneg_right (by linarith) hK
    _ = _ := by ring

/-- P0069 page 43 display 5.1 over prefixes, closed under sums: if it holds for u off `Eu` and
for v off `Ev`, uniformly in the cut, and `w = u + v` on J for large x, then it holds for w off
every E containing `Eu ∪ Ev`. Prefix form of `DecompC165d.l34s_add`. PROVED. -/
theorem prefix51_add {ε : ℝ} (u v w : ℝ → ℕ → ℝ)
    (E Eu Ev : ℝ → ℝ → (q : ℕ) → Finset (DirichletCharacter ℂ q))
    (hE : ∀ A x q, Eu A x q ∪ Ev A x q ⊆ E A x q)
    (hw : ∃ C0 : ℝ, ∀ x : ℝ, C0 ≤ x → ∀ m ∈ rightInterval ε x, w x m = u x m + v x m)
    (hu : ∀ A : ℝ, 0 < A → ∀ A' : ℝ, 0 < A' → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ q : ℕ,
        1 ≤ q → q ≤ sieveQ ε x →
        ∀ i ∈ Finset.Icc ⌊x ^ (11 / 20 + ε)⌋₊ ⌊2 * x ^ (11 / 20 + ε)⌋₊,
        ∑ χ ∈ ((Finset.univ : Finset (DirichletCharacter ℂ q)) \ Eu A x q).filter (· ≠ 1),
          ∫ t in (-x ^ (11 / 20 + ε))..(x ^ (11 / 20 + ε)),
            ‖∑ m ∈ (rightInterval ε x).filter (fun m => m ≤ i),
                (u x m : ℂ) * χ (m : ZMod q) /
                (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 /
              ((x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2 + t ^ 2) ≤
          C * (x ^ (11 / 20 + ε) / (x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2) *
            Real.log x ^ (-A'))
    (hv : ∀ A : ℝ, 0 < A → ∀ A' : ℝ, 0 < A' → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ q : ℕ,
        1 ≤ q → q ≤ sieveQ ε x →
        ∀ i ∈ Finset.Icc ⌊x ^ (11 / 20 + ε)⌋₊ ⌊2 * x ^ (11 / 20 + ε)⌋₊,
        ∑ χ ∈ ((Finset.univ : Finset (DirichletCharacter ℂ q)) \ Ev A x q).filter (· ≠ 1),
          ∫ t in (-x ^ (11 / 20 + ε))..(x ^ (11 / 20 + ε)),
            ‖∑ m ∈ (rightInterval ε x).filter (fun m => m ≤ i),
                (v x m : ℂ) * χ (m : ZMod q) /
                (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 /
              ((x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2 + t ^ 2) ≤
          C * (x ^ (11 / 20 + ε) / (x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2) *
            Real.log x ^ (-A')) :
    ∀ A : ℝ, 0 < A → ∀ A' : ℝ, 0 < A' → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ q : ℕ,
        1 ≤ q → q ≤ sieveQ ε x →
        ∀ i ∈ Finset.Icc ⌊x ^ (11 / 20 + ε)⌋₊ ⌊2 * x ^ (11 / 20 + ε)⌋₊,
        ∑ χ ∈ ((Finset.univ : Finset (DirichletCharacter ℂ q)) \ E A x q).filter (· ≠ 1),
          ∫ t in (-x ^ (11 / 20 + ε))..(x ^ (11 / 20 + ε)),
            ‖∑ m ∈ (rightInterval ε x).filter (fun m => m ≤ i),
                (w x m : ℂ) * χ (m : ZMod q) /
                (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 /
              ((x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2 + t ^ 2) ≤
          C * (x ^ (11 / 20 + ε) / (x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2) *
            Real.log x ^ (-A') := by
  obtain ⟨C0, hw⟩ := hw
  intro A hA A' hA'
  obtain ⟨Cu, hCu⟩ := hu A hA A' hA'
  obtain ⟨Cv, hCv⟩ := hv A hA A' hA'
  refine ⟨max (max Cu Cv) (max (max C0 1) (2 * (|Cu| + |Cv|))), fun x hx q hq1 hq2 i hi => ?_⟩
  have hxu : Cu ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hx
  have hxv : Cv ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hx
  have hx0 : C0 ≤ x :=
    le_trans (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_right _ _))) hx
  have hx1 : (1 : ℝ) ≤ x :=
    le_trans (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_right _ _))) hx
  have hCC : 2 * (|Cu| + |Cv|) ≤ max (max Cu Cv) (max (max C0 1) (2 * (|Cu| + |Cv|))) :=
    le_trans (le_max_right _ _) (le_max_right _ _)
  have hIu := hCu x hxu q hq1 hq2 i hi
  have hIv := hCv x hxv q hq1 hq2 i hi
  have hY : 0 < x ^ (11 / 20 + ε) := Real.rpow_pos_of_pos (by linarith) _
  have hQ : (1 : ℝ) ≤ (sieveQ ε x : ℝ) := by exact_mod_cast hq1.trans hq2
  have hq : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq1
  have hk : 0 < x ^ (11 / 20 + ε) / (q * sieveQ ε x) :=
    div_pos hY (mul_pos (by linarith) (by linarith))
  have hX : 0 ≤ (x ^ (11 / 20 + ε) / (x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2) *
      Real.log x ^ (-A') :=
    mul_nonneg (div_nonneg hY.le (sq_nonneg _)) (Real.rpow_nonneg (Real.log_nonneg hx1) _)
  have habs : Cu + Cv ≤ |Cu| + |Cv| := add_le_add (le_abs_self _) (le_abs_self _)
  have hs : ∀ m ∈ (rightInterval ε x).filter (fun m => m ≤ i), m ≠ 0 := by
    intro m hm
    have h := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hm).1).1
    exact (lt_of_le_of_lt (Nat.zero_le _) h).ne'
  have hnn : ∀ (c : ℕ → ℝ) (χ : DirichletCharacter ℂ q),
      0 ≤ ∫ t in (-x ^ (11 / 20 + ε))..(x ^ (11 / 20 + ε)),
        ‖∑ m ∈ (rightInterval ε x).filter (fun m => m ≤ i), (c m : ℂ) * χ (m : ZMod q) /
            (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 /
          ((x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2 + t ^ 2) := by
    intro c χ
    exact intervalIntegral.integral_nonneg (by linarith)
      (fun t _ => div_nonneg (sq_nonneg _) (add_nonneg (sq_nonneg _) (sq_nonneg _)))
  have hpt := fun χ : DirichletCharacter ℂ q =>
    prefix_int_add ((rightInterval ε x).filter (fun m => m ≤ i)) hs q χ (u x) (v x) (w x)
      (fun m hm => hw x hx0 m (Finset.mem_filter.mp hm).1) hk hY.le
  have hsubu : ((Finset.univ : Finset (DirichletCharacter ℂ q)) \ E A x q).filter
      (· ≠ 1) ⊆ ((Finset.univ : Finset (DirichletCharacter ℂ q)) \ Eu A x q).filter (· ≠ 1) := by
    intro χ hχ
    have := @hE A x q χ
    simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_union, Finset.mem_univ,
      true_and] at hχ this ⊢
    tauto
  have hsubv : ((Finset.univ : Finset (DirichletCharacter ℂ q)) \ E A x q).filter
      (· ≠ 1) ⊆ ((Finset.univ : Finset (DirichletCharacter ℂ q)) \ Ev A x q).filter (· ≠ 1) := by
    intro χ hχ
    have := @hE A x q χ
    simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_union, Finset.mem_univ,
      true_and] at hχ this ⊢
    tauto
  have hS1 := Finset.sum_le_sum (fun χ (_ : χ ∈ ((Finset.univ : Finset (DirichletCharacter ℂ q)) \
    E A x q).filter (· ≠ 1)) => hpt χ)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hS1
  have hSu := Finset.sum_le_sum_of_subset_of_nonneg hsubu (fun χ _ _ => hnn (u x) χ)
  have hSv := Finset.sum_le_sum_of_subset_of_nonneg hsubv (fun χ _ _ => hnn (v x) χ)
  refine hS1.trans ?_
  calc _ ≤ 2 * (Cu * (x ^ (11 / 20 + ε) / (x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2) *
          Real.log x ^ (-A')) +
        2 * (Cv * (x ^ (11 / 20 + ε) / (x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2) *
          Real.log x ^ (-A')) := by linarith
    _ = (2 * (Cu + Cv)) * ((x ^ (11 / 20 + ε) / (x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2) *
          Real.log x ^ (-A')) := by ring
    _ ≤ max (max Cu Cv) (max (max C0 1) (2 * (|Cu| + |Cv|))) *
        ((x ^ (11 / 20 + ε) / (x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2) *
          Real.log x ^ (-A')) := mul_le_mul_of_nonneg_right (by linarith) hX
    _ = _ := by ring

/-- P0069 page 43 display 5.1 over prefixes passes from u to -u, with the same E. Prefix form
of `DecompC165d.l34s_neg`. PROVED. -/
theorem prefix51_neg {ε : ℝ} (u : ℝ → ℕ → ℝ)
    (E : ℝ → ℝ → (q : ℕ) → Finset (DirichletCharacter ℂ q))
    (hu : ∀ A : ℝ, 0 < A → ∀ A' : ℝ, 0 < A' → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ q : ℕ,
        1 ≤ q → q ≤ sieveQ ε x →
        ∀ i ∈ Finset.Icc ⌊x ^ (11 / 20 + ε)⌋₊ ⌊2 * x ^ (11 / 20 + ε)⌋₊,
        ∑ χ ∈ ((Finset.univ : Finset (DirichletCharacter ℂ q)) \ E A x q).filter (· ≠ 1),
          ∫ t in (-x ^ (11 / 20 + ε))..(x ^ (11 / 20 + ε)),
            ‖∑ m ∈ (rightInterval ε x).filter (fun m => m ≤ i),
                (u x m : ℂ) * χ (m : ZMod q) /
                (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 /
              ((x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2 + t ^ 2) ≤
          C * (x ^ (11 / 20 + ε) / (x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2) *
            Real.log x ^ (-A')) :
    ∀ A : ℝ, 0 < A → ∀ A' : ℝ, 0 < A' → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ q : ℕ,
        1 ≤ q → q ≤ sieveQ ε x →
        ∀ i ∈ Finset.Icc ⌊x ^ (11 / 20 + ε)⌋₊ ⌊2 * x ^ (11 / 20 + ε)⌋₊,
        ∑ χ ∈ ((Finset.univ : Finset (DirichletCharacter ℂ q)) \ E A x q).filter (· ≠ 1),
          ∫ t in (-x ^ (11 / 20 + ε))..(x ^ (11 / 20 + ε)),
            ‖∑ m ∈ (rightInterval ε x).filter (fun m => m ≤ i),
                ((-u x m : ℝ) : ℂ) * χ (m : ZMod q) /
                (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 /
              ((x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2 + t ^ 2) ≤
          C * (x ^ (11 / 20 + ε) / (x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2) *
            Real.log x ^ (-A') := by
  intro A hA A' hA'
  obtain ⟨C, hC⟩ := hu A hA A' hA'
  refine ⟨C, fun x hx q hq1 hq2 i hi => le_of_eq_of_le ?_ (hC x hx q hq1 hq2 i hi)⟩
  refine Finset.sum_congr rfl (fun χ _ => ?_)
  congr 1
  funext t
  simp only [Complex.ofReal_neg, neg_mul, neg_div, Finset.sum_neg_distrib, norm_neg]

/-- LEAF: page 52 "We have proved (5.1) ... for b0(m)", display 5.1 on page 43, for every
prefix of the raw b0 `rawLower` of page 51 and over the characters outside the page 19 set
`excSet` other than `χ0`, uniformly in the cut. P0069 Baker Harman Pintz 1997: Lemmas 30 to 35
with the decomposition 5.15 on pages 50 and 51; to be cut along 5.15 into the retained
families. Class HARD. CONDITIONAL on the cited Theorem 4 and Lemma 9. -/
theorem leaf_prefix51_rawLower (h4 : Thm4.Theorem4Paper) (h9 : MeanValue132.Lemma9)
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1/10^8) :
    ∀ A' : ℝ, 0 < A' → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ q : ℕ,
        1 ≤ q → q ≤ sieveQ ε x →
        ∀ i ∈ Finset.Icc ⌊x ^ (11 / 20 + ε)⌋₊ ⌊2 * x ^ (11 / 20 + ε)⌋₊,
        ∑ χ ∈ ((Finset.univ : Finset (DirichletCharacter ℂ q)) \ excSet ε x q).filter (· ≠ 1),
          ∫ t in (-x ^ (11 / 20 + ε))..(x ^ (11 / 20 + ε)),
            ‖∑ m ∈ (rightInterval ε x).filter (fun m => m ≤ i),
                (rawLower ε x m : ℂ) * χ (m : ZMod q) /
                (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 /
              ((x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2 + t ^ 2) ≤
          C * (x ^ (11 / 20 + ε) / (x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2) *
            Real.log x ^ (-A') := by
  sorry

/-- The assembly: the layer 1 leaf `Fable1129EM0Split.leaf_518_E_M0_prefix` with `E = excSet`,
the same set for every `A`, from the page 19 count and the prefix 5.1 leaf. No sorry of its own;
CONDITIONAL ON `leaf_page19_zero_count` and `leaf_prefix51_rawLower`. -/
theorem leaf_518_E_M0_prefix_of_count (h4 : Thm4.Theorem4Paper) (h9 : MeanValue132.Lemma9)
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1/10^8) :
    ∃ E : ℝ → ℝ → (q : ℕ) → Finset (DirichletCharacter ℂ q),
      ∀ A : ℝ, 0 < A → ∀ A' : ℝ, 0 < A' → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ q : ℕ,
        1 ≤ q → q ≤ sieveQ ε x →
        ((E A x q).card : ℝ) ≤ C * (q : ℝ) ^ (1 / 2 : ℝ) * Real.log x ^ (-2 * A) ∧
        ∀ i ∈ Finset.Icc ⌊x ^ (11 / 20 + ε)⌋₊ ⌊2 * x ^ (11 / 20 + ε)⌋₊,
        ∑ χ ∈ ((Finset.univ : Finset (DirichletCharacter ℂ q)) \ E A x q).filter (· ≠ 1),
          ∫ t in (-x ^ (11 / 20 + ε))..(x ^ (11 / 20 + ε)),
            ‖∑ m ∈ (rightInterval ε x).filter (fun m => m ≤ i),
                (rawLower ε x m : ℂ) * χ (m : ZMod q) /
                (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 /
              ((x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2 + t ^ 2) ≤
          C * (x ^ (11 / 20 + ε) / (x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2) *
            Real.log x ^ (-A') := by
  refine ⟨fun _ x q => excSet ε x q, fun A hA A' hA' => ?_⟩
  obtain ⟨C1, hC1⟩ := excSet_count hε hε8 A hA
  obtain ⟨C2, hC2⟩ := leaf_prefix51_rawLower h4 h9 hε hε8 A' hA'
  refine ⟨max (max C1 C2) 1, fun x hx q hq1 hq2 => ?_⟩
  have hx1 : C1 ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hx
  have hx2 : C2 ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hx
  have hxx : (1 : ℝ) ≤ x := le_trans (le_max_right _ _) hx
  have hY : 0 < x ^ (11 / 20 + ε) := Real.rpow_pos_of_pos (by linarith) _
  have hK : 0 ≤ (q : ℝ) ^ (1 / 2 : ℝ) * Real.log x ^ (-2 * A) :=
    mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) (Real.rpow_nonneg (Real.log_nonneg hxx) _)
  have hX : 0 ≤ (x ^ (11 / 20 + ε) / (x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2) *
      Real.log x ^ (-A') :=
    mul_nonneg (div_nonneg hY.le (sq_nonneg _)) (Real.rpow_nonneg (Real.log_nonneg hxx) _)
  constructor
  · calc ((excSet ε x q).card : ℝ) ≤ C1 * ((q : ℝ) ^ (1 / 2 : ℝ) * Real.log x ^ (-2 * A)) := by
          rw [← mul_assoc]; exact hC1 x hx1 q hq1 hq2
      _ ≤ max (max C1 C2) 1 * ((q : ℝ) ^ (1 / 2 : ℝ) * Real.log x ^ (-2 * A)) :=
          mul_le_mul_of_nonneg_right (le_trans (le_max_left _ _) (le_max_left _ _)) hK
      _ = _ := by ring
  · intro i hi
    refine (hC2 x hx2 q hq1 hq2 i hi).trans ?_
    calc _ = C2 * ((x ^ (11 / 20 + ε) / (x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2) *
          Real.log x ^ (-A')) := by ring
      _ ≤ max (max C1 C2) 1 * ((x ^ (11 / 20 + ε) / (x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2) *
          Real.log x ^ (-A')) :=
          mul_le_mul_of_nonneg_right (le_trans (le_max_right _ _) (le_max_left _ _)) hX
      _ = _ := by ring

example : type_of% @leaf_518_E_M0_prefix_of_count =
    type_of% @Fable1129EM0Split.leaf_518_E_M0_prefix := rfl

end LeanLab.BHP1997.Fable1129EM0Count
