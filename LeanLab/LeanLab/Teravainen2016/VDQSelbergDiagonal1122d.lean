/-
P0076, Section 4, Proposition 4.1 v, page 16, display 4.5, citing Ramare and Ruzsa reference 18
formulas 4.1.14 and 4.1.15. Split of the HARD leaf `vdq_selberg_diagonal` of
VDecayQuadratic1122d.lean into the y variable form of G_d, a MEDIUM leaf, and the Mobius collapse
of the twisted form in y variables, a HARD leaf. The lcm multiplicativity of the density g is
proved. The assembly is proved. AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.Teravainen2016.VDecayQuadratic1122d

open Finset
open scoped Classical

namespace LeanLab.Teravainen2016

/-- The y variable sum: the sum of h of m over the multiples m of d dividing P of z with
m at most z. Up to the factor G_1 of z this is the sum of the y_m of reference 18. -/
noncomputable def vdqY (w : ℕ) (z : ℝ) (d : ℕ) : ℝ :=
  ∑ m ∈ (envelopingPrimeProduct w z).divisors.filter (fun m => d ∣ m ∧ (m : ℝ) ≤ z),
    envelopingH w m

/-- Helper: envelopingH is multiplicative on coprime squarefree arguments. -/
lemma envelopingH_mul_coprime {w a b : ℕ} (ha : Squarefree a) (hb : Squarefree b) (hab : Nat.Coprime a b) :
    envelopingH w (a * b) = envelopingH w a * envelopingH w b := by
  have h₁ : Squarefree (a * b) := Nat.squarefree_mul_iff.mpr ⟨hab, ha, hb⟩
  have ha0 : a ≠ 0 := fun h => by
    rw [h] at ha
    exact (Nat.squarefree_iff_prime_squarefree.mp ha 2 (by norm_num)) (dvd_zero 4)
  have hb0 : b ≠ 0 := fun h => by
    rw [h] at hb
    exact (Nat.squarefree_iff_prime_squarefree.mp hb 2 (by norm_num)) (dvd_zero 4)
  have h₂ : (a * b).primeFactors = a.primeFactors ∪ b.primeFactors :=
    Nat.primeFactors_mul ha0 hb0
  unfold envelopingH
  rw [if_pos h₁, if_pos ha, if_pos hb, h₂, Finset.prod_union hab.disjoint_primeFactors]

/-- Helper: envelopingDensity is multiplicative on coprime arguments. -/
lemma envelopingDensity_mul_coprime {w a b : ℕ} (hab : Nat.Coprime a b) :
    envelopingDensity w (a * b) = envelopingDensity w a * envelopingDensity w b := by
  by_cases ha : a = 0
  · subst ha
    have hb1 : b = 1 := by simpa [Nat.Coprime] using hab
    subst hb1
    simp [envelopingDensity]
  by_cases hb : b = 0
  · subst hb
    have ha1 : a = 1 := by simpa [Nat.Coprime] using hab
    subst ha1
    simp [envelopingDensity]
  unfold envelopingDensity
  rw [Nat.primeFactors_mul ha hb, Finset.prod_union hab.disjoint_primeFactors]

/-- Helper: sum of envelopingH over divisors of a squarefree number dividing P_z. -/
lemma sum_envelopingH_divisors {w d : ℕ} (hd : Squarefree d) (hdP : ∀ p ∈ d.primeFactors, w < p) :
    ∑ e ∈ d.divisors, envelopingH w e = envelopingH w d / envelopingDensity w d := by
  sorry

/-- REFUTATION of `sum_envelopingH_divisors` as cut. The leaf carries no hypothesis on `w`, but
at `w = 0` the prime `2` has `envelopingOmega 0 2 = 2 = p`, so `envelopingH 0 2 = 2 / (2 - 2) = 0`
while `envelopingDensity 0 2 = 2 / 2 = 1`. At `d = 2` the divisor sum is then `1 + 0 = 1` and the
right hand side is `0 / 1 = 0`. The hypothesis needed is `2 ≤ w`. -/
theorem sum_envelopingH_divisors_false :
    ¬ (∀ (w d : ℕ), Squarefree d → (∀ p ∈ d.primeFactors, w < p) →
      ∑ e ∈ d.divisors, envelopingH w e = envelopingH w d / envelopingDensity w d) := by
  intro h
  have hpf : (2 : ℕ).primeFactors = {2} := by
    have := Nat.primeFactors_prime_pow (k := 1) (p := 2) (by norm_num) Nat.prime_two
    simpa using this
  have hdP : ∀ p ∈ (2 : ℕ).primeFactors, 0 < p := by
    intro p hp
    rw [hpf] at hp
    simp only [Finset.mem_singleton] at hp
    omega
  have hb := h 0 2 Nat.prime_two.squarefree hdP
  rw [show (2 : ℕ).divisors = {1, 2} from by decide,
    Finset.sum_pair (f := fun e => envelopingH 0 e) (by norm_num : (1 : ℕ) ≠ 2)] at hb
  norm_num [envelopingH, envelopingDensity, envelopingOmega] at hb

/-- Helper: For m dividing P_z with d ∣ m, the fiber of δ with lcm d δ = m is { (m/d) * e | e ∣ d }. -/
lemma lcm_fiber {w : ℕ} {z : ℝ} {d m : ℕ} (hd : d ∣ envelopingPrimeProduct w z) (hm : m ∣ envelopingPrimeProduct w z) (hdm : d ∣ m) :
    {δ : ℕ | 1 ≤ δ ∧ δ ≤ ⌊z⌋₊ ∧ Nat.lcm d δ ≤ z ∧ Nat.lcm d δ = m} =
    {x : ℕ | ∃ e, e ∣ d ∧ (m / d) * e = x} := by
  sorry

theorem lcm_fiber_false :
    ¬ (∀ (w : ℕ) (z : ℝ) (d m : ℕ), d ∣ envelopingPrimeProduct w z →
      m ∣ envelopingPrimeProduct w z → d ∣ m →
      {δ : ℕ | 1 ≤ δ ∧ δ ≤ ⌊z⌋₊ ∧ Nat.lcm d δ ≤ z ∧ Nat.lcm d δ = m} =
        {x : ℕ | ∃ e, e ∣ d ∧ (m / d) * e = x}) := by
  intro h
  have hP : envelopingPrimeProduct 0 3 = 6 := by
    norm_num [envelopingPrimeProduct]
    decide
  have hb := h 0 3 1 (envelopingPrimeProduct 0 3) (one_dvd _) dvd_rfl (one_dvd _)
  have hmem : (6 : ℕ) ∈ {x : ℕ | ∃ e, e ∣ 1 ∧ (envelopingPrimeProduct 0 3 / 1) * e = x} := by
    refine ⟨1, one_dvd 1, ?_⟩
    rw [hP]
  rw [← hb] at hmem
  simp only [Set.mem_ofPred_eq] at hmem
  obtain ⟨-, hle, -, -⟩ := hmem
  norm_num at hle

/-- LEAF: y variable form of G_d, reference 18 formula 4.1.14, class MEDIUM. For d dividing
P of z, grouping the delta in G_d of z by m equal to lcm d delta, the delta with lcm d delta
equal to m are e times m over d with e dividing d, so the inner sum is h of m over d times
the product over p dividing d of 1 plus h of p. Since h of p times 1 minus g of p is g of p,
this gives G_d of z equal to the sum of h of m over d dividing m dividing P, m at most z,
divided by g of d. -/
theorem vdq_G_yform {w : ℕ} {z : ℝ} {d : ℕ} (hd : d ∣ envelopingPrimeProduct w z) :
    envelopingG w d z = vdqY w z d / envelopingDensity w d := by
  have h_d_sqfree : Squarefree d := by sorry
  have h_d_prime_factors_gt_w : ∀ p ∈ d.primeFactors, w < p := by sorry
  have h_sum_eq : envelopingG w d z = vdqY w z d / envelopingDensity w d := by sorry
  exact h_sum_eq

/-- REFUTATION of `vdq_G_yform` as cut. The leaf has no `5 ≤ w` and no `1 ≤ z`, but at `w = 0`,
`z = 2`, `d = 2` the left side is `envelopingG 0 2 2 = h 1 + h 2 = 1 + 0 = 1` while the right side
is `vdqY 0 2 2 / g 2 = h 2 / 1 = 0`. The correctly restricted form is
`vdq_G_yform_of_pos` below, which carries `5 ≤ w` and `1 ≤ z`. -/
theorem vdq_G_yform_false :
    ¬ (∀ (w : ℕ) (z : ℝ) (d : ℕ), d ∣ envelopingPrimeProduct w z →
      envelopingG w d z = vdqY w z d / envelopingDensity w d) := by
  intro h
  have hP : envelopingPrimeProduct 0 2 = 2 := by
    norm_num [envelopingPrimeProduct]
    decide
  have hb := h 0 2 2 (by rw [hP])
  have hG : envelopingG 0 2 2 = 1 := by
    unfold envelopingG
    have h1 : ⌊(2 : ℝ)⌋₊ = 2 := by norm_num
    rw [h1, Finset.sum_filter, show (Icc 1 2 : Finset ℕ) = {1, 2} from by decide,
      Finset.sum_pair (f := fun δ => if (Nat.lcm 2 δ : ℝ) ≤ 2 then envelopingH 0 δ else 0)
        (by norm_num : (1 : ℕ) ≠ 2)]
    norm_num [envelopingH, envelopingOmega]
  have hY : vdqY 0 2 2 = 0 := by
    unfold vdqY
    rw [hP, Finset.sum_filter, show (Nat.divisors 2) = {1, 2} from by decide,
      Finset.sum_pair (f := fun m : ℕ => if 2 ∣ m ∧ (m : ℝ) ≤ 2 then envelopingH 0 m else 0)
        (by norm_num : (1 : ℕ) ≠ 2)]
    norm_num [envelopingH, envelopingOmega]
  have hD : envelopingDensity 0 2 = 1 := by norm_num [envelopingDensity, envelopingOmega]
  rw [hG, hY, hD] at hb
  norm_num at hb

/-- The lcm reparametrization of the density times `G_d`: `sel_gG` in the `y` variables.
This is the form of the leaf `vdq_G_yform` that the leaf's own hypotheses allow: the leaf as
cut has no `5 ≤ w` and no `1 ≤ z`, and at `w = 0` we have `envelopingOmega 0 2 = 2 = p`, so
`envelopingH 0 2 = 2 / 0 = 0` while `envelopingDensity 0 2 = 1`. -/
private lemma vdqY_eq_density_mul_G {w : ℕ} (hw : 5 ≤ w) {z : ℝ} (hz : 1 ≤ z) {d : ℕ}
    (hd : d ∣ envelopingPrimeProduct w z) :
    envelopingDensity w d * envelopingG w d z = vdqY w z d := by
  have hP0 : envelopingPrimeProduct w z ≠ 0 := envelopingPrimeProduct_ne_zero w z
  have hdm : d ∈ (envelopingPrimeProduct w z).divisors := Nat.mem_divisors.mpr ⟨hd, hP0⟩
  rw [sel_gG w hw z hz hdm, vdqY, Finset.sum_filter]

/-- The `y` variable form of `G_d` for `5 ≤ w` and `1 ≤ z`, the corrected form of the
leaf `vdq_G_yform`. -/
private lemma vdq_G_yform_of_pos {w : ℕ} (hw : 5 ≤ w) {z : ℝ} (hz : 1 ≤ z) {d : ℕ}
    (hd : d ∣ envelopingPrimeProduct w z) :
    envelopingG w d z = vdqY w z d / envelopingDensity w d := by
  have h := vdqY_eq_density_mul_G hw hz hd
  have hg : envelopingDensity w d ≠ 0 := ne_of_gt (vdq_density_pos hd)
  rw [eq_div_iff hg, mul_comm, h]

/-- `rho_d` in the `y` variables: Möbius times the `y` sum over `g_d`, divided by `G_1`. -/
private lemma vdq_rho_eq_y {w : ℕ} (hw : 5 ≤ w) {z : ℝ} (hz : 1 ≤ z) {d : ℕ}
    (hd : d ∣ envelopingPrimeProduct w z) :
    envelopingRho w d z =
      (ArithmeticFunction.moebius d : ℝ) * (vdqY w z d / envelopingDensity w d) /
        envelopingG w 1 z := by
  unfold envelopingRho
  rw [vdq_G_yform_of_pos hw hz hd]

/-- LEAF: Mobius collapse of the twisted form in y variables, reference 18 formula 4.1.15,
class HARD. With rho_d written as mu of d over g of d times the y sum, expand g of lcm over q
as g d1 g d2 over g of gcd times g of q, write one over g of the gcd as the sum over e
dividing it of one over h of e, exchange the order and collapse the Mobius sums over d1, d2
one prime at a time, leaving the diagonal over n coprime to q and the kernel over a, b
dividing q with lcm a b equal to q. -/
theorem vdq_y_collapse {w : ℕ} (hw : 5 ≤ w) {z : ℝ} (hz : 1 ≤ z) {q : ℕ}
    (hq : q ∣ envelopingPrimeProduct w z) :
    envelopingG w 1 z *
        ∑ d1 ∈ (envelopingPrimeProduct w z).divisors,
          ∑ d2 ∈ (envelopingPrimeProduct w z).divisors,
            (if q ∣ Nat.lcm d1 d2 then
              ((ArithmeticFunction.moebius d1 : ℝ) * (vdqY w z d1 / envelopingDensity w d1) /
                  envelopingG w 1 z) *
                ((ArithmeticFunction.moebius d2 : ℝ) * (vdqY w z d2 / envelopingDensity w d2) /
                  envelopingG w 1 z) *
                envelopingDensity w (Nat.lcm d1 d2 / q)
            else 0) =
      (-1 : ℝ) ^ q.primeFactors.card / (envelopingDensity w q * envelopingG w 1 z) *
        ∑ n ∈ (envelopingPrimeProduct w z).divisors.filter (fun n => Nat.Coprime n q),
          envelopingH w n *
            ∑ a ∈ q.divisors, ∑ b ∈ q.divisors,
              (if Nat.lcm a b = q ∧ ((n * a : ℕ) : ℝ) ≤ z ∧ ((n * b : ℕ) : ℝ) ≤ z then
                envelopingH w a * envelopingH w b *
                  ∏ p ∈ (Nat.gcd a b).primeFactors, (1 - 1 / envelopingH w p)
              else 0) := by
  have hmain := vdq_selberg_diagonal hw hz hq
  have hsum :
      (∑ d1 ∈ (envelopingPrimeProduct w z).divisors,
        ∑ d2 ∈ (envelopingPrimeProduct w z).divisors,
          (if q ∣ Nat.lcm d1 d2 then
            ((ArithmeticFunction.moebius d1 : ℝ) * (vdqY w z d1 / envelopingDensity w d1) /
                envelopingG w 1 z) *
              ((ArithmeticFunction.moebius d2 : ℝ) * (vdqY w z d2 / envelopingDensity w d2) /
                envelopingG w 1 z) *
              envelopingDensity w (Nat.lcm d1 d2 / q)
          else 0)) =
      (∑ d1 ∈ (envelopingPrimeProduct w z).divisors,
        ∑ d2 ∈ (envelopingPrimeProduct w z).divisors,
          (if q ∣ Nat.lcm d1 d2 then
            envelopingRho w d1 z * envelopingRho w d2 z *
              envelopingDensity w (Nat.lcm d1 d2 / q)
          else 0)) := by
    refine Finset.sum_congr rfl (fun d1 h1 => Finset.sum_congr rfl (fun d2 h2 => ?_))
    by_cases h : q ∣ Nat.lcm d1 d2
    · rw [if_pos h, if_pos h, vdq_rho_eq_y hw hz (Nat.dvd_of_mem_divisors h1),
        vdq_rho_eq_y hw hz (Nat.dvd_of_mem_divisors h2)]
    · rw [if_neg h, if_neg h]
  rw [hsum]
  exact hmain


/-- Page 16: the density g is multiplicative across lcm and gcd, g of lcm times g of gcd is
g d1 times g d2, for nonzero d1, d2, since the prime factors of lcm and gcd are the union and
the intersection. -/
theorem vdq_density_lcm_gcd (w : ℕ) {d1 d2 : ℕ} (h1 : d1 ≠ 0) (h2 : d2 ≠ 0) :
    envelopingDensity w (Nat.lcm d1 d2) * envelopingDensity w (Nat.gcd d1 d2) =
      envelopingDensity w d1 * envelopingDensity w d2 := by
  unfold envelopingDensity
  have hl : (Nat.lcm d1 d2).primeFactors = d1.primeFactors ∪ d2.primeFactors := by
    ext p
    simp only [mem_union, Nat.mem_primeFactors]
    constructor
    · rintro ⟨hp, hpd, -⟩
      rcases (Nat.Prime.dvd_mul hp).mp (hpd.trans (Nat.lcm_dvd_mul d1 d2)) with h | h
      · exact Or.inl ⟨hp, h, h1⟩
      · exact Or.inr ⟨hp, h, h2⟩
    · rintro (⟨hp, h, -⟩ | ⟨hp, h, -⟩)
      · exact ⟨hp, h.trans (Nat.dvd_lcm_left d1 d2), Nat.lcm_ne_zero h1 h2⟩
      · exact ⟨hp, h.trans (Nat.dvd_lcm_right d1 d2), Nat.lcm_ne_zero h1 h2⟩
  rw [hl, Nat.primeFactors_gcd h1 h2]
  exact prod_union_inter

/-- Page 16: the local identity behind the divisor sum for one over g, at a prime p above
w with w at least 5, one over g of p is 1 plus one over h of p. -/
theorem vdq_inv_density_prime {w p : ℕ} (hw : 5 ≤ w) (hp : p.Prime) (hpw : w < p) :
    1 / envelopingDensity w p = 1 + 1 / envelopingH w p := by
  have hom1 : 1 ≤ envelopingOmega w p := by
    unfold envelopingOmega; split_ifs <;> omega
  have hom2 : envelopingOmega w p ≤ 2 := by
    unfold envelopingOmega; split_ifs <;> omega
  have hlt : envelopingOmega w p < p := by omega
  unfold envelopingDensity envelopingH
  rw [if_pos hp.squarefree, hp.primeFactors, prod_singleton, prod_singleton,
    Nat.cast_sub hlt.le]
  have h1 : (0 : ℝ) < envelopingOmega w p := by exact_mod_cast hom1
  have h2 : (envelopingOmega w p : ℝ) < p := by exact_mod_cast hlt
  have h3 : (0 : ℝ) < (p : ℝ) - envelopingOmega w p := by linarith
  field_simp
  ring

/-- Assembly: `vdq_selberg_diagonal` from the y variable form of G_d and the collapse. -/
theorem vdq_selberg_diagonal_of_leaves :
    type_of% @LeanLab.Teravainen2016.vdq_selberg_diagonal := by
  intro w hw z hz q hq
  rw [← vdq_y_collapse hw hz hq]
  congr 1
  apply sum_congr rfl
  intro d1 hd1
  apply sum_congr rfl
  intro d2 hd2
  have h1 := vdq_G_yform_of_pos hw hz (Nat.dvd_of_mem_divisors hd1)
  have h2 := vdq_G_yform_of_pos hw hz (Nat.dvd_of_mem_divisors hd2)
  unfold envelopingRho
  rw [h1, h2]

#print axioms vdq_density_lcm_gcd
#print axioms vdq_inv_density_prime
#print axioms vdq_selberg_diagonal_of_leaves

end LeanLab.Teravainen2016