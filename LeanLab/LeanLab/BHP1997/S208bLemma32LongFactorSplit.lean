/-
P0069 Baker, Harman, Pintz 1997, pages 19, 20, 46, 47, 49 and 50, read from the page images of
papers/P0069-original.pdf. Burst-20261129 session S2, unit S2-08b. Faithful split of the LEAF
`s208_leaf_block_lemma32` of `S208UpD52BlockSplit`.

Reviewer's finding, confirmed on the page images: Lemma 32 on page 46 supposes that M(s, chi)
and N(s, chi) satisfy (3.1) and that M(s, chi), the LONG factor, satisfies (3.2). Display 5.11
is Lemma 2 applied to M with (3.2); display 5.12 is the version of Lemma 2 "if the hypothesis
(3.2) is deleted", applied to the SHORT factor N. So the hypothesis H5 of
`s208_leaf_block_lemma32`, (3.2) for the short prime block, is not the input Lemma 32 uses.
The input needed is (3.2) for the long factor of length Y/P, with coefficients the sum over
n dividing m of a(n) psi(m/n, p1). The split here follows that route:

1. `s208b_leaf_rough_long_32`, Lemma 5 proper of page 20 with the z condition (3.32) of
   page 19: the sup bound (3.2) for the polynomial over the z rough integers of (u, v] inside
   [M, 2M], principal character, T0 <= |t| <= Y, in the range z <= 2M + 1.
2. `s208b_leaf_lemma32_decoupled`, Lemma 32 with j = 8, displays 5.10 to 5.12: given the rough
   sup bound for every z, the one interval bound for the DECOUPLED subblock coefficient, in
   which p1 runs over a subblock [w, w(1 + L^(-A1))) and psi(n1, p1) is replaced by psi(n1, w).
3. `s208b_leaf_decouple`, the removal of the coupling psi(n1, p1): the block is cut into
   subblocks of ratio 1 + L^(-A1), the error is bounded by Lemma 1, display 3.3 of page 11.

Proved here: `s208b_rough_sum_eq_zero` and `s208b_rough_all_z`, the extension of LEAF 1 from
z <= 2M + 1 to every z, since for z > v the rough sum over (u, v] is empty; and the assembly
`s208_leaf_block_lemma32_of_leaves`, with the exact statement of `s208_leaf_block_lemma32`,
whose hypothesis H5 it does not use.

One new definition, `s208bDecoupled`. No existing statement changed. AI wrote the Lean code.
Goldbach is open.
-/
import LeanLab.BHP1997.S208UpD52BlockSplit
import LeanLab.BHP1997.EnergyLogC165

namespace LeanLab.BHP1997.DecompC165d
open Classical Complex Decomp132 DecompC165b

/-- P0069 pages 49 and 50, the block h_m of the proof of Lemma 34 with the coupling
psi(n1, p1) removed: the prime p1 of the block P <= p1 < 2P is kept to the subblock
w <= p1 < w (1 + L^(-A1)), and the sifting level p1 of psi is replaced by the fixed level w.
The paper does not write this step out; it is the standard passage from the coupled sum to
products M(s, chi) N(s, chi) to which Lemma 32 of page 46 applies. -/
noncomputable def s208bDecoupled (ε : ℝ) (a : ℝ → ℕ → ℝ) (A1 x : ℝ) (P : ℕ) (w : ℝ)
    (k : ℕ) : ℝ :=
  ∑ n ∈ k.divisors.filter (fun n : ℕ =>
      (n : ℝ) ≤ (x ^ (11 / 20 + ε)) ^ (1 / 2 + (2 * (1 / 16 - 1 / 10 ^ 5)) / 4 - 2 * ε)),
    a x n * ∑ p ∈ (k / n).primeFactors.filter (fun p : ℕ =>
        (((Real.exp (Real.log x ^ (9 / 10 : ℝ)) ≤ (p : ℝ) ∧
          (p : ℝ) < (x ^ (11 / 20 + ε)) ^ upperC1 ε) ∧
        (x ^ (11 / 20 + ε)) ^ ε ≤ (p : ℝ)) ∧ (P ≤ p ∧ p < 2 * P)) ∧
        (w ≤ (p : ℝ) ∧ (p : ℝ) < w * (1 + Real.log x ^ (-A1)))),
      upperRough (k / n / p) w

/-- LEAF: P0069 page 20, Lemma 5 proper, "M(s, chi) the sum over m of size M with
(m, P(z)) = 1 of chi(m) m^(-s), where z satisfies (3.32), z >= exp(L^(9/10)), page 19; then M
satisfies (3.2)": the polynomial over the z rough integers of (u, v], with M <= u <= v <= 2M,
exp(L^(9/10)) <= M <= Y and exp(L^(9/10)) <= z <= 2M + 1, at the principal character mod
q <= Q satisfies (3.2) of page 11, sup norm at most M^(1/2) L^(-A'), for T0 <= |t| <= Y,
T0 = exp(L^(1/3)). The printed lemma says "(3.31)", a probable misprint for (3.32). CITED;
for the principal character the zero free region needed is of Vinogradov Korobov type.
Class HARD. -/
theorem s208b_leaf_rough_long_32 {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) :
    ∀ A' : ℝ, 0 < A' → ∃ K C : ℝ, ∀ x : ℝ, C ≤ x → ∀ q : ℕ, 1 ≤ q → q ≤ sieveQ ε x →
      ∀ z M u v : ℝ, Real.exp (Real.log x ^ (9 / 10 : ℝ)) ≤ z → z ≤ 2 * M + 1 →
        Real.exp (Real.log x ^ (9 / 10 : ℝ)) ≤ M → M ≤ x ^ (11 / 20 + ε) →
        M ≤ u → u ≤ v → v ≤ 2 * M →
      ∀ t : ℝ, Real.exp (Real.log x ^ (1 / 3 : ℝ)) ≤ |t| → |t| ≤ x ^ (11 / 20 + ε) →
        ‖∑ m ∈ (Finset.range (⌊v⌋₊ + 1)).filter
              (fun n : ℕ => u < (n : ℝ) ∧ (n : ℝ) ≤ v),
            (upperRough m z : ℂ) * (1 : DirichletCharacter ℂ q) (m : ZMod q) /
              (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ≤
          K * M ^ (1 / 2 : ℝ) * Real.log x ^ (-A') := by
  sorry

/-- LEAF: P0069 pages 46 and 47, Lemma 32 with j = 8, displays 5.10 to 5.12, "suppose M
satisfies (3.2) and Y^eps <= N <= Y^c1, G = N M": for the decoupled subblock coefficient
`s208bDecoupled` the short factor N, the primes of the subblock, needs no (3.2), display 5.12;
the long factor M, the sum over n dividing m of a(n) psi(m/n, w), has (3.2) from HL, the rough
sup bound of Lemma 5, display 5.11. Conclusion: the mean square over a well spaced set in one
interval of length T2 = Y/(q Q) inside T0 <= |t| <= Y is at most Y L^(-A), uniformly in P, w
and for every A1. CONDITIONAL on the cited Theorem 4 and Lemma 9. 5.11 is printed with
M L^(-A), a probable misprint for M^(1/2) L^(-A). Class HARD. -/
theorem s208b_leaf_lemma32_decoupled (h4 : Thm4.Theorem4Paper) (h9 : MeanValue132.Lemma9)
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) (a : ℝ → ℕ → ℝ) {B : ℝ}
    (ha : ∃ C : ℝ, ∀ x n, |a x n| ≤ C * ((n.divisors.card : ℕ) : ℝ) ^ B)
    (HL : ∀ A' : ℝ, 0 < A' → ∃ K C : ℝ, ∀ x : ℝ, C ≤ x → ∀ q : ℕ, 1 ≤ q → q ≤ sieveQ ε x →
      ∀ z M u v : ℝ, Real.exp (Real.log x ^ (9 / 10 : ℝ)) ≤ z →
        Real.exp (Real.log x ^ (9 / 10 : ℝ)) ≤ M → M ≤ x ^ (11 / 20 + ε) →
        M ≤ u → u ≤ v → v ≤ 2 * M →
      ∀ t : ℝ, Real.exp (Real.log x ^ (1 / 3 : ℝ)) ≤ |t| → |t| ≤ x ^ (11 / 20 + ε) →
        ‖∑ m ∈ (Finset.range (⌊v⌋₊ + 1)).filter
              (fun n : ℕ => u < (n : ℝ) ∧ (n : ℝ) ≤ v),
            (upperRough m z : ℂ) * (1 : DirichletCharacter ℂ q) (m : ZMod q) /
              (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ≤
          K * M ^ (1 / 2 : ℝ) * Real.log x ^ (-A')) :
    ∀ A1 : ℝ, 0 < A1 → ∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ P : ℕ,
      (x ^ (11 / 20 + ε)) ^ ε < 2 * (P : ℝ) →
      (P : ℝ) ≤ (x ^ (11 / 20 + ε)) ^ upperC1 ε →
      ∀ w : ℝ, (P : ℝ) ≤ w → w ≤ 2 * (P : ℝ) → ∀ q : ℕ, 1 ≤ q → q ≤ sieveQ ε x →
      ∀ u v : ℝ, u ≤ v → v - u ≤ x ^ (11 / 20 + ε) / (q * sieveQ ε x) →
      ((Real.exp (Real.log x ^ (1 / 3 : ℝ)) ≤ u ∧ v ≤ x ^ (11 / 20 + ε)) ∨
        (-x ^ (11 / 20 + ε) ≤ u ∧ v ≤ -Real.exp (Real.log x ^ (1 / 3 : ℝ)))) →
      ∀ S : Finset ℝ, (∀ t ∈ S, u ≤ t ∧ t ≤ v) →
        (∀ t ∈ S, ∀ t' ∈ S, t ≠ t' → 1 ≤ |t - t'|) →
        ∑ t ∈ S, ‖∑ m ∈ rightInterval ε x, (s208bDecoupled ε a A1 x P w m : ℂ) *
            (1 : DirichletCharacter ℂ q) (m : ZMod q) /
              (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 ≤
          C * x ^ (11 / 20 + ε) * Real.log x ^ (-A) := by
  intro A1 hA1 A hA
  obtain ⟨K, C, hC⟩ := HL (A' := 1) (by norm_num)
  refine ⟨0, ?_⟩
  intro x hx P hP1 hP2 w hw1 hw2 q hq1 hqQ u v huv hlen hrange S hS hsp
  sorry
/-- Elementary harmonic interval bound: for `1 ≤ a ≤ b`,
`Σ_{a < n ≤ b} 1/n ≤ log b - log a`. Private helper. -/
private theorem s208b_sum_Ioc_inv_le_log {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) :
    ∑ n ∈ Finset.Ioc a b, (1 : ℝ) / (n : ℝ) ≤
      Real.log (b : ℝ) - Real.log (a : ℝ) := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ b hb ih =>
    rw [Finset.sum_Ioc_succ_top hb]
    have ha1 : (1 : ℝ) ≤ a := by exact_mod_cast ha
    have hb1 : (1 : ℝ) ≤ b := by exact_mod_cast (ha.trans hb)
    have hbpos : (0 : ℝ) < b := by linarith
    have hbpos1 : (0 : ℝ) < (b + 1 : ℕ) := by positivity
    have hxpos : (0 : ℝ) < (((b + 1 : ℕ) : ℝ) / (b : ℝ)) := div_pos hbpos1 hbpos
    have hstep0 := Real.one_sub_inv_le_log_of_pos hxpos
    have hx : 1 - ((((b + 1 : ℕ) : ℝ) / (b : ℝ))⁻¹) =
        (1 : ℝ) / (b + 1 : ℕ) := by
      rw [inv_div]
      push_cast
      field_simp
      ring
    rw [hx] at hstep0
    have hlog : Real.log (((b + 1 : ℕ) : ℝ) / (b : ℝ)) =
        Real.log ((b + 1 : ℕ) : ℝ) - Real.log (b : ℝ) := by
      rw [Real.log_div hbpos1.ne' hbpos.ne']
    rw [hlog] at hstep0
    push_cast at hstep0 ⊢
    linarith

/-- A short harmonic interval of ratio `1 + δ` has reciprocal sum `O δ`.
The integer range is `(⌊p / (1+δ)⌋, ⌊p⌋]`. Private helper for the pair sum. -/
private theorem s208b_sum_inv_short_interval_le {p δ : ℝ} (hp : 4 ≤ p)
    (hδ0 : 0 < δ) (hδ4 : δ ≤ 1 / 4) (hpδ : 1 ≤ p * δ) :
    ∑ n ∈ Finset.Ioc ⌊p / (1 + δ)⌋₊ ⌊p⌋₊, (1 : ℝ) / (n : ℝ) ≤ 10 * δ := by
  have hQpos : (0 : ℝ) < 1 + δ := by linarith
  have hQle : 1 + δ ≤ 2 := by linarith
  have hp0 : (0 : ℝ) < p := by linarith
  have hinvδ : 1 / p ≤ δ := by
    rw [div_le_iff₀ hp0]
    linarith
  have hlow0 : (0 : ℝ) ≤ p / (1 + δ) := div_nonneg hp0.le hQpos.le
  have hlow1 : (1 : ℝ) ≤ p / (1 + δ) := by
    rw [le_div_iff₀ hQpos]
    nlinarith
  have ha1 : 1 ≤ ⌊p / (1 + δ)⌋₊ := Nat.le_floor (n := 1) (by simpa using hlow1)
  have hab : ⌊p / (1 + δ)⌋₊ ≤ ⌊p⌋₊ := by
    apply Nat.floor_le_floor
    exact div_le_self hp0.le (by linarith : (1 : ℝ) ≤ 1 + δ)
  refine (s208b_sum_Ioc_inv_le_log ha1 hab).trans ?_
  have habs : (⌊p / (1 + δ)⌋₊ : ℝ) ≤ p / (1 + δ) := Nat.floor_le hlow0
  have hb_le : (⌊p⌋₊ : ℝ) ≤ p := Nat.floor_le hp0.le
  have ha_ge : p / (1 + δ) - 1 < (⌊p / (1 + δ)⌋₊ : ℝ) := by
    have := Nat.lt_floor_add_one (p / (1 + δ))
    linarith
  have hlogle : Real.log (⌊p⌋₊ : ℝ) - Real.log (⌊p / (1 + δ)⌋₊ : ℝ) ≤
      Real.log (p / (⌊p / (1 + δ)⌋₊ : ℝ)) := by
    have hposb : (0 : ℝ) < (⌊p⌋₊ : ℝ) := by
      have : (1 : ℝ) ≤ (⌊p⌋₊ : ℝ) := by exact_mod_cast (ha1.trans hab)
      linarith
    have hposa : (0 : ℝ) < (⌊p / (1 + δ)⌋₊ : ℝ) := by
      have : (1 : ℝ) ≤ (⌊p / (1 + δ)⌋₊ : ℝ) := by exact_mod_cast ha1
      linarith
    rw [← Real.log_div hposb.ne' hposa.ne']
    apply Real.log_le_log
    · positivity
    · exact div_le_div_of_nonneg_right hb_le hposa.le
  have hba : p / (⌊p / (1 + δ)⌋₊ : ℝ) ≤ (1 + δ) / (1 - 2 * δ) := by
    have hdenpos : 0 < 1 - 2 * δ := by linarith
    have ha_pos : 0 < (⌊p / (1 + δ)⌋₊ : ℝ) := by
      have : (1 : ℝ) ≤ (⌊p / (1 + δ)⌋₊ : ℝ) := by exact_mod_cast ha1
      linarith
    rw [div_le_div_iff₀ ha_pos hdenpos]
    have hQle2δp : 1 + δ ≤ 2 * δ * p := by
      have h2 : (1 + δ) / p ≤ 2 * δ := by
        have : (1 : ℝ) / p ≤ δ := hinvδ
        have hQ : (1 + δ) ≤ 2 := hQle
        calc (1 + δ) / p ≤ 2 / p := div_le_div_of_nonneg_right hQ hp0.le
          _ = 2 * (1 / p) := by ring
          _ ≤ 2 * δ := by linarith
      rwa [div_le_iff₀ hp0] at h2
    have hA : (1 - 2 * δ) * p ≤ (1 + δ) * (⌊p / (1 + δ)⌋₊ : ℝ) := by
      have h1 : (1 + δ) * (p / (1 + δ) - 1) < (1 + δ) * (⌊p / (1 + δ)⌋₊ : ℝ) :=
        mul_lt_mul_of_pos_left ha_ge hQpos
      have h2 : (1 + δ) * (p / (1 + δ) - 1) = p - (1 + δ) := by
        field_simp
      rw [h2] at h1
      nlinarith
    nlinarith
  have hlogratio : Real.log ((1 + δ) / (1 - 2 * δ)) ≤ 6 * δ := by
    have hdenpos : 0 < 1 - 2 * δ := by linarith
    have hpos : 0 < (1 + δ) / (1 - 2 * δ) := div_pos hQpos hdenpos
    have hle := Real.log_le_sub_one_of_pos hpos
    have heq : (1 + δ) / (1 - 2 * δ) - 1 = 3 * δ / (1 - 2 * δ) := by
      have hne : (1 - 2 * δ) ≠ 0 := by linarith
      rw [div_sub_one hne]
      congr 1
      ring
    rw [heq] at hle
    have hfrac : 3 * δ / (1 - 2 * δ) ≤ 6 * δ := by
      rw [div_le_iff₀ hdenpos]
      nlinarith
    linarith
  exact hlogle.trans (by
    have h := Real.log_le_log (by positivity) hba
    linarith)
/-- A short harmonic interval `(q, (1+δ)q]` has reciprocal sum `O δ`. Private helper. -/
private theorem s208b_sum_inv_short_interval_le_up {q δ : ℝ} (hq : 4 ≤ q)
    (hδ0 : 0 < δ) (hδ4 : δ ≤ 1 / 4) (hqδ : 1 ≤ q * δ) :
    ∑ n ∈ Finset.Ioc ⌊q⌋₊ ⌊(1 + δ) * q⌋₊, (1 : ℝ) / (n : ℝ) ≤ 10 * δ := by
  have hQpos : (0 : ℝ) < 1 + δ := by linarith
  have hq0 : (0 : ℝ) < q := by linarith
  have hq1 : 1 ≤ ⌊q⌋₊ := by
    have hq1R : (1 : ℝ) ≤ q := by linarith
    exact Nat.le_floor (n := 1) (by simpa using hq1R)
  have hfloorle : (⌊q⌋₊ : ℝ) ≤ q := Nat.floor_le hq0.le
  have hfloorQ : (⌊(1 + δ) * q⌋₊ : ℝ) ≤ (1 + δ) * q := by
    apply Nat.floor_le
    exact mul_nonneg hQpos.le hq0.le
  by_cases hle : ⌊q⌋₊ ≤ ⌊(1 + δ) * q⌋₊
  · refine (s208b_sum_Ioc_inv_le_log hq1 hle).trans ?_
    have hposq : (0 : ℝ) < (⌊q⌋₊ : ℝ) := by
      have : (1 : ℝ) ≤ (⌊q⌋₊ : ℝ) := by exact_mod_cast hq1
      linarith
    have hposb : (0 : ℝ) < (⌊(1 + δ) * q⌋₊ : ℝ) := hposq.trans_le (by exact_mod_cast hle)
    have hfloorq_lower : q * (1 - δ) ≤ (⌊q⌋₊ : ℝ) := by
      have hfloor_ge : q - 1 ≤ (⌊q⌋₊ : ℝ) := by
        have := Nat.lt_floor_add_one q
        linarith
      have hone : (1 : ℝ) ≤ q * δ := hqδ
      nlinarith
    have hratio : (⌊(1 + δ) * q⌋₊ : ℝ) / (⌊q⌋₊ : ℝ) ≤ (1 + δ) / (1 - δ) := by
      have hdenpos : 0 < 1 - δ := by linarith
      have hdenq : 0 < q * (1 - δ) := mul_pos hq0 hdenpos
      rw [div_le_div_iff₀ hposq hdenpos]
      have h1 : (1 - δ) * (⌊(1 + δ) * q⌋₊ : ℝ) ≤ (1 - δ) * ((1 + δ) * q) :=
        mul_le_mul_of_nonneg_left hfloorQ hdenpos.le
      nlinarith
    have hdiff : Real.log (⌊(1 + δ) * q⌋₊ : ℝ) - Real.log (⌊q⌋₊ : ℝ) =
        Real.log ((⌊(1 + δ) * q⌋₊ : ℝ) / (⌊q⌋₊ : ℝ)) :=
      (Real.log_div hposb.ne' hposq.ne').symm
    rw [hdiff]
    have hlog : Real.log ((⌊(1 + δ) * q⌋₊ : ℝ) / (⌊q⌋₊ : ℝ)) ≤ Real.log ((1 + δ) / (1 - δ)) :=
      Real.log_le_log (by positivity) hratio
    have hposR : 0 < (1 + δ) / (1 - δ) := div_pos hQpos (by linarith)
    have hlogR : Real.log ((1 + δ) / (1 - δ)) ≤ 3 * δ := by
      have hle1 := Real.log_le_sub_one_of_pos hposR
      have hne : 1 - δ ≠ 0 := by linarith
      have heq : (1 + δ) / (1 - δ) - 1 = 2 * δ / (1 - δ) := by
        rw [div_sub_one hne]
        congr 1
        ring
      rw [heq] at hle1
      have hfrac : 2 * δ / (1 - δ) ≤ 3 * δ := by
        rw [div_le_iff₀ (by linarith : 0 < 1 - δ)]
        nlinarith
      linarith
    linarith
  · have hempty : Finset.Ioc ⌊q⌋₊ ⌊(1 + δ) * q⌋₊ = ∅ := Finset.Ioc_eq_empty (by omega)
    rw [hempty, Finset.sum_empty]
    positivity
/-- Weight of pairs whose first coordinate is a fixed `p`. Private helper. -/
private theorem s208b_pair_fiber_fst_le (P : ℕ) (δ : ℝ) (hP : 4 ≤ P)
    (hδ0 : 0 < δ) (hδ4 : δ ≤ 1 / 4) (hPδ : 1 ≤ (P : ℝ) * δ)
    (X : Finset (ℕ × ℕ))
    (hX : ∀ x ∈ X, x.1.Prime ∧ x.2.Prime ∧ P ≤ x.2 ∧ x.2 < x.1 ∧ x.1 < 2 * P ∧
        (x.1 : ℝ) / (1 + δ) < x.2)
    (p : ℕ) :
    ∑ x ∈ X.filter (fun x => x.1 = p),
        (1 : ℝ) / (((x.1 * x.2 : ℕ) : ℝ)) ≤ 40 * δ / (p : ℝ) := by
  by_cases hp : P ≤ p ∧ p < 2 * P
  · have hp4 : 4 ≤ (p : ℝ) := by
      have : 4 ≤ p := le_trans hP hp.1
      exact_mod_cast this
    have hpδ : 1 ≤ (p : ℝ) * δ := by
      have hle : (P : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.1
      exact hPδ.trans (mul_le_mul_of_nonneg_right hle hδ0.le)
    have hp0 : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (show 0 < p by omega)
    set S := X.filter (fun x : ℕ × ℕ => x.1 = p) with hSdef
    have hmem : ∀ x ∈ S, x.1 = p ∧ x.2 ∈ Finset.Ioc ⌊(p : ℝ) / (1 + δ)⌋₊ ⌊(p : ℝ)⌋₊ := by
      intro x hx
      have hxX : x ∈ X := (Finset.mem_filter.mp hx).1
      have hxp : x.1 = p := (Finset.mem_filter.mp hx).2
      obtain ⟨-, hqP, hqlt, hqltp, -, hqlo⟩ := hX x hxX
      refine ⟨hxp, ?_⟩
      simp only [Finset.mem_Ioc]
      constructor
      · have hqR : (⌊(p : ℝ) / (1 + δ)⌋₊ : ℝ) < (x.2 : ℝ) := by
          have hqlo' : (p : ℝ) / (1 + δ) < (x.2 : ℝ) := by
            rw [← hxp]
            exact hqlo
          have hfloor : (⌊(p : ℝ) / (1 + δ)⌋₊ : ℝ) ≤ (p : ℝ) / (1 + δ) :=
            Nat.floor_le (by positivity)
          exact lt_of_le_of_lt hfloor hqlo'
        exact_mod_cast hqR
      · have hqle : x.2 ≤ p := by omega
        have hqleR : (x.2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hqle
        have hfl := Nat.le_floor (n := x.2) (a := (p : ℝ)) (by simpa using hqleR)
        simpa using hfl
    have hrew : ∑ x ∈ S, (1 : ℝ) / (((x.1 * x.2 : ℕ) : ℝ)) =
        (1 / (p : ℝ)) * ∑ x ∈ S, (1 : ℝ) / (x.2 : ℝ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x hx => ?_
      obtain ⟨hxp, -⟩ := hmem x hx
      have hxX : x ∈ X := (Finset.mem_filter.mp hx).1
      have hx2prime : x.2.Prime := (hX x hxX).2.1
      have hx20 : (x.2 : ℝ) ≠ 0 := by
        exact_mod_cast hx2prime.ne_zero
      rw [hxp]
      push_cast
      field_simp [hp0.ne', hx20]
    have hinj : Set.InjOn (fun x : ℕ × ℕ => x.2) (S : Set (ℕ × ℕ)) := by
      intro x hx y hy hxy
      obtain ⟨hxp, -⟩ := hmem x hx
      obtain ⟨hyp, -⟩ := hmem y hy
      exact Prod.ext (by rw [hxp, hyp]) hxy
    have himg : S.image (fun x : ℕ × ℕ => x.2) ⊆
        Finset.Ioc ⌊(p : ℝ) / (1 + δ)⌋₊ ⌊(p : ℝ)⌋₊ := by
      intro q hq
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hq
      exact (hmem x hx).2
    have hsumle : ∑ x ∈ S, (1 : ℝ) / (x.2 : ℝ) ≤ 10 * δ := by
      have hEq : ∑ x ∈ S, (1 : ℝ) / (x.2 : ℝ) =
          ∑ q ∈ S.image (fun x : ℕ × ℕ => x.2), (1 : ℝ) / (q : ℝ) := by
        rw [Finset.sum_image]
        intro x hx y hy hxy
        exact hinj hx hy hxy
      rw [hEq]
      exact (Finset.sum_le_sum_of_subset_of_nonneg himg
        (fun q _ _ => by positivity)).trans
        (s208b_sum_inv_short_interval_le hp4 hδ0 hδ4 hpδ)
    rw [hrew]
    have hcoef : 0 ≤ 1 / (p : ℝ) := by positivity
    calc (1 / (p : ℝ)) * ∑ x ∈ S, (1 : ℝ) / (x.2 : ℝ)
        ≤ (1 / (p : ℝ)) * (10 * δ) := mul_le_mul_of_nonneg_left hsumle hcoef
      _ ≤ 40 * δ / (p : ℝ) := by
          have hp_inv_pos : 0 < (p : ℝ)⁻¹ := inv_pos.mpr hp0
          have hEq : (1 / (p : ℝ)) * (10 * δ) = (10 * δ) * (p : ℝ)⁻¹ := by ring
          rw [hEq, div_eq_mul_inv]
          have hδnn : 0 ≤ δ := hδ0.le
          nlinarith [hp_inv_pos, hδnn]
  · have hSempty : X.filter (fun x : ℕ × ℕ => x.1 = p) = ∅ := by
      apply Finset.filter_eq_empty_iff.mpr
      intro x hx hxp
      obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hX x hx
      apply hp
      constructor <;> omega
    rw [hSempty, Finset.sum_empty]
    positivity
/-- Weight of pairs whose second coordinate is a fixed `q`. Private helper. -/
private theorem s208b_pair_fiber_snd_le (P : ℕ) (δ : ℝ) (hP : 4 ≤ P)
    (hδ0 : 0 < δ) (hδ4 : δ ≤ 1 / 4) (hPδ : 1 ≤ (P : ℝ) * δ)
    (X : Finset (ℕ × ℕ))
    (hX : ∀ x ∈ X, x.1.Prime ∧ x.2.Prime ∧ P ≤ x.2 ∧ x.2 < x.1 ∧ x.1 < 2 * P ∧
        (x.1 : ℝ) / (1 + δ) < x.2)
    (q : ℕ) :
    ∑ x ∈ X.filter (fun x => x.2 = q),
        (1 : ℝ) / (((x.1 * x.2 : ℕ) : ℝ)) ≤ 40 * δ / (q : ℝ) := by
  by_cases hq : P ≤ q ∧ q < 2 * P
  · have hq4 : 4 ≤ (q : ℝ) := by
      have : 4 ≤ q := le_trans hP hq.1
      exact_mod_cast this
    have hqδ : 1 ≤ (q : ℝ) * δ := by
      have hle : (P : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq.1
      exact hPδ.trans (mul_le_mul_of_nonneg_right hle hδ0.le)
    have hq0 : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (show 0 < q by omega)
    have hQpos : (0 : ℝ) < 1 + δ := by linarith
    set S := X.filter (fun x : ℕ × ℕ => x.2 = q) with hSdef
    have hmem : ∀ x ∈ S, x.2 = q ∧ x.1 ∈ Finset.Ioc q ⌊(1 + δ) * (q : ℝ)⌋₊ := by
      intro x hx
      have hxX : x ∈ X := (Finset.mem_filter.mp hx).1
      have hxq : x.2 = q := (Finset.mem_filter.mp hx).2
      obtain ⟨-, -, -, hqltp, -, hqlo⟩ := hX x hxX
      refine ⟨hxq, ?_⟩
      simp only [Finset.mem_Ioc]
      constructor
      · omega
      · have hlo : (x.1 : ℝ) < (1 + δ) * (q : ℝ) := by
          have h1 : (x.1 : ℝ) < (1 + δ) * (x.2 : ℝ) := by
            rw [div_lt_iff₀ hQpos] at hqlo
            linarith
          rwa [hxq] at h1
        exact Nat.le_floor (n := x.1) (by simpa using hlo.le)
    have hrew : ∑ x ∈ S, (1 : ℝ) / (((x.1 * x.2 : ℕ) : ℝ)) =
        (1 / (q : ℝ)) * ∑ x ∈ S, (1 : ℝ) / (x.1 : ℝ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x hx => ?_
      obtain ⟨hxq, -⟩ := hmem x hx
      have hxX : x ∈ X := (Finset.mem_filter.mp hx).1
      have hx1prime : x.1.Prime := (hX x hxX).1
      have hx10 : (x.1 : ℝ) ≠ 0 := by
        exact_mod_cast hx1prime.ne_zero
      rw [hxq]
      push_cast
      field_simp [hq0.ne', hx10]
    have hinj : Set.InjOn (fun x : ℕ × ℕ => x.1) (S : Set (ℕ × ℕ)) := by
      intro x hx y hy hxy
      obtain ⟨hxq, -⟩ := hmem x hx
      obtain ⟨hyq, -⟩ := hmem y hy
      exact Prod.ext hxy (by rw [hxq, hyq])
    have himg : S.image (fun x : ℕ × ℕ => x.1) ⊆
        Finset.Ioc q ⌊(1 + δ) * (q : ℝ)⌋₊ := by
      intro p hp
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hp
      exact (hmem x hx).2
    have hsumle : ∑ x ∈ S, (1 : ℝ) / (x.1 : ℝ) ≤ 10 * δ := by
      have hEq : ∑ x ∈ S, (1 : ℝ) / (x.1 : ℝ) =
          ∑ p ∈ S.image (fun x : ℕ × ℕ => x.1), (1 : ℝ) / (p : ℝ) := by
        rw [Finset.sum_image]
        intro x hx y hy hxy
        exact hinj hx hy hxy
      rw [hEq]
      exact (Finset.sum_le_sum_of_subset_of_nonneg himg
        (fun p _ _ => by positivity)).trans
        (by simpa using s208b_sum_inv_short_interval_le_up (q := (q : ℝ)) hq4 hδ0 hδ4 hqδ)
    rw [hrew]
    have hcoef : 0 ≤ 1 / (q : ℝ) := by positivity
    calc (1 / (q : ℝ)) * ∑ x ∈ S, (1 : ℝ) / (x.1 : ℝ)
        ≤ (1 / (q : ℝ)) * (10 * δ) := mul_le_mul_of_nonneg_left hsumle hcoef
      _ ≤ 40 * δ / (q : ℝ) := by
          have hq_inv_pos : 0 < (q : ℝ)⁻¹ := inv_pos.mpr hq0
          have hEq : (1 / (q : ℝ)) * (10 * δ) = (10 * δ) * (q : ℝ)⁻¹ := by ring
          rw [hEq, div_eq_mul_inv]
          have hδnn : 0 ≤ δ := hδ0.le
          nlinarith [hq_inv_pos, hδnn]
  · have hSempty : X.filter (fun x : ℕ × ℕ => x.2 = q) = ∅ := by
      apply Finset.filter_eq_empty_iff.mpr
      intro x hx hxq
      obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hX x hx
      apply hq
      constructor <;> omega
    rw [hSempty, Finset.sum_empty]
    positivity
private theorem coprime_of_prime_ne {a b : ℕ} (ha : a.Prime) (hb : b.Prime) (hne : a ≠ b) :
    Nat.Coprime a b := by
  rw [ha.coprime_iff_not_dvd]
  intro hd
  exact hne ((Nat.prime_dvd_prime_iff_eq ha hb).mp hd)
private theorem s208b_pair_pointwise_le (x y : ℕ × ℕ)
    (hx1 : x.1.Prime) (hx2 : x.2.Prime) (hxlt : x.2 < x.1)
    (hy1 : y.1.Prime) (hy2 : y.2.Prime) (hylt : y.2 < y.1) :
    (1 : ℝ) / ((Nat.lcm (x.1 * x.2) (y.1 * y.2) : ℕ) : ℝ) ≤
      1 / (((x.1 * x.2 : ℕ) : ℝ) * ((y.1 * y.2 : ℕ) : ℝ)) +
      (if x.1 = y.1 then (x.1 : ℝ) / (((x.1 * x.2 : ℕ) : ℝ) * ((y.1 * y.2 : ℕ) : ℝ)) else 0) +
      (if x.1 = y.2 then (x.1 : ℝ) / (((x.1 * x.2 : ℕ) : ℝ) * ((y.1 * y.2 : ℕ) : ℝ)) else 0) +
      (if x.2 = y.1 then (x.2 : ℝ) / (((x.1 * x.2 : ℕ) : ℝ) * ((y.1 * y.2 : ℕ) : ℝ)) else 0) +
      (if x.2 = y.2 then (x.2 : ℝ) / (((x.1 * x.2 : ℕ) : ℝ) * ((y.1 * y.2 : ℕ) : ℝ)) else 0) +
      (if x = y then 1 / (((x.1 * x.2 : ℕ) : ℝ)) else 0) := by
  rcases x with ⟨p, q⟩
  rcases y with ⟨p', q'⟩
  simp only at hx1 hx2 hxlt hy1 hy2 hylt ⊢
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hx1.pos
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hx2.pos
  have hp'0 : (0 : ℝ) < p' := by exact_mod_cast hy1.pos
  have hq'0 : (0 : ℝ) < q' := by exact_mod_cast hy2.pos
  by_cases hxy : p = p' ∧ q = q'
  · obtain ⟨rfl, rfl⟩ := hxy
    have hpq : p ≠ q := by omega
    simp [Nat.lcm_self, hpq, hpq.symm]
    push_cast
    positivity
  · have hpq : p ≠ q := by omega
    have hp'q' : p' ≠ q' := by omega
    by_cases hpp : p = p'
    · subst p'
      have hqq : q ≠ q' := by intro h; exact hxy ⟨rfl, h⟩
      have hcop : Nat.Coprime q q' := coprime_of_prime_ne hx2 hy2 hqq
      have hlcm : Nat.lcm (p * q) (p * q') = p * q * q' := by
        rw [Nat.lcm_mul_left p q q', hcop.lcm_eq_mul]; ring
      rw [hlcm]
      have hq'ltp : q' < p := by omega
      simp [hq'ltp.ne', hpq.symm, hqq]
      push_cast
      field_simp [hp0.ne', hq0.ne', hq'0.ne']
      ring_nf
      linarith
    · by_cases hqq : q = q'
      · subst q'
        have hcop : Nat.Coprime p p' := coprime_of_prime_ne hx1 hy1 hpp
        have hlcm : Nat.lcm (p * q) (p' * q) = p * p' * q := by
          rw [mul_comm p q, mul_comm p' q, Nat.lcm_mul_left q p p', hcop.lcm_eq_mul]; ring
        rw [hlcm]
        have hqltp' : q < p' := by omega
        simp [hpp, hpq, hqltp'.ne]
        push_cast
        field_simp [hp0.ne', hp'0.ne', hq0.ne']
        ring_nf
        linarith
      · by_cases hpq' : p = q'
        · subst q'
          have hpp'lt : p < p' := by omega
          have hcop : Nat.Coprime q p' := coprime_of_prime_ne hx2 hy1 (by omega)
          have hlcm : Nat.lcm (p * q) (p' * p) = p * q * p' := by
            rw [mul_comm p' p, Nat.lcm_mul_left p q p', hcop.lcm_eq_mul]; ring
          rw [hlcm]
          have hqp' : q ≠ p' := by omega
          simp [hpp, hpq, hpq.symm, hqp', hqq]
          push_cast
          field_simp [hp0.ne', hq0.ne', hp'0.ne']
          ring_nf
          linarith
        · by_cases hqp' : q = p'
          · subst p'
            have hq'ltq : q' < q := by omega
            have hcop : Nat.Coprime p q' := coprime_of_prime_ne hx1 hy2 (by omega)
            have hlcm : Nat.lcm (p * q) (q * q') = p * q * q' := by
              rw [mul_comm p q, Nat.lcm_mul_left q p q', hcop.lcm_eq_mul]; ring
            rw [hlcm]
            simp [hpp, hpq, hpq.symm, hpq', hqq, hq'ltq.ne']
            push_cast
            field_simp [hp0.ne', hq0.ne', hq'0.ne']
            ring_nf
            linarith
          · have hcop : Nat.Coprime (p * q) (p' * q') := by
              refine Nat.Coprime.mul_right ?_ ?_
              · refine Nat.Coprime.mul_left ?_ ?_
                · exact coprime_of_prime_ne hx1 hy1 hpp
                · exact coprime_of_prime_ne hx2 hy1 hqp'
              · refine Nat.Coprime.mul_left ?_ ?_
                · exact coprime_of_prime_ne hx1 hy2 hpq'
                · exact coprime_of_prime_ne hx2 hy2 hqq
            have hlcm : Nat.lcm (p * q) (p' * q') = p * q * (p' * q') := hcop.lcm_eq_mul
            rw [hlcm]
            simp [hpp, hqq, hpq', hqp', hpq, hp'q']
/-- Total weight of the pair family `X`: `Σ 1/(p q)` is `O(δ log P)`. Private helper. -/
private theorem s208b_pair_weight_le (P : ℕ) (δ : ℝ) (hP : 4 ≤ P)
    (hδ0 : 0 < δ) (hδ4 : δ ≤ 1 / 4) (hPδ : 1 ≤ (P : ℝ) * δ)
    (X : Finset (ℕ × ℕ))
    (hX : ∀ x ∈ X, x.1.Prime ∧ x.2.Prime ∧ P ≤ x.2 ∧ x.2 < x.1 ∧ x.1 < 2 * P ∧
        (x.1 : ℝ) / (1 + δ) < x.2) :
    ∑ x ∈ X, (1 : ℝ) / (((x.1 * x.2 : ℕ) : ℝ)) ≤
      40 * δ * (1 + Real.log (2 * P)) := by
  have hmaps : ∀ x ∈ X, x.1 ∈ Finset.range (2 * P) := by
    intro x hx
    simp only [Finset.mem_range]
    exact (hX x hx).2.2.2.2.1
  rw [← Finset.sum_fiberwise_of_maps_to (s := X) (t := Finset.range (2 * P))
    (g := fun x : ℕ × ℕ => x.1) hmaps (fun x => (1 : ℝ) / (((x.1 * x.2 : ℕ) : ℝ)))]
  calc ∑ p ∈ Finset.range (2 * P),
          ∑ x ∈ X.filter (fun x : ℕ × ℕ => x.1 = p),
            (1 : ℝ) / (((x.1 * x.2 : ℕ) : ℝ))
      ≤ ∑ p ∈ Finset.range (2 * P), 40 * δ / (p : ℝ) := by
        refine Finset.sum_le_sum fun p _ => ?_
        exact s208b_pair_fiber_fst_le P δ hP hδ0 hδ4 hPδ X hX p
    _ = 40 * δ * ∑ p ∈ Finset.range (2 * P), (1 : ℝ) / (p : ℝ) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [div_eq_mul_inv, one_div]
    _ ≤ 40 * δ * (1 + Real.log (2 * P)) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        have hrange : Finset.range (2 * P) = insert 0 (Finset.Icc 1 (2 * P - 1)) := by
          ext p
          simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
          omega
        have hsum : ∑ p ∈ Finset.range (2 * P), (1 : ℝ) / (p : ℝ) =
            ∑ p ∈ Finset.Icc 1 (2 * P - 1), (1 : ℝ) / (p : ℝ) := by
          rw [hrange, Finset.sum_insert (by simp)]
          simp
        rw [hsum]
        have hsub : Finset.Icc 1 (2 * P - 1) ⊆ Finset.Icc 1 (2 * P) := by
          intro p hp
          simp only [Finset.mem_Icc] at hp ⊢
          omega
        refine (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun p _ _ => by positivity)).trans ?_
        have h := harmonic_le_one_add_log (2 * P)
        rw [harmonic_eq_sum_Icc] at h
        simpa [one_div] using h
/-- Reciprocal lcm sum over the pair family `X` is `O(δ log² P)`. Private helper. -/
private theorem s208b_pair_sum_bound (P : ℕ) (δ : ℝ) (hP : 4 ≤ P)
    (hδ0 : 0 < δ) (hδ4 : δ ≤ 1 / 4) (hPδ : 1 ≤ (P : ℝ) * δ)
    (X : Finset (ℕ × ℕ))
    (hX : ∀ x ∈ X, x.1.Prime ∧ x.2.Prime ∧ P ≤ x.2 ∧ x.2 < x.1 ∧ x.1 < 2 * P ∧
        (x.1 : ℝ) / (1 + δ) < x.2) :
    ∑ x ∈ X, ∑ y ∈ X,
        (1 : ℝ) / ((Nat.lcm (x.1 * x.2) (y.1 * y.2) : ℕ) : ℝ) ≤
      10000 * δ * (1 + Real.log (2 * P)) ^ 2 := by
  let A : ℕ × ℕ → ℝ := fun x => ((x.1 * x.2 : ℕ) : ℝ)
  let W : ℝ := ∑ x ∈ X, (1 : ℝ) / A x
  have hApos : ∀ x ∈ X, 0 < A x := by
    intro x hx
    obtain ⟨h1, h2, -, -, -, -⟩ := hX x hx
    dsimp [A]
    exact_mod_cast Nat.mul_pos h1.pos h2.pos
  have hW0 : 0 ≤ W := by
    dsimp [W]
    exact Finset.sum_nonneg fun x hx => (div_pos one_pos (hApos x hx)).le
  have hWbound : W ≤ 40 * δ * (1 + Real.log (2 * P)) := by
    dsimp [W, A]
    exact s208b_pair_weight_le P δ hP hδ0 hδ4 hPδ X hX
  have hH0 : 0 ≤ 1 + Real.log (2 * P) := by
    have hP2 : (1 : ℝ) ≤ 2 * P := by
      have : 8 ≤ 2 * P := by omega
      exact_mod_cast (show 1 ≤ 2 * P by omega)
    have := Real.log_nonneg hP2
    linarith
  have hH1 : 1 ≤ 1 + Real.log (2 * P) := by
    have hP2 : (1 : ℝ) ≤ 2 * P := by
      exact_mod_cast (show 1 ≤ 2 * P by omega)
    have := Real.log_nonneg hP2
    linarith
  -- pointwise bound summed over `X × X`
  have hptsum :
      ∑ x ∈ X, ∑ y ∈ X,
          (1 : ℝ) / ((Nat.lcm (x.1 * x.2) (y.1 * y.2) : ℕ) : ℝ) ≤
        ∑ x ∈ X, ∑ y ∈ X,
          ((1 : ℝ) / (A x * A y) +
          (if x.1 = y.1 then (x.1 : ℝ) / (A x * A y) else 0) +
          (if x.1 = y.2 then (x.1 : ℝ) / (A x * A y) else 0) +
          (if x.2 = y.1 then (x.2 : ℝ) / (A x * A y) else 0) +
          (if x.2 = y.2 then (x.2 : ℝ) / (A x * A y) else 0) +
          (if x = y then (1 : ℝ) / A x else 0)) := by
    apply Finset.sum_le_sum
    intro x hx
    apply Finset.sum_le_sum
    intro y hy
    have hxdata := hX x hx
    have hydata := hX y hy
    have h := s208b_pair_pointwise_le x y hxdata.1 hxdata.2.1 hxdata.2.2.2.1
      hydata.1 hydata.2.1 hydata.2.2.2.1
    dsimp [A]
    simpa only [div_eq_mul_inv, mul_inv_rev] using h
  have hptsum' :
      ∑ x ∈ X, ∑ y ∈ X,
          ((1 : ℝ) / (A x * A y) +
          (if x.1 = y.1 then (x.1 : ℝ) / (A x * A y) else 0) +
          (if x.1 = y.2 then (x.1 : ℝ) / (A x * A y) else 0) +
          (if x.2 = y.1 then (x.2 : ℝ) / (A x * A y) else 0) +
          (if x.2 = y.2 then (x.2 : ℝ) / (A x * A y) else 0) +
          (if x = y then (1 : ℝ) / A x else 0)) =
        (∑ x ∈ X, ∑ y ∈ X, (1 : ℝ) / (A x * A y)) +
        (∑ x ∈ X, ∑ y ∈ X, (if x.1 = y.1 then (x.1 : ℝ) / (A x * A y) else 0)) +
        (∑ x ∈ X, ∑ y ∈ X, (if x.1 = y.2 then (x.1 : ℝ) / (A x * A y) else 0)) +
        (∑ x ∈ X, ∑ y ∈ X, (if x.2 = y.1 then (x.2 : ℝ) / (A x * A y) else 0)) +
        (∑ x ∈ X, ∑ y ∈ X, (if x.2 = y.2 then (x.2 : ℝ) / (A x * A y) else 0)) +
        (∑ x ∈ X, ∑ y ∈ X, (if x = y then (1 : ℝ) / A x else 0)) := by
    simp only [Finset.sum_add_distrib]
  -- bounds for the six pieces
  have hT0 : ∑ x ∈ X, ∑ y ∈ X, (1 : ℝ) / (A x * A y) = W ^ 2 := by
    rw [sq, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun x hx => Finset.sum_congr rfl fun y hy => ?_
    have hx0 := (hApos x hx).ne'
    have hy0 := (hApos y hy).ne'
    field_simp [hx0, hy0]
  have hT5 : ∑ x ∈ X, ∑ y ∈ X, (if x = y then (1 : ℝ) / A x else 0) = W := by
    dsimp [W]
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [Finset.sum_ite_eq X x (fun _ => (1 : ℝ) / A x)]
    simp [hx]
  have hInnerFst : ∀ x ∈ X,
      ∑ y ∈ X, (if x.1 = y.1 then (x.1 : ℝ) / (A x * A y) else 0) ≤
        40 * δ / A x := by
    intro x hx
    obtain ⟨hx1, hx2, -, -, -, -⟩ := hX x hx
    have hAxpos := hApos x hx
    have hx1pos : (0 : ℝ) < (x.1 : ℝ) := by exact_mod_cast hx1.pos
    have hfilt : X.filter (fun y : ℕ × ℕ => x.1 = y.1) =
        X.filter (fun y : ℕ × ℕ => y.1 = x.1) := by
      ext y; simp only [Finset.mem_filter]; constructor <;> rintro ⟨hy, he⟩ <;> exact ⟨hy, he.symm⟩
    have hsum : ∑ y ∈ X, (if x.1 = y.1 then (x.1 : ℝ) / (A x * A y) else 0) =
        ∑ y ∈ X.filter (fun y : ℕ × ℕ => x.1 = y.1), ((x.1 : ℝ) / A x) * (1 / A y) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun y hy => ?_
      by_cases h : x.1 = y.1
      · rw [if_pos h, if_pos h]
        field_simp [hAxpos.ne']
      · rw [if_neg h, if_neg h]
    rw [hsum]
    rw [hfilt, ← Finset.mul_sum]
    have hfib := s208b_pair_fiber_fst_le P δ hP hδ0 hδ4 hPδ X hX x.1
    have hfib0 : 0 ≤ ∑ y ∈ X.filter (fun y : ℕ × ℕ => y.1 = x.1), (1 / A y) := by
      apply Finset.sum_nonneg
      intro y hy
      have hyX := (Finset.mem_filter.mp hy).1
      exact (div_pos one_pos (hApos y hyX)).le
    have hmul : ((x.1 : ℝ) / A x) * (∑ y ∈ X.filter (fun y : ℕ × ℕ => y.1 = x.1), (1 / A y))
        ≤ ((x.1 : ℝ) / A x) * (40 * δ / (x.1 : ℝ)) := by
      apply mul_le_mul_of_nonneg_left _ ?_
      · simpa [A] using hfib
      · exact div_nonneg hx1pos.le hAxpos.le
    refine hmul.trans ?_
    field_simp [hx1pos.ne', hAxpos.ne']
    norm_num
  have hT1 : ∑ x ∈ X, ∑ y ∈ X, (if x.1 = y.1 then (x.1 : ℝ) / (A x * A y) else 0)
      ≤ 40 * δ * W := by
    calc _ ≤ ∑ x ∈ X, 40 * δ / A x := Finset.sum_le_sum hInnerFst
      _ = 40 * δ * ∑ x ∈ X, (1 : ℝ) / A x := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun x hx => ?_
        rw [div_eq_mul_inv, one_div]
  have hInnerCross1 : ∀ x ∈ X,
      ∑ y ∈ X, (if x.1 = y.2 then (x.1 : ℝ) / (A x * A y) else 0) ≤
        40 * δ / A x := by
    intro x hx
    obtain ⟨hx1, hx2, -, -, -, -⟩ := hX x hx
    have hAxpos := hApos x hx
    have hx1pos : (0 : ℝ) < (x.1 : ℝ) := by exact_mod_cast hx1.pos
    have hsum : ∑ y ∈ X, (if x.1 = y.2 then (x.1 : ℝ) / (A x * A y) else 0) =
        ∑ y ∈ X.filter (fun y : ℕ × ℕ => x.1 = y.2), ((x.1 : ℝ) / A x) * (1 / A y) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun y hy => ?_
      by_cases h : x.1 = y.2
      · rw [if_pos h, if_pos h]; field_simp [hAxpos.ne']
      · rw [if_neg h, if_neg h]
    rw [hsum, ← Finset.mul_sum]
    have hfib := s208b_pair_fiber_snd_le P δ hP hδ0 hδ4 hPδ X hX x.1
    have hfib0 : 0 ≤ ∑ y ∈ X.filter (fun y : ℕ × ℕ => x.1 = y.2), (1 / A y) := by
      apply Finset.sum_nonneg
      intro y hy
      exact (div_pos one_pos (hApos y (Finset.mem_filter.mp hy).1)).le
    have hfilt : X.filter (fun y : ℕ × ℕ => x.1 = y.2) =
        X.filter (fun y : ℕ × ℕ => y.2 = x.1) := by
      ext y; simp only [Finset.mem_filter]; constructor <;> rintro ⟨hy, he⟩ <;> exact ⟨hy, he.symm⟩
    have hmul : ((x.1 : ℝ) / A x) * (∑ y ∈ X.filter (fun y : ℕ × ℕ => x.1 = y.2), (1 / A y))
        ≤ ((x.1 : ℝ) / A x) * (40 * δ / (x.1 : ℝ)) := by
      apply mul_le_mul_of_nonneg_left _ (div_nonneg hx1pos.le hAxpos.le)
      rw [hfilt]
      simpa [A] using hfib
    refine hmul.trans ?_
    field_simp [hx1pos.ne', hAxpos.ne']
    norm_num
  have hT2 : ∑ x ∈ X, ∑ y ∈ X, (if x.1 = y.2 then (x.1 : ℝ) / (A x * A y) else 0)
      ≤ 40 * δ * W := by
    calc _ ≤ ∑ x ∈ X, 40 * δ / A x := Finset.sum_le_sum hInnerCross1
      _ = 40 * δ * ∑ x ∈ X, (1 : ℝ) / A x := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun x hx => ?_
        rw [div_eq_mul_inv, one_div]
  have hInnerCross2 : ∀ x ∈ X,
      ∑ y ∈ X, (if x.2 = y.1 then (x.2 : ℝ) / (A x * A y) else 0) ≤
        40 * δ / A x := by
    intro x hx
    obtain ⟨hx1, hx2, -, -, -, -⟩ := hX x hx
    have hAxpos := hApos x hx
    have hx2pos : (0 : ℝ) < (x.2 : ℝ) := by exact_mod_cast hx2.pos
    have hsum : ∑ y ∈ X, (if x.2 = y.1 then (x.2 : ℝ) / (A x * A y) else 0) =
        ∑ y ∈ X.filter (fun y : ℕ × ℕ => x.2 = y.1), ((x.2 : ℝ) / A x) * (1 / A y) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun y hy => ?_
      by_cases h : x.2 = y.1
      · rw [if_pos h, if_pos h]; field_simp [hAxpos.ne']
      · rw [if_neg h, if_neg h]
    rw [hsum, ← Finset.mul_sum]
    have hfib := s208b_pair_fiber_fst_le P δ hP hδ0 hδ4 hPδ X hX x.2
    have hfib0 : 0 ≤ ∑ y ∈ X.filter (fun y : ℕ × ℕ => x.2 = y.1), (1 / A y) := by
      apply Finset.sum_nonneg
      intro y hy
      exact (div_pos one_pos (hApos y (Finset.mem_filter.mp hy).1)).le
    have hfilt : X.filter (fun y : ℕ × ℕ => x.2 = y.1) =
        X.filter (fun y : ℕ × ℕ => y.1 = x.2) := by
      ext y; simp only [Finset.mem_filter]; constructor <;> rintro ⟨hy, he⟩ <;> exact ⟨hy, he.symm⟩
    have hmul : ((x.2 : ℝ) / A x) * (∑ y ∈ X.filter (fun y : ℕ × ℕ => x.2 = y.1), (1 / A y))
        ≤ ((x.2 : ℝ) / A x) * (40 * δ / (x.2 : ℝ)) := by
      apply mul_le_mul_of_nonneg_left _ (div_nonneg hx2pos.le hAxpos.le)
      rw [hfilt]
      simpa [A] using hfib
    refine hmul.trans ?_
    field_simp [hx2pos.ne', hAxpos.ne']
    norm_num
  have hT3 : ∑ x ∈ X, ∑ y ∈ X, (if x.2 = y.1 then (x.2 : ℝ) / (A x * A y) else 0)
      ≤ 40 * δ * W := by
    calc _ ≤ ∑ x ∈ X, 40 * δ / A x := Finset.sum_le_sum hInnerCross2
      _ = 40 * δ * ∑ x ∈ X, (1 : ℝ) / A x := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun x hx => ?_
        rw [div_eq_mul_inv, one_div]
  have hInnerCross3 : ∀ x ∈ X,
      ∑ y ∈ X, (if x.2 = y.2 then (x.2 : ℝ) / (A x * A y) else 0) ≤
        40 * δ / A x := by
    intro x hx
    obtain ⟨hx1, hx2, -, -, -, -⟩ := hX x hx
    have hAxpos := hApos x hx
    have hx2pos : (0 : ℝ) < (x.2 : ℝ) := by exact_mod_cast hx2.pos
    have hsum : ∑ y ∈ X, (if x.2 = y.2 then (x.2 : ℝ) / (A x * A y) else 0) =
        ∑ y ∈ X.filter (fun y : ℕ × ℕ => x.2 = y.2), ((x.2 : ℝ) / A x) * (1 / A y) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun y hy => ?_
      by_cases h : x.2 = y.2
      · rw [if_pos h, if_pos h]; field_simp [hAxpos.ne']
      · rw [if_neg h, if_neg h]
    rw [hsum, ← Finset.mul_sum]
    have hfib := s208b_pair_fiber_snd_le P δ hP hδ0 hδ4 hPδ X hX x.2
    have hfib0 : 0 ≤ ∑ y ∈ X.filter (fun y : ℕ × ℕ => x.2 = y.2), (1 / A y) := by
      apply Finset.sum_nonneg
      intro y hy
      exact (div_pos one_pos (hApos y (Finset.mem_filter.mp hy).1)).le
    have hfilt : X.filter (fun y : ℕ × ℕ => x.2 = y.2) =
        X.filter (fun y : ℕ × ℕ => y.2 = x.2) := by
      ext y; simp only [Finset.mem_filter]; constructor <;> rintro ⟨hy, he⟩ <;> exact ⟨hy, he.symm⟩
    have hmul : ((x.2 : ℝ) / A x) * (∑ y ∈ X.filter (fun y : ℕ × ℕ => x.2 = y.2), (1 / A y))
        ≤ ((x.2 : ℝ) / A x) * (40 * δ / (x.2 : ℝ)) := by
      apply mul_le_mul_of_nonneg_left _ (div_nonneg hx2pos.le hAxpos.le)
      rw [hfilt]
      simpa [A] using hfib
    refine hmul.trans ?_
    field_simp [hx2pos.ne', hAxpos.ne']
    norm_num
  have hT4 : ∑ x ∈ X, ∑ y ∈ X, (if x.2 = y.2 then (x.2 : ℝ) / (A x * A y) else 0)
      ≤ 40 * δ * W := by
    calc _ ≤ ∑ x ∈ X, 40 * δ / A x := Finset.sum_le_sum hInnerCross3
      _ = 40 * δ * ∑ x ∈ X, (1 : ℝ) / A x := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun x hx => ?_
        rw [div_eq_mul_inv, one_div]
  have hmain : ∑ x ∈ X, ∑ y ∈ X,
        (1 : ℝ) / ((Nat.lcm (x.1 * x.2) (y.1 * y.2) : ℕ) : ℝ) ≤
      W ^ 2 + 4 * (40 * δ * W) + W := by
    rw [hptsum'] at hptsum
    rw [hT0, hT5] at hptsum
    linarith [hptsum, hT1, hT2, hT3, hT4]
  have hδnn : 0 ≤ δ := hδ0.le
  set H : ℝ := 1 + Real.log (2 * P) with hHdef
  have hWboundH : W ≤ 40 * δ * H := hWbound
  have hW2 : W ^ 2 ≤ 1600 * δ ^ 2 * H ^ 2 := by
    calc W ^ 2 ≤ (40 * δ * H) ^ 2 := by nlinarith [hWboundH, hW0]
      _ = 1600 * δ ^ 2 * H ^ 2 := by ring
  have hδ2 : δ ^ 2 ≤ δ / 4 := by nlinarith [hδ0, hδ4]
  have hH2 : 1 ≤ H ^ 2 := by nlinarith [hH1]
  have hB1 : 1600 * δ ^ 2 * H ^ 2 ≤ 400 * δ * H ^ 2 := by
    have hHsq0 : 0 ≤ H ^ 2 := sq_nonneg H
    nlinarith [hδ2, hδ0, hHsq0]
  have hB2 : 160 * δ * W ≤ 1600 * δ * H := by nlinarith [hWboundH, hδ0]
  have hB2' : 1600 * δ * H ≤ 1600 * δ * H ^ 2 := by
    nlinarith [hH2, hδ0]
  have hB3 : W ≤ 40 * δ * H ^ 2 := by
    nlinarith [hWboundH, hH2, hδ0]
  have hfinal : W ^ 2 + 160 * δ * W + W ≤ 10000 * δ * H ^ 2 := by
    linarith [hW2, hB1, hB2, hB2', hB3]
  linarith [hmain, hfinal]
/-- Submultiplicativity of the divisor count. Private helper. -/
private theorem s208b_card_divisors_mul_le (a b : ℕ) :
    (a * b).divisors.card ≤ a.divisors.card * b.divisors.card := by
  rw [Nat.divisors_mul]
  exact Finset.card_mul_le
/-- Reindex a divisor sum as a sum over pairs with product `k`. Private helper. -/
private theorem s208b_sum_divisors_eq_filter (N k : ℕ) (hk : k ∈ Finset.Ioc 0 N)
    (H : ℕ → ℕ → ℝ) :
    ∑ n ∈ k.divisors, H n (k / n) =
      ∑ p ∈ ((Finset.Ioc 0 N) ×ˢ (Finset.Ioc 0 N)).filter
        (fun p : ℕ × ℕ => p.1 * p.2 = k), H p.1 p.2 := by
  have hkpos : 0 < k := (Finset.mem_Ioc.mp hk).1
  have hk0 : k ≠ 0 := hkpos.ne'
  refine Finset.sum_bij (fun n _ => (n, k / n)) ?hmem ?hinj ?hsurj ?hval
  · intro n hn
    have hndvd : n ∣ k := Nat.dvd_of_mem_divisors hn
    have hnpos : 0 < n := Nat.pos_of_dvd_of_pos hndvd hkpos
    have hkdiv : 0 < k / n := Nat.div_pos (Nat.le_of_dvd hkpos hndvd) hnpos
    have hkN : k ≤ N := (Finset.mem_Ioc.mp hk).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨?_, ?_⟩, ?_⟩
    · exact Finset.mem_Ioc.mpr ⟨hnpos, le_trans (Nat.le_of_dvd hkpos hndvd) hkN⟩
    · exact Finset.mem_Ioc.mpr ⟨hkdiv, le_trans (Nat.div_le_self k n) hkN⟩
    · exact Nat.mul_div_cancel' hndvd
  · intro a _ b _ hab
    exact congrArg Prod.fst hab
  · intro p hp
    obtain ⟨hpP, hprod⟩ := Finset.mem_filter.mp hp
    obtain ⟨hp1P, hp2P⟩ := Finset.mem_product.mp hpP
    have hp1pos : 0 < p.1 := (Finset.mem_Ioc.mp hp1P).1
    refine ⟨p.1, ?_, ?_⟩
    · exact Nat.mem_divisors.mpr ⟨⟨p.2, by rw [← hprod]⟩, hk0⟩
    · apply Prod.ext
      · rfl
      · show k / p.1 = p.2
        rw [← hprod]
        exact Nat.mul_div_cancel_left p.2 hp1pos
  · intro n _
    rfl
/-- Cauchy-Schwarz convolution energy bound for nonnegative real sequences. Private helper. -/
private theorem s208b_conv_energy_le (N : ℕ) (b g : ℕ → ℝ)
    (hb : ∀ n, 0 ≤ b n) (hg : ∀ n, 0 ≤ g n) :
    ∑ k ∈ Finset.Ioc 0 N,
      (∑ n ∈ k.divisors, b n * g (k / n)) ^ 2 / (k : ℝ) ≤
    (∑ n ∈ Finset.Ioc 0 N, ((n.divisors.card : ℕ) : ℝ) * b n ^ 2 / (n : ℝ)) *
    (∑ m ∈ Finset.Ioc 0 N, ((m.divisors.card : ℕ) : ℝ) * g m ^ 2 / (m : ℝ)) := by
  classical
  let A : ℕ → ℝ := fun n => ((n.divisors.card : ℕ) : ℝ) * b n ^ 2 / (n : ℝ)
  let B : ℕ → ℝ := fun m => ((m.divisors.card : ℕ) : ℝ) * g m ^ 2 / (m : ℝ)
  have hA0 : ∀ n, 0 ≤ A n := fun n => by
    dsimp [A]
    exact div_nonneg (mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)) (Nat.cast_nonneg n)
  have hB0 : ∀ m, 0 ≤ B m := fun m => by
    dsimp [B]
    exact div_nonneg (mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)) (Nat.cast_nonneg m)
  have hstep1 : ∀ k ∈ Finset.Ioc 0 N,
      (∑ n ∈ k.divisors, b n * g (k / n)) ^ 2 / (k : ℝ) ≤
        ∑ n ∈ k.divisors, A n * B (k / n) := by
    intro k hk
    have hkposNat : 0 < k := (Finset.mem_Ioc.mp hk).1
    have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hkposNat
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq k.divisors
      (fun _ : ℕ => (1 : ℝ)) (fun n : ℕ => b n * g (k / n))
    have hcs' : (∑ n ∈ k.divisors, b n * g (k / n)) ^ 2 ≤
        (k.divisors.card : ℝ) * ∑ n ∈ k.divisors, (b n * g (k / n)) ^ 2 := by
      simpa using hcs
    refine (div_le_div_of_nonneg_right hcs' hkpos.le).trans ?_
    have hrewrite : (k.divisors.card : ℝ) *
          (∑ n ∈ k.divisors, (b n * g (k / n)) ^ 2) / (k : ℝ) =
        ∑ n ∈ k.divisors,
          (k.divisors.card : ℝ) * (b n * g (k / n)) ^ 2 / (k : ℝ) := by
      rw [Finset.mul_sum, Finset.sum_div]
    rw [hrewrite]
    refine Finset.sum_le_sum fun n hn => ?_
    have hndvd : n ∣ k := Nat.dvd_of_mem_divisors hn
    have hnposNat : 0 < n := Nat.pos_of_dvd_of_pos hndvd hkposNat
    have hknposNat : 0 < k / n := Nat.div_pos (Nat.le_of_dvd hkposNat hndvd) hnposNat
    have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hnposNat
    have hknpos : (0 : ℝ) < ((k / n : ℕ) : ℝ) := by exact_mod_cast hknposNat
    have hkEq : (k : ℝ) = (n : ℝ) * ((k / n : ℕ) : ℝ) := by
      have h := Nat.mul_div_cancel' hndvd
      exact_mod_cast h.symm
    have hcard : (k.divisors.card : ℝ) ≤
        (n.divisors.card : ℝ) * (((k / n).divisors.card : ℝ)) := by
      have hnat := s208b_card_divisors_mul_le n (k / n)
      have hkeqNat : n * (k / n) = k := Nat.mul_div_cancel' hndvd
      rw [hkeqNat] at hnat
      exact_mod_cast hnat
    have hcoeff0 : 0 ≤ (b n * g (k / n)) ^ 2 := sq_nonneg _
    calc (k.divisors.card : ℝ) * (b n * g (k / n)) ^ 2 / (k : ℝ)
        ≤ (((n.divisors.card : ℝ) * ((k / n).divisors.card : ℝ)) *
            (b n * g (k / n)) ^ 2) / (k : ℝ) := by
          apply div_le_div_of_nonneg_right _ hkpos.le
          exact mul_le_mul_of_nonneg_right hcard hcoeff0
      _ = A n * B (k / n) := by
          dsimp [A, B]
          rw [div_mul_div_comm, ← hkEq]
          ring
  have hstep2 : ∑ k ∈ Finset.Ioc 0 N, ∑ n ∈ k.divisors, A n * B (k / n) ≤
      (∑ n ∈ Finset.Ioc 0 N, A n) * (∑ m ∈ Finset.Ioc 0 N, B m) := by
    let Pset : Finset (ℕ × ℕ) := (Finset.Ioc 0 N) ×ˢ (Finset.Ioc 0 N)
    have h1 : ∑ k ∈ Finset.Ioc 0 N, ∑ n ∈ k.divisors, A n * B (k / n)
        = ∑ k ∈ Finset.Ioc 0 N,
            ∑ p ∈ Pset.filter (fun p : ℕ × ℕ => p.1 * p.2 = k), A p.1 * B p.2 := by
      refine Finset.sum_congr rfl fun k hk => ?_
      exact s208b_sum_divisors_eq_filter N k hk (fun n m => A n * B m)
    rw [h1]
    let Q : Finset (ℕ × ℕ) := Pset.filter (fun p : ℕ × ℕ => p.1 * p.2 ∈ Finset.Ioc 0 N)
    have h2 : (∑ k ∈ Finset.Ioc 0 N,
            ∑ p ∈ Pset.filter (fun p : ℕ × ℕ => p.1 * p.2 = k), A p.1 * B p.2)
        = ∑ p ∈ Q, A p.1 * B p.2 := by
      have hmaps : ∀ p ∈ Q, p.1 * p.2 ∈ Finset.Ioc 0 N := by
        intro p hp
        exact (Finset.mem_filter.mp hp).2
      have hfiber := Finset.sum_fiberwise_of_maps_to (s := Q) (t := Finset.Ioc 0 N)
        (g := fun p : ℕ × ℕ => p.1 * p.2) hmaps (fun p : ℕ × ℕ => A p.1 * B p.2)
      rw [← hfiber]
      refine Finset.sum_congr rfl fun k hk => ?_
      congr 1
      ext p
      by_cases hp : p.1 * p.2 = k
      · simp only [Q, Finset.mem_filter, hp, true_and, and_true]
        exact ⟨fun h => ⟨h, hk⟩, fun h => h.1⟩
      · simp [Q, hp]
    rw [h2]
    calc ∑ p ∈ Q, A p.1 * B p.2
        ≤ ∑ p ∈ Pset, A p.1 * B p.2 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            (fun p _ _ => mul_nonneg (hA0 p.1) (hB0 p.2))
      _ = (∑ n ∈ Finset.Ioc 0 N, A n) * (∑ m ∈ Finset.Ioc 0 N, B m) := by
          dsimp [Pset]
          rw [Finset.sum_product, Finset.sum_mul_sum]
  calc ∑ k ∈ Finset.Ioc 0 N,
        (∑ n ∈ k.divisors, b n * g (k / n)) ^ 2 / (k : ℝ)
      ≤ ∑ k ∈ Finset.Ioc 0 N, ∑ n ∈ k.divisors, A n * B (k / n) :=
        Finset.sum_le_sum hstep1
    _ ≤ (∑ n ∈ Finset.Ioc 0 N, A n) * (∑ m ∈ Finset.Ioc 0 N, B m) := hstep2
/-- Divisor-weighted reciprocal sum over multiples of an lcm of two prime products.
Private helper. -/
private theorem s208b_lcm_divisor_sum_le {p q p' q' : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hp' : p'.Prime) (hq' : q'.Prime) (N : ℕ) :
    ∑ m ∈ (Finset.Ioc 0 N).filter (fun m : ℕ => Nat.lcm (p * q) (p' * q') ∣ m),
      ((m.divisors.card : ℕ) : ℝ) / (m : ℝ) ≤
      16 * (1 + Real.log (N : ℝ)) ^ 2 / (Nat.lcm (p * q) (p' * q') : ℝ) := by
  classical
  let L : ℕ := Nat.lcm (p * q) (p' * q')
  have hpqpos : 0 < p * q := Nat.mul_pos hp.pos hq.pos
  have hp'q'pos : 0 < p' * q' := Nat.mul_pos hp'.pos hq'.pos
  have hLpos : 0 < L := Nat.lcm_pos hpqpos hp'q'pos
  have hLposR : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hLpos
  have hdL : L.divisors.card ≤ 16 := by
    have hLdvd : L ∣ (p * q) * (p' * q') := by
      apply Nat.lcm_dvd
      · exact dvd_mul_right _ _
      · exact dvd_mul_left _ _
    have hprodne : (p * q) * (p' * q') ≠ 0 := (mul_pos hpqpos hp'q'pos).ne'
    have hsub : L.divisors ⊆ ((p * q) * (p' * q')).divisors :=
      Nat.divisors_subset_of_dvd hprodne hLdvd
    refine (Finset.card_le_card hsub).trans ?_
    have hdprod : ((p * q) * (p' * q')).divisors.card ≤ 16 := by
      calc ((p * q) * (p' * q')).divisors.card
          ≤ (p * q).divisors.card * (p' * q').divisors.card :=
            s208b_card_divisors_mul_le (p * q) (p' * q')
        _ ≤ (p.divisors.card * q.divisors.card) *
              (p'.divisors.card * q'.divisors.card) :=
            Nat.mul_le_mul (s208b_card_divisors_mul_le p q)
              (s208b_card_divisors_mul_le p' q')
        _ = 2 * 2 * (2 * 2) := by
            rw [hp.divisors, hq.divisors, hp'.divisors, hq'.divisors,
              Finset.card_pair hp.one_lt.ne, Finset.card_pair hq.one_lt.ne,
              Finset.card_pair hp'.one_lt.ne, Finset.card_pair hq'.one_lt.ne]
        _ = 16 := by norm_num
    exact hdprod
  let S : Finset ℕ := (Finset.Ioc 0 N).filter (fun m : ℕ => L ∣ m)
  have hinj : Set.InjOn (fun m : ℕ => m / L) (S : Set ℕ) := by
    intro a ha b hb hab
    have hda : L ∣ a := (Finset.mem_filter.mp ha).2
    have hdb : L ∣ b := (Finset.mem_filter.mp hb).2
    have hLa : L * (a / L) = a := Nat.mul_div_cancel' hda
    have hLb : L * (b / L) = b := Nat.mul_div_cancel' hdb
    change a / L = b / L at hab
    calc a = L * (a / L) := hLa.symm
      _ = L * (b / L) := by rw [hab]
      _ = b := hLb
  have hEq : ∑ m ∈ S, ((m.divisors.card : ℕ) : ℝ) / (m : ℝ) =
      ∑ t ∈ S.image (fun m : ℕ => m / L),
        (((L * t).divisors.card : ℕ) : ℝ) / ((L * t : ℕ) : ℝ) := by
    rw [Finset.sum_image (fun a ha b hb hab => hinj ha hb hab)]
    refine Finset.sum_congr rfl fun m hm => ?_
    have hdm : L ∣ m := (Finset.mem_filter.mp hm).2
    rw [Nat.mul_div_cancel' hdm]
  have himgsub : S.image (fun m : ℕ => m / L) ⊆ Finset.Ioc 0 N := by
    intro t ht
    obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp ht
    obtain ⟨hmI, hdm⟩ := Finset.mem_filter.mp hm
    have hpos : 0 < m / L :=
      Nat.div_pos (Nat.le_of_dvd (Finset.mem_Ioc.mp hmI).1 hdm) hLpos
    have hle : m / L ≤ N := le_trans (Nat.div_le_self m L) (Finset.mem_Ioc.mp hmI).2
    exact Finset.mem_Ioc.mpr ⟨hpos, hle⟩
  have hterm : ∀ t ∈ S.image (fun m : ℕ => m / L),
      (((L * t).divisors.card : ℕ) : ℝ) / ((L * t : ℕ) : ℝ) ≤
        (((L.divisors.card : ℕ) : ℝ) / (L : ℝ)) *
          (((t.divisors.card : ℕ) : ℝ) / (t : ℝ)) := by
    intro t ht
    have htpos : 0 < t := (Finset.mem_Ioc.mp (himgsub ht)).1
    have htposR : (0 : ℝ) < (t : ℝ) := by exact_mod_cast htpos
    have hcard : (((L * t).divisors.card : ℕ) : ℝ) ≤
        (L.divisors.card : ℝ) * (t.divisors.card : ℝ) := by
      exact_mod_cast s208b_card_divisors_mul_le L t
    have hLtR : ((L * t : ℕ) : ℝ) = (L : ℝ) * (t : ℝ) := by push_cast; ring
    calc (((L * t).divisors.card : ℕ) : ℝ) / ((L * t : ℕ) : ℝ)
        ≤ (((L.divisors.card : ℝ) * (t.divisors.card : ℝ)) /
            ((L : ℝ) * (t : ℝ))) := by
          rw [hLtR]
          exact div_le_div_of_nonneg_right hcard (mul_pos hLposR htposR).le
      _ = (((L.divisors.card : ℕ) : ℝ) / (L : ℝ)) *
            (((t.divisors.card : ℕ) : ℝ) / (t : ℝ)) := by
          field_simp [hLposR.ne', htposR.ne']
  have hsum_eq : ∑ t ∈ Finset.Ioc 0 N,
        ((t.divisors.card : ℕ) : ℝ) / (t : ℝ) =
      EnergyLogC165.harmonicDivisorMoment 1 N := by
    rw [EnergyLogC165.harmonicDivisorMoment]
    refine Finset.sum_congr ?_ (fun t _ => ?_)
    · ext t
      simp only [Finset.mem_Ioc, Finset.mem_Icc]
      omega
    · simp
  have hHarm : ∑ t ∈ Finset.Ioc 0 N,
        ((t.divisors.card : ℕ) : ℝ) / (t : ℝ) ≤ (1 + Real.log (N : ℝ)) ^ 2 := by
    rw [hsum_eq]
    simpa using EnergyLogC165.harmonicDivisorMoment_le 1 N
  have hEqL : Nat.lcm (p * q) (p' * q') = L := rfl
  calc ∑ m ∈ (Finset.Ioc 0 N).filter (fun m : ℕ => Nat.lcm (p * q) (p' * q') ∣ m),
        ((m.divisors.card : ℕ) : ℝ) / (m : ℝ)
      = ∑ m ∈ S, ((m.divisors.card : ℕ) : ℝ) / (m : ℝ) := by
        rw [hEqL]
    _ = ∑ t ∈ S.image (fun m : ℕ => m / L),
          (((L * t).divisors.card : ℕ) : ℝ) / ((L * t : ℕ) : ℝ) := hEq
    _ ≤ ∑ t ∈ S.image (fun m : ℕ => m / L),
          (((L.divisors.card : ℕ) : ℝ) / (L : ℝ)) *
            (((t.divisors.card : ℕ) : ℝ) / (t : ℝ)) :=
        Finset.sum_le_sum hterm
    _ = (((L.divisors.card : ℕ) : ℝ) / (L : ℝ)) *
        ∑ t ∈ S.image (fun m : ℕ => m / L),
          (((t.divisors.card : ℕ) : ℝ) / (t : ℝ)) := by
        rw [Finset.mul_sum]
    _ ≤ (((L.divisors.card : ℕ) : ℝ) / (L : ℝ)) *
        ∑ t ∈ Finset.Ioc 0 N, ((t.divisors.card : ℕ) : ℝ) / (t : ℝ) := by
        refine mul_le_mul_of_nonneg_left ?_ (div_nonneg (Nat.cast_nonneg _) hLposR.le)
        exact Finset.sum_le_sum_of_subset_of_nonneg himgsub
          (fun t _ _ => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg t))
    _ ≤ (((L.divisors.card : ℕ) : ℝ) / (L : ℝ)) *
        (1 + Real.log (N : ℝ)) ^ 2 := by
        exact mul_le_mul_of_nonneg_left hHarm (div_nonneg (Nat.cast_nonneg _) hLposR.le)
    _ ≤ (16 : ℝ) * (1 + Real.log (N : ℝ)) ^ 2 / (L : ℝ) := by
        have hdLR : (L.divisors.card : ℝ) ≤ 16 := by exact_mod_cast hdL
        have h1 : (L.divisors.card : ℝ) / (L : ℝ) ≤ 16 / (L : ℝ) :=
          div_le_div_of_nonneg_right hdLR hLposR.le
        calc (((L.divisors.card : ℕ) : ℝ) / (L : ℝ)) * (1 + Real.log (N : ℝ)) ^ 2
            ≤ (16 / (L : ℝ)) * (1 + Real.log (N : ℝ)) ^ 2 :=
              mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
          _ = 16 * (1 + Real.log (N : ℝ)) ^ 2 / (L : ℝ) := by ring
    _ = 16 * (1 + Real.log (N : ℝ)) ^ 2 / (Nat.lcm (p * q) (p' * q') : ℝ) := by
        rw [hEqL]
/-- Energy bound for the two-prime-pair coefficient family. Private helper. -/
private theorem s208b_pair_energy_bound (P : ℕ) (δ : ℝ) (hP : 4 ≤ P)
    (hδ0 : 0 < δ) (hδ4 : δ ≤ 1 / 4) (hPδ : 1 ≤ (P : ℝ) * δ)
    (X : Finset (ℕ × ℕ))
    (hX : ∀ x ∈ X, x.1.Prime ∧ x.2.Prime ∧ P ≤ x.2 ∧ x.2 < x.1 ∧ x.1 < 2 * P ∧
        (x.1 : ℝ) / (1 + δ) < x.2) (N : ℕ) :
    ∑ m ∈ Finset.Ioc 0 N, ((m.divisors.card : ℕ) : ℝ) *
        ((X.filter (fun x : ℕ × ℕ => x.1 * x.2 ∣ m)).card : ℝ) ^ 2 / (m : ℝ) ≤
      160000 * δ * (1 + Real.log (2 * P)) ^ 2 * (1 + Real.log (N : ℝ)) ^ 2 := by
  classical
  have hcard_sq : ∀ m : ℕ,
      ((X.filter (fun x : ℕ × ℕ => x.1 * x.2 ∣ m)).card : ℝ) ^ 2 =
        ∑ x ∈ X, ∑ y ∈ X,
          (if x.1 * x.2 ∣ m ∧ y.1 * y.2 ∣ m then (1 : ℝ) else 0) := by
    intro m
    have hc : ((X.filter (fun x : ℕ × ℕ => x.1 * x.2 ∣ m)).card : ℝ) =
        ∑ x ∈ X, (if x.1 * x.2 ∣ m then (1 : ℝ) else 0) := by
      rw [Finset.card_filter]
      push_cast
      rfl
    rw [hc, sq, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun x hx => Finset.sum_congr rfl fun y hy => ?_
    by_cases h1 : x.1 * x.2 ∣ m <;> by_cases h2 : y.1 * y.2 ∣ m <;> simp [h1, h2]
  have hsum_rewrite : ∑ m ∈ Finset.Ioc 0 N, ((m.divisors.card : ℕ) : ℝ) *
        ((X.filter (fun x : ℕ × ℕ => x.1 * x.2 ∣ m)).card : ℝ) ^ 2 / (m : ℝ) =
      ∑ m ∈ Finset.Ioc 0 N, ∑ x ∈ X, ∑ y ∈ X,
        ((m.divisors.card : ℕ) : ℝ) / (m : ℝ) *
          (if x.1 * x.2 ∣ m ∧ y.1 * y.2 ∣ m then (1 : ℝ) else 0) := by
    refine Finset.sum_congr rfl fun m hm => ?_
    rw [hcard_sq m]
    simp only [Finset.mul_sum]
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun y hy => ?_
    ring
  rw [hsum_rewrite]
  have hswap1 : (∑ m ∈ Finset.Ioc 0 N, ∑ x ∈ X, ∑ y ∈ X,
        ((m.divisors.card : ℕ) : ℝ) / (m : ℝ) *
          (if x.1 * x.2 ∣ m ∧ y.1 * y.2 ∣ m then (1 : ℝ) else 0)) =
      ∑ x ∈ X, ∑ m ∈ Finset.Ioc 0 N, ∑ y ∈ X,
        ((m.divisors.card : ℕ) : ℝ) / (m : ℝ) *
          (if x.1 * x.2 ∣ m ∧ y.1 * y.2 ∣ m then (1 : ℝ) else 0) :=
    Finset.sum_comm
  rw [hswap1]
  have hswap2 : ∀ x ∈ X,
      (∑ m ∈ Finset.Ioc 0 N, ∑ y ∈ X,
        ((m.divisors.card : ℕ) : ℝ) / (m : ℝ) *
          (if x.1 * x.2 ∣ m ∧ y.1 * y.2 ∣ m then (1 : ℝ) else 0)) =
      ∑ y ∈ X, ∑ m ∈ Finset.Ioc 0 N,
        ((m.divisors.card : ℕ) : ℝ) / (m : ℝ) *
          (if x.1 * x.2 ∣ m ∧ y.1 * y.2 ∣ m then (1 : ℝ) else 0) := by
    intro x hx
    exact Finset.sum_comm
  rw [Finset.sum_congr rfl hswap2]
  have hinner : ∀ x ∈ X, ∀ y ∈ X,
      (∑ m ∈ Finset.Ioc 0 N,
        ((m.divisors.card : ℕ) : ℝ) / (m : ℝ) *
          (if x.1 * x.2 ∣ m ∧ y.1 * y.2 ∣ m then (1 : ℝ) else 0)) ≤
        16 * (1 + Real.log (N : ℝ)) ^ 2 /
          (Nat.lcm (x.1 * x.2) (y.1 * y.2) : ℝ) := by
    intro x hx y hy
    have hxdata := hX x hx
    have hydata := hX y hy
    have hsum_filter :
        ∑ m ∈ Finset.Ioc 0 N,
          ((m.divisors.card : ℕ) : ℝ) / (m : ℝ) *
            (if x.1 * x.2 ∣ m ∧ y.1 * y.2 ∣ m then (1 : ℝ) else 0) =
        ∑ m ∈ (Finset.Ioc 0 N).filter
            (fun m : ℕ => Nat.lcm (x.1 * x.2) (y.1 * y.2) ∣ m),
          ((m.divisors.card : ℕ) : ℝ) / (m : ℝ) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun m hm => ?_
      have hiff : (x.1 * x.2 ∣ m ∧ y.1 * y.2 ∣ m) ↔
          Nat.lcm (x.1 * x.2) (y.1 * y.2) ∣ m := by
        rw [Nat.lcm_dvd_iff]
      by_cases h : Nat.lcm (x.1 * x.2) (y.1 * y.2) ∣ m
      · have h2 := hiff.mpr h
        rw [if_pos h2, if_pos h]
        ring
      · have h2 : ¬ (x.1 * x.2 ∣ m ∧ y.1 * y.2 ∣ m) := fun hc => h (hiff.mp hc)
        rw [if_neg h2, if_neg h]
        ring
    rw [hsum_filter]
    exact s208b_lcm_divisor_sum_le hxdata.1 hxdata.2.1 hydata.1 hydata.2.1 N
  have hbound :
      (∑ x ∈ X, ∑ y ∈ X, ∑ m ∈ Finset.Ioc 0 N,
        ((m.divisors.card : ℕ) : ℝ) / (m : ℝ) *
          (if x.1 * x.2 ∣ m ∧ y.1 * y.2 ∣ m then (1 : ℝ) else 0)) ≤
      ∑ x ∈ X, ∑ y ∈ X,
        16 * (1 + Real.log (N : ℝ)) ^ 2 /
          (Nat.lcm (x.1 * x.2) (y.1 * y.2) : ℝ) := by
    refine Finset.sum_le_sum fun x hx => Finset.sum_le_sum fun y hy => ?_
    exact hinner x hx y hy
  refine hbound.trans ?_
  have hfac : (∑ x ∈ X, ∑ y ∈ X,
        16 * (1 + Real.log (N : ℝ)) ^ 2 /
          (Nat.lcm (x.1 * x.2) (y.1 * y.2) : ℝ)) =
      (16 * (1 + Real.log (N : ℝ)) ^ 2) *
        ∑ x ∈ X, ∑ y ∈ X,
          (1 : ℝ) / (Nat.lcm (x.1 * x.2) (y.1 * y.2) : ℝ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y hy => ?_
    rw [div_eq_mul_inv, div_eq_mul_inv]
    ring
  rw [hfac]
  have hpair := s208b_pair_sum_bound P δ hP hδ0 hδ4 hPδ X hX
  have hfac_nonneg : 0 ≤ 16 * (1 + Real.log (N : ℝ)) ^ 2 := by positivity
  calc (16 * (1 + Real.log (N : ℝ)) ^ 2) *
        ∑ x ∈ X, ∑ y ∈ X,
          (1 : ℝ) / (Nat.lcm (x.1 * x.2) (y.1 * y.2) : ℝ)
      ≤ (16 * (1 + Real.log (N : ℝ)) ^ 2) *
          (10000 * δ * (1 + Real.log (2 * P)) ^ 2) :=
        mul_le_mul_of_nonneg_left hpair hfac_nonneg
    _ = 160000 * δ * (1 + Real.log (2 * P)) ^ 2 *
          (1 + Real.log (N : ℝ)) ^ 2 := by ring
/-- P0069 page 49, pointwise sifting difference: for `1 <= w <= p`, replacing the sifting
level `p` by `w` increases `upperRough` by at most the number of prime factors of `r` in
`[w, p)`. Private helper for the decoupling leaf. -/
private theorem s208b_upperRough_sub_le_card {r : ℕ} {w : ℝ} {p : ℕ}
    (hw : 1 ≤ w) (hwp : w ≤ (p : ℝ)) :
    0 ≤ upperRough r w - upperRough r (p : ℝ) ∧
      upperRough r w - upperRough r (p : ℝ) ≤
        ((r.primeFactors.filter (fun q : ℕ => w ≤ (q : ℝ) ∧ (q : ℝ) < (p : ℝ))).card : ℝ) := by
  have hmono : upperRough r (p : ℝ) ≤ upperRough r w := by
    by_cases hp : ∀ q ∈ r.primeFactors, (p : ℝ) ≤ (q : ℝ)
    · have hw' : ∀ q ∈ r.primeFactors, w ≤ (q : ℝ) := fun q hq => hwp.trans (hp q hq)
      have h1 : upperRough r (p : ℝ) = 1 := by
        unfold upperRough; exact if_pos hp
      have h2 : upperRough r w = 1 := by
        unfold upperRough; exact if_pos hw'
      rw [h1, h2]
    · have h1 : upperRough r (p : ℝ) = 0 := by
        unfold upperRough; exact if_neg hp
      rw [h1]
      exact upperRough_nonneg r w
  have hnonneg : 0 ≤ upperRough r w - upperRough r (p : ℝ) := by linarith
  refine ⟨hnonneg, ?_⟩
  by_cases hw' : ∀ q ∈ r.primeFactors, w ≤ (q : ℝ)
  · by_cases hp' : ∀ q ∈ r.primeFactors, (p : ℝ) ≤ (q : ℝ)
    · have h1 : upperRough r w = 1 := by unfold upperRough; rw [if_pos hw']
      have h2 : upperRough r (p : ℝ) = 1 := by unfold upperRough; rw [if_pos hp']
      rw [h1, h2]
      norm_num
    · have h1 : upperRough r w = 1 := by unfold upperRough; rw [if_pos hw']
      have h2 : upperRough r (p : ℝ) = 0 := by unfold upperRough; rw [if_neg hp']
      rw [h1, h2]
      push_neg at hp'
      obtain ⟨q, hq, hqlt⟩ := hp'
      have hwq : w ≤ (q : ℝ) := hw' q hq
      have hmem : q ∈ r.primeFactors.filter
          (fun q : ℕ => w ≤ (q : ℝ) ∧ (q : ℝ) < (p : ℝ)) :=
        Finset.mem_filter.mpr ⟨hq, hwq, hqlt⟩
      have hcard : (1 : ℕ) ≤ (r.primeFactors.filter
          (fun q : ℕ => w ≤ (q : ℝ) ∧ (q : ℝ) < (p : ℝ))).card :=
        Finset.card_pos.mpr ⟨q, hmem⟩
      have hcardR : (1 : ℝ) ≤ (r.primeFactors.filter
          (fun q : ℕ => w ≤ (q : ℝ) ∧ (q : ℝ) < (p : ℝ))).card := by
        exact_mod_cast hcard
      linarith
  · have h1 : upperRough r w = 0 := by unfold upperRough; rw [if_neg hw']
    have h2 : upperRough r (p : ℝ) = 0 := by
      have hle := hmono
      rw [h1] at hle
      have hpn := upperRough_nonneg r (p : ℝ)
      linarith
    rw [h1, h2]
    norm_num
private theorem s208b_geom_sum_partition
    {P J : ℕ} (hP : 1 ≤ P) {δ : ℝ} (hδ : 0 < δ)
    (hJ : (2 : ℝ) ≤ (1 + δ) ^ J)
    (A : Finset ℕ) (hA : ∀ p ∈ A, (P : ℝ) ≤ (p : ℝ) ∧ (p : ℝ) < 2 * (P : ℝ))
    (f : ℕ → ℝ) :
    ∑ p ∈ A, f p =
      ∑ j ∈ Finset.range J,
        ∑ p ∈ A.filter (fun p : ℕ =>
          (P : ℝ) * (1 + δ) ^ j ≤ (p : ℝ) ∧
          (p : ℝ) < (P : ℝ) * (1 + δ) ^ j * (1 + δ)), f p := by
  have hPpos : (0 : ℝ) < (P : ℝ) := by exact_mod_cast (show 0 < P by omega)
  have hr : (1 : ℝ) < 1 + δ := by linarith
  have hrpos : (0 : ℝ) < 1 + δ := by linarith
  let B : ℕ → Finset ℕ := fun j => A.filter (fun p : ℕ =>
    (P : ℝ) * (1 + δ) ^ j ≤ (p : ℝ) ∧
    (p : ℝ) < (P : ℝ) * (1 + δ) ^ j * (1 + δ))
  have hcover : ∀ p ∈ A, ∃ j ∈ Finset.range J, p ∈ B j := by
    intro p hp
    obtain ⟨hpP, hp2⟩ := hA p hp
    have h2P : (2 : ℝ) * (P : ℝ) ≤ (P : ℝ) * (1 + δ) ^ J := by
      calc (2 : ℝ) * (P : ℝ) = (P : ℝ) * 2 := by ring
        _ ≤ (P : ℝ) * (1 + δ) ^ J := mul_le_mul_of_nonneg_left hJ hPpos.le
    have hex : ∃ n : ℕ, (p : ℝ) < (P : ℝ) * (1 + δ) ^ n := ⟨J, lt_of_lt_of_le hp2 h2P⟩
    let j0 := Nat.find hex
    have hj0spec : (p : ℝ) < (P : ℝ) * (1 + δ) ^ j0 := Nat.find_spec hex
    have hj0le : j0 ≤ J := Nat.find_min' hex (m := J) (lt_of_lt_of_le hp2 h2P)
    have hj0ne : j0 ≠ 0 := by
      intro h0
      rw [h0] at hj0spec
      simp at hj0spec
      have hpP' : P ≤ p := by exact_mod_cast hpP
      omega
    have hj0pos : 1 ≤ j0 := Nat.one_le_iff_ne_zero.mpr hj0ne
    refine ⟨j0 - 1, Finset.mem_range.mpr (by omega), ?_⟩
    have hpow : (1 + δ) ^ j0 = (1 + δ) ^ (j0 - 1) * (1 + δ) := by
      have h1 : j0 - 1 + 1 = j0 := Nat.sub_add_cancel hj0pos
      calc (1 + δ) ^ j0 = (1 + δ) ^ (j0 - 1 + 1) := by rw [h1]
        _ = (1 + δ) ^ (j0 - 1) * (1 + δ) := pow_succ _ _
    have hlow : (P : ℝ) * (1 + δ) ^ (j0 - 1) ≤ (p : ℝ) := by
      by_contra hlt
      push_neg at hlt
      have hle := Nat.find_min' hex (m := j0 - 1) hlt
      omega
    have hhigh : (p : ℝ) < (P : ℝ) * (1 + δ) ^ (j0 - 1) * (1 + δ) := by
      rw [mul_assoc, ← hpow]
      exact hj0spec
    simp only [B, Finset.mem_filter]
    exact ⟨hp, hlow, hhigh⟩
  have hdisj : (↑(Finset.range J) : Set ℕ).PairwiseDisjoint B := by
    intro i hi j hj hij
    change Disjoint (B i) (B j)
    rw [Finset.disjoint_iff_inter_eq_empty]
    ext p
    by_cases hp : p ∈ B i ∧ p ∈ B j
    · exfalso
      have h1 := Finset.mem_filter.mp hp.1
      have h2 := Finset.mem_filter.mp hp.2
      obtain ⟨-, hi1, hi2⟩ := h1
      obtain ⟨-, hj1, hj2⟩ := h2
      rcases lt_or_gt_of_ne hij with hlt | hgt
      · have hle : (1 + δ) ^ (i + 1) ≤ (1 + δ) ^ j := by
          exact pow_le_pow_right₀ hr.le (by omega)
        have hmul : (P : ℝ) * (1 + δ) ^ i * (1 + δ) = (P : ℝ) * (1 + δ) ^ (i + 1) := by
          rw [pow_succ]; ring
        have hp2 : (p : ℝ) < (P : ℝ) * (1 + δ) ^ j := by
          calc (p : ℝ) < (P : ℝ) * (1 + δ) ^ i * (1 + δ) := hi2
            _ = (P : ℝ) * (1 + δ) ^ (i + 1) := hmul
            _ ≤ (P : ℝ) * (1 + δ) ^ j := mul_le_mul_of_nonneg_left hle hPpos.le
        linarith
      · have hle : (1 + δ) ^ (j + 1) ≤ (1 + δ) ^ i := by
          exact pow_le_pow_right₀ hr.le (by omega)
        have hmul : (P : ℝ) * (1 + δ) ^ j * (1 + δ) = (P : ℝ) * (1 + δ) ^ (j + 1) := by
          rw [pow_succ]; ring
        have hp1 : (p : ℝ) < (P : ℝ) * (1 + δ) ^ i := by
          calc (p : ℝ) < (P : ℝ) * (1 + δ) ^ j * (1 + δ) := hj2
            _ = (P : ℝ) * (1 + δ) ^ (j + 1) := hmul
            _ ≤ (P : ℝ) * (1 + δ) ^ i := mul_le_mul_of_nonneg_left hle hPpos.le
        linarith
    · simp [hp]
  have hunion : Finset.biUnion (Finset.range J) B = A := by
    ext p
    rw [Finset.mem_biUnion]
    constructor
    · rintro ⟨j, hj, hpj⟩
      exact (Finset.mem_filter.mp hpj).1
    · intro hpA
      exact hcover p hpA
  calc ∑ p ∈ A, f p = ∑ p ∈ Finset.biUnion (Finset.range J) B, f p := by rw [hunion]
    _ = ∑ j ∈ Finset.range J, ∑ p ∈ B j, f p := Finset.sum_biUnion hdisj
private theorem s208b_geom_grid_bounds {δ : ℝ} (hδ0 : 0 < δ) (hδ4 : δ ≤ 1 / 4) :
    let J := ⌊Real.log 2 / Real.log (1 + δ)⌋₊ + 1
    1 ≤ J ∧ (2 : ℝ) ≤ (1 + δ) ^ J ∧ (J : ℝ) ≤ 3 / δ ∧
      ∀ j < J, (1 + δ) ^ j ≤ 2 := by
  intro J
  have hδpos : 0 < 1 + δ := by linarith
  have hlogr : 0 < Real.log (1 + δ) := Real.log_pos (by linarith)
  have hx0 : 0 ≤ Real.log 2 / Real.log (1 + δ) := by positivity
  set x : ℝ := Real.log 2 / Real.log (1 + δ) with hxdef
  have hMle : ((⌊x⌋₊ : ℕ) : ℝ) ≤ x := Nat.floor_le hx0
  have hxlt : x < ((⌊x⌋₊ : ℕ) : ℝ) + 1 := Nat.lt_floor_add_one x
  have hJval : J = ⌊x⌋₊ + 1 := by
    dsimp [J]
  have hJdef : (J : ℝ) = ((⌊x⌋₊ : ℕ) : ℝ) + 1 := by
    rw [hJval]; push_cast; ring
  refine ⟨by omega, ?_, ?_, ?_⟩
  · -- 2 ≤ (1+δ)^J
    have hmul : Real.log 2 < (J : ℝ) * Real.log (1 + δ) := by
      have := mul_lt_mul_of_pos_right hxlt hlogr
      have hxlog : x * Real.log (1 + δ) = Real.log 2 := by
        rw [hxdef]; field_simp [hlogr.ne']
      rw [hxlog] at this
      rw [hJdef]
      linarith
    have h2eq : Real.exp (Real.log 2) = 2 := Real.exp_log (by norm_num)
    have hpow : Real.exp ((J : ℕ) * Real.log (1 + δ)) = (1 + δ) ^ J := by
      rw [← Real.rpow_natCast (1 + δ) J, Real.rpow_def_of_pos hδpos]
      ring_nf
    have := Real.exp_le_exp.mpr hmul.le
    rw [h2eq, hpow] at this
    exact this
  · -- J ≤ 3/δ
    have hlog_lb : δ / 2 ≤ Real.log (1 + δ) := by
      have h := Real.one_sub_inv_le_log_of_pos (x := 1 + δ) hδpos
      have heq : 1 - (1 + δ)⁻¹ = δ / (1 + δ) := by
        field_simp [hδpos.ne']; ring
      rw [heq] at h
      have hdiv : δ / 2 ≤ δ / (1 + δ) := by
        apply div_le_div_of_nonneg_left hδ0.le (by linarith) (by linarith)
      linarith
    have hlog2lt : Real.log 2 < 1 := by
      have h := Real.log_lt_sub_one_of_pos (x := 2) (by norm_num) (by norm_num)
      norm_num at h; exact h
    have hxle : x ≤ 2 / δ := by
      rw [hxdef, div_le_iff₀ hlogr]
      have h1 : Real.log 2 ≤ 1 := hlog2lt.le
      have h2 : 1 ≤ (2 / δ) * (δ / 2) := by
        have heq : (2 / δ) * (δ / 2) = 1 := by field_simp [hδ0.ne']
        rw [heq]
      calc Real.log 2 ≤ 1 := h1
        _ ≤ (2 / δ) * (δ / 2) := h2
        _ ≤ (2 / δ) * Real.log (1 + δ) := mul_le_mul_of_nonneg_left hlog_lb (by positivity)
    have hJle : (J : ℝ) ≤ 2 / δ + 1 := by
      rw [hJdef]; linarith
    have h1 : (1 : ℝ) ≤ 1 / δ := by
      rw [le_div_iff₀ hδ0]; linarith
    have h2 : (2 / δ + 1 : ℝ) ≤ 3 / δ := by
      have : (1 : ℝ) ≤ 1 / δ := h1
      have h3 : (3 : ℝ) / δ = 2 / δ + 1 / δ := by ring
      rw [h3]; linarith
    linarith
  · -- (1+δ)^j ≤ 2 for j<J
    intro j hj
    have hjle : j ≤ ⌊x⌋₊ := by
      rw [hJval] at hj
      omega
    have hjx : (j : ℝ) ≤ x := le_trans (by exact_mod_cast hjle) hMle
    have hmul : (j : ℝ) * Real.log (1 + δ) ≤ Real.log 2 := by
      calc (j : ℝ) * Real.log (1 + δ) ≤ x * Real.log (1 + δ) :=
            mul_le_mul_of_nonneg_right hjx hlogr.le
        _ = Real.log 2 := by rw [hxdef]; field_simp [hlogr.ne']
    have h2eq : Real.exp (Real.log 2) = 2 := Real.exp_log (by norm_num)
    have hpow : Real.exp ((j : ℕ) * Real.log (1 + δ)) = (1 + δ) ^ j := by
      rw [← Real.rpow_natCast (1 + δ) j, Real.rpow_def_of_pos hδpos]
      ring_nf
    have := Real.exp_le_exp.mpr hmul
    rw [h2eq, hpow] at this
    exact this
private theorem s208b_coeff_energy_le_uniform (a : ℝ → ℕ → ℝ) {B : ℝ}
    (ha : ∃ C : ℝ, ∀ x n, |a x n| ≤ C * ((n.divisors.card : ℕ) : ℝ) ^ B) :
    ∃ K C : ℝ, 0 ≤ K ∧ 0 ≤ C ∧ ∀ x : ℝ, ∀ N : ℕ,
      ∑ n ∈ Finset.Ioc 0 N,
        ((n.divisors.card : ℕ) : ℝ) * |a x n| ^ 2 / (n : ℝ) ≤
        C * (1 + Real.log (N : ℝ)) ^ K := by
  classical
  obtain ⟨Ca, hCa⟩ := ha
  let M : ℕ := ⌈max (1 + 2 * B) 0⌉₊
  have hMle : 1 + 2 * B ≤ (M : ℝ) :=
    (le_max_left _ _).trans (Nat.le_ceil _)
  refine ⟨((2 ^ M : ℕ) : ℝ), Ca ^ 2, by positivity, sq_nonneg Ca, ?_⟩
  intro x N
  have hterm : ∀ n ∈ Finset.Ioc 0 N,
      ((n.divisors.card : ℕ) : ℝ) * |a x n| ^ 2 / (n : ℝ) ≤
        Ca ^ 2 * ((((n.divisors.card : ℕ) : ℝ) ^ M) / (n : ℝ)) := by
    intro n hn
    have hnpos : 0 < n := (Finset.mem_Ioc.mp hn).1
    have hτ : (1 : ℝ) ≤ ((n.divisors.card : ℕ) : ℝ) := by
      have : 0 < n.divisors.card :=
        Finset.card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr hnpos.ne'⟩
      exact_mod_cast this
    have hτ0 : 0 ≤ ((n.divisors.card : ℕ) : ℝ) := by positivity
    have hsq : |a x n| ^ 2 ≤ Ca ^ 2 * (((n.divisors.card : ℕ) : ℝ) ^ (2 * B)) := by
      have hsq0 : |a x n| ^ 2 ≤
          (Ca * (((n.divisors.card : ℕ) : ℝ) ^ B)) ^ 2 :=
        pow_le_pow_left₀ (abs_nonneg _) (hCa x n) 2
      have hrew : (Ca * (((n.divisors.card : ℕ) : ℝ) ^ B)) ^ 2 =
          Ca ^ 2 * (((n.divisors.card : ℕ) : ℝ) ^ (2 * B)) := by
        simp only [mul_pow]
        congr 1
        rw [show 2 * B = B * 2 by ring, Real.rpow_mul hτ0 B 2]
        norm_num
      exact hsq0.trans_eq hrew
    have hstep : ((n.divisors.card : ℕ) : ℝ) * |a x n| ^ 2 ≤
        Ca ^ 2 * (((n.divisors.card : ℕ) : ℝ) ^ M) := by
      calc ((n.divisors.card : ℕ) : ℝ) * |a x n| ^ 2
          ≤ ((n.divisors.card : ℕ) : ℝ) *
              (Ca ^ 2 * (((n.divisors.card : ℕ) : ℝ) ^ (2 * B))) :=
            mul_le_mul_of_nonneg_left hsq hτ0
        _ = Ca ^ 2 * ((((n.divisors.card : ℕ) : ℝ) ^ (1 : ℝ)) *
              (((n.divisors.card : ℕ) : ℝ) ^ (2 * B))) := by
            rw [Real.rpow_one]; ring
        _ = Ca ^ 2 * (((n.divisors.card : ℕ) : ℝ) ^ (1 + 2 * B)) := by
            have hdpos : (0 : ℝ) < ((n.divisors.card : ℕ) : ℝ) := by linarith
            rw [← Real.rpow_add hdpos (1 : ℝ) (2 * B)]
        _ ≤ Ca ^ 2 * (((n.divisors.card : ℕ) : ℝ) ^ M) := by
            apply mul_le_mul_of_nonneg_left _ (sq_nonneg Ca)
            rw [← Real.rpow_natCast (((n.divisors.card : ℕ) : ℝ)) M]
            exact Real.rpow_le_rpow_of_exponent_le hτ hMle
    calc ((n.divisors.card : ℕ) : ℝ) * |a x n| ^ 2 / (n : ℝ)
        ≤ (Ca ^ 2 * (((n.divisors.card : ℕ) : ℝ) ^ M)) / (n : ℝ) :=
          div_le_div_of_nonneg_right hstep (Nat.cast_nonneg n)
      _ = Ca ^ 2 * ((((n.divisors.card : ℕ) : ℝ) ^ M) / (n : ℝ)) := by ring
  have hsum_eq : ∑ n ∈ Finset.Ioc 0 N,
        (((n.divisors.card : ℕ) : ℝ) ^ M) / (n : ℝ) =
      EnergyLogC165.harmonicDivisorMoment M N := by
    rw [EnergyLogC165.harmonicDivisorMoment]
    refine Finset.sum_congr ?_ (fun n _ => ?_)
    · ext n
      simp only [Finset.mem_Ioc, Finset.mem_Icc]
      omega
    · simp
  calc ∑ n ∈ Finset.Ioc 0 N,
        ((n.divisors.card : ℕ) : ℝ) * |a x n| ^ 2 / (n : ℝ)
      ≤ ∑ n ∈ Finset.Ioc 0 N,
          Ca ^ 2 * ((((n.divisors.card : ℕ) : ℝ) ^ M) / (n : ℝ)) :=
        Finset.sum_le_sum hterm
    _ = Ca ^ 2 * ∑ n ∈ Finset.Ioc 0 N,
          (((n.divisors.card : ℕ) : ℝ) ^ M) / (n : ℝ) := by
        rw [Finset.mul_sum]
    _ = Ca ^ 2 * EnergyLogC165.harmonicDivisorMoment M N := by rw [hsum_eq]
    _ ≤ Ca ^ 2 * (1 + Real.log (N : ℝ)) ^ ((2 ^ M : ℕ) : ℝ) := by
        have hle := mul_le_mul_of_nonneg_left
          (EnergyLogC165.harmonicDivisorMoment_le M N) (sq_nonneg Ca)
        calc Ca ^ 2 * EnergyLogC165.harmonicDivisorMoment M N
            ≤ Ca ^ 2 * (1 + Real.log (N : ℝ)) ^ (2 ^ M : ℕ) := hle
          _ = Ca ^ 2 * (1 + Real.log (N : ℝ)) ^ ((2 ^ M : ℕ) : ℝ) := by
              rw [Real.rpow_natCast]
private theorem s208b_error_energy_le_uniform
    (a : ℝ → ℕ → ℝ) {B : ℝ}
    (ha : ∃ C : ℝ, ∀ x n, |a x n| ≤ C * ((n.divisors.card : ℕ) : ℝ) ^ B) :
    ∃ K C : ℝ, 0 ≤ K ∧ 0 ≤ C ∧
      ∀ (P : ℕ) (δ : ℝ), 4 ≤ P → 0 < δ → δ ≤ 1 / 4 → 1 ≤ (P : ℝ) * δ →
      ∀ (X : Finset (ℕ × ℕ)),
      (∀ x ∈ X, x.1.Prime ∧ x.2.Prime ∧ P ≤ x.2 ∧ x.2 < x.1 ∧ x.1 < 2 * P ∧
        (x.1 : ℝ) / (1 + δ) < x.2) →
      ∀ x : ℝ, ∀ N : ℕ,
        ∑ k ∈ Finset.Ioc 0 N,
          (∑ n ∈ k.divisors, |a x n| *
            ((X.filter (fun p : ℕ × ℕ => p.1 * p.2 ∣ k / n)).card : ℝ)) ^ 2 / (k : ℝ)
        ≤ C * δ * (1 + Real.log (2 * (P : ℝ))) ^ (2 : ℕ) *
            (1 + Real.log (N : ℝ)) ^ (K + 2) := by
  classical
  obtain ⟨K1, C1, hK1, hC1, hcoeff⟩ := s208b_coeff_energy_le_uniform a ha
  refine ⟨K1, C1 * 160000, hK1, mul_nonneg hC1 (by norm_num), ?_⟩
  intro P δ hP hδ0 hδ4 hPδ X hX x N
  have hpair := s208b_pair_energy_bound P δ hP hδ0 hδ4 hPδ X hX N
  let b : ℕ → ℝ := fun n => |a x n|
  let g : ℕ → ℝ := fun m =>
    ((X.filter (fun p : ℕ × ℕ => p.1 * p.2 ∣ m)).card : ℝ)
  have hb : ∀ n, 0 ≤ b n := fun n => abs_nonneg _
  have hg : ∀ m, 0 ≤ g m := fun m => Nat.cast_nonneg _
  have hconv := s208b_conv_energy_le N b g hb hg
  have h1 : ∑ n ∈ Finset.Ioc 0 N,
        ((n.divisors.card : ℕ) : ℝ) * b n ^ 2 / (n : ℝ) ≤
      C1 * (1 + Real.log (N : ℝ)) ^ K1 := by
    simpa [b] using hcoeff x N
  have h2 : ∑ m ∈ Finset.Ioc 0 N,
        ((m.divisors.card : ℕ) : ℝ) * g m ^ 2 / (m : ℝ) ≤
      160000 * δ * (1 + Real.log (2 * (P : ℝ))) ^ (2 : ℕ) *
          (1 + Real.log (N : ℝ)) ^ (2 : ℕ) := by
    simpa [g] using hpair
  have hbase : (0 : ℝ) < 1 + Real.log (N : ℝ) := by
    have hlog : 0 ≤ Real.log (N : ℝ) := by
      rcases Nat.eq_zero_or_pos N with hN | hN
      · simp [hN]
      · exact Real.log_nonneg (by exact_mod_cast hN)
    linarith
  have hbase1 : (1 : ℝ) ≤ 1 + Real.log (N : ℝ) := by
    have hlog : 0 ≤ Real.log (N : ℝ) := by
      rcases Nat.eq_zero_or_pos N with hN | hN
      · simp [hN]
      · exact Real.log_nonneg (by exact_mod_cast hN)
    linarith
  have h1nn : 0 ≤ ∑ n ∈ Finset.Ioc 0 N,
        ((n.divisors.card : ℕ) : ℝ) * b n ^ 2 / (n : ℝ) :=
    Finset.sum_nonneg fun n hn => by
      have hn0 : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
      exact div_nonneg (mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)) hn0
  have h2nn : 0 ≤ ∑ m ∈ Finset.Ioc 0 N,
        ((m.divisors.card : ℕ) : ℝ) * g m ^ 2 / (m : ℝ) :=
    Finset.sum_nonneg fun m hm => by
      have hm0 : 0 ≤ (m : ℝ) := Nat.cast_nonneg m
      exact div_nonneg (mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)) hm0
  have hprod :
      (∑ n ∈ Finset.Ioc 0 N,
        ((n.divisors.card : ℕ) : ℝ) * b n ^ 2 / (n : ℝ)) *
      (∑ m ∈ Finset.Ioc 0 N,
        ((m.divisors.card : ℕ) : ℝ) * g m ^ 2 / (m : ℝ)) ≤
      (C1 * (1 + Real.log (N : ℝ)) ^ K1) *
        (160000 * δ * (1 + Real.log (2 * (P : ℝ))) ^ (2 : ℕ) *
          (1 + Real.log (N : ℝ)) ^ (2 : ℕ)) := by
    exact mul_le_mul h1 h2 h2nn (by
      have hlog : 0 ≤ Real.log (N : ℝ) := by
        rcases Nat.eq_zero_or_pos N with hN | hN
        · simp [hN]
        · exact Real.log_nonneg (by exact_mod_cast hN)
      have hbaseK : 0 ≤ (1 + Real.log (N : ℝ)) ^ K1 :=
        Real.rpow_nonneg (by linarith) _
      exact mul_nonneg hC1 hbaseK)
  refine hconv.trans ?_
  refine hprod.trans ?_
  have hpow2 : (1 + Real.log (N : ℝ)) ^ (2 : ℕ) =
      (1 + Real.log (N : ℝ)) ^ (2 : ℝ) :=
    (Real.rpow_natCast (1 + Real.log (N : ℝ)) 2).symm
  have hcalc : (C1 * (1 + Real.log (N : ℝ)) ^ K1) *
        (160000 * δ * (1 + Real.log (2 * (P : ℝ))) ^ (2 : ℕ) *
          (1 + Real.log (N : ℝ)) ^ (2 : ℕ)) =
      (C1 * 160000) * δ * (1 + Real.log (2 * (P : ℝ))) ^ (2 : ℕ) *
          (1 + Real.log (N : ℝ)) ^ (K1 + 2) := by
    calc (C1 * (1 + Real.log (N : ℝ)) ^ K1) *
          (160000 * δ * (1 + Real.log (2 * (P : ℝ))) ^ (2 : ℕ) *
            (1 + Real.log (N : ℝ)) ^ (2 : ℕ))
        = (C1 * 160000) * δ * (1 + Real.log (2 * (P : ℝ))) ^ (2 : ℕ) *
            ((1 + Real.log (N : ℝ)) ^ K1 *
              (1 + Real.log (N : ℝ)) ^ (2 : ℝ)) := by
          rw [hpow2]; ring
      _ = (C1 * 160000) * δ * (1 + Real.log (2 * (P : ℝ))) ^ (2 : ℕ) *
            (1 + Real.log (N : ℝ)) ^ (K1 + 2) := by
          rw [← Real.rpow_add hbase K1 (2 : ℝ)]
  exact hcalc.le
private theorem s208b_rough_diff_sum_le
    {P J : ℕ} (hP : 1 ≤ P) {δ : ℝ} (hδ : 0 < δ)
    (hJ : (2 : ℝ) ≤ (1 + δ) ^ J)
    {m : ℕ} (hm : 0 < m)
    (B : ℕ → Prop) [DecidablePred B]
    (hB : ∀ p, B p → P ≤ p ∧ p < 2 * P)
    (X : Finset (ℕ × ℕ))
    (hXcov : ∀ p q : ℕ, p.Prime → q.Prime → P ≤ q → q < p → p < 2 * P →
        (p : ℝ) / (1 + δ) < (q : ℝ) → (p, q) ∈ X) :
    |(∑ p ∈ m.primeFactors.filter B, upperRough (m / p) (p : ℝ))
      - ∑ j ∈ Finset.range J,
          ∑ p ∈ m.primeFactors.filter (fun p : ℕ => B p ∧
              (P : ℝ) * (1 + δ) ^ j ≤ (p : ℝ) ∧
              (p : ℝ) < (P : ℝ) * (1 + δ) ^ j * (1 + δ)),
            upperRough (m / p) ((P : ℝ) * (1 + δ) ^ j)|
    ≤ ((X.filter (fun z : ℕ × ℕ => z.1 * z.2 ∣ m)).card : ℝ) := by
  classical
  have hPpos : (0 : ℝ) < (P : ℝ) := by exact_mod_cast (show 0 < P by omega)
  have hr1 : (1 : ℝ) ≤ 1 + δ := by linarith
  have hrpos : (0 : ℝ) < 1 + δ := by linarith
  let A : Finset ℕ := m.primeFactors.filter B
  let Y : Finset (ℕ × ℕ) := X.filter (fun z : ℕ × ℕ => z.1 * z.2 ∣ m)
  have hAprop : ∀ p ∈ A, (P : ℝ) ≤ (p : ℝ) ∧ (p : ℝ) < 2 * (P : ℝ) := by
    intro p hp
    have hBp : B p := (Finset.mem_filter.mp hp).2
    obtain ⟨h1, h2⟩ := hB p hBp
    exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩
  have hB_eq : ∀ j : ℕ,
      A.filter (fun p : ℕ => (P : ℝ) * (1 + δ) ^ j ≤ (p : ℝ) ∧
        (p : ℝ) < (P : ℝ) * (1 + δ) ^ j * (1 + δ)) =
      m.primeFactors.filter (fun p : ℕ => B p ∧
        (P : ℝ) * (1 + δ) ^ j ≤ (p : ℝ) ∧
        (p : ℝ) < (P : ℝ) * (1 + δ) ^ j * (1 + δ)) := by
    intro j
    ext p
    simp only [A, Finset.mem_filter, and_assoc]
  have hpart := s208b_geom_sum_partition hP hδ hJ A hAprop
    (fun p => upperRough (m / p) (p : ℝ))
  have hSc : (∑ p ∈ m.primeFactors.filter B, upperRough (m / p) (p : ℝ))
      = ∑ j ∈ Finset.range J,
          ∑ p ∈ A.filter (fun p : ℕ => (P : ℝ) * (1 + δ) ^ j ≤ (p : ℝ) ∧
            (p : ℝ) < (P : ℝ) * (1 + δ) ^ j * (1 + δ)),
            upperRough (m / p) (p : ℝ) := by
    simpa [A] using hpart
  have hdiff :
      (∑ p ∈ m.primeFactors.filter B, upperRough (m / p) (p : ℝ))
        - ∑ j ∈ Finset.range J,
            ∑ p ∈ m.primeFactors.filter (fun p : ℕ => B p ∧
                (P : ℝ) * (1 + δ) ^ j ≤ (p : ℝ) ∧
                (p : ℝ) < (P : ℝ) * (1 + δ) ^ j * (1 + δ)),
              upperRough (m / p) ((P : ℝ) * (1 + δ) ^ j)
      = ∑ j ∈ Finset.range J,
          ∑ p ∈ A.filter (fun p : ℕ => (P : ℝ) * (1 + δ) ^ j ≤ (p : ℝ) ∧
            (p : ℝ) < (P : ℝ) * (1 + δ) ^ j * (1 + δ)),
            (upperRough (m / p) (p : ℝ) -
              upperRough (m / p) ((P : ℝ) * (1 + δ) ^ j)) := by
    rw [hSc]
    have hSj : ∀ j : ℕ,
        (∑ p ∈ m.primeFactors.filter (fun p : ℕ => B p ∧
            (P : ℝ) * (1 + δ) ^ j ≤ (p : ℝ) ∧
            (p : ℝ) < (P : ℝ) * (1 + δ) ^ j * (1 + δ)),
          upperRough (m / p) ((P : ℝ) * (1 + δ) ^ j))
        = ∑ p ∈ A.filter (fun p : ℕ => (P : ℝ) * (1 + δ) ^ j ≤ (p : ℝ) ∧
            (p : ℝ) < (P : ℝ) * (1 + δ) ^ j * (1 + δ)),
          upperRough (m / p) ((P : ℝ) * (1 + δ) ^ j) := by
      intro j
      rw [hB_eq j]
    calc (∑ j ∈ Finset.range J,
          ∑ p ∈ A.filter (fun p : ℕ => (P : ℝ) * (1 + δ) ^ j ≤ (p : ℝ) ∧
            (p : ℝ) < (P : ℝ) * (1 + δ) ^ j * (1 + δ)),
            upperRough (m / p) (p : ℝ))
        - ∑ j ∈ Finset.range J,
            ∑ p ∈ m.primeFactors.filter (fun p : ℕ => B p ∧
                (P : ℝ) * (1 + δ) ^ j ≤ (p : ℝ) ∧
                (p : ℝ) < (P : ℝ) * (1 + δ) ^ j * (1 + δ)),
              upperRough (m / p) ((P : ℝ) * (1 + δ) ^ j)
        = (∑ j ∈ Finset.range J,
            ∑ p ∈ A.filter (fun p : ℕ => (P : ℝ) * (1 + δ) ^ j ≤ (p : ℝ) ∧
              (p : ℝ) < (P : ℝ) * (1 + δ) ^ j * (1 + δ)),
              upperRough (m / p) (p : ℝ))
          - ∑ j ∈ Finset.range J,
              ∑ p ∈ A.filter (fun p : ℕ => (P : ℝ) * (1 + δ) ^ j ≤ (p : ℝ) ∧
                (p : ℝ) < (P : ℝ) * (1 + δ) ^ j * (1 + δ)),
                upperRough (m / p) ((P : ℝ) * (1 + δ) ^ j) := by
          congr 1
          exact Finset.sum_congr rfl fun j _ => hSj j
      _ = ∑ j ∈ Finset.range J,
            ((∑ p ∈ A.filter (fun p : ℕ => (P : ℝ) * (1 + δ) ^ j ≤ (p : ℝ) ∧
                (p : ℝ) < (P : ℝ) * (1 + δ) ^ j * (1 + δ)),
                upperRough (m / p) (p : ℝ))
              - ∑ p ∈ A.filter (fun p : ℕ => (P : ℝ) * (1 + δ) ^ j ≤ (p : ℝ) ∧
                  (p : ℝ) < (P : ℝ) * (1 + δ) ^ j * (1 + δ)),
                  upperRough (m / p) ((P : ℝ) * (1 + δ) ^ j)) := by
          rw [Finset.sum_sub_distrib]
      _ = ∑ j ∈ Finset.range J,
            ∑ p ∈ A.filter (fun p : ℕ => (P : ℝ) * (1 + δ) ^ j ≤ (p : ℝ) ∧
              (p : ℝ) < (P : ℝ) * (1 + δ) ^ j * (1 + δ)),
              (upperRough (m / p) (p : ℝ) -
                upperRough (m / p) ((P : ℝ) * (1 + δ) ^ j)) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.sum_sub_distrib]
  have hterm : ∀ j ∈ Finset.range J,
      ∀ p ∈ A.filter (fun p : ℕ => (P : ℝ) * (1 + δ) ^ j ≤ (p : ℝ) ∧
        (p : ℝ) < (P : ℝ) * (1 + δ) ^ j * (1 + δ)),
      |upperRough (m / p) (p : ℝ) - upperRough (m / p) ((P : ℝ) * (1 + δ) ^ j)|
        ≤ ((Y.filter (fun z : ℕ × ℕ => z.1 = p)).card : ℝ) := by
    intro j hj p hp
    have hpA : p ∈ A := (Finset.mem_filter.mp hp).1
    have hpcond := (Finset.mem_filter.mp hp).2
    obtain ⟨hpw, hplt⟩ := hpcond
    have hp_mem_pf : p ∈ m.primeFactors := (Finset.mem_filter.mp hpA).1
    have hpPrime : p.Prime := (Nat.mem_primeFactors.mp hp_mem_pf).1
    have hpdvd : p ∣ m := (Nat.mem_primeFactors.mp hp_mem_pf).2.1
    have hpRle : (P : ℝ) ≤ (p : ℝ) := (hAprop p hpA).1
    have hp2P : p < 2 * P := by
      have := (hAprop p hpA).2
      exact_mod_cast this
    have hw1 : (1 : ℝ) ≤ (P : ℝ) * (1 + δ) ^ j := by
      have hpow1 : (1 : ℝ) ≤ (1 + δ) ^ j := one_le_pow₀ hr1
      calc (1 : ℝ) ≤ (P : ℝ) := by exact_mod_cast hP
        _ ≤ (P : ℝ) * (1 + δ) ^ j := le_mul_of_one_le_right hPpos.le hpow1
    have hwP : (P : ℝ) ≤ (P : ℝ) * (1 + δ) ^ j := by
      have hpow1 : (1 : ℝ) ≤ (1 + δ) ^ j := one_le_pow₀ hr1
      exact le_mul_of_one_le_right hPpos.le hpow1
    have hsub := s208b_upperRough_sub_le_card (r := m / p)
      (w := (P : ℝ) * (1 + δ) ^ j) (p := p) hw1 hpw
    have habs : |upperRough (m / p) (p : ℝ) -
        upperRough (m / p) ((P : ℝ) * (1 + δ) ^ j)|
        = upperRough (m / p) ((P : ℝ) * (1 + δ) ^ j) -
          upperRough (m / p) (p : ℝ) := by
      rw [abs_sub_comm]
      exact abs_of_nonneg hsub.1
    rw [habs]
    refine hsub.2.trans ?_
    let Q : Finset ℕ := (m / p).primeFactors.filter
      (fun q : ℕ => (P : ℝ) * (1 + δ) ^ j ≤ (q : ℝ) ∧ (q : ℝ) < (p : ℝ))
    have hcardQ : (Q.card : ℝ) ≤ ((Y.filter (fun z : ℕ × ℕ => z.1 = p)).card : ℝ) := by
      have himg : Q.image (fun q : ℕ => (p, q)) ⊆
          Y.filter (fun z : ℕ × ℕ => z.1 = p) := by
        intro z hz
        obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hz
        have hqpf : q ∈ (m / p).primeFactors := (Finset.mem_filter.mp hq).1
        have hqcond := (Finset.mem_filter.mp hq).2
        obtain ⟨hqPrime, hqdvd, -⟩ := Nat.mem_primeFactors.mp hqpf
        obtain ⟨hqw, hqp⟩ := hqcond
        have hqltp : q < p := by exact_mod_cast hqp
        have hPq : P ≤ q := by
          have hPR : (P : ℝ) ≤ (q : ℝ) := le_trans hwP hqw
          exact_mod_cast hPR
        have hprq : (p : ℝ) / (1 + δ) < (q : ℝ) := by
          have hpw' : (p : ℝ) < ((P : ℝ) * (1 + δ) ^ j) * (1 + δ) := by
            simpa [mul_assoc] using hplt
          calc (p : ℝ) / (1 + δ) < (P : ℝ) * (1 + δ) ^ j := by
                rw [div_lt_iff₀ hrpos]
                linarith
            _ ≤ (q : ℝ) := hqw
        have hpqX : (p, q) ∈ X := hXcov p q hpPrime hqPrime hPq hqltp hp2P hprq
        have hpqdvd : p * q ∣ m := by
          rw [← Nat.mul_div_cancel' hpdvd]
          exact mul_dvd_mul_left p hqdvd
        refine Finset.mem_filter.mpr ⟨?_, rfl⟩
        exact Finset.mem_filter.mpr ⟨hpqX, hpqdvd⟩
      calc (Q.card : ℝ) = ((Q.image (fun q : ℕ => (p, q))).card : ℝ) := by
            congr 1
            exact (Finset.card_image_of_injective Q (fun a b h => by simpa using congrArg Prod.snd h)).symm
        _ ≤ ((Y.filter (fun z : ℕ × ℕ => z.1 = p)).card : ℝ) := by
            exact_mod_cast Finset.card_le_card himg
    exact hcardQ
  have hfiber : ∑ p ∈ A, ((Y.filter (fun z : ℕ × ℕ => z.1 = p)).card : ℝ) ≤
      (Y.card : ℝ) := by
    have hrew : ∀ p ∈ A, ((Y.filter (fun z : ℕ × ℕ => z.1 = p)).card : ℝ) =
        ∑ z ∈ Y, (if z.1 = p then (1 : ℝ) else 0) := by
      intro p hp
      rw [Finset.card_eq_sum_ones, Finset.sum_filter]
      push_cast
      rfl
    calc ∑ p ∈ A, ((Y.filter (fun z : ℕ × ℕ => z.1 = p)).card : ℝ)
        = ∑ p ∈ A, ∑ z ∈ Y, (if z.1 = p then (1 : ℝ) else 0) :=
          Finset.sum_congr rfl hrew
      _ = ∑ z ∈ Y, ∑ p ∈ A, (if z.1 = p then (1 : ℝ) else 0) := Finset.sum_comm
      _ ≤ ∑ z ∈ Y, (1 : ℝ) := by
          refine Finset.sum_le_sum fun z hz => ?_
          by_cases hzA : z.1 ∈ A
          · rw [Finset.sum_eq_single z.1]
            · simp
            · intro p hp hnp
              have hne : z.1 ≠ p := Ne.symm hnp
              simp [hne]
            · intro hnot
              exact absurd hzA hnot
          · have h0 : ∀ p ∈ A, (if z.1 = p then (1 : ℝ) else 0) = 0 := by
              intro p hp
              have hne : z.1 ≠ p := fun h => hzA (h ▸ hp)
              simp [hne]
            rw [Finset.sum_eq_zero h0]
            norm_num
      _ = (Y.card : ℝ) := by simp
  calc |(∑ p ∈ m.primeFactors.filter B, upperRough (m / p) (p : ℝ))
        - ∑ j ∈ Finset.range J,
            ∑ p ∈ m.primeFactors.filter (fun p : ℕ => B p ∧
                (P : ℝ) * (1 + δ) ^ j ≤ (p : ℝ) ∧
                (p : ℝ) < (P : ℝ) * (1 + δ) ^ j * (1 + δ)),
              upperRough (m / p) ((P : ℝ) * (1 + δ) ^ j)|
      = |∑ j ∈ Finset.range J,
          ∑ p ∈ A.filter (fun p : ℕ => (P : ℝ) * (1 + δ) ^ j ≤ (p : ℝ) ∧
            (p : ℝ) < (P : ℝ) * (1 + δ) ^ j * (1 + δ)),
            (upperRough (m / p) (p : ℝ) -
              upperRough (m / p) ((P : ℝ) * (1 + δ) ^ j))| := by rw [hdiff]
    _ ≤ ∑ j ∈ Finset.range J,
          |∑ p ∈ A.filter (fun p : ℕ => (P : ℝ) * (1 + δ) ^ j ≤ (p : ℝ) ∧
            (p : ℝ) < (P : ℝ) * (1 + δ) ^ j * (1 + δ)),
            (upperRough (m / p) (p : ℝ) -
              upperRough (m / p) ((P : ℝ) * (1 + δ) ^ j))| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j ∈ Finset.range J,
          ∑ p ∈ A.filter (fun p : ℕ => (P : ℝ) * (1 + δ) ^ j ≤ (p : ℝ) ∧
            (p : ℝ) < (P : ℝ) * (1 + δ) ^ j * (1 + δ)),
            |upperRough (m / p) (p : ℝ) -
              upperRough (m / p) ((P : ℝ) * (1 + δ) ^ j)| := by
        refine Finset.sum_le_sum fun j hj => Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j ∈ Finset.range J,
          ∑ p ∈ A.filter (fun p : ℕ => (P : ℝ) * (1 + δ) ^ j ≤ (p : ℝ) ∧
            (p : ℝ) < (P : ℝ) * (1 + δ) ^ j * (1 + δ)),
            ((Y.filter (fun z : ℕ × ℕ => z.1 = p)).card : ℝ) := by
        refine Finset.sum_le_sum fun j hj => Finset.sum_le_sum fun p hp => hterm j hj p hp
    _ = ∑ p ∈ A, ((Y.filter (fun z : ℕ × ℕ => z.1 = p)).card : ℝ) := by
        rw [← s208b_geom_sum_partition hP hδ hJ A hAprop
          (fun p => ((Y.filter (fun z : ℕ × ℕ => z.1 = p)).card : ℝ))]
    _ ≤ (Y.card : ℝ) := hfiber
private theorem s208b_coupling_pointwise_le
    {ε : ℝ} {A1 x : ℝ} {P J : ℕ} (hP : 1 ≤ P)
    (hδpos : 0 < Real.log x ^ (-A1))
    (hJ : (2 : ℝ) ≤ (1 + Real.log x ^ (-A1)) ^ J)
    (a : ℝ → ℕ → ℝ) (c : ℝ → ℕ → ℕ → ℝ)
    (hc : ∀ x P k, c x P k = ∑ n ∈ k.divisors.filter (fun n : ℕ =>
          (n : ℝ) ≤ (x ^ (11 / 20 + ε)) ^ (1 / 2 + (2 * (1 / 16 - 1 / 10 ^ 5)) / 4 - 2 * ε)),
        a x n * ∑ p ∈ (k / n).primeFactors.filter (fun p : ℕ =>
            ((Real.exp (Real.log x ^ (9 / 10 : ℝ)) ≤ (p : ℝ) ∧
              (p : ℝ) < (x ^ (11 / 20 + ε)) ^ upperC1 ε) ∧
            (x ^ (11 / 20 + ε)) ^ ε ≤ (p : ℝ)) ∧ (P ≤ p ∧ p < 2 * P)),
          upperRough (k / n / p) (p : ℝ))
    (X : Finset (ℕ × ℕ))
    (hXcov : ∀ p q : ℕ, p.Prime → q.Prime → P ≤ q → q < p → p < 2 * P →
        (p : ℝ) / (1 + Real.log x ^ (-A1)) < (q : ℝ) → (p, q) ∈ X)
    (k : ℕ) (hk : 0 < k) :
    |c x P k - ∑ j ∈ Finset.range J,
        s208bDecoupled ε a A1 x P ((P : ℝ) * (1 + Real.log x ^ (-A1)) ^ j) k|
    ≤ ∑ n ∈ k.divisors.filter (fun n : ℕ =>
          (n : ℝ) ≤ (x ^ (11 / 20 + ε)) ^ (1 / 2 + (2 * (1 / 16 - 1 / 10 ^ 5)) / 4 - 2 * ε)),
        |a x n| * ((X.filter (fun p : ℕ × ℕ => p.1 * p.2 ∣ k / n)).card : ℝ) := by
  classical
  let Nf : Finset ℕ := k.divisors.filter (fun n : ℕ =>
    (n : ℝ) ≤ (x ^ (11 / 20 + ε)) ^ (1 / 2 + (2 * (1 / 16 - 1 / 10 ^ 5)) / 4 - 2 * ε))
  let Base : ℕ → Prop := fun p : ℕ =>
    ((Real.exp (Real.log x ^ (9 / 10 : ℝ)) ≤ (p : ℝ) ∧
      (p : ℝ) < (x ^ (11 / 20 + ε)) ^ upperC1 ε) ∧
    (x ^ (11 / 20 + ε)) ^ ε ≤ (p : ℝ)) ∧ (P ≤ p ∧ p < 2 * P)
  have hc_eq : c x P k =
      ∑ n ∈ Nf, a x n * ∑ p ∈ (k / n).primeFactors.filter Base,
        upperRough (k / n / p) (p : ℝ) := by
    simpa [Nf, Base] using hc x P k
  have hdec : ∀ j : ℕ,
      s208bDecoupled ε a A1 x P ((P : ℝ) * (1 + Real.log x ^ (-A1)) ^ j) k =
        ∑ n ∈ Nf, a x n *
          ∑ p ∈ (k / n).primeFactors.filter (fun p : ℕ =>
            Base p ∧ (P : ℝ) * (1 + Real.log x ^ (-A1)) ^ j ≤ (p : ℝ) ∧
              (p : ℝ) < (P : ℝ) * (1 + Real.log x ^ (-A1)) ^ j * (1 + Real.log x ^ (-A1))),
            upperRough (k / n / p) ((P : ℝ) * (1 + Real.log x ^ (-A1)) ^ j) := by
    intro j
    simp only [s208bDecoupled, Nf, Base]
  have hdiff :
      c x P k - ∑ j ∈ Finset.range J,
        s208bDecoupled ε a A1 x P ((P : ℝ) * (1 + Real.log x ^ (-A1)) ^ j) k
      = ∑ n ∈ Nf, a x n *
          ((∑ p ∈ (k / n).primeFactors.filter Base, upperRough (k / n / p) (p : ℝ))
            - ∑ j ∈ Finset.range J,
                ∑ p ∈ (k / n).primeFactors.filter (fun p : ℕ =>
                  Base p ∧ (P : ℝ) * (1 + Real.log x ^ (-A1)) ^ j ≤ (p : ℝ) ∧
                    (p : ℝ) < (P : ℝ) * (1 + Real.log x ^ (-A1)) ^ j * (1 + Real.log x ^ (-A1))),
                  upperRough (k / n / p) ((P : ℝ) * (1 + Real.log x ^ (-A1)) ^ j)) := by
    rw [hc_eq]
    simp_rw [hdec]
    rw [Finset.sum_comm]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun n hn => ?_
    rw [← Finset.mul_sum, mul_sub]
  have hper : ∀ n ∈ Nf,
      |(∑ p ∈ (k / n).primeFactors.filter Base, upperRough (k / n / p) (p : ℝ))
        - ∑ j ∈ Finset.range J,
            ∑ p ∈ (k / n).primeFactors.filter (fun p : ℕ =>
              Base p ∧ (P : ℝ) * (1 + Real.log x ^ (-A1)) ^ j ≤ (p : ℝ) ∧
                (p : ℝ) < (P : ℝ) * (1 + Real.log x ^ (-A1)) ^ j * (1 + Real.log x ^ (-A1))),
              upperRough (k / n / p) ((P : ℝ) * (1 + Real.log x ^ (-A1)) ^ j)|
      ≤ ((X.filter (fun p : ℕ × ℕ => p.1 * p.2 ∣ k / n)).card : ℝ) := by
    intro n hn
    have hndiv : n ∈ k.divisors := (Finset.mem_filter.mp hn).1
    have hndvd : n ∣ k := Nat.dvd_of_mem_divisors hndiv
    have hnpos : 0 < n := Nat.pos_of_dvd_of_pos hndvd hk
    have hmpos : 0 < k / n := Nat.div_pos (Nat.le_of_dvd hk hndvd) hnpos
    have hB : ∀ p, Base p → P ≤ p ∧ p < 2 * P := by
      intro p hp
      exact hp.2
    exact s208b_rough_diff_sum_le (P := P) (J := J) hP hδpos hJ
      (m := k / n) hmpos Base hB X (by
        intro p q hp hq hPq hqp hp2P hprq
        exact hXcov p q hp hq hPq hqp hp2P hprq)
  calc |c x P k - ∑ j ∈ Finset.range J,
        s208bDecoupled ε a A1 x P ((P : ℝ) * (1 + Real.log x ^ (-A1)) ^ j) k|
      = |∑ n ∈ Nf, a x n *
          ((∑ p ∈ (k / n).primeFactors.filter Base, upperRough (k / n / p) (p : ℝ))
            - ∑ j ∈ Finset.range J,
                ∑ p ∈ (k / n).primeFactors.filter (fun p : ℕ =>
                  Base p ∧ (P : ℝ) * (1 + Real.log x ^ (-A1)) ^ j ≤ (p : ℝ) ∧
                    (p : ℝ) < (P : ℝ) * (1 + Real.log x ^ (-A1)) ^ j * (1 + Real.log x ^ (-A1))),
                  upperRough (k / n / p) ((P : ℝ) * (1 + Real.log x ^ (-A1)) ^ j))| := by
        rw [hdiff]
    _ ≤ ∑ n ∈ Nf, |a x n *
          ((∑ p ∈ (k / n).primeFactors.filter Base, upperRough (k / n / p) (p : ℝ))
            - ∑ j ∈ Finset.range J,
                ∑ p ∈ (k / n).primeFactors.filter (fun p : ℕ =>
                  Base p ∧ (P : ℝ) * (1 + Real.log x ^ (-A1)) ^ j ≤ (p : ℝ) ∧
                    (p : ℝ) < (P : ℝ) * (1 + Real.log x ^ (-A1)) ^ j * (1 + Real.log x ^ (-A1))),
                  upperRough (k / n / p) ((P : ℝ) * (1 + Real.log x ^ (-A1)) ^ j))| :=
        Finset.abs_sum_le_sum_abs _ _
    _ = ∑ n ∈ Nf, |a x n| *
          |(∑ p ∈ (k / n).primeFactors.filter Base, upperRough (k / n / p) (p : ℝ))
            - ∑ j ∈ Finset.range J,
                ∑ p ∈ (k / n).primeFactors.filter (fun p : ℕ =>
                  Base p ∧ (P : ℝ) * (1 + Real.log x ^ (-A1)) ^ j ≤ (p : ℝ) ∧
                    (p : ℝ) < (P : ℝ) * (1 + Real.log x ^ (-A1)) ^ j * (1 + Real.log x ^ (-A1))),
                  upperRough (k / n / p) ((P : ℝ) * (1 + Real.log x ^ (-A1)) ^ j)| := by
        refine Finset.sum_congr rfl fun n hn => ?_
        rw [abs_mul]
    _ ≤ ∑ n ∈ Nf, |a x n| *
          ((X.filter (fun p : ℕ × ℕ => p.1 * p.2 ∣ k / n)).card : ℝ) := by
        refine Finset.sum_le_sum fun n hn => ?_
        exact mul_le_mul_of_nonneg_left (hper n hn) (abs_nonneg _)
    _ = ∑ n ∈ k.divisors.filter (fun n : ℕ =>
          (n : ℝ) ≤ (x ^ (11 / 20 + ε)) ^ (1 / 2 + (2 * (1 / 16 - 1 / 10 ^ 5)) / 4 - 2 * ε)),
        |a x n| * ((X.filter (fun p : ℕ × ℕ => p.1 * p.2 ∣ k / n)).card : ℝ) := by
        simp only [Nf]

private theorem s208b_dirPoly_rightInterval_eq
    {ε x : ℝ} (hx1 : 1 ≤ x) (hε0 : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8)
    {q : ℕ} (E : ℕ → ℝ) (t : ℝ) :
    Thm4.dirPoly (fun n : ℕ => if n ∈ rightInterval ε x then (E n : ℂ) else 0)
        1 3 (x ^ (11 / 20 + ε)) (1 : DirichletCharacter ℂ q) (Thm4.half t) =
      ∑ m ∈ rightInterval ε x, (E m : ℂ) *
        (1 : DirichletCharacter ℂ q) (m : ZMod q) /
          (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I) := by
  classical
  let Y : ℝ := x ^ (11 / 20 + ε)
  have hx0 : 0 < x := lt_of_lt_of_le zero_lt_one hx1
  have hYpos : 0 < Y := Real.rpow_pos_of_pos hx0 _
  have hsub : rightInterval ε x ⊆
      (Finset.range (⌊3 * Y⌋₊ + 1)).filter
        (fun n : ℕ => 1 * Y < n ∧ (n : ℝ) < 3 * Y) := by
    intro m hm
    have hmI := Finset.mem_Ioc.mp hm
    have hmfloor : ⌊Y⌋₊ < m := hmI.1
    have hmle2 : m ≤ ⌊2 * Y⌋₊ := hmI.2
    have hYlt : Y < (m : ℝ) := by
      have h := Nat.lt_floor_add_one Y
      have h' : (⌊Y⌋₊ : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast (show ⌊Y⌋₊ + 1 ≤ m by omega)
      linarith
    have hmleR : (m : ℝ) ≤ 2 * Y :=
      le_trans (by exact_mod_cast hmle2) (Nat.floor_le (by positivity))
    have hm3 : (m : ℝ) ≤ 3 * Y := by linarith
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, ?_, ?_⟩
    · exact Nat.lt_succ_of_le (Nat.le_floor hm3)
    · simpa [one_mul] using hYlt
    · linarith
  unfold Thm4.dirPoly
  have hzero : ∀ n ∈ (Finset.range (⌊3 * Y⌋₊ + 1)).filter
      (fun n : ℕ => 1 * Y < n ∧ (n : ℝ) < 3 * Y),
      n ∉ rightInterval ε x →
      (if n ∈ rightInterval ε x then (E n : ℂ) else 0) *
        (1 : DirichletCharacter ℂ q) (n : ZMod q) /
          (n : ℂ) ^ Thm4.half t = 0 := by
    intro n hn hnot
    simp [hnot]
  rw [← Finset.sum_subset hsub hzero]
  refine Finset.sum_congr rfl fun m hm => ?_
  simp [hm, Thm4.half]
private theorem s208b_dirPoly_translate_sum
    {ε x u : ℝ} {q : ℕ} (E : ℕ → ℝ) (S : Finset ℝ) :
    ∑ t ∈ S, ‖Thm4.dirPoly
        (fun n : ℕ => if n ∈ rightInterval ε x then (E n : ℂ) else 0)
        1 3 (x ^ (11 / 20 + ε)) (1 : DirichletCharacter ℂ q) (Thm4.half t)‖ ^ 2 =
      ∑ s ∈ S.image (fun t => t - u),
        ‖Thm4.dirPoly
          (fun n : ℕ => (if n ∈ rightInterval ε x then (E n : ℂ) else 0) *
            (n : ℂ) ^ (-((u : ℂ) * I)))
          1 3 (x ^ (11 / 20 + ε)) (1 : DirichletCharacter ℂ q) (Thm4.half s)‖ ^ 2 := by
  classical
  rw [Finset.sum_image (g := fun t : ℝ => t - u) (fun a _ b _ h => by linarith)]
  refine Finset.sum_congr rfl fun t ht => ?_
  have h := kept52_dirPoly_shift
    (fun n : ℕ => if n ∈ rightInterval ε x then (E n : ℂ) else 0)
    1 3 (x ^ (11 / 20 + ε)) (1 : DirichletCharacter ℂ q) (t - u) u
  have h' : Thm4.dirPoly (fun n : ℕ => if n ∈ rightInterval ε x then (E n : ℂ) else 0)
      1 3 (x ^ (11 / 20 + ε)) (1 : DirichletCharacter ℂ q) (Thm4.half t) =
    Thm4.dirPoly
      (fun n : ℕ => (fun n : ℕ => if n ∈ rightInterval ε x then (E n : ℂ) else 0) n *
        (n : ℂ) ^ (-((u : ℂ) * I)))
      1 3 (x ^ (11 / 20 + ε)) (1 : DirichletCharacter ℂ q) (Thm4.half (t - u)) := by
    simpa [sub_add_cancel] using h
  rw [h']
private theorem s208b_error_mvt_bound :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (ε x u v B : ℝ) (q : ℕ),
      (0 : ℝ) < ε → ε ≤ 1 / 10 ^ 8 →
      (2 : ℝ) ≤ x → 1 ≤ q → (q : ℝ) ≤ x →
      1 ≤ x ^ (11 / 20 + ε) → x ^ (11 / 20 + ε) ≤ x →
      u ≤ v → v - u ≤ x ^ (11 / 20 + ε) / (q * sieveQ ε x) →
      1 ≤ sieveQ ε x →
      ∀ (E : ℕ → ℝ) (S : Finset ℝ), (∀ t ∈ S, u ≤ t ∧ t ≤ v) →
      (∀ t ∈ S, ∀ t' ∈ S, t ≠ t' → 1 ≤ |t - t'|) →
      (∑ n ∈ (Finset.range (⌊3 * (x ^ (11 / 20 + ε))⌋₊ + 1)).filter
        (fun n : ℕ => 1 * (x ^ (11 / 20 + ε)) < n ∧
          (n : ℝ) < 3 * (x ^ (11 / 20 + ε))),
        (E n) ^ 2 / (n : ℝ) ≤ B) →
      ∑ t ∈ S,
        ‖∑ m ∈ rightInterval ε x, (E m : ℂ) *
          (1 : DirichletCharacter ℂ q) (m : ZMod q) /
            (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 ≤
        C * Real.log x * ((q : ℝ) * max 2 (v - u) + x ^ (11 / 20 + ε)) * B := by
  classical
  obtain ⟨C0, hC0⟩ := kept52_mvt_lemma1 1 3 (by norm_num) (by norm_num)
  let C0' : ℝ := max C0 0
  have hC0'nn : 0 ≤ C0' := le_max_right _ _
  refine ⟨C0', hC0'nn, ?_⟩
  intro ε x u v B q hε0 hε8 hx2 hq1 hqx hY1 hYx huv hlen hQ1 E S hS hsp hEbound
  let Y : ℝ := x ^ (11 / 20 + ε)
  let T : ℝ := max 2 (v - u)
  have hx1 : 1 ≤ x := by linarith
  have hx0 : 0 < x := by linarith
  have hYpos : 0 < Y := Real.rpow_pos_of_pos hx0 _
  have hYle : Y ≤ x := hYx
  have hQpos : 1 ≤ (sieveQ ε x : ℝ) := by exact_mod_cast hQ1
  have hqpos : (0 : ℝ) < q := by
    have hq1R : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq1
    linarith
  have hT2 : 2 ≤ T := by dsimp [T]; exact le_max_left _ _
  have hTle : T ≤ x := by
    dsimp [T]
    refine max_le (by linarith) ?_
    have hqQ1 : 1 ≤ (q : ℝ) * (sieveQ ε x : ℝ) := by
      have hq1R : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq1
      have hQ1R : (1 : ℝ) ≤ (sieveQ ε x : ℝ) := by exact_mod_cast hQ1
      nlinarith [hq1R, hQ1R]
    have hqQpos : 0 < (q : ℝ) * (sieveQ ε x : ℝ) := by positivity
    have hdiv : Y / ((q : ℝ) * (sieveQ ε x : ℝ)) ≤ Y := by
      rw [div_le_iff₀ hqQpos]
      nlinarith [hqQ1, hYpos]
    exact le_trans hlen (le_trans hdiv hYle)
  let S' : Finset ℝ := S.image (fun t => t - u)
  have hS'abs : ∀ s ∈ S', |s| ≤ T := by
    intro s hs
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hs
    have htS := hS t ht
    have hsnonneg : 0 ≤ t - u := by linarith [htS.1]
    have hsle : t - u ≤ v - u := by linarith [htS.2]
    rw [abs_of_nonneg hsnonneg]
    exact le_trans hsle (le_max_right 2 (v - u))
  have hS'sp : ∀ s ∈ S', ∀ s' ∈ S', s ≠ s' → 1 ≤ |s - s'| := by
    intro s hs s' hs' hne
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hs
    obtain ⟨t', ht', rfl⟩ := Finset.mem_image.mp hs'
    have htt : t ≠ t' := by intro h; apply hne; rw [h]
    have hsubeq : (t - u) - (t' - u) = t - t' := by ring
    rw [hsubeq]
    exact hsp t ht t' ht' htt
  have hE_nonneg : 0 ≤ ∑ n ∈ (Finset.range (⌊3 * Y⌋₊ + 1)).filter
        (fun n : ℕ => 1 * Y < n ∧ (n : ℝ) < 3 * Y),
        (E n) ^ 2 / (n : ℝ) := by
    refine Finset.sum_nonneg fun n hn => ?_
    have hnmem := Finset.mem_filter.mp hn
    have hnpos : (0 : ℝ) < n := by
      have := hnmem.2.1
      linarith [hYpos]
    exact div_nonneg (sq_nonneg _) hnpos.le
  have hB_nonneg : 0 ≤ B := le_trans hE_nonneg (by simpa [Y] using hEbound)
  let a : ℕ → ℂ := fun n =>
    (if n ∈ rightInterval ε x then (E n : ℂ) else 0) * (n : ℂ) ^ (-((u : ℂ) * I))
  have hqpos0 : (0 : ℝ) < q := by
    have hq1R : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq1
    linarith
  have hkey0 := hC0 x T Y q hx2 hq1 hqx hT2 hTle (by linarith [hY1]) hYle
    S' hS'abs hS'sp a
  have hkey : ∑ s ∈ S', ‖Thm4.dirPoly a 1 3 Y
        (1 : DirichletCharacter ℂ q) (Thm4.half s)‖ ^ 2 ≤
      C0' * Real.log x * ((q : ℝ) * T + Y) *
        ∑ n ∈ (Finset.range (⌊3 * Y⌋₊ + 1)).filter
          (fun n : ℕ => 1 * Y < n ∧ (n : ℝ) < 3 * Y), ‖a n‖ ^ 2 / (n : ℝ) := by
    by_cases hnn : 0 ≤ C0
    · have hEq : C0' = C0 := max_eq_left hnn
      simpa [hEq] using hkey0
    · push_neg at hnn
      have hEq : C0' = 0 := max_eq_right hnn.le
      have hfacnn : 0 ≤ Real.log x * ((q : ℝ) * T + Y) := by
        have hlog : 0 ≤ Real.log x := Real.log_nonneg hx1
        have hT0 : 0 ≤ T := by linarith [hT2]
        have hsum : 0 ≤ (q : ℝ) * T + Y :=
          add_nonneg (mul_nonneg hqpos.le hT0) hYpos.le
        exact mul_nonneg hlog hsum
      have henergy_nn : 0 ≤ ∑ n ∈ (Finset.range (⌊3 * Y⌋₊ + 1)).filter
          (fun n : ℕ => 1 * Y < n ∧ (n : ℝ) < 3 * Y), ‖a n‖ ^ 2 / (n : ℝ) := by
        refine Finset.sum_nonneg fun n hn => div_nonneg (sq_nonneg _) (Nat.cast_nonneg n)
      have hRHSle : C0 * Real.log x * ((q : ℝ) * T + Y) *
          (∑ n ∈ (Finset.range (⌊3 * Y⌋₊ + 1)).filter
            (fun n : ℕ => 1 * Y < n ∧ (n : ℝ) < 3 * Y), ‖a n‖ ^ 2 / (n : ℝ)) ≤ 0 := by
        have h1 : C0 * (Real.log x * ((q : ℝ) * T + Y)) ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg hnn.le hfacnn
        have h2 := mul_nonpos_of_nonpos_of_nonneg h1 henergy_nn
        calc C0 * Real.log x * ((q : ℝ) * T + Y) *
              (∑ n ∈ (Finset.range (⌊3 * Y⌋₊ + 1)).filter
                (fun n : ℕ => 1 * Y < n ∧ (n : ℝ) < 3 * Y), ‖a n‖ ^ 2 / (n : ℝ))
            = (C0 * (Real.log x * ((q : ℝ) * T + Y))) *
              (∑ n ∈ (Finset.range (⌊3 * Y⌋₊ + 1)).filter
                (fun n : ℕ => 1 * Y < n ∧ (n : ℝ) < 3 * Y), ‖a n‖ ^ 2 / (n : ℝ)) := by ring
          _ ≤ 0 := h2
      have hLHSnn : 0 ≤ ∑ s ∈ S', ‖Thm4.dirPoly a 1 3 Y
          (1 : DirichletCharacter ℂ q) (Thm4.half s)‖ ^ 2 :=
        Finset.sum_nonneg fun s hs => sq_nonneg _
      have hLHS0 : ∑ s ∈ S', ‖Thm4.dirPoly a 1 3 Y
          (1 : DirichletCharacter ℂ q) (Thm4.half s)‖ ^ 2 = 0 := by
        linarith
      rw [hLHS0, hEq]
      simp
  have hshift := s208b_dirPoly_translate_sum (ε := ε) (x := x) (u := u) (q := q) E S
  have hmain : ∑ t ∈ S,
        ‖∑ m ∈ rightInterval ε x, (E m : ℂ) *
          (1 : DirichletCharacter ℂ q) (m : ZMod q) /
            (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 =
      ∑ s ∈ S', ‖Thm4.dirPoly a 1 3 Y
        (1 : DirichletCharacter ℂ q) (Thm4.half s)‖ ^ 2 := by
    have h1 : ∑ t ∈ S,
        ‖∑ m ∈ rightInterval ε x, (E m : ℂ) *
          (1 : DirichletCharacter ℂ q) (m : ZMod q) /
            (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 =
        ∑ t ∈ S, ‖Thm4.dirPoly
          (fun n : ℕ => if n ∈ rightInterval ε x then (E n : ℂ) else 0)
          1 3 Y (1 : DirichletCharacter ℂ q) (Thm4.half t)‖ ^ 2 := by
      refine Finset.sum_congr rfl fun t ht => ?_
      dsimp only [Y]
      rw [s208b_dirPoly_rightInterval_eq (ε := ε) (x := x) (q := q) hx1 hε0 hε8 E t]
    rw [h1]
    have htr := s208b_dirPoly_translate_sum (ε := ε) (x := x) (u := u) (q := q) E S
    simpa [Y, S', a, ite_mul, zero_mul] using htr
  have henergy : ∑ n ∈ (Finset.range (⌊3 * Y⌋₊ + 1)).filter
        (fun n : ℕ => 1 * Y < n ∧ (n : ℝ) < 3 * Y), ‖a n‖ ^ 2 / (n : ℝ) ≤ B := by
    have hsub : rightInterval ε x ⊆
        (Finset.range (⌊3 * Y⌋₊ + 1)).filter
          (fun n : ℕ => 1 * Y < n ∧ (n : ℝ) < 3 * Y) := by
      intro m hm
      have hmI := Finset.mem_Ioc.mp hm
      have hmfloor : ⌊Y⌋₊ < m := hmI.1
      have hmle2 : m ≤ ⌊2 * Y⌋₊ := hmI.2
      have hYlt : Y < (m : ℝ) := by
        have h := Nat.lt_floor_add_one Y
        have h' : (⌊Y⌋₊ : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast (show ⌊Y⌋₊ + 1 ≤ m by omega)
        linarith
      have hmleR : (m : ℝ) ≤ 2 * Y :=
        le_trans (by exact_mod_cast hmle2) (Nat.floor_le (by positivity))
      have hm3 : (m : ℝ) ≤ 3 * Y := by linarith
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, ?_, ?_⟩
      · exact Nat.lt_succ_of_le (Nat.le_floor hm3)
      · simpa [one_mul] using hYlt
      · linarith
    have hpoint : ∀ n ∈ (Finset.range (⌊3 * Y⌋₊ + 1)).filter
        (fun n : ℕ => 1 * Y < n ∧ (n : ℝ) < 3 * Y),
        ‖a n‖ ^ 2 / (n : ℝ) = if n ∈ rightInterval ε x then (E n) ^ 2 / (n : ℝ) else 0 := by
      intro n hn
      have hnpos : 0 < n := by
        have := (Finset.mem_filter.mp hn).2.1
        have : (0 : ℝ) < n := by linarith [hYpos]
        exact_mod_cast this
      by_cases hmem : n ∈ rightInterval ε x
      · simp only [a, if_pos hmem]
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
          Complex.norm_natCast_cpow_of_pos hnpos]
        have hre : (-((u : ℂ) * I)).re = 0 := by simp
        rw [hre, Real.rpow_zero, mul_one]
        simp [sq_abs]
      · simp [a, hmem]
    calc ∑ n ∈ (Finset.range (⌊3 * Y⌋₊ + 1)).filter
          (fun n : ℕ => 1 * Y < n ∧ (n : ℝ) < 3 * Y), ‖a n‖ ^ 2 / (n : ℝ)
        = ∑ n ∈ (Finset.range (⌊3 * Y⌋₊ + 1)).filter
            (fun n : ℕ => 1 * Y < n ∧ (n : ℝ) < 3 * Y),
            (if n ∈ rightInterval ε x then (E n) ^ 2 / (n : ℝ) else 0) :=
          Finset.sum_congr rfl hpoint
      _ = ∑ n ∈ rightInterval ε x, (E n) ^ 2 / (n : ℝ) := by
          rw [Finset.sum_ite_mem]
          congr 1
          ext n
          simp only [Finset.mem_inter]
          constructor
          · rintro ⟨_, hmem⟩; exact hmem
          · intro hmem; exact ⟨hsub hmem, hmem⟩
      _ ≤ ∑ n ∈ (Finset.range (⌊3 * Y⌋₊ + 1)).filter
            (fun n : ℕ => 1 * Y < n ∧ (n : ℝ) < 3 * Y), (E n) ^ 2 / (n : ℝ) := by
          refine Finset.sum_le_sum_of_subset_of_nonneg hsub ?_
          intro n hn hnot
          exact div_nonneg (sq_nonneg _) (Nat.cast_nonneg n)
      _ ≤ B := by simpa [Y] using hEbound
  rw [hmain]
  have hstep : ∑ s ∈ S', ‖Thm4.dirPoly a 1 3 Y
        (1 : DirichletCharacter ℂ q) (Thm4.half s)‖ ^ 2 ≤
      C0' * Real.log x * ((q : ℝ) * T + Y) * B := by
    refine hkey.trans ?_
    have hfac : 0 ≤ C0' * Real.log x * ((q : ℝ) * T + Y) := by
      have hlog : 0 ≤ Real.log x := Real.log_nonneg hx1
      have hT0 : 0 ≤ T := by linarith [hT2]
      have hsum : 0 ≤ (q : ℝ) * T + Y :=
        add_nonneg (mul_nonneg hqpos.le hT0) hYpos.le
      exact mul_nonneg (mul_nonneg hC0'nn hlog) hsum
    exact mul_le_mul_of_nonneg_left henergy hfac
  exact hstep
private theorem s208b_eventual_aux
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) {A1 : ℝ} (hA1 : 0 < A1) :
    ∃ C : ℝ, 2 ≤ C ∧ ∀ x : ℝ, C ≤ x →
      (1 : ℝ) ≤ Real.log x ∧
      Real.log x ^ (-A1) ≤ 1 / 4 ∧
      (1 : ℝ) ≤ x ^ (11 / 20 + ε) ∧ x ^ (11 / 20 + ε) ≤ x ∧
      1 ≤ sieveQ ε x ∧ ((sieveQ ε x : ℕ) : ℝ) ≤ x ^ (11 / 20 + ε) ∧
      ∀ P : ℕ,
        (x ^ (11 / 20 + ε)) ^ ε < 2 * (P : ℝ) →
        (P : ℝ) ≤ (x ^ (11 / 20 + ε)) ^ upperC1 ε →
        (4 : ℝ) ≤ (P : ℝ) ∧
        1 ≤ (P : ℝ) * (Real.log x ^ (-A1)) ∧
        (P : ℝ) ≤ x ∧
        (1 + Real.log (2 * (P : ℝ))) ≤ 4 * Real.log x ∧
        (1 + Real.log ((⌊3 * (x ^ (11 / 20 + ε))⌋₊ : ℕ) : ℝ)) ≤ 5 * Real.log x := by
  classical
  let θ : ℝ := 11 / 20 + ε
  let c2 : ℝ := 1 / 16 - 1 / 10 ^ 5
  let c3 : ℝ := θ * c2
  have hθ0 : 0 < θ := by dsimp [θ]; linarith
  have hθ1 : θ ≤ 1 := by dsimp [θ]; linarith
  have hc20 : 0 < c2 := by dsimp [c2]; norm_num
  have hc30 : 0 < c3 := mul_pos hθ0 hc20
  have hc21 : c2 ≤ 1 := by dsimp [c2]; norm_num
  have hc31 : c3 ≤ 1 := by
    dsimp [c3, θ, c2]; nlinarith
  have hθε : 0 < θ * ε := mul_pos hθ0 hε
  have hhalf : 0 < θ * ε / 2 := by positivity
  have hlittle := (isLittleO_log_rpow_rpow_atTop A1 hhalf).bound
    (by norm_num : (0 : ℝ) < 1 / 2)
  have hA1top : Filter.Tendsto (fun x : ℝ => Real.log x ^ A1) Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop hA1).comp Real.tendsto_log_atTop
  have hAll : ∀ᶠ x : ℝ in Filter.atTop,
      (2 : ℝ) ≤ x ∧ (1 : ℝ) ≤ Real.log x ∧ (4 : ℝ) ≤ Real.log x ^ A1 ∧
      ‖Real.log x ^ A1‖ ≤ (1 / 2) * ‖x ^ (θ * ε / 2)‖ ∧
      (8 : ℝ) ≤ x ^ (θ * ε) ∧ (4 : ℝ) ≤ x ^ c3 := by
    filter_upwards [Filter.eventually_ge_atTop (2 : ℝ),
      Real.tendsto_log_atTop.eventually_ge_atTop (1 : ℝ),
      hA1top.eventually_ge_atTop (4 : ℝ), hlittle,
      (tendsto_rpow_atTop hθε).eventually_ge_atTop (8 : ℝ),
      (tendsto_rpow_atTop hc30).eventually_ge_atTop (4 : ℝ)] with x hx2 hlog1 hLA hlit hxθε hxc3
    exact ⟨hx2, hlog1, hLA, hlit, hxθε, hxc3⟩
  obtain ⟨C0, hC0⟩ := Filter.eventually_atTop.mp hAll
  refine ⟨max C0 2, le_max_right _ _, ?_⟩
  intro x hx
  have hxC0 : C0 ≤ x := (le_max_left C0 2).trans hx
  have hx2 : (2 : ℝ) ≤ x := (le_max_right C0 2).trans hx
  obtain ⟨hx2', hlog1, hLA4, hlit, hxθε, hxc3⟩ := hC0 x hxC0
  have hx0 : 0 < x := by linarith
  have hlogpos : 0 < Real.log x := by linarith
  have hL4_inv : Real.log x ^ (-A1) ≤ 1 / 4 := by
    rw [Real.rpow_neg hlogpos.le]
    have h := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 4) hLA4
    simpa [one_div] using h
  have hY1 : (1 : ℝ) ≤ x ^ θ := Real.one_le_rpow (by linarith) hθ0.le
  have hYx : x ^ θ ≤ x := by
    calc x ^ θ ≤ x ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) hθ1
      _ = x := Real.rpow_one x
  have hnum : ((x ^ θ) ^ (2 * c2)) ^ (1 / 2 : ℝ) = x ^ c3 := by
    have hE0 : 0 ≤ x ^ θ := (Real.rpow_pos_of_pos hx0 θ).le
    rw [← Real.rpow_mul hE0 (2 * c2) (1 / 2)]
    rw [show 2 * c2 * (1 / 2 : ℝ) = c2 by ring]
    exact (Real.rpow_mul hx0.le θ c2).symm
  have hSQ1 : 1 ≤ sieveQ ε x := by
    unfold sieveQ
    change 1 ≤ ⌊((x ^ θ) ^ (2 * c2)) ^ (1 / 2 : ℝ) / 2⌋₊
    rw [hnum]
    apply Nat.le_floor
    rw [Nat.cast_one]
    have hxc3' : (4 : ℝ) ≤ x ^ c3 := hxc3
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 2)]
    linarith
  have hSQx : ((sieveQ ε x : ℕ) : ℝ) ≤ x ^ θ := by
    unfold sieveQ
    change ((⌊((x ^ θ) ^ (2 * c2)) ^ (1 / 2 : ℝ) / 2⌋₊ : ℕ) : ℝ) ≤ x ^ θ
    rw [hnum]
    have hc3θ : c3 ≤ θ := by
      dsimp [c3]; nlinarith [hc21, hc20, hθ0]
    have hle_arg : x ^ c3 / 2 ≤ x ^ θ := by
      have hxc3x : x ^ c3 ≤ x ^ θ :=
        Real.rpow_le_rpow_of_exponent_le (by linarith) hc3θ
      linarith [Real.rpow_pos_of_pos hx0 c3, Real.rpow_pos_of_pos hx0 θ]
    have harg0 : 0 ≤ x ^ c3 / 2 :=
      div_nonneg (Real.rpow_pos_of_pos hx0 c3).le (by norm_num)
    exact (Nat.floor_le harg0).trans hle_arg
  refine ⟨hlog1, hL4_inv, by simpa [θ] using hY1, by simpa [θ] using hYx, hSQ1, hSQx, ?_⟩
  intro P hP1 hP2
  have hP4 : (4 : ℝ) ≤ (P : ℝ) := by
    have hYε : (x ^ θ) ^ ε = x ^ (θ * ε) := by
      rw [← Real.rpow_mul hx0.le θ ε]
    have h2P : x ^ (θ * ε) < 2 * (P : ℝ) := by simpa [hYε, θ] using hP1
    linarith
  have hPδ : 1 ≤ (P : ℝ) * (Real.log x ^ (-A1)) := by
    have hlit' : Real.log x ^ A1 ≤ (1 / 2) * x ^ (θ * ε / 2) := by
      have h0 := hlit
      rw [Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_pos (Real.rpow_pos_of_pos hlogpos A1),
        abs_of_pos (Real.rpow_pos_of_pos hx0 (θ * ε / 2))] at h0
      exact h0
    have hxhalf_le : x ^ (θ * ε / 2) ≤ x ^ (θ * ε) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
    have hYε : (x ^ θ) ^ ε = x ^ (θ * ε) := by
      rw [← Real.rpow_mul hx0.le θ ε]
    have h2P : x ^ (θ * ε) < 2 * (P : ℝ) := by simpa [hYε, θ] using hP1
    have hLAle : Real.log x ^ A1 ≤ (P : ℝ) := by nlinarith [hlit', hxhalf_le, h2P]
    have hpos : 0 < Real.log x ^ A1 := Real.rpow_pos_of_pos hlogpos A1
    rw [Real.rpow_neg hlogpos.le, ← div_eq_mul_inv, le_div_iff₀ hpos]
    linarith
  have hPx : (P : ℝ) ≤ x := by
    have hP2' : (P : ℝ) ≤ (x ^ θ) ^ upperC1 ε := by simpa [θ] using hP2
    have hc1nonneg : 0 ≤ upperC1 ε := by
      unfold upperC1
      have : ε ≤ 1 / 10 ^ 8 := hε8
      norm_num
      nlinarith
    have hc1le : upperC1 ε ≤ 1 := by
      unfold upperC1
      have : 0 < ε := hε
      norm_num
      nlinarith
    calc (P : ℝ) ≤ (x ^ θ) ^ upperC1 ε := hP2'
      _ ≤ x ^ upperC1 ε := Real.rpow_le_rpow (Real.rpow_pos_of_pos hx0 θ).le hYx hc1nonneg
      _ ≤ x ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) hc1le
      _ = x := Real.rpow_one x
  have hlogP : (1 + Real.log (2 * (P : ℝ))) ≤ 4 * Real.log x := by
    have h2Px : 2 * (P : ℝ) ≤ 2 * x := by linarith
    have hposP : (0 : ℝ) < 2 * (P : ℝ) := by linarith
    have h1 : Real.log (2 * (P : ℝ)) ≤ Real.log (2 * x) :=
      Real.log_le_log hposP h2Px
    have h2x : Real.log (2 * x) = Real.log 2 + Real.log x :=
      Real.log_mul (by norm_num) hx0.ne'
    have hlog2 : Real.log 2 ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (x := 2) (by norm_num)
      norm_num at this; exact this
    linarith
  have hlogN : (1 + Real.log ((⌊3 * (x ^ (11 / 20 + ε))⌋₊ : ℕ) : ℝ)) ≤ 5 * Real.log x := by
    have hNpos : (0 : ℝ) < ((⌊3 * (x ^ (11 / 20 + ε))⌋₊ : ℕ) : ℝ) := by
      have hY1' : (1 : ℝ) ≤ x ^ θ := hY1
      have hfloor : 1 ≤ ⌊3 * x ^ θ⌋₊ := by
        apply Nat.le_floor
        have h3 : (1 : ℝ) ≤ 3 * x ^ θ := by linarith
        simpa [θ] using h3
      exact_mod_cast (show 0 < ⌊3 * x ^ θ⌋₊ by omega)
    have hNle : ((⌊3 * (x ^ (11 / 20 + ε))⌋₊ : ℕ) : ℝ) ≤ 3 * x ^ θ := by
      have h := Nat.floor_le (show (0 : ℝ) ≤ 3 * x ^ θ by
        exact mul_nonneg (by norm_num) (Real.rpow_pos_of_pos hx0 θ).le)
      simpa [θ] using h
    have hNle3x : ((⌊3 * (x ^ (11 / 20 + ε))⌋₊ : ℕ) : ℝ) ≤ 3 * x := by
      have := hNle
      have h3Y : 3 * x ^ θ ≤ 3 * x := by linarith
      linarith
    have h1 : Real.log ((⌊3 * (x ^ (11 / 20 + ε))⌋₊ : ℕ) : ℝ) ≤ Real.log (3 * x) :=
      Real.log_le_log hNpos hNle3x
    have h3x : Real.log (3 * x) = Real.log 3 + Real.log x :=
      Real.log_mul (by norm_num) hx0.ne'
    have hlog3 : Real.log 3 ≤ 2 := by
      have h := Real.log_le_sub_one_of_pos (x := 3) (by norm_num)
      norm_num at h; exact h
    linarith
  exact ⟨hP4, hPδ, hPx, hlogP, hlogN⟩
/-- LEAF: P0069 pages 49 and 50, the step left implicit between the block h_m, where
psi(n1, p1) couples n1 to the block prime p1, and the products N M of Lemma 32: cut
P <= p1 < 2P into subblocks w <= p1 < w (1 + L^(-A1)) and replace psi(n1, p1) by psi(n1, w).
The difference lives on integers with two prime factors in one subblock; its mean square is
bounded by Lemma 1, display 3.3 of page 11. The subblock terms are bounded by HD and summed by
the triangle inequality. Given HD for every decoupled subblock coefficient, the conclusion is
the one interval bound for the block coefficient c. CONDITIONAL on the cited Lemma 9.
Class MEDIUM. -/
theorem s208b_leaf_decouple (h4 : Thm4.Theorem4Paper) (h9 : MeanValue132.Lemma9)
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) (a : ℝ → ℕ → ℝ) {B : ℝ}
    (ha : ∃ C : ℝ, ∀ x n, |a x n| ≤ C * ((n.divisors.card : ℕ) : ℝ) ^ B)
    (c : ℝ → ℕ → ℕ → ℝ)
    (hc : ∀ x P k, c x P k = ∑ n ∈ k.divisors.filter (fun n : ℕ =>
          (n : ℝ) ≤ (x ^ (11 / 20 + ε)) ^ (1 / 2 + (2 * (1 / 16 - 1 / 10 ^ 5)) / 4 - 2 * ε)),
        a x n * ∑ p ∈ (k / n).primeFactors.filter (fun p : ℕ =>
            ((Real.exp (Real.log x ^ (9 / 10 : ℝ)) ≤ (p : ℝ) ∧
              (p : ℝ) < (x ^ (11 / 20 + ε)) ^ upperC1 ε) ∧
            (x ^ (11 / 20 + ε)) ^ ε ≤ (p : ℝ)) ∧ (P ≤ p ∧ p < 2 * P)),
          upperRough (k / n / p) (p : ℝ))
    (HD : ∀ A1 : ℝ, 0 < A1 → ∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ P : ℕ,
      (x ^ (11 / 20 + ε)) ^ ε < 2 * (P : ℝ) →
      (P : ℝ) ≤ (x ^ (11 / 20 + ε)) ^ upperC1 ε →
      ∀ w : ℝ, (P : ℝ) ≤ w → w ≤ 2 * (P : ℝ) → ∀ q : ℕ, 1 ≤ q → q ≤ sieveQ ε x →
      ∀ u v : ℝ, u ≤ v → v - u ≤ x ^ (11 / 20 + ε) / (q * sieveQ ε x) →
      ((Real.exp (Real.log x ^ (1 / 3 : ℝ)) ≤ u ∧ v ≤ x ^ (11 / 20 + ε)) ∨
        (-x ^ (11 / 20 + ε) ≤ u ∧ v ≤ -Real.exp (Real.log x ^ (1 / 3 : ℝ)))) →
      ∀ S : Finset ℝ, (∀ t ∈ S, u ≤ t ∧ t ≤ v) →
        (∀ t ∈ S, ∀ t' ∈ S, t ≠ t' → 1 ≤ |t - t'|) →
        ∑ t ∈ S, ‖∑ m ∈ rightInterval ε x, (s208bDecoupled ε a A1 x P w m : ℂ) *
            (1 : DirichletCharacter ℂ q) (m : ZMod q) /
              (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 ≤
          C * x ^ (11 / 20 + ε) * Real.log x ^ (-A)) :
    ∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ P : ℕ,
      (x ^ (11 / 20 + ε)) ^ ε < 2 * (P : ℝ) →
      (P : ℝ) ≤ (x ^ (11 / 20 + ε)) ^ upperC1 ε → ∀ q : ℕ, 1 ≤ q → q ≤ sieveQ ε x →
      ∀ u v : ℝ, u ≤ v → v - u ≤ x ^ (11 / 20 + ε) / (q * sieveQ ε x) →
      ((Real.exp (Real.log x ^ (1 / 3 : ℝ)) ≤ u ∧ v ≤ x ^ (11 / 20 + ε)) ∨
        (-x ^ (11 / 20 + ε) ≤ u ∧ v ≤ -Real.exp (Real.log x ^ (1 / 3 : ℝ)))) →
      ∀ S : Finset ℝ, (∀ t ∈ S, u ≤ t ∧ t ≤ v) →
        (∀ t ∈ S, ∀ t' ∈ S, t ≠ t' → 1 ≤ |t - t'|) →
        ∑ t ∈ S, ‖∑ m ∈ rightInterval ε x, (c x P m : ℂ) *
            (1 : DirichletCharacter ℂ q) (m : ZMod q) /
              (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 ≤
          C * x ^ (11 / 20 + ε) * Real.log x ^ (-A) := by
  intro A hA
  obtain ⟨Kerr, Cerr, hKerr0, hCerr0, hErr⟩ := s208b_error_energy_le_uniform a ha
  let A1 : ℝ := A + Kerr + 20
  have hA1pos : 0 < A1 := by dsimp [A1]; linarith
  let Ap : ℝ := A + 2 * A1 + 10
  have hAppos : 0 < Ap := by dsimp [Ap]; nlinarith [hA, hA1pos]
  obtain ⟨CA, hHD⟩ := HD A1 hA1pos Ap hAppos
  obtain ⟨Cgrid, hCgrid2, hGrid⟩ := s208b_eventual_aux hε hε8 hA1pos
  obtain ⟨Cmvt0, hCmvt0nonneg, hMvt⟩ := s208b_error_mvt_bound
  let Cen : ℝ := Cerr * 16 * (5 : ℝ) ^ (Kerr + 2)
  have hCen0 : 0 ≤ Cen := by
    dsimp [Cen]
    have h5 : 0 ≤ (5 : ℝ) ^ (Kerr + 2) := Real.rpow_nonneg (by norm_num) _
    exact mul_nonneg (mul_nonneg hCerr0 (by norm_num)) h5
  let CDec : ℝ := max CA 0
  have hCDec0 : 0 ≤ CDec := le_max_right _ _
  let Cfin : ℝ := max (36 * CDec + 8 * Cmvt0 * Cen) 1
  have hCfin0 : 0 ≤ Cfin := le_trans (by norm_num) (le_max_right _ _)
  let Cbig : ℝ := max Cgrid (max CA Cfin)
  have hCfinle : Cfin ≤ Cbig := le_trans (le_max_right CA Cfin) (le_max_right Cgrid (max CA Cfin))
  refine ⟨Cbig, ?_⟩
  intro x hx P hP1 hP2 q hq1 hqQ u v huv hlen hrange S hS hsp
  have hxGrid : Cgrid ≤ x := (le_max_left _ _).trans hx
  have hxCA : CA ≤ x :=
    (le_trans (le_max_left CA Cfin) (le_max_right Cgrid (max CA Cfin))).trans hx
  obtain ⟨hL1, hδ4, hY1, hYx, hSQ1, hSQY, hPall⟩ := hGrid x hxGrid
  obtain ⟨hP4, hPδ, hPx, hlogP, hlogN⟩ := hPall P hP1 hP2
  have hx2 : (2 : ℝ) ≤ x := hCgrid2.trans hxGrid
  have hx1 : (1 : ℝ) ≤ x := by linarith
  have hx0 : 0 < x := by linarith
  have hLpos : 0 < Real.log x := by linarith
  let d : ℝ := Real.log x ^ (-A1)
  have hdpos : 0 < d := by
    dsimp [d]; exact Real.rpow_pos_of_pos hLpos (-A1)
  have hd4 : d ≤ 1 / 4 := by simpa [d] using hδ4
  let J : ℕ := ⌊Real.log 2 / Real.log (1 + d)⌋₊ + 1
  have hgrid := s208b_geom_grid_bounds hdpos hd4
  obtain ⟨hJ1, hJ2, hJle, hJpow⟩ := hgrid
  have hPpos : (0 : ℝ) < (P : ℝ) := by
    have : (0 : ℝ) < 4 := by norm_num
    linarith
  have hbase1 : (1 : ℝ) ≤ 1 + d := by linarith
  have hw_le : ∀ j : ℕ, j < J →
      (P : ℝ) ≤ (P : ℝ) * (1 + d) ^ j ∧ (P : ℝ) * (1 + d) ^ j ≤ 2 * (P : ℝ) := by
    intro j hj
    have hpow1 : (1 : ℝ) ≤ (1 + d) ^ j := one_le_pow₀ hbase1
    constructor
    · calc (P : ℝ) = (P : ℝ) * 1 := by ring
        _ ≤ (P : ℝ) * (1 + d) ^ j := mul_le_mul_of_nonneg_left hpow1 hPpos.le
    · have hpj := hJpow j hj
      calc (P : ℝ) * (1 + d) ^ j ≤ (P : ℝ) * 2 :=
            mul_le_mul_of_nonneg_left hpj hPpos.le
        _ = 2 * (P : ℝ) := by ring
  let X : Finset (ℕ × ℕ) :=
    ((Finset.range (2 * P)) ×ˢ (Finset.range (2 * P))).filter
      (fun p : ℕ × ℕ => p.1.Prime ∧ p.2.Prime ∧ P ≤ p.2 ∧ p.2 < p.1 ∧ p.1 < 2 * P ∧
        (p.1 : ℝ) / (1 + d) < (p.2 : ℝ))
  have hXprop : ∀ p ∈ X, p.1.Prime ∧ p.2.Prime ∧ P ≤ p.2 ∧ p.2 < p.1 ∧ p.1 < 2 * P ∧
      (p.1 : ℝ) / (1 + d) < (p.2 : ℝ) := by
    intro p hp
    exact (Finset.mem_filter.mp hp).2
  have hXcov : ∀ p q : ℕ, p.Prime → q.Prime → P ≤ q → q < p → p < 2 * P →
      (p : ℝ) / (1 + d) < (q : ℝ) → (p, q) ∈ X := by
    intro p q hp hq hPq hqp hp2P hprq
    refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨?_, ?_⟩, ?_⟩
    · exact Finset.mem_range.mpr (by omega)
    · exact Finset.mem_range.mpr (by omega)
    · exact ⟨hp, hq, hPq, hqp, hp2P, hprq⟩
  let E : ℕ → ℝ := fun k => c x P k -
    ∑ j ∈ Finset.range J, s208bDecoupled ε a A1 x P ((P : ℝ) * (1 + d) ^ j) k
  let N : ℕ := ⌊3 * x ^ (11 / 20 + ε)⌋₊
  let Dfilt : Finset ℕ := (Finset.range (N + 1)).filter
    (fun n : ℕ => 1 * x ^ (11 / 20 + ε) < n ∧ (n : ℝ) < 3 * x ^ (11 / 20 + ε))
  have hEpt : ∀ k ∈ Finset.Ioc 0 N,
      |E k| ≤ ∑ n ∈ k.divisors, |a x n| *
        ((X.filter (fun p : ℕ × ℕ => p.1 * p.2 ∣ k / n)).card : ℝ) := by
    intro k hk
    have hkpos : 0 < k := (Finset.mem_Ioc.mp hk).1
    have hP1nat : 1 ≤ P := by
      have : (1 : ℝ) ≤ (P : ℝ) := by linarith
      exact_mod_cast this
    have h1 := s208b_coupling_pointwise_le (ε := ε) (A1 := A1) (x := x) (P := P) (J := J)
      hP1nat (by simpa [d] using hdpos) (by simpa [d] using hJ2)
      a c hc X (by
        intro p q hp hq hPq hqp hp2P hprq
        exact hXcov p q hp hq hPq hqp hp2P (by simpa [d] using hprq)) k hkpos
    refine h1.trans ?_
    refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) ?_
    intro n hn hnot
    exact mul_nonneg (abs_nonneg _) (Nat.cast_nonneg _)
  have hP4nat : 4 ≤ P := by exact_mod_cast hP4
  have hEnergyFull := hErr P d hP4nat hdpos hd4 (by simpa [d] using hPδ) X hXprop x N
  have hEnergyD : ∑ k ∈ Dfilt, (E k) ^ 2 / (k : ℝ) ≤
      Cerr * d * (1 + Real.log (2 * (P : ℝ))) ^ (2 : ℕ) *
        (1 + Real.log (N : ℝ)) ^ (Kerr + 2) := by
    have hsub : Dfilt ⊆ Finset.Ioc 0 N := by
      intro k hk
      dsimp only [Dfilt] at hk
      obtain ⟨hr, hk1, hk2⟩ := Finset.mem_filter.mp hk
      have hklt : k < N + 1 := Finset.mem_range.mp hr
      have hkpos : 0 < k := by
        have hYpos : (0 : ℝ) < x ^ (11 / 20 + ε) := Real.rpow_pos_of_pos hx0 _
        have : (0 : ℝ) < (k : ℝ) := by linarith
        exact_mod_cast this
      exact Finset.mem_Ioc.mpr ⟨hkpos, by omega⟩
    have hterm : ∀ k ∈ Dfilt, (E k) ^ 2 / (k : ℝ) ≤
        (∑ n ∈ k.divisors, |a x n| *
          ((X.filter (fun p : ℕ × ℕ => p.1 * p.2 ∣ k / n)).card : ℝ)) ^ 2 / (k : ℝ) := by
      intro k hk
      have hkI := hsub hk
      have hkpos : 0 < k := (Finset.mem_Ioc.mp hkI).1
      have hkposR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hkpos
      have hsq : (E k) ^ 2 ≤ (∑ n ∈ k.divisors, |a x n| *
          ((X.filter (fun p : ℕ × ℕ => p.1 * p.2 ∣ k / n)).card : ℝ)) ^ 2 := by
        rw [← sq_abs (E k)]
        exact pow_le_pow_left₀ (abs_nonneg _) (hEpt k hkI) 2
      exact div_le_div_of_nonneg_right hsq hkposR.le
    calc ∑ k ∈ Dfilt, (E k) ^ 2 / (k : ℝ)
        ≤ ∑ k ∈ Dfilt, (∑ n ∈ k.divisors, |a x n| *
            ((X.filter (fun p : ℕ × ℕ => p.1 * p.2 ∣ k / n)).card : ℝ)) ^ 2 / (k : ℝ) :=
          Finset.sum_le_sum hterm
      _ ≤ ∑ k ∈ Finset.Ioc 0 N, (∑ n ∈ k.divisors, |a x n| *
            ((X.filter (fun p : ℕ × ℕ => p.1 * p.2 ∣ k / n)).card : ℝ)) ^ 2 / (k : ℝ) := by
          refine Finset.sum_le_sum_of_subset_of_nonneg hsub ?_
          intro k hk hnot
          exact div_nonneg (sq_nonneg _) (Nat.cast_nonneg k)
      _ ≤ Cerr * d * (1 + Real.log (2 * (P : ℝ))) ^ (2 : ℕ) *
            (1 + Real.log (N : ℝ)) ^ (Kerr + 2) := hEnergyFull
  have hNbase_nonneg : 0 ≤ 1 + Real.log (N : ℝ) := by
    have h3 : (1 : ℝ) ≤ 3 * x ^ (11 / 20 + ε) := by linarith
    have hfloor : 1 ≤ ⌊3 * x ^ (11 / 20 + ε)⌋₊ := Nat.le_floor (by simpa using h3)
    have hN1 : (1 : ℝ) ≤ (N : ℝ) := by
      dsimp [N]
      exact_mod_cast hfloor
    have := Real.log_nonneg hN1
    linarith
  have hEbound : ∑ n ∈ Dfilt, (E n) ^ 2 / (n : ℝ) ≤ Cen * Real.log x ^ (-A - 16) := by
    have hlogP2 : (1 + Real.log (2 * (P : ℝ))) ^ (2 : ℕ) ≤ 16 * Real.log x ^ (2 : ℕ) := by
      have h1 : 0 ≤ 1 + Real.log (2 * (P : ℝ)) := by
        have : (0 : ℝ) ≤ Real.log (2 * (P : ℝ)) := by
          apply Real.log_nonneg
          have : (1 : ℝ) ≤ 2 * (P : ℝ) := by linarith [hPpos]
          linarith
        linarith
      have h2 := pow_le_pow_left₀ h1 hlogP (2 : ℕ)
      calc (1 + Real.log (2 * (P : ℝ))) ^ (2 : ℕ)
          ≤ (4 * Real.log x) ^ (2 : ℕ) := h2
        _ = 16 * Real.log x ^ (2 : ℕ) := by ring
    have hlogNpow : (1 + Real.log (N : ℝ)) ^ (Kerr + 2) ≤
        5 ^ (Kerr + 2) * Real.log x ^ (Kerr + 2) := by
      have hbasepos : 0 ≤ 1 + Real.log (N : ℝ) := hNbase_nonneg
      have hexp : 0 ≤ Kerr + 2 := by linarith
      have h := Real.rpow_le_rpow hbasepos hlogN hexp
      calc (1 + Real.log (N : ℝ)) ^ (Kerr + 2)
          ≤ (5 * Real.log x) ^ (Kerr + 2) := h
        _ = 5 ^ (Kerr + 2) * Real.log x ^ (Kerr + 2) := by
            rw [Real.mul_rpow (by norm_num) hLpos.le]
    have hcombine : Cerr * d * (1 + Real.log (2 * (P : ℝ))) ^ (2 : ℕ) *
          (1 + Real.log (N : ℝ)) ^ (Kerr + 2) ≤
        Cerr * d * (16 * Real.log x ^ (2 : ℕ)) *
          (5 ^ (Kerr + 2) * Real.log x ^ (Kerr + 2)) := by
      have hCerrnonneg : 0 ≤ Cerr := hCerr0
      have hdnonneg : 0 ≤ d := hdpos.le
      have h1 : 0 ≤ Cerr * d * 16 * Real.log x ^ (2 : ℕ) := by
        exact mul_nonneg (mul_nonneg (mul_nonneg hCerr0 hdpos.le) (by norm_num))
          (pow_nonneg hLpos.le 2)
      have h2 : (1 + Real.log (2 * (P : ℝ))) ^ (2 : ℕ) ≤ 16 * Real.log x ^ (2 : ℕ) := hlogP2
      have h3 : (1 + Real.log (N : ℝ)) ^ (Kerr + 2) ≤
          5 ^ (Kerr + 2) * Real.log x ^ (Kerr + 2) := hlogNpow
      have hC : 0 ≤ Cerr * d := mul_nonneg hCerr0 hdpos.le
      have hBnn : 0 ≤ Cerr * d * (16 * Real.log x ^ (2 : ℕ)) := by
        have hLsq0 : 0 ≤ Real.log x ^ (2 : ℕ) := pow_nonneg hLpos.le 2
        exact mul_nonneg (mul_nonneg hCerr0 hdpos.le) (mul_nonneg (by norm_num) hLsq0)
      have hCnn : 0 ≤ (1 + Real.log (N : ℝ)) ^ (Kerr + 2) :=
        Real.rpow_nonneg hNbase_nonneg _
      exact mul_le_mul (mul_le_mul_of_nonneg_left h2 hC) h3 hCnn hBnn
    have hd_eq : d = Real.log x ^ (-A1) := by dsimp [d]
    have hexp : -A1 + (2 + (Kerr + 2)) = -A - 16 := by
      dsimp [A1]; ring
    have hrewrite : Cerr * d * (16 * Real.log x ^ (2 : ℕ)) *
          (5 ^ (Kerr + 2) * Real.log x ^ (Kerr + 2)) =
        Cen * Real.log x ^ (-A - 16) := by
      dsimp [Cen]
      have hpowadd : Real.log x ^ (-A1) * Real.log x ^ (2 : ℕ) *
            Real.log x ^ (Kerr + 2) = Real.log x ^ (-A - 16) := by
        have h2r : Real.log x ^ (2 : ℕ) = Real.log x ^ (2 : ℝ) := (Real.rpow_natCast _ 2).symm
        rw [h2r, ← Real.rpow_add hLpos, ← Real.rpow_add hLpos]
        congr 1; dsimp [A1]; ring
      have hstep : Cerr * d * (16 * Real.log x ^ (2 : ℕ)) *
            (5 ^ (Kerr + 2) * Real.log x ^ (Kerr + 2)) =
          Cerr * 16 * 5 ^ (Kerr + 2) *
            (Real.log x ^ (-A1) * Real.log x ^ (2 : ℕ) * Real.log x ^ (Kerr + 2)) := by
        rw [hd_eq]; ring
      rw [hstep, hpowadd]
    linarith [hEnergyD, hcombine, hrewrite]
  have hErrMvt := hMvt ε x u v (Cen * Real.log x ^ (-A - 16)) q hε hε8 hx2 hq1 (by
      calc (q : ℝ) ≤ (sieveQ ε x : ℕ) := by exact_mod_cast hqQ
        _ ≤ x ^ (11 / 20 + ε) := hSQY
        _ ≤ x := hYx) hY1 hYx huv hlen hSQ1 E S hS hsp hEbound
  have hqpos : (0 : ℝ) < q := by
    have hq1R : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq1
    linarith only [hq1R]
  have hQposR : (0 : ℝ) < (sieveQ ε x : ℕ) := by
    have : 0 < sieveQ ε x := by omega
    exact_mod_cast this
  have hTY : (q : ℝ) * max 2 (v - u) + x ^ (11 / 20 + ε) ≤ 4 * x ^ (11 / 20 + ε) := by
    have hTle : max 2 (v - u) ≤ 2 + (v - u) := by
      apply max_le
      · linarith only [huv]
      · linarith only [huv]
    have hqT : (q : ℝ) * max 2 (v - u) ≤ (q : ℝ) * (2 + (v - u)) :=
      mul_le_mul_of_nonneg_left hTle hqpos.le
    have hqle : (q : ℝ) ≤ (sieveQ ε x : ℕ) := by exact_mod_cast hqQ
    have h2q : 2 * (q : ℝ) ≤ 2 * x ^ (11 / 20 + ε) := by
      have h := mul_le_mul_of_nonneg_left hSQY (by norm_num : (0 : ℝ) ≤ 2)
      linarith only [h, hqle]
    have hXpos : 0 < x ^ (11 / 20 + ε) := Real.rpow_pos_of_pos hx0 _
    have hqvu : (q : ℝ) * (v - u) ≤ x ^ (11 / 20 + ε) := by
      have hqNat : 0 < q := Nat.lt_of_lt_of_le Nat.zero_lt_one hq1
      have hQNat : 0 < sieveQ ε x := Nat.lt_of_lt_of_le Nat.zero_lt_one hSQ1
      have hqQnat : 0 < q * sieveQ ε x := Nat.mul_pos hqNat hQNat
      have hdenpos : (0 : ℝ) < ((q * sieveQ ε x : ℕ) : ℝ) := by exact_mod_cast hqQnat
      have hlen' : v - u ≤ x ^ (11 / 20 + ε) / ((q * sieveQ ε x : ℕ) : ℝ) := by
        simpa [Nat.cast_mul] using hlen
      have h1 : (q : ℝ) * (v - u) ≤ (q : ℝ) * (x ^ (11 / 20 + ε) /
          ((q * sieveQ ε x : ℕ) : ℝ)) := mul_le_mul_of_nonneg_left hlen' hqpos.le
      have h2 : (q : ℝ) * (x ^ (11 / 20 + ε) / ((q * sieveQ ε x : ℕ) : ℝ)) =
          x ^ (11 / 20 + ε) / (sieveQ ε x : ℕ) := by
        have hcast : ((q * sieveQ ε x : ℕ) : ℝ) = (q : ℝ) * (sieveQ ε x : ℕ) := by
          push_cast; ring
        rw [hcast]
        field_simp [hqpos.ne', hQposR.ne']
        all_goals ring
      rw [h2] at h1
      have hQge1 : (1 : ℝ) ≤ (sieveQ ε x : ℕ) := by exact_mod_cast hSQ1
      have hdiv : x ^ (11 / 20 + ε) / (sieveQ ε x : ℕ) ≤ x ^ (11 / 20 + ε) := by
        rw [div_le_iff₀ hQposR]
        exact le_mul_of_one_le_right hXpos.le hQge1
      exact h1.trans hdiv
    have hmul : (q : ℝ) * (2 + (v - u)) = 2 * (q : ℝ) + (q : ℝ) * (v - u) := by ring
    linarith only [hqT, hmul, h2q, hqvu]
  have hErrBound : ∑ t ∈ S,
      ‖∑ m ∈ rightInterval ε x, (E m : ℂ) *
        (1 : DirichletCharacter ℂ q) (m : ZMod q) /
          (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 ≤
      (4 * Cmvt0 * Cen) * x ^ (11 / 20 + ε) * Real.log x ^ (-A) := by
    refine hErrMvt.trans ?_
    have hLpow0 : 0 ≤ Real.log x ^ (-A - 16) := Real.rpow_nonneg hLpos.le _
    have hstep1 : Cmvt0 * Real.log x * ((q : ℝ) * max 2 (v - u) + x ^ (11 / 20 + ε)) *
          (Cen * Real.log x ^ (-A - 16)) ≤
        Cmvt0 * Real.log x * (4 * x ^ (11 / 20 + ε)) * (Cen * Real.log x ^ (-A - 16)) := by
      have h1 : Cmvt0 * Real.log x * ((q : ℝ) * max 2 (v - u) + x ^ (11 / 20 + ε)) ≤
          Cmvt0 * Real.log x * (4 * x ^ (11 / 20 + ε)) := by
        calc Cmvt0 * Real.log x * ((q : ℝ) * max 2 (v - u) + x ^ (11 / 20 + ε))
            = Real.log x * (Cmvt0 * ((q : ℝ) * max 2 (v - u) + x ^ (11 / 20 + ε))) := by ring
          _ ≤ Real.log x * (Cmvt0 * (4 * x ^ (11 / 20 + ε))) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hTY hCmvt0nonneg) hLpos.le
          _ = Cmvt0 * Real.log x * (4 * x ^ (11 / 20 + ε)) := by ring
      exact mul_le_mul_of_nonneg_right h1 (mul_nonneg hCen0 hLpow0)
    refine hstep1.trans ?_
    have hrew1 : Cmvt0 * Real.log x * (4 * x ^ (11 / 20 + ε)) * (Cen * Real.log x ^ (-A - 16)) =
        (4 * Cmvt0 * Cen) * x ^ (11 / 20 + ε) * (Real.log x * Real.log x ^ (-A - 16)) := by ring
    rw [hrew1]
    have hlogle : Real.log x * Real.log x ^ (-A - 16) ≤ Real.log x ^ (-A) := by
      have hadd : Real.log x * Real.log x ^ (-A - 16) = Real.log x ^ (1 : ℝ) * Real.log x ^ (-A - 16) := by
        rw [Real.rpow_one]
      rw [hadd, ← Real.rpow_add hLpos]
      have he : (1 : ℝ) + (-A - 16) = -A - 15 := by ring
      rw [he]
      exact Real.rpow_le_rpow_of_exponent_le hL1 (by linarith only [hA])
    have hcoef : 0 ≤ (4 * Cmvt0 * Cen) * x ^ (11 / 20 + ε) := by
      have hYpos : (0 : ℝ) ≤ x ^ (11 / 20 + ε) := (Real.rpow_pos_of_pos hx0 _).le
      exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hCmvt0nonneg) hCen0) hYpos
    calc (4 * Cmvt0 * Cen) * x ^ (11 / 20 + ε) * (Real.log x * Real.log x ^ (-A - 16))
        ≤ (4 * Cmvt0 * Cen) * x ^ (11 / 20 + ε) * Real.log x ^ (-A) :=
          mul_le_mul_of_nonneg_left hlogle hcoef
      _ = (4 * Cmvt0 * Cen) * x ^ (11 / 20 + ε) * Real.log x ^ (-A) := rfl
  have hDecTerm : ∀ j ∈ Finset.range J,
      ∑ t ∈ S, ‖∑ m ∈ rightInterval ε x,
        (s208bDecoupled ε a A1 x P ((P : ℝ) * (1 + d) ^ j) m : ℂ) *
          (1 : DirichletCharacter ℂ q) (m : ZMod q) /
            (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 ≤
        CDec * x ^ (11 / 20 + ε) * Real.log x ^ (-Ap) := by
    intro j hj
    have hjlt : j < J := Finset.mem_range.mp hj
    obtain ⟨hw1, hw2⟩ := hw_le j hjlt
    have hb := hHD x hxCA P hP1 hP2 ((P : ℝ) * (1 + d) ^ j) hw1 hw2 q hq1 hqQ u v huv hlen hrange S hS hsp
    by_cases hCA : 0 ≤ CA
    · have hm : CDec = CA := max_eq_left hCA
      simpa [hm] using hb
    · push_neg at hCA
      have hLHSnn : 0 ≤ ∑ t ∈ S, ‖∑ m ∈ rightInterval ε x,
          (s208bDecoupled ε a A1 x P ((P : ℝ) * (1 + d) ^ j) m : ℂ) *
            (1 : DirichletCharacter ℂ q) (m : ZMod q) /
              (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 :=
        Finset.sum_nonneg fun t ht => sq_nonneg _
      have hfacpos : 0 < x ^ (11 / 20 + ε) * Real.log x ^ (-Ap) := by
        have h1 : 0 < x ^ (11 / 20 + ε) := Real.rpow_pos_of_pos hx0 _
        have h2 : 0 < Real.log x ^ (-Ap) := Real.rpow_pos_of_pos hLpos _
        exact mul_pos h1 h2
      have hneg : CA * (x ^ (11 / 20 + ε) * Real.log x ^ (-Ap)) < 0 :=
        mul_neg_of_neg_of_pos hCA hfacpos
      have hb' : ∑ t ∈ S, ‖∑ m ∈ rightInterval ε x,
          (s208bDecoupled ε a A1 x P ((P : ℝ) * (1 + d) ^ j) m : ℂ) *
            (1 : DirichletCharacter ℂ q) (m : ZMod q) /
              (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 ≤
          CA * (x ^ (11 / 20 + ε) * Real.log x ^ (-Ap)) := by
        simpa [mul_assoc] using hb
      have hLHS0 : ∑ t ∈ S, ‖∑ m ∈ rightInterval ε x,
          (s208bDecoupled ε a A1 x P ((P : ℝ) * (1 + d) ^ j) m : ℂ) *
            (1 : DirichletCharacter ℂ q) (m : ZMod q) /
              (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 = 0 := by
        linarith only [hb', hneg, hLHSnn]
      have hm : CDec = 0 := max_eq_right hCA.le
      rw [hLHS0, hm]
      simp
  have hJleL : (J : ℝ) ≤ 3 * Real.log x ^ A1 := by
    have hd_eq : d = (Real.log x ^ A1)⁻¹ := by
      dsimp [d]; rw [Real.rpow_neg hLpos.le]
    have : (J : ℝ) ≤ 3 / d := hJle
    rw [div_eq_mul_inv, hd_eq, inv_inv] at this
    exact this
  have hJsq : (J : ℝ) ^ 2 ≤ 9 * Real.log x ^ (2 * A1) := by
    have hLApos : 0 < Real.log x ^ A1 := Real.rpow_pos_of_pos hLpos A1
    have h1 : (J : ℝ) ≤ 3 * Real.log x ^ A1 := hJleL
    have h2 : (J : ℝ) ^ 2 ≤ (3 * Real.log x ^ A1) ^ 2 := by
      have hJnn : (0 : ℝ) ≤ J := Nat.cast_nonneg J
      have h3L : 0 ≤ 3 * Real.log x ^ A1 := mul_nonneg (by norm_num) hLApos.le
      calc (J : ℝ) ^ 2 = J * J := sq (J : ℝ)
        _ ≤ J * (3 * Real.log x ^ A1) := mul_le_mul_of_nonneg_left h1 hJnn
        _ ≤ (3 * Real.log x ^ A1) * (3 * Real.log x ^ A1) :=
            mul_le_mul_of_nonneg_right h1 h3L
        _ = (3 * Real.log x ^ A1) ^ 2 := (sq _).symm
    calc (J : ℝ) ^ 2 ≤ (3 * Real.log x ^ A1) ^ 2 := h2
      _ = 9 * (Real.log x ^ A1) ^ 2 := by ring
      _ = 9 * Real.log x ^ (2 * A1) := by
          congr 1
          have h2A : 2 * A1 = A1 + A1 := by ring
          rw [h2A, Real.rpow_add hLpos A1 A1, sq]
  have hcdec : ∀ m : ℕ, c x P m =
      (∑ j ∈ Finset.range J, s208bDecoupled ε a A1 x P ((P : ℝ) * (1 + d) ^ j) m) + E m := by
    intro m
    dsimp [E]
    ring
  let Ft : ℕ → ℝ → ℂ := fun j t =>
    ∑ m ∈ rightInterval ε x,
      (s208bDecoupled ε a A1 x P ((P : ℝ) * (1 + d) ^ j) m : ℂ) *
        (1 : DirichletCharacter ℂ q) (m : ZMod q) /
          (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)
  let Et : ℝ → ℂ := fun t =>
    ∑ m ∈ rightInterval ε x,
      (E m : ℂ) * (1 : DirichletCharacter ℂ q) (m : ZMod q) /
        (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)
  have hlin : ∀ t : ℝ,
      (∑ m ∈ rightInterval ε x, (c x P m : ℂ) *
        (1 : DirichletCharacter ℂ q) (m : ZMod q) /
          (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)) =
      (∑ j ∈ Finset.range J, Ft j t) + Et t := by
    intro t
    dsimp [Ft, Et]
    rw [Finset.sum_comm]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m hm => ?_
    rw [hcdec m, Complex.ofReal_add, Complex.ofReal_sum]
    rw [add_mul, Finset.sum_mul, add_div, Finset.sum_div]
  have hFt_bound : ∑ j ∈ Finset.range J,
      (∑ t ∈ S, ‖Ft j t‖ ^ 2) ≤ (J : ℝ) * CDec * x ^ (11 / 20 + ε) * Real.log x ^ (-Ap) := by
    have h := Finset.sum_le_sum fun j hj => hDecTerm j hj
    have h' : ∑ j ∈ Finset.range J, ∑ t ∈ S, ‖Ft j t‖ ^ 2 ≤
        ∑ j ∈ Finset.range J, CDec * x ^ (11 / 20 + ε) * Real.log x ^ (-Ap) := by
      simpa [Ft] using h
    refine h'.trans (le_of_eq ?_)
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    ring
  have hDecBound : ∑ t ∈ S, ‖∑ j ∈ Finset.range J, Ft j t‖ ^ 2 ≤
      18 * CDec * x ^ (11 / 20 + ε) * Real.log x ^ (-A) := by
    have hpt : ∀ t : ℝ,
        ‖∑ j ∈ Finset.range J, Ft j t‖ ^ 2 ≤
          (J : ℝ) * ∑ j ∈ Finset.range J, ‖Ft j t‖ ^ 2 := by
      intro t
      have htri := norm_sum_le (Finset.range J) (fun j => Ft j t)
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range J)
        (fun _ : ℕ => (1 : ℝ)) (fun j : ℕ => ‖Ft j t‖)
      have hcs' : (∑ j ∈ Finset.range J, ‖Ft j t‖) ^ 2 ≤
          (J : ℝ) * ∑ j ∈ Finset.range J, ‖Ft j t‖ ^ 2 := by
        simpa [Finset.card_range] using hcs
      have hsq := pow_le_pow_left₀ (norm_nonneg _) htri 2
      exact hsq.trans hcs'
    calc ∑ t ∈ S, ‖∑ j ∈ Finset.range J, Ft j t‖ ^ 2
        ≤ ∑ t ∈ S, (J : ℝ) * ∑ j ∈ Finset.range J, ‖Ft j t‖ ^ 2 :=
          Finset.sum_le_sum fun t ht => hpt t
      _ = (J : ℝ) * ∑ t ∈ S, ∑ j ∈ Finset.range J, ‖Ft j t‖ ^ 2 := by
          rw [Finset.mul_sum]
      _ = (J : ℝ) * ∑ j ∈ Finset.range J, ∑ t ∈ S, ‖Ft j t‖ ^ 2 := by
          rw [Finset.sum_comm]
      _ ≤ (J : ℝ) * ((J : ℝ) * CDec * x ^ (11 / 20 + ε) * Real.log x ^ (-Ap)) := by
          exact mul_le_mul_of_nonneg_left hFt_bound (Nat.cast_nonneg J)
      _ ≤ 18 * CDec * x ^ (11 / 20 + ε) * Real.log x ^ (-A) := by
          have hJsq' : (J : ℝ) ^ 2 ≤ 9 * Real.log x ^ (2 * A1) := hJsq
          have hfac0 : 0 ≤ CDec * x ^ (11 / 20 + ε) * Real.log x ^ (-Ap) := by
            have hYpos : (0 : ℝ) ≤ x ^ (11 / 20 + ε) := (Real.rpow_pos_of_pos hx0 _).le
            have hLpow : 0 ≤ Real.log x ^ (-Ap) := Real.rpow_nonneg hLpos.le _
            exact mul_nonneg (mul_nonneg hCDec0 hYpos) hLpow
          have h1 : (J : ℝ) * ((J : ℝ) * CDec * x ^ (11 / 20 + ε) * Real.log x ^ (-Ap)) =
              (J : ℝ) ^ 2 * (CDec * x ^ (11 / 20 + ε) * Real.log x ^ (-Ap)) := by ring
          rw [h1]
          have h2 : (J : ℝ) ^ 2 * (CDec * x ^ (11 / 20 + ε) * Real.log x ^ (-Ap)) ≤
              9 * Real.log x ^ (2 * A1) * (CDec * x ^ (11 / 20 + ε) * Real.log x ^ (-Ap)) :=
            mul_le_mul_of_nonneg_right hJsq' hfac0
          refine h2.trans ?_
          have h3 : 9 * Real.log x ^ (2 * A1) * (CDec * x ^ (11 / 20 + ε) * Real.log x ^ (-Ap)) =
              9 * CDec * x ^ (11 / 20 + ε) * (Real.log x ^ (2 * A1) * Real.log x ^ (-Ap)) := by
            ring
          rw [h3]
          have hexp : Real.log x ^ (2 * A1) * Real.log x ^ (-Ap) =
              Real.log x ^ (-A - 10) := by
            rw [← Real.rpow_add hLpos]
            congr 1; dsimp [Ap]; ring
          rw [hexp]
          have hle : Real.log x ^ (-A - 10) ≤ Real.log x ^ (-A) := by
            exact Real.rpow_le_rpow_of_exponent_le hL1 (by linarith only [hA])
          have hcoef : 0 ≤ 9 * CDec * x ^ (11 / 20 + ε) := by
            have hYpos : (0 : ℝ) ≤ x ^ (11 / 20 + ε) := (Real.rpow_pos_of_pos hx0 _).le
            exact mul_nonneg (mul_nonneg (by norm_num) hCDec0) hYpos
          calc 9 * CDec * x ^ (11 / 20 + ε) * Real.log x ^ (-A - 10)
              ≤ 9 * CDec * x ^ (11 / 20 + ε) * Real.log x ^ (-A) :=
                mul_le_mul_of_nonneg_left hle hcoef
            _ ≤ 18 * CDec * x ^ (11 / 20 + ε) * Real.log x ^ (-A) := by
                have hYpos : (0 : ℝ) ≤ x ^ (11 / 20 + ε) := (Real.rpow_pos_of_pos hx0 _).le
                have hLpow : 0 ≤ Real.log x ^ (-A) := Real.rpow_nonneg hLpos.le _
                calc 9 * CDec * x ^ (11 / 20 + ε) * Real.log x ^ (-A)
                    = 9 * (CDec * x ^ (11 / 20 + ε) * Real.log x ^ (-A)) := by ring
                  _ ≤ 18 * (CDec * x ^ (11 / 20 + ε) * Real.log x ^ (-A)) :=
                      mul_le_mul_of_nonneg_right (by norm_num : (9 : ℝ) ≤ 18)
                        (mul_nonneg (mul_nonneg hCDec0 hYpos) hLpow)
                  _ = 18 * CDec * x ^ (11 / 20 + ε) * Real.log x ^ (-A) := by ring
  have hFinalBound : ∑ t ∈ S,
      ‖∑ m ∈ rightInterval ε x, (c x P m : ℂ) *
        (1 : DirichletCharacter ℂ q) (m : ZMod q) /
          (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 ≤
      Cbig * x ^ (11 / 20 + ε) * Real.log x ^ (-A) := by
    have hpt : ∀ t ∈ S,
        ‖∑ m ∈ rightInterval ε x, (c x P m : ℂ) *
          (1 : DirichletCharacter ℂ q) (m : ZMod q) /
            (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 ≤
        2 * ‖∑ j ∈ Finset.range J, Ft j t‖ ^ 2 + 2 * ‖Et t‖ ^ 2 := by
      intro t ht
      rw [hlin t]
      have hd := norm_add_le (∑ j ∈ Finset.range J, Ft j t) (Et t)
      have hsq := pow_le_pow_left₀ (norm_nonneg _) hd 2
      have hsq2 : (‖∑ j ∈ Finset.range J, Ft j t‖ + ‖Et t‖) ^ 2 ≤
          2 * ‖∑ j ∈ Finset.range J, Ft j t‖ ^ 2 + 2 * ‖Et t‖ ^ 2 := by
        nlinarith only [sq_nonneg (‖∑ j ∈ Finset.range J, Ft j t‖ - ‖Et t‖)]
      exact hsq.trans hsq2
    calc ∑ t ∈ S, ‖∑ m ∈ rightInterval ε x, (c x P m : ℂ) *
          (1 : DirichletCharacter ℂ q) (m : ZMod q) /
            (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2
        ≤ ∑ t ∈ S, (2 * ‖∑ j ∈ Finset.range J, Ft j t‖ ^ 2 + 2 * ‖Et t‖ ^ 2) :=
          Finset.sum_le_sum hpt
      _ = 2 * (∑ t ∈ S, ‖∑ j ∈ Finset.range J, Ft j t‖ ^ 2) +
            2 * (∑ t ∈ S, ‖Et t‖ ^ 2) := by
          rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
      _ ≤ 2 * (18 * CDec * x ^ (11 / 20 + ε) * Real.log x ^ (-A)) +
            2 * ((4 * Cmvt0 * Cen) * x ^ (11 / 20 + ε) * Real.log x ^ (-A)) := by
          have h1 : 2 * (∑ t ∈ S, ‖∑ j ∈ Finset.range J, Ft j t‖ ^ 2) ≤
              2 * (18 * CDec * x ^ (11 / 20 + ε) * Real.log x ^ (-A)) := by
            exact mul_le_mul_of_nonneg_left hDecBound (by norm_num)
          have h2 : 2 * (∑ t ∈ S, ‖Et t‖ ^ 2) ≤
              2 * ((4 * Cmvt0 * Cen) * x ^ (11 / 20 + ε) * Real.log x ^ (-A)) := by
            exact mul_le_mul_of_nonneg_left hErrBound (by norm_num)
          linarith only [h1, h2]
      _ = (36 * CDec + 8 * Cmvt0 * Cen) * x ^ (11 / 20 + ε) * Real.log x ^ (-A) := by ring
      _ ≤ Cbig * x ^ (11 / 20 + ε) * Real.log x ^ (-A) := by
          have hC : 36 * CDec + 8 * Cmvt0 * Cen ≤ Cbig := by
            exact le_trans (le_max_left _ _) hCfinle
          have hfac0 : 0 ≤ x ^ (11 / 20 + ε) * Real.log x ^ (-A) := by
            have hYpos : (0 : ℝ) ≤ x ^ (11 / 20 + ε) := (Real.rpow_pos_of_pos hx0 _).le
            have hLpow : 0 ≤ Real.log x ^ (-A) := Real.rpow_nonneg hLpos.le _
            exact mul_nonneg hYpos hLpow
          calc (36 * CDec + 8 * Cmvt0 * Cen) * x ^ (11 / 20 + ε) * Real.log x ^ (-A)
              = (36 * CDec + 8 * Cmvt0 * Cen) * (x ^ (11 / 20 + ε) * Real.log x ^ (-A)) := by ring
            _ ≤ Cbig * (x ^ (11 / 20 + ε) * Real.log x ^ (-A)) :=
                mul_le_mul_of_nonneg_right hC hfac0
            _ = Cbig * x ^ (11 / 20 + ε) * Real.log x ^ (-A) := by ring
  exact hFinalBound
/-- P0069 page 20, Lemma 5, the trivial range: when z exceeds v and u >= 1, no integer of
(u, v] is z rough, since such an integer is at least 2 and its least prime factor is at most
v < z. So the rough polynomial over (u, v] vanishes. PROVED. -/
theorem s208b_rough_sum_eq_zero {z u v : ℝ} (hu : 1 ≤ u) (hz : v < z) (f : ℕ → ℂ) :
    ∑ m ∈ (Finset.range (⌊v⌋₊ + 1)).filter (fun n : ℕ => u < (n : ℝ) ∧ (n : ℝ) ≤ v),
      (upperRough m z : ℂ) * f m = 0 := by
  refine Finset.sum_eq_zero fun m hm => ?_
  obtain ⟨hum, hmv⟩ := (Finset.mem_filter.mp hm).2
  have hm1 : (1 : ℝ) < (m : ℝ) := lt_of_le_of_lt hu hum
  have hm3 : 1 < m := by exact_mod_cast hm1
  have hm2 : m ≠ 1 := by omega
  have hR : upperRough m z = 0 := by
    unfold upperRough
    split_ifs with h
    swap
    · rfl
    exfalso
    have h1 := h m.minFac (Nat.mem_primeFactors.mpr
      ⟨Nat.minFac_prime hm2, Nat.minFac_dvd m, by omega⟩)
    have h2 : (m.minFac : ℝ) ≤ (m : ℝ) := by
      exact_mod_cast Nat.minFac_le (by omega)
    linarith
  rw [hR]
  simp
/-- P0069 page 20, Lemma 5 for every sifting level z >= exp(L^(9/10)): the rough sup bound of
the LEAF `s208b_leaf_rough_long_32`, stated there for z <= 2M + 1, holds for every z, because
for z > 2M + 1 > v the rough polynomial over (u, v] vanishes. PROVED from that LEAF. -/
theorem s208b_rough_all_z {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) :
    ∀ A' : ℝ, 0 < A' → ∃ K C : ℝ, ∀ x : ℝ, C ≤ x → ∀ q : ℕ, 1 ≤ q → q ≤ sieveQ ε x →
      ∀ z M u v : ℝ, Real.exp (Real.log x ^ (9 / 10 : ℝ)) ≤ z →
        Real.exp (Real.log x ^ (9 / 10 : ℝ)) ≤ M → M ≤ x ^ (11 / 20 + ε) →
        M ≤ u → u ≤ v → v ≤ 2 * M →
      ∀ t : ℝ, Real.exp (Real.log x ^ (1 / 3 : ℝ)) ≤ |t| → |t| ≤ x ^ (11 / 20 + ε) →
        ‖∑ m ∈ (Finset.range (⌊v⌋₊ + 1)).filter
              (fun n : ℕ => u < (n : ℝ) ∧ (n : ℝ) ≤ v),
            (upperRough m z : ℂ) * (1 : DirichletCharacter ℂ q) (m : ZMod q) /
              (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ≤
          K * M ^ (1 / 2 : ℝ) * Real.log x ^ (-A') := by
  intro A' hA'
  obtain ⟨K, C, h⟩ := s208b_leaf_rough_long_32 hε hε8 A' hA'
  refine ⟨max K 0, max C 1, fun x hx q hq1 hqQ z M u v hz hM hMY hMu huv hvM t ht1 ht2 => ?_⟩
  have hxC : C ≤ x := (le_max_left C 1).trans hx
  have hx1 : 1 ≤ x := (le_max_right C 1).trans hx
  have hL0 : 0 ≤ Real.log x ^ (-A') := Real.rpow_nonneg (Real.log_nonneg hx1) _
  have hE1 : (1 : ℝ) ≤ Real.exp (Real.log x ^ (9 / 10 : ℝ)) :=
    Real.one_le_exp (Real.rpow_nonneg (Real.log_nonneg hx1) _)
  have hM0 : 0 ≤ M ^ (1 / 2 : ℝ) := Real.rpow_nonneg (le_trans zero_le_one (hE1.trans hM)) _
  by_cases hzM : z ≤ 2 * M + 1
  · refine (h x hxC q hq1 hqQ z M u v hz hzM hM hMY hMu huv hvM t ht1 ht2).trans ?_
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left K 0) hM0) hL0
  · have hvz : v < z := by linarith [not_le.mp hzM]
    have h0 := s208b_rough_sum_eq_zero (hE1.trans (hM.trans hMu)) hvz
      (fun m : ℕ => (1 : DirichletCharacter ℂ q) (m : ZMod q) /
        (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I))
    have h1 : ∑ m ∈ (Finset.range (⌊v⌋₊ + 1)).filter
          (fun n : ℕ => u < (n : ℝ) ∧ (n : ℝ) ≤ v),
        (upperRough m z : ℂ) * (1 : DirichletCharacter ℂ q) (m : ZMod q) /
          (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I) = 0 := by
      rw [← h0]
      exact Finset.sum_congr rfl fun m _ => mul_div_assoc _ _ _
    rw [h1, norm_zero]
    exact mul_nonneg (mul_nonneg (le_max_right K 0) hM0) hL0
/-- P0069 pages 46, 47, 49 and 50, Lemma 32 with j = 8 applied to the block h_m, with the
exact statement of the LEAF `s208_leaf_block_lemma32`. PROVED from the three LEAFs
`s208b_leaf_rough_long_32`, `s208b_leaf_lemma32_decoupled` and `s208b_leaf_decouple`, through
`s208b_rough_all_z`. The hypothesis H5, (3.2) for the short prime block, is NOT used: Lemma 32
needs (3.2) for the long factor only. CONDITIONAL on the cited Theorem 4 and Lemma 9 and on
the three LEAFs. -/
theorem s208_leaf_block_lemma32_of_leaves : type_of% @s208_leaf_block_lemma32 := by
  intro h4 h9 ε hε hε8 a B ha c hc _
  exact s208b_leaf_decouple h4 h9 hε hε8 a ha c hc
    (s208b_leaf_lemma32_decoupled h4 h9 hε hε8 a ha (s208b_rough_all_z hε hε8))
end LeanLab.BHP1997.DecompC165d
