/-
P0069 Baker Harman Pintz 1997, pages 48 to 52: display 5.2 of page 43 for the raw lower
coefficient through the decomposition 5.15. CLOUD S5, burst fable-20261129, step m1-split,
layer 2, stacked on Fable1129M1Split.lean.

`rawLower = primeWeight - lowerTwoTerms - lowerFourTerms` (Decomp514a.lean) is, on J and for
large x, a signed sum of ten kept families: Buchstab's identity 5.15 applied to the prime
indicator, to the D part of the two prime sum, and once more to the three prime sum, pages 50
and 51. This file

* defines the prefix uniform form `Prefix52` of display 5.2 and PROVES that it is closed under
  sums, sign and eventual equality on J: the prefix forms of `Lower52Add1124.lower52_add` and
  `lower52_neg`;
* defines the kept families;
* PROVES Buchstab's identity `rough_buchstab` for the lab indicators and, in six steps, the
  identity `rawLower_kept_identity`: on J for large x, `rawLower` is the signed sum of the ten
  kept families;
* states one LEAF per kept family, each citing the lemma the paper uses for it;
* PROVES `leaf_518_M1_prefix_of_kept`, with the exact type of
  `Fable1129M1Split.leaf_518_M1_prefix`, from those ten LEAFs.

One kept family, `leaf_kept_two_prime_product`, is NOT covered by any lemma of the paper: the
products `m = p1 p2` with `p2 < p1 ≤ Z^(1/2)`. See the QUESTION in
notes/fable-20261129/BHP1997-m1-split-p2.md.

AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.BHP1997.Fable1129M1Split
import LeanLab.BHP1997.Lower52Add1124

namespace LeanLab.BHP1997.Fable1129M1Kept
open Classical Complex Decomp132 DecompC165b DecompC165d LowerShortC165 DQLeaf518Split
open Lower52Add1124
open scoped BigOperators
open MeasureTheory

/-! ### Display 5.2, prefix uniform, and its linear glue -/

/-- P0069 page 43 display 5.2 for the principal character, for a coefficient family `b` on J
cut at `m ≤ i`, uniformly in the cut `i` between `⌊Y⌋` and `⌊2Y⌋`: the exact shape of
`Fable1129M1Split.leaf_518_M1_prefix` with `rawLower ε` replaced by `b`. -/
def Prefix52 (ε : ℝ) (b : ℝ → ℕ → ℝ) : Prop :=
  ∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ q : ℕ, 1 ≤ q → q ≤ sieveQ ε x →
    ∀ i ∈ Finset.Icc ⌊x ^ (11 / 20 + ε)⌋₊ ⌊2 * x ^ (11 / 20 + ε)⌋₊,
    (∫ t in (-x ^ (11 / 20 + ε))..(-Real.exp (Real.log x ^ (1 / 3 : ℝ))),
        ‖∑ m ∈ (rightInterval ε x).filter (fun m => m ≤ i), (b x m : ℂ) *
            (1 : DirichletCharacter ℂ q) (m : ZMod q) / (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 /
          ((x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2 + t ^ 2)) +
      (∫ t in (Real.exp (Real.log x ^ (1 / 3 : ℝ)))..(x ^ (11 / 20 + ε)),
        ‖∑ m ∈ (rightInterval ε x).filter (fun m => m ≤ i), (b x m : ℂ) *
            (1 : DirichletCharacter ℂ q) (m : ZMod q) / (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 /
          ((x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2 + t ^ 2)) ≤
      C * (x ^ (11 / 20 + ε) / (x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2) *
        Real.log x ^ (-A)

/-- Pages 43 and 52: the prefix form of `Lower52Add1124.lower52_add`. Display 5.2, uniform in
the cut, is closed under sums of coefficient families. Same proof with the prefix filter. -/
theorem prefix52_add {ε : ℝ} {b1 b2 : ℝ → ℕ → ℝ} (h1 : Prefix52 ε b1) (h2 : Prefix52 ε b2) :
    Prefix52 ε (fun x m => b1 x m + b2 x m) := by
  intro A hA
  obtain ⟨Ca, hCa⟩ := h1 A hA
  obtain ⟨Cb, hCb⟩ := h2 A hA
  refine ⟨max (max Ca Cb) (max 1 (2 * |Ca| + 2 * |Cb|)), fun x hx q hq hqs i hi => ?_⟩
  have hx1 : Ca ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hx
  have hx2 : Cb ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hx
  have hxo : 1 ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hx
  have hY : 0 < x ^ (11 / 20 + ε) := Real.rpow_pos_of_pos (by linarith) _
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have hs : (0 : ℝ) < sieveQ ε x := by exact_mod_cast lt_of_lt_of_le hq hqs
  have hT : 0 < x ^ (11 / 20 + ε) / (q * sieveQ ε x) := div_pos hY (by positivity)
  have e1 := hCa x hx1 q hq hqs i hi
  have e2 := hCb x hx2 q hq hqs i hi
  set T := x ^ (11 / 20 + ε) / (q * sieveQ ε x) with hTdef
  set K := x ^ (11 / 20 + ε) / T ^ 2 * Real.log x ^ (-A) with hK
  have hK0 : 0 ≤ K := by
    have := Real.rpow_nonneg (Real.log_nonneg hxo) (-A)
    positivity
  set χ := (1 : DirichletCharacter ℂ q)
  set S := (rightInterval ε x).filter (fun m => m ≤ i) with hS
  have e : ∀ t : ℝ, (∑ m ∈ S, ((b1 x m + b2 x m : ℝ) : ℂ) * χ (m : ZMod q) /
      (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)) =
      ∑ m ∈ S, ((b1 x m : ℂ) * χ (m : ZMod q) + (b2 x m : ℂ) * χ (m : ZMod q)) /
      (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I) := fun t =>
    Finset.sum_congr rfl fun m _ => by push_cast; ring
  simp_rw [e]
  have hRHS : 2 * Ca * K + 2 * Cb * K ≤ max (max Ca Cb) (max 1 (2 * |Ca| + 2 * |Cb|)) * K := by
    have h3 : 2 * Ca + 2 * Cb ≤ max (max Ca Cb) (max 1 (2 * |Ca| + 2 * |Cb|)) := by
      have := le_abs_self Ca; have := le_abs_self Cb
      have := le_trans (le_max_right 1 (2 * |Ca| + 2 * |Cb|)) (le_max_right (max Ca Cb) _)
      linarith
    nlinarith [mul_le_mul_of_nonneg_right h3 hK0]
  have hmulK : ∀ C : ℝ, C * (x ^ (11 / 20 + ε) / T ^ 2) * Real.log x ^ (-A) = C * K := by
    intro C; rw [hK]; ring
  rw [hmulK] at e1 e2 ⊢
  by_cases hTY : Real.exp (Real.log x ^ (1 / 3 : ℝ)) ≤ x ^ (11 / 20 + ε)
  · have ia := integral52_add S (fun m => (b1 x m : ℂ) * χ (m : ZMod q))
      (fun m => (b2 x m : ℂ) * χ (m : ZMod q)) hT (a := -x ^ (11 / 20 + ε))
      (d := -Real.exp (Real.log x ^ (1 / 3 : ℝ))) (by linarith)
    have ib := integral52_add S (fun m => (b1 x m : ℂ) * χ (m : ZMod q))
      (fun m => (b2 x m : ℂ) * χ (m : ZMod q)) hT hTY
    linarith
  · rw [not_le] at hTY
    have hneg : ∀ (c : ℕ → ℂ) (a d : ℝ), d ≤ a →
        (∫ t in a..d, ‖∑ m ∈ S, c m / (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 /
          (T ^ 2 + t ^ 2)) ≤ 0 := by
      intro c a d hda
      rw [intervalIntegral.integral_symm]
      have := Fable1129M1Split.integral52_nonneg S c T hda
      linarith
    have ha := hneg (fun m => (b1 x m : ℂ) * χ (m : ZMod q) + (b2 x m : ℂ) * χ (m : ZMod q))
      (-x ^ (11 / 20 + ε)) (-Real.exp (Real.log x ^ (1 / 3 : ℝ))) (by linarith)
    have hb := hneg (fun m => (b1 x m : ℂ) * χ (m : ZMod q) + (b2 x m : ℂ) * χ (m : ZMod q))
      (Real.exp (Real.log x ^ (1 / 3 : ℝ))) (x ^ (11 / 20 + ε)) hTY.le
    have : 0 ≤ max (max Ca Cb) (max 1 (2 * |Ca| + 2 * |Cb|)) * K :=
      mul_nonneg (le_trans zero_le_one (le_trans (le_max_left _ _) (le_max_right _ _))) hK0
    linarith

/-- Pages 43 and 52: the prefix form of `Lower52Add1124.lower52_neg`. Display 5.2, uniform in
the cut, is unchanged when the coefficients change sign. -/
theorem prefix52_neg {ε : ℝ} {b : ℝ → ℕ → ℝ} (h : Prefix52 ε b) :
    Prefix52 ε (fun x m => -b x m) := by
  intro A hA
  obtain ⟨C, hC⟩ := h A hA
  refine ⟨C, fun x hx q hq hqs i hi => ?_⟩
  have e : ∀ t : ℝ, ‖∑ m ∈ (rightInterval ε x).filter (fun m => m ≤ i), ((-b x m : ℝ) : ℂ) *
      (1 : DirichletCharacter ℂ q) (m : ZMod q) / (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ =
      ‖∑ m ∈ (rightInterval ε x).filter (fun m => m ≤ i), (b x m : ℂ) *
      (1 : DirichletCharacter ℂ q) (m : ZMod q) / (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ := by
    intro t
    rw [← norm_neg, ← Finset.sum_neg_distrib]
    congr 1
    refine Finset.sum_congr rfl fun m _ => ?_
    push_cast
    ring
  simp_rw [e]
  exact hC x hx q hq hqs i hi

/-- Pages 43 and 52: display 5.2, uniform in the cut, only sees the coefficients on J for
large x. Used to pass from the signed sum of kept families of 5.15 to `rawLower`. -/
theorem prefix52_congr {ε : ℝ} {b b' : ℝ → ℕ → ℝ} (h : Prefix52 ε b)
    (hbb : ∃ X : ℝ, ∀ x : ℝ, X ≤ x → ∀ m ∈ rightInterval ε x, b x m = b' x m) :
    Prefix52 ε b' := by
  intro A hA
  obtain ⟨C, hC⟩ := h A hA
  obtain ⟨X, hX⟩ := hbb
  refine ⟨max (max C X) (max 1 |C|), fun x hx q hq hqs i hi => ?_⟩
  have hx1 : C ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hx
  have hx2 : X ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hx
  have hxo : 1 ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hx
  have hCc : |C| ≤ max (max C X) (max 1 |C|) :=
    le_trans (le_max_right _ _) (le_max_right _ _)
  have e : ∀ t : ℝ, (∑ m ∈ (rightInterval ε x).filter (fun m => m ≤ i), (b' x m : ℂ) *
      (1 : DirichletCharacter ℂ q) (m : ZMod q) / (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)) =
      ∑ m ∈ (rightInterval ε x).filter (fun m => m ≤ i), (b x m : ℂ) *
      (1 : DirichletCharacter ℂ q) (m : ZMod q) / (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I) :=
    fun t => Finset.sum_congr rfl fun m hm => by
      rw [hX x hx2 m (Finset.mem_filter.mp hm).1]
  simp_rw [e]
  refine (hC x hx1 q hq hqs i hi).trans ?_
  have hK0 : 0 ≤ x ^ (11 / 20 + ε) / (x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2 *
      Real.log x ^ (-A) := by
    have := Real.rpow_nonneg (Real.log_nonneg hxo) (-A)
    have := Real.rpow_nonneg (by linarith : (0 : ℝ) ≤ x) (11 / 20 + ε)
    positivity
  have h3 : C ≤ max (max C X) (max 1 |C|) := (le_abs_self C).trans hCc
  rw [mul_assoc, mul_assoc]
  exact mul_le_mul_of_nonneg_right h3 hK0

/-! ### The kept families of 5.15 -/

/-- Page 51, the base range of the two prime sum in 5.15 in exponents to base Z:
`c1 ≤ β2 ≤ β1 ≤ 1/2`, the first line of the definition of E2. -/
def pairBase (ε a b : ℝ) : Prop := (1+7*(2*(1/16-1/10^5)))/15-ε ≤ b ∧ b ≤ a ∧ a ≤ 1/2

/-- Page 50, the region D after 5.15: `β1 + 2 β2 ≤ 1/2 + c3`, `c3 = (1 + 22 θ2)/60 - 2ε`,
spelled as in `lowerTwoDiscarded`. -/
def regionD (ε a b : ℝ) : Prop := a+2*b ≤ 1/2+(1+22*(2*(1/16-1/10^5)))/60-2*ε

/-- Page 50, Lemma 35, the quadrilateral Q1, spelled as in `lowerTwoDiscarded`. -/
def regionQ1 (ε a b : ℝ) : Prop :=
  4*a+7*b ≤ 2+2*(1/16-1/10^5)-ε ∧
    1/2-((2*(1/16-1/10^5))+3*((1+7*(2*(1/16-1/10^5)))/15-ε))/4+ε ≤ a+b

/-- Page 50, Lemma 35, the quadrilateral Q2 in the repaired form `4 β1 + 5 β2 ≤ 2 + θ2 - ε`
of `lowerTwoDiscarded`, F-5023. -/
def regionQ2 (ε a b : ℝ) : Prop :=
  b ≤ (36*(2*(1/16-1/10^5))-2)/11-ε ∧ 4*a+5*b ≤ 2+2*(1/16-1/10^5)-ε ∧
    1/2-((2*(1/16-1/10^5))+((1+7*(2*(1/16-1/10^5)))/15-ε))/4+ε ≤ a+b

/-- Page 50, display 5.15, second sum: `Σ_{p1 n2 = m} ψ(n2, Z^c1)` over primes with
`c1 ≤ β1 ≤ 1/2`. -/
noncomputable def oneSieve (ε x : ℝ) (m : ℕ) : ℝ :=
  ∑ p1 ∈ m.divisors,
    if p1.Prime ∧ (1+7*(2*(1/16-1/10^5)))/15-ε ≤ expo ε x p1 ∧ expo ε x p1 ≤ 1/2
    then upperRough (m / p1) (scaleZ ε x ^ ((1+7*(2*(1/16-1/10^5)))/15-ε)) else 0

/-- Page 50, the step before display 5.15: `Σ_{p1 n2 = m} ψ(n2, p1)` over primes with
`c1 ≤ β1 ≤ 1/2`, the Buchstab sum between `ψ(m, Z^c1)` and the prime indicator. -/
noncomputable def oneSum (ε x : ℝ) (m : ℕ) : ℝ :=
  ∑ p1 ∈ m.divisors,
    if p1.Prime ∧ (1+7*(2*(1/16-1/10^5)))/15-ε ≤ expo ε x p1 ∧ expo ε x p1 ≤ 1/2
    then rough (m / p1) p1 else 0

/-- Page 50, display 5.15, third sum `Σ_{p1 p2 n3 = m, p2 < p1} ψ(n3, p2)` restricted to a
region `P` of `(β1, β2)`. `lowerTwoTerms ε` is `twoSum (lowerTwoDiscarded ε) ε`. -/
noncomputable def twoSum (P : ℝ → ℝ → Prop) (ε x : ℝ) (m : ℕ) : ℝ :=
  ∑ p1 ∈ m.divisors, ∑ p2 ∈ m.divisors,
    if p1.Prime ∧ p2.Prime ∧ p2 < p1 ∧ p1 * p2 ∣ m ∧ P (expo ε x p1) (expo ε x p2)
    then rough (m / (p1 * p2)) p2 else 0

/-- Pages 50 and 51, "we may decompose once to get p1 p2 p3 n4": the first term
`Σ_{p1 p2 n3 = m} ψ(n3, Z^c1)` of Buchstab's identity for the part of 5.15 in a region `P`. -/
noncomputable def twoSieve (P : ℝ → ℝ → Prop) (ε x : ℝ) (m : ℕ) : ℝ :=
  ∑ p1 ∈ m.divisors, ∑ p2 ∈ m.divisors,
    if p1.Prime ∧ p2.Prime ∧ p2 < p1 ∧ p1 * p2 ∣ m ∧ P (expo ε x p1) (expo ε x p2)
    then upperRough (m / (p1 * p2)) (scaleZ ε x ^ ((1+7*(2*(1/16-1/10^5)))/15-ε)) else 0

/-- Page 51, the three prime sum `Σ_{p1 p2 p3 n4 = m, p3 < p2 < p1} ψ(n4, p3)` above 5.16,
restricted to a region `P` of `(β1, β2, β3)`. -/
noncomputable def threeSum (P : ℝ → ℝ → ℝ → Prop) (ε x : ℝ) (m : ℕ) : ℝ :=
  ∑ p1 ∈ m.divisors, ∑ p2 ∈ m.divisors, ∑ p3 ∈ m.divisors,
    if p1.Prime ∧ p2.Prime ∧ p3.Prime ∧ p2 < p1 ∧ p3 < p2 ∧ p1 * p2 * p3 ∣ m ∧
        P (expo ε x p1) (expo ε x p2) (expo ε x p3)
    then rough (m / (p1 * p2 * p3)) p3 else 0

/-- Page 51, "We may decompose once more": the first term `Σ_{p1 p2 p3 n4 = m} ψ(n4, Z^c1)`
of Buchstab's identity for the three prime sum in a region `P`. -/
noncomputable def threeSieve (P : ℝ → ℝ → ℝ → Prop) (ε x : ℝ) (m : ℕ) : ℝ :=
  ∑ p1 ∈ m.divisors, ∑ p2 ∈ m.divisors, ∑ p3 ∈ m.divisors,
    if p1.Prime ∧ p2.Prime ∧ p3.Prime ∧ p2 < p1 ∧ p3 < p2 ∧ p1 * p2 * p3 ∣ m ∧
        P (expo ε x p1) (expo ε x p2) (expo ε x p3)
    then upperRough (m / (p1 * p2 * p3)) (scaleZ ε x ^ ((1+7*(2*(1/16-1/10^5)))/15-ε)) else 0

/-- Page 51, the four prime sum `Σ_{p1 p2 p3 p4 n5 = m} ψ(n5, p4)` reached by decomposing the
D part of 5.15 twice, restricted to a region `P`. `lowerFourTerms ε` is the case
`lowerFourRegion ε`. -/
noncomputable def fourSum (P : ℝ → ℝ → ℝ → ℝ → Prop) (ε x : ℝ) (m : ℕ) : ℝ :=
  ∑ p1 ∈ m.divisors, ∑ p2 ∈ m.divisors, ∑ p3 ∈ m.divisors, ∑ p4 ∈ m.divisors,
    if p1.Prime ∧ p2.Prime ∧ p3.Prime ∧ p4.Prime ∧ p2 < p1 ∧ p3 < p2 ∧ p4 < p3 ∧
        p1 * p2 * p3 * p4 ∣ m ∧
        P (expo ε x p1) (expo ε x p2) (expo ε x p3) (expo ε x p4)
    then rough (m / (p1 * p2 * p3 * p4)) p4 else 0

/-! ### Buchstab's identity for the lab indicators, used for the identity -/

/-- Page 50, display 5.15: `ψ(n, p)` of `Decomp514a.rough` only sees the least prime factor. -/
theorem rough_eq_minFac (n p : ℕ) (hn : 2 ≤ n) :
    rough n p = if p ≤ n.minFac then 1 else 0 := by
  unfold rough
  have hs := Nat.minFac_prime (by omega : n ≠ 1)
  by_cases h : p ≤ n.minFac
  · rw [if_pos h, if_pos]
    intro r hr hrn
    exact h.trans (Nat.minFac_le_of_dvd hr.two_le hrn)
  · rw [if_neg h, if_neg]
    intro hall
    exact h (hall _ hs (Nat.minFac_dvd n))

/-- Page 50, display 5.15: `ψ(n, w)` of `upperRough` only sees the least prime factor. -/
theorem upperRough_eq_minFac (n : ℕ) (w : ℝ) (hn : 2 ≤ n) :
    upperRough n w = if w ≤ (n.minFac : ℝ) then 1 else 0 := by
  unfold upperRough
  have hs := Nat.minFac_prime (by omega : n ≠ 1)
  by_cases h : w ≤ (n.minFac : ℝ)
  · rw [if_pos h, if_pos]
    intro q hq
    have := Nat.minFac_le_of_dvd (Nat.prime_of_mem_primeFactors hq).two_le
      (Nat.dvd_of_mem_primeFactors hq)
    exact h.trans (by exact_mod_cast this)
  · rw [if_neg h, if_neg]
    intro hall
    exact h (hall _ (Nat.mem_primeFactors.mpr ⟨hs, Nat.minFac_dvd n, by omega⟩))

/-- Page 49, "By Buchstab's identity", in the form behind each step of 5.15 on pages 50 and
51: `ψ(n, p) = ψ(n, w) - Σ_{r | n, w ≤ r < p} ψ(n / r, r)` for `w ≤ p` and `n ≥ 1`, with the
lab indicators `rough` and `upperRough`. PROVED. -/
theorem rough_buchstab (n p : ℕ) (w : ℝ) (hn : 0 < n) (hw : w ≤ (p : ℝ)) :
    rough n p = upperRough n w -
      ∑ r ∈ n.divisors, if r.Prime ∧ w ≤ (r : ℝ) ∧ r < p then rough (n / r) r else 0 := by
  rcases Nat.lt_or_ge n 2 with h1 | h2
  · have : n = 1 := by omega
    subst this
    simp [rough, upperRough, Nat.not_prime_one]
  · have hs : n.minFac.Prime := Nat.minFac_prime (by omega)
    have hsn : n.minFac ∣ n := Nat.minFac_dvd n
    have key : ∀ r ∈ n.divisors, r ≠ n.minFac →
        (if r.Prime ∧ w ≤ (r : ℝ) ∧ r < p then rough (n / r) r else 0) = 0 := by
      intro r hr hrs
      split_ifs with h
      · obtain ⟨hrp, -, -⟩ := h
        have hrn : r ∣ n := Nat.dvd_of_mem_divisors hr
        have hsr : n.minFac < r :=
          lt_of_le_of_ne (Nat.minFac_le_of_dvd hrp.two_le hrn) (Ne.symm hrs)
        have hsd : n.minFac ∣ n / r := by
          have : n.minFac ∣ r * (n / r) := by rw [Nat.mul_div_cancel' hrn]; exact hsn
          rcases (Nat.Prime.dvd_mul hs).mp this with h' | h'
          · exact absurd ((Nat.prime_dvd_prime_iff_eq hs hrp).mp h') (Ne.symm hrs)
          · exact h'
        unfold rough
        rw [if_neg]
        intro hall
        exact absurd (hall _ hs hsd) (not_le.mpr hsr)
      · rfl
    have hsum : (∑ r ∈ n.divisors,
        if r.Prime ∧ w ≤ (r : ℝ) ∧ r < p then rough (n / r) r else 0) =
        if w ≤ (n.minFac : ℝ) ∧ n.minFac < p then 1 else 0 := by
      rw [Finset.sum_eq_single_of_mem n.minFac (Nat.mem_divisors.mpr ⟨hsn, by omega⟩) key]
      have hr1 : rough (n / n.minFac) n.minFac = 1 := by
        unfold rough
        rw [if_pos]
        intro r hr hrd
        exact Nat.minFac_le_of_dvd hr.two_le (hrd.trans (Nat.div_dvd_of_dvd hsn))
      by_cases h : w ≤ (n.minFac : ℝ) ∧ n.minFac < p
      · rw [if_pos h, if_pos ⟨hs, h⟩, hr1]
      · rw [if_neg h, if_neg (fun h' => h h'.2)]
    rw [hsum, rough_eq_minFac n p h2, upperRough_eq_minFac n w h2]
    by_cases ha : w ≤ (n.minFac : ℝ)
    · by_cases hb : n.minFac < p
      · simp [ha, hb, not_le.mpr hb]
      · simp [ha, hb, not_lt.mp hb]
    · have : ¬p ≤ n.minFac := fun hps => ha (hw.trans (by exact_mod_cast hps))
      simp [ha, this]

/-- Buchstab's identity `rough_buchstab` at `n = m / q` with the inner sum reindexed over the
divisors of `m`: the form in which pages 50 and 51 pass from `q n = m` to `q r n' = m`. -/
theorem buchstab_reindex (m q p : ℕ) (w : ℝ) (hm : 0 < m) (hq : q ∣ m) (hw : w ≤ (p : ℝ)) :
    rough (m / q) p = upperRough (m / q) w -
      ∑ r ∈ m.divisors,
        if r.Prime ∧ w ≤ (r : ℝ) ∧ r < p ∧ q * r ∣ m then rough (m / (q * r)) r else 0 := by
  have hq0 : 0 < q := Nat.pos_of_dvd_of_pos hq hm
  have hmq : 0 < m / q := Nat.div_pos (Nat.le_of_dvd hm hq) hq0
  rw [rough_buchstab (m / q) p w hmq hw]
  congr 1
  have hsub : (m / q).divisors ⊆ m.divisors :=
    Nat.divisors_subset_of_dvd hm.ne' (Nat.div_dvd_of_dvd hq)
  have hiff : ∀ r, r ∣ m / q ↔ q * r ∣ m := fun r => Nat.dvd_div_iff_mul_dvd hq
  rw [← Finset.sum_subset hsub]
  · refine Finset.sum_congr rfl fun r hr => ?_
    have hr' : q * r ∣ m := (hiff r).mp (Nat.dvd_of_mem_divisors hr)
    simp only [hr', and_true, Nat.div_div_eq_div_mul]
  · intro r _ hnr
    have : ¬q * r ∣ m := fun h => hnr (Nat.mem_divisors.mpr ⟨(hiff r).mpr h, hmq.ne'⟩)
    simp [this]

/-- Pages 50 and 51: the exponent `β` of `expo` is monotone on primes, for `x ≥ 1`. -/
theorem expo_mono {ε x : ℝ} (hε : 0 ≤ ε) (hx : 1 ≤ x) {p q : ℕ} (hq : q.Prime) (hqp : q < p) :
    expo ε x q ≤ expo ε x p := by
  have hlog : 0 < Real.log (scaleZ ε x) := by
    unfold scaleZ shortY
    apply Real.log_pos
    have : 1 ≤ x ^ (11 / 20 + ε) := Real.one_le_rpow hx (by linarith)
    linarith
  unfold expo
  exact div_le_div_of_nonneg_right (Real.log_le_log (by exact_mod_cast hq.pos)
    (by exact_mod_cast hqp.le)) hlog.le

/-- Pages 50 and 51: `c ≤ β` for `r = Z^β` says `Z^c ≤ r`, for `x ≥ 1`. -/
theorem c_le_expo_iff {ε x : ℝ} (hε : 0 ≤ ε) (hx : 1 ≤ x) {r : ℕ} (hr : 0 < r) (c : ℝ) :
    c ≤ expo ε x r ↔ scaleZ ε x ^ c ≤ (r : ℝ) := by
  have hZ1 : 1 < scaleZ ε x := by
    unfold scaleZ shortY
    have : 1 ≤ x ^ (11 / 20 + ε) := Real.one_le_rpow hx (by linarith)
    linarith
  have hZpos : 0 < scaleZ ε x := by linarith
  have hlog : 0 < Real.log (scaleZ ε x) := Real.log_pos hZ1
  have hrp : (0 : ℝ) < r := by exact_mod_cast hr
  unfold expo
  rw [le_div_iff₀ hlog, ← Real.log_le_log_iff (Real.rpow_pos_of_pos hZpos _) hrp,
    Real.log_rpow hZpos]

/-- Two indicator terms with equivalent conditions agree, whatever the decidability
instances. Bookkeeping for the sums of 5.15. -/
theorem ite_iff_congr {A B : Prop} {dA : Decidable A} {dB : Decidable B} (h : A ↔ B) (r : ℝ) :
    @ite ℝ A dA r 0 = @ite ℝ B dB r 0 := by
  by_cases hA : A
  · rw [if_pos hA, if_pos (h.mp hA)]
  · rw [if_neg hA, if_neg (fun hB => hA (h.mpr hB))]

/-! ### The LEAFs: one per kept family

Sign and region bookkeeping. On J, for large x, with exponents to base `Z = 4Y`:
`prime = ψ(m, Z^c1) - oneSieve + Σ_{pairBase} ψ(n3, p2)`, Buchstab twice, 5.15. The last sum
splits over the disjoint regions D, `¬D ∧ (R ∪ P1 ∪ P2)`, then Q1, then Q2, then E2, which is
`lowerTwoDiscarded`, then the rest, where `β1 + 2 β2 > 1`. On D, Buchstab gives
`twoSieve - Σ_{p3} ψ(n4, p3)`; the three prime sum splits at
`β1 + β2 + β3 ≤ 1/2 + θ2/4 - 2ε`: above it 5.16 applies, below it Buchstab gives
`threeSieve - Σ_{p4} ψ(n5, p4)`, and the four prime sum is the covered part plus E4, which is
`lowerFourTerms`. -/

/-- LEAF: page 49 Lemma 34 with `a_n` the indicator of `n = 1`: display 5.2, uniform in the prefix
cut, for the first term `ψ(m, Z^c1)` of 5.15 on page 50. Class HARD. Full sum form with base Y:
`DecompC165d.upD52_lemma34_52` in Prep1122UpD52Split.lean. CONDITIONAL on the cited Theorem 4
and Lemma 9. -/
theorem leaf_kept_sieve (h4 : Thm4.Theorem4Paper) (h9 : MeanValue132.Lemma9)
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1/10^8) :
    Prefix52 ε (fun x m => upperRough m (scaleZ ε x ^ ((1+7*(2*(1/16-1/10^5)))/15-ε))) := by
  sorry

/-- LEAF: page 49 Lemma 34 with `a_n` the indicator of primes `Z^c1 ≤ n ≤ Z^(1/2)`: display 5.2,
uniform in the prefix cut, for the second sum `Σ_{p1 n2 = m} ψ(n2, Z^c1)` of 5.15 on page 50.
Class HARD. Here `n ≤ 2 Y^(1/2)` is below the Lemma 34 bound `Y^(1/2 + θ2/4 - 2ε)`. CONDITIONAL
on the cited Theorem 4 and Lemma 9. -/
theorem leaf_kept_prime_sieve (h4 : Thm4.Theorem4Paper) (h9 : MeanValue132.Lemma9)
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1/10^8) :
    Prefix52 ε (oneSieve ε) := by
  sorry

/-- LEAF: page 48 Lemma 33, regions R, P1, P2: display 5.2, uniform in the prefix cut, for the
part of the third sum of 5.15 with `(β1, β2)` in `upperPairRegion` and outside D. Class HARD.
G = LMN with M, N the two prime polynomials. CONDITIONAL on the cited Theorem 4 and Lemma 9. -/
theorem leaf_kept_two_lemma33 (h4 : Thm4.Theorem4Paper) (h9 : MeanValue132.Lemma9)
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1/10^8) :
    Prefix52 ε (twoSum (fun a b => pairBase ε a b ∧ ¬regionD ε a b ∧ upperPairRegion ε a b) ε) := by
  sorry

/-- LEAF: page 50 Lemma 35, quadrilateral Q1: display 5.2, uniform in the prefix cut, for the
part of the third sum of 5.15 with `(β1, β2)` in Q1, outside D, R, P1, P2. Class HARD. The
paper decomposes n3 by Lemma 34 and applies Lemma 33 with P1. CONDITIONAL on the cited
Theorem 4 and Lemma 9. -/
theorem leaf_kept_two_lemma35_Q1 (h4 : Thm4.Theorem4Paper) (h9 : MeanValue132.Lemma9)
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1/10^8) :
    Prefix52 ε (twoSum (fun a b => pairBase ε a b ∧ ¬regionD ε a b ∧ ¬upperPairRegion ε a b ∧
      regionQ1 ε a b) ε) := by
  sorry

/-- LEAF: page 50 Lemma 35, quadrilateral Q2 in the repaired form of F-5023: display 5.2,
uniform in the prefix cut, for the part of the third sum of 5.15 with `(β1, β2)` in Q2, outside
D, R, P1, P2, Q1. Class HARD. The paper decomposes n3 by Lemma 34 and applies Lemma 33 with P2.
CONDITIONAL on the cited Theorem 4 and Lemma 9. -/
theorem leaf_kept_two_lemma35_Q2 (h4 : Thm4.Theorem4Paper) (h9 : MeanValue132.Lemma9)
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1/10^8) :
    Prefix52 ε (twoSum (fun a b => pairBase ε a b ∧ ¬regionD ε a b ∧ ¬upperPairRegion ε a b ∧
      ¬regionQ1 ε a b ∧ regionQ2 ε a b) ε) := by
  sorry

/-- LEAF: NOT COVERED by a lemma of P0069, QUESTION. Display 5.2 of page 43, uniform in the
prefix cut, for the part of the third sum of 5.15 with `β1 + 2 β2 > 1`. On J for large x these
are the products `m = p1 p2` of two primes, `p2 < p1 ≤ Z^(1/2)`, cofactor 1. Class HARD. The
printed 5.15 has `p1 < Y^(1/2)` and no such term. Not refuted; needed for the lab `rawLower`. -/
theorem leaf_kept_two_prime_product (h4 : Thm4.Theorem4Paper) (h9 : MeanValue132.Lemma9)
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1/10^8) :
    Prefix52 ε (twoSum (fun a b => pairBase ε a b ∧ ¬regionD ε a b ∧ ¬upperPairRegion ε a b ∧
      ¬regionQ1 ε a b ∧ ¬regionQ2 ε a b ∧ ¬(a+2*b ≤ 1)) ε) := by
  sorry

/-- LEAF: page 49 Lemma 34 with `a_n` the number of `n = p1 p2`, `(β1, β2)` in D, and page 51
"we may decompose once to get p1 p2 p3 n4 since p1 p2 ≤ Y^(1/2 + c3 - c1) ≤ Y^(1/2)": display
5.2, uniform in the prefix cut, for `Σ ψ(n3, Z^c1)` over D. Class HARD. CONDITIONAL on the
cited Theorem 4 and Lemma 9. -/
theorem leaf_kept_D_sieve (h4 : Thm4.Theorem4Paper) (h9 : MeanValue132.Lemma9)
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1/10^8) :
    Prefix52 ε (twoSieve (fun a b => pairBase ε a b ∧ regionD ε a b) ε) := by
  sorry

/-- LEAF: page 49 Lemma 34 with `a_n` the number of `n = p1 p2 p3`, and page 51 "We may
decompose once more if p1 p2 p3 ≤ Y^(1/2 + θ2/4 - 2ε)": display 5.2, uniform in the prefix cut,
for `Σ ψ(n4, Z^c1)` over that part of D. Class HARD. Base Z gives `n ≤ Z^(1/2 + θ2/4 - 2ε)`,
a constant factor above the printed bound. CONDITIONAL on the cited Theorem 4 and Lemma 9. -/
theorem leaf_kept_D_three_sieve (h4 : Thm4.Theorem4Paper) (h9 : MeanValue132.Lemma9)
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1/10^8) :
    Prefix52 ε (threeSieve (fun a b c => pairBase ε a b ∧ regionD ε a b ∧ (1+7*(2*(1/16-1/10^5)))/15-ε ≤ c ∧
      a+b+c ≤ 1/2+(2*(1/16-1/10^5))/4-2*ε) ε) := by
  sorry

/-- LEAF: page 51 display 5.16 with Lemma 33: display 5.2, uniform in the prefix cut, for
`Σ_{p1 p2 p3 n4 = m} ψ(n4, p3)` over D with `p1 p2 p3 > Z^(1/2 + θ2/4 - 2ε)`, "We shall show
that (5.1) and (5.2) hold". Class HARD. Lemma 33 with `|4 β4 + β3 - 2| ≤ θ2 - ε`. CONDITIONAL
on the cited Theorem 4 and Lemma 9. -/
theorem leaf_kept_D_three_516 (h4 : Thm4.Theorem4Paper) (h9 : MeanValue132.Lemma9)
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1/10^8) :
    Prefix52 ε (threeSum (fun a b c => pairBase ε a b ∧ regionD ε a b ∧ (1+7*(2*(1/16-1/10^5)))/15-ε ≤ c ∧
      ¬(a+b+c ≤ 1/2+(2*(1/16-1/10^5))/4-2*ε)) ε) := by
  sorry

/-- LEAF: page 51 "Lemma 33 applies to no grouping" read on the complement of E4, with page 48
Lemma 33: display 5.2, uniform in the prefix cut, for `Σ_{p1 p2 p3 p4 n5 = m} ψ(n5, p4)` over
D with `p1 p2 p3 ≤ Z^(1/2 + θ2/4 - 2ε)` and a grouping in `lowerFourCovered`. Class HARD.
CONDITIONAL on the cited Theorem 4 and Lemma 9. -/
theorem leaf_kept_D_four_lemma33 (h4 : Thm4.Theorem4Paper) (h9 : MeanValue132.Lemma9)
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1/10^8) :
    Prefix52 ε (fourSum (fun a b c d => pairBase ε a b ∧ regionD ε a b ∧ (1+7*(2*(1/16-1/10^5)))/15-ε ≤ c ∧
      a+b+c ≤ 1/2+(2*(1/16-1/10^5))/4-2*ε ∧ (1+7*(2*(1/16-1/10^5)))/15-ε ≤ d ∧ lowerFourCovered ε a b c d) ε) := by
  sorry

/-! ### The identity, cut into the steps of pages 50 and 51 -/

/-- Page 50 display 5.15, first step. On J for large x the prime indicator is
`ψ(m, Z^c1) - Σ_{p1 | m, c1 ≤ β1 ≤ 1/2} ψ(m/p1, p1)`. PROVED: for
`Y < m ≤ 2Y` and `Y > 4`, `m` is prime iff its least prime factor exceeds `Z^(1/2) = 2 Y^(1/2)`;
then `rough_eq_minFac`, `upperRough_eq_minFac` and one nonzero term at `p1 = minFac m`. -/
theorem identity_prime_step {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1/10^8) :
    ∃ X : ℝ, ∀ x : ℝ, X ≤ x → ∀ m ∈ rightInterval ε x,
      primeWeight m = upperRough m (scaleZ ε x ^ ((1+7*(2*(1/16-1/10^5)))/15-ε)) - oneSum ε x m := by
  refine ⟨256, fun x hx m hm => ?_⟩
  have hx1 : (1 : ℝ) ≤ x := by linarith
  have hZ : scaleZ ε x = 4 * x ^ (11 / 20 + ε) := rfl
  obtain ⟨hm1, hm2⟩ := Finset.mem_Ioc.mp hm
  have hY16 : 16 ≤ x ^ (11 / 20 + ε) := by
    have h1 : (256 : ℝ) ^ (1 / 2 : ℝ) ≤ x ^ (1 / 2 : ℝ) :=
      Real.rpow_le_rpow (by norm_num) hx (by norm_num)
    have h2 : x ^ (1 / 2 : ℝ) ≤ x ^ (11 / 20 + ε) :=
      Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
    have h3 : (256 : ℝ) ^ (1 / 2 : ℝ) = 16 := by
      rw [show (256 : ℝ) = 16 ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
      norm_num
    linarith
  have hmY : x ^ (11 / 20 + ε) < m := Nat.lt_of_floor_lt hm1
  have hm2Y : (m : ℝ) ≤ 2 * x ^ (11 / 20 + ε) := (Nat.le_floor_iff (by positivity)).mp hm2
  have hZpos : 0 < scaleZ ε x := by rw [hZ]; linarith
  have hZ1 : 1 ≤ scaleZ ε x := by rw [hZ]; linarith
  have hlog : 0 < Real.log (scaleZ ε x) := Real.log_pos (by rw [hZ]; linarith)
  obtain ⟨R, hR⟩ : ∃ R : ℝ, R = scaleZ ε x ^ (1 / 2 : ℝ) := ⟨_, rfl⟩
  have hRpos : 0 < R := by rw [hR]; exact Real.rpow_pos_of_pos hZpos _
  have hRR : R * R = 4 * x ^ (11 / 20 + ε) := by
    rw [hR, ← Real.rpow_add hZpos, ← hZ]
    norm_num
  have hlogR : Real.log R = 1 / 2 * Real.log (scaleZ ε x) := by
    rw [hR, Real.log_rpow hZpos]
  have hhalf : ∀ r : ℕ, 0 < r → (expo ε x r ≤ 1 / 2 ↔ (r : ℝ) ≤ R) := by
    intro r hr
    have hrp : (0 : ℝ) < r := by exact_mod_cast hr
    unfold expo
    rw [div_le_iff₀ hlog, ← Real.log_le_log_iff hrp hRpos, hlogR]
  have hc1 : ∀ r : ℕ, 0 < r →
      ((1+7*(2*(1/16-1/10^5)))/15-ε ≤ expo ε x r ↔ scaleZ ε x ^ ((1+7*(2*(1/16-1/10^5)))/15-ε) ≤ (r : ℝ)) := by
    intro r hr
    have hrp : (0 : ℝ) < r := by exact_mod_cast hr
    unfold expo
    rw [le_div_iff₀ hlog, ← Real.log_le_log_iff (Real.rpow_pos_of_pos hZpos _) hrp,
      Real.log_rpow hZpos]
  have hlt : ∀ r : ℕ, (r < ⌊R⌋₊ + 1 ↔ (r : ℝ) ≤ R) := by
    intro r
    rw [Nat.lt_succ_iff, Nat.le_floor_iff hRpos.le]
  have hm2' : 2 ≤ m := by
    have : (2 : ℝ) ≤ m := by linarith
    exact_mod_cast this
  have hwR : scaleZ ε x ^ ((1+7*(2*(1/16-1/10^5)))/15-ε) ≤ R := by
    rw [hR]
    exact Real.rpow_le_rpow_of_exponent_le hZ1 (by linarith)
  have hRP : R ≤ ((⌊R⌋₊ + 1 : ℕ) : ℝ) := by
    have := Nat.lt_floor_add_one R
    push_cast
    linarith
  have hB := rough_buchstab m (⌊R⌋₊ + 1) (scaleZ ε x ^ ((1+7*(2*(1/16-1/10^5)))/15-ε)) (by omega)
    (hwR.trans hRP)
  have hprime : primeWeight m = rough m (⌊R⌋₊ + 1) := by
    rw [rough_eq_minFac m _ hm2']
    unfold primeWeight
    have hiff : m.Prime ↔ ⌊R⌋₊ + 1 ≤ m.minFac := by
      constructor
      · intro hp
        rw [Nat.Prime.minFac_eq hp]
        by_contra h
        have h1 := (hlt m).mp (not_le.mp h)
        have h2 : x ^ (11 / 20 + ε) * x ^ (11 / 20 + ε) < R * R :=
          mul_lt_mul'' (by linarith) (by linarith) (by linarith) (by linarith)
        nlinarith
      · intro h
        by_contra hnp
        have hsq := Nat.minFac_sq_le_self (by omega : 0 < m) hnp
        have h1 : R < (m.minFac : ℝ) := by
          by_contra h'
          exact absurd ((hlt _).mpr (not_lt.mp h')) (not_lt.mpr h)
        have h2 : (m.minFac : ℝ) ^ 2 ≤ m := by exact_mod_cast hsq
        have h3 : R * R < (m.minFac : ℝ) * (m.minFac : ℝ) :=
          mul_lt_mul'' h1 h1 hRpos.le hRpos.le
        nlinarith
    by_cases hp : m.Prime
    · rw [if_pos hp, if_pos (hiff.mp hp)]
    · rw [if_neg hp, if_neg (fun h => hp (hiff.mpr h))]
  rw [hprime, hB]
  congr 1
  unfold oneSum
  refine Finset.sum_congr rfl fun r hr => ?_
  have hrpos : 0 < r := Nat.pos_of_mem_divisors hr
  simp only [hlt r, hhalf r hrpos, hc1 r hrpos]

/-- Page 50 display 5.15, second step, Buchstab's identity inside each term. On J for
large x, `Σ_{p1} ψ(m/p1, p1) = Σ_{p1} ψ(m/p1, Z^c1) - Σ_{p2 < p1} ψ(m/(p1 p2), p2)`. PROVED: `rough_buchstab` at `n = m / p1`, `w = Z^c1`, then reindex the divisors of
`m / p1` as divisors `p2` of `m` with `p1 p2 | m`; `Z^c1 ≤ p` iff `c1 ≤ expo p`. -/
theorem identity_one_step {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1/10^8) :
    ∃ X : ℝ, ∀ x : ℝ, X ≤ x → ∀ m ∈ rightInterval ε x,
      oneSum ε x m = oneSieve ε x m - twoSum (fun a b => pairBase ε a b) ε x m := by
  refine ⟨1, fun x hx m hm => ?_⟩
  have hmpos : 0 < m := by
    have := (Finset.mem_Ioc.mp hm).1
    omega
  unfold oneSum oneSieve twoSum pairBase
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun p1 hp1 => ?_
  have hp1m : p1 ∣ m := Nat.dvd_of_mem_divisors hp1
  by_cases hc : p1.Prime ∧ (1+7*(2*(1/16-1/10^5)))/15-ε ≤ expo ε x p1 ∧ expo ε x p1 ≤ 1/2
  · rw [if_pos hc, if_pos hc]
    obtain ⟨hp, hlo, hhi⟩ := hc
    rw [buchstab_reindex m p1 p1 (scaleZ ε x ^ ((1+7*(2*(1/16-1/10^5)))/15-ε)) hmpos hp1m
      ((c_le_expo_iff hε.le hx hp.pos _).mp hlo)]
    congr 1
    refine Finset.sum_congr rfl fun r hr => ?_
    have hrpos := Nat.pos_of_mem_divisors hr
    refine ite_iff_congr ?_ _
    constructor
    · rintro ⟨g1, g2, g3, g4⟩
      exact ⟨hp, g1, g3, g4, (c_le_expo_iff hε.le hx hrpos _).mpr g2,
        expo_mono hε.le hx g1 g3, hhi⟩
    · rintro ⟨-, g1, g3, g4, g2, -, -⟩
      exact ⟨g1, (c_le_expo_iff hε.le hx hrpos _).mp g2, g3, g4⟩
  · rw [if_neg hc, if_neg hc, Finset.sum_eq_zero]
    · simp
    · intro r _
      rw [if_neg]
      rintro ⟨g1, g2, g3, g4, g5, g6, g7⟩
      exact hc ⟨g1, g5.trans g6, g7⟩

/-- Page 51, the definition of E2, as a partition. The two prime sum of 5.15 over
`c1 ≤ β2 ≤ β1 ≤ 1/2` is the sum of its parts over D, over R, P1, P2 outside D, over Q1, over
Q2, over the rest where `β1 + 2 β2 > 1`, and over E2, which is `lowerTwoTerms`. PROVED,
pure logic on the indicator of each pair `(p1, p2)`: unfold `lowerTwoDiscarded`. -/
theorem identity_two_partition (ε x : ℝ) (m : ℕ) :
      twoSum (fun a b => pairBase ε a b) ε x m = twoSum (fun a b => pairBase ε a b ∧ regionD ε a b) ε x m
        + twoSum (fun a b => pairBase ε a b ∧ ¬regionD ε a b ∧ upperPairRegion ε a b) ε x m
        + twoSum (fun a b => pairBase ε a b ∧ ¬regionD ε a b ∧ ¬upperPairRegion ε a b ∧ regionQ1 ε a b) ε x m
        + twoSum (fun a b => pairBase ε a b ∧ ¬regionD ε a b ∧ ¬upperPairRegion ε a b ∧ ¬regionQ1 ε a b ∧ regionQ2 ε a b) ε x m
        + twoSum (fun a b => pairBase ε a b ∧ ¬regionD ε a b ∧ ¬upperPairRegion ε a b ∧ ¬regionQ1 ε a b ∧ ¬regionQ2 ε a b ∧ ¬(a+2*b ≤ 1)) ε x m
        + lowerTwoTerms ε x m := by
  unfold twoSum lowerTwoTerms
  simp only [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p1 _ => Finset.sum_congr rfl fun p2 _ => ?_
  by_cases hc : p1.Prime ∧ p2.Prime ∧ p2 < p1 ∧ p1 * p2 ∣ m
  · obtain ⟨c1, c2, c3, c4⟩ := hc
    simp only [c1, c2, c3, c4, true_and]
    generalize expo ε x p1 = a
    generalize expo ε x p2 = b
    generalize rough (m / (p1 * p2)) p2 = r
    have hL : lowerTwoDiscarded ε a b ↔ (pairBase ε a b ∧ a+2*b ≤ 1 ∧
        ¬(regionD ε a b ∨ regionQ1 ε a b ∨ regionQ2 ε a b ∨ upperPairRegion ε a b)) := by
      unfold lowerTwoDiscarded pairBase regionD regionQ1 regionQ2
      tauto
    simp only [hL]
    by_cases h1 : pairBase ε a b <;> by_cases h2 : regionD ε a b <;>
      by_cases h3 : upperPairRegion ε a b <;> by_cases h4 : regionQ1 ε a b <;>
      by_cases h5 : regionQ2 ε a b <;> by_cases h6 : a+2*b ≤ 1 <;>
      simp [h1, h2, h3, h4, h5, h6]
  · have e : ∀ P : Prop, ¬(p1.Prime ∧ p2.Prime ∧ p2 < p1 ∧ p1 * p2 ∣ m ∧ P) :=
      fun P h => hc ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩
    simp [e]

/-- Page 51 "we may decompose once to get p1 p2 p3 n4", Buchstab's identity on the D
part of 5.15. On J for large x,
`Σ_D ψ(n3, p2) = Σ_D ψ(n3, Z^c1) - Σ_{D, c1 ≤ β3, p3 < p2} ψ(n4, p3)`. PROVED: `rough_buchstab` at `n = m / (p1 p2)`, `p = p2`, `w = Z^c1`, then reindex. -/
theorem identity_D_step {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1/10^8) :
    ∃ X : ℝ, ∀ x : ℝ, X ≤ x → ∀ m ∈ rightInterval ε x,
      twoSum (fun a b => pairBase ε a b ∧ regionD ε a b) ε x m = twoSieve (fun a b => pairBase ε a b ∧ regionD ε a b) ε x m
        - threeSum (fun a b c => pairBase ε a b ∧ regionD ε a b ∧ (1+7*(2*(1/16-1/10^5)))/15-ε ≤ c) ε x m := by
  refine ⟨1, fun x hx m hm => ?_⟩
  have hmpos : 0 < m := by
    have := (Finset.mem_Ioc.mp hm).1
    omega
  unfold twoSum twoSieve threeSum
  simp only [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun p1 _ => Finset.sum_congr rfl fun p2 _ => ?_
  by_cases hc : p1.Prime ∧ p2.Prime ∧ p2 < p1 ∧ p1 * p2 ∣ m ∧
      pairBase ε (expo ε x p1) (expo ε x p2) ∧ regionD ε (expo ε x p1) (expo ε x p2)
  · rw [if_pos hc, if_pos hc]
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hc
    obtain ⟨hb1, -, -⟩ := id h5
    rw [buchstab_reindex m (p1 * p2) p2 (scaleZ ε x ^ ((1+7*(2*(1/16-1/10^5)))/15-ε)) hmpos h4
      ((c_le_expo_iff hε.le hx h2.pos _).mp hb1)]
    congr 1
    refine Finset.sum_congr rfl fun r hr => ?_
    have hrpos := Nat.pos_of_mem_divisors hr
    refine ite_iff_congr ?_ _
    constructor
    · rintro ⟨g1, g2, g3, g4⟩
      exact ⟨h1, h2, g1, h3, g3, g4, h5, h6, (c_le_expo_iff hε.le hx hrpos _).mpr g2⟩
    · rintro ⟨-, -, g1, -, g3, g4, -, -, g2⟩
      exact ⟨g1, (c_le_expo_iff hε.le hx hrpos _).mp g2, g3, g4⟩
  · rw [if_neg hc, if_neg hc, Finset.sum_eq_zero]
    · simp
    · intro r _
      rw [if_neg]
      rintro ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9⟩
      exact hc ⟨g1, g2, g4, (Dvd.intro r rfl).trans g6, g7, g8⟩

/-- Page 51 "We may decompose once more if p1 p2 p3 ≤ Y^(1/2 + θ2/4 - 2ε). Suppose this
is not the case", around 5.16. On J for large x the three prime sum over D is
`Σ ψ(n4, Z^c1) - Σ_{c1 ≤ β4, p4 < p3} ψ(n5, p4)` on the low part plus the high part kept
whole. PROVED: split the indicator, then `rough_buchstab` and reindex. -/
theorem identity_three_step {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1/10^8) :
    ∃ X : ℝ, ∀ x : ℝ, X ≤ x → ∀ m ∈ rightInterval ε x,
      threeSum (fun a b c => pairBase ε a b ∧ regionD ε a b ∧ (1+7*(2*(1/16-1/10^5)))/15-ε ≤ c) ε x m = threeSieve (fun a b c => pairBase ε a b ∧ regionD ε a b ∧ (1+7*(2*(1/16-1/10^5)))/15-ε ≤ c ∧ a+b+c ≤ 1/2+(2*(1/16-1/10^5))/4-2*ε) ε x m
        - fourSum (fun a b c d => pairBase ε a b ∧ regionD ε a b ∧ (1+7*(2*(1/16-1/10^5)))/15-ε ≤ c ∧ a+b+c ≤ 1/2+(2*(1/16-1/10^5))/4-2*ε ∧ (1+7*(2*(1/16-1/10^5)))/15-ε ≤ d) ε x m
        + threeSum (fun a b c => pairBase ε a b ∧ regionD ε a b ∧ (1+7*(2*(1/16-1/10^5)))/15-ε ≤ c ∧ ¬(a+b+c ≤ 1/2+(2*(1/16-1/10^5))/4-2*ε)) ε x m := by
  refine ⟨1, fun x hx m hm => ?_⟩
  have hmpos : 0 < m := by
    have := (Finset.mem_Ioc.mp hm).1
    omega
  unfold threeSum threeSieve fourSum
  simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p1 _ => Finset.sum_congr rfl fun p2 _ =>
    Finset.sum_congr rfl fun p3 _ => ?_
  by_cases hc : p1.Prime ∧ p2.Prime ∧ p3.Prime ∧ p2 < p1 ∧ p3 < p2 ∧ p1 * p2 * p3 ∣ m ∧
      pairBase ε (expo ε x p1) (expo ε x p2) ∧ regionD ε (expo ε x p1) (expo ε x p2) ∧
      (1+7*(2*(1/16-1/10^5)))/15-ε ≤ expo ε x p3
  · rw [if_pos hc]
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := hc
    by_cases hk : expo ε x p1 + expo ε x p2 + expo ε x p3 ≤ 1/2+(2*(1/16-1/10^5))/4-2*ε
    · rw [if_pos ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, hk⟩,
        if_neg (fun h => h.2.2.2.2.2.2.2.2.2 hk), add_zero]
      rw [buchstab_reindex m (p1 * p2 * p3) p3 (scaleZ ε x ^ ((1+7*(2*(1/16-1/10^5)))/15-ε)) hmpos h6
        ((c_le_expo_iff hε.le hx h3.pos _).mp h9)]
      congr 1
      refine Finset.sum_congr rfl fun r hr => ?_
      have hrpos := Nat.pos_of_mem_divisors hr
      refine ite_iff_congr ?_ _
      constructor
      · rintro ⟨g1, g2, g3, g4⟩
        exact ⟨h1, h2, h3, g1, h4, h5, g3, g4, h7, h8, h9, hk,
          (c_le_expo_iff hε.le hx hrpos _).mpr g2⟩
      · rintro ⟨-, -, -, g1, -, -, g3, g4, -, -, -, -, g2⟩
        exact ⟨g1, (c_le_expo_iff hε.le hx hrpos _).mp g2, g3, g4⟩
    · rw [if_neg (fun h => hk h.2.2.2.2.2.2.2.2.2),
        if_pos ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, hk⟩, Finset.sum_eq_zero]
      · simp
      · intro r _
        rw [if_neg]
        rintro ⟨-, -, -, -, -, -, -, -, -, -, -, g, -⟩
        exact hk g
  · rw [if_neg hc, if_neg (fun h => hc ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1,
        h.2.2.2.2.2.1, h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.1⟩),
      if_neg (fun h => hc ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1,
        h.2.2.2.2.2.1, h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.1⟩),
      Finset.sum_eq_zero]
    · simp
    · intro r _
      rw [if_neg]
      rintro ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, g11, g12, g13⟩
      exact hc ⟨g1, g2, g3, g5, g6, (Dvd.intro r rfl).trans g8, g9, g10, g11⟩

/-- Page 51, the definition of E4, as a partition. On J for large x the four prime sum
is its part with a grouping in `lowerFourCovered` plus the E4 part, which is `lowerFourTerms`.
PROVED: for primes `p4 < p3 < p2 < p1` the exponents are ordered, and D with `c1 ≤ β2`
gives `β1 ≤ 1/2`, so the uncovered region is exactly `lowerFourRegion`. -/
theorem identity_four_partition {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1/10^8) :
    ∃ X : ℝ, ∀ x : ℝ, X ≤ x → ∀ m ∈ rightInterval ε x,
      fourSum (fun a b c d => pairBase ε a b ∧ regionD ε a b ∧ (1+7*(2*(1/16-1/10^5)))/15-ε ≤ c ∧ a+b+c ≤ 1/2+(2*(1/16-1/10^5))/4-2*ε ∧ (1+7*(2*(1/16-1/10^5)))/15-ε ≤ d) ε x m = fourSum (fun a b c d => pairBase ε a b ∧ regionD ε a b ∧ (1+7*(2*(1/16-1/10^5)))/15-ε ≤ c ∧ a+b+c ≤ 1/2+(2*(1/16-1/10^5))/4-2*ε ∧ (1+7*(2*(1/16-1/10^5)))/15-ε ≤ d ∧ lowerFourCovered ε a b c d) ε x m
        + lowerFourTerms ε x m := by
  refine ⟨1, fun x hx m _ => ?_⟩
  have hlog : 0 < Real.log (scaleZ ε x) := by
    unfold scaleZ shortY
    apply Real.log_pos
    have : 1 ≤ x ^ (11 / 20 + ε) := Real.one_le_rpow hx (by linarith)
    linarith
  have mono : ∀ p q : ℕ, q.Prime → q < p → expo ε x q ≤ expo ε x p := fun p q hq hqp => by
    unfold expo
    exact div_le_div_of_nonneg_right (Real.log_le_log (by exact_mod_cast hq.pos)
      (by exact_mod_cast hqp.le)) hlog.le
  have hL : ∀ a b c d : ℝ, b ≤ a → c ≤ b → d ≤ c → (lowerFourRegion ε a b c d ↔
      ((pairBase ε a b ∧ regionD ε a b ∧ (1+7*(2*(1/16-1/10^5)))/15-ε ≤ c ∧ a+b+c ≤ 1/2+(2*(1/16-1/10^5))/4-2*ε ∧ (1+7*(2*(1/16-1/10^5)))/15-ε ≤ d) ∧
        ¬lowerFourCovered ε a b c d)) := by
    intro a b c d hba hcb hdc
    unfold lowerFourRegion pairBase regionD
    constructor
    · rintro ⟨h1, h2, h3, h4, h5, h6, h7⟩
      exact ⟨⟨⟨by linarith, h4, by linarith⟩, h5, by linarith, h6, h1⟩, h7⟩
    · rintro ⟨⟨⟨g1, g2, g3⟩, g4, g5, g6, g7⟩, g8⟩
      exact ⟨g7, hdc, hcb, hba, g4, g6, g8⟩
  unfold fourSum lowerFourTerms
  simp only [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p1 _ => Finset.sum_congr rfl fun p2 _ =>
    Finset.sum_congr rfl fun p3 _ => Finset.sum_congr rfl fun p4 _ => ?_
  by_cases hc : p1.Prime ∧ p2.Prime ∧ p3.Prime ∧ p4.Prime ∧ p2 < p1 ∧ p3 < p2 ∧ p4 < p3 ∧
      p1 * p2 * p3 * p4 ∣ m
  · obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8⟩ := hc
    have hba := mono p1 p2 c2 c5
    have hcb := mono p2 p3 c3 c6
    have hdc := mono p3 p4 c4 c7
    simp only [c1, c2, c3, c4, c5, c6, c7, c8, true_and, hL _ _ _ _ hba hcb hdc]
    generalize expo ε x p1 = a
    generalize expo ε x p2 = b
    generalize expo ε x p3 = c
    generalize expo ε x p4 = d
    generalize rough (m / (p1 * p2 * p3 * p4)) p4 = r
    generalize hw : (1+7*(2*(1/16-1/10^5)))/15-ε = w
    generalize hk : 1/2+(2*(1/16-1/10^5))/4-2*ε = k
    by_cases h1 : pairBase ε a b <;> by_cases h2 : regionD ε a b <;> by_cases h3 : w ≤ c <;>
      by_cases h4 : a+b+c ≤ k <;> by_cases h5 : w ≤ d <;>
      by_cases h6 : lowerFourCovered ε a b c d <;> simp [h1, h2, h3, h4, h5, h6]
  · have e : ∀ P : Prop, ¬(p1.Prime ∧ p2.Prime ∧ p3.Prime ∧ p4.Prime ∧ p2 < p1 ∧ p3 < p2 ∧
        p4 < p3 ∧ p1 * p2 * p3 * p4 ∣ m ∧ P) :=
      fun P h => hc ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1,
        h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.1⟩
    simp [e]

/-- Pages 50 and 51, display 5.15 applied to the prime indicator, to its D part and to the
three prime sum, with the definitions of E2 and E4: on J for large x, `rawLower` is the signed
sum of the ten kept families. PROVED from the six steps above by linear arithmetic. Checked numerically for every m in J at three values of Y. -/
theorem rawLower_kept_identity {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1/10^8) :
    ∃ X : ℝ, ∀ x : ℝ, X ≤ x → ∀ m ∈ rightInterval ε x,
      rawLower ε x m = upperRough m (scaleZ ε x ^ ((1+7*(2*(1/16-1/10^5)))/15-ε))
        - oneSieve ε x m
        + twoSum (fun a b => pairBase ε a b ∧ ¬regionD ε a b ∧ upperPairRegion ε a b) ε x m
        + twoSum (fun a b => pairBase ε a b ∧ ¬regionD ε a b ∧ ¬upperPairRegion ε a b ∧ regionQ1 ε a b) ε x m
        + twoSum (fun a b => pairBase ε a b ∧ ¬regionD ε a b ∧ ¬upperPairRegion ε a b ∧ ¬regionQ1 ε a b ∧ regionQ2 ε a b) ε x m
        + twoSum (fun a b => pairBase ε a b ∧ ¬regionD ε a b ∧ ¬upperPairRegion ε a b ∧ ¬regionQ1 ε a b ∧ ¬regionQ2 ε a b ∧ ¬(a+2*b ≤ 1)) ε x m
        + twoSieve (fun a b => pairBase ε a b ∧ regionD ε a b) ε x m
        - threeSieve (fun a b c => pairBase ε a b ∧ regionD ε a b ∧ (1+7*(2*(1/16-1/10^5)))/15-ε ≤ c ∧ a+b+c ≤ 1/2+(2*(1/16-1/10^5))/4-2*ε) ε x m
        - threeSum (fun a b c => pairBase ε a b ∧ regionD ε a b ∧ (1+7*(2*(1/16-1/10^5)))/15-ε ≤ c ∧ ¬(a+b+c ≤ 1/2+(2*(1/16-1/10^5))/4-2*ε)) ε x m
        + fourSum (fun a b c d => pairBase ε a b ∧ regionD ε a b ∧ (1+7*(2*(1/16-1/10^5)))/15-ε ≤ c ∧ a+b+c ≤ 1/2+(2*(1/16-1/10^5))/4-2*ε ∧ (1+7*(2*(1/16-1/10^5)))/15-ε ≤ d ∧ lowerFourCovered ε a b c d) ε x m := by
  obtain ⟨Xa, hA⟩ := identity_prime_step hε hε8
  obtain ⟨Xb, hB⟩ := identity_one_step hε hε8
  obtain ⟨Xd, hD⟩ := identity_D_step hε hε8
  obtain ⟨Xf, hF⟩ := identity_three_step hε hε8
  obtain ⟨Xg, hG⟩ := identity_four_partition hε hε8
  refine ⟨max (max (max Xa Xb) (max Xd Xf)) Xg, fun x hx m hm => ?_⟩
  have hxa : Xa ≤ x := le_trans (le_trans (le_trans (le_max_left _ _) (le_max_left _ _))
    (le_max_left _ _)) hx
  have hxb : Xb ≤ x := le_trans (le_trans (le_trans (le_max_right _ _) (le_max_left _ _))
    (le_max_left _ _)) hx
  have hxd : Xd ≤ x := le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _))
    (le_max_left _ _)) hx
  have hxf : Xf ≤ x := le_trans (le_trans (le_trans (le_max_right _ _) (le_max_right _ _))
    (le_max_left _ _)) hx
  have hxg : Xg ≤ x := le_trans (le_max_right _ _) hx
  have e1 := hA x hxa m hm
  have e2 := hB x hxb m hm
  have e3 := identity_two_partition ε x m
  have e4 := hD x hxd m hm
  have e5 := hF x hxf m hm
  have e6 := hG x hxg m hm
  unfold rawLower
  linarith

/-- P0069 pages 48 to 52: display 5.2 for the raw `rawLower`, uniform in the prefix cut, with
the exact type of `Fable1129M1Split.leaf_518_M1_prefix`. PROVED from the identity and the
ten family LEAFs by `prefix52_add`, `prefix52_neg`, `prefix52_congr`. CONDITIONAL ON the ten
family LEAFs. -/
theorem leaf_518_M1_prefix_of_kept (h4 : Thm4.Theorem4Paper) (h9 : MeanValue132.Lemma9)
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1/10^8) : Prefix52 ε (rawLower ε) := by
  have h0 := leaf_kept_sieve h4 h9 hε hε8
  have h1 := prefix52_neg (leaf_kept_prime_sieve h4 h9 hε hε8)
  have h2 := leaf_kept_two_lemma33 h4 h9 hε hε8
  have h3 := leaf_kept_two_lemma35_Q1 h4 h9 hε hε8
  have h4' := leaf_kept_two_lemma35_Q2 h4 h9 hε hε8
  have h5 := leaf_kept_two_prime_product h4 h9 hε hε8
  have h6 := leaf_kept_D_sieve h4 h9 hε hε8
  have h7 := prefix52_neg (leaf_kept_D_three_sieve h4 h9 hε hε8)
  have h8 := prefix52_neg (leaf_kept_D_three_516 h4 h9 hε hε8)
  have h9' := leaf_kept_D_four_lemma33 h4 h9 hε hε8
  have hsum := prefix52_add (prefix52_add (prefix52_add (prefix52_add (prefix52_add
    (prefix52_add (prefix52_add (prefix52_add (prefix52_add h0 h1) h2) h3) h4') h5) h6) h7) h8) h9'
  obtain ⟨X, hX⟩ := rawLower_kept_identity hε hε8
  refine prefix52_congr hsum ⟨X, fun x hx m hm => ?_⟩
  have := hX x hx m hm
  linarith

/-- The assembly has exactly the type of the layer 1 LEAF. -/
example : type_of% @leaf_518_M1_prefix_of_kept =
    type_of% @Fable1129M1Split.leaf_518_M1_prefix := rfl

end LeanLab.BHP1997.Fable1129M1Kept
