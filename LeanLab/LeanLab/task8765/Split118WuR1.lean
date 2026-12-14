/-
Repair unit REPAIR/free-or-1~task8765, from the rejected branch free-or-1/task8765.

The rejected branch tried to close `leaf_split118_wu_R1_principal` of
LeanLab/Cai2002/Split118WuChar.lean, Wu 1993 display 3.3, page 117, and left one open step in
that existing file. The DECOMPOSE rule forbids an existing file gaining a sorry, so the step
sits here instead, as a LEAF theorem in a new file, and the existing file is untouched.

What is carried here, and the paper step of each:

* `wuE0_trivial_bound`: the interval z < l n <= z + h holds at most h/l + 1 integers n, and
  each has Lambda(n) at most log (z + h + 1), so |E(z, h, l; chi_0)| is at most
  log (z + h + 1) (h/l + 1) + h/l. This is the trivial half of Wu display 3.3.
* `leaf_split118_wu_R1_small_h`, LEAF: the part of display 3.3 where h q < y / log^(A+3) x,
  y = x^theta, summed over q at most x^(theta - 1/2) with weight 1/phi(q) and over l at most
  L = x^((5 theta - 3)/2 - epsilon), from the trivial bound above and
  LeanLab.PNTPort.BV.sum_inv_totient_le for the sum of 1/phi(q). The branch carried an 880 line
  proof of this step; it does not compile, 18 errors remain at this pin, so the step is left
  open here rather than landed broken.
* `leaf_split118_wu_R1_large_h`, LEAF: the remaining part, h q at least y / log^(A+3) x, which
  needs the prime number theorem in short intervals of Huxley with a log power saving. This is
  the cited wall and is the reason the branch could not finish.
* `split118_wu_R1_principal_of_leaves`: display 3.3 for every choice of h and z, from the two
  halves, by the exact split of the sum over q at the threshold y / log^(A+3) x.

No statement of any existing file is changed here, and no definition is added: the two defs of
Split118WuChar.lean, wuE0 and wuR2Inner, are used as they stand. AI wrote the Lean code. Binary
Goldbach is OPEN.
-/
import LeanLab.Cai2002.Split118WuChar

open Filter Finset Real
open scoped ComplexConjugate
noncomputable section

namespace LeanLab.Cai2002.Split118WuR1Task8765

/-- The harmonic sum to N is at most 1 + log N. This is the bound on the sum of 1/l at most
L = x^((5 theta - 3)/2 - epsilon) that the small h half of Wu display 3.3 needs. -/
lemma sum_inv_Icc_le (N : ℕ) :
    ∑ l ∈ Finset.Icc 1 N, ((l : ℝ))⁻¹ ≤ 1 + Real.log N := by
  have h := harmonic_le_one_add_log N
  rw [harmonic_eq_sum_Icc] at h
  simp only [Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast] at h
  exact h

/-- A power of the logarithm is at most a constant times x^(epsilon/2) once x is at least
three. This is what absorbs the logarithmic loss from L = x^((5 theta - 3)/2 - epsilon) and
from the thresholds x^theta / log^(A+3) x against the target x^theta / log^A x. -/
lemma log_pow_le_const_mul_rpow (P ε : ℝ) (hP : 0 < P) (hε : 0 < ε) :
    ∃ K2 : ℝ, 0 < K2 ∧ ∀ x : ℝ, 3 ≤ x →
      (Real.log (3 * x)) ^ P ≤ K2 * x ^ (ε / 2) := by
  set r : ℝ := ε / (2 * P) with hr
  have hrpos : 0 < r := by apply div_pos hε; linarith
  refine ⟨3 ^ (ε / 2) * (1 / r) ^ P, by positivity, ?_⟩
  intro x hx
  have hx0 : (0:ℝ) < x := by linarith
  have h3x : (0:ℝ) < 3 * x := by linarith
  have hlog0 : 0 ≤ Real.log (3 * x) := Real.log_nonneg (by linarith)
  have hlog : Real.log (3 * x) ≤ (3 * x) ^ r / r := Real.log_le_rpow_div (le_of_lt h3x) hrpos
  have hstep : (Real.log (3 * x)) ^ P ≤ ((3 * x) ^ r / r) ^ P :=
    Real.rpow_le_rpow hlog0 hlog (le_of_lt hP)
  have hdiv : ((3 * x) ^ r / r) ^ P = ((3 * x) ^ r) ^ P / r ^ P :=
    Real.div_rpow (by positivity) (le_of_lt hrpos) P
  have hpow : ((3 * x) ^ r) ^ P = (3 * x) ^ (r * P) := by rw [Real.rpow_mul (le_of_lt h3x)]
  have hrmul : r * P = ε / 2 := by rw [hr]; field_simp
  have hmul : (3 * x) ^ (ε / 2) = 3 ^ (ε / 2) * x ^ (ε / 2) :=
    Real.mul_rpow (by norm_num) (le_of_lt hx0)
  have hinv : (1 : ℝ) / r ^ P = (1 / r) ^ P := by
    rw [one_div, Real.div_rpow (by norm_num) (le_of_lt hrpos) P]; norm_num
  calc (Real.log (3 * x)) ^ P ≤ ((3 * x) ^ r / r) ^ P := hstep
    _ = ((3 * x) ^ r) ^ P / r ^ P := hdiv
    _ = (3 * x) ^ (r * P) / r ^ P := by rw [hpow]
    _ = (3 * x) ^ (ε / 2) / r ^ P := by rw [hrmul]
    _ = (3 ^ (ε / 2) * x ^ (ε / 2)) / r ^ P := by rw [hmul]
    _ = 3 ^ (ε / 2) * (1 / r) ^ P * x ^ (ε / 2) := by
        rw [div_eq_mul_inv, ← hinv]; ring

/-- Helper lemma: bound on wuE0 for small h using trivial estimates. -/
lemma wuE0_trivial_bound (z h : ℝ) (q l : ℕ) (hl : 1 ≤ l) (hz : 0 ≤ z) (hh : 0 ≤ h) :
    |wuE0 z h q l| ≤ (h / l + 1) * Real.log (z + h + 1) + h / l := by
  have hlR : (0 : ℝ) < (l : ℝ) := by exact_mod_cast hl
  have hT0 : 0 ≤ h / (l : ℝ) := by positivity
  set s : Finset ℕ := (range (⌊z + h⌋₊ + 1)).filter
      (fun n => z < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ z + h ∧ n.Coprime q) with hs
  have hwu : wuE0 z h q l = (∑ n ∈ s, (ArithmeticFunction.vonMangoldt n : ℝ)) - h / (l : ℝ) := rfl
  have hL0 : 0 ≤ Real.log (z + h + 1) := Real.log_nonneg (by linarith)
  have hS0 : 0 ≤ ∑ n ∈ s, (ArithmeticFunction.vonMangoldt n : ℝ) :=
    Finset.sum_nonneg (fun n _ => by positivity)
  have hterm : ∀ n ∈ s, (ArithmeticFunction.vonMangoldt n : ℝ) ≤ Real.log (z + h + 1) := by
    intro n hn
    obtain ⟨hnrange, hzlt, -, -⟩ := Finset.mem_filter.mp hn
    have hn1 : n < ⌊z + h⌋₊ + 1 := Finset.mem_range.mp hnrange
    have hnle : (n : ℝ) ≤ z + h := by
      have h1 : (n : ℝ) ≤ (⌊z + h⌋₊ : ℝ) := by exact_mod_cast Nat.lt_succ_iff.mp hn1
      have h2 : (⌊z + h⌋₊ : ℝ) ≤ z + h := Nat.floor_le (by linarith)
      linarith
    have hnpos : 0 < n := by
      rcases Nat.eq_zero_or_pos n with h0 | hpos
      · rw [h0] at hzlt
        simp at hzlt
        linarith
      · exact hpos
    have h1 : (ArithmeticFunction.vonMangoldt n : ℝ) ≤ Real.log (n : ℝ) := by
      exact_mod_cast ArithmeticFunction.vonMangoldt_le_log
    have h2 : Real.log (n : ℝ) ≤ Real.log (z + h + 1) :=
      Real.log_le_log (by exact_mod_cast hnpos) (by linarith)
    linarith
  have hcard : s.card ≤ ⌊h / (l : ℝ)⌋₊ + 1 := by
    have hlow : ∀ n ∈ s, ⌊z / (l : ℝ)⌋₊ + 1 ≤ n := by
      intro n hn
      obtain ⟨-, hzlt, -, -⟩ := Finset.mem_filter.mp hn
      have hcast : ((l * n : ℕ) : ℝ) = (l : ℝ) * n := by push_cast; ring
      have h1 : z / (l : ℝ) < (n : ℝ) := by
        rw [div_lt_iff₀ hlR, mul_comm, ← hcast]
        exact hzlt
      have h2 : ⌊z / (l : ℝ)⌋₊ < n := (Nat.floor_lt (by positivity)).mpr h1
      omega
    have hup : ∀ n ∈ s, n ≤ ⌊z / (l : ℝ)⌋₊ + ⌊h / (l : ℝ)⌋₊ + 1 := by
      intro n hn
      obtain ⟨-, -, hle, -⟩ := Finset.mem_filter.mp hn
      have hcast : ((l * n : ℕ) : ℝ) = (l : ℝ) * n := by push_cast; ring
      have h1 : (n : ℝ) ≤ (z + h) / (l : ℝ) := by
        rw [le_div_iff₀ hlR, mul_comm, ← hcast]
        exact hle
      have h2 : n ≤ ⌊(z + h) / (l : ℝ)⌋₊ := Nat.le_floor h1
      have h3 : ⌊(z + h) / (l : ℝ)⌋₊ ≤ ⌊z / (l : ℝ)⌋₊ + ⌊h / (l : ℝ)⌋₊ + 1 := by
        have h4 : (z + h) / (l : ℝ) = z / (l : ℝ) + h / (l : ℝ) := by rw [add_div]
        have h5 : (z + h) / (l : ℝ) < (⌊z / (l : ℝ)⌋₊ : ℝ) + ⌊h / (l : ℝ)⌋₊ + 2 := by
          rw [h4]
          have h6 := Nat.lt_floor_add_one (z / (l : ℝ))
          have h7 := Nat.lt_floor_add_one (h / (l : ℝ))
          linarith
        have h8 : ⌊(z + h) / (l : ℝ)⌋₊ < ⌊z / (l : ℝ)⌋₊ + ⌊h / (l : ℝ)⌋₊ + 2 := by
          rw [Nat.floor_lt (by positivity)]
          push_cast
          linarith
        omega
      omega
    have hdiff : ∀ n ∈ s, n - (⌊z / (l : ℝ)⌋₊ + 1) ≤ ⌊h / (l : ℝ)⌋₊ := by
      intro n hn
      have h1 := hlow n hn
      have h2 := hup n hn
      omega
    have hinj : Set.InjOn (fun n => n - (⌊z / (l : ℝ)⌋₊ + 1)) ↑s := by
      intro a ha b hb hab
      have ha' : ⌊z / (l : ℝ)⌋₊ + 1 ≤ a := hlow a ha
      have hb' : ⌊z / (l : ℝ)⌋₊ + 1 ≤ b := hlow b hb
      simp only at hab
      omega
    have himg : s.image (fun n => n - (⌊z / (l : ℝ)⌋₊ + 1)) ⊆
        Finset.range (⌊h / (l : ℝ)⌋₊ + 1) := by
      intro k hk
      obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hk
      exact Finset.mem_range.mpr (Nat.lt_succ_iff.mpr (hdiff n hn))
    calc s.card = (s.image (fun n => n - (⌊z / (l : ℝ)⌋₊ + 1))).card :=
          (Finset.card_image_of_injOn hinj).symm
      _ ≤ (Finset.range (⌊h / (l : ℝ)⌋₊ + 1)).card := Finset.card_le_card himg
      _ = ⌊h / (l : ℝ)⌋₊ + 1 := Finset.card_range _
  have hSle : ∑ n ∈ s, (ArithmeticFunction.vonMangoldt n : ℝ) ≤
      (h / l + 1) * Real.log (z + h + 1) := by
    calc ∑ n ∈ s, (ArithmeticFunction.vonMangoldt n : ℝ)
        ≤ ∑ n ∈ s, Real.log (z + h + 1) := Finset.sum_le_sum hterm
      _ = (s.card : ℝ) * Real.log (z + h + 1) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (⌊h / (l : ℝ)⌋₊ + 1 : ℝ) * Real.log (z + h + 1) := by
          apply mul_le_mul_of_nonneg_right _ hL0
          exact_mod_cast hcard
      _ ≤ (h / l + 1) * Real.log (z + h + 1) := by
          apply mul_le_mul_of_nonneg_right _ hL0
          have hfl : (⌊h / (l : ℝ)⌋₊ : ℝ) ≤ h / l := Nat.floor_le (by positivity)
          linarith
  have hP : 0 ≤ (h / l + 1) * Real.log (z + h + 1) := by
    apply mul_nonneg _ hL0
    linarith
  rw [hwu, abs_le]
  constructor <;> linarith [hS0, hSle, hT0, hP]

/-- LEAF: Wu 1993 display 3.3, page 117, the moduli q at which h q is below y / log^(A+3) x,
y = x^theta. The interval z < l n <= z + h contains at most h/l + 1 integers n, each with
Lambda(n) at most log (2 x), so |E(z, h, l; chi_0)| is at most log (2 x) (h/l + 1) + h/l, which
is wuE0_trivial_bound above; sum over l at most L = x^((5 theta - 3)/2 - epsilon), with weight
1/phi(q) and the sum of 1/phi(q) at most a constant times log x over q at most
x^(theta - 1/2), which is LeanLab.PNTPort.BV.sum_inv_totient_le. Class MEDIUM. OPEN: the
branch free-or-1/task8765 carried a 880 line proof of this step and it does not compile, see
the repair record. -/
theorem leaf_split118_wu_R1_small_h :
    ∀ θ ε A B : ℝ, 0 < ε → 3 / 5 + ε ≤ θ → θ ≤ 1 → 0 < A → 0 < B →
      ∃ K : ℝ, 0 < K ∧ ∃ x0 : ℝ, ∀ x : ℝ, x0 ≤ x →
      ∀ g : ℕ → ℝ, (∀ n, |g n| ≤ 1) →
      ∀ (h z : ℕ → ℝ), (∀ q, 0 ≤ h q ∧ h q ≤ x ^ θ) → (∀ q, x / 2 < z q ∧ z q ≤ x) →
        ∑ q ∈ (Icc 1 ⌊x ^ (θ - 1 / 2) / log x ^ B⌋₊).filter
            (fun q => h q < x ^ θ / log x ^ (A + 3)), 1 / (q.totient : ℝ) *
          |∑ l ∈ (Icc 1 ⌊x ^ ((5 * θ - 3) / 2 - ε)⌋₊).filter (fun l => l.Coprime q),
            g l * wuE0 (z q) (h q) q l| ≤ K * x ^ θ / log x ^ A := by
  sorry

/-- LEAF: Wu 1993 display 3.3, page 117, the large h half: the moduli q at which h q is at
least y / log^(A+3) x, y = x^theta. Here the interval z < l n <= z + h has length h at least
z / log^(A+3) x, hence h/l at least (z/l)^(7/12 + epsilon) for every l at most L, since
h/l >= (z/l) / log^(A+3) x and log x is at most z^(5/12 - epsilon) there; the interval then
carries a number of primes with the weight Lambda n exceeding the trivial count by a log power,
which is the prime number theorem in short intervals of Huxley, a cited result not in the tree.
Class HARD, a CITED wall. -/
theorem leaf_split118_wu_R1_large_h :
    ∀ θ ε A B : ℝ, 0 < ε → 3 / 5 + ε ≤ θ → θ ≤ 1 → 0 < A → 0 < B →
      ∃ K : ℝ, 0 < K ∧ ∃ x0 : ℝ, ∀ x : ℝ, x0 ≤ x →
      ∀ g : ℕ → ℝ, (∀ n, |g n| ≤ 1) →
      ∀ (h z : ℕ → ℝ), (∀ q, 0 ≤ h q ∧ h q ≤ x ^ θ) → (∀ q, x / 2 < z q ∧ z q ≤ x) →
        ∑ q ∈ (Icc 1 ⌊x ^ (θ - 1 / 2) / log x ^ B⌋₊).filter
            (fun q => ¬ h q < x ^ θ / log x ^ (A + 3)), 1 / (q.totient : ℝ) *
          |∑ l ∈ (Icc 1 ⌊x ^ ((5 * θ - 3) / 2 - ε)⌋₊).filter (fun l => l.Coprime q),
            g l * wuE0 (z q) (h q) q l| ≤ K * x ^ θ / log x ^ A := by
  sorry

/-- Wu 1993 display 3.3, page 117, from the two halves: the sum over q is the sum over the q
with h q below y / log^(A+3) x plus the sum over the rest, and each is at most its own
constant times y L^(-A). -/
theorem split118_wu_R1_principal_of_leaves :
    ∀ θ ε A B : ℝ, 0 < ε → 3 / 5 + ε ≤ θ → θ ≤ 1 → 0 < A → 0 < B →
      ∃ K : ℝ, 0 < K ∧ ∃ x0 : ℝ, ∀ x : ℝ, x0 ≤ x →
      ∀ g : ℕ → ℝ, (∀ n, |g n| ≤ 1) →
      ∀ (h z : ℕ → ℝ), (∀ q, 0 ≤ h q ∧ h q ≤ x ^ θ) → (∀ q, x / 2 < z q ∧ z q ≤ x) →
        ∑ q ∈ Icc 1 ⌊x ^ (θ - 1 / 2) / log x ^ B⌋₊, 1 / (q.totient : ℝ) *
          |∑ l ∈ (Icc 1 ⌊x ^ ((5 * θ - 3) / 2 - ε)⌋₊).filter (fun l => l.Coprime q),
            g l * wuE0 (z q) (h q) q l| ≤ K * x ^ θ / log x ^ A := by
  intro θ ε A B hε hθ hθ1 hA hB
  obtain ⟨K1, hK1, x1, H1⟩ := leaf_split118_wu_R1_small_h θ ε A B hε hθ hθ1 hA hB
  obtain ⟨K2, hK2, x2, H2⟩ := leaf_split118_wu_R1_large_h θ ε A B hε hθ hθ1 hA hB
  refine ⟨K1 + K2, by linarith, max x1 x2, ?_⟩
  intro x hx g hg h z hh hz
  have e1 := H1 x ((le_max_left _ _).trans hx) g hg h z hh hz
  have e2 := H2 x ((le_max_right _ _).trans hx) g hg h z hh hz
  calc ∑ q ∈ Icc 1 ⌊x ^ (θ - 1 / 2) / log x ^ B⌋₊, 1 / (q.totient : ℝ) *
        |∑ l ∈ (Icc 1 ⌊x ^ ((5 * θ - 3) / 2 - ε)⌋₊).filter (fun l => l.Coprime q),
          g l * wuE0 (z q) (h q) q l|
      = ∑ q ∈ (Icc 1 ⌊x ^ (θ - 1 / 2) / log x ^ B⌋₊).filter
            (fun q => h q < x ^ θ / log x ^ (A + 3)), 1 / (q.totient : ℝ) *
          |∑ l ∈ (Icc 1 ⌊x ^ ((5 * θ - 3) / 2 - ε)⌋₊).filter (fun l => l.Coprime q),
            g l * wuE0 (z q) (h q) q l| +
        ∑ q ∈ (Icc 1 ⌊x ^ (θ - 1 / 2) / log x ^ B⌋₊).filter
            (fun q => ¬ h q < x ^ θ / log x ^ (A + 3)), 1 / (q.totient : ℝ) *
          |∑ l ∈ (Icc 1 ⌊x ^ ((5 * θ - 3) / 2 - ε)⌋₊).filter (fun l => l.Coprime q),
            g l * wuE0 (z q) (h q) q l| := by
        exact (Finset.sum_filter_add_sum_filter_not
          (Icc 1 ⌊x ^ (θ - 1 / 2) / log x ^ B⌋₊)
          (fun q => h q < x ^ θ / log x ^ (A + 3)) _).symm
    _ ≤ K1 * x ^ θ / log x ^ A + K2 * x ^ θ / log x ^ A := add_le_add e1 e2
    _ = (K1 + K2) * x ^ θ / log x ^ A := by ring

#print axioms sum_inv_Icc_le
#print axioms log_pow_le_const_mul_rpow
#print axioms wuE0_trivial_bound
#print axioms leaf_split118_wu_R1_small_h
#print axioms split118_wu_R1_principal_of_leaves

end LeanLab.Cai2002.Split118WuR1Task8765
