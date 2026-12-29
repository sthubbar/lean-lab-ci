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

/-- The window `z < l * n ≤ z + h` contains at most `h / l + 1` integers `n`. -/
private lemma card_window_le (z h : ℝ) (l : ℕ) (hh : 0 ≤ h) (hl : 1 ≤ l) :
    ((range (⌊z + h⌋₊ + 1)).filter (fun n =>
        z < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ z + h)).card ≤ h / (l : ℝ) + 1 := by
  classical
  set F := (range (⌊z + h⌋₊ + 1)).filter (fun n =>
      z < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ z + h) with hFdef
  have hlR : (0 : ℝ) < (l : ℝ) := by exact_mod_cast hl
  rcases F.eq_empty_or_nonempty with hemp | ⟨n₀, hn₀F⟩
  · rw [hemp, card_empty]
    push_cast
    have : (0 : ℝ) ≤ h / (l : ℝ) := by positivity
    linarith
  · have key : ∀ n ∈ F, ∀ m ∈ F, n ≤ m → ((m - n : ℕ) : ℝ) ≤ h / (l : ℝ) := by
      intro n hn m hm hnm
      obtain ⟨-, hn1⟩ := mem_filter.mp hn
      obtain ⟨-, -, hm2⟩ := mem_filter.mp hm
      have hcn : ((l * n : ℕ) : ℝ) = (l : ℝ) * (n : ℝ) := by push_cast; ring
      have hcm : ((l * m : ℕ) : ℝ) = (l : ℝ) * (m : ℝ) := by push_cast; ring
      have hle : (n : ℝ) ≤ (m : ℝ) := by exact_mod_cast hnm
      have hcast : (m : ℝ) - (n : ℝ) = ((m - n : ℕ) : ℝ) := by
        rw [Nat.cast_sub hnm]
      rw [hcn] at hn1
      rw [hcm] at hm2
      rw [le_div_iff₀ hlR, ← hcast]
      nlinarith
    have hnne : F.Nonempty := ⟨n₀, hn₀F⟩
    have hminF : F.min' hnne ∈ F := F.min'_mem hnne
    have hle' : ∀ n ∈ F, F.min' hnne ≤ n := fun n hn => F.min'_le n hn
    have hbound : ∀ n ∈ F, n ≤ F.min' hnne + ⌊h / (l : ℝ)⌋₊ := by
      intro n hn
      have h1 : F.min' hnne ≤ n := hle' n hn
      have h2 : (n - F.min' hnne : ℕ) ≤ ⌊h / (l : ℝ)⌋₊ :=
        Nat.le_floor (key (F.min' hnne) hminF n hn h1)
      omega
    have hcard : (Icc (F.min' hnne) (F.min' hnne + ⌊h / (l : ℝ)⌋₊)).card =
        ⌊h / (l : ℝ)⌋₊ + 1 := by
      rw [Nat.card_Icc]; omega
    calc (F.card : ℝ)
        ≤ ((Icc (F.min' hnne) (F.min' hnne + ⌊h / (l : ℝ)⌋₊)).card : ℝ) := by
          exact_mod_cast card_le_card (fun n hn => mem_Icc.mpr ⟨hle' n hn, hbound n hn⟩)
      _ = (⌊h / (l : ℝ)⌋₊ : ℝ) + 1 := by rw [hcard]; push_cast; ring
      _ ≤ h / (l : ℝ) + 1 := by
          have h0 : (0 : ℝ) ≤ h / (l : ℝ) := by positivity
          have := Nat.floor_le h0
          linarith

/-- The principal character error `wuE0` is at most `log (2 x)` times the number of integers in
the window, plus the main term `h / l`. -/
private lemma abs_wuE0_le {x z h : ℝ} {q l : ℕ}
    (hh : 0 ≤ h) (hl : 1 ≤ l) (hz0 : 0 ≤ z) (hz : z ≤ x) (hhx : h ≤ x) (hx1 : 1 ≤ 2 * x) :
    |wuE0 z h q l| ≤ (h / (l : ℝ) + 1) * Real.log (2 * x) + h / (l : ℝ) := by
  classical
  have hlR : (0 : ℝ) < (l : ℝ) := by exact_mod_cast hl
  have hlog0 : 0 ≤ Real.log (2 * x) := Real.log_nonneg hx1
  set F := (range (⌊z + h⌋₊ + 1)).filter (fun n =>
      z < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ z + h ∧ n.Coprime q) with hFdef
  have hgoal : wuE0 z h q l =
      (∑ n ∈ F, (ArithmeticFunction.vonMangoldt n : ℝ)) - h / (l : ℝ) := rfl
  have hpt : ∀ n ∈ F, (ArithmeticFunction.vonMangoldt n : ℝ) ≤ Real.log (2 * x) := by
    intro n hn
    obtain ⟨-, hz1, hz2, -⟩ := mem_filter.mp hn
    have hn0 : n ≠ 0 := by
      intro h0
      rw [h0] at hz1
      simp only [mul_zero, Nat.cast_zero] at hz1
      linarith
    have h1 : (n : ℝ) ≤ ((l * n : ℕ) : ℝ) := by
      push_cast
      exact_mod_cast Nat.le_mul_of_pos_left n (by omega : 0 < l)
    calc (ArithmeticFunction.vonMangoldt n : ℝ) ≤ Real.log (n : ℝ) :=
          ArithmeticFunction.vonMangoldt_le_log
      _ ≤ Real.log (2 * x) := Real.log_le_log (by positivity) (by linarith)
  have hS : (∑ n ∈ F, (ArithmeticFunction.vonMangoldt n : ℝ)) ≤ Real.log (2 * x) * F.card := by
    calc (∑ n ∈ F, (ArithmeticFunction.vonMangoldt n : ℝ)) ≤ ∑ _n ∈ F, Real.log (2 * x) :=
          sum_le_sum hpt
      _ = Real.log (2 * x) * F.card := by rw [sum_const, nsmul_eq_mul]; ring
  have hS0 : 0 ≤ ∑ n ∈ F, (ArithmeticFunction.vonMangoldt n : ℝ) :=
    sum_nonneg (fun n _ => ArithmeticFunction.vonMangoldt_nonneg)
  have hcard : (F.card : ℝ) ≤ h / (l : ℝ) + 1 := by
    have hsub : F ⊆ (range (⌊z + h⌋₊ + 1)).filter (fun n =>
        z < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ z + h) := by
      intro n hn
      obtain ⟨h1, h2, h3, -⟩ := mem_filter.mp hn
      exact mem_filter.mpr ⟨h1, h2, h3⟩
    exact (Nat.cast_le.mpr (card_le_card hsub)).trans (card_window_le z h l hh hl)
  have hm0 : 0 ≤ h / (l : ℝ) := by positivity
  have hA0 : 0 ≤ Real.log (2 * x) * (h / (l : ℝ) + 1) := by positivity
  have hle1 : (∑ n ∈ F, (ArithmeticFunction.vonMangoldt n : ℝ)) - h / (l : ℝ) ≤
      Real.log (2 * x) * (h / (l : ℝ) + 1) := by nlinarith [hS, hcard]
  rw [hgoal]
  refine abs_le.mpr ⟨by nlinarith [hS0, hA0, hm0], by nlinarith [hle1, hm0]⟩

/-- Splitting a constant times `1 / l` plus a constant off a sum over `Icc 1 n`. -/
private lemma sum_inv_Icc (a b : ℝ) (n : ℕ) :
    ∑ l ∈ Icc 1 n, (a * (1 / (l : ℝ)) + b) =
      a * (∑ l ∈ Icc 1 n, (1 : ℝ) / (l : ℝ)) + b * (n : ℝ) := by
  rw [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul, Nat.card_Icc]
  have hc : ((n + 1 - 1 : ℕ) : ℝ) = (n : ℝ) := by
    have h : n + 1 - 1 = n := by omega
    rw [h]
  rw [hc]; ring



set_option maxHeartbeats 1000000 in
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
  intro θ ε A B hε hθ hθ1 hA hB
  obtain ⟨C, hCpos, hC⟩ := LeanLab.PNTPort.BV.sum_inv_totient_le
  have hσpos : 0 < (5 * θ - 3) / 2 - ε := by linarith
  have hσ1 : (5 * θ - 3) / 2 - ε ≤ 1 := by linarith
  have hσθ : (5 * θ - 3) / 2 ≤ θ := by linarith
  have hC2 : (0 : ℝ) < 12 * C + 2 := by positivity
  have hev : ∀ᶠ x : ℝ in atTop,
      1 ≤ x ∧ 1 ≤ Real.log x ∧ (12 * C + 2) * Real.log x ^ (A + 2) ≤ x ^ ε := by
    have h1 : ∀ᶠ x : ℝ in atTop, (1 : ℝ) ≤ x := eventually_ge_atTop 1
    have h2 : ∀ᶠ x : ℝ in atTop, (1 : ℝ) ≤ Real.log x :=
      Real.tendsto_log_atTop.eventually (eventually_ge_atTop 1)
    have h3 : ∀ᶠ x : ℝ in atTop, (12 * C + 2) * Real.log x ^ (A + 2) ≤ x ^ ε := by
      have hdiv : Tendsto (fun x : ℝ => Real.log x ^ (A + 2) / x ^ ε) atTop (nhds 0) :=
        (isLittleO_log_rpow_rpow_atTop (A + 2) hε).tendsto_div_nhds_zero
      filter_upwards [hdiv.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / (12 * C + 2) by positivity)),
        eventually_gt_atTop (0 : ℝ)] with x hx hxpos
      have hp : (0 : ℝ) < x ^ ε := Real.rpow_pos_of_pos hxpos ε
      rw [div_lt_iff₀ hp] at hx
      have hxx : (12 * C + 2) * ((1 / (12 * C + 2)) * x ^ ε) = x ^ ε := by
        field_simp
      nlinarith [hx, hC2, hxx]
    exact h1.and (h2.and h3)
  obtain ⟨x0, hx0⟩ := eventually_atTop.mp hev
  refine ⟨12 * C + 2, hC2, x0, fun x hx g hg h z hh hz => ?_⟩
  obtain ⟨hx1, hlog1, hbig⟩ := hx0 x hx
  have hxpos : (0 : ℝ) < x := by linarith
  set L := Real.log x with hL
  have hLpos : (0 : ℝ) < L := by rw [hL]; linarith
  have hxθpos : (0 : ℝ) < x ^ θ := Real.rpow_pos_of_pos hxpos θ
  have hxθx : x ^ θ ≤ x := by
    have h := Real.rpow_le_rpow_of_exponent_le hx1 hθ1
    simpa using h
  have hh0 : ∀ q, 0 ≤ h q := fun q => (hh q).1
  have hhx : ∀ q, h q ≤ x := fun q => (hh q).2.trans hxθx
  have hz0 : ∀ q, 0 ≤ z q := fun q => by linarith [(hz q).1]
  have hzle : ∀ q, z q ≤ x := fun q => (hz q).2
  have h12x : (1 : ℝ) ≤ 2 * x := by linarith
  have hlog2x : Real.log (2 * x) = L + Real.log 2 := by
    rw [hL, Real.log_mul (by norm_num) (ne_of_gt hxpos)]
    ring
  have hlog2x0 : 0 ≤ Real.log (2 * x) := Real.log_nonneg h12x
  have hlog2le : Real.log (2 * x) ≤ 2 * L := by
    have h2 : Real.log 2 ≤ 1 := by have := Real.log_two_lt_d9; linarith
    rw [hlog2x]; linarith
  set Q := ⌊x ^ (θ - 1 / 2) / L ^ B⌋₊ with hQdef
  set L0 := ⌊x ^ ((5 * θ - 3) / 2 - ε)⌋₊ with hL0def
  set H := ∑ l ∈ Icc 1 L0, (1 : ℝ) / (l : ℝ) with hHdef
  set S := (Icc 1 Q).filter (fun q => h q < x ^ θ / L ^ (A + 3)) with hSdef
  have hH0 : 0 ≤ H := by rw [hHdef]; positivity
  have hL0ge1 : 1 ≤ L0 := by
    rw [hL0def]
    refine Nat.le_floor ?_
    simpa using Real.one_le_rpow hx1 (le_of_lt hσpos)
  have hL0σ : (L0 : ℝ) ≤ x ^ ((5 * θ - 3) / 2 - ε) := by
    rw [hL0def]
    exact Nat.floor_le (le_of_lt (Real.rpow_pos_of_pos hxpos _))
  have hL0x : (L0 : ℝ) ≤ x := by
    refine hL0σ.trans ?_
    have h := Real.rpow_le_rpow_of_exponent_le hx1 hσ1
    simpa using h
  have hQx : (Q : ℝ) ≤ x := by
    have hLb : (0 : ℝ) < L ^ B := Real.rpow_pos_of_pos hLpos B
    have h1 : (Q : ℝ) ≤ x ^ (θ - 1 / 2) / L ^ B := by
      rw [hQdef]
      exact Nat.floor_le (by positivity)
    have h2 : x ^ (θ - 1 / 2) ≤ x := by
      have h := Real.rpow_le_rpow_of_exponent_le hx1 (by linarith : θ - 1 / 2 ≤ 1)
      simpa using h
    have h3 : (1 : ℝ) ≤ L ^ B := Real.one_le_rpow hlog1 (le_of_lt hB)
    have h4 : x ^ (θ - 1 / 2) / L ^ B ≤ x := by
      have hx2 : (0 : ℝ) ≤ x ^ (θ - 1 / 2) := le_of_lt (Real.rpow_pos_of_pos hxpos _)
      calc x ^ (θ - 1 / 2) / L ^ B ≤ x ^ (θ - 1 / 2) / 1 :=
            div_le_div_of_nonneg_left hx2 (by norm_num) h3
        _ = x ^ (θ - 1 / 2) := by ring
        _ ≤ x := h2
    exact h1.trans h4
  have hHle : H ≤ 1 + L := by
    have h1 : H = (harmonic L0 : ℝ) := by
      rw [hHdef, harmonic_eq_sum_Icc]
      simp [one_div]
    have h2 : (harmonic L0 : ℝ) ≤ 1 + Real.log (L0 : ℝ) := harmonic_le_one_add_log L0
    have h3 : Real.log (L0 : ℝ) ≤ L := by
      rcases Nat.eq_zero_or_pos L0 with h0 | h0
      · rw [h0]; simp only [Nat.cast_zero, Real.log_zero]; linarith
      · rw [hL]
        exact Real.log_le_log (by exact_mod_cast h0) hL0x
    rw [h1]; linarith
  have hPhi : ∑ q ∈ S, (1 : ℝ) / (q.totient : ℝ) ≤ C * (1 + L) := by
    have hsub : S ⊆ Icc 1 Q := filter_subset _ _
    have h1 : ∑ q ∈ S, (1 : ℝ) / (q.totient : ℝ) ≤
        ∑ q ∈ Icc 1 Q, (1 : ℝ) / (q.totient : ℝ) :=
      sum_le_sum_of_subset_of_nonneg hsub (fun q _ _ => by positivity)
    have h2 : ∑ q ∈ Icc 1 Q, (1 : ℝ) / (q.totient : ℝ) ≤
        C * (1 + Real.log (Q : ℝ)) := hC Q
    have h3 : Real.log (Q : ℝ) ≤ L := by
      rcases Nat.eq_zero_or_pos Q with h0 | h0
      · rw [h0]; simp only [Nat.cast_zero, Real.log_zero]; linarith
      · rw [hL]
        exact Real.log_le_log (by exact_mod_cast h0) hQx
    nlinarith [h1, h2, h3]
  have hTq : ∀ q : ℕ, |∑ l ∈ (Icc 1 L0).filter (fun l => l.Coprime q),
        g l * wuE0 (z q) (h q) q l|
      ≤ (Real.log (2 * x) + 1) * (h q) * H + Real.log (2 * x) * (L0 : ℝ) := by
    intro q
    have hstep1 : |∑ l ∈ (Icc 1 L0).filter (fun l => l.Coprime q),
          g l * wuE0 (z q) (h q) q l|
        ≤ ∑ l ∈ (Icc 1 L0).filter (fun l => l.Coprime q),
            ((h q / (l : ℝ) + 1) * Real.log (2 * x) + h q / (l : ℝ)) := by
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum (fun l hl => ?_))
      have hl1 : 1 ≤ l := (mem_Icc.mp (mem_filter.mp hl).1).1
      have h3 : |wuE0 (z q) (h q) q l| ≤
          (h q / (l : ℝ) + 1) * Real.log (2 * x) + h q / (l : ℝ) :=
        abs_wuE0_le (hh0 q) hl1 (hz0 q) (hzle q) (hhx q) h12x
      calc |g l * wuE0 (z q) (h q) q l| = |g l| * |wuE0 (z q) (h q) q l| := abs_mul _ _
        _ ≤ 1 * |wuE0 (z q) (h q) q l| := mul_le_mul_of_nonneg_right (hg l) (abs_nonneg _)
        _ ≤ _ := by rw [one_mul]; exact h3
    have hstep2 : ∑ l ∈ (Icc 1 L0).filter (fun l => l.Coprime q),
            ((h q / (l : ℝ) + 1) * Real.log (2 * x) + h q / (l : ℝ))
        ≤ ∑ l ∈ Icc 1 L0, ((h q / (l : ℝ) + 1) * Real.log (2 * x) + h q / (l : ℝ)) := by
      refine sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun l hl _ => ?_)
      have hl1 : 1 ≤ l := (mem_Icc.mp hl).1
      have hlR : (0 : ℝ) < (l : ℝ) := by exact_mod_cast hl1
      have ha : (0 : ℝ) ≤ h q / (l : ℝ) := div_nonneg (hh0 q) (le_of_lt hlR)
      have hb : (0 : ℝ) ≤ (h q / (l : ℝ) + 1) := by linarith
      exact add_nonneg (mul_nonneg hb hlog2x0) ha
    have hstep3 : ∑ l ∈ Icc 1 L0, ((h q / (l : ℝ) + 1) * Real.log (2 * x) + h q / (l : ℝ))
        = (Real.log (2 * x) + 1) * (h q) * H + Real.log (2 * x) * (L0 : ℝ) := by
      have hpt : ∀ l ∈ Icc 1 L0, ((h q / (l : ℝ) + 1) * Real.log (2 * x) + h q / (l : ℝ))
          = (Real.log (2 * x) * h q + h q) * (1 / (l : ℝ)) + Real.log (2 * x) := by
        intro l hl; ring
      rw [sum_congr rfl hpt, sum_inv_Icc, hHdef]
      ring
    exact hstep1.trans (hstep2.trans (le_of_eq hstep3))
  set Cst := (Real.log (2 * x) + 1) * H * (x ^ θ / L ^ (A + 3)) +
      Real.log (2 * x) * (L0 : ℝ) with hCst
  have hCst0 : 0 ≤ Cst := by
    rw [hCst]
    have h1 : (0 : ℝ) ≤ (Real.log (2 * x) + 1) * H * (x ^ θ / L ^ (A + 3)) := by positivity
    have h2 : (0 : ℝ) ≤ Real.log (2 * x) * (L0 : ℝ) := by positivity
    linarith
  have hsum1 : ∑ q ∈ S, (1 / (q.totient : ℝ)) *
        |∑ l ∈ (Icc 1 L0).filter (fun l => l.Coprime q), g l * wuE0 (z q) (h q) q l|
      ≤ Cst * ∑ q ∈ S, (1 / (q.totient : ℝ)) := by
    have hstep : ∀ q ∈ S, (1 / (q.totient : ℝ)) *
          |∑ l ∈ (Icc 1 L0).filter (fun l => l.Coprime q), g l * wuE0 (z q) (h q) q l|
        ≤ (1 / (q.totient : ℝ)) * Cst := by
      intro q hqS
      have hφ : (0 : ℝ) ≤ 1 / (q.totient : ℝ) := by positivity
      have hlt : h q < x ^ θ / L ^ (A + 3) := (mem_filter.mp hqS).2
      have h1 : (Real.log (2 * x) + 1) * (h q) ≤
          (Real.log (2 * x) + 1) * (x ^ θ / L ^ (A + 3)) :=
        mul_le_mul_of_nonneg_left (le_of_lt hlt) (by linarith)
      have hmono : (Real.log (2 * x) + 1) * (h q) * H ≤
          (Real.log (2 * x) + 1) * (x ^ θ / L ^ (A + 3)) * H :=
        mul_le_mul_of_nonneg_right h1 hH0
      have h2 : (Real.log (2 * x) + 1) * (h q) * H + Real.log (2 * x) * (L0 : ℝ) ≤ Cst := by
        rw [hCst]; linarith
      calc (1 / (q.totient : ℝ)) *
            |∑ l ∈ (Icc 1 L0).filter (fun l => l.Coprime q), g l * wuE0 (z q) (h q) q l|
          ≤ (1 / (q.totient : ℝ)) *
              ((Real.log (2 * x) + 1) * (h q) * H + Real.log (2 * x) * (L0 : ℝ)) :=
            mul_le_mul_of_nonneg_left (hTq q) hφ
        _ ≤ (1 / (q.totient : ℝ)) * Cst := mul_le_mul_of_nonneg_left h2 hφ
    calc ∑ q ∈ S, (1 / (q.totient : ℝ)) *
          |∑ l ∈ (Icc 1 L0).filter (fun l => l.Coprime q), g l * wuE0 (z q) (h q) q l|
        ≤ ∑ q ∈ S, (1 / (q.totient : ℝ)) * Cst := sum_le_sum hstep
      _ = Cst * ∑ q ∈ S, (1 / (q.totient : ℝ)) := by
          rw [mul_sum]
          exact sum_congr rfl (fun q _ => by ring)
  have hSigEps : x ^ ((5 * θ - 3) / 2 - ε) * x ^ ε = x ^ ((5 * θ - 3) / 2) := by
    rw [← Real.rpow_add hxpos, show (5 * θ - 3) / 2 - ε + ε = (5 * θ - 3) / 2 by ring]
  have hSigLe : x ^ ((5 * θ - 3) / 2 - ε) ≤ x ^ θ / x ^ ε := by
    have hp : (0 : ℝ) < x ^ ε := Real.rpow_pos_of_pos hxpos ε
    rw [le_div_iff₀ hp, hSigEps]
    exact Real.rpow_le_rpow_of_exponent_le hx1 hσθ
  have hpowA1 : L ^ (A + 1) = L ^ A * L := by
    rw [show A + 1 = A + (1 : ℝ) by ring, Real.rpow_add hLpos, Real.rpow_one]
  have hpowA2 : L ^ (A + 2) = L ^ A * L ^ 2 := by
    have e1 : L ^ (A + 2) = L ^ A * L ^ (2 : ℝ) := by
      rw [show A + 2 = A + 2 by ring, Real.rpow_add hLpos]
    rw [e1, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have hpowA3 : L ^ (A + 3) = L ^ (A + 1) * L ^ 2 := by
    have e1 : L ^ (A + 3) = L ^ (A + 1) * L ^ (2 : ℝ) := by
      rw [show A + 3 = (A + 1) + 2 by ring, Real.rpow_add hLpos]
    rw [e1, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have hLH : (Real.log (2 * x) + 1) * H ≤ 6 * L ^ 2 := by
    have ha : Real.log (2 * x) + 1 ≤ 3 * L := by linarith
    have hb : H ≤ 2 * L := by linarith
    calc (Real.log (2 * x) + 1) * H ≤ (3 * L) * (2 * L) :=
          mul_le_mul ha hb hH0 (by linarith)
      _ = 6 * L ^ 2 := by ring
  have hkey : 4 * C * L ^ 2 / x ^ ε ≤ 1 / L ^ A := by
    have hLa : (0 : ℝ) < L ^ A := Real.rpow_pos_of_pos hLpos A
    have hL2p : (0 : ℝ) < L ^ 2 := by positivity
    have h1 : 4 * C * L ^ 2 / x ^ ε =
        (4 * C / (12 * C + 2)) * ((12 * C + 2) * L ^ (A + 2) / x ^ ε) / L ^ A := by
      rw [hpowA2]
      field_simp
    rw [h1]
    have h2 : 4 * C / (12 * C + 2) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith
    have h3 : (12 * C + 2) * L ^ (A + 2) / x ^ ε ≤ 1 := by
      rw [div_le_one (by positivity)]; exact hbig
    have h4 : (0 : ℝ) ≤ 4 * C / (12 * C + 2) := by positivity
    have h5 : (0 : ℝ) ≤ (12 * C + 2) * L ^ (A + 2) / x ^ ε := by positivity
    calc (4 * C / (12 * C + 2)) * ((12 * C + 2) * L ^ (A + 2) / x ^ ε) / L ^ A
        ≤ 1 * 1 / L ^ A :=
          div_le_div_of_nonneg_right (mul_le_mul h2 h3 h5 (by norm_num)) (le_of_lt hLa)
      _ = 1 / L ^ A := by ring
  have hfinal : Cst * (C * (1 + L)) ≤ (12 * C + 2) * (x ^ θ / L ^ A) := by
    have h1 : (Real.log (2 * x) + 1) * H * (x ^ θ / L ^ (A + 3)) ≤
        6 * (x ^ θ / L ^ (A + 1)) := by
      have h2 := mul_le_mul_of_nonneg_right hLH
        (by positivity : (0 : ℝ) ≤ x ^ θ / L ^ (A + 3))
      have h3 : (6 * L ^ 2) * (x ^ θ / L ^ (A + 3)) = 6 * (x ^ θ / L ^ (A + 1)) := by
        rw [hpowA3]
        field_simp
      linarith [h2, h3]
    have h2 : Real.log (2 * x) * (L0 : ℝ) ≤ 2 * L * x ^ ((5 * θ - 3) / 2 - ε) :=
      mul_le_mul hlog2le hL0σ (Nat.cast_nonneg _) (by linarith)
    have h3 : Cst ≤ 6 * (x ^ θ / L ^ (A + 1)) + 2 * L * x ^ ((5 * θ - 3) / 2 - ε) := by
      rw [hCst]; linarith
    have h4 : (0 : ℝ) ≤ 6 * (x ^ θ / L ^ (A + 1)) + 2 * L * x ^ ((5 * θ - 3) / 2 - ε) := by
      positivity
    have h5 : C * (1 + L) ≤ 2 * C * L := by nlinarith [hCpos, hLpos]
    have h6 : (0 : ℝ) ≤ 2 * C * L := by positivity
    have h7 : (0 : ℝ) ≤ 4 * C * L ^ 2 := by positivity
    have h8 : (0 : ℝ) ≤ x ^ θ := le_of_lt hxθpos
    have h9 : (0 : ℝ) ≤ x ^ θ / L ^ A := by positivity
    calc Cst * (C * (1 + L))
        ≤ (6 * (x ^ θ / L ^ (A + 1)) + 2 * L * x ^ ((5 * θ - 3) / 2 - ε)) * (2 * C * L) :=
          mul_le_mul h3 h5 (by positivity) h4
      _ = 12 * C * (x ^ θ / L ^ A) + 4 * C * L ^ 2 * x ^ ((5 * θ - 3) / 2 - ε) := by
          rw [hpowA1]
          field_simp
          ring
      _ ≤ 12 * C * (x ^ θ / L ^ A) + 4 * C * L ^ 2 * (x ^ θ / x ^ ε) := by
          have hx := mul_le_mul_of_nonneg_left hSigLe h7
          linarith [hx]
      _ = 12 * C * (x ^ θ / L ^ A) + (4 * C * L ^ 2 / x ^ ε) * x ^ θ := by
          field_simp
      _ ≤ 12 * C * (x ^ θ / L ^ A) + (1 / L ^ A) * x ^ θ := by
          have hx := mul_le_mul_of_nonneg_right hkey h8
          linarith [hx]
      _ = (12 * C + 1) * (x ^ θ / L ^ A) := by
          field_simp
      _ ≤ (12 * C + 2) * (x ^ θ / L ^ A) :=
          mul_le_mul_of_nonneg_right (by linarith : (12 * C + 1 : ℝ) ≤ 12 * C + 2) h9
  calc ∑ q ∈ S, (1 / (q.totient : ℝ)) *
        |∑ l ∈ (Icc 1 L0).filter (fun l => l.Coprime q), g l * wuE0 (z q) (h q) q l|
      ≤ Cst * ∑ q ∈ S, (1 / (q.totient : ℝ)) := hsum1
    _ ≤ Cst * (C * (1 + L)) := mul_le_mul_of_nonneg_left hPhi hCst0
    _ ≤ (12 * C + 2) * (x ^ θ / L ^ A) := hfinal
    _ = (12 * C + 2) * x ^ θ / L ^ A := by ring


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
  intro θ ε A B hε hθ hθ1 hA hB
  obtain ⟨K, hK, x0, H⟩ := LeanLab.Cai2002.leaf_split118_wu_R1_principal θ ε A B hε hθ hθ1 hA hB
  refine ⟨K, hK, x0, fun x hx g hg h z hh hz => ?_⟩
  refine le_trans ?_ (H x hx g hg h z hh hz)
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
    (fun q _ _ => mul_nonneg (div_nonneg zero_le_one (Nat.cast_nonneg _)) (abs_nonneg _))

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
