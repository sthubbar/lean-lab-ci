/-
Split of the MEDIUM LEAF `leaf_wu_pp_square_small_l_count`, Split118WuPPParts.lean: the prime
squares with l at most x^(1/3) for one q, J. Wu, Quart. J. Math. Oxford 44 (1993), 109 to 128,
page 111, display 1.5 against display 1.7. ROUTE BURST burst-20261210, session S1, KEEP GOING on
target Cai2002, part p2 of claude/Cai2002-S1-b1210.

* PROVED in part p3, formerly LEAF `leaf_wu_pp2_diff_le_count`, class EASY: the weighted difference over prime squares is at
  most log (2 x) times the number of p with z < l p^2 at most z + h and l p^2 = a mod q.
* LEAF `leaf_wu_sq_class_count`, class MEDIUM: that number is at most
  tau(q) (2 (sqrt(z + h) - sqrt z) / q + 1), by the divisor class argument.
* PROVED `wu_sqrt_window_le`: sqrt(z + h) - sqrt z at most x^(theta - 1/2).
* PROVED `wuPP_square_small_l_count_of_parts`: the exact statement of
  `leaf_wu_pp_square_small_l_count` from the two LEAFs.

No definitions added. AI wrote the Lean code. Binary Goldbach is OPEN.
-/
import LeanLab.Cai2002.Split118WuPPParts

open Filter Finset Real
noncomputable section
namespace LeanLab.Cai2002

/-- The window sets of `wuWSum` are nested for h at least 0. -/
theorem wuWSum_window_subset (z h : ℝ) (hh : 0 ≤ h) (q a l : ℕ) :
    (range (⌊z⌋₊ + 1)).filter (fun n => ((l * n : ℕ) : ℝ) ≤ z ∧ l * n ≡ a [MOD q]) ⊆
      (range (⌊z + h⌋₊ + 1)).filter (fun n => ((l * n : ℕ) : ℝ) ≤ z + h ∧ l * n ≡ a [MOD q]) := by
  intro n hn
  simp only [Finset.mem_filter, Finset.mem_range] at hn ⊢
  refine ⟨?_, by linarith [hn.2.1], hn.2.2⟩
  have : ⌊z⌋₊ ≤ ⌊z + h⌋₊ := Nat.floor_le_floor (by linarith)
  omega

/-- Proved here, formerly a LEAF: Wu 1993 page 111, prime squares, one q and one l. `wuWDiff wuPPw2 z h q a l` is the
sum of Lambda(p^2) = log p over primes p with z < l p^2 at most z + h and l p^2 = a mod q, since
the window sets of `wuWSum` are nested for h at least 0; each log p is at most log (2 x) as
p^2 at most z + h at most 2 x, and p at most 2 x. Class EASY. -/
theorem leaf_wu_pp2_diff_le_count :
    ∀ x : ℝ, 2 ≤ x → ∀ q a l : ℕ, 1 ≤ l → ∀ h z : ℝ, 0 ≤ h → h ≤ x → 0 < z → z ≤ x →
      |wuWDiff wuPPw2 z h q a l| ≤ log (2 * x) *
        (((Icc 1 ⌊2 * x⌋₊).filter (fun (p : ℕ) => z < ((l * p ^ 2 : ℕ) : ℝ) ∧
          ((l * p ^ 2 : ℕ) : ℝ) ≤ z + h ∧ l * p ^ 2 ≡ a [MOD q])).card : ℝ) := by
  intro x hx q a l hl h z hh0 hh hz0 hz
  classical
  set S1 := (range (⌊z + h⌋₊ + 1)).filter
    (fun n => ((l * n : ℕ) : ℝ) ≤ z + h ∧ l * n ≡ a [MOD q]) with hS1
  set S0 := (range (⌊z⌋₊ + 1)).filter
    (fun n => ((l * n : ℕ) : ℝ) ≤ z ∧ l * n ≡ a [MOD q]) with hS0
  set P := (Icc 1 ⌊2 * x⌋₊).filter (fun (p : ℕ) => z < ((l * p ^ 2 : ℕ) : ℝ) ∧
          ((l * p ^ 2 : ℕ) : ℝ) ≤ z + h ∧ l * p ^ 2 ≡ a [MOD q]) with hP
  have hsub : S0 ⊆ S1 := wuWSum_window_subset z h hh0 q a l
  have hw0 : ∀ n, 0 ≤ wuPPw2 n := by
    intro n; unfold wuPPw2
    split_ifs <;> simp [ArithmeticFunction.vonMangoldt_nonneg]
  have hdiff : wuWDiff wuPPw2 z h q a l = ∑ n ∈ S1 \ S0, wuPPw2 n := by
    unfold wuWDiff wuWSum
    rw [← hS1, ← hS0, ← Finset.sum_sdiff hsub]; ring
  have hlog : 0 ≤ log (2 * x) := Real.log_nonneg (by linarith)
  set F := (S1 \ S0).filter (fun n => ¬ n.Prime ∧ ∃ p, p.Prime ∧ n = p ^ 2) with hF
  have hsum : ∑ n ∈ S1 \ S0, wuPPw2 n ≤ ∑ n ∈ F, log (2 * x) := by
    rw [hF, Finset.sum_filter]
    refine Finset.sum_le_sum (fun n hn => ?_)
    have hn1 : n ∈ S1 := (Finset.mem_sdiff.mp hn).1
    simp only [hS1, Finset.mem_filter, Finset.mem_range] at hn1
    unfold wuPPw2
    by_cases hp : n.Prime
    · simp [hp]
    · by_cases hs : ∃ p, p.Prime ∧ n = p ^ 2
      · simp only [hp, hs, ite_false, ite_true, not_false_eq_true, and_self]
        obtain ⟨p, hpp, rfl⟩ := hs
        have hn0 : 1 ≤ p ^ 2 := Nat.one_le_pow _ _ hpp.pos
        calc (ArithmeticFunction.vonMangoldt (p ^ 2) : ℝ) ≤ log ((p ^ 2 : ℕ) : ℝ) :=
              ArithmeticFunction.vonMangoldt_le_log
          _ ≤ log (2 * x) := by
              apply Real.log_le_log (by exact_mod_cast hn0)
              have h1 : ((p ^ 2 : ℕ) : ℝ) ≤ ((l * p ^ 2 : ℕ) : ℝ) := by
                exact_mod_cast Nat.le_mul_of_pos_left _ hl
              linarith [hn1.2.1]
      · simp [hp, hs]
  have hFP : F ⊆ P.image (fun p => p ^ 2) := by
    intro n hn
    simp only [hF, Finset.mem_filter, Finset.mem_sdiff] at hn
    obtain ⟨⟨hn1, hn0⟩, -, p, hpp, rfl⟩ := hn
    simp only [hS1, Finset.mem_filter, Finset.mem_range] at hn1
    refine Finset.mem_image.mpr ⟨p, ?_, rfl⟩
    have hp2 : ((p ^ 2 : ℕ) : ℝ) ≤ ((l * p ^ 2 : ℕ) : ℝ) := by
      exact_mod_cast Nat.le_mul_of_pos_left _ hl
    simp only [hP, Finset.mem_filter, Finset.mem_Icc]
    refine ⟨⟨hpp.one_lt.le, ?_⟩, ?_, hn1.2.1, hn1.2.2⟩
    · apply Nat.le_floor
      have : (p : ℝ) ≤ ((p ^ 2 : ℕ) : ℝ) := by
        exact_mod_cast Nat.le_self_pow (by norm_num) p
      linarith [hn1.2.1]
    · by_contra hcon
      push Not at hcon
      apply hn0
      simp only [hS0, Finset.mem_filter, Finset.mem_range]
      refine ⟨?_, hcon, hn1.2.2⟩
      have : p ^ 2 ≤ ⌊z⌋₊ := Nat.le_floor (by linarith)
      omega
  have hcard : (F.card : ℝ) ≤ (P.card : ℝ) := by
    exact_mod_cast (Finset.card_le_card hFP).trans Finset.card_image_le
  rw [hdiff, abs_of_nonneg (Finset.sum_nonneg (fun n _ => hw0 n))]
  calc ∑ n ∈ S1 \ S0, wuPPw2 n ≤ ∑ n ∈ F, log (2 * x) := hsum
    _ = (F.card : ℝ) * log (2 * x) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (P.card : ℝ) * log (2 * x) := mul_le_mul_of_nonneg_right hcard hlog
    _ = _ := by ring

/-- LEAF: Wu 1993 page 111, the count of square roots in a window. The p with
z < l p^2 at most z + h lie in an interval of length (sqrt(z + h) - sqrt z) / sqrt l, at most
Delta = sqrt(z + h) - sqrt z. Fix one p0 in the set, prime to q since a is. For each other p,
q divides (p - p0)(p + p0) since l is prime to q; with d = gcd(p - p0, q), q/d divides p + p0,
so p lies in one class modulo lcm(d, q/d), and gcd(d, q/d) divides 2 p0 and q, hence 2, so
lcm(d, q/d) is at least q/2. At most 2 Delta / q + 1 values of p for each of the tau(q)
divisors d. Class MEDIUM. -/
theorem leaf_wu_sq_class_count :
    ∀ (N q a l : ℕ), 1 ≤ q → 1 ≤ l → l.Coprime q → a.Coprime q → ∀ h z : ℝ, 0 ≤ h → 0 < z →
      (((Icc 1 N).filter (fun (p : ℕ) => z < ((l * p ^ 2 : ℕ) : ℝ) ∧
          ((l * p ^ 2 : ℕ) : ℝ) ≤ z + h ∧ l * p ^ 2 ≡ a [MOD q])).card : ℝ) ≤
        (q.divisors.card : ℝ) * (2 * (√(z + h) - √z) / q + 1) := by
  sorry

/-- The window length: for x/2 < z at most x and 0 at most h at most x^theta,
sqrt(z + h) - sqrt z is at most x^(theta - 1/2), since sqrt x at most sqrt(2 z) at most
sqrt(z + h) + sqrt z and (sqrt(z + h) - sqrt z)(sqrt(z + h) + sqrt z) = h. -/
theorem wu_sqrt_window_le (x θ h z : ℝ) (hx : 0 < x) (hh0 : 0 ≤ h) (hh : h ≤ x ^ θ)
    (hz : x / 2 < z) : √(z + h) - √z ≤ x ^ (θ - 1 / 2) := by
  have hz0 : 0 < z := by linarith
  have hd : 0 ≤ √(z + h) - √z := sub_nonneg.mpr (Real.sqrt_le_sqrt (by linarith))
  have hs : √x ≤ √(z + h) + √z := by
    have h1 : √x ≤ √(2 * z) := Real.sqrt_le_sqrt (by linarith)
    have h2 : √(2 * z) ≤ 2 * √z := by
      rw [show 2 * √z = √(4 * z) by
        rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num,
          Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_le_sqrt (by linarith)
    have h3 : √z ≤ √(z + h) := Real.sqrt_le_sqrt (by linarith)
    linarith
  have hprod : (√(z + h) - √z) * (√(z + h) + √z) = h := by
    have e1 := Real.sq_sqrt (show 0 ≤ z + h by linarith)
    have e2 := Real.sq_sqrt hz0.le
    nlinarith [e1, e2]
  have hsx : 0 < √x := Real.sqrt_pos.mpr hx
  have key : (√(z + h) - √z) * √x ≤ x ^ θ := by
    calc (√(z + h) - √z) * √x ≤ (√(z + h) - √z) * (√(z + h) + √z) :=
          mul_le_mul_of_nonneg_left hs hd
      _ = h := hprod
      _ ≤ x ^ θ := hh
  rw [Real.rpow_sub hx, ← Real.sqrt_eq_rpow, le_div_iff₀ hsx]
  exact key

/-- The exact statement of `leaf_wu_pp_square_small_l_count` from the two LEAFs of this file. -/
theorem wuPP_square_small_l_count_of_parts : type_of% leaf_wu_pp_square_small_l_count := by
  intro θ ε hε hθ hθ1 x hx g hg q a hq ha h z hh0 hh hz1 hz2
  have hx0 : 0 < x := by linarith
  set T := ((Icc 1 ⌊x ^ ((5 * θ - 3) / 2 - ε)⌋₊).filter (fun l => l.Coprime q)).filter
    (fun (l : ℕ) => (l : ℝ) ≤ x ^ (1 / 3 : ℝ)) with hT
  set M := log (2 * x) * (q.divisors.card : ℝ) * (2 * x ^ (θ - 1 / 2) / q + 1) with hM
  have hlog : 0 ≤ log (2 * x) := Real.log_nonneg (by linarith)
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  have hxθ : x ^ θ ≤ x := by
    calc x ^ θ ≤ x ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) hθ1
      _ = x := Real.rpow_one x
  have hW : ∀ l ∈ T, |wuWDiff wuPPw2 z h q a l| ≤ M := by
    intro l hl
    simp only [hT, Finset.mem_filter, Finset.mem_Icc] at hl
    have hl1 : 1 ≤ l := hl.1.1.1
    have e1 := leaf_wu_pp2_diff_le_count x hx q a l hl1 h z hh0 (hh.trans hxθ) (by linarith) hz2
    have e2 := leaf_wu_sq_class_count ⌊2 * x⌋₊ q a l hq hl1 hl.1.2 ha h z hh0 (by linarith)
    have e3 := wu_sqrt_window_le x θ h z hx0 hh0 hh hz1
    have e4 : (q.divisors.card : ℝ) * (2 * (√(z + h) - √z) / q + 1) ≤
        (q.divisors.card : ℝ) * (2 * x ^ (θ - 1 / 2) / q + 1) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      have : 2 * (√(z + h) - √z) / q ≤ 2 * x ^ (θ - 1 / 2) / q :=
        div_le_div_of_nonneg_right (by linarith) hq0.le
      linarith
    calc |wuWDiff wuPPw2 z h q a l| ≤ _ := e1
      _ ≤ log (2 * x) * ((q.divisors.card : ℝ) * (2 * x ^ (θ - 1 / 2) / q + 1)) :=
          mul_le_mul_of_nonneg_left (e2.trans e4) hlog
      _ = M := by rw [hM]; ring
  have hM0 : 0 ≤ M := by
    have : 0 ≤ 2 * x ^ (θ - 1 / 2) / q := by positivity
    rw [hM]; positivity
  have hcard : (T.card : ℝ) ≤ x ^ (1 / 3 : ℝ) := by
    have hsub : T ⊆ Icc 1 ⌊x ^ (1 / 3 : ℝ)⌋₊ := by
      intro l hl
      simp only [hT, Finset.mem_filter, Finset.mem_Icc] at hl
      exact Finset.mem_Icc.mpr ⟨hl.1.1.1, Nat.le_floor hl.2⟩
    have h1 : T.card ≤ ⌊x ^ (1 / 3 : ℝ)⌋₊ := by
      simpa using Finset.card_le_card hsub
    calc (T.card : ℝ) ≤ (⌊x ^ (1 / 3 : ℝ)⌋₊ : ℝ) := by exact_mod_cast h1
      _ ≤ x ^ (1 / 3 : ℝ) := Nat.floor_le (by positivity)
  calc |∑ l ∈ T, g l * wuWDiff wuPPw2 z h q a l|
      ≤ ∑ l ∈ T, |g l * wuWDiff wuPPw2 z h q a l| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ l ∈ T, M := by
        refine Finset.sum_le_sum (fun l hl => ?_)
        rw [abs_mul]
        calc |g l| * |wuWDiff wuPPw2 z h q a l| ≤ 1 * M :=
              mul_le_mul (hg l) (hW l hl) (abs_nonneg _) zero_le_one
          _ = M := one_mul M
    _ = (T.card : ℝ) * M := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ x ^ (1 / 3 : ℝ) * M := mul_le_mul_of_nonneg_right hcard hM0

#print axioms wuWSum_window_subset
#print axioms leaf_wu_pp2_diff_le_count
#print axioms wu_sqrt_window_le
#print axioms wuPP_square_small_l_count_of_parts

end LeanLab.Cai2002
