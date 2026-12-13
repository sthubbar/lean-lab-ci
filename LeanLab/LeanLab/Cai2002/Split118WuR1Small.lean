/-
Proof of the MEDIUM LEAF `leaf_split118_wu_R1_small_h`, Split118WuR1.lean:
J. Wu, Theoremes generalises de Bombieri-Vinogradov dans les petits intervalles,
Quart. J. Math. Oxford 44 (1993), 109 to 128, display 3.3, page 117, the moduli q at which
h q is below y / log^(A+3) x, y = x^theta. ROUTE BURST burst-20261210, session S3, unit S3-01.

The argument is the trivial bound written in the doc comment of the LEAF:

* `wuE0_abs_le`: for h at least 0, z at least 1 and l at least 1, the interval z < l n <= z + h
  holds at most h/l + 1 integers n, each with Lambda(n) at most log (z + h), so
  |E(z, h, l; chi_0)| is at most log (z + h) (h/l + 1) + h/l.
* `wuR1_inner_le`: the sum over l at most L, with |g l| at most one, is at most
  (c + 1) h (1 + log L) + c L for c = log (z + h).
* `wuR1_sum_inv_totient_le`: the sum of 1/phi(q) over q at most M is at most 3 (1 + log M),
  the identity 1/phi(q) = (1/q) sum over r | q of mu(r)^2/phi(r), Riesel and Vaughan 1983
  display 8.14, and the Euler product bound for the sum of mu(r)^2/(r phi(r)). The same
  argument as `LeanLab.ChenExplicit.D1552.sum_inv_totient_le_two_log`, with the cruder constant
  e in place of 2 so that only the light module RieselVaughan1983.OddSums is imported.
* `wuR1_small_h_proved`: the exact statement of `leaf_split118_wu_R1_small_h`, with K = 37.

No new definition. AI wrote the Lean code. Binary Goldbach is OPEN.
-/
import LeanLab.Cai2002.Split118WuR1
import LeanLab.RieselVaughan1983.OddSums

open Filter Finset Real
open scoped ArithmeticFunction.Moebius
noncomputable section
namespace LeanLab.Cai2002

open LeanLab.RieselVaughan1983.OddSums in
/-- Riesel and Vaughan 1983, the Euler product bound behind display 2.25, for all r:
the sum of mu(r)^2 / (r phi(r)) over r at most B is at most e. -/
theorem wuR1_sum_mu_sq_inv_mul_totient_le (B : ℕ) :
    ∑ r ∈ Icc 1 B, ((μ r : ℝ)) ^ 2 / ((r : ℝ) * (r.totient : ℝ)) ≤ Real.exp 1 := by
  let S := (Icc 2 B).filter Nat.Prime
  let R := (Icc 1 B).filter Squarefree
  have hsplit : (∑ r ∈ Icc 1 B, ((μ r : ℝ)) ^ 2 / ((r : ℝ) * (r.totient : ℝ))) =
      ∑ r ∈ R, ∏ p ∈ r.primeFactors, h10 p := by
    rw [show (∑ r ∈ R, ∏ p ∈ r.primeFactors, h10 p) =
        ∑ r ∈ Icc 1 B, if Squarefree r then ∏ p ∈ r.primeFactors, h10 p else 0 from sum_filter _ _]
    apply sum_congr rfl
    intro r _
    split_ifs with hs
    · have hm : ((μ r : ℝ)) ^ 2 = 1 := by
        exact_mod_cast ArithmeticFunction.moebius_sq_eq_one_of_squarefree hs
      rw [hm, inv_mul_totient_eq hs]
    · rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hs]; simp
  have hinj : Set.InjOn (fun r : ℕ => r.primeFactors) (R : Set ℕ) := by
    intro a ha b hb hab
    have ea := Nat.prod_primeFactors_of_squarefree (mem_filter.mp ha).2
    have eb := Nat.prod_primeFactors_of_squarefree (mem_filter.mp hb).2
    change a.primeFactors = b.primeFactors at hab
    rw [← ea, ← eb, hab]
  have hsub : R.image Nat.primeFactors ⊆ S.powerset := by
    intro T hT
    obtain ⟨r, hr, rfl⟩ := mem_image.mp hT
    apply mem_powerset.mpr
    intro p hp
    have hrB := mem_Icc.mp (mem_filter.mp hr).1
    have hpp := Nat.prime_of_mem_primeFactors hp
    have hpd := Nat.dvd_of_mem_primeFactors hp
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hpp.two_le,
      (Nat.le_of_dvd hrB.1 hpd).trans hrB.2⟩, hpp⟩
  have hS : ∑ p ∈ S, h10 p ≤ 1 := by
    calc ∑ p ∈ S, h10 p ≤ ∑ n ∈ Icc 2 B, h10 n :=
          sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun p _ _ => h10_nonneg p)
      _ ≤ 1 - 1 / (max B 1 : ℕ) := sum_inv_mul_pred_le B
      _ ≤ 1 := by
          have : (0 : ℝ) ≤ 1 / (max B 1 : ℕ) := by positivity
          linarith
  calc
    _ = ∑ r ∈ R, ∏ p ∈ r.primeFactors, h10 p := hsplit
    _ = ∑ T ∈ R.image Nat.primeFactors, ∏ p ∈ T, h10 p :=
        (sum_image (f := fun T : Finset ℕ => ∏ p ∈ T, h10 p) hinj).symm
    _ ≤ ∑ T ∈ S.powerset, ∏ p ∈ T, h10 p :=
      sum_le_sum_of_subset_of_nonneg hsub (fun T _ _ => prod_nonneg (fun p _ => h10_nonneg p))
    _ = ∏ p ∈ S, (1 + h10 p) := (prod_one_add _).symm
    _ ≤ Real.exp (∑ p ∈ S, h10 p) := prod_le_exp h10 h10_nonneg S
    _ ≤ Real.exp 1 := Real.exp_le_exp.mpr hS

/-- The sum of 1/phi(q) over q at most M is at most 3 (1 + log M): the identity 8.14 of
Riesel and Vaughan 1983 and the harmonic sum. -/
theorem wuR1_sum_inv_totient_le (M : ℕ) (hM : 1 ≤ M) :
    ∑ d ∈ Icc 1 M, 1 / (d.totient : ℝ) ≤ 3 * (1 + Real.log M) := by
  let G : ℕ → ℝ := fun r => ((μ r : ℝ)) ^ 2 / (r.totient : ℝ)
  have hG : ∀ r, 0 ≤ G r := fun r => by dsimp [G]; positivity
  have hlog : 0 ≤ 1 + Real.log (M : ℝ) := by
    have h : (1 : ℝ) ≤ M := by exact_mod_cast hM
    linarith [Real.log_nonneg h]
  have hid : ∑ d ∈ Icc 1 M, 1 / (d.totient : ℝ) =
      ∑ d ∈ Icc 1 M, ∑ r ∈ d.divisors, G r * (1 / (d : ℝ)) := by
    apply sum_congr rfl
    intro d hd
    rw [LeanLab.RieselVaughan1983.L10.inv_totient_eq d (mem_Icc.mp hd).1, mul_sum]
    apply sum_congr rfl
    intro r _
    dsimp [G]
    ring
  have hswap : (∑ d ∈ Icc 1 M, ∑ r ∈ d.divisors, G r * (1 / (d : ℝ))) =
      ∑ r ∈ Icc 1 M, ∑ d ∈ (Icc 1 M).filter (fun d => r ∣ d), G r * (1 / (d : ℝ)) := by
    apply sum_comm'
    intro d r
    simp only [mem_Icc, mem_filter, Nat.mem_divisors]
    constructor
    · rintro ⟨⟨hd1, hdM⟩, hrd, _⟩
      exact ⟨⟨⟨hd1, hdM⟩, hrd⟩,
        ⟨Nat.pos_of_dvd_of_pos hrd hd1, (Nat.le_of_dvd hd1 hrd).trans hdM⟩⟩
    · rintro ⟨⟨⟨hd1, hdM⟩, hrd⟩, _⟩
      exact ⟨⟨hd1, hdM⟩, hrd, by omega⟩
  have hinner (r : ℕ) (hr : r ∈ Icc 1 M) :
      ∑ d ∈ (Icc 1 M).filter (fun d => r ∣ d), G r * (1 / (d : ℝ)) ≤
        G r / r * (1 + Real.log M) := by
    have hr1 := (mem_Icc.mp hr).1
    have hrp : (0 : ℝ) < r := by exact_mod_cast hr1
    have hsub : (Icc 1 M).filter (fun d => r ∣ d) ⊆ (Icc 1 M).image (fun n => r * n) := by
      intro d hd
      obtain ⟨hd, ⟨n, rfl⟩⟩ := mem_filter.mp hd
      have hdm := mem_Icc.mp hd
      apply mem_image.mpr
      refine ⟨n, mem_Icc.mpr ⟨?_, ?_⟩, rfl⟩
      · nlinarith
      · have := Nat.le_mul_of_pos_left n hr1
        omega
    have hinj : Set.InjOn (fun n : ℕ => r * n) (Icc 1 M : Set ℕ) := by
      intro a _ b _ hab
      exact Nat.eq_of_mul_eq_mul_left hr1 hab
    calc
      _ ≤ ∑ d ∈ (Icc 1 M).image (fun n => r * n), G r * (1 / (d : ℝ)) :=
        sum_le_sum_of_subset_of_nonneg hsub (fun d _ _ => mul_nonneg (hG r) (by positivity))
      _ = ∑ n ∈ Icc 1 M, G r * (1 / ((r * n : ℕ) : ℝ)) := sum_image hinj
      _ = G r / r * ∑ n ∈ Icc 1 M, 1 / (n : ℝ) := by
        rw [mul_sum]
        apply sum_congr rfl
        intro n _
        push_cast
        ring
      _ ≤ G r / r * (1 + Real.log M) := by
        apply mul_le_mul_of_nonneg_left _ (div_nonneg (hG r) hrp.le)
        simpa only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast,
          one_div] using harmonic_le_one_add_log M
  have he : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
  calc
    _ = ∑ r ∈ Icc 1 M, ∑ d ∈ (Icc 1 M).filter (fun d => r ∣ d), G r * (1 / (d : ℝ)) :=
      hid.trans hswap
    _ ≤ ∑ r ∈ Icc 1 M, G r / r * (1 + Real.log M) := sum_le_sum hinner
    _ = (∑ r ∈ Icc 1 M, ((μ r : ℝ)) ^ 2 / ((r : ℝ) * (r.totient : ℝ))) * (1 + Real.log M) := by
      rw [← sum_mul]
      congr 1
      apply sum_congr rfl
      intro r _
      dsimp [G]
      ring
    _ ≤ 3 * (1 + Real.log M) :=
      mul_le_mul_of_nonneg_right ((wuR1_sum_mu_sq_inv_mul_totient_le M).trans he) hlog

/-- Wu 1993 page 117, the trivial bound for E(z, h, l; chi_0): at most h/l + 1 integers n lie
in z < l n <= z + h, and Lambda(n) is at most log (z + h) for each. -/
theorem wuE0_abs_le (z h : ℝ) (q l : ℕ) (hz : 1 ≤ z) (hh : 0 ≤ h) (hl : 1 ≤ l) :
    |wuE0 z h q l| ≤ Real.log (z + h) * (h / l + 1) + h / l := by
  have hl0 : (0 : ℝ) < l := by exact_mod_cast hl
  have hzh : 1 ≤ z + h := by linarith
  have hc0 : 0 ≤ Real.log (z + h) := Real.log_nonneg hzh
  have hhl : 0 ≤ h / l := div_nonneg hh hl0.le
  unfold wuE0
  set F := (range (⌊z + h⌋₊ + 1)).filter (fun n =>
      z < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ z + h ∧ n.Coprime q) with hF
  set a := ⌊z / l⌋₊ with ha
  set b := ⌊(z + h) / l⌋₊ with hb
  have hFsub : F ⊆ Icc (a + 1) b := by
    intro n hn
    simp only [hF, mem_filter, mem_range] at hn
    obtain ⟨_, h1, h2, _⟩ := hn
    push_cast at h1 h2
    rw [mem_Icc]
    constructor
    · have : z / l < n := by rw [div_lt_iff₀ hl0]; linarith
      have := (Nat.floor_lt (div_nonneg (by linarith) hl0.le)).2 this
      omega
    · apply Nat.le_floor
      rw [le_div_iff₀ hl0]; linarith
  have hab : a ≤ b := Nat.floor_le_floor (div_le_div_of_nonneg_right (by linarith) hl0.le)
  have hcard : (F.card : ℝ) ≤ h / l + 1 := by
    have h1 : F.card ≤ b - a := by
      have := card_le_card hFsub
      rw [Nat.card_Icc] at this
      omega
    have h2 : ((b - a : ℕ) : ℝ) = (b : ℝ) - a := by rw [Nat.cast_sub hab]
    have h3 : (b : ℝ) ≤ (z + h) / l := Nat.floor_le (div_nonneg (by linarith) hl0.le)
    have h4 : z / l < (a : ℝ) + 1 := Nat.lt_floor_add_one _
    have h5 : (z + h) / l = z / l + h / l := by ring
    calc (F.card : ℝ) ≤ ((b - a : ℕ) : ℝ) := by exact_mod_cast h1
      _ ≤ h / l + 1 := by rw [h2]; linarith
  have hterm : ∀ n ∈ F, (ArithmeticFunction.vonMangoldt n : ℝ) ≤ Real.log (z + h) := by
    intro n hn
    simp only [hF, mem_filter, mem_range] at hn
    obtain ⟨_, _, h2, _⟩ := hn
    refine (ArithmeticFunction.vonMangoldt_le_log).trans ?_
    rcases Nat.eq_zero_or_pos n with h0 | h0
    · subst h0; simpa using hc0
    · apply Real.log_le_log (by exact_mod_cast h0)
      have : (n : ℝ) ≤ ((l * n : ℕ) : ℝ) := by exact_mod_cast Nat.le_mul_of_pos_left n hl
      linarith
  have hS0 : 0 ≤ ∑ n ∈ F, (ArithmeticFunction.vonMangoldt n : ℝ) :=
    sum_nonneg (fun n _ => ArithmeticFunction.vonMangoldt_nonneg)
  have hS1 : ∑ n ∈ F, (ArithmeticFunction.vonMangoldt n : ℝ) ≤ F.card * Real.log (z + h) := by
    have := sum_le_card_nsmul F _ _ hterm
    simpa [nsmul_eq_mul] using this
  rw [abs_le]
  constructor
  · nlinarith
  · nlinarith

/-- Wu 1993 page 117, the sum over l of the trivial bound: with |g l| at most one, the
absolute value of the sum over l at most L, (l, q) = 1, of g(l) E(z, h, l; chi_0) is at most
(log (z + h) + 1) h (1 + log L) + log (z + h) L. -/
theorem wuR1_inner_le (g : ℕ → ℝ) (hg : ∀ n, |g n| ≤ 1) (z h : ℝ) (q L : ℕ)
    (hz : 1 ≤ z) (hh : 0 ≤ h) :
    |∑ l ∈ (Icc 1 L).filter (fun l => l.Coprime q), g l * wuE0 z h q l| ≤
      (Real.log (z + h) + 1) * h * (1 + Real.log L) + Real.log (z + h) * L := by
  have hc0 : 0 ≤ Real.log (z + h) := Real.log_nonneg (by linarith)
  have hsub : (Icc 1 L).filter (fun l => l.Coprime q) ⊆ Icc 1 L := filter_subset _ _
  have hE : ∀ l ∈ Icc 1 L, |wuE0 z h q l| ≤
      (Real.log (z + h) + 1) * h * (1 / (l : ℝ)) + Real.log (z + h) := by
    intro l hl
    have := wuE0_abs_le z h q l hz hh (mem_Icc.mp hl).1
    have e : Real.log (z + h) * (h / l + 1) + h / l =
        (Real.log (z + h) + 1) * h * (1 / (l : ℝ)) + Real.log (z + h) := by ring
    linarith
  have hharm : ∑ l ∈ Icc 1 L, 1 / (l : ℝ) ≤ 1 + Real.log L := by
    simpa only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast,
      one_div] using harmonic_le_one_add_log L
  calc |∑ l ∈ (Icc 1 L).filter (fun l => l.Coprime q), g l * wuE0 z h q l|
      ≤ ∑ l ∈ (Icc 1 L).filter (fun l => l.Coprime q), |g l * wuE0 z h q l| :=
        abs_sum_le_sum_abs _ _
    _ ≤ ∑ l ∈ (Icc 1 L).filter (fun l => l.Coprime q), |wuE0 z h q l| := by
        refine sum_le_sum (fun l _ => ?_)
        rw [abs_mul]
        exact mul_le_of_le_one_left (abs_nonneg _) (hg l)
    _ ≤ ∑ l ∈ Icc 1 L, |wuE0 z h q l| :=
        sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => abs_nonneg _)
    _ ≤ ∑ l ∈ Icc 1 L, ((Real.log (z + h) + 1) * h * (1 / (l : ℝ)) + Real.log (z + h)) :=
        sum_le_sum hE
    _ = (Real.log (z + h) + 1) * h * ∑ l ∈ Icc 1 L, 1 / (l : ℝ) + Real.log (z + h) * L := by
        rw [sum_add_distrib, ← mul_sum, sum_const, Nat.card_Icc, nsmul_eq_mul]
        simp only [add_tsub_cancel_right]
        ring
    _ ≤ (Real.log (z + h) + 1) * h * (1 + Real.log L) + Real.log (z + h) * L := by
        gcongr

/-- The exact statement of `leaf_split118_wu_R1_small_h`, Wu 1993 display 3.3 for the moduli q
with h q below y / log^(A+3) x, PROVED with K = 37 from the three bounds above. -/
theorem wuR1_small_h_proved : type_of% leaf_split118_wu_R1_small_h := by
  intro θ ε A B hε hθ hθ1 hA hB
  refine ⟨37, by norm_num, ?_⟩
  have hlo := (isLittleO_log_rpow_rpow_atTop (A + 2) hε).bound (show (0 : ℝ) < 1 / 12 by norm_num)
  obtain ⟨x0, hx0⟩ := eventually_atTop.1 (hlo.and (eventually_ge_atTop (3 : ℝ)))
  refine ⟨x0, fun x hx g hg h z hh hz => ?_⟩
  obtain ⟨hbig, hx3⟩ := hx0 x hx
  have hx0' : (0 : ℝ) < x := by linarith
  have hx1 : (1 : ℝ) ≤ x := by linarith
  set lx := Real.log x with hlxdef
  have hlx : 1 ≤ lx := by
    rw [hlxdef, Real.le_log_iff_exp_le hx0']
    linarith [Real.exp_one_lt_d9]
  have hlx0 : 0 < lx := by linarith
  -- the little o bound, 12 lx ^ (A + 2) at most x ^ ε
  have hxe : 0 < x ^ ε := Real.rpow_pos_of_pos hx0' ε
  have hbig' : 12 * lx ^ (A + 2) ≤ x ^ ε := by
    rw [Real.norm_of_nonneg (Real.rpow_nonneg hlx0.le _),
      Real.norm_of_nonneg hxe.le] at hbig
    linarith
  set Q := ⌊x ^ (θ - 1 / 2) / lx ^ B⌋₊ with hQ
  set L := ⌊x ^ ((5 * θ - 3) / 2 - ε)⌋₊ with hL
  set Y := x ^ θ / lx ^ (A + 3) with hY
  have hY0 : 0 ≤ Y := by positivity
  -- log bounds
  have hlogL : 1 + Real.log L ≤ 2 * lx := by
    have hLx : (L : ℝ) ≤ x := by
      calc (L : ℝ) ≤ x ^ ((5 * θ - 3) / 2 - ε) := Nat.floor_le (by positivity)
        _ ≤ x ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
        _ = x := Real.rpow_one x
    rcases Nat.eq_zero_or_pos L with h0 | h0
    · rw [h0]; simp; linarith
    · have := Real.log_le_log (by exact_mod_cast h0) hLx
      linarith
  have hM1 : 1 ≤ max Q 1 := le_max_right _ _
  have hlogM : 1 + Real.log (max Q 1 : ℕ) ≤ 2 * lx := by
    have hQx : ((max Q 1 : ℕ) : ℝ) ≤ x := by
      rcases le_total Q 1 with hq | hq
      · rw [max_eq_right hq]; simpa using hx1
      · rw [max_eq_left hq]
        calc (Q : ℝ) ≤ x ^ (θ - 1 / 2) / lx ^ B := Nat.floor_le (by positivity)
          _ ≤ x ^ (θ - 1 / 2) :=
              div_le_self (by positivity) (Real.one_le_rpow hlx hB.le)
          _ ≤ x ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
          _ = x := Real.rpow_one x
    have := Real.log_le_log (by exact_mod_cast hM1) hQx
    linarith
  have htot : ∑ q ∈ Icc 1 Q, 1 / (q.totient : ℝ) ≤ 6 * lx := by
    calc ∑ q ∈ Icc 1 Q, 1 / (q.totient : ℝ) ≤ ∑ q ∈ Icc 1 (max Q 1), 1 / (q.totient : ℝ) :=
          sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc le_rfl (le_max_left _ _))
            (fun _ _ _ => by positivity)
      _ ≤ 3 * (1 + Real.log (max Q 1 : ℕ)) := wuR1_sum_inv_totient_le _ hM1
      _ ≤ 6 * lx := by linarith
  -- the per modulus bound T
  set T := 6 * lx ^ 2 * Y + 2 * lx * L with hT
  have hT0 : 0 ≤ T := by positivity
  have hper : ∀ q ∈ (Icc 1 Q).filter (fun q => h q < x ^ θ / Real.log x ^ (A + 3)),
      1 / (q.totient : ℝ) *
        |∑ l ∈ (Icc 1 L).filter (fun l => l.Coprime q), g l * wuE0 (z q) (h q) q l| ≤
      1 / (q.totient : ℝ) * T := by
    intro q hq
    have hhq : h q < Y := (mem_filter.mp hq).2
    obtain ⟨hh0, hhθ⟩ := hh q
    obtain ⟨hz1, hz2⟩ := hz q
    have hz1' : 1 ≤ z q := by linarith
    have hxθ : x ^ θ ≤ x := by
      calc x ^ θ ≤ x ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx1 hθ1
        _ = x := Real.rpow_one x
    have hc : Real.log (z q + h q) ≤ 2 * lx := by
      have h2x : z q + h q ≤ 2 * x := by linarith
      have := Real.log_le_log (by linarith) h2x
      rw [Real.log_mul (by norm_num) hx0'.ne'] at this
      have : Real.log 2 ≤ lx := Real.log_le_log (by norm_num) (by linarith)
      linarith
    have hc0 : 0 ≤ Real.log (z q + h q) := Real.log_nonneg (by linarith)
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    refine (wuR1_inner_le g hg (z q) (h q) q L hz1' hh0).trans ?_
    have hL0 : (0 : ℝ) ≤ L := Nat.cast_nonneg _
    have hlogL0 : 0 ≤ 1 + Real.log L := by
      rcases Nat.eq_zero_or_pos L with h0 | h0
      · rw [h0]; simp
      · have : (1 : ℝ) ≤ L := by exact_mod_cast h0
        linarith [Real.log_nonneg this]
    have e1 : (Real.log (z q + h q) + 1) * h q * (1 + Real.log L) ≤ (3 * lx) * Y * (2 * lx) := by
      apply mul_le_mul (mul_le_mul (by linarith) hhq.le hh0 (by linarith)) hlogL hlogL0
      positivity
    have e2 : Real.log (z q + h q) * L ≤ 2 * lx * L := mul_le_mul_of_nonneg_right hc hL0
    rw [hT]; nlinarith
  have hsum : ∑ q ∈ (Icc 1 Q).filter (fun q => h q < x ^ θ / Real.log x ^ (A + 3)),
      1 / (q.totient : ℝ) *
        |∑ l ∈ (Icc 1 L).filter (fun l => l.Coprime q), g l * wuE0 (z q) (h q) q l| ≤
      6 * lx * T := by
    calc _ ≤ ∑ q ∈ (Icc 1 Q).filter (fun q => h q < x ^ θ / Real.log x ^ (A + 3)),
          1 / (q.totient : ℝ) * T := sum_le_sum hper
      _ ≤ ∑ q ∈ Icc 1 Q, 1 / (q.totient : ℝ) * T :=
          sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => by positivity)
      _ = (∑ q ∈ Icc 1 Q, 1 / (q.totient : ℝ)) * T := by rw [sum_mul]
      _ ≤ 6 * lx * T := mul_le_mul_of_nonneg_right htot hT0
  refine hsum.trans ?_
  -- the asymptotic comparison
  have hrp3 : lx ^ (A + 3) = lx ^ A * lx ^ 3 := by
    rw [Real.rpow_add hlx0, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have hrp2 : lx ^ (A + 2) = lx ^ A * lx ^ 2 := by
    rw [Real.rpow_add hlx0, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have hlA : 0 < lx ^ A := Real.rpow_pos_of_pos hlx0 A
  have hY' : lx ^ 3 * Y = x ^ θ / lx ^ A := by
    rw [hY, hrp3]; field_simp
  have hLx : (L : ℝ) ≤ x ^ θ / x ^ ε := by
    rw [← Real.rpow_sub hx0']
    calc (L : ℝ) ≤ x ^ ((5 * θ - 3) / 2 - ε) := Nat.floor_le (by positivity)
      _ ≤ x ^ (θ - ε) := Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
  have hsecond : 12 * lx ^ 2 * L ≤ x ^ θ / lx ^ A := by
    have hxθ0 : 0 ≤ x ^ θ := by positivity
    calc 12 * lx ^ 2 * L ≤ 12 * lx ^ 2 * (x ^ θ / x ^ ε) :=
          mul_le_mul_of_nonneg_left hLx (by positivity)
      _ = x ^ θ * (12 * lx ^ 2) / x ^ ε := by ring
      _ ≤ x ^ θ * (12 * lx ^ 2) / (12 * lx ^ (A + 2)) := by
          apply div_le_div_of_nonneg_left (by positivity) (by positivity) hbig'
      _ = x ^ θ / lx ^ A := by rw [hrp2]; field_simp
  have hfirst : 6 * lx * (6 * lx ^ 2 * Y) = 36 * (x ^ θ / lx ^ A) := by
    rw [← hY']; ring
  calc 6 * lx * T = 6 * lx * (6 * lx ^ 2 * Y) + 12 * lx ^ 2 * L := by rw [hT]; ring
    _ ≤ 36 * (x ^ θ / lx ^ A) + x ^ θ / lx ^ A := by rw [hfirst]; linarith
    _ = 37 * x ^ θ / lx ^ A := by ring

#print axioms wuR1_small_h_proved

end LeanLab.Cai2002
