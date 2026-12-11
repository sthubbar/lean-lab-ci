/-
Split of the MEDIUM LEAF `leaf_wu_pp_square_small_l_count`, Split118WuPPParts.lean: the prime
squares with l at most x^(1/3) for one q, J. Wu, Quart. J. Math. Oxford 44 (1993), 109 to 128,
page 111, display 1.5 against display 1.7. ROUTE BURST burst-20261210, session S1, KEEP GOING on
target Cai2002, part p2 of claude/Cai2002-S1-b1210.

* PROVED in part p3, formerly LEAF `leaf_wu_pp2_diff_le_count`, class EASY: the weighted difference over prime squares is at
  most log (2 x) times the number of p with z < l p^2 at most z + h and l p^2 = a mod q.
* PROVED in part p5, formerly LEAF `leaf_wu_sq_class_count`, class MEDIUM: that number is at most
  tau(q) (2 (sqrt(z + h) - sqrt z) / q + 1), by the divisor class argument.
* PROVED `wu_sqrt_window_le`: sqrt(z + h) - sqrt z at most x^(theta - 1/2).
* PROVED `wuPP_square_small_l_count_of_parts`: the exact statement of
  `leaf_wu_pp_square_small_l_count` from the two LEAFs.

Part p5: `leaf_wu_sq_class_count` PROVED, statement unchanged. With part p4 of
Split118WuPPParts.lean, `wuPP_square_small_l_closed` and `wuPP_negligible_closed`, the exact
statements of `leaf_split118_wu_pp_square_small_l` and `leaf_split118_wu_prime_power_negligible`,
are sorry free.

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

theorem wuS1_key (q x0 A B : ℤ) (hq : q ≠ 0) (hc : IsCoprime x0 q)
    (hA : q ∣ A * (A + 2 * x0)) (hB : q ∣ B * (B + 2 * x0))
    (hg : Int.gcd A q = Int.gcd B q) : q ∣ 2 * (A - B) := by
  set g : ℤ := (Int.gcd A q : ℤ) with hgdef
  have hgpos : 0 < Int.gcd A q := Int.gcd_pos_of_ne_zero_right _ hq
  have hgA : g ∣ A := Int.gcd_dvd_left A q
  have hgq : g ∣ q := Int.gcd_dvd_right A q
  have hgB : g ∣ B := by rw [hgdef, hg]; exact Int.gcd_dvd_left B q
  obtain ⟨e, he⟩ := hgq
  obtain ⟨a', ha'⟩ := hgA
  obtain ⟨b', hb'⟩ := hgB
  have hg0 : g ≠ 0 := by rw [hgdef]; exact_mod_cast hgpos.ne'
  have e2 : q / g = e := by rw [he]; exact Int.mul_ediv_cancel_left _ hg0
  have hcopA : IsCoprime a' e := by
    rw [Int.isCoprime_iff_gcd_eq_one]
    have := Int.gcd_div_gcd_div_gcd hgpos
    rw [← hgdef] at this
    have e1 : A / g = a' := by rw [ha']; exact Int.mul_ediv_cancel_left _ hg0
    rwa [e1, e2] at this
  have hcopB : IsCoprime b' e := by
    rw [Int.isCoprime_iff_gcd_eq_one]
    have hgposB : 0 < Int.gcd B q := hg ▸ hgpos
    have := Int.gcd_div_gcd_div_gcd hgposB
    rw [← hg, ← hgdef] at this
    have e1 : B / g = b' := by rw [hb']; exact Int.mul_ediv_cancel_left _ hg0
    rwa [e1, e2] at this
  have heA : e ∣ A + 2 * x0 := by
    have h' : q ∣ g * (a' * (A + 2 * x0)) := by rw [← mul_assoc, ← ha']; exact hA
    rw [he] at h'
    exact hcopA.symm.dvd_of_dvd_mul_left ((mul_dvd_mul_iff_left hg0).mp h')
  have heB : e ∣ B + 2 * x0 := by
    have h' : q ∣ g * (b' * (B + 2 * x0)) := by rw [← mul_assoc, ← hb']; exact hB
    rw [he] at h'
    exact hcopB.symm.dvd_of_dvd_mul_left ((mul_dvd_mul_iff_left hg0).mp h')
  have heX : e ∣ A - B := by
    have := dvd_sub heA heB
    rwa [show A + 2 * x0 - (B + 2 * x0) = A - B by ring] at this
  have hgX : g ∣ A - B := by rw [ha', hb', ← mul_sub]; exact dvd_mul_right _ _
  -- t = gcd g e divides 2
  set t : ℤ := (Int.gcd g e : ℤ) with htdef
  have htg : t ∣ g := Int.gcd_dvd_left g e
  have hte : t ∣ e := Int.gcd_dvd_right g e
  have ht2 : t ∣ 2 := by
    have h1 : t ∣ A := htg.trans ⟨a', ha'⟩
    have h2 : t ∣ A + 2 * x0 := hte.trans heA
    have h3 : t ∣ 2 * x0 := by
      have := dvd_sub h2 h1
      rwa [show A + 2 * x0 - A = 2 * x0 by ring] at this
    have htq : t ∣ q := htg.trans ⟨e, he⟩
    have hct : IsCoprime x0 t := hc.of_isCoprime_of_dvd_right htq
    exact hct.symm.dvd_of_dvd_mul_right h3
  have hbez : t = g * Int.gcdA g e + e * Int.gcdB g e := Int.gcd_eq_gcd_ab g e
  have hqXt : q ∣ (A - B) * t := by
    rw [hbez, he]
    obtain ⟨u, hu⟩ := heX
    obtain ⟨v, hv⟩ := hgX
    refine ⟨u * Int.gcdA g e + v * Int.gcdB g e, ?_⟩
    have : (A - B) * (g * Int.gcdA g e + e * Int.gcdB g e)
        = g * (A - B) * Int.gcdA g e + e * (A - B) * Int.gcdB g e := by ring
    rw [this]
    conv_lhs => rw [show g * (A - B) * Int.gcdA g e = g * (e * u) * Int.gcdA g e by rw [← hu]]
    conv_lhs => rw [show e * (A - B) * Int.gcdB g e = e * (g * v) * Int.gcdB g e by rw [← hv]]
    ring
  exact hqXt.trans (by rw [mul_comm (A - B) t]; exact mul_dvd_mul_right ht2 _)

theorem wuS1_mod (q : ℕ) (hq : 1 ≤ q) :
    ∃ m : ℕ, 1 ≤ m ∧ (q : ℝ) ≤ 2 * m ∧ ∀ X : ℤ, (q : ℤ) ∣ 2 * X → (m : ℤ) ∣ X := by
  rcases Nat.even_or_odd q with ⟨k, hk⟩ | hodd
  · refine ⟨k, by omega, by rw [hk]; push_cast; linarith, fun X hX => ?_⟩
    rw [hk] at hX; push_cast at hX
    rw [show (k : ℤ) + k = 2 * k by ring] at hX
    exact (mul_dvd_mul_iff_left (by norm_num)).mp hX
  · refine ⟨q, hq, by have : (0:ℝ) ≤ q := by positivity
                      linarith, fun X hX => ?_⟩
    have hc : IsCoprime (q : ℤ) 2 := by
      have : Nat.Coprime q 2 := Nat.coprime_two_right.mpr hodd
      exact Nat.isCoprime_iff_coprime.mpr this
    exact hc.dvd_of_dvd_mul_left hX

/-- Proved here, formerly a LEAF: Wu 1993 page 111, the count of square roots in a window. The p with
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
  intro N q a l hq hl hlq haq h z hh hz
  classical
  set S := (Icc 1 N).filter (fun (p : ℕ) => z < ((l * p ^ 2 : ℕ) : ℝ) ∧
          ((l * p ^ 2 : ℕ) : ℝ) ≤ z + h ∧ l * p ^ 2 ≡ a [MOD q]) with hSdef
  have hΔ : 0 ≤ √(z + h) - √z := sub_nonneg.mpr (Real.sqrt_le_sqrt (by linarith))
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  have hB0 : 0 ≤ 2 * (√(z + h) - √z) / q + 1 := by positivity
  obtain ⟨m, hm1, hqm, hmdiv⟩ := wuS1_mod q hq
  rcases S.eq_empty_or_nonempty with h0 | ⟨p0, hp0⟩
  · rw [h0]; simp only [Finset.card_empty, Nat.cast_zero]; positivity
  have hp0' := (Finset.mem_filter.mp hp0).2.2.2
  have hcop0 : IsCoprime (p0 : ℤ) (q : ℤ) := by
    rw [Nat.isCoprime_iff_coprime]
    have hg : Nat.gcd (l * p0 ^ 2) q = 1 := by rw [Nat.ModEq.gcd_eq hp0']; exact haq
    have h2 : Nat.Coprime (p0 ^ 2) q := Nat.Coprime.coprime_mul_left hg
    exact Nat.Coprime.coprime_dvd_left (dvd_pow_self p0 two_ne_zero) h2
  have hsq : ∀ p ∈ S, (q : ℤ) ∣ ((p : ℤ) - p0) * (((p : ℤ) - p0) + 2 * p0) := by
    intro p hp
    have hp' := (Finset.mem_filter.mp hp).2.2.2
    have h1 : l * p0 ^ 2 ≡ l * p ^ 2 [MOD q] := hp0'.trans hp'.symm
    have h2 : p0 ^ 2 ≡ p ^ 2 [MOD q] :=
      Nat.ModEq.cancel_left_of_coprime (by rw [Nat.gcd_comm]; exact hlq) h1
    have h3 := (Nat.modEq_iff_dvd.mp h2)
    push_cast at h3
    rw [show ((p : ℤ) - p0) * (((p : ℤ) - p0) + 2 * p0) = (p : ℤ) ^ 2 - (p0 : ℤ) ^ 2 by ring]
    exact h3
  set f : ℕ → ℕ := fun p => Int.gcd ((p : ℤ) - p0) q with hf
  have hmaps : ∀ p ∈ S, f p ∈ q.divisors := by
    intro p _
    rw [Nat.mem_divisors]
    refine ⟨?_, by omega⟩
    exact Int.natCast_dvd_natCast.mp (Int.gcd_dvd_right _ _)
  have hfib : ∀ d ∈ q.divisors, ((S.filter (fun p => f p = d)).card : ℝ) ≤
      2 * (√(z + h) - √z) / q + 1 := by
    intro d _
    have hl1 : (1 : ℝ) ≤ √(l : ℝ) := by
      rw [show (1 : ℝ) = √1 by simp]; exact Real.sqrt_le_sqrt (by exact_mod_cast hl)
    have hl0 : 0 < √(l : ℝ) := by linarith
    have hH : 0 ≤ (√(z + h) - √z) / √(l : ℝ) := by positivity
    have key := wuPP_card_le_of_modEq (S.filter (fun p => f p = d)) m hm1 (√z / √(l : ℝ))
      ((√(z + h) - √z) / √(l : ℝ)) hH ?_ ?_
    · refine key.trans ?_
      have hm0 : (0 : ℝ) < m := by exact_mod_cast hm1
      have a1 : (√(z + h) - √z) / √(l : ℝ) ≤ √(z + h) - √z :=
        div_le_self hΔ hl1
      have a2 : (√(z + h) - √z) / √(l : ℝ) / m ≤ (√(z + h) - √z) / m :=
        div_le_div_of_nonneg_right a1 hm0.le
      have a3 : (√(z + h) - √z) / m = 2 * (√(z + h) - √z) / (2 * m) := by
        field_simp
      have a4 : 2 * (√(z + h) - √z) / (2 * m) ≤ 2 * (√(z + h) - √z) / q :=
        div_le_div_of_nonneg_left (by linarith) hq0 hqm
      linarith
    · intro p hp
      have hpS := (Finset.mem_filter.mp hp).1
      have hc := (Finset.mem_filter.mp hpS).2
      obtain ⟨hza, hzb, _⟩ := hc
      push_cast at hza hzb
      have hsl : √((l : ℝ) * (p : ℝ) ^ 2) = √(l : ℝ) * p := by
        rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
      have u1 : √z < √(l : ℝ) * p := by
        rw [← hsl]; exact Real.sqrt_lt_sqrt hz.le hza
      have u2 : √(l : ℝ) * p ≤ √(z + h) := by
        rw [← hsl]; exact Real.sqrt_le_sqrt hzb
      constructor
      · rw [div_lt_iff₀ hl0]; linarith
      · rw [← add_div, le_div_iff₀ hl0]; linarith
    · intro p1 hp1 p2 hp2
      have hd1 := (Finset.mem_filter.mp hp1).2
      have hd2 := (Finset.mem_filter.mp hp2).2
      have k := wuS1_key (q : ℤ) (p0 : ℤ) ((p2 : ℤ) - p0) ((p1 : ℤ) - p0)
        (by exact_mod_cast (show q ≠ 0 by omega)) hcop0
        (hsq p2 (Finset.mem_filter.mp hp2).1) (hsq p1 (Finset.mem_filter.mp hp1).1)
        (by simp only [hf] at hd1 hd2; rw [hd1, hd2])
      rw [Nat.modEq_iff_dvd]
      have := hmdiv _ k
      rwa [show (p2 : ℤ) - p0 - ((p1 : ℤ) - p0) = (p2 : ℤ) - p1 by ring] at this
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  push_cast
  calc ∑ d ∈ q.divisors, ((S.filter (fun p => f p = d)).card : ℝ)
      ≤ ∑ d ∈ q.divisors, (2 * (√(z + h) - √z) / q + 1) := Finset.sum_le_sum hfib
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]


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

/-- The exact statement of `leaf_split118_wu_pp_square_small_l` of Split118WuPP.lean, with the
count of this file in place of the LEAF `leaf_wu_pp_square_small_l_count`. -/
theorem wuPP_square_small_l_closed : type_of% leaf_split118_wu_pp_square_small_l := by
  intro θ ε A B hε hθ hθ1 hA hB
  obtain ⟨K, hK, x0, H⟩ := leaf_wu_pp_square_small_l_qsum θ ε A B hε hθ hθ1 hA hB
  refine ⟨K, hK, max x0 2, fun x hx g hg a h z ha hh hz => ?_⟩
  have hx2 : 2 ≤ x := (le_max_right _ _).trans hx
  refine le_trans (Finset.sum_le_sum (fun q hq => ?_)) (H x ((le_max_left _ _).trans hx))
  have hq1 : 1 ≤ q := (Finset.mem_Icc.mp hq).1
  exact wuPP_square_small_l_count_of_parts θ ε hε hθ hθ1 x hx2 g hg q (a q) hq1 (ha q) (h q) (z q)
    (hh q).1 (hh q).2 (hz q).1 (hz q).2

/-- The exact statement of `leaf_split118_wu_prime_power_negligible` of Split118WuPsi.lean from
the three closed cases: the prime power part of Wu 1993 page 111, display 1.5 against 1.7. -/
theorem wuPP_negligible_closed : type_of% leaf_split118_wu_prime_power_negligible := by
  intro θ ε A B hε hθ hθ1 hA hB
  obtain ⟨K1, hK1, x1, H1⟩ := wuPP_square_small_l_closed θ ε A B hε hθ hθ1 hA hB
  obtain ⟨K2, hK2, x2, H2⟩ := wuPP_square_large_l_of_parts θ ε A B hε hθ hθ1 hA hB
  obtain ⟨K3, hK3, x3, H3⟩ := wuPP_higher_of_parts θ ε A B hε hθ hθ1 hA hB
  refine ⟨K1 + K2 + K3, by positivity, max x1 (max x2 x3), fun x hx g hg a h z ha hh hz => ?_⟩
  have e1 := H1 x ((le_max_left _ _).trans hx) g hg a h z ha hh hz
  have e2 := H2 x (((le_max_left _ _).trans (le_max_right _ _)).trans hx) g hg a h z ha hh hz
  have e3 := H3 x (((le_max_right _ _).trans (le_max_right _ _)).trans hx) g hg a h z ha hh hz
  calc _ ≤ ∑ q ∈ Icc 1 ⌊x ^ (θ - 1 / 2) / log x ^ B⌋₊,
        ((|∑ l ∈ ((Icc 1 ⌊x ^ ((5 * θ - 3) / 2 - ε)⌋₊).filter (fun l => l.Coprime q)).filter
              (fun (l : ℕ) => (l : ℝ) ≤ x ^ (1 / 3 : ℝ)),
            g l * wuWDiff wuPPw2 (z q) (h q) q (a q) l| +
          |∑ l ∈ ((Icc 1 ⌊x ^ ((5 * θ - 3) / 2 - ε)⌋₊).filter (fun l => l.Coprime q)).filter
              (fun (l : ℕ) => x ^ (1 / 3 : ℝ) < (l : ℝ)),
            g l * wuWDiff wuPPw2 (z q) (h q) q (a q) l|) +
          |∑ l ∈ (Icc 1 ⌊x ^ ((5 * θ - 3) / 2 - ε)⌋₊).filter (fun l => l.Coprime q),
            g l * wuWDiff wuPPw3 (z q) (h q) q (a q) l|) := by
        refine Finset.sum_le_sum (fun q _ => ?_)
        set T := (Icc 1 ⌊x ^ ((5 * θ - 3) / 2 - ε)⌋₊).filter (fun l => l.Coprime q) with hT
        have hsplit : ∑ l ∈ T, g l * wuPPDiff (z q) (h q) q (a q) l =
            (∑ l ∈ T.filter (fun (l : ℕ) => (l : ℝ) ≤ x ^ (1 / 3 : ℝ)),
                g l * wuWDiff wuPPw2 (z q) (h q) q (a q) l +
              ∑ l ∈ T.filter (fun (l : ℕ) => ¬ (l : ℝ) ≤ x ^ (1 / 3 : ℝ)),
                g l * wuWDiff wuPPw2 (z q) (h q) q (a q) l) +
            ∑ l ∈ T, g l * wuWDiff wuPPw3 (z q) (h q) q (a q) l := by
          rw [Finset.sum_filter_add_sum_filter_not T (fun (l : ℕ) => (l : ℝ) ≤ x ^ (1 / 3 : ℝ))
            (fun l => g l * wuWDiff wuPPw2 (z q) (h q) q (a q) l), ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl (fun l _ => ?_)
          rw [wuPPDiff_eq_split]; ring
        have hfil : T.filter (fun (l : ℕ) => ¬ (l : ℝ) ≤ x ^ (1 / 3 : ℝ)) =
            T.filter (fun (l : ℕ) => x ^ (1 / 3 : ℝ) < (l : ℝ)) :=
          Finset.filter_congr (fun l _ => not_le)
        rw [hsplit, hfil]
        exact (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    _ = _ := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
    _ ≤ K1 * x ^ θ / log x ^ A + K2 * x ^ θ / log x ^ A + K3 * x ^ θ / log x ^ A := by
        linarith
    _ = (K1 + K2 + K3) * x ^ θ / log x ^ A := by ring

#print axioms wuWSum_window_subset
#print axioms leaf_wu_pp2_diff_le_count
#print axioms leaf_wu_sq_class_count
#print axioms wu_sqrt_window_le
#print axioms wuPP_square_small_l_count_of_parts

#print axioms wuPP_square_small_l_closed
#print axioms wuPP_negligible_closed

end LeanLab.Cai2002
