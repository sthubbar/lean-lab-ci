/-
Third level split of the three MEDIUM LEAFs of Split118WuPP.lean, the prime powers p^k with
k at least 2 in the passage from J. Wu, Quart. J. Math. Oxford 44 (1993), 109 to 128, display 1.5
to display 1.7, page 111. ROUTE BURST burst-20261210, session S1, unit S1-01, part p1 of
claude/Cai2002-S1-b1210, stacked on claude/Cai2002-S4-01-p5.

Each MEDIUM LEAF of Split118WuPP.lean is a sum over q at most Q of a sum over l. It is cut
along the two halves of its own proof sketch: a counting bound for each q, uniform in a, h, z
and g, and the sum over q of that bound. The counting half is combinatorics of residue classes
in intervals; the second half is real analysis of explicit sums and holds no arithmetic weight.

* LEAF `leaf_wu_pp_square_small_l_count`, MEDIUM: for l at most x^(1/3), at most
  2 tau(q) (2 Delta / q + 1) primes p with l p^2 in the window and in the class, Delta the
  length of the p interval, at most x^(theta - 1/2).
* LEAF `leaf_wu_pp_square_small_l_qsum`, EASY to MEDIUM: the sum over q of that bound.
* LEAF `leaf_wu_pp_square_large_l_count`, MEDIUM: for l above x^(1/3), the l count per p and q,
  at most x^theta / (p^2 q) + 1, p between sqrt(x / 2 L) and 2 x^(1/3).
* LEAF `leaf_wu_pp_square_large_l_qsum`, EASY to MEDIUM: the sum over q and p of that bound.
* LEAF `leaf_wu_pp_higher_count`, MEDIUM: for n = p^k with k at least 3, the l count per pair
  p, k and q, at most x^theta / (p^k q) + 1.
* LEAF `leaf_wu_pp_higher_qsum`, EASY to MEDIUM: the sum over q, k and p of that bound.
* PROVED `wuPP_square_small_l_of_parts`, `wuPP_square_large_l_of_parts`,
  `wuPP_higher_of_parts`: the exact statements of the three LEAFs of Split118WuPP.lean.

Part p4: `leaf_wu_pp_square_small_l_qsum`, `leaf_wu_pp_square_large_l_count` and
`leaf_wu_pp_square_large_l_qsum`, `leaf_wu_pp_higher_count` PROVED, statements unchanged, so `wuPP_square_large_l_of_parts`
is sorry free. Part p5: `leaf_wu_pp_higher_qsum` PROVED, so `wuPP_higher_of_parts` is sorry free;
the one LEAF left here, `leaf_wu_pp_square_small_l_count`, is proved in Split118WuPPSmallCount.lean.

No definitions added. AI wrote the Lean code. Binary Goldbach is OPEN.
-/
import LeanLab.Cai2002.Split118WuPP

open Filter Finset Real
noncomputable section
namespace LeanLab.Cai2002

/-! ## Private helpers transplanted from `Split118WuPPSmallCount.lean` (which imports this file, so cannot be imported here). -/

/-- At most H / q + 1 naturals in a half open interval of length H, pairwise congruent mod q. -/
private theorem wuPP_card_le_of_modEq_aux (S : Finset ℕ) (q : ℕ) (hq : 1 ≤ q) (A H : ℝ) (hH : 0 ≤ H)
    (hS : ∀ l ∈ S, A < (l : ℝ) ∧ (l : ℝ) ≤ A + H)
    (hmod : ∀ l1 ∈ S, ∀ l2 ∈ S, l1 ≡ l2 [MOD q]) :
    (S.card : ℝ) ≤ H / q + 1 := by
  rcases S.eq_empty_or_nonempty with hS0 | hne
  · simp [hS0]; positivity
  set m := S.min' hne with hm
  have hmS : m ∈ S := S.min'_mem hne
  have hqpos : (0 : ℝ) < q := by exact_mod_cast hq
  have hcard : S.card ≤ (range (⌊H / q⌋₊ + 1)).card := by
    refine Finset.card_le_card_of_injOn (fun l => (l - m) / q) ?_ ?_
    · intro l hl
      simp only [coe_range, Set.mem_Iio]
      rw [Nat.lt_succ_iff]
      apply Nat.le_floor
      have hml : m ≤ l := S.min'_le l hl
      have h1 : (((l - m) / q : ℕ) : ℝ) ≤ ((l - m : ℕ) : ℝ) / q := Nat.cast_div_le
      have h2 : ((l - m : ℕ) : ℝ) = (l : ℝ) - m := by push_cast [hml]; ring
      have h3 := hS l hl
      have h4 := hS m hmS
      refine h1.trans ?_
      rw [h2]
      exact div_le_div_of_nonneg_right (by linarith) hqpos.le
    · intro l1 hl1 l2 hl2 heq
      have hm1 : m ≤ l1 := S.min'_le l1 hl1
      have hm2 : m ≤ l2 := S.min'_le l2 hl2
      have hd1 : q ∣ l1 - m := (Nat.modEq_iff_dvd' hm1).mp (hmod m hmS l1 hl1)
      have hd2 : q ∣ l2 - m := (Nat.modEq_iff_dvd' hm2).mp (hmod m hmS l2 hl2)
      have e1 := Nat.mul_div_cancel' hd1
      have e2 := Nat.mul_div_cancel' hd2
      beta_reduce at heq
      rw [heq] at e1
      omega
  rw [card_range] at hcard
  have hf : (⌊H / q⌋₊ : ℝ) ≤ H / q := Nat.floor_le (by positivity)
  have : (S.card : ℝ) ≤ (⌊H / q⌋₊ : ℝ) + 1 := by exact_mod_cast hcard
  linarith

/-- The window sets of `wuWSum` are nested for h at least 0. -/
private theorem wuWSum_window_subset_aux (z h : ℝ) (hh : 0 ≤ h) (q a l : ℕ) :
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
private theorem leaf_wu_pp2_diff_le_count_aux :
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
  have hsub : S0 ⊆ S1 := wuWSum_window_subset_aux z h hh0 q a l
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

private theorem wuS1_key_aux (q x0 A B : ℤ) (hq : q ≠ 0) (hc : IsCoprime x0 q)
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

private theorem wuS1_mod_aux (q : ℕ) (hq : 1 ≤ q) :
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
private theorem leaf_wu_sq_class_count_aux :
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
  obtain ⟨m, hm1, hqm, hmdiv⟩ := wuS1_mod_aux q hq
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
    have key := wuPP_card_le_of_modEq_aux (S.filter (fun p => f p = d)) m hm1 (√z / √(l : ℝ))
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
      have k := wuS1_key_aux (q : ℤ) (p0 : ℤ) ((p2 : ℤ) - p0) ((p1 : ℤ) - p0)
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
private theorem wu_sqrt_window_le_aux (x θ h z : ℝ) (hx : 0 < x) (hh0 : 0 ≤ h) (hh : h ≤ x ^ θ)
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


/-- LEAF: Wu 1993 page 111, display 1.5 against display 1.7, prime squares with l at most
x^(1/3), the count for one q. Each l contributes the sum of log p over primes p with
z < l p^2 at most z + h and l p^2 = a mod q. Fixing one such p0, every other p has
d = gcd(p - p0, q) with p = p0 mod d and p = -p0 mod q/d, one class modulo lcm(d, q/d) which is
at least q/2 since gcd(d, q/d) divides 2 p0; so at most tau(q) (2 Delta / q + 1) primes, Delta at
most h / (2 sqrt z) at most x^(theta - 1/2), each log p at most log (2 x). At most x^(1/3) values
of l. Class MEDIUM. -/
theorem leaf_wu_pp_square_small_l_count :
    ∀ θ ε : ℝ, 0 < ε → 3 / 5 + ε ≤ θ → θ ≤ 1 → ∀ x : ℝ, 2 ≤ x →
      ∀ g : ℕ → ℝ, (∀ n, |g n| ≤ 1) →
      ∀ q a : ℕ, 1 ≤ q → a.Coprime q → ∀ h z : ℝ, 0 ≤ h → h ≤ x ^ θ → x / 2 < z → z ≤ x →
        |∑ l ∈ ((Icc 1 ⌊x ^ ((5 * θ - 3) / 2 - ε)⌋₊).filter (fun l => l.Coprime q)).filter
              (fun (l : ℕ) => (l : ℝ) ≤ x ^ (1 / 3 : ℝ)),
            g l * wuWDiff wuPPw2 z h q a l| ≤
          x ^ (1 / 3 : ℝ) * (log (2 * x) * (q.divisors.card : ℝ) *
            (2 * x ^ (θ - 1 / 2) / q + 1)) := by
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
    have e1 := leaf_wu_pp2_diff_le_count_aux x hx q a l hl1 h z hh0 (hh.trans hxθ) (by linarith) hz2
    have e2 := leaf_wu_sq_class_count_aux ⌊2 * x⌋₊ q a l hq hl1 hl.1.2 ha h z hh0 (by linarith)
    have e3 := wu_sqrt_window_le_aux x θ h z hx0 hh0 hh hz1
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

/-- tau(q) / q as a sum over the factorizations q = d e of 1 / (d e). -/
theorem wuPP_card_divisors_div_eq (q : ℕ) (_hq : q ≠ 0) :
    (q.divisors.card : ℝ) / q =
      ∑ p ∈ q.divisorsAntidiagonal, (1 : ℝ) / ((p.1 : ℝ) * p.2) := by
  have h1 : ∀ p ∈ q.divisorsAntidiagonal, (1 : ℝ) / ((p.1 : ℝ) * p.2) = 1 / q := by
    intro p hp
    rw [Nat.mem_divisorsAntidiagonal] at hp
    rw [← hp.1]; push_cast; ring
  rw [Finset.sum_congr rfl h1, Finset.sum_const, ← Nat.map_div_right_divisors, card_map,
    nsmul_eq_mul]
  ring

/-- The sum of tau(q) / q over q at most N is at most the square of the harmonic sum. -/
theorem wuPP_sum_card_divisors_div_le (N : ℕ) :
    ∑ q ∈ Icc 1 N, (q.divisors.card : ℝ) / q ≤ (∑ d ∈ Icc 1 N, (1 : ℝ) / d) ^ 2 := by
  have h1 : ∑ q ∈ Icc 1 N, (q.divisors.card : ℝ) / q =
      ∑ q ∈ Icc 1 N, ∑ p ∈ q.divisorsAntidiagonal, (1 : ℝ) / ((p.1 : ℝ) * p.2) := by
    refine Finset.sum_congr rfl (fun q hq => ?_)
    have : q ≠ 0 := by have := (Finset.mem_Icc.mp hq).1; omega
    exact wuPP_card_divisors_div_eq q this
  rw [h1, ← Finset.sum_biUnion]
  · rw [sq, Finset.sum_mul_sum, ← Finset.sum_product']
    simp only [one_div_mul_one_div]
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro p hp
      simp only [Finset.mem_biUnion, Finset.mem_Icc, Nat.mem_divisorsAntidiagonal] at hp
      obtain ⟨q, ⟨hq1, hqN⟩, hpq, hq0⟩ := hp
      simp only [Finset.mem_product, Finset.mem_Icc]
      have h1 : p.1 ≠ 0 := by rintro h; rw [h] at hpq; omega
      have h2 : p.2 ≠ 0 := by rintro h; rw [h] at hpq; omega
      refine ⟨⟨by omega, ?_⟩, ⟨by omega, ?_⟩⟩
      · have : p.1 ≤ p.1 * p.2 := Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero h2)
        omega
      · have : p.2 ≤ p.1 * p.2 := Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero h1)
        omega
    · intro p _ _
      positivity
  · intro a _ b _ hab
    simp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro p hpa hpb
    rw [Nat.mem_divisorsAntidiagonal] at hpa hpb
    exact hab (hpa.1.symm.trans hpb.1)

/-- The harmonic sum up to N is at most 1 + log N. -/
theorem wuPP_harmonic_le (N : ℕ) :
    ∑ d ∈ Icc 1 N, (1 : ℝ) / d ≤ 1 + Real.log N := by
  have := harmonic_le_one_add_log N
  simp only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast] at this
  simpa [one_div] using this

/-- Eventually (log x)^3 * (log x)^A ≤ x^(1/6). -/
theorem wuPP_log_pow_le_rpow (A : ℝ) :
    ∃ x1 : ℝ, ∀ x : ℝ, x1 ≤ x → 1 ≤ Real.log x →
      Real.log x ^ 3 * Real.log x ^ A ≤ x ^ (1 / 6 : ℝ) := by
  have h := (isLittleO_log_rpow_rpow_atTop (3 + A) (by norm_num : (0 : ℝ) < 1 / 6)).bound
    (by norm_num : (0 : ℝ) < 1)
  obtain ⟨x1, hx1⟩ := Filter.eventually_atTop.mp h
  refine ⟨max x1 1, fun x hx hl => ?_⟩
  have hx' := hx1 x ((le_max_left _ _).trans hx)
  have hx0 : 0 ≤ x := by linarith [le_max_right x1 1]
  have hlpos : 0 < Real.log x := by linarith
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hlpos.le _),
    Real.norm_of_nonneg (Real.rpow_nonneg hx0 _), one_mul] at hx'
  rw [Real.rpow_add hlpos, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at hx'
  exact hx'

/-- Proved here, formerly a LEAF: the sum over q at most Q = x^(theta - 1/2) / log x ^ B of the bound of
`leaf_wu_pp_square_small_l_count`, Wu 1993 page 111. With the sum of tau(q) / q at most
(1 + log Q)^2 and the sum of tau(q) at most Q (1 + log Q), the total is
O(x^(theta - 1/6) log^3 x), below K x^theta / log x ^ A. Every B. Class EASY to MEDIUM. -/
theorem leaf_wu_pp_square_small_l_qsum :
    ∀ θ ε A B : ℝ, 0 < ε → 3 / 5 + ε ≤ θ → θ ≤ 1 → 0 < A → 0 < B →
      ∃ K : ℝ, 0 < K ∧ ∃ x0 : ℝ, ∀ x : ℝ, x0 ≤ x →
        ∑ q ∈ Icc 1 ⌊x ^ (θ - 1 / 2) / log x ^ B⌋₊,
          x ^ (1 / 3 : ℝ) * (log (2 * x) * (q.divisors.card : ℝ) *
            (2 * x ^ (θ - 1 / 2) / q + 1)) ≤ K * x ^ θ / log x ^ A := by
  intro θ ε A B hε hθ hθ1 hA hB
  obtain ⟨x1, hx1⟩ := wuPP_log_pow_le_rpow A
  refine ⟨24, by norm_num, max x1 (Real.exp 1), fun x hx => ?_⟩
  have hxe : Real.exp 1 ≤ x := (le_max_right _ _).trans hx
  have hx0 : 0 < x := lt_of_lt_of_le (Real.exp_pos 1) hxe
  have hx1' : 1 ≤ x := le_trans (by linarith [Real.add_one_le_exp (1 : ℝ)]) hxe
  have hL1 : 1 ≤ Real.log x := (Real.le_log_iff_exp_le hx0).2 hxe
  have hLpos : 0 < Real.log x := by linarith
  have hkey := hx1 x ((le_max_left _ _).trans hx) hL1
  set L := Real.log x with hL
  set X := x ^ (θ - 1 / 2) with hX
  have hX0 : 0 < X := Real.rpow_pos_of_pos hx0 _
  have hLB : 1 ≤ L ^ B := Real.one_le_rpow hL1 hB.le
  have hLA : 0 < L ^ A := Real.rpow_pos_of_pos hLpos _
  set N := ⌊X / L ^ B⌋₊ with hN
  have hNX : (N : ℝ) ≤ X := by
    refine (Nat.floor_le (div_nonneg hX0.le (by linarith))).trans ?_
    exact div_le_self hX0.le hLB
  have hXx : X ≤ x := by
    calc X ≤ x ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx1' (by linarith)
      _ = x := Real.rpow_one x
  have hlogN : Real.log N ≤ L := by
    rcases Nat.eq_zero_or_pos N with h0 | hpos
    · rw [h0]; simp; linarith
    · exact Real.log_le_log (by exact_mod_cast hpos) (hNX.trans hXx)
  have hlog2 : Real.log (2 * x) ≤ 2 * L := by
    rw [Real.log_mul (by norm_num) hx0.ne']
    have : Real.log 2 ≤ L := by
      have h2 : (2 : ℝ) ≤ x := le_trans (by linarith [Real.add_one_le_exp (1 : ℝ)]) hxe
      exact Real.log_le_log (by norm_num) h2
    linarith
  have hlog2pos : 0 ≤ Real.log (2 * x) := Real.log_nonneg (by linarith)
  have hx13 : 0 < x ^ (1 / 3 : ℝ) := Real.rpow_pos_of_pos hx0 _
  -- per term bound
  have hterm : ∀ q ∈ Icc 1 N,
      x ^ (1 / 3 : ℝ) * (Real.log (2 * x) * (q.divisors.card : ℝ) * (2 * X / q + 1)) ≤
        (x ^ (1 / 3 : ℝ) * Real.log (2 * x) * (3 * X)) * ((q.divisors.card : ℝ) / q) := by
    intro q hq
    have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast (Finset.mem_Icc.mp hq).1
    have hqN : (q : ℝ) ≤ N := by exact_mod_cast (Finset.mem_Icc.mp hq).2
    have hq0 : (0 : ℝ) < q := by linarith
    have hc : (0 : ℝ) ≤ q.divisors.card := by positivity
    have e : (2 * X / q + 1) = (2 * X + q) / q := by field_simp
    rw [e]
    have h3 : (2 * X + q) / q ≤ 3 * X / q := by
      apply div_le_div_of_nonneg_right _ hq0.le; linarith
    calc x ^ (1 / 3 : ℝ) * (Real.log (2 * x) * (q.divisors.card : ℝ) * ((2 * X + q) / q))
        ≤ x ^ (1 / 3 : ℝ) * (Real.log (2 * x) * (q.divisors.card : ℝ) * (3 * X / q)) := by
          gcongr
      _ = (x ^ (1 / 3 : ℝ) * Real.log (2 * x) * (3 * X)) * ((q.divisors.card : ℝ) / q) := by
          ring
  have hsum := Finset.sum_le_sum hterm
  have hsum' := hsum.trans_eq (Finset.mul_sum _ _ _).symm
  have hH : (∑ q ∈ Icc 1 N, (q.divisors.card : ℝ) / q) ≤ (2 * L) ^ 2 := by
    refine (wuPP_sum_card_divisors_div_le N).trans ?_
    have h0 : 0 ≤ ∑ d ∈ Icc 1 N, (1 : ℝ) / d := Finset.sum_nonneg (fun _ _ => by positivity)
    have := wuPP_harmonic_le N
    gcongr
    linarith
  have hpow : x ^ (1 / 3 : ℝ) * X * x ^ (1 / 6 : ℝ) = x ^ θ := by
    rw [hX, ← Real.rpow_add hx0, ← Real.rpow_add hx0]; congr 1; ring
  rw [le_div_iff₀ hLA]
  have hC : 0 ≤ x ^ (1 / 3 : ℝ) * Real.log (2 * x) * (3 * X) := by positivity
  calc (∑ q ∈ Icc 1 N, x ^ (1 / 3 : ℝ) * (Real.log (2 * x) * (q.divisors.card : ℝ) *
          (2 * X / q + 1))) * L ^ A
      ≤ ((x ^ (1 / 3 : ℝ) * Real.log (2 * x) * (3 * X)) * (2 * L) ^ 2) * L ^ A := by
        gcongr
        exact hsum'.trans (mul_le_mul_of_nonneg_left hH hC)
    _ ≤ ((x ^ (1 / 3 : ℝ) * (2 * L) * (3 * X)) * (2 * L) ^ 2) * L ^ A := by
        gcongr
    _ = 24 * (x ^ (1 / 3 : ℝ) * X) * (L ^ 3 * L ^ A) := by ring
    _ ≤ 24 * (x ^ (1 / 3 : ℝ) * X) * x ^ (1 / 6 : ℝ) := by
        gcongr
    _ = 24 * x ^ θ := by rw [mul_assoc, hpow]

/-- At most H / q + 1 naturals in a half open interval of length H, pairwise congruent mod q. -/
theorem wuPP_card_le_of_modEq (S : Finset ℕ) (q : ℕ) (hq : 1 ≤ q) (A H : ℝ) (hH : 0 ≤ H)
    (hS : ∀ l ∈ S, A < (l : ℝ) ∧ (l : ℝ) ≤ A + H)
    (hmod : ∀ l1 ∈ S, ∀ l2 ∈ S, l1 ≡ l2 [MOD q]) :
    (S.card : ℝ) ≤ H / q + 1 := by
  rcases S.eq_empty_or_nonempty with hS0 | hne
  · simp [hS0]; positivity
  set m := S.min' hne with hm
  have hmS : m ∈ S := S.min'_mem hne
  have hqpos : (0 : ℝ) < q := by exact_mod_cast hq
  have hcard : S.card ≤ (range (⌊H / q⌋₊ + 1)).card := by
    refine Finset.card_le_card_of_injOn (fun l => (l - m) / q) ?_ ?_
    · intro l hl
      simp only [coe_range, Set.mem_Iio]
      rw [Nat.lt_succ_iff]
      apply Nat.le_floor
      have hml : m ≤ l := S.min'_le l hl
      have h1 : (((l - m) / q : ℕ) : ℝ) ≤ ((l - m : ℕ) : ℝ) / q := Nat.cast_div_le
      have h2 : ((l - m : ℕ) : ℝ) = (l : ℝ) - m := by push_cast [hml]; ring
      have h3 := hS l hl
      have h4 := hS m hmS
      refine h1.trans ?_
      rw [h2]
      exact div_le_div_of_nonneg_right (by linarith) hqpos.le
    · intro l1 hl1 l2 hl2 heq
      have hm1 : m ≤ l1 := S.min'_le l1 hl1
      have hm2 : m ≤ l2 := S.min'_le l2 hl2
      have hd1 : q ∣ l1 - m := (Nat.modEq_iff_dvd' hm1).mp (hmod m hmS l1 hl1)
      have hd2 : q ∣ l2 - m := (Nat.modEq_iff_dvd' hm2).mp (hmod m hmS l2 hl2)
      have e1 := Nat.mul_div_cancel' hd1
      have e2 := Nat.mul_div_cancel' hd2
      beta_reduce at heq
      rw [heq] at e1
      omega
  rw [card_range] at hcard
  have hf : (⌊H / q⌋₊ : ℝ) ≤ H / q := Nat.floor_le (by positivity)
  have : (S.card : ℝ) ≤ (⌊H / q⌋₊ : ℝ) + 1 := by exact_mod_cast hcard
  linarith

/-- The difference of two `wuWSum` as one sum over the set difference. -/
theorem wuPP_wuWDiff_eq_sdiff (w : ℕ → ℝ) (z h : ℝ) (q a l : ℕ) (hh : 0 ≤ h) :
    wuWDiff w z h q a l =
      ∑ n ∈ (range (⌊z + h⌋₊ + 1)).filter (fun n => ((l * n : ℕ) : ℝ) ≤ z + h ∧ l * n ≡ a [MOD q]) \
        (range (⌊z⌋₊ + 1)).filter (fun n => ((l * n : ℕ) : ℝ) ≤ z ∧ l * n ≡ a [MOD q]), w n := by
  unfold wuWDiff wuWSum
  have hsub : (range (⌊z⌋₊ + 1)).filter (fun n => ((l * n : ℕ) : ℝ) ≤ z ∧ l * n ≡ a [MOD q]) ⊆
      (range (⌊z + h⌋₊ + 1)).filter (fun n => ((l * n : ℕ) : ℝ) ≤ z + h ∧ l * n ≡ a [MOD q]) := by
    intro n hn
    simp only [mem_filter, mem_range] at hn ⊢
    refine ⟨?_, by linarith [hn.2.1], hn.2.2⟩
    have : ⌊z⌋₊ ≤ ⌊z + h⌋₊ := Nat.floor_mono (by linarith)
    omega
  rw [← Finset.sum_sdiff hsub]
  ring

/-- Membership in the set difference: z < l n at most z + h, l n = a mod q. -/
theorem wuPP_mem_sdiff {z h : ℝ} {q a l n : ℕ} (hl : 1 ≤ l)
    (hn : n ∈ (range (⌊z + h⌋₊ + 1)).filter (fun n => ((l * n : ℕ) : ℝ) ≤ z + h ∧ l * n ≡ a [MOD q]) \
        (range (⌊z⌋₊ + 1)).filter (fun n => ((l * n : ℕ) : ℝ) ≤ z ∧ l * n ≡ a [MOD q])) :
    z < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ z + h ∧ l * n ≡ a [MOD q] := by
  simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_range] at hn
  obtain ⟨⟨_, h1, h2⟩, h3⟩ := hn
  refine ⟨?_, h1, h2⟩
  by_contra hc
  replace hc := not_lt.mp hc
  apply h3
  refine ⟨?_, hc, h2⟩
  have hnl : (n : ℝ) ≤ ((l * n : ℕ) : ℝ) := by
    push_cast
    have : (1 : ℝ) ≤ l := by exact_mod_cast hl
    nlinarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  have : n ≤ ⌊z⌋₊ := Nat.le_floor (hnl.trans hc)
  omega

/-- Proved here, formerly a LEAF: Wu 1993 page 111, prime squares with l above x^(1/3), the count for one q, by p.
The prime p satisfies x / (2 L) < p^2, L = x^((5 theta - 3)/2 - epsilon), since z < l p^2 and
l at most L, and p at most 2 x^(1/3) since l p^2 at most 2 x and l above x^(1/3). For each p,
p prime to q, the l lie in the interval (z / p^2, (z + h) / p^2] and in the class
a p^(-2) mod q, at most h / (p^2 q) + 1 of them; log p at most log (2 x). Class MEDIUM. -/
theorem leaf_wu_pp_square_large_l_count :
    ∀ θ ε : ℝ, 0 < ε → 3 / 5 + ε ≤ θ → θ ≤ 1 → ∀ x : ℝ, 2 ≤ x →
      ∀ g : ℕ → ℝ, (∀ n, |g n| ≤ 1) →
      ∀ q a : ℕ, 1 ≤ q → a.Coprime q → ∀ h z : ℝ, 0 ≤ h → h ≤ x ^ θ → x / 2 < z → z ≤ x →
        |∑ l ∈ ((Icc 1 ⌊x ^ ((5 * θ - 3) / 2 - ε)⌋₊).filter (fun l => l.Coprime q)).filter
              (fun (l : ℕ) => x ^ (1 / 3 : ℝ) < (l : ℝ)),
            g l * wuWDiff wuPPw2 z h q a l| ≤
          log (2 * x) * ∑ p ∈ (Icc 1 ⌊2 * x ^ (1 / 3 : ℝ)⌋₊).filter
              (fun (p : ℕ) => x / (2 * x ^ ((5 * θ - 3) / 2 - ε)) < (p : ℝ) ^ 2),
            (x ^ θ / ((p : ℝ) ^ 2 * q) + 1) := by
  intro θ ε hε hθ hθ1 x hx g hg q a hq ha h z hh0 hh hz1 hz2
  classical
  set L := x ^ ((5 * θ - 3) / 2 - ε) with hL
  set c := x ^ (1 / 3 : ℝ) with hc
  set Sl := ((Icc 1 ⌊L⌋₊).filter (fun l => l.Coprime q)).filter (fun (l : ℕ) => c < (l : ℝ))
    with hSl
  set P := (Icc 1 ⌊2 * c⌋₊).filter (fun (p : ℕ) => x / (2 * L) < (p : ℝ) ^ 2) with hP
  have hx0 : 0 < x := by linarith
  have hlog : 0 ≤ log (2 * x) := Real.log_nonneg (by linarith)
  have hLpos : 0 < L := Real.rpow_pos_of_pos hx0 _
  have hcpos : 0 < c := Real.rpow_pos_of_pos hx0 _
  have hc3 : c ^ 3 = x := by
    rw [hc, ← Real.rpow_natCast, ← Real.rpow_mul hx0.le]; norm_num
  have hxθ : x ^ θ ≤ x := by
    have := Real.rpow_le_rpow_of_exponent_le (by linarith : (1 : ℝ) ≤ x) hθ1
    simpa using this
  have hqpos : (0 : ℝ) < q := by exact_mod_cast hq
  let cond : ℕ → ℕ → Prop := fun l p =>
    z < ((l * p ^ 2 : ℕ) : ℝ) ∧ ((l * p ^ 2 : ℕ) : ℝ) ≤ z + h ∧ l * p ^ 2 ≡ a [MOD q]
  -- the l facts
  have hlmem : ∀ l ∈ Sl, 1 ≤ l ∧ (l : ℝ) ≤ L ∧ c < (l : ℝ) := by
    intro l hl
    simp only [hSl, Finset.mem_filter, Finset.mem_Icc] at hl
    refine ⟨hl.1.1.1, ?_, hl.2⟩
    exact (Nat.cast_le.mpr hl.1.1.2).trans (Nat.floor_le hLpos.le)
  -- the p facts from one l
  have hpfacts : ∀ l ∈ Sl, ∀ p : ℕ, 1 ≤ p → cond l p → p ∈ P ∧ log p ≤ log (2 * x) := by
    intro l hl p hp1 hcd
    obtain ⟨hl1, hlL, hcl⟩ := hlmem l hl
    obtain ⟨hza, hzb, _⟩ := hcd
    push_cast at hza hzb
    have hp1r : (1 : ℝ) ≤ p := by exact_mod_cast hp1
    have hp2 : (p : ℝ) ^ 2 ≥ 0 := by positivity
    have hle : (l : ℝ) * (p : ℝ) ^ 2 ≤ 2 * x := by linarith
    have hpp : (p : ℝ) ≤ (l : ℝ) * (p : ℝ) ^ 2 := by
      have : (1 : ℝ) ≤ l := by exact_mod_cast hl1
      nlinarith
    refine ⟨?_, Real.log_le_log (by linarith) (by linarith)⟩
    simp only [hP, Finset.mem_filter, Finset.mem_Icc]
    refine ⟨⟨hp1, ?_⟩, ?_⟩
    · apply Nat.le_floor
      by_contra hcon
      replace hcon := not_le.mp hcon
      have h4 : 4 * c ^ 2 < (p : ℝ) ^ 2 := by nlinarith
      have h5 : c * (4 * c ^ 2) < (l : ℝ) * (p : ℝ) ^ 2 := by
        have : c * (p : ℝ) ^ 2 < (l : ℝ) * (p : ℝ) ^ 2 :=
          mul_lt_mul_of_pos_right hcl (by nlinarith)
        nlinarith
      nlinarith
    · rw [div_lt_iff₀ (by positivity)]
      nlinarith
  -- Step A
  have hA : ∀ l ∈ Sl, 0 ≤ wuWDiff wuPPw2 z h q a l ∧
      wuWDiff wuPPw2 z h q a l ≤ ∑ p ∈ P, if cond l p then log (2 * x) else 0 := by
    intro l hl
    have hl1 := (hlmem l hl).1
    rw [wuPP_wuWDiff_eq_sdiff _ _ _ _ _ _ hh0]
    have hw0 : ∀ n, 0 ≤ wuPPw2 n := by
      intro n; unfold wuPPw2; split_ifs
      · exact le_rfl
      · exact ArithmeticFunction.vonMangoldt_nonneg
      · exact le_rfl
    refine ⟨Finset.sum_nonneg (fun n _ => hw0 n), ?_⟩
    calc _ ≤ ∑ n ∈ (range (⌊z + h⌋₊ + 1)).filter
              (fun n => ((l * n : ℕ) : ℝ) ≤ z + h ∧ l * n ≡ a [MOD q]) \
            (range (⌊z⌋₊ + 1)).filter (fun n => ((l * n : ℕ) : ℝ) ≤ z ∧ l * n ≡ a [MOD q]),
            ∑ p ∈ P, (if n = p ^ 2 ∧ cond l p then log (2 * x) else 0) := by
          refine Finset.sum_le_sum (fun n hn => ?_)
          have hnn : ∀ p ∈ P, (0 : ℝ) ≤ if n = p ^ 2 ∧ cond l p then log (2 * x) else 0 := by
            intro p _; split_ifs <;> linarith
          obtain ⟨hza, hzb, hzm⟩ := wuPP_mem_sdiff hl1 hn
          unfold wuPPw2
          split_ifs with h1 h2
          · exact Finset.sum_nonneg hnn
          · obtain ⟨p, hp, rfl⟩ := h2
            have hcd : cond l p := ⟨hza, hzb, hzm⟩
            obtain ⟨hpP, hlogp⟩ := hpfacts l hl p hp.one_lt.le hcd
            rw [ArithmeticFunction.vonMangoldt_apply_pow two_ne_zero,
              ArithmeticFunction.vonMangoldt_apply_prime hp]
            refine le_trans ?_ (Finset.single_le_sum hnn hpP)
            simp only [true_and, hcd, ↓reduceIte]
            exact hlogp
          · exact Finset.sum_nonneg hnn
      _ = ∑ p ∈ P, ∑ n ∈ (range (⌊z + h⌋₊ + 1)).filter
              (fun n => ((l * n : ℕ) : ℝ) ≤ z + h ∧ l * n ≡ a [MOD q]) \
            (range (⌊z⌋₊ + 1)).filter (fun n => ((l * n : ℕ) : ℝ) ≤ z ∧ l * n ≡ a [MOD q]),
            (if n = p ^ 2 ∧ cond l p then log (2 * x) else 0) := Finset.sum_comm
      _ ≤ _ := by
          refine Finset.sum_le_sum (fun p _ => ?_)
          by_cases hcd : cond l p
          · simp only [hcd, and_true]
            rw [Finset.sum_ite_eq']
            split_ifs <;> linarith
          · simp [hcd]
  -- the count
  have hcount : ∀ p ∈ P, ((Sl.filter (fun l => cond l p)).card : ℝ) ≤
      x ^ θ / ((p : ℝ) ^ 2 * q) + 1 := by
    intro p hp
    have hp1 : 1 ≤ p := by
      simp only [hP, Finset.mem_filter, Finset.mem_Icc] at hp; exact hp.1.1
    have hp2pos : (0 : ℝ) < (p : ℝ) ^ 2 := by
      have : (1 : ℝ) ≤ p := by exact_mod_cast hp1
      positivity
    have key := wuPP_card_le_of_modEq (Sl.filter (fun l => cond l p)) q hq
      (z / (p : ℝ) ^ 2) (h / (p : ℝ) ^ 2) (by positivity) ?_ ?_
    · refine key.trans ?_
      have : h / (p : ℝ) ^ 2 / q ≤ x ^ θ / ((p : ℝ) ^ 2 * q) := by
        rw [div_div]
        exact div_le_div_of_nonneg_right hh (by positivity)
      linarith
    · intro l hl
      have hcd := (Finset.mem_filter.mp hl).2
      obtain ⟨hza, hzb, _⟩ := hcd
      push_cast at hza hzb
      constructor
      · rw [div_lt_iff₀ hp2pos]; linarith
      · rw [← add_div, le_div_iff₀ hp2pos]; linarith
    · intro l1 hl1 l2 hl2
      have m1 := (Finset.mem_filter.mp hl1).2.2.2
      have m2 := (Finset.mem_filter.mp hl2).2.2.2
      have hg : Nat.gcd (l1 * p ^ 2) q = 1 := by
        rw [Nat.ModEq.gcd_eq m1]; exact ha
      have hcop : Nat.Coprime (p ^ 2) q := Nat.Coprime.coprime_mul_left hg
      exact Nat.ModEq.cancel_right_of_coprime (by rw [Nat.gcd_comm]; exact hcop)
        (m1.trans m2.symm)
  -- assemble
  calc |∑ l ∈ Sl, g l * wuWDiff wuPPw2 z h q a l|
      ≤ ∑ l ∈ Sl, |g l * wuWDiff wuPPw2 z h q a l| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ l ∈ Sl, wuWDiff wuPPw2 z h q a l := by
        refine Finset.sum_le_sum (fun l hl => ?_)
        rw [abs_mul, abs_of_nonneg (hA l hl).1]
        have := hg l
        have := (hA l hl).1
        nlinarith [abs_nonneg (g l)]
    _ ≤ ∑ l ∈ Sl, ∑ p ∈ P, (if cond l p then log (2 * x) else 0) :=
        Finset.sum_le_sum (fun l hl => (hA l hl).2)
    _ = ∑ p ∈ P, ∑ l ∈ Sl, (if cond l p then log (2 * x) else 0) := Finset.sum_comm
    _ = ∑ p ∈ P, log (2 * x) * ((Sl.filter (fun l => cond l p)).card : ℝ) := by
        refine Finset.sum_congr rfl (fun p _ => ?_)
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
    _ ≤ ∑ p ∈ P, log (2 * x) * (x ^ θ / ((p : ℝ) ^ 2 * q) + 1) :=
        Finset.sum_le_sum (fun p hp => mul_le_mul_of_nonneg_left (hcount p hp) hlog)
    _ = _ := by rw [← Finset.mul_sum]

/-- A finite sum of n^(-s), s above 1, is at most the full series. -/
theorem wuLQ_sum_le_tsum (s : ℝ) (hs : 1 < s) (S : Finset ℕ) :
    ∑ n ∈ S, ((n : ℝ) ^ s)⁻¹ ≤ ∑' n : ℕ, ((n : ℝ) ^ s)⁻¹ :=
  (Real.summable_nat_rpow_inv.mpr hs).sum_le_tsum S (fun n _ => by positivity)

/-- The harmonic sum up to Q at most x is at most x^eta times zeta(1 + eta). -/
theorem wuLQ_harmonic (x η : ℝ) (hx : 1 ≤ x) (hη : 0 < η) (Q : ℕ) (hQ : (Q : ℝ) ≤ x) :
    ∑ q ∈ Icc 1 Q, ((q : ℝ))⁻¹ ≤ x ^ η * ∑' n : ℕ, ((n : ℝ) ^ (1 + η))⁻¹ := by
  calc ∑ q ∈ Icc 1 Q, ((q : ℝ))⁻¹ ≤ ∑ q ∈ Icc 1 Q, x ^ η * ((q : ℝ) ^ (1 + η))⁻¹ := by
        refine Finset.sum_le_sum (fun q hq => ?_)
        have hq1 : 1 ≤ q := (Finset.mem_Icc.mp hq).1
        have hqQ : q ≤ Q := (Finset.mem_Icc.mp hq).2
        have hq0 : (0 : ℝ) < q := by exact_mod_cast hq1
        have hqx : (q : ℝ) ≤ x := le_trans (by exact_mod_cast hqQ) hQ
        have hle : (q : ℝ) ^ η ≤ x ^ η := Real.rpow_le_rpow hq0.le hqx hη.le
        have hpos : 0 < (q : ℝ) ^ η := Real.rpow_pos_of_pos hq0 η
        rw [Real.rpow_add hq0, Real.rpow_one]
        calc ((q : ℝ))⁻¹ = 1 * (q : ℝ)⁻¹ := by ring
          _ ≤ (x ^ η / (q : ℝ) ^ η) * (q : ℝ)⁻¹ :=
            mul_le_mul_of_nonneg_right ((one_le_div hpos).mpr hle) (by positivity)
          _ = x ^ η * ((q : ℝ) * (q : ℝ) ^ η)⁻¹ := by ring
    _ = x ^ η * ∑ q ∈ Icc 1 Q, ((q : ℝ) ^ (1 + η))⁻¹ := by rw [Finset.mul_sum]
    _ ≤ x ^ η * ∑' n : ℕ, ((n : ℝ) ^ (1 + η))⁻¹ :=
        mul_le_mul_of_nonneg_left (wuLQ_sum_le_tsum _ (by linarith) _) (by positivity)

/-- One prime square term: if x^epsilon is below 2 p^2, then 1 / p^2 is at most
2 x^(-epsilon/4) / p^(3/2). -/
theorem wuLQ_inv_sq (x ε : ℝ) (hx : 1 ≤ x) (p : ℕ) (hp : 1 ≤ p)
    (h : x ^ ε < 2 * (p : ℝ) ^ 2) :
    ((p : ℝ) ^ 2)⁻¹ ≤ 2 * x ^ (-(ε / 4)) * ((p : ℝ) ^ (3 / 2 : ℝ))⁻¹ := by
  have hx0 : 0 < x := by linarith
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp
  set b := Real.sqrt (p : ℝ) with hb
  have hb0 : 0 < b := Real.sqrt_pos.mpr hp0
  have hb2 : b ^ 2 = (p : ℝ) := Real.sq_sqrt hp0.le
  have h32 : (p : ℝ) ^ (3 / 2 : ℝ) = b ^ 3 := by
    rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hp0, Real.rpow_one,
      ← Real.sqrt_eq_rpow, ← hb, ← hb2]
    ring
  set a := x ^ (ε / 4) with ha
  have ha0 : 0 < a := Real.rpow_pos_of_pos hx0 _
  have ha4 : a ^ 4 = x ^ ε := by
    rw [ha, ← Real.rpow_natCast, ← Real.rpow_mul hx0.le]
    norm_num
  have hab : a ≤ 2 * b := by
    by_contra hc
    replace hc := not_le.mp hc
    have h1 : (2 * b) ^ 4 ≤ a ^ 4 := pow_le_pow_left₀ (by positivity) hc.le 4
    have h2 : (p : ℝ) ^ 2 = b ^ 4 := by rw [← hb2]; ring
    rw [ha4] at h1
    rw [h2] at h
    have : 0 < b ^ 4 := by positivity
    nlinarith
  have hneg : x ^ (-(ε / 4)) = a⁻¹ := by rw [Real.rpow_neg hx0.le]
  rw [h32, hneg]
  have h2 : (p : ℝ) ^ 2 = b ^ 4 := by rw [← hb2]; ring
  rw [h2]
  rw [show 2 * a⁻¹ * (b ^ 3)⁻¹ = 2 / (a * b ^ 3) by field_simp]
  rw [inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
  have : 0 < b ^ 3 := by positivity
  nlinarith

/-- Proved here, formerly a LEAF: the sum over q at most Q of the bound of `leaf_wu_pp_square_large_l_count`, Wu 1993
page 111. Since p^2 is above x / (2 L), at least x^epsilon / 2 for theta at most 1, the sum of
1 / p^2 is O(x^(-epsilon/2)); the count of p is at most 2 x^(1/3) and Q x^(1/3) is
x^(theta - 1/6) / log x ^ B. Total O(x^(theta - min(epsilon / 2, 1/6)) log^2 x).
Every B. Class EASY to MEDIUM. -/
theorem leaf_wu_pp_square_large_l_qsum :
    ∀ θ ε A B : ℝ, 0 < ε → 3 / 5 + ε ≤ θ → θ ≤ 1 → 0 < A → 0 < B →
      ∃ K : ℝ, 0 < K ∧ ∃ x0 : ℝ, ∀ x : ℝ, x0 ≤ x →
        ∑ q ∈ Icc 1 ⌊x ^ (θ - 1 / 2) / log x ^ B⌋₊,
          log (2 * x) * ∑ p ∈ (Icc 1 ⌊2 * x ^ (1 / 3 : ℝ)⌋₊).filter
              (fun (p : ℕ) => x / (2 * x ^ ((5 * θ - 3) / 2 - ε)) < (p : ℝ) ^ 2),
            (x ^ θ / ((p : ℝ) ^ 2 * q) + 1) ≤ K * x ^ θ / log x ^ A := by
  intro θ ε A B hε hθ hθ1 hA hB
  set C1 : ℝ := ∑' n : ℕ, ((n : ℝ) ^ (1 + ε / 8))⁻¹ with hC1
  set C2 : ℝ := ∑' n : ℕ, ((n : ℝ) ^ (3 / 2 : ℝ))⁻¹ with hC2
  have hC1n : 0 ≤ C1 := tsum_nonneg (fun n => by positivity)
  have hC2n : 0 ≤ C2 := tsum_nonneg (fun n => by positivity)
  set δ : ℝ := min (ε / 8) (1 / 6) with hδ
  have hδ0 : 0 < δ := lt_min (by linarith) (by norm_num)
  set K0 : ℝ := 2 * C1 * C2 + 2 with hK0
  have hK0p : 0 < K0 := by positivity
  refine ⟨2 * K0, by positivity, ?_⟩
  have hev := (isLittleO_log_rpow_rpow_atTop (1 + A) hδ0).bound (show (0 : ℝ) < 1 by norm_num)
  obtain ⟨x1, hx1⟩ := Filter.eventually_atTop.mp hev
  refine ⟨max x1 3, fun x hx => ?_⟩
  have hx3 : 3 ≤ x := (le_max_right _ _).trans hx
  have hx0 : 0 < x := by linarith
  have hx1' : 1 ≤ x := by linarith
  have hlog1 : 1 ≤ log x := by
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9])
  have hlog0 : 0 < log x := by linarith
  -- the eventual inequality log x * log x ^ A ≤ x ^ δ
  have hLA : log x * log x ^ A ≤ x ^ δ := by
    have := hx1 x ((le_max_left _ _).trans hx)
    rw [Real.norm_of_nonneg (Real.rpow_nonneg hlog0.le _),
      Real.norm_of_nonneg (Real.rpow_nonneg hx0.le _), one_mul,
      Real.rpow_add hlog0, Real.rpow_one] at this
    exact this
  have hlogA : 0 < log x ^ A := Real.rpow_pos_of_pos hlog0 A
  have hlog2 : log (2 * x) ≤ 2 * log x := by
    rw [Real.log_mul (by norm_num) hx0.ne']
    have : log 2 ≤ log x := Real.log_le_log (by norm_num) (by linarith)
    linarith
  have hlog2n : 0 ≤ log (2 * x) := Real.log_nonneg (by linarith)
  set Q := ⌊x ^ (θ - 1 / 2) / log x ^ B⌋₊ with hQdef
  set N := ⌊2 * x ^ (1 / 3 : ℝ)⌋₊ with hNdef
  set L := x ^ ((5 * θ - 3) / 2 - ε) with hL
  set F := (Icc 1 N).filter
    (fun (p : ℕ) => x / (2 * L) < (p : ℝ) ^ 2) with hF
  have hL0 : 0 < L := Real.rpow_pos_of_pos hx0 _
  -- Q is at most x^(theta - 1/2), and at most x
  have hlogB : 1 ≤ log x ^ B := Real.one_le_rpow hlog1 hB.le
  have hQ1 : (Q : ℝ) ≤ x ^ (θ - 1 / 2) := by
    refine (Nat.floor_le (by positivity)).trans ?_
    exact div_le_self (by positivity) hlogB
  have hQx : (Q : ℝ) ≤ x := by
    refine hQ1.trans ?_
    calc x ^ (θ - 1 / 2) ≤ x ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hx1' (by linarith)
      _ = x := Real.rpow_one x
  -- the count of p
  have hFcard : ((F.card : ℕ) : ℝ) ≤ 2 * x ^ (1 / 3 : ℝ) := by
    have h1 : F.card ≤ N := by
      calc F.card ≤ (Icc 1 N).card := Finset.card_filter_le _ _
        _ = N := by simp
    calc ((F.card : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast h1
      _ ≤ 2 * x ^ (1 / 3 : ℝ) := Nat.floor_le (by positivity)
  -- x^epsilon * L ≤ x
  have hεL : x ^ ε * L ≤ x := by
    rw [hL, ← Real.rpow_add hx0]
    calc x ^ (ε + ((5 * θ - 3) / 2 - ε)) ≤ x ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hx1' (by linarith)
      _ = x := Real.rpow_one x
  -- the p sum
  have hSp : ∑ p ∈ F, ((p : ℝ) ^ 2)⁻¹ ≤ 2 * x ^ (-(ε / 4)) * C2 := by
    calc ∑ p ∈ F, ((p : ℝ) ^ 2)⁻¹
        ≤ ∑ p ∈ F, 2 * x ^ (-(ε / 4)) * ((p : ℝ) ^ (3 / 2 : ℝ))⁻¹ := by
          refine Finset.sum_le_sum (fun p hp => ?_)
          rw [hF, Finset.mem_filter, Finset.mem_Icc] at hp
          refine wuLQ_inv_sq x ε hx1' p hp.1.1 ?_
          have h2 := hp.2
          rw [div_lt_iff₀ (by positivity)] at h2
          nlinarith
      _ = 2 * x ^ (-(ε / 4)) * ∑ p ∈ F, ((p : ℝ) ^ (3 / 2 : ℝ))⁻¹ := by rw [Finset.mul_sum]
      _ ≤ 2 * x ^ (-(ε / 4)) * C2 :=
          mul_le_mul_of_nonneg_left (wuLQ_sum_le_tsum _ (by norm_num) _) (by positivity)
  have hSq : ∑ q ∈ Icc 1 Q, ((q : ℝ))⁻¹ ≤ x ^ (ε / 8) * C1 :=
    wuLQ_harmonic x (ε / 8) hx1' (by linarith) Q hQx
  -- rewrite the double sum
  have hsum : ∑ q ∈ Icc 1 Q, log (2 * x) * ∑ p ∈ F, (x ^ θ / ((p : ℝ) ^ 2 * q) + 1)
      = log (2 * x) * (x ^ θ * (∑ q ∈ Icc 1 Q, ((q : ℝ))⁻¹) * (∑ p ∈ F, ((p : ℝ) ^ 2)⁻¹)
        + (Q : ℝ) * (F.card : ℝ)) := by
    rw [← Finset.mul_sum]
    congr 1
    have hin : ∀ q ∈ Icc 1 Q, ∑ p ∈ F, (x ^ θ / ((p : ℝ) ^ 2 * q) + 1)
        = x ^ θ * ((q : ℝ))⁻¹ * (∑ p ∈ F, ((p : ℝ) ^ 2)⁻¹) + (F.card : ℝ) := by
      intro q _
      rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_const, nsmul_eq_mul, mul_one]
      congr 1
      refine Finset.sum_congr rfl (fun p _ => ?_)
      ring
    rw [Finset.sum_congr rfl hin, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
      ← Finset.sum_mul, ← Finset.mul_sum]
    simp
  rw [hsum]
  -- the two exponent identities
  have he1 : x ^ (θ - 1 / 2) * x ^ (1 / 3 : ℝ) = x ^ θ * x ^ (-(1 / 6 : ℝ)) := by
    rw [← Real.rpow_add hx0, ← Real.rpow_add hx0]; ring_nf
  have he2 : x ^ (ε / 8) * x ^ (-(ε / 4)) = x ^ (-(ε / 8)) := by
    rw [← Real.rpow_add hx0]; ring_nf
  have hd1 : x ^ (-(ε / 8)) ≤ x ^ (-δ) :=
    Real.rpow_le_rpow_of_exponent_le hx1' (by linarith [min_le_left (ε / 8) (1 / 6 : ℝ)])
  have hd2 : x ^ (-(1 / 6 : ℝ)) ≤ x ^ (-δ) :=
    Real.rpow_le_rpow_of_exponent_le hx1' (by linarith [min_le_right (ε / 8) (1 / 6 : ℝ)])
  have hxθ : 0 < x ^ θ := Real.rpow_pos_of_pos hx0 θ
  have hSqn : 0 ≤ ∑ q ∈ Icc 1 Q, ((q : ℝ))⁻¹ := Finset.sum_nonneg (fun q _ => by positivity)
  have hSpn : 0 ≤ ∑ p ∈ F, ((p : ℝ) ^ 2)⁻¹ := Finset.sum_nonneg (fun p _ => by positivity)
  have hT1 : x ^ θ * (∑ q ∈ Icc 1 Q, ((q : ℝ))⁻¹) * (∑ p ∈ F, ((p : ℝ) ^ 2)⁻¹)
      ≤ 2 * C1 * C2 * (x ^ θ * x ^ (-δ)) := by
    calc x ^ θ * (∑ q ∈ Icc 1 Q, ((q : ℝ))⁻¹) * (∑ p ∈ F, ((p : ℝ) ^ 2)⁻¹)
        ≤ x ^ θ * (x ^ (ε / 8) * C1) * (2 * x ^ (-(ε / 4)) * C2) := by
          gcongr
      _ = 2 * C1 * C2 * (x ^ θ * (x ^ (ε / 8) * x ^ (-(ε / 4)))) := by ring
      _ = 2 * C1 * C2 * (x ^ θ * x ^ (-(ε / 8))) := by rw [he2]
      _ ≤ 2 * C1 * C2 * (x ^ θ * x ^ (-δ)) := by gcongr
  have hT2 : (Q : ℝ) * (F.card : ℝ) ≤ 2 * (x ^ θ * x ^ (-δ)) := by
    calc (Q : ℝ) * (F.card : ℝ) ≤ x ^ (θ - 1 / 2) * (2 * x ^ (1 / 3 : ℝ)) := by
          gcongr
      _ = 2 * (x ^ (θ - 1 / 2) * x ^ (1 / 3 : ℝ)) := by ring
      _ = 2 * (x ^ θ * x ^ (-(1 / 6 : ℝ))) := by rw [he1]
      _ ≤ 2 * (x ^ θ * x ^ (-δ)) := by gcongr
  have hxδ : 0 < x ^ δ := Real.rpow_pos_of_pos hx0 δ
  have hnegδ : x ^ (-δ) = (x ^ δ)⁻¹ := Real.rpow_neg hx0.le δ
  calc log (2 * x) * (x ^ θ * (∑ q ∈ Icc 1 Q, ((q : ℝ))⁻¹) * (∑ p ∈ F, ((p : ℝ) ^ 2)⁻¹)
        + (Q : ℝ) * (F.card : ℝ))
      ≤ (2 * log x) * (K0 * (x ^ θ * x ^ (-δ))) := by
        have : x ^ θ * (∑ q ∈ Icc 1 Q, ((q : ℝ))⁻¹) * (∑ p ∈ F, ((p : ℝ) ^ 2)⁻¹)
            + (Q : ℝ) * (F.card : ℝ) ≤ K0 * (x ^ θ * x ^ (-δ)) := by
          rw [hK0]; linarith
        have hn : 0 ≤ x ^ θ * (∑ q ∈ Icc 1 Q, ((q : ℝ))⁻¹) * (∑ p ∈ F, ((p : ℝ) ^ 2)⁻¹)
            + (Q : ℝ) * (F.card : ℝ) := by positivity
        exact mul_le_mul hlog2 this hn (by positivity)
    _ = 2 * K0 * x ^ θ * (log x / x ^ δ) := by rw [hnegδ]; field_simp
    _ ≤ 2 * K0 * x ^ θ * (1 / log x ^ A) := by
        have : log x / x ^ δ ≤ 1 / log x ^ A := by
          rw [div_le_div_iff₀ hxδ hlogA]
          linarith
        exact mul_le_mul_of_nonneg_left this (by positivity)
    _ = 2 * K0 * x ^ θ / log x ^ A := by ring

theorem wuPP_class_count_le (S : Finset ℕ) (z h : ℝ) (q a n : ℕ) (hq : 1 ≤ q)
    (ha : a.Coprime q) (hn : 1 ≤ n) (hh : 0 ≤ h) :
    ((S.filter (fun l => z < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ z + h ∧
        l * n ≡ a [MOD q])).card : ℝ) ≤ h / (n * q) + 1 := by
  set T := S.filter (fun l => z < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ z + h ∧
        l * n ≡ a [MOD q]) with hT
  have hnq : (0 : ℝ) < n * q := by
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have : (1 : ℝ) ≤ q := by exact_mod_cast hq
    positivity
  have hpos : 0 ≤ h / (n * q) := div_nonneg hh hnq.le
  rcases T.eq_empty_or_nonempty with hE | hne
  · rw [hE]; simp; linarith
  set m := T.min' hne
  have hm : m ∈ T := T.min'_mem hne
  have hmT := hm
  rw [hT, Finset.mem_filter] at hmT
  obtain ⟨-, hm1, hm2, hm3⟩ := hmT
  have hcop : n.Coprime q := by
    have h1 := Nat.ModEq.gcd_eq hm3
    have h2 : (m * n).gcd q = 1 := by rw [h1]; exact ha
    exact Nat.Coprime.coprime_mul_left h2
  have key : T.card ≤ (range (⌊h / (n * q)⌋₊ + 1)).card := by
    refine Finset.card_le_card_of_injOn (fun s => (s - m) / q) ?_ ?_
    · intro s hs
      have hsm : m ≤ s := T.min'_le s hs
      rw [Finset.mem_coe, hT, Finset.mem_filter] at hs
      obtain ⟨-, hs1, hs2, hs3⟩ := hs
      have hdvd : q ∣ s - m := by
        have : m * n ≡ s * n [MOD q] := hm3.trans hs3.symm
        have h4 : q ∣ s * n - m * n := (Nat.modEq_iff_dvd' (Nat.mul_le_mul_right n hsm)).mp this
        rw [← Nat.sub_mul] at h4
        exact hcop.symm.dvd_of_dvd_mul_right h4
      simp only [Finset.coe_range, Set.mem_Iio]
      apply Nat.lt_succ_of_le
      apply Nat.le_floor
      obtain ⟨j, hj⟩ := hdvd
      rw [hj, Nat.mul_div_cancel_left _ (by omega)]
      have hsm' : ((s - m : ℕ) : ℝ) = (s : ℝ) - m := by rw [Nat.cast_sub hsm]
      have hjr : ((q : ℝ) * j) = (s : ℝ) - m := by rw [← hsm', hj]; push_cast; ring
      push_cast at hm1 hs2
      have : ((q : ℝ) * j) * n < h := by rw [hjr]; nlinarith
      rw [le_div_iff₀ hnq]; nlinarith
    · intro s hs t ht hst
      have hsm : m ≤ s := T.min'_le s hs
      have htm : m ≤ t := T.min'_le t ht
      rw [Finset.mem_coe, hT, Finset.mem_filter] at hs ht
      have hd : ∀ u, m ≤ u → u * n ≡ a [MOD q] → q ∣ u - m := by
        intro u hu hu3
        have : m * n ≡ u * n [MOD q] := hm3.trans hu3.symm
        have h4 : q ∣ u * n - m * n := (Nat.modEq_iff_dvd' (Nat.mul_le_mul_right n hu)).mp this
        rw [← Nat.sub_mul] at h4
        exact hcop.symm.dvd_of_dvd_mul_right h4
      have e1 := Nat.div_mul_cancel (hd s hsm hs.2.2.2)
      have e2 := Nat.div_mul_cancel (hd t htm ht.2.2.2)
      simp only at hst
      have : s - m = t - m := by rw [← e1, ← e2, hst]
      omega
  rw [Finset.card_range] at key
  calc (T.card : ℝ) ≤ ((⌊h / (n * q)⌋₊ + 1 : ℕ) : ℝ) := by exact_mod_cast key
    _ = (⌊h / (n * q)⌋₊ : ℝ) + 1 := by push_cast; ring
    _ ≤ h / (n * q) + 1 := by linarith [Nat.floor_le hpos]

theorem wuWDiff_eq_sum_ite (w : ℕ → ℝ) (z h : ℝ) (hh : 0 ≤ h) (q a l : ℕ) (hl : 1 ≤ l) :
    wuWDiff w z h q a l = ∑ n ∈ range (⌊z + h⌋₊ + 1),
      if (z < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ z + h ∧ l * n ≡ a [MOD q])
        then w n else 0 := by
  unfold wuWDiff wuWSum
  rw [Finset.sum_filter, Finset.sum_filter]
  have hsub : range (⌊z⌋₊ + 1) ⊆ range (⌊z + h⌋₊ + 1) := by
    rw [Finset.range_subset_range]
    have := Nat.floor_le_floor (R := ℝ) (le_add_of_nonneg_right hh : z ≤ z + h)
    omega
  rw [Finset.sum_subset hsub
    (f := fun n => if ((l * n : ℕ) : ℝ) ≤ z ∧ l * n ≡ a [MOD q] then w n else 0) ?_]
  · rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun n _ => ?_)
    push_cast
    by_cases h1 : (l : ℝ) * n ≤ z <;> by_cases h2 : (l : ℝ) * n ≤ z + h <;>
      by_cases h3 : l * n ≡ a [MOD q] <;> simp [h1, h2, h3] <;> linarith
  · intro n _ hn'
    rw [Finset.mem_range, not_lt] at hn'
    have hzn : z < (n : ℝ) := Nat.lt_of_floor_lt (by omega)
    have : (n : ℝ) ≤ ((l * n : ℕ) : ℝ) := by
      exact_mod_cast Nat.le_mul_of_pos_left n (by omega)
    rw [ite_eq_right_iff]
    intro hc; linarith [hc.1]

theorem wuPPw3_nonneg (n : ℕ) : 0 ≤ wuPPw3 n := by
  unfold wuPPw3
  split_ifs
  · exact le_rfl
  · exact le_rfl
  · exact ArithmeticFunction.vonMangoldt_nonneg

theorem wuPPw3_ne_zero (n : ℕ) (hn : wuPPw3 n ≠ 0) :
    ∃ p k : ℕ, p.Prime ∧ 3 ≤ k ∧ p ^ k = n ∧ wuPPw3 n = Real.log p := by
  unfold wuPPw3 at hn ⊢
  by_cases hp : n.Prime
  · simp [hp] at hn
  by_cases hs : ∃ p, p.Prime ∧ n = p ^ 2
  · simp [hp, hs] at hn
  simp only [hp, hs, ite_false] at hn ⊢
  obtain ⟨p, k, hpp, hk, rfl⟩ :=
    (isPrimePow_nat_iff _).mp (ArithmeticFunction.vonMangoldt_ne_zero_iff.mp hn)
  refine ⟨p, k, hpp, ?_, rfl, ?_⟩
  · by_contra hk3
    interval_cases k
    · exact hp (by simpa using hpp)
    · exact hs ⟨p, hpp, rfl⟩
  · rw [ArithmeticFunction.vonMangoldt_apply_pow (by omega),
      ArithmeticFunction.vonMangoldt_apply_prime hpp]

/-- Proved here, formerly a LEAF: Wu 1993 page 111, prime powers n = p^k with k at least 3, the count for one q, by the
pair p, k. Here n at most 2 x, so 2^k at most 2 x and k at most log_2 (2 x), and n above
x / (2 L) since z < l n with l at most L. For each pair the l lie in (z / n, (z + h) / n] and in
the class a n^(-1) mod q, at most h / (n q) + 1 of them, with weight log p at most log (2 x).
The sum over p runs over every integer p at least 2, a majorant of the primes. Class MEDIUM. -/
theorem leaf_wu_pp_higher_count :
    ∀ θ ε : ℝ, 0 < ε → 3 / 5 + ε ≤ θ → θ ≤ 1 → ∀ x : ℝ, 2 ≤ x →
      ∀ g : ℕ → ℝ, (∀ n, |g n| ≤ 1) →
      ∀ q a : ℕ, 1 ≤ q → a.Coprime q → ∀ h z : ℝ, 0 ≤ h → h ≤ x ^ θ → x / 2 < z → z ≤ x →
        |∑ l ∈ (Icc 1 ⌊x ^ ((5 * θ - 3) / 2 - ε)⌋₊).filter (fun l => l.Coprime q),
            g l * wuWDiff wuPPw3 z h q a l| ≤
          log (2 * x) * ∑ k ∈ Icc 3 (Nat.log 2 ⌊2 * x⌋₊),
            ∑ p ∈ (Icc 2 ⌊2 * x⌋₊).filter (fun (p : ℕ) => (p : ℝ) ^ k ≤ 2 * x ∧
                x / (2 * x ^ ((5 * θ - 3) / 2 - ε)) < (p : ℝ) ^ k),
              (x ^ θ / ((p : ℝ) ^ k * q) + 1) := by
  intro θ ε hε hθ hθ1 x hx g hg q a hq ha h z hh0 hh hz1 hz2
  classical
  set Lr := x ^ ((5 * θ - 3) / 2 - ε) with hLr
  set Ls := (Icc 1 ⌊Lr⌋₊).filter (fun l => l.Coprime q) with hLs
  set N := range (⌊z + h⌋₊ + 1) with hN
  set K := Nat.log 2 ⌊2 * x⌋₊ with hK
  set P : ℕ → Finset ℕ := fun k => (Icc 2 ⌊2 * x⌋₊).filter (fun (p : ℕ) => (p : ℝ) ^ k ≤ 2 * x ∧
                x / (2 * Lr) < (p : ℝ) ^ k) with hP
  set G : ℕ → ℕ → ℝ := fun k p => x ^ θ / ((p : ℝ) ^ k * q) + 1 with hG
  set C : ℕ → ℕ → Prop := fun l n =>
    z < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ z + h ∧ l * n ≡ a [MOD q] with hC
  have hx0 : 0 < x := by linarith
  have hLr0 : 0 < Lr := Real.rpow_pos_of_pos hx0 _
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  have hlog0 : 0 ≤ log (2 * x) := Real.log_nonneg (by linarith)
  have hxθ : x ^ θ ≤ x := by
    have := Real.rpow_le_rpow_of_exponent_le (by linarith : (1 : ℝ) ≤ x) hθ1
    simpa using this
  have hG0 : ∀ k p, 0 ≤ G k p := fun k p => by
    simp only [hG]; positivity
  -- step 1: each difference as a sum
  have hD : ∀ l ∈ Ls, wuWDiff wuPPw3 z h q a l =
      ∑ n ∈ N, if C l n then wuPPw3 n else 0 := by
    intro l hl
    have hl1 : 1 ≤ l := (Finset.mem_Icc.mp (Finset.mem_filter.mp hl).1).1
    exact wuWDiff_eq_sum_ite wuPPw3 z h hh0 q a l hl1
  have hD0 : ∀ l ∈ Ls, 0 ≤ wuWDiff wuPPw3 z h q a l := by
    intro l hl
    rw [hD l hl]
    exact Finset.sum_nonneg (fun n _ => by split_ifs <;> simp [wuPPw3_nonneg])
  -- step 2: absolute value
  have h2 : |∑ l ∈ Ls, g l * wuWDiff wuPPw3 z h q a l| ≤
      ∑ l ∈ Ls, wuWDiff wuPPw3 z h q a l := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun l hl => ?_))
    rw [abs_mul, abs_of_nonneg (hD0 l hl)]
    exact mul_le_of_le_one_left (hD0 l hl) (hg l)
  -- step 3: swap
  have h3 : ∑ l ∈ Ls, wuWDiff wuPPw3 z h q a l =
      ∑ n ∈ N, wuPPw3 n * ((Ls.filter (fun l => C l n)).card : ℝ) := by
    rw [Finset.sum_congr rfl hD, Finset.sum_comm]
    refine Finset.sum_congr rfl (fun n _ => ?_)
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
  -- step 4: per n bound
  have h4 : ∀ n ∈ N, wuPPw3 n * ((Ls.filter (fun l => C l n)).card : ℝ) ≤
      log (2 * x) * ∑ k ∈ Icc 3 K, ∑ p ∈ P k, if p ^ k = n then G k p else 0 := by
    intro n _
    have hR0 : 0 ≤ log (2 * x) * ∑ k ∈ Icc 3 K, ∑ p ∈ P k, if p ^ k = n then G k p else 0 :=
      mul_nonneg hlog0 (Finset.sum_nonneg (fun k _ => Finset.sum_nonneg
        (fun p _ => by split_ifs <;> simp [hG0])))
    by_cases hw : wuPPw3 n = 0
    · rw [hw, zero_mul]; exact hR0
    obtain ⟨p, k, hp, hk3, hpk, hwn⟩ := wuPPw3_ne_zero n hw
    rcases (Ls.filter (fun l => C l n)).eq_empty_or_nonempty with hE | ⟨l, hl⟩
    · rw [hE, Finset.card_empty, Nat.cast_zero, mul_zero]; exact hR0
    rw [Finset.mem_filter, hLs, Finset.mem_filter, Finset.mem_Icc] at hl
    obtain ⟨⟨⟨hl1, hlL⟩, -⟩, hc1, hc2, hc3⟩ := hl
    have hp2 : 2 ≤ p := hp.two_le
    have hn1 : 1 ≤ n := by rw [← hpk]; exact Nat.one_le_pow _ _ (by omega)
    have hnr : (n : ℝ) = (p : ℝ) ^ k := by rw [← hpk]; push_cast; ring
    push_cast at hc1 hc2
    have hl1r : (1 : ℝ) ≤ l := by exact_mod_cast hl1
    have hn1r : (1 : ℝ) ≤ n := by exact_mod_cast hn1
    have hn2x : (n : ℝ) ≤ 2 * x := by nlinarith
    have hpn : p ≤ n := by
      rw [← hpk]; exact Nat.le_self_pow (by omega) p
    have hpnr : (p : ℝ) ≤ n := by exact_mod_cast hpn
    have hp2r : (2 : ℝ) ≤ p := by exact_mod_cast hp2
    have hlLr : (l : ℝ) ≤ Lr := (Nat.cast_le.mpr hlL).trans (Nat.floor_le hLr0.le)
    have hlow : x / (2 * Lr) < (p : ℝ) ^ k := by
      rw [← hnr, div_lt_iff₀ (by positivity)]
      nlinarith
    have hkK : k ∈ Icc 3 K := by
      refine Finset.mem_Icc.mpr ⟨hk3, Nat.le_log_of_pow_le (by norm_num) ?_⟩
      apply Nat.le_floor
      have : 2 ^ k ≤ n := by rw [← hpk]; exact Nat.pow_le_pow_left hp2 k
      have : ((2 ^ k : ℕ) : ℝ) ≤ n := by exact_mod_cast this
      linarith
    have hpP : p ∈ P k := by
      simp only [hP, Finset.mem_filter, Finset.mem_Icc]
      refine ⟨⟨hp2, Nat.le_floor (by linarith)⟩, by rw [← hnr]; exact hn2x, hlow⟩
    have hcnt := wuPP_class_count_le Ls z h q a n hq ha hn1 hh0
    have hlogp : wuPPw3 n ≤ log (2 * x) := by
      rw [hwn]; exact Real.log_le_log (by linarith) (by linarith)
    have hwn0 : 0 ≤ wuPPw3 n := wuPPw3_nonneg n
    have hcnt' : ((Ls.filter (fun l => C l n)).card : ℝ) ≤ G k p := by
      refine hcnt.trans ?_
      simp only [hG]
      rw [← hnr]
      gcongr
    have hsingle : G k p ≤ ∑ k ∈ Icc 3 K, ∑ p ∈ P k, if p ^ k = n then G k p else 0 := by
      have hnn : ∀ k' p', 0 ≤ (if p' ^ k' = n then G k' p' else 0) := fun k' p' => by
        split_ifs
        · exact hG0 k' p'
        · exact le_rfl
      calc G k p = (if p ^ k = n then G k p else 0) := by simp [hpk]
        _ ≤ ∑ p' ∈ P k, if p' ^ k = n then G k p' else 0 :=
          Finset.single_le_sum (f := fun p' => if p' ^ k = n then G k p' else 0)
            (fun p' _ => hnn k p') hpP
        _ ≤ ∑ k' ∈ Icc 3 K, ∑ p' ∈ P k', if p' ^ k' = n then G k' p' else 0 :=
          Finset.single_le_sum (f := fun k' => ∑ p' ∈ P k', if p' ^ k' = n then G k' p' else 0)
            (fun k' _ => Finset.sum_nonneg (fun p' _ => hnn k' p')) hkK
    calc wuPPw3 n * ((Ls.filter (fun l => C l n)).card : ℝ)
        ≤ log (2 * x) * G k p := mul_le_mul hlogp hcnt' (by positivity) hlog0
      _ ≤ _ := mul_le_mul_of_nonneg_left hsingle hlog0
  -- step 5: assemble
  calc |∑ l ∈ Ls, g l * wuWDiff wuPPw3 z h q a l|
      ≤ ∑ n ∈ N, wuPPw3 n * ((Ls.filter (fun l => C l n)).card : ℝ) := h3 ▸ h2
    _ ≤ ∑ n ∈ N, log (2 * x) * ∑ k ∈ Icc 3 K, ∑ p ∈ P k, if p ^ k = n then G k p else 0 :=
        Finset.sum_le_sum h4
    _ = log (2 * x) * ∑ k ∈ Icc 3 K, ∑ p ∈ P k, ∑ n ∈ N, if p ^ k = n then G k p else 0 := by
        rw [← Finset.mul_sum]; congr 1
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl (fun k _ => ?_)
        rw [Finset.sum_comm]
    _ ≤ log (2 * x) * ∑ k ∈ Icc 3 K, ∑ p ∈ P k, G k p := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun k _ =>
          Finset.sum_le_sum (fun p _ => ?_))) hlog0
        rw [Finset.sum_ite_eq]
        split_ifs
        · exact le_rfl
        · exact hG0 k p

theorem wuS1_inv_pow (x ε : ℝ) (hx : 1 ≤ x) (p k : ℕ) (hp : 1 ≤ p) (hk : 2 ≤ k)
    (h : x ^ ε < 2 * (p : ℝ) ^ k) :
    ((p : ℝ) ^ k)⁻¹ ≤ 2 * x ^ (-(ε / 4)) * ((p : ℝ) ^ (3 / 2 : ℝ))⁻¹ := by
  have hx0 : 0 < x := by linarith
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp
  set y := (p : ℝ) ^ k with hy
  have hy0 : 0 < y := by positivity
  have hpy : (p : ℝ) ^ 2 ≤ y := pow_le_pow_right₀ hp1 hk
  set b := Real.sqrt (p : ℝ) with hb
  have hb0 : 0 < b := Real.sqrt_pos.mpr hp0
  have hb2 : b ^ 2 = (p : ℝ) := Real.sq_sqrt hp0.le
  have h32 : (p : ℝ) ^ (3 / 2 : ℝ) = b ^ 3 := by
    rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hp0, Real.rpow_one,
      ← Real.sqrt_eq_rpow, ← hb, ← hb2]
    ring
  set a := x ^ (ε / 4) with ha
  have ha0 : 0 < a := Real.rpow_pos_of_pos hx0 _
  have ha4 : a ^ 4 = x ^ ε := by
    rw [ha, ← Real.rpow_natCast, ← Real.rpow_mul hx0.le]
    norm_num
  have hb4 : b ^ 4 ≤ y := by rw [show b ^ 4 = (b ^ 2) ^ 2 by ring, hb2]; exact hpy
  have hab : a * b ^ 3 ≤ 2 * y := by
    by_contra hc
    replace hc := not_le.mp hc
    have h1 : (2 * y) ^ 4 ≤ (a * b ^ 3) ^ 4 := pow_le_pow_left₀ (by positivity) hc.le 4
    have h2 : (a * b ^ 3) ^ 4 = a ^ 4 * (b ^ 4) ^ 3 := by ring
    have h3 : (b ^ 4) ^ 3 ≤ y ^ 3 := pow_le_pow_left₀ (by positivity) hb4 3
    have h4 : a ^ 4 * (b ^ 4) ^ 3 ≤ 2 * y * y ^ 3 := by
      rw [ha4]; exact mul_le_mul h.le h3 (by positivity) (by positivity)
    have h5 : (2 * y) ^ 4 = 16 * (y * y ^ 3) := by ring
    have : 0 < y * y ^ 3 := by positivity
    nlinarith
  have hneg : x ^ (-(ε / 4)) = a⁻¹ := by rw [Real.rpow_neg hx0.le]
  rw [h32, hneg]
  rw [show 2 * a⁻¹ * (b ^ 3)⁻¹ = 2 / (a * b ^ 3) by field_simp]
  rw [inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
  linarith

theorem wuS1_card (x : ℝ) (hx : 0 < x) (k M : ℕ) (hk : 3 ≤ k) (R : ℕ → Prop) [DecidablePred R] :
    (((Icc 2 M).filter (fun (p : ℕ) => (p : ℝ) ^ k ≤ 2 * x ∧ R p)).card : ℝ) ≤
      2 * x ^ (1 / 3 : ℝ) := by
  have hsub : (Icc 2 M).filter (fun (p : ℕ) => (p : ℝ) ^ k ≤ 2 * x ∧ R p) ⊆
      Icc 1 ⌊2 * x ^ (1 / 3 : ℝ)⌋₊ := by
    intro p hp
    rw [Finset.mem_filter, Finset.mem_Icc] at hp
    rw [Finset.mem_Icc]
    refine ⟨by omega, Nat.le_floor ?_⟩
    by_contra hc
    replace hc := not_le.mp hc
    have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (show 1 ≤ p by omega)
    have h3 : (p : ℝ) ^ 3 ≤ (p : ℝ) ^ k := pow_le_pow_right₀ hp1 hk
    have hc3 : (2 * x ^ (1 / 3 : ℝ)) ^ 3 ≤ (p : ℝ) ^ 3 :=
      pow_le_pow_left₀ (by positivity) hc.le 3
    have he : (x ^ (1 / 3 : ℝ)) ^ 3 = x := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hx.le]; norm_num
    have : (2 * x ^ (1 / 3 : ℝ)) ^ 3 = 8 * x := by rw [mul_pow, he]; norm_num
    linarith [hp.2.1]
  calc (((Icc 2 M).filter (fun (p : ℕ) => (p : ℝ) ^ k ≤ 2 * x ∧ R p)).card : ℝ)
      ≤ ((Icc 1 ⌊2 * x ^ (1 / 3 : ℝ)⌋₊).card : ℝ) := by exact_mod_cast Finset.card_le_card hsub
    _ = (⌊2 * x ^ (1 / 3 : ℝ)⌋₊ : ℝ) := by simp
    _ ≤ 2 * x ^ (1 / 3 : ℝ) := Nat.floor_le (by positivity)

theorem wuS1_log_le (x : ℝ) (hx : 2 ≤ x) :
    ((Nat.log 2 ⌊2 * x⌋₊ : ℕ) : ℝ) ≤ 4 * Real.log x := by
  have hx0 : 0 < x := by linarith
  have hF : ⌊2 * x⌋₊ ≠ 0 := by
    have : 1 ≤ ⌊2 * x⌋₊ := Nat.le_floor (by push_cast; linarith)
    omega
  have h1 : 2 ^ (Nat.log 2 ⌊2 * x⌋₊) ≤ ⌊2 * x⌋₊ := Nat.pow_log_le_self 2 hF
  have h2 : ((2 : ℝ)) ^ (Nat.log 2 ⌊2 * x⌋₊) ≤ 2 * x := by
    have : ((2 ^ (Nat.log 2 ⌊2 * x⌋₊) : ℕ) : ℝ) ≤ (⌊2 * x⌋₊ : ℝ) := by exact_mod_cast h1
    push_cast at this
    exact this.trans (Nat.floor_le (by linarith))
  have h3 := Real.log_le_log (by positivity) h2
  rw [Real.log_pow, Real.log_mul (by norm_num) hx0.ne'] at h3
  have hl2 := Real.log_two_gt_d9
  have hl2x : Real.log 2 ≤ Real.log x := Real.log_le_log (by norm_num) hx
  have hK0 : (0 : ℝ) ≤ (Nat.log 2 ⌊2 * x⌋₊ : ℕ) := by positivity
  nlinarith

theorem wuS1_perk (x θ ε Lr : ℝ) (hx : 1 ≤ x) (hLr : 0 < Lr) (hεL : x ^ ε * Lr ≤ x)
    (q : ℕ) (hq : 1 ≤ q) (k M : ℕ) (hk : 3 ≤ k) :
    ∑ p ∈ (Icc 2 M).filter (fun (p : ℕ) => (p : ℝ) ^ k ≤ 2 * x ∧ x / (2 * Lr) < (p : ℝ) ^ k),
        (x ^ θ / ((p : ℝ) ^ k * q) + 1) ≤
      x ^ θ / q * (2 * x ^ (-(ε / 4)) * ∑' n : ℕ, ((n : ℝ) ^ (3 / 2 : ℝ))⁻¹) +
        2 * x ^ (1 / 3 : ℝ) := by
  have hx0 : 0 < x := by linarith
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  set F := (Icc 2 M).filter (fun (p : ℕ) => (p : ℝ) ^ k ≤ 2 * x ∧ x / (2 * Lr) < (p : ℝ) ^ k)
    with hF
  have hS : ∑ p ∈ F, ((p : ℝ) ^ k)⁻¹ ≤
      2 * x ^ (-(ε / 4)) * ∑' n : ℕ, ((n : ℝ) ^ (3 / 2 : ℝ))⁻¹ := by
    calc ∑ p ∈ F, ((p : ℝ) ^ k)⁻¹
        ≤ ∑ p ∈ F, 2 * x ^ (-(ε / 4)) * ((p : ℝ) ^ (3 / 2 : ℝ))⁻¹ := by
          refine Finset.sum_le_sum (fun p hp => ?_)
          rw [hF, Finset.mem_filter, Finset.mem_Icc] at hp
          refine wuS1_inv_pow x ε hx p k (by omega) (by omega) ?_
          have h2 := hp.2.2
          rw [div_lt_iff₀ (by positivity)] at h2
          have hxe : 0 < x ^ ε := Real.rpow_pos_of_pos hx0 _
          nlinarith
      _ = 2 * x ^ (-(ε / 4)) * ∑ p ∈ F, ((p : ℝ) ^ (3 / 2 : ℝ))⁻¹ := by rw [Finset.mul_sum]
      _ ≤ _ := mul_le_mul_of_nonneg_left (wuLQ_sum_le_tsum _ (by norm_num) _) (by positivity)
  have hc := wuS1_card x hx0 k M hk (fun p => x / (2 * Lr) < (p : ℝ) ^ k)
  have he : ∑ p ∈ F, (x ^ θ / ((p : ℝ) ^ k * q) + 1) =
      x ^ θ / q * ∑ p ∈ F, ((p : ℝ) ^ k)⁻¹ + (F.card : ℝ) := by
    rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_const, nsmul_eq_mul, mul_one]
    congr 1
    refine Finset.sum_congr rfl (fun p _ => ?_)
    field_simp
  rw [he]
  have : 0 ≤ x ^ θ / q := by positivity
  gcongr

/-- Proved here, formerly a LEAF: the sum over q at most Q of the bound of `leaf_wu_pp_higher_count`, Wu 1993 page 111.
For each k at least 3 the sum of 1 / p^k over p^k above P = x / (2 L), at least x^epsilon / 2,
is O(P^(-2/3)), and the number of pairs p, k is O(x^(1/3) log x); with at most log_2 (2 x) values
of k the total is O(x^(theta - min(2 epsilon / 3, 1/6)) log^3 x). Every B. Class EASY to MEDIUM. -/
theorem leaf_wu_pp_higher_qsum :
    ∀ θ ε A B : ℝ, 0 < ε → 3 / 5 + ε ≤ θ → θ ≤ 1 → 0 < A → 0 < B →
      ∃ K : ℝ, 0 < K ∧ ∃ x0 : ℝ, ∀ x : ℝ, x0 ≤ x →
        ∑ q ∈ Icc 1 ⌊x ^ (θ - 1 / 2) / log x ^ B⌋₊,
          log (2 * x) * ∑ k ∈ Icc 3 (Nat.log 2 ⌊2 * x⌋₊),
            ∑ p ∈ (Icc 2 ⌊2 * x⌋₊).filter (fun (p : ℕ) => (p : ℝ) ^ k ≤ 2 * x ∧
                x / (2 * x ^ ((5 * θ - 3) / 2 - ε)) < (p : ℝ) ^ k),
              (x ^ θ / ((p : ℝ) ^ k * q) + 1) ≤ K * x ^ θ / log x ^ A := by
  intro θ ε A B hε hθ hθ1 hA hB
  set C1 : ℝ := ∑' n : ℕ, ((n : ℝ) ^ (1 + ε / 8))⁻¹ with hC1
  set C2 : ℝ := ∑' n : ℕ, ((n : ℝ) ^ (3 / 2 : ℝ))⁻¹ with hC2
  have hC1n : 0 ≤ C1 := tsum_nonneg (fun n => by positivity)
  have hC2n : 0 ≤ C2 := tsum_nonneg (fun n => by positivity)
  set δ : ℝ := min (ε / 8) (1 / 6) with hδ
  have hδ0 : 0 < δ := lt_min (by linarith) (by norm_num)
  set K0 : ℝ := 16 * (C1 * C2 + 1) with hK0
  have hK0p : 0 < K0 := by positivity
  refine ⟨K0, hK0p, ?_⟩
  have hev := (isLittleO_log_rpow_rpow_atTop (2 + A) hδ0).bound (show (0 : ℝ) < 1 by norm_num)
  obtain ⟨x1, hx1⟩ := Filter.eventually_atTop.mp hev
  refine ⟨max x1 3, fun x hx => ?_⟩
  have hx3 : 3 ≤ x := (le_max_right _ _).trans hx
  have hx0 : 0 < x := by linarith
  have hx1' : 1 ≤ x := by linarith
  have hlog1 : 1 ≤ log x := by
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9])
  have hlog0 : 0 < log x := by linarith
  have hLA : log x ^ 2 * log x ^ A ≤ x ^ δ := by
    have := hx1 x ((le_max_left _ _).trans hx)
    rw [Real.norm_of_nonneg (Real.rpow_nonneg hlog0.le _),
      Real.norm_of_nonneg (Real.rpow_nonneg hx0.le _), one_mul,
      Real.rpow_add hlog0, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at this
    exact this
  have hlogA : 0 < log x ^ A := Real.rpow_pos_of_pos hlog0 A
  have hlog2 : log (2 * x) ≤ 2 * log x := by
    rw [Real.log_mul (by norm_num) hx0.ne']
    have : log 2 ≤ log x := Real.log_le_log (by norm_num) (by linarith)
    linarith
  have hlog2n : 0 ≤ log (2 * x) := Real.log_nonneg (by linarith)
  set Q := ⌊x ^ (θ - 1 / 2) / log x ^ B⌋₊ with hQdef
  set Kk := Nat.log 2 ⌊2 * x⌋₊ with hKk
  set L := x ^ ((5 * θ - 3) / 2 - ε) with hL
  have hL0 : 0 < L := Real.rpow_pos_of_pos hx0 _
  have hlogB : 1 ≤ log x ^ B := Real.one_le_rpow hlog1 hB.le
  have hQ1 : (Q : ℝ) ≤ x ^ (θ - 1 / 2) := by
    refine (Nat.floor_le (by positivity)).trans ?_
    exact div_le_self (by positivity) hlogB
  have hQx : (Q : ℝ) ≤ x := by
    refine hQ1.trans ?_
    calc x ^ (θ - 1 / 2) ≤ x ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hx1' (by linarith)
      _ = x := Real.rpow_one x
  have hεL : x ^ ε * L ≤ x := by
    rw [hL, ← Real.rpow_add hx0]
    calc x ^ (ε + ((5 * θ - 3) / 2 - ε)) ≤ x ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hx1' (by linarith)
      _ = x := Real.rpow_one x
  have hKk : (Kk : ℝ) ≤ 4 * log x := wuS1_log_le x (by linarith)
  set E := x ^ (-(ε / 4)) with hE
  have hE0 : 0 < E := Real.rpow_pos_of_pos hx0 _
  have hx13 : 0 < x ^ (1 / 3 : ℝ) := Real.rpow_pos_of_pos hx0 _
  have hxθ : 0 < x ^ θ := Real.rpow_pos_of_pos hx0 θ
  -- per q bound
  have hq : ∀ q ∈ Icc 1 Q,
      log (2 * x) * ∑ k ∈ Icc 3 Kk,
            ∑ p ∈ (Icc 2 ⌊2 * x⌋₊).filter (fun (p : ℕ) => (p : ℝ) ^ k ≤ 2 * x ∧
                x / (2 * L) < (p : ℝ) ^ k),
              (x ^ θ / ((p : ℝ) ^ k * q) + 1) ≤
        8 * log x ^ 2 * (x ^ θ * (2 * E * C2) * ((q : ℝ))⁻¹ + 2 * x ^ (1 / 3 : ℝ)) := by
    intro q hqm
    have hq1 : 1 ≤ q := (Finset.mem_Icc.mp hqm).1
    have hq0 : (0 : ℝ) < q := by exact_mod_cast hq1
    set Bq := x ^ θ / q * (2 * E * C2) + 2 * x ^ (1 / 3 : ℝ) with hBq
    have hBq0 : 0 ≤ Bq := by positivity
    have hin : ∑ k ∈ Icc 3 Kk,
            ∑ p ∈ (Icc 2 ⌊2 * x⌋₊).filter (fun (p : ℕ) => (p : ℝ) ^ k ≤ 2 * x ∧
                x / (2 * L) < (p : ℝ) ^ k),
              (x ^ θ / ((p : ℝ) ^ k * q) + 1) ≤ 4 * log x * Bq := by
      calc _ ≤ ∑ k ∈ Icc 3 Kk, Bq := Finset.sum_le_sum (fun k hk =>
              wuS1_perk x θ ε L hx1' hL0 hεL q hq1 k _ (Finset.mem_Icc.mp hk).1)
        _ = ((Icc 3 Kk).card : ℝ) * Bq := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (Kk : ℝ) * Bq := by
            gcongr
            have : (Icc 3 Kk).card ≤ Kk := by simp
            exact_mod_cast this
        _ ≤ 4 * log x * Bq := by gcongr
    have hin0 : 0 ≤ ∑ k ∈ Icc 3 Kk,
            ∑ p ∈ (Icc 2 ⌊2 * x⌋₊).filter (fun (p : ℕ) => (p : ℝ) ^ k ≤ 2 * x ∧
                x / (2 * L) < (p : ℝ) ^ k),
              (x ^ θ / ((p : ℝ) ^ k * q) + 1) :=
      Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => by positivity))
    calc _ ≤ (2 * log x) * (4 * log x * Bq) := mul_le_mul hlog2 hin hin0 (by positivity)
      _ = _ := by rw [hBq]; field_simp; ring
  refine (Finset.sum_le_sum hq).trans ?_
  rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
    nsmul_eq_mul]
  simp only [Nat.card_Icc, add_tsub_cancel_right]
  have hSq : ∑ q ∈ Icc 1 Q, ((q : ℝ))⁻¹ ≤ x ^ (ε / 8) * C1 :=
    wuLQ_harmonic x (ε / 8) hx1' (by linarith) Q hQx
  have hSqn : 0 ≤ ∑ q ∈ Icc 1 Q, ((q : ℝ))⁻¹ := Finset.sum_nonneg (fun q _ => by positivity)
  have he1 : x ^ (θ - 1 / 2) * x ^ (1 / 3 : ℝ) = x ^ θ * x ^ (-(1 / 6 : ℝ)) := by
    rw [← Real.rpow_add hx0, ← Real.rpow_add hx0]; ring_nf
  have he2 : x ^ (ε / 8) * E = x ^ (-(ε / 8)) := by
    rw [hE, ← Real.rpow_add hx0]; ring_nf
  have hd1 : x ^ (-(ε / 8)) ≤ x ^ (-δ) :=
    Real.rpow_le_rpow_of_exponent_le hx1' (by linarith [min_le_left (ε / 8) (1 / 6 : ℝ)])
  have hd2 : x ^ (-(1 / 6 : ℝ)) ≤ x ^ (-δ) :=
    Real.rpow_le_rpow_of_exponent_le hx1' (by linarith [min_le_right (ε / 8) (1 / 6 : ℝ)])
  have hT1 : x ^ θ * (2 * E * C2) * ∑ q ∈ Icc 1 Q, ((q : ℝ))⁻¹ ≤
      2 * C1 * C2 * (x ^ θ * x ^ (-δ)) := by
    calc x ^ θ * (2 * E * C2) * ∑ q ∈ Icc 1 Q, ((q : ℝ))⁻¹
        ≤ x ^ θ * (2 * E * C2) * (x ^ (ε / 8) * C1) := by gcongr
      _ = 2 * C1 * C2 * (x ^ θ * (x ^ (ε / 8) * E)) := by ring
      _ = 2 * C1 * C2 * (x ^ θ * x ^ (-(ε / 8))) := by rw [he2]
      _ ≤ 2 * C1 * C2 * (x ^ θ * x ^ (-δ)) := by gcongr
  have hT2 : (Q : ℝ) * (2 * x ^ (1 / 3 : ℝ)) ≤ 2 * (x ^ θ * x ^ (-δ)) := by
    calc (Q : ℝ) * (2 * x ^ (1 / 3 : ℝ)) ≤ x ^ (θ - 1 / 2) * (2 * x ^ (1 / 3 : ℝ)) := by
          gcongr
      _ = 2 * (x ^ (θ - 1 / 2) * x ^ (1 / 3 : ℝ)) := by ring
      _ = 2 * (x ^ θ * x ^ (-(1 / 6 : ℝ))) := by rw [he1]
      _ ≤ 2 * (x ^ θ * x ^ (-δ)) := by gcongr
  have hxδ : 0 < x ^ δ := Real.rpow_pos_of_pos hx0 δ
  have hnegδ : x ^ (-δ) = (x ^ δ)⁻¹ := Real.rpow_neg hx0.le δ
  have hsum : x ^ θ * (2 * E * C2) * ∑ q ∈ Icc 1 Q, ((q : ℝ))⁻¹ +
      (Q : ℝ) * (2 * x ^ (1 / 3 : ℝ)) ≤ 2 * (C1 * C2 + 1) * (x ^ θ * x ^ (-δ)) := by
    nlinarith
  have hL2 : 0 ≤ 8 * log x ^ 2 := by positivity
  calc 8 * log x ^ 2 * (x ^ θ * (2 * E * C2) * ∑ q ∈ Icc 1 Q, ((q : ℝ))⁻¹ +
      (Q : ℝ) * (2 * x ^ (1 / 3 : ℝ)))
      ≤ 8 * log x ^ 2 * (2 * (C1 * C2 + 1) * (x ^ θ * x ^ (-δ))) :=
        mul_le_mul_of_nonneg_left hsum hL2
    _ = K0 * x ^ θ * (log x ^ 2 / x ^ δ) := by rw [hnegδ, hK0]; field_simp; ring
    _ ≤ K0 * x ^ θ * (1 / log x ^ A) := by
        have : log x ^ 2 / x ^ δ ≤ 1 / log x ^ A := by
          rw [div_le_div_iff₀ hxδ hlogA]
          linarith
        exact mul_le_mul_of_nonneg_left this (by positivity)
    _ = K0 * x ^ θ / log x ^ A := by ring

/-- The exact statement of `leaf_split118_wu_pp_square_small_l` from the count and the q sum. -/
theorem wuPP_square_small_l_of_parts : type_of% leaf_split118_wu_pp_square_small_l := by
  intro θ ε A B hε hθ hθ1 hA hB
  obtain ⟨K, hK, x0, H⟩ := leaf_wu_pp_square_small_l_qsum θ ε A B hε hθ hθ1 hA hB
  refine ⟨K, hK, max x0 2, fun x hx g hg a h z ha hh hz => ?_⟩
  have hx2 : 2 ≤ x := (le_max_right _ _).trans hx
  refine le_trans (Finset.sum_le_sum (fun q hq => ?_)) (H x ((le_max_left _ _).trans hx))
  have hq1 : 1 ≤ q := (Finset.mem_Icc.mp hq).1
  exact leaf_wu_pp_square_small_l_count θ ε hε hθ hθ1 x hx2 g hg q (a q) hq1 (ha q) (h q) (z q)
    (hh q).1 (hh q).2 (hz q).1 (hz q).2

/-- The exact statement of `leaf_split118_wu_pp_square_large_l` from the count and the q sum. -/
theorem wuPP_square_large_l_of_parts : type_of% leaf_split118_wu_pp_square_large_l := by
  intro θ ε A B hε hθ hθ1 hA hB
  obtain ⟨K, hK, x0, H⟩ := leaf_wu_pp_square_large_l_qsum θ ε A B hε hθ hθ1 hA hB
  refine ⟨K, hK, max x0 2, fun x hx g hg a h z ha hh hz => ?_⟩
  have hx2 : 2 ≤ x := (le_max_right _ _).trans hx
  refine le_trans (Finset.sum_le_sum (fun q hq => ?_)) (H x ((le_max_left _ _).trans hx))
  have hq1 : 1 ≤ q := (Finset.mem_Icc.mp hq).1
  exact leaf_wu_pp_square_large_l_count θ ε hε hθ hθ1 x hx2 g hg q (a q) hq1 (ha q) (h q) (z q)
    (hh q).1 (hh q).2 (hz q).1 (hz q).2

/-- The exact statement of `leaf_split118_wu_pp_higher` from the count and the q sum. -/
theorem wuPP_higher_of_parts : type_of% leaf_split118_wu_pp_higher := by
  intro θ ε A B hε hθ hθ1 hA hB
  obtain ⟨K, hK, x0, H⟩ := leaf_wu_pp_higher_qsum θ ε A B hε hθ hθ1 hA hB
  refine ⟨K, hK, max x0 2, fun x hx g hg a h z ha hh hz => ?_⟩
  have hx2 : 2 ≤ x := (le_max_right _ _).trans hx
  refine le_trans (Finset.sum_le_sum (fun q hq => ?_)) (H x ((le_max_left _ _).trans hx))
  have hq1 : 1 ≤ q := (Finset.mem_Icc.mp hq).1
  exact leaf_wu_pp_higher_count θ ε hε hθ hθ1 x hx2 g hg q (a q) hq1 (ha q) (h q) (z q)
    (hh q).1 (hh q).2 (hz q).1 (hz q).2

#print axioms leaf_wu_pp_square_small_l_qsum
#print axioms leaf_wu_pp_square_large_l_count
#print axioms leaf_wu_pp_square_large_l_qsum
#print axioms leaf_wu_pp_higher_count
#print axioms leaf_wu_pp_higher_qsum
#print axioms wuPP_square_small_l_of_parts
#print axioms wuPP_square_large_l_of_parts
#print axioms wuPP_higher_of_parts

end LeanLab.Cai2002
