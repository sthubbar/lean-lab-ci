/-
Split306SmallMidAbel: the Abel summation behind display 34 of BJS for 2 ≤ s, phi on [1, ∞),
ROUTE BURST S6 burst-20261209, unit S6-01 KEEP GOING. Bordignon, Johnston and Starichkova,
arXiv 2207.09452v6, papers/P0009.pdf, display 34, page 11, and Nathanson Theorem 9.5.
This is the same two step design as the unmerged branches claude/Cai2002-S4-01-02-p5 to -p7
(Split306TwoParamG.lean there) with the thresholds lowered from phi on [2, ∞) and s ≥ 3 to
phi on [1, ∞) and s ≥ 2, which the case n even, 2 ≤ s < 3 needs. No file or declaration of those
branches is used or changed. Here
* tail_telescope_mid_tp306: the telescoping of the weights g(p) V(p), PROVED;
* leaf306_abel_weights_mid_tp: Abel summation and Riemann comparison for finite weights, with no
  prime, no g and no sieve, PROVED by a workflow subagent through abel_aux_mid_tp306;
* leaf306_abel_stieltjes_mid_tp: the statement for primes, PROVED from them and display 29 at w = z.
No new definition. AI wrote the Lean code. Binary Goldbach is open.
-/
import LeanLab.Cai2002.Split306TwoParamC

open Finset Real
noncomputable section
namespace LeanLab.Cai2002

open Classical in
/-- Telescoping of the weights g(p) V(p). PROVED by induction on the largest element. -/
theorem tail_telescope_mid_tp306 (g : ℕ → ℝ) (u : ℝ) (S : Finset ℕ) :
    ∑ p ∈ S.filter (fun p : ℕ => u ≤ (p : ℝ)),
        g p * ∏ q ∈ S.filter (fun q : ℕ => q < p), (1 - g q) =
      (∏ q ∈ S.filter (fun q : ℕ => (q : ℝ) < u), (1 - g q)) - ∏ q ∈ S, (1 - g q) := by
  induction S using Finset.induction_on_max with
  | empty => simp
  | insert a S hlt ih =>
    have haS : a ∉ S := fun h => lt_irrefl a (hlt a h)
    have hf : ∀ p ∈ S, (insert a S).filter (fun q : ℕ => q < p) = S.filter (fun q : ℕ => q < p) :=
      fun p hp => by
        ext q; simp only [mem_filter, mem_insert]
        constructor
        · rintro ⟨h | h, hq⟩
          · subst h; exact absurd (hlt p hp) (not_lt.mpr hq.le)
          · exact ⟨h, hq⟩
        · rintro ⟨h, hq⟩; exact ⟨Or.inr h, hq⟩
    have hfa : (insert a S).filter (fun q : ℕ => q < a) = S := by
      ext q; simp only [mem_filter, mem_insert]
      constructor
      · rintro ⟨h | h, hq⟩
        · subst h; exact absurd hq (lt_irrefl _)
        · exact h
      · intro h; exact ⟨Or.inr h, hlt q h⟩
    have hprod : ∏ q ∈ insert a S, (1 - g q) = (1 - g a) * ∏ q ∈ S, (1 - g q) :=
      Finset.prod_insert haS
    by_cases hu : u ≤ (a : ℝ)
    · have e1 : (insert a S).filter (fun p : ℕ => u ≤ (p : ℝ)) =
          insert a (S.filter (fun p : ℕ => u ≤ (p : ℝ))) := by
        rw [Finset.filter_insert, if_pos hu]
      have e2 : (insert a S).filter (fun q : ℕ => (q : ℝ) < u) =
          S.filter (fun q : ℕ => (q : ℝ) < u) := by
        rw [Finset.filter_insert, if_neg (not_lt.mpr hu)]
      have haS' : a ∉ S.filter (fun p : ℕ => u ≤ (p : ℝ)) := fun h => haS (mem_filter.mp h).1
      rw [e1, Finset.sum_insert haS', hfa, e2, hprod]
      have : ∑ p ∈ S.filter (fun p : ℕ => u ≤ (p : ℝ)),
            g p * ∏ q ∈ (insert a S).filter (fun q : ℕ => q < p), (1 - g q) =
          ∑ p ∈ S.filter (fun p : ℕ => u ≤ (p : ℝ)),
            g p * ∏ q ∈ S.filter (fun q : ℕ => q < p), (1 - g q) :=
        Finset.sum_congr rfl (fun p hp => by rw [hf p (mem_filter.mp hp).1])
      rw [this, ih]; ring
    · push Not at hu
      have e1 : (insert a S).filter (fun p : ℕ => u ≤ (p : ℝ)) =
          S.filter (fun p : ℕ => u ≤ (p : ℝ)) := by
        rw [Finset.filter_insert, if_neg (not_le.mpr hu)]
      have e2 : (insert a S).filter (fun q : ℕ => (q : ℝ) < u) =
          insert a (S.filter (fun q : ℕ => (q : ℝ) < u)) := by
        rw [Finset.filter_insert, if_pos hu]
      have hall : S.filter (fun q : ℕ => (q : ℝ) < u) = S := by
        apply Finset.filter_true_of_mem
        intro q hq
        have : (q : ℝ) < a := by exact_mod_cast hlt q hq
        linarith
      have haS' : a ∉ S.filter (fun q : ℕ => (q : ℝ) < u) := fun h => haS (mem_filter.mp h).1
      rw [e1, e2, Finset.prod_insert haS', hprod, hall]
      have : ∑ p ∈ S.filter (fun p : ℕ => u ≤ (p : ℝ)),
            g p * ∏ q ∈ (insert a S).filter (fun q : ℕ => q < p), (1 - g q) =
          ∑ p ∈ S.filter (fun p : ℕ => u ≤ (p : ℝ)),
            g p * ∏ q ∈ S.filter (fun q : ℕ => q < p), (1 - g q) :=
        Finset.sum_congr rfl (fun p hp => by rw [hf p (mem_filter.mp hp).1])
      rw [this]
      rw [hall] at ih
      rw [ih]; ring

/-- Pure Abel step for the leaf below. For a finite set S0 of indices with strictly decreasing
abscissae x p above s, nonnegative weights w whose tails over S0 are at most
c (K x_p / s - 1), and F nonincreasing nonnegative integrable on [s, ∞), every subset S with
all abscissae at most X satisfies
sum over S of w_p (F(x_p) - F X) + c (K X / s - 1) F X ≤ c ((K - 1) F s + K / s ∫_s^X F).
Proved by induction removing the smallest index. -/
theorem abel_aux_mid_tp306 (S0 : Finset ℕ) (x w : ℕ → ℝ) (c K s : ℝ) (F : ℝ → ℝ)
    (hc : 0 ≤ c) (hK1 : 1 < K) (hs : 0 < s)
    (hx : ∀ p ∈ S0, ∀ q ∈ S0, p < q → x q < x p) (hxs : ∀ p ∈ S0, s < x p)
    (hw : ∀ p ∈ S0, 0 ≤ w p)
    (hFa : ∀ a b : ℝ, s ≤ a → a ≤ b → F b ≤ F a) (hF0 : ∀ a : ℝ, s ≤ a → 0 ≤ F a)
    (htail : ∀ p ∈ S0, ∑ r ∈ S0.filter (fun r : ℕ => p ≤ r), w r ≤ c * (K * (x p / s) - 1)) :
    ∀ S : Finset ℕ, S ⊆ S0 → ∀ X : ℝ, s ≤ X → (∀ p ∈ S, x p ≤ X) →
      ∑ p ∈ S, w p * (F (x p) - F X) + c * (K * (X / s) - 1) * F X ≤
        c * ((K - 1) * F s + K / s * ∫ t in s..X, F t) := by
  have IF : ∀ a b : ℝ, s ≤ a → a ≤ b → IntervalIntegrable F MeasureTheory.volume a b := by
    intro a b ha hab
    apply AntitoneOn.intervalIntegrable
    rw [Set.uIcc_of_le hab]
    intro u hu v hv huv
    exact hFa u v (ha.trans hu.1) huv
  have key1 : ∀ a b : ℝ, s ≤ a → a ≤ b → (b - a) * F b ≤ ∫ t in a..b, F t := by
    intro a b ha hab
    have h := intervalIntegral.integral_mono_on hab
      (intervalIntegrable_const (c := F b)) (IF a b ha hab)
      (fun t ht => hFa t b (ha.trans ht.1) ht.2)
    simpa [intervalIntegral.integral_const, smul_eq_mul] using h
  have base : ∀ X : ℝ, s ≤ X →
      (K * (X / s) - 1) * F X ≤ (K - 1) * F s + K / s * ∫ t in s..X, F t := by
    intro X hX
    have e : K * (X / s) - 1 = (K - 1) + K / s * (X - s) := by field_simp; ring
    have h1 : (K - 1) * F X ≤ (K - 1) * F s :=
      mul_le_mul_of_nonneg_left (hFa s X le_rfl hX) (by linarith)
    have h2 : K / s * ((X - s) * F X) ≤ K / s * ∫ t in s..X, F t :=
      mul_le_mul_of_nonneg_left (key1 s X le_rfl hX) (by positivity)
    rw [e]; nlinarith [h1, h2]
  intro S
  induction S using Finset.induction_on_min with
  | empty =>
    intro _ X hX _
    simp only [Finset.sum_empty, zero_add]
    calc c * (K * (X / s) - 1) * F X = c * ((K * (X / s) - 1) * F X) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (base X hX) hc
  | insert q S' hlt ih =>
    intro hsub X hX hxX
    have hqS' : q ∉ S' := fun h => lt_irrefl q (hlt q h)
    have hq : q ∈ S0 := hsub (Finset.mem_insert_self _ _)
    have hS' : S' ⊆ S0 := fun p hp => hsub (Finset.mem_insert_of_mem hp)
    have hxq : s < x q := hxs q hq
    have hxqX : x q ≤ X := hxX q (Finset.mem_insert_self _ _)
    have ih' := ih hS' (x q) hxq.le
      (fun p hp => (hx q hq p (hS' hp) (hlt p hp)).le)
    have hT : w q + ∑ p ∈ S', w p ≤ c * (K * (x q / s) - 1) := by
      rw [← Finset.sum_insert hqS']
      refine le_trans ?_ (htail q hq)
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro r hr
        rcases Finset.mem_insert.mp hr with h | h
        · subst h; exact Finset.mem_filter.mpr ⟨hq, le_rfl⟩
        · exact Finset.mem_filter.mpr ⟨hS' h, (hlt r h).le⟩
      · intro r hr _
        exact hw r (Finset.mem_filter.mp hr).1
    have hFq : F X ≤ F (x q) := hFa (x q) X hxq.le hxqX
    have hdec : ∑ p ∈ S', w p * (F (x p) - F X) =
        ∑ p ∈ S', w p * (F (x p) - F (x q)) + (F (x q) - F X) * ∑ p ∈ S', w p := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl (fun p _ => by ring)
    rw [Finset.sum_insert hqS', hdec]
    have hmain : (w q + ∑ p ∈ S', w p) * (F (x q) - F X) ≤
        c * (K * (x q / s) - 1) * (F (x q) - F X) :=
      mul_le_mul_of_nonneg_right hT (by linarith)
    have hkey : c * (((K * (X / s) - 1) - (K * (x q / s) - 1)) * F X) ≤
        c * (K / s * ∫ t in x q..X, F t) := by
      apply mul_le_mul_of_nonneg_left _ hc
      have e : (K * (X / s) - 1) - (K * (x q / s) - 1) = K / s * (X - x q) := by
        field_simp; ring
      rw [e]
      have := mul_le_mul_of_nonneg_left (key1 (x q) X hxq.le hxqX) (show 0 ≤ K / s by positivity)
      linarith
    have hsplit : ∫ t in s..X, F t = (∫ t in s..x q, F t) + ∫ t in x q..X, F t :=
      (intervalIntegral.integral_add_adjacent_intervals (IF s (x q) le_rfl hxq.le)
        (IF (x q) X hxq.le hxqX)).symm
    rw [hsplit]
    nlinarith [hmain, hkey, ih']

/-- PROVED, burst-20261209 S6-01: Abel summation and Riemann comparison for finite weights, Nathanson Theorem 9.5, BJS
display 34, page 11. S is a finite set of integers p with 2 ≤ p < z, weights w_p ≥ 0 with every
tail sum over p ≥ u at most c (K log z / log u - 1) for 1 < u < z, and phi nonincreasing and
nonnegative on [1, ∞) with integrable shift. With s = log D / log z ≥ 2 the sum of
w_p phi(log (D / p) / log p) is at most c ((K - 1) phi(s - 1) + (K / s) times the integral of
phi(t - 1) over t > s). Each log (D / p) / log p exceeds s - 1 ≥ 1. Float check, 4000 random cases
with s in [2, 3], random weights and nonincreasing phi, tails at the minimal K, 0 violations.
No prime, no g, no sieve occurs. The proof is an induction removing the smallest index. -/
theorem leaf306_abel_weights_mid_tp (S : Finset ℕ) (z : ℝ) (hz : 2 ≤ z)
    (hS : ∀ p ∈ S, 2 ≤ p ∧ (p : ℝ) < z) (w : ℕ → ℝ) (hw : ∀ p ∈ S, 0 ≤ w p) (c K : ℝ)
    (hc : 0 ≤ c) (hK1 : 1 < K)
    (htail : ∀ u : ℝ, 1 < u → u < z →
      ∑ p ∈ S.filter (fun p : ℕ => u ≤ (p : ℝ)), w p ≤ c * (K * (log z / log u) - 1))
    (φ : ℝ → ℝ) (hφa : ∀ x y : ℝ, 1 ≤ x → x ≤ y → φ y ≤ φ x) (hφ0 : ∀ x : ℝ, 1 ≤ x → 0 ≤ φ x)
    (D : ℝ) (hD0 : 0 < D) (hs : 2 ≤ log D / log z)
    (hint : MeasureTheory.IntegrableOn (fun t : ℝ => φ (t - 1)) (Set.Ioi (log D / log z))) :
    ∑ p ∈ S, w p * φ (log (D / (p : ℝ)) / log (p : ℝ)) ≤
      c * ((K - 1) * φ (log D / log z - 1) +
        K / (log D / log z) * ∫ t in Set.Ioi (log D / log z), φ (t - 1)) := by
  set s := log D / log z with hsdef
  have hlz : 0 < log z := Real.log_pos (by linarith)
  have hs0 : 0 < s := by linarith
  have hlD : 0 < log D := by
    have : 2 * log z ≤ log D := by
      have := (le_div_iff₀ hlz).mp hs
      linarith
    linarith
  have hlp : ∀ p ∈ S, 0 < log (p : ℝ) := fun p hp => by
    apply Real.log_pos
    have : (2 : ℝ) ≤ p := by exact_mod_cast (hS p hp).1
    linarith
  set x : ℕ → ℝ := fun p => log D / log (p : ℝ) with hx
  set F : ℝ → ℝ := fun t => φ (t - 1) with hF
  have hxs : ∀ p ∈ S, s < x p := fun p hp => by
    have h1 : log (p : ℝ) < log z :=
      Real.log_lt_log (by have : (2 : ℝ) ≤ p := by exact_mod_cast (hS p hp).1
                          linarith) (hS p hp).2
    exact div_lt_div_of_pos_left hlD (hlp p hp) h1
  have hxd : ∀ p ∈ S, ∀ q ∈ S, p < q → x q < x p := fun p hp q hq hpq => by
    have h1 : log (p : ℝ) < log (q : ℝ) :=
      Real.log_lt_log (by have : (2 : ℝ) ≤ p := by exact_mod_cast (hS p hp).1
                          linarith) (by exact_mod_cast hpq)
    exact div_lt_div_of_pos_left hlD (hlp p hp) h1
  have hterm : ∀ p ∈ S, φ (log (D / (p : ℝ)) / log (p : ℝ)) = F (x p) := fun p hp => by
    have hp0 : (p : ℝ) ≠ 0 := by
      have : (2 : ℝ) ≤ p := by exact_mod_cast (hS p hp).1
      linarith
    have hl := (hlp p hp).ne'
    simp only [hF, hx]
    congr 1
    rw [Real.log_div hD0.ne' hp0]
    field_simp
  have hFa : ∀ a b : ℝ, s ≤ a → a ≤ b → F b ≤ F a := fun a b ha hab =>
    hφa (a - 1) (b - 1) (by linarith) (by linarith)
  have hF0 : ∀ a : ℝ, s ≤ a → 0 ≤ F a := fun a ha => hφ0 (a - 1) (by linarith)
  have htail' : ∀ p ∈ S, ∑ r ∈ S.filter (fun r : ℕ => p ≤ r), w r ≤
      c * (K * (x p / s) - 1) := fun p hp => by
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (hS p hp).1
    have h := htail (p : ℝ) (by linarith) (hS p hp).2
    have hl := (hlp p hp).ne'
    have e : x p / s = log z / log (p : ℝ) := by
      simp only [hx, hsdef]
      field_simp
    rw [e]
    convert h using 3
    exact Nat.cast_le.symm
  have hRnn : 0 ≤ c * ((K - 1) * F s + K / s * ∫ t in Set.Ioi s, F t) := by
    apply mul_nonneg hc
    apply add_nonneg
    · exact mul_nonneg (by linarith) (hF0 s le_rfl)
    · apply mul_nonneg (by positivity)
      apply MeasureTheory.setIntegral_nonneg measurableSet_Ioi
      intro t ht; exact hF0 t (le_of_lt ht)
  rw [Finset.sum_congr rfl (fun p hp => by rw [hterm p hp])]
  rcases S.eq_empty_or_nonempty with hE | hne
  · subst hE; simpa using hRnn
  · set q0 := S.min' hne with hq0
    have hq0S : q0 ∈ S := Finset.min'_mem S hne
    set X := x q0 with hXdef
    have hXs : s ≤ X := (hxs q0 hq0S).le
    have hXall : ∀ p ∈ S, x p ≤ X := fun p hp => by
      rcases (Finset.min'_le S p hp).eq_or_lt with h | h
      · rw [hXdef, ← h]
      · exact (hxd q0 hq0S p hp h).le
    have hA := abel_aux_mid_tp306 S x w c K s F hc hK1 hs0 hxd hxs hw hFa hF0 htail' S
      (Finset.Subset.refl _) X hXs hXall
    -- total weight
    have hTot : ∑ p ∈ S, w p ≤ c * (K * (X / s) - 1) := by
      have h := htail' q0 hq0S
      have : S.filter (fun r : ℕ => q0 ≤ r) = S :=
        Finset.filter_true_of_mem (fun r hr => Finset.min'_le S r hr)
      rwa [this] at h
    have hint' : MeasureTheory.IntegrableOn F (Set.Ioi s) := hint
    have hI : ∫ t in s..X, F t ≤ ∫ t in Set.Ioi s, F t := by
      rw [intervalIntegral.integral_of_le hXs]
      apply MeasureTheory.setIntegral_mono_set hint'
      · exact (MeasureTheory.ae_restrict_iff' measurableSet_Ioi).mpr
          (MeasureTheory.ae_of_all _ (fun t ht => hF0 t (le_of_lt ht)))
      · exact MeasureTheory.ae_of_all _ (fun t ht => ht.1)
    have hFX : 0 ≤ F X := hF0 X hXs
    have hsum : ∑ p ∈ S, w p * F (x p) =
        ∑ p ∈ S, w p * (F (x p) - F X) + F X * ∑ p ∈ S, w p := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl (fun p _ => by ring)
    have hfin : F X * ∑ p ∈ S, w p ≤ c * (K * (X / s) - 1) * F X := by
      nlinarith [mul_le_mul_of_nonneg_left hTot hFX]
    have hK0 : 0 ≤ K / s := by positivity
    have hc2 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hI hK0) hc
    rw [hsum]
    show _ ≤ c * ((K - 1) * F s + K / s * ∫ t in Set.Ioi s, F t)
    nlinarith [hA, hfin, hc2]


open Classical in
/-- Abel summation and the Stieltjes comparison of Nathanson Theorem 9.5, BJS display 34, page 11,
for any nonincreasing nonnegative phi on [1, ∞) and s = log D / log z at least 2. PROVED from
leaf306_abel_weights_mid_tp with S the primes of P below z, w_p = g(p) V(p), c = V(z), and the tail bound from
tail_telescope_mid_tp306 and display 29 at w = z. -/
theorem leaf306_abel_stieltjes_mid_tp (P : Set ℕ) (hP : ∀ p ∈ P, p.Prime) (z : ℝ)
    (hz : 2 ≤ z)
    (g : ArithmeticFunction ℝ) (hgp : ∀ p ∈ P, 0 ≤ g p ∧ g p < 1) (K : ℝ) (hK1 : 1 < K)
    (h29 : ∀ w u : ℝ, 1 < u → u < w → w ≤ z →
      ∏ p ∈ (LeanLab.ChenExplicit.primesBelowIn P w).filter (fun p : ℕ => u ≤ (p : ℝ)),
        (1 - g p)⁻¹ ≤ K * (log w / log u))
    (φ : ℝ → ℝ) (hφa : ∀ x y : ℝ, 1 ≤ x → x ≤ y → φ y ≤ φ x) (hφ0 : ∀ x : ℝ, 1 ≤ x → 0 ≤ φ x)
    (D : ℝ) (hD0 : 0 < D) (hs : 2 ≤ log D / log z)
    (hint : MeasureTheory.IntegrableOn (fun t : ℝ => φ (t - 1)) (Set.Ioi (log D / log z))) :
    ∑ p ∈ LeanLab.ChenExplicit.primesBelowIn P z,
      g p * (∏ q ∈ LeanLab.ChenExplicit.primesBelowIn P (p : ℝ), (1 - g q)) *
        φ (log (D / (p : ℝ)) / log (p : ℝ)) ≤
      (∏ q ∈ LeanLab.ChenExplicit.primesBelowIn P z, (1 - g q)) *
        ((K - 1) * φ (log D / log z - 1) +
          K / (log D / log z) * ∫ t in Set.Ioi (log D / log z), φ (t - 1)) := by
  set S := LeanLab.ChenExplicit.primesBelowIn P z with hSdef
  have hmem : ∀ p, p ∈ S ↔ p < ⌈z⌉₊ ∧ p ∈ P := fun p => by
    simp [hSdef, LeanLab.ChenExplicit.primesBelowIn]
  have hSP : ∀ p ∈ S, p ∈ P := fun p hp => ((hmem p).1 hp).2
  have hSz : ∀ p ∈ S, 2 ≤ p ∧ (p : ℝ) < z := fun p hp => by
    obtain ⟨h1, h2⟩ := (hmem p).1 hp
    exact ⟨(hP p h2).two_le, Nat.lt_ceil.mp h1⟩
  have hV : ∀ p ∈ S, LeanLab.ChenExplicit.primesBelowIn P (p : ℝ) =
      S.filter (fun q : ℕ => q < p) := fun p hp => by
    ext q
    simp only [LeanLab.ChenExplicit.primesBelowIn, Finset.mem_filter, Finset.mem_range,
      Nat.ceil_natCast, hSdef]
    have hp1 : p < ⌈z⌉₊ := ((hmem p).1 hp).1
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨⟨by omega, h2⟩, h1⟩
    · rintro ⟨⟨_, h2⟩, h1⟩; exact ⟨h1, h2⟩
  have hpos : ∀ q ∈ S, 0 < 1 - g q := fun q hq => by linarith [(hgp q (hSP q hq)).2]
  have hB : 0 ≤ ∏ q ∈ S, (1 - g q) := Finset.prod_nonneg (fun q hq => (hpos q hq).le)
  have hw0 : ∀ p ∈ S, 0 ≤ g p * ∏ q ∈ LeanLab.ChenExplicit.primesBelowIn P (p : ℝ), (1 - g q) :=
    fun p hp => by
      apply mul_nonneg (hgp p (hSP p hp)).1
      rw [hV p hp]
      exact Finset.prod_nonneg (fun q hq => (hpos q (mem_filter.mp hq).1).le)
  refine leaf306_abel_weights_mid_tp S z hz hSz
    (fun p => g p * ∏ q ∈ LeanLab.ChenExplicit.primesBelowIn P (p : ℝ), (1 - g q)) hw0
    (∏ q ∈ S, (1 - g q)) K hB hK1 ?_ φ hφa hφ0 D hD0 hs hint
  intro u hu1 huz
  have hsum : ∑ p ∈ S.filter (fun p : ℕ => u ≤ (p : ℝ)),
      g p * ∏ q ∈ LeanLab.ChenExplicit.primesBelowIn P (p : ℝ), (1 - g q) =
      (∏ q ∈ S.filter (fun q : ℕ => (q : ℝ) < u), (1 - g q)) - ∏ q ∈ S, (1 - g q) := by
    rw [← tail_telescope_mid_tp306 g u S]
    exact Finset.sum_congr rfl (fun p hp => by rw [hV p (mem_filter.mp hp).1])
  show ∑ p ∈ S.filter (fun p : ℕ => u ≤ (p : ℝ)),
      g p * ∏ q ∈ LeanLab.ChenExplicit.primesBelowIn P (p : ℝ), (1 - g q) ≤ _
  rw [hsum]
  have hsplit : (∏ q ∈ S.filter (fun q : ℕ => (q : ℝ) < u), (1 - g q)) *
      ∏ q ∈ S.filter (fun q : ℕ => u ≤ (q : ℝ)), (1 - g q) = ∏ q ∈ S, (1 - g q) := by
    have := Finset.prod_filter_mul_prod_filter_not S (fun q : ℕ => (q : ℝ) < u) (fun q => 1 - g q)
    simp only [not_lt] at this
    exact this
  have hQpos : 0 < ∏ q ∈ S.filter (fun q : ℕ => u ≤ (q : ℝ)), (1 - g q) :=
    Finset.prod_pos (fun q hq => hpos q (mem_filter.mp hq).1)
  have hA : (∏ q ∈ S.filter (fun q : ℕ => (q : ℝ) < u), (1 - g q)) =
      (∏ q ∈ S, (1 - g q)) *
        ∏ q ∈ S.filter (fun q : ℕ => u ≤ (q : ℝ)), (1 - g q)⁻¹ := by
    rw [Finset.prod_inv_distrib, ← hsplit]
    field_simp
  have h29' := h29 z u hu1 huz le_rfl
  rw [hA]
  have : (∏ q ∈ S, (1 - g q)) * ∏ q ∈ S.filter (fun q : ℕ => u ≤ (q : ℝ)), (1 - g q)⁻¹ ≤
      (∏ q ∈ S, (1 - g q)) * (K * (log z / log u)) :=
    mul_le_mul_of_nonneg_left h29' hB
  linarith

end LeanLab.Cai2002

#print axioms LeanLab.Cai2002.leaf306_abel_weights_mid_tp
#print axioms LeanLab.Cai2002.tail_telescope_mid_tp306
#print axioms LeanLab.Cai2002.leaf306_abel_stieltjes_mid_tp
