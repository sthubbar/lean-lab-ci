/-
Split of `leaf_case3_lemma33_removal_core` in
`LeanLab.KumchevLiu2007.SPLIT_case3_removal_D`: the Case 3 block with
D < Y^(1/2), the range where the divisor block can meet the square roots
of the window.  The easy parameter, dyadic and support steps are separated
from the finite window comparison that removes the order and product
restrictions.  AI wrote the Lean code.  Goldbach is open.
-/
import LeanLab.KumchevLiu2007.CaseThreeBudget858
import LeanLab.KumchevLiu2007.Eq33RouteD
import LeanLab.KumchevLiu2007.SPLIT_upper_half_case_three_remove

namespace LeanLab.KumchevLiu2007.Eq33RouteD.Case3RemovalD1123

open Real Complex MeasureTheory LeanLab.KumchevLiu2007 Task556a LeanLab.KumchevLiu2007.Eq33RouteD
open scoped BigOperators Topology
attribute [local instance] Classical.propDecidable

/-- LEAF: Choose the threshold X0 so that the logarithm power 2B is at most
X^(epsilon/4) for every X ≥ X0.  This is the little-o balance used to absorb
the squared cutoff into the power margin of X. -/
theorem leaf_case3_cutoff_balance (B : ℝ) (hB : 0 < B) (ε : ℝ) (hε : 0 < ε) :
    ∃ X0 : ℝ, 2 ≤ X0 ∧ ∀ X : ℝ, X0 ≤ X →
      Real.log X ^ (2 * B) ≤ X ^ (ε / 4) := by
  obtain ⟨T, hT⟩ := Filter.eventually_atTop.mp
    ((isLittleO_log_rpow_rpow_atTop (2 * B) (by linarith : 0 < ε / 4)).bound
      (by norm_num : (0 : ℝ) < 1))
  refine ⟨max T 3, by norm_num, ?_⟩
  intro X hX
  have hX3 : 3 ≤ X := (le_max_right _ _).trans hX
  have hX1 : 1 < X := by linarith
  have hXpos : 0 < X := by linarith
  have hL : 0 < Real.log X := Real.log_pos hX1
  have hb := hT X ((le_max_left _ _).trans hX)
  rw [Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_pos (Real.rpow_pos_of_pos hL _),
    abs_of_pos (Real.rpow_pos_of_pos hXpos _), one_mul] at hb
  exact hb

/-- LEAF: From the power margin X^(epsilon/4) dominating the squared cutoff,
the written lower and upper bounds on H, and z ≤ Y^(1/6 + epsilon/2), the
single-product cutoff satisfies log X ^ B * z ≤ H / (sqrt Y * log X ^ B). -/
theorem leaf_case3_cutoff_margin (X H B ε z : ℝ) (hX : 1 < X) (hB : 0 < B)
    (hε : 0 < ε) (hlow : X ^ (7 / 18 + ε) ≤ H) (hhigh : H ≤ X ^ (1 - ε))
    (hbal : Real.log X ^ (2 * B) ≤ X ^ (ε / 4))
    (hz2 : 2 < z) (hz : z ≤ windowY X ε ^ (1 / 6 + ε / 2)) :
    Real.log X ^ B * z ≤ H / (Real.sqrt (windowY X ε) * Real.log X ^ B) := by
  have hXpos : 0 < X := by linarith
  have hL : 0 < Real.log X := Real.log_pos hX
  have hY : 0 < windowY X ε := by
    unfold windowY
    exact Real.rpow_pos_of_pos hXpos _
  have hP0 : 0 < Real.log X ^ B := Real.rpow_pos_of_pos hL B
  have hz0 : 0 < z := by linarith
  have hroot : 0 < Real.sqrt (windowY X ε) := Real.sqrt_pos.mpr hY
  have hP2 : (Real.log X ^ B) * (Real.log X ^ B) ≤ X ^ (ε / 4) := by
    have hsq : (Real.log X ^ B) * (Real.log X ^ B) =
        Real.log X ^ (2 * B) := by
      rw [← Real.rpow_add hL]
      congr 1
      ring
    rw [hsq]
    exact hbal
  have hzY : z * Real.sqrt (windowY X ε) ≤
      windowY X ε ^ (1 / 6 + ε / 2) * Real.sqrt (windowY X ε) := by
    exact mul_le_mul_of_nonneg_right hz (Real.sqrt_nonneg _)
  have hm := lemma34_cutoff_margin hX hε hlow hhigh
  have hm' : windowY X ε ^ (1 / 6 + ε / 2) *
      Real.sqrt (windowY X ε) * X ^ (ε / 4) ≤ H := by
    rw [Real.sqrt_eq_rpow]
    exact hm
  have hprod : (Real.log X ^ B * z) *
      (Real.sqrt (windowY X ε) * Real.log X ^ B) ≤ H := by
    calc
      (Real.log X ^ B * z) * (Real.sqrt (windowY X ε) * Real.log X ^ B)
          = (z * Real.sqrt (windowY X ε)) *
              ((Real.log X ^ B) * (Real.log X ^ B)) := by ring
      _ ≤ (windowY X ε ^ (1 / 6 + ε / 2) * Real.sqrt (windowY X ε)) *
              X ^ (ε / 4) := by
            exact mul_le_mul hzY hP2
              (mul_nonneg hP0.le hP0.le)
              (mul_nonneg (Real.rpow_nonneg hY.le _) (Real.sqrt_nonneg _))
      _ = windowY X ε ^ (1 / 6 + ε / 2) *
            Real.sqrt (windowY X ε) * X ^ (ε / 4) := by ring
      _ ≤ H := hm'
  have hden : 0 < Real.sqrt (windowY X ε) * (Real.log X ^ B) :=
    mul_pos hroot hP0
  rw [le_div_iff₀ hden]
  exact hprod

/-- The sealed dyadic budget fails for unrestricted positive epsilon. At
X equal to exp three and epsilon twelve the square-root window exceeds
512 while J to the eighth is at most nine to the eighth. -/
theorem leaf_case3_dyadic_log_scale_universal_false_t12844 :
    ¬ (∀ (X ε : ℝ), Real.exp 3 ≤ X → 0 < ε →
      ∃ J : ℕ, ⌊Real.sqrt (windowY X ε)⌋₊ + 1 < 2 ^ J ∧
        (J : ℝ) ^ 8 ≤ Real.log X ^ (16 : ℝ)) := by
  intro h
  rcases h (Real.exp 3) 12 le_rfl (by norm_num) with ⟨J, hJ, hJ8⟩
  exact case3_dyadic_log_scale_counterexample ⟨J, hJ, hJ8⟩

/-- LEAF: Dyadic count for the square window.  For X ≥ exp 3 and epsilon > 0
there is a natural J with floor(sqrt(windowY X epsilon)) + 1 < 2 ^ J and
(J : R) ^ 8 ≤ (log X) ^ 16, absorbing the eighth power of the dyadic loss
into the sixteenth power of the logarithm. -/
theorem leaf_case3_dyadic_log_scale (X ε : ℝ) (hX : Real.exp 3 ≤ X) (hε : 0 < ε) :
    ∃ J : ℕ, ⌊Real.sqrt (windowY X ε)⌋₊ + 1 < 2 ^ J ∧
      (J : ℝ) ^ 8 ≤ Real.log X ^ (16 : ℝ) := by
  sorry

/-- LEAF: Finite window comparison.  On an arbitrary finite set S contained in
{1,...,N} with N + 1 < 2^J and any coefficient sequence c, there are a, b
with |a e| ≤ 1, a supported on P ≤ e < V, and |b v| ≤ tau(v), such that the
window mean square of the restricted double Mobius block is at most
J^8 times the window mean square of the unrestricted bilinear sum
sum_{e | n} a e * b (n / e). -/
theorem leaf_case3_finite_window_core (S : Finset ℕ)
    (N J : ℕ) (hS : ∀ n ∈ S, n ≤ N) (hJ : N + 1 < 2 ^ J)
    (l u H : ℝ) (hl : 0 ≤ l) (hlu : l ≤ u) (c : ℕ → ℂ)
    (P z D V : ℝ) (hP : 1 < P) (hz : 0 < z) (hPV : P * z ≤ V) :
    let E (w : ℕ → ℂ) := ∫ t in l..u,
      ‖∑ n ∈ S.filter (fun n : ℕ => t < (n : ℝ) ^ 2 ∧ (n : ℝ) ^ 2 ≤ t + H),
        w n * c n‖ ^ 2
    ∃ a b : ℕ → ℂ, (∀ e, ‖a e‖ ≤ 1) ∧
      (∀ e : ℕ, ¬(P ≤ (e : ℝ) ∧ (e : ℝ) < V) → a e = 0) ∧
      (∀ v : ℕ, ‖b v‖ ≤ (v.divisors.card : ℝ)) ∧
      E (fun n => ∑ e ∈ n.divisors, ∑ f ∈ (n / e).divisors,
        if (Squarefree e ∧ Squarefree f ∧
            (∀ p : ℕ, p.Prime → p ∣ e * f → (p : ℝ) < z) ∧
            (∀ p q : ℕ, p.Prime → q.Prime → p ∣ e → q ∣ f → q < p) ∧
            D ≤ ((e * f : ℕ) : ℝ) ∧ ((e * f : ℕ) : ℝ) < 2 * D ∧
            (e : ℝ) < V ∧ ∃ q : ℕ, q.Prime ∧ q ∣ f ∧ V ≤ (e : ℝ) * q)
        then ((ArithmeticFunction.moebius e : ℤ) : ℂ) *
          ((ArithmeticFunction.moebius f : ℤ) : ℂ)
        else 0) ≤ (J : ℝ) ^ 8 * E (fun n => ∑ e ∈ n.divisors, a e * b (n / e)) := by
  intro E
  let W (t : ℝ) (n : ℕ) := t < (n : ℝ) ^ 2 ∧ (n : ℝ) ^ 2 ≤ t + H
  let μ : Measure ℝ := volume.restrict (Set.Ioc l u)
  let G (n : ℕ) (t : ℝ) := if (n ∈ S ∧ 0 < n) ∧ W t n then c n else 0
  have hG (n : ℕ) : MemLp (G n) 2 μ := by
    by_cases hn : n ∈ S ∧ 0 < n
    · have hM : MeasurableSet {t : ℝ | W t n} :=
        (measurableSet_lt measurable_id measurable_const).inter
          (measurableSet_le measurable_const (measurable_id.add_const H))
      convert (memLp_const (μ := μ) (p := (2 : ENNReal)) (c n)).indicator hM.nullMeasurableSet using 1
      ext t
      simp [G, hn, Set.indicator_apply]
    · simp [G, hn]
  have hGzero (n : ℕ) (hn : n ∉ Finset.Icc 1 N) (t : ℝ) : G n t = 0 := by
    have hn' : ¬(n ∈ S ∧ 0 < n) := fun h => hn (Finset.mem_Icc.mpr ⟨h.2, hS n h.1⟩)
    simp [G, hn']
  obtain ⟨a, b, ha, hsupp, hb, hbound⟩ :=
    LeanLab.KumchevLiu2007.BlockSplit628.upper_half_case_three_remove μ N J hJ P z D V hP hz hPV G hG hGzero
  refine ⟨a, b, ha, hsupp, hb, ?_⟩
  have hMeasure (w : ℕ → ℂ) :
      (∫ t, ‖∑ n ∈ Finset.Icc 1 N, w n * G n t‖ ^ 2 ∂μ) = E w := by
    dsimp only [E, μ]
    rw [intervalIntegral.integral_of_le hlu]
    refine setIntegral_congr_fun measurableSet_Ioc fun t ht => ?_
    have hSet : (Finset.Icc 1 N).filter (fun n => (n ∈ S ∧ 0 < n) ∧ W t n) =
        S.filter (W t) := by
      ext n
      simp only [Finset.mem_filter]
      constructor
      · exact fun h => ⟨h.2.1.1, h.2.2⟩
      · rintro ⟨hn, hw⟩
        have hn0 : 0 < n := by
          by_contra! h
          have hnz : n = 0 := by omega
          have ht' := hw.1
          simp [hnz] at ht'
          linarith [ht.1]
        exact ⟨Finset.mem_Icc.mpr ⟨hn0, hS n hn⟩, ⟨hn, hn0⟩, hw⟩
    rw [← hSet, Finset.sum_filter]
    exact congrArg (fun z : ℂ => ‖z‖ ^ 2) (Finset.sum_congr rfl
      fun n _ => by simp [G, W, mul_ite])
  rwa [hMeasure, hMeasure] at hbound

/-- LEAF: Support identity.  If a vanishes outside P ≤ e < V and
V = H / (sqrt Y * P), then the unrestricted divisor sum of a e * b (n / e)
equals its restriction to divisors d with P ≤ d and d * sqrt Y * P ≤ H.
The empty divisor set at n = 0 gives zero on both sides. -/
theorem leaf_case3_support_filter_identity (n : ℕ) (a b : ℕ → ℂ) (P H Y V : ℝ)
    (hP : 1 < P) (hY : 0 < Y) (hV : V = H / (Real.sqrt Y * P))
    (ha : ∀ e : ℕ, ¬(P ≤ (e : ℝ) ∧ (e : ℝ) < V) → a e = 0) :
    (∑ e ∈ n.divisors, a e * b (n / e)) =
    ∑ d ∈ n.divisors.filter (fun d : ℕ => P ≤ (d : ℝ) ∧
      (d : ℝ) * Real.sqrt Y * P ≤ H), a d * b (n / d) := by
  have hP0 : 0 < P := by linarith
  have hroot : 0 < Real.sqrt Y := Real.sqrt_pos.mpr hY
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun d _ => ?_
  by_cases h1 : P ≤ (d : ℝ)
  · by_cases h2 : (d : ℝ) < V
    · have hle : (d : ℝ) * Real.sqrt Y * P ≤ H := by
        have hden : 0 < Real.sqrt Y * P := mul_pos hroot hP0
        have hlt : (d : ℝ) < H / (Real.sqrt Y * P) := by
          simpa only [hV] using h2
        rw [lt_div_iff₀ hden] at hlt
        have heq : (d : ℝ) * Real.sqrt Y * P =
            (d : ℝ) * (Real.sqrt Y * P) := by ring
        linarith
      simp [h1, hle]
    · have hzero : a d = 0 := ha d (fun hh => h2 hh.2)
      simp [h1, hzero]
  · have hzero : a d = 0 := ha d (fun hh => h1 hh.1)
    simp [h1, hzero]

/-- LEAF: Coefficient bounds at exponent 16.  A unit-bounded sequence
supported on P ≤ e < V is bounded by tau(d)^16, and a sequence bounded by
tau(k) is also bounded by tau(k)^16; at zero both sides force the term to
vanish. -/
theorem leaf_case3_coefficient_bounds (a b : ℕ → ℂ) (P V : ℝ) (hP : 1 < P)
    (ha1 : ∀ e : ℕ, ‖a e‖ ≤ 1)
    (ha0 : ∀ e : ℕ, ¬(P ≤ (e : ℝ) ∧ (e : ℝ) < V) → a e = 0)
    (hb : ∀ k : ℕ, ‖b k‖ ≤ (k.divisors.card : ℝ)) :
    (∀ d : ℕ, ‖a d‖ ≤ (d.divisors.card : ℝ) ^ 16) ∧
      (∀ k : ℕ, ‖b k‖ ≤ (k.divisors.card : ℝ) ^ 16) := by
  constructor
  · intro d
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · have hzero : a 0 = 0 := ha0 0 (by
        intro h
        have h' : P ≤ (0 : ℝ) := by simpa using h.1
        linarith)
      simp [hzero]
    · have hcard : (1 : ℝ) ≤ ((d.divisors.card : ℕ) : ℝ) := by
        exact_mod_cast (Finset.card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr hd.ne'⟩)
      have hpow : (1 : ℝ) ≤ ((d.divisors.card : ℕ) : ℝ) ^ 16 := one_le_pow₀ hcard
      exact (ha1 d).trans hpow
  · intro k
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · have hb0 := hb 0
      have hcard0 : (((0 : ℕ).divisors.card : ℕ) : ℝ) = 0 := by simp
      rw [hcard0] at hb0
      have hnorm : ‖b 0‖ = 0 := le_antisymm hb0 (norm_nonneg _)
      rw [hnorm]
      simp
    · have hcard : (1 : ℝ) ≤ ((k.divisors.card : ℕ) : ℝ) := by
        exact_mod_cast (Finset.card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr hk.ne'⟩)
      have hpow : ((k.divisors.card : ℕ) : ℝ) ≤
          ((k.divisors.card : ℕ) : ℝ) ^ 16 := by
        calc
          ((k.divisors.card : ℕ) : ℝ) = ((k.divisors.card : ℕ) : ℝ) ^ (1 : ℕ) :=
            (pow_one _).symm
          _ ≤ ((k.divisors.card : ℕ) : ℝ) ^ 16 :=
            pow_le_pow_right₀ hcard (by norm_num)
      exact (hb k).trans hpow

/-- Assembly of the split leaves at the exact target statement. -/
theorem leaf_case3_lemma33_removal_core_split :
    ∃ c0 : ℕ, ∀ B : ℝ, 0 < B → ∀ ε : ℝ, 0 < ε →
      ∃ X0 : ℝ, 2 ≤ X0 ∧ ∀ X H : ℝ,
        X0 ≤ X → X ^ (7 / 18 + ε) ≤ H → H ≤ X ^ (1 - ε) → ∀ α : ℝ,
        ∀ z : ℝ, 2 < z → z ≤ windowY X ε ^ (1 / 6 + ε / 2) →
        ∀ D : ℝ, 1 ≤ D → H ≤ D * Real.sqrt (windowY X ε) * Real.log X ^ B →
        H < windowY X ε * Real.log X ^ B →
        D < Real.sqrt (windowY X ε) →
        ∃ w v : ℕ → ℂ, (∀ d : ℕ, ‖w d‖ ≤ (d.divisors.card : ℝ) ^ c0) ∧
          (∀ k : ℕ, ‖v k‖ ≤ (k.divisors.card : ℝ) ^ c0) ∧
        (∫ t in (windowY X ε / 2)..windowY X ε,
          ‖∑ m ∈ (squareWindow (windowY X ε)).filter
              (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + H),
            (∑ e ∈ m.divisors, ∑ f ∈ (m / e).divisors,
              if (Squarefree e ∧ Squarefree f ∧
                  (∀ p : ℕ, p.Prime → p ∣ e * f → (p : ℝ) < z) ∧
                  (∀ p q : ℕ, p.Prime → q.Prime → p ∣ e → q ∣ f → q < p) ∧
                  D ≤ ((e * f : ℕ) : ℝ) ∧ ((e * f : ℕ) : ℝ) < 2 * D ∧
                  (e : ℝ) < H / (Real.sqrt (windowY X ε) * Real.log X ^ B) ∧
                  ∃ q : ℕ, q.Prime ∧ q ∣ f ∧
                    H / (Real.sqrt (windowY X ε) * Real.log X ^ B) ≤ (e : ℝ) * q)
              then ((ArithmeticFunction.moebius e : ℤ) : ℂ) *
                ((ArithmeticFunction.moebius f : ℤ) : ℂ)
              else 0) *
              fourier ((m ^ 2 : ℕ) : ℤ) (α : AddCircle (1 : ℝ))‖ ^ 2) ≤
            Real.log X ^ (c0 : ℝ) *
        (∫ t in (windowY X ε / 2)..windowY X ε,
          ‖∑ m ∈ (squareWindow (windowY X ε)).filter
              (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + H),
            (∑ d ∈ m.divisors.filter (fun d : ℕ => Real.log X ^ B ≤ (d : ℝ) ∧
                (d : ℝ) * Real.sqrt (windowY X ε) * Real.log X ^ B ≤ H),
              w d * v (m / d)) *
              fourier ((m ^ 2 : ℕ) : ℤ) (α : AddCircle (1 : ℝ))‖ ^ 2) +
            Real.log X ^ (c0 : ℝ) := by
  refine ⟨16, ?_⟩
  intro B hB ε hε
  obtain ⟨X1, hX1, hbal⟩ := leaf_case3_cutoff_balance B hB ε hε
  let X0 : ℝ := max X1 (max 3 (Real.exp 3))
  have hX0 : 2 ≤ X0 := hX1.trans (le_max_left _ _)
  refine ⟨X0, hX0, ?_⟩
  intro X H hX hlow hhigh α z hz2 hz D hD1 hD3 hsmall hDbig
  have hXX1 : X1 ≤ X := (le_max_left _ _).trans hX
  have hXexp : Real.exp 3 ≤ X :=
    (le_max_right 3 (Real.exp 3)).trans (((le_max_right X1 (max 3 (Real.exp 3)))).trans hX)
  have hX3 : 3 ≤ X := by
    have h := hXexp
    have he3 : (3 : ℝ) ≤ Real.exp 3 := by
      have h1 := Real.add_one_le_exp (3 : ℝ)
      linarith [Real.exp_pos (3 : ℝ)]
    linarith
  have hXpos : 0 < X := by linarith
  have hX1gt : 1 < X := by linarith
  have hL3 : 3 ≤ Real.log X := by
    rw [Real.le_log_iff_exp_le hXpos]
    exact hXexp
  have hL : 0 < Real.log X := by linarith
  have hbalX : Real.log X ^ (2 * B) ≤ X ^ (ε / 4) := hbal X hXX1
  have hmargin :=
    leaf_case3_cutoff_margin X H B ε z hX1gt hB hε hlow hhigh hbalX hz2 hz
  let Y : ℝ := windowY X ε
  let P : ℝ := Real.log X ^ B
  let V : ℝ := H / (Real.sqrt Y * P)
  have hY : 0 < Y := by
    dsimp only [Y]
    unfold windowY
    exact Real.rpow_pos_of_pos hXpos _
  have hP : 1 < P := by
    dsimp only [P]
    exact Real.one_lt_rpow (by linarith) hB
  have hPV : P * z ≤ V := by
    dsimp only [P, V]
    simpa [Y] using hmargin
  have hεhi : ε ≤ 5 / 6 := (written_range_epsilon_le hX1gt hlow hhigh).trans (by norm_num)
  obtain ⟨J, hJ, hJ8⟩ := case3_dyadic_log_scale_of_epsilon_le X ε hXexp hεhi
  let N : ℕ := ⌊Real.sqrt Y⌋₊
  have hS : ∀ n ∈ squareWindow Y, n ≤ N := by
    intro n hn
    exact Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hn).1)
  have hJ' : N + 1 < 2 ^ J := by
    dsimp only [N, Y]
    exact hJ
  let χ : ℕ → ℂ := fun n => fourier ((n ^ 2 : ℕ) : ℤ) (α : AddCircle (1 : ℝ))
  have hYlo : 0 ≤ Y / 2 := by positivity
  have hEnds : Y / 2 ≤ Y := by
    have := hY
    linarith
  obtain ⟨a, b, ha1, hasupp, hb, hcore⟩ :=
    leaf_case3_finite_window_core (squareWindow Y) N J hS hJ' (Y / 2) Y H hYlo hEnds
      χ P z D V hP (by linarith) hPV
  have hfilter : ∀ n : ℕ,
      (∑ e ∈ n.divisors, a e * b (n / e)) =
      ∑ d ∈ n.divisors.filter (fun d : ℕ => P ≤ (d : ℝ) ∧
        (d : ℝ) * Real.sqrt Y * P ≤ H), a d * b (n / d) := by
    intro n
    exact leaf_case3_support_filter_identity n a b P H Y V hP hY rfl hasupp
  have hEeq : (fun n => ∑ e ∈ n.divisors, a e * b (n / e)) =
      (fun n => ∑ d ∈ n.divisors.filter (fun d : ℕ => P ≤ (d : ℝ) ∧
        (d : ℝ) * Real.sqrt Y * P ≤ H), a d * b (n / d)) := by
    funext n
    exact hfilter n
  have hbound := leaf_case3_coefficient_bounds a b P V hP ha1 hasupp hb
  refine ⟨a, b, hbound.1, hbound.2, ?_⟩
  rw [hEeq] at hcore
  have hE_nonneg : 0 ≤ ∫ t in (Y / 2)..Y,
      ‖∑ m ∈ (squareWindow Y).filter
          (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + H),
        (∑ d ∈ m.divisors.filter (fun d : ℕ => P ≤ (d : ℝ) ∧
          (d : ℝ) * Real.sqrt Y * P ≤ H), a d * b (m / d)) * χ m‖ ^ 2 :=
    intervalIntegral.integral_nonneg hEnds (fun _ _ => sq_nonneg _)
  have hstep : (J : ℝ) ^ 8 *
      (∫ t in (Y / 2)..Y,
        ‖∑ m ∈ (squareWindow Y).filter
            (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + H),
          (∑ d ∈ m.divisors.filter (fun d : ℕ => P ≤ (d : ℝ) ∧
            (d : ℝ) * Real.sqrt Y * P ≤ H), a d * b (m / d)) * χ m‖ ^ 2) ≤
      Real.log X ^ (16 : ℝ) *
      (∫ t in (Y / 2)..Y,
        ‖∑ m ∈ (squareWindow Y).filter
            (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + H),
          (∑ d ∈ m.divisors.filter (fun d : ℕ => P ≤ (d : ℝ) ∧
            (d : ℝ) * Real.sqrt Y * P ≤ H), a d * b (m / d)) * χ m‖ ^ 2) :=
    mul_le_mul_of_nonneg_right hJ8 hE_nonneg
  have hL16 : 0 ≤ Real.log X ^ (16 : ℝ) := Real.rpow_nonneg hL.le _
  refine hcore.trans (hstep.trans ?_)
  exact le_add_of_nonneg_right hL16

end LeanLab.KumchevLiu2007.Eq33RouteD.Case3RemovalD1123

#print axioms LeanLab.KumchevLiu2007.Eq33RouteD.Case3RemovalD1123.leaf_case3_lemma33_removal_core_split
