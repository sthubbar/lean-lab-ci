import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

open Finset Real

namespace LeanLab.Cai2002

/-- Cai 2002 page 598, condition A2 on the logarithmic scale.
An additive window bound controls each individual density. -/
private theorem cai_a2_point_density_909 {ι : Type*} (S : Finset ι)
    (t g : ι → ℝ) (K : ℝ) (hg : ∀ p ∈ S, 0 ≤ g p)
    (hA : ∀ a b : ℝ, 1 ≤ a → a < b →
      ∑ p ∈ S.filter (fun p => a ≤ t p ∧ t p < b), g p ≤ log (b / a) + K / a)
    {p : ι} (hp : p ∈ S) (ht : 1 ≤ t p) :
    g p ≤ (1 + K) / t p := by
  have ht0 : 0 < t p := by linarith
  have hb : t p < t p + 1 := by linarith
  have hmem : p ∈ S.filter (fun q => t p ≤ t q ∧ t q < t p + 1) :=
    mem_filter.mpr ⟨hp, le_rfl, hb⟩
  refine (single_le_sum (fun q hq => hg q (mem_filter.mp hq).1) hmem).trans
    ((hA (t p) (t p + 1) ht hb).trans ?_)
  have hlog := log_le_sub_one_of_pos (div_pos (by linarith) ht0 : 0 < (t p + 1) / t p)
  simp only [add_div, div_self ht0.ne'] at hlog ⊢
  linarith

/-- Cai 2002 page 598, condition A2 on the logarithmic scale.
The sum of squares is bounded by a constant divided by the lower cutoff. -/
private theorem cai_a2_square_budget_909 {ι : Type*} (S : Finset ι)
    (t g : ι → ℝ) (K : ℝ) (hK : 0 ≤ K) (hg : ∀ p ∈ S, 0 ≤ g p)
    (hA : ∀ a b : ℝ, 1 ≤ a → a < b →
      ∑ p ∈ S.filter (fun p => a ≤ t p ∧ t p < b), g p ≤ log (b / a) + K / a)
    (a b : ℝ) (ha : 1 ≤ a) :
    ∑ p ∈ S.filter (fun p => a ≤ t p ∧ t p < b), g p ^ 2 ≤ 2 * (1 + K) ^ 2 / a := by
  classical
  let C := (1 + K) ^ 2
  let u (n : ℕ) := a * (2 : ℝ) ^ n
  have ha0 : 0 < a := by linarith
  have hu1 (n : ℕ) : 1 ≤ u n := by
    exact one_le_mul_of_one_le_of_one_le ha (one_le_pow₀ (by norm_num))
  have hu0 (n : ℕ) : 0 < u n := zero_lt_one.trans_le (hu1 n)
  have hus (n : ℕ) : u (n + 1) = u n * 2 := by simp only [u, pow_succ, mul_assoc]
  have hult (n : ℕ) : u n < u (n + 1) := by rw [hus]; linarith [hu0 n]
  let part (x y : ℝ) := S.filter (fun p => x ≤ t p ∧ t p < y)
  have hblock (n : ℕ) :
      ∑ p ∈ part (u n) (u (n + 1)), g p ^ 2 ≤ C / u n := by
    have hsum := hA (u n) (u (n + 1)) (hu1 n) (hult n)
    rw [hus, mul_div_cancel_left₀ _ (hu0 n).ne'] at hsum
    have hbudget : (∑ p ∈ part (u n) (u (n + 1)), g p) ≤ 1 + K := by
      have hlog : log 2 ≤ 1 := by
        linarith [log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
      have hdiv : K / u n ≤ K := div_le_self hK (hu1 n)
      exact (by simpa only [part, hus] using hsum :
        (∑ p ∈ part (u n) (u (n + 1)), g p) ≤ log 2 + K / u n).trans (add_le_add hlog hdiv)
    calc
      _ ≤ ∑ p ∈ part (u n) (u (n + 1)), ((1 + K) / u n) * g p := by
        apply sum_le_sum
        intro p hp
        have hp' := mem_filter.mp hp
        have htp := (hu1 n).trans hp'.2.1
        rw [pow_two]
        refine mul_le_mul_of_nonneg_right ?_ (hg p hp'.1)
        exact (cai_a2_point_density_909 S t g K hg hA hp'.1 htp).trans
          (div_le_div_of_nonneg_left (by linarith) (hu0 n) hp'.2.1)
      _ = ((1 + K) / u n) * ∑ p ∈ part (u n) (u (n + 1)), g p := by rw [mul_sum]
      _ ≤ ((1 + K) / u n) * (1 + K) := mul_le_mul_of_nonneg_left hbudget (by positivity)
      _ = C / u n := by dsimp [C]; ring
  have hpartition (n : ℕ) :
      ∑ p ∈ part a (u (n + 1)), g p ^ 2 =
        (∑ p ∈ part a (u n), g p ^ 2) + ∑ p ∈ part (u n) (u (n + 1)), g p ^ 2 := by
    have hau : a ≤ u n := by
      simpa only [u, mul_one] using
        mul_le_mul_of_nonneg_left (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2) (n := n)) ha0.le
    have hdis : Disjoint (part a (u n)) (part (u n) (u (n + 1))) := by
      refine disjoint_left.mpr ?_
      intro p hp hq
      exact (mem_filter.mp hp).2.2.not_ge (mem_filter.mp hq).2.1
    have hunion : part a (u (n + 1)) = part a (u n) ∪ part (u n) (u (n + 1)) := by
      ext p
      simp only [part, mem_union, mem_filter]
      constructor
      · rintro ⟨hp, hlow, hupp⟩
        rcases lt_or_ge (t p) (u n) with ht | ht
        · exact Or.inl ⟨hp, hlow, ht⟩
        · exact Or.inr ⟨hp, ht, hupp⟩
      · rintro (⟨hp, ht, ht'⟩ | ⟨hp, ht, ht'⟩)
        · exact ⟨hp, ht, ht'.trans (hult n)⟩
        · exact ⟨hp, hau.trans ht, ht'⟩
    rw [hunion, sum_union hdis]
  have hinit (n : ℕ) :
      ∑ p ∈ part a (u n), g p ^ 2 ≤ C / a * (2 - 2 / (2 : ℝ) ^ n) := by
    induction n with
    | zero =>
      have he : part a (u 0) = ∅ :=
        filter_eq_empty_iff.mpr (fun _ _ hp => hp.2.not_ge (by simpa [u] using hp.1))
      simp [he]
    | succ n ih =>
      rw [hpartition]
      refine (add_le_add ih (hblock n)).trans_eq ?_
      dsimp only [u]
      rw [pow_succ]
      field_simp
      ring
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (b / a) (show (1 : ℝ) < 2 by norm_num)
  have hbu : b ≤ u n := by
    simpa only [u, mul_comm a] using (div_le_iff₀ ha0).mp hn.le
  have hs : part a b ⊆ part a (u n) := by
    intro p hp
    exact mem_filter.mpr ⟨(mem_filter.mp hp).1, (mem_filter.mp hp).2.1,
      (mem_filter.mp hp).2.2.trans_le hbu⟩
  calc
    _ ≤ ∑ p ∈ part a (u n), g p ^ 2 :=
      sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => sq_nonneg _)
    _ ≤ C / a * (2 - 2 / (2 : ℝ) ^ n) := hinit n
    _ ≤ C / a * 2 := mul_le_mul_of_nonneg_left (sub_le_self _ (by positivity)) (by positivity)
    _ = _ := by dsimp [C]; ring

/-- Cai 2002 page 598, condition A2, and Friedlander and Iwaniec page 205,
condition 11.129. For sufficiently large lower cutoffs on the logarithmic
scale, the additive bound implies the reciprocal product bound. -/
theorem cai_a2_product_large_log_window_909 {ι : Type*} (S : Finset ι)
    (t g : ι → ℝ) (K : ℝ) (hK : 0 ≤ K) (hg : ∀ p ∈ S, 0 ≤ g p)
    (hA : ∀ a b : ℝ, 1 ≤ a → a < b →
      ∑ p ∈ S.filter (fun p => a ≤ t p ∧ t p < b), g p ≤ log (b / a) + K / a)
    (a b : ℝ) (ha : 1 ≤ a) (hab : a < b)
    (haPoint : 2 * (1 + K) ≤ a) (haExp : K + 4 * (1 + K) ^ 2 ≤ a) :
    ∏ p ∈ S.filter (fun p => a ≤ t p ∧ t p < b), (1 - g p)⁻¹ ≤
      b / a * (1 + 2 * (K + 4 * (1 + K) ^ 2) / a) := by
  classical
  let W := S.filter (fun p => a ≤ t p ∧ t p < b)
  let M := K + 4 * (1 + K) ^ 2
  have ha0 : 0 < a := by linarith
  have hr : 0 < b / a := div_pos (ha0.trans hab) ha0
  have hM : 0 ≤ M := by positivity
  have hhalf (p : ι) (hp : p ∈ W) : g p ≤ 1 / 2 := by
    have hp' := mem_filter.mp hp
    have htp := ha.trans hp'.2.1
    refine (cai_a2_point_density_909 S t g K hg hA hp'.1 htp).trans ?_
    apply (div_le_iff₀ (zero_lt_one.trans_le htp)).2
    linarith [hp'.2.1]
  have hpos (p : ι) (hp : p ∈ W) : 0 < 1 - g p := by linarith [hhalf p hp]
  have hlogTerm (p : ι) (hp : p ∈ W) : log (1 - g p)⁻¹ ≤ g p + 2 * g p ^ 2 := by
    refine (log_le_sub_one_of_pos (inv_pos.mpr (hpos p hp))).trans ?_
    rw [inv_eq_one_div]
    have hEq : 1 / (1 - g p) - 1 = g p + g p ^ 2 / (1 - g p) := by
      field_simp [(hpos p hp).ne']
      ring
    rw [hEq]
    have hquad : g p ^ 2 / (1 - g p) ≤ 2 * g p ^ 2 := by
      apply (div_le_iff₀ (hpos p hp)).2
      nlinarith [mul_nonneg (sq_nonneg (g p)) (sub_nonneg.mpr (hhalf p hp))]
    linarith
  have hlogProd : log (∏ p ∈ W, (1 - g p)⁻¹) ≤ log (b / a) + M / a := by
    rw [log_prod (fun p hp => inv_ne_zero (hpos p hp).ne')]
    calc
      _ ≤ ∑ p ∈ W, (g p + 2 * g p ^ 2) := sum_le_sum hlogTerm
      _ = (∑ p ∈ W, g p) + 2 * ∑ p ∈ W, g p ^ 2 := by rw [sum_add_distrib, mul_sum]
      _ ≤ (log (b / a) + K / a) + 2 * (2 * (1 + K) ^ 2 / a) :=
        add_le_add (hA a b ha hab)
          (mul_le_mul_of_nonneg_left (cai_a2_square_budget_909 S t g K hK hg hA a b ha) (by norm_num))
      _ = _ := by dsimp [M]; ring
  have harg : 0 ≤ M / a := div_nonneg hM ha0.le
  have harg1 : M / a ≤ 1 := (div_le_iff₀ ha0).2 (by simpa [M] using haExp)
  have habs : |M / a| ≤ 1 := by rwa [abs_of_nonneg harg]
  have he := Real.abs_exp_sub_one_le habs
  rw [abs_of_nonneg harg] at he
  have hExp : exp (M / a) ≤ 1 + 2 * (M / a) :=
    by linarith [le_abs_self (exp (M / a) - 1)]
  have hprod0 : 0 < ∏ p ∈ W, (1 - g p)⁻¹ :=
    prod_pos (fun p hp => inv_pos.mpr (hpos p hp))
  have hprod := exp_le_exp.mpr hlogProd
  rw [exp_log hprod0, exp_add, exp_log hr] at hprod
  change ∏ p ∈ W, (1 - g p)⁻¹ ≤ b / a * (1 + 2 * M / a)
  rw [mul_div_assoc]
  exact hprod.trans (mul_le_mul_of_nonneg_left hExp hr.le)

/-- Cai 2002 page 598, Lemma 1, condition A2. For large lower
cutoffs, its additive density bound gives the product form of condition
11.129 on page 205 of Friedlander and Iwaniec. -/
theorem cai_a2_product_large_cutoffs_909 (P : Finset ℕ) (g : ℕ → ℝ) (K : ℝ)
    (hK : 0 ≤ K) (hP : ∀ p ∈ P, 2 ≤ p) (hg : ∀ p ∈ P, 0 ≤ g p)
    (hA : ∀ w z : ℝ, 2 ≤ w → w < z →
      ∑ p ∈ P.filter (fun p : ℕ => w ≤ (p : ℝ) ∧ (p : ℝ) < z), g p ≤
        log (log z / log w) + K / log w)
    (w z : ℝ) (hw : 2 ≤ w) (hwz : w < z) (hwLog : 1 ≤ log w)
    (hwPoint : 2 * (1 + K) ≤ log w) (hwExp : K + 4 * (1 + K) ^ 2 ≤ log w) :
    ∏ p ∈ P.filter (fun p : ℕ => w ≤ (p : ℝ) ∧ (p : ℝ) < z), (1 - g p)⁻¹ ≤
      log z / log w * (1 + 2 * (K + 4 * (1 + K) ^ 2) / log w) := by
  let t (p : ℕ) := log (p : ℝ)
  have hfilters {w' z' : ℝ} (hw' : 0 < w') (hz' : 0 < z') :
      P.filter (fun p => log w' ≤ t p ∧ t p < log z') =
        P.filter (fun p : ℕ => w' ≤ (p : ℝ) ∧ (p : ℝ) < z') := by
    apply filter_congr
    intro p hp
    have hpos : (0 : ℝ) < p := by exact_mod_cast (show 0 < p by have := hP p hp; omega)
    exact and_congr (log_le_log_iff hw' hpos) (log_lt_log_iff hpos hz')
  have hA' (a b : ℝ) (ha : 1 ≤ a) (hab : a < b) :
      ∑ p ∈ P.filter (fun p => a ≤ t p ∧ t p < b), g p ≤ log (b / a) + K / a := by
    have he1 : (2 : ℝ) ≤ exp a := by
      have he := exp_le_exp.mpr ha
      linarith [exp_one_gt_d9]
    have h := hA (exp a) (exp b) he1 (exp_lt_exp.mpr hab)
    rw [← hfilters (exp_pos a) (exp_pos b), log_exp, log_exp] at h
    exact h
  have hw' : 0 < w := by linarith
  have hz' := hw'.trans hwz
  have hlog := log_lt_log hw' hwz
  rw [← hfilters hw' hz']
  exact cai_a2_product_large_log_window_909 P t g K hK hg hA' (log w) (log z)
    hwLog hlog hwPoint hwExp

/-- Cai 2002 page 598, Lemma 1, condition A2. With fixed prime densities,
the upper additive window estimate on any finite set implies the upper
reciprocal product estimate of Friedlander and Iwaniec, condition 11.129,
with a constant independent of the finite set and both cutoffs. -/
theorem cai_a2_product_condition_909 (g : ℕ → ℝ) (K : ℝ) (hK : 0 ≤ K)
    (hg : ∀ p : ℕ, 2 ≤ p → 0 ≤ g p ∧ g p < 1) :
    ∃ E : ℝ, 0 ≤ E ∧ ∀ P : Finset ℕ, (∀ p ∈ P, 2 ≤ p) →
      (∀ w z : ℝ, 2 ≤ w → w < z →
        ∑ p ∈ P.filter (fun p : ℕ => w ≤ (p : ℝ) ∧ (p : ℝ) < z), g p ≤
          log (log z / log w) + K / log w) →
      ∀ w z : ℝ, 2 ≤ w → w < z →
        ∏ p ∈ P.filter (fun p : ℕ => w ≤ (p : ℝ) ∧ (p : ℝ) < z), (1 - g p)⁻¹ ≤
          log z / log w * (1 + E / log w) := by
  let H := K + 4 * (1 + K) ^ 2
  let B := max 1 (max (2 * (1 + K)) H)
  let W := exp B
  let F := (range ⌈W⌉₊).filter (fun p : ℕ => 2 ≤ p)
  let V := ∏ p ∈ F, (1 - g p)⁻¹
  let Q := V * (1 + 2 * H / B)
  have hB : 1 ≤ B := le_max_left _ _
  have hBpos : 0 < B := zero_lt_one.trans_le hB
  have hBP : 2 * (1 + K) ≤ B := (le_max_left _ _).trans (le_max_right _ _)
  have hBE : H ≤ B := (le_max_right _ _).trans (le_max_right _ _)
  have hH : 0 ≤ H := by positivity
  have hW : 2 ≤ W := by
    have hh := exp_le_exp.mpr hB
    dsimp only [W]
    linarith [exp_one_gt_d9]
  have hlogW : log W = B := log_exp _
  have hunit (p : ℕ) (hp : 2 ≤ p) : 1 ≤ (1 - g p)⁻¹ :=
    (one_le_inv₀ (sub_pos.mpr (hg p hp).2)).2 (sub_le_self _ (hg p hp).1)
  have hV : 1 ≤ V := one_le_prod₀ (fun p hp => hunit p (mem_filter.mp hp).2)
  have hQ : 1 ≤ Q :=
    one_le_mul_of_one_le_of_one_le hV (le_add_of_nonneg_right (by positivity))
  refine ⟨2 * H + B * Q, by positivity, ?_⟩
  intro P hP hA w z hw hwz
  let part (a b : ℝ) := P.filter (fun p : ℕ => a ≤ (p : ℝ) ∧ (p : ℝ) < b)
  let J (a b : ℝ) := ∏ p ∈ part a b, (1 - g p)⁻¹
  change J w z ≤ _
  have hLw : 0 < log w := log_pos (by linarith)
  have hz0 : 0 < z := by linarith
  have hr : 1 ≤ log z / log w :=
    (one_le_div hLw).2 (log_le_log (by linarith) hwz.le)
  have hsmall (u : ℝ) (hu : u ≤ W) : J w u ≤ V := by
    refine prod_le_prod_of_subset_of_one_le₀ ?_ ?_ ?_
    · intro p hp
      obtain ⟨hp, _, hpu⟩ := mem_filter.mp hp
      exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_ceil.mpr (hpu.trans_le hu)), hP p hp⟩
    · intro p hp
      exact zero_le_one.trans (hunit p (hP p (mem_filter.mp hp).1))
    · intro p hp _
      exact hunit p (mem_filter.mp hp).2
  have hlarge (a b : ℝ) (ha : W ≤ a) (hab : a < b) :
      J a b ≤ log b / log a * (1 + 2 * H / log a) := by
    have hlog : B ≤ log a := by
      rw [← hlogW]
      exact log_le_log (by linarith) ha
    exact cai_a2_product_large_cutoffs_909 P g K hK hP
      (fun p hp => (hg p (hP p hp)).1) hA a b (hW.trans ha) hab
      (hB.trans hlog) (hBP.trans hlog) (hBE.trans hlog)
  rcases le_or_gt W w with hw' | hw'
  · refine (hlarge w z hw' hwz).trans ?_
    apply mul_le_mul_of_nonneg_left _ (zero_le_one.trans hr)
    gcongr
    exact le_add_of_nonneg_right (mul_nonneg hBpos.le (zero_le_one.trans hQ))
  · have hlogW' : log w ≤ B := by
      rw [← hlogW]
      exact log_le_log (by linarith) hw'.le
    have hfinish : Q ≤ 1 + (2 * H + B * Q) / log w := by
      have hbound : Q ≤ (2 * H + B * Q) / log w := by
        apply (le_div_iff₀ hLw).2
        have hmul := mul_le_mul_of_nonneg_left hlogW' (zero_le_one.trans hQ)
        nlinarith only [hmul, hH]
      linarith
    rcases le_or_gt z W with hz | hz
    · refine (hsmall z hz).trans ?_
      calc
        V ≤ Q := le_mul_of_one_le_right (zero_le_one.trans hV)
          (le_add_of_nonneg_right (by positivity))
        _ ≤ log z / log w * Q := le_mul_of_one_le_left (zero_le_one.trans hQ) hr
        _ ≤ _ := mul_le_mul_of_nonneg_left hfinish (zero_le_one.trans hr)
    · have hdis : Disjoint (part w W) (part W z) := by
        refine disjoint_left.mpr ?_
        intro p hp hq
        exact (mem_filter.mp hp).2.2.not_ge (mem_filter.mp hq).2.1
      have hu : part w z = part w W ∪ part W z := by
        ext p
        simp only [part, mem_union, mem_filter]
        constructor
        · rintro ⟨hp, hpw, hpz⟩
          rcases lt_or_ge (p : ℝ) W with hpW | hpW
          · exact Or.inl ⟨hp, hpw, hpW⟩
          · exact Or.inr ⟨hp, hpW, hpz⟩
        · rintro (⟨hp, hpw, hpW⟩ | ⟨hp, hpW, hpz⟩)
          · exact ⟨hp, hpw, hpW.trans hz⟩
          · exact ⟨hp, hw'.le.trans hpW, hpz⟩
      have hratio : log z / B ≤ log z / log w :=
        div_le_div_of_nonneg_left (log_nonneg (by linarith)) hLw hlogW'
      have hinner : J W z ≤ log z / B * (1 + 2 * H / B) := by
        simpa only [hlogW] using hlarge W z le_rfl hz
      have hJ : 0 ≤ J W z := prod_nonneg (fun p hp =>
        zero_le_one.trans (hunit p (hP p (mem_filter.mp hp).1)))
      have hsplit : J w z = J w W * J W z := by
        dsimp only [J]
        rw [hu, prod_union hdis]
      calc
        J w z = J w W * J W z := hsplit
        _ ≤ V * (log z / B * (1 + 2 * H / B)) :=
          mul_le_mul (hsmall W le_rfl) hinner hJ (zero_le_one.trans hV)
        _ = log z / B * Q := by dsimp only [Q]; ring
        _ ≤ log z / log w * Q := mul_le_mul_of_nonneg_right hratio (zero_le_one.trans hQ)
        _ ≤ _ := mul_le_mul_of_nonneg_left hfinish (zero_le_one.trans hr)

end LeanLab.Cai2002
