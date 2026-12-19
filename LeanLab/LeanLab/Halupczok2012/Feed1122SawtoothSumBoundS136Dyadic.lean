import LeanLab.Halupczok2012.Feed1122SawtoothSumBound
import LeanLab.BakerHarmanPintz1997.PortedVanDerCorput
import Mathlib.Order.Interval.Finset.Nat

/-!
S136 deepening of the HARD leaf `tail_sawtooth_bound` of Feed1122SawtoothSumBound.
Halupczok journal page 337 cites the Voronoi divisor bound. The classical proof, as in
Titchmarsh, The theory of the Riemann zeta function, 2nd ed., section 12.2 with Theorem 5.9,
and Graham and Kolesnik, Van der Corput's method of exponential sums, chapter 4, cuts the
range x to one third below m at most root x into dyadic blocks a below m at most b with
b at most 2a. Each block is O of x to one third by the second derivative test applied to the
sawtooth of x over m, whose second derivative is of size x over a cubed; and there are
O of log x blocks. The dyadic decomposition, the block counting and the reduction of each block to the
second derivative test are proved here; the second derivative test for sawtooth sums is the
remaining HARD leaf.
AI wrote the Lean code. Goldbach is open.
-/

namespace LeanLab.Halupczok2012.Feed1122SawtoothSumBoundS136Dyadic

open Finset Real
open scoped Classical
open LeanLab.BakerHarmanPintz1997.PortedVanDerCorput

private theorem norm_eK591G (x : ℝ) : ‖eK x‖ = 1 := by
  exact eK_norm x

private theorem geom_sum_eK591G (m : ℕ) (t : ℝ) :
    (∑ j ∈ Finset.range m, eK (t * (j : ℝ))) * (eK t - 1) = eK (t * (m : ℝ)) - 1 := by
  induction m with
  | zero => simp [eK]
  | succ n ih =>
    rw [Finset.sum_range_succ, add_mul, ih]
    have h : eK (t * ((n + 1 : ℕ) : ℝ)) = eK (t * (n : ℝ)) * eK t := by
      unfold eK
      rw [← Complex.exp_add]
      congr 1
      push_cast; ring
    rw [h]; ring

private theorem norm_eK_sub_one591G (t : ℝ) : ‖eK t - 1‖ = 2 * |Real.sin (Real.pi * t)| := by
  rw [norm_sub_rev, norm_one_sub_eK]

private theorem geom_sum_bounds591 (m : ℕ) (t : ℝ) (ht0 : 0 < t) (ht1 : t < 1) :
    ‖∑ j ∈ Finset.range m, eK (t * (j : ℝ))‖ ≤ (m : ℝ) ∧
    ‖∑ j ∈ Finset.range m, eK (t * (j : ℝ))‖ * (4 * min t (1 - t)) ≤ 2 := by
  have hpi := Real.pi_pos
  have hsin : 2 * min t (1 - t) ≤ Real.sin (Real.pi * t) := by
    rcases le_total t (1 / 2) with h | h
    · have h1 := Real.mul_le_sin (x := Real.pi * t) (by positivity) (by nlinarith)
      have h2 : 2 / Real.pi * (Real.pi * t) = 2 * t := by field_simp
      rw [h2] at h1
      have := min_le_left t (1 - t)
      linarith
    · have h1 := Real.mul_le_sin (x := Real.pi * (1 - t)) (by nlinarith) (by nlinarith)
      have h2 : 2 / Real.pi * (Real.pi * (1 - t)) = 2 * (1 - t) := by field_simp
      have h3 : Real.sin (Real.pi * (1 - t)) = Real.sin (Real.pi * t) := by
        rw [show Real.pi * (1 - t) = Real.pi - Real.pi * t by ring, Real.sin_pi_sub]
      rw [h2, h3] at h1
      have := min_le_right t (1 - t)
      linarith
  refine ⟨?_, ?_⟩
  · calc ‖∑ j ∈ Finset.range m, eK (t * (j : ℝ))‖
        ≤ ∑ j ∈ Finset.range m, ‖eK (t * (j : ℝ))‖ := norm_sum_le _ _
      _ = (m : ℝ) := by simp [norm_eK591G]
  · have hg := congrArg norm (geom_sum_eK591G m t)
    rw [norm_mul, norm_eK_sub_one591G] at hg
    have hle : ‖eK (t * (m : ℝ)) - 1‖ ≤ 2 := by
      calc ‖eK (t * (m : ℝ)) - 1‖ ≤ ‖eK (t * (m : ℝ))‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
        _ = 2 := by rw [norm_eK591G]; norm_num
    have habs : 4 * min t (1 - t) ≤ 2 * |Real.sin (Real.pi * t)| := by
      have := le_abs_self (Real.sin (Real.pi * t))
      linarith
    calc ‖∑ j ∈ Finset.range m, eK (t * (j : ℝ))‖ * (4 * min t (1 - t))
        ≤ ‖∑ j ∈ Finset.range m, eK (t * (j : ℝ))‖ * (2 * |Real.sin (Real.pi * t)|) :=
          mul_le_mul_of_nonneg_left habs (norm_nonneg _)
      _ ≤ 2 := by rw [hg]; exact hle

private theorem eK_add591J (x y : ℝ) : eK (x + y) = eK x * eK y := by
  exact eK_add x y

private theorem eK_conj591J (x : ℝ) : (starRingEnd ℂ) (eK x) = eK (-x) := by
  exact (eK_neg x).symm

private theorem norm_pow_four591J (z : ℂ) :
    ((‖z‖ ^ 4 : ℝ) : ℂ) = (starRingEnd ℂ) z * ((starRingEnd ℂ) z * (z * z)) := by
  have h : z * (starRingEnd ℂ) z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have h2 : ((‖z‖ ^ 4 : ℝ) : ℂ) = ((‖z‖ ^ 2 : ℝ) : ℂ) ^ 2 := by
    push_cast; ring
  rw [h2, ← h]; ring

private theorem expand591J (m : ℕ) (t : ℝ) :
    ((‖∑ j ∈ Finset.range m, eK (t * (j : ℝ))‖ ^ 4 : ℝ) : ℂ) =
      ∑ q ∈ Finset.range m ×ˢ Finset.range m ×ˢ Finset.range m ×ˢ Finset.range m,
        eK (t * (((q.1 : ℤ) + q.2.1 - q.2.2.1 - q.2.2.2 : ℤ) : ℝ)) := by
  rw [norm_pow_four591J]
  simp only [Finset.sum_product, map_sum]
  simp only [Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
    Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_
  simp only [eK_conj591J, ← eK_add591J]
  congr 1
  push_cast
  ring

private theorem count591J (H m : ℕ) (hm : 1 ≤ m) (hH : 2 * (m - 1) ≤ H) :
    ∃ N : ℤ → ℕ, (m : ℝ) ^ 3 / 8 ≤ (N 0 : ℝ) ∧ (∀ h, N (-h) = N h) ∧
      (∀ h, N h ≤ m ^ 3) ∧
      ∀ t : ℝ, ((‖∑ j ∈ Finset.range m, eK (t * (j : ℝ))‖ ^ 4 : ℝ) : ℂ) =
        ∑ h ∈ Finset.Icc (-(H : ℤ)) H, (N h : ℂ) * eK (t * h) := by
  refine ⟨fun h => ((Finset.range m ×ˢ Finset.range m ×ˢ Finset.range m ×ˢ
      Finset.range m).filter
        (fun q : ℕ × ℕ × ℕ × ℕ => (q.1 : ℤ) + q.2.1 - q.2.2.1 - q.2.2.2 = h)).card,
    ?_, ?_, ?_, ?_⟩
  · -- lower bound
    have hinj : (Finset.range ((m + 1) / 2) ×ˢ Finset.range ((m + 1) / 2) ×ˢ
        Finset.range ((m + 1) / 2)).card ≤
        ((Finset.range m ×ˢ Finset.range m ×ˢ Finset.range m ×ˢ
      Finset.range m).filter
        (fun q : ℕ × ℕ × ℕ × ℕ => (q.1 : ℤ) + q.2.1 - q.2.2.1 - q.2.2.2 = 0)).card := by
      apply Finset.card_le_card_of_injOn
        (fun p : ℕ × ℕ × ℕ => (p.1, p.2.1 + p.2.2, p.2.1, p.1 + p.2.2))
      · show ∀ p ∈ (Finset.range ((m + 1) / 2) ×ˢ Finset.range ((m + 1) / 2) ×ˢ
          Finset.range ((m + 1) / 2)),
          (p.1, p.2.1 + p.2.2, p.2.1, p.1 + p.2.2) ∈ (Finset.filter (fun q : ℕ × ℕ × ℕ × ℕ => (q.1 : ℤ) + q.2.1 - q.2.2.1 - q.2.2.2 = 0)
          (Finset.range m ×ˢ Finset.range m ×ˢ Finset.range m ×ˢ Finset.range m))
        intro p hp
        obtain ⟨u, v, w⟩ := p
        simp only [Finset.mem_product, Finset.mem_range] at hp
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
        refine ⟨⟨by omega, by omega, by omega, by omega⟩, ?_⟩
        push_cast
        ring
      · intro p _ p' _ heq
        obtain ⟨u, v, w⟩ := p
        obtain ⟨u', v', w'⟩ := p'
        have heq : (u, v + w, v, u + w) = (u', v' + w', v', u' + w') := heq
        simp only [Prod.mk.injEq] at heq
        obtain ⟨h1, h2, h3, h4⟩ := heq
        simp only [Prod.mk.injEq]
        omega
    simp only [Finset.card_product, Finset.card_range] at hinj
    have h2 : (m : ℝ) / 2 ≤ (((m + 1) / 2 : ℕ) : ℝ) := by
      have : m ≤ 2 * ((m + 1) / 2) := by omega
      have h' : (m : ℝ) ≤ 2 * (((m + 1) / 2 : ℕ) : ℝ) := by exact_mod_cast this
      linarith
    have h3 : ((m : ℝ) / 2) ^ 3 ≤ (((m + 1) / 2 : ℕ) : ℝ) ^ 3 :=
      pow_le_pow_left₀ (by positivity) h2 3
    have h4 : ((m + 1) / 2) ^ 3 ≤ _ :=
      le_of_eq_of_le (by ring : ((m + 1) / 2) ^ 3 = _) hinj
    have h5 := (Nat.cast_le (α := ℝ)).mpr h4
    rw [Nat.cast_pow] at h5
    refine le_trans ?_ h5
    rw [show (m : ℝ) ^ 3 / 8 = ((m : ℝ) / 2) ^ 3 by ring]
    exact h3
  · intro h
    apply Finset.card_nbij' (fun q : ℕ × ℕ × ℕ × ℕ => (q.2.2.1, q.2.2.2, q.1, q.2.1))
      (fun q : ℕ × ℕ × ℕ × ℕ => (q.2.2.1, q.2.2.2, q.1, q.2.1))
    · show ∀ q ∈ (Finset.filter (fun q : ℕ × ℕ × ℕ × ℕ => (q.1 : ℤ) + q.2.1 - q.2.2.1 - q.2.2.2 = -h)
          (Finset.range m ×ˢ Finset.range m ×ˢ Finset.range m ×ˢ Finset.range m)),
          (q.2.2.1, q.2.2.2, q.1, q.2.1) ∈ (Finset.filter (fun q : ℕ × ℕ × ℕ × ℕ => (q.1 : ℤ) + q.2.1 - q.2.2.1 - q.2.2.2 = h)
          (Finset.range m ×ˢ Finset.range m ×ˢ Finset.range m ×ˢ Finset.range m))
      intro q hq
      obtain ⟨a, b, c, d⟩ := q
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hq ⊢
      refine ⟨⟨by omega, by omega, by omega, by omega⟩, by omega⟩
    · show ∀ q ∈ (Finset.filter (fun q : ℕ × ℕ × ℕ × ℕ => (q.1 : ℤ) + q.2.1 - q.2.2.1 - q.2.2.2 = h)
          (Finset.range m ×ˢ Finset.range m ×ˢ Finset.range m ×ˢ Finset.range m)),
          (q.2.2.1, q.2.2.2, q.1, q.2.1) ∈ (Finset.filter (fun q : ℕ × ℕ × ℕ × ℕ => (q.1 : ℤ) + q.2.1 - q.2.2.1 - q.2.2.2 = -h)
          (Finset.range m ×ˢ Finset.range m ×ˢ Finset.range m ×ˢ Finset.range m))
      intro q hq
      obtain ⟨a, b, c, d⟩ := q
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hq ⊢
      refine ⟨⟨by omega, by omega, by omega, by omega⟩, by omega⟩
    · rintro ⟨a, b, c, d⟩ _; rfl
    · rintro ⟨a, b, c, d⟩ _; rfl
  · intro h
    have hinj : ((Finset.range m ×ˢ Finset.range m ×ˢ Finset.range m ×ˢ
      Finset.range m).filter
        (fun q : ℕ × ℕ × ℕ × ℕ => (q.1 : ℤ) + q.2.1 - q.2.2.1 - q.2.2.2 = h)).card ≤
        (Finset.range m ×ˢ Finset.range m ×ˢ Finset.range m).card := by
      apply Finset.card_le_card_of_injOn
        (fun q : ℕ × ℕ × ℕ × ℕ => (q.1, q.2.1, q.2.2.1))
      · show ∀ q ∈ (Finset.filter (fun q : ℕ × ℕ × ℕ × ℕ => (q.1 : ℤ) + q.2.1 - q.2.2.1 - q.2.2.2 = h)
          (Finset.range m ×ˢ Finset.range m ×ˢ Finset.range m ×ˢ Finset.range m)),
          (q.1, q.2.1, q.2.2.1) ∈ (Finset.range m ×ˢ Finset.range m ×ˢ Finset.range m)
        intro q hq
        obtain ⟨a, b, c, d⟩ := q
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hq ⊢
        exact ⟨by omega, by omega, by omega⟩
      · show ∀ q ∈ (Finset.filter (fun q : ℕ × ℕ × ℕ × ℕ => (q.1 : ℤ) + q.2.1 - q.2.2.1 - q.2.2.2 = h)
          (Finset.range m ×ˢ Finset.range m ×ˢ Finset.range m ×ˢ Finset.range m)), ∀ q' ∈ (Finset.filter (fun q : ℕ × ℕ × ℕ × ℕ => (q.1 : ℤ) + q.2.1 - q.2.2.1 - q.2.2.2 = h)
          (Finset.range m ×ˢ Finset.range m ×ˢ Finset.range m ×ˢ Finset.range m)),
          (q.1, q.2.1, q.2.2.1) = (q'.1, q'.2.1, q'.2.2.1) → q = q'
        intro q hq q' hq' heq
        obtain ⟨a, b, c, d⟩ := q
        obtain ⟨a', b', c', d'⟩ := q'
        have hq := Finset.mem_filter.1 hq
        have hq' := Finset.mem_filter.1 hq'
        have heq : (a, b, c) = (a', b', c') := heq
        simp only [Prod.mk.injEq] at heq
        obtain ⟨h1, h2, h3⟩ := heq
        have e1 : (a : ℤ) + b - c - d = h := hq.2
        have e2 : (a' : ℤ) + b' - c' - d' = h := hq'.2
        simp only [Prod.mk.injEq]
        omega
    simp only [Finset.card_product, Finset.card_range] at hinj
    calc _ ≤ m * (m * m) := hinj
      _ = m ^ 3 := by ring
  · intro t
    rw [expand591J]
    rw [← Finset.sum_fiberwise_of_maps_to (t := Finset.Icc (-(H : ℤ)) H)
      (g := fun q : ℕ × ℕ × ℕ × ℕ => (q.1 : ℤ) + q.2.1 - q.2.2.1 - q.2.2.2)]
    · refine Finset.sum_congr rfl fun h _ => ?_
      rw [Finset.sum_congr rfl (g := fun _ => eK (t * (h : ℝ)))]
      · rw [Finset.sum_const, nsmul_eq_mul]
      · intro q hq
        rw [(Finset.mem_filter.mp hq).2]
    · intro q hq
      obtain ⟨a, b, c, d⟩ := q
      simp only [Finset.mem_product, Finset.mem_range] at hq
      simp only [Finset.mem_Icc]
      omega

private theorem jackson_expand591 (H m : ℕ) (hm : 1 ≤ m) (hH : 2 * (m - 1) ≤ H) :
    ∃ (k : ℤ → ℝ) (c : ℝ), (m : ℝ) ^ 3 / 8 ≤ c ∧ k 0 = 1 ∧ (∀ h, k (-h) = k h) ∧
      (∀ h, |k h| ≤ 8) ∧
      ∀ t : ℝ, ∑ h ∈ Finset.Icc (-(H : ℤ)) H, (k h : ℂ) * eK (t * h) =
        ((‖∑ j ∈ Finset.range m, eK (t * (j : ℝ))‖ ^ 4 / c : ℝ) : ℂ) := by
  obtain ⟨N, h0, hsym, hle, hexp⟩ := count591J H m hm hH
  have hmpos : (0 : ℝ) < (m : ℝ) ^ 3 / 8 := by
    have : (0 : ℝ) < m := by exact_mod_cast hm
    positivity
  have hc : (0 : ℝ) < (N 0 : ℝ) := lt_of_lt_of_le hmpos h0
  refine ⟨fun h => (N h : ℝ) / (N 0 : ℝ), (N 0 : ℝ), h0, div_self hc.ne', ?_, ?_, ?_⟩
  · intro h
    simp only [hsym h]
  · intro h
    have hN : (N h : ℝ) ≤ (m : ℝ) ^ 3 := by exact_mod_cast hle h
    rw [abs_of_nonneg (by positivity), div_le_iff₀ hc]
    linarith
  · intro t
    have hc' : ((N 0 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hc.ne'
    rw [Complex.ofReal_div, hexp t, Finset.sum_div]
    refine Finset.sum_congr rfl fun h _ => ?_
    push_cast
    ring

private theorem jackson_kernel591 (H m : ℕ) (hm : 1 ≤ m) (hH : 2 * (m - 1) ≤ H) :
    ∃ k : ℤ → ℝ, k 0 = 1 ∧ (∀ h, k (-h) = k h) ∧ (∀ h, |k h| ≤ 8) ∧
      ∀ t : ℝ, 0 < t → t < 1 →
        ‖∑ h ∈ Finset.Icc (-(H : ℤ)) H, (k h : ℂ) * eK (t * h)‖ ≤
          128 * (m : ℝ) / (1 + 2 * (m : ℝ) * min t (1 - t)) ^ 4 := by
  obtain ⟨k, c, hc, hk0, hsym, hbd, hsum⟩ := jackson_expand591 H m hm hH
  refine ⟨k, hk0, hsym, hbd, fun t ht0 ht1 => ?_⟩
  obtain ⟨h1, h2⟩ := geom_sum_bounds591 m t ht0 ht1
  rw [hsum t, Complex.norm_real]
  have hN0 : 0 ≤ ‖∑ j ∈ Finset.range m, eK (t * (j : ℝ))‖ := norm_nonneg _
  generalize ‖∑ j ∈ Finset.range m, eK (t * (j : ℝ))‖ = N at h1 h2 hN0 ⊢
  have hd : 0 < min t (1 - t) := lt_min ht0 (by linarith)
  generalize min t (1 - t) = d at h2 hd ⊢
  have hM : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  generalize (m : ℝ) = M at h1 hc hM ⊢
  have hM0 : (0 : ℝ) ≤ M := by linarith
  have hM3 : 0 < M ^ 3 := by positivity
  have hc0 : 0 < c := by linarith
  have hNd : N * d ≤ 1 / 2 := by linarith
  have hkey : N * (1 + 2 * M * d) ≤ 2 * M := by
    nlinarith [mul_le_mul_of_nonneg_left hNd hM0]
  have hp : 0 < 1 + 2 * M * d := by
    have := mul_nonneg hM0 hd.le
    linarith
  have h4 := pow_le_pow_left₀ (mul_nonneg hN0 hp.le) hkey 4
  rw [mul_pow] at h4
  have h5 := mul_le_mul_of_nonneg_left hc hM0
  rw [Real.norm_of_nonneg (div_nonneg (pow_nonneg hN0 4) hc0.le),
    div_le_div_iff₀ hc0 (pow_pos hp 4)]
  nlinarith [h4, h5]

private lemma sum_odd591S (H : ℕ) (f : ℤ → ℂ) (hf : ∀ h, f (-h) = - f h) :
    ∑ h ∈ (Finset.Icc (-(H : ℤ)) H).filter (fun h => h ≠ 0), f h = 0 := by
  have h1 : ∑ h ∈ (Finset.Icc (-(H : ℤ)) H).filter (fun h => h ≠ 0), f h =
      ∑ h ∈ (Finset.Icc (-(H : ℤ)) H).filter (fun h => h ≠ 0), f (-h) := by
    refine Finset.sum_nbij' (fun h => -h) (fun h => -h) ?_ ?_ ?_ ?_ ?_
    · intro h hh
      simp only [Finset.mem_filter, Finset.mem_Icc] at hh ⊢
      omega
    · intro h hh
      simp only [Finset.mem_filter, Finset.mem_Icc] at hh ⊢
      omega
    · intro h _; simp
    · intro h _; simp
    · intro h _; simp
  simp only [hf, Finset.sum_neg_distrib] at h1
  exact self_eq_neg.mp h1

private lemma eK_half_neg591S (h : ℤ) :
    eK (1 / 2 * ((-h : ℤ) : ℝ)) = eK (1 / 2 * (h : ℝ)) := by
  unfold eK
  rw [Complex.exp_eq_exp_iff_exists_int]
  refine ⟨-h, ?_⟩
  push_cast
  ring

private lemma eK_deriv591S (h : ℤ) (y : ℝ) :
    HasDerivAt (fun y : ℝ => eK (y * h)) (2 * Real.pi * Complex.I * h * eK (y * h)) y := by
  have h1 : HasDerivAt (fun y : ℝ => 2 * Real.pi * Complex.I * (((y * (h : ℝ) : ℝ)) : ℂ))
      (2 * Real.pi * Complex.I * h) y := by
    have h := ((hasDerivAt_id y).ofReal_comp.mul_const ((h : ℝ) : ℂ)).const_mul
      (2 * Real.pi * Complex.I)
    convert h using 1
    · funext z; simp
    · simp
  have h2 := h1.cexp
  convert h2 using 1
  · funext x
    unfold eK
    congr 1
    push_cast
    ring
  · unfold eK
    have he : (((2 * Real.pi * (y * (h : ℝ)) : ℝ) : ℂ) * Complex.I) =
        2 * (Real.pi : ℂ) * Complex.I * (((y * (h : ℝ) : ℝ) : ℂ)) := by
      push_cast
      ring
    rw [he]
    ring

private lemma E_deriv591S (H : ℕ) (k : ℤ → ℝ) (hk0 : k 0 = 1) (y : ℝ) :
    HasDerivAt (fun y : ℝ => ((y - 1 / 2 : ℝ) : ℂ) -
        ∑ h ∈ (Finset.Icc (-(H : ℤ)) H).filter (fun h => h ≠ 0),
          (k h : ℂ) * (Complex.I / (2 * Real.pi * h)) * eK (y * h))
      (∑ h ∈ Finset.Icc (-(H : ℤ)) H, (k h : ℂ) * eK (y * h)) y := by
  have h1 : HasDerivAt (fun y : ℝ => ((y - 1 / 2 : ℝ) : ℂ)) 1 y := by
    have := ((hasDerivAt_id y).sub_const (1 / 2)).ofReal_comp
    simpa using this
  have h2 : HasDerivAt (fun y : ℝ =>
        ∑ h ∈ (Finset.Icc (-(H : ℤ)) H).filter (fun h => h ≠ 0),
          (k h : ℂ) * (Complex.I / (2 * Real.pi * h)) * eK (y * h))
      (∑ h ∈ (Finset.Icc (-(H : ℤ)) H).filter (fun h => h ≠ 0),
          (k h : ℂ) * (Complex.I / (2 * Real.pi * h)) *
            (2 * Real.pi * Complex.I * h * eK (y * h))) y :=
    HasDerivAt.fun_sum (fun h _ => (eK_deriv591S h y).const_mul _)
  have h3 := h1.sub h2
  convert h3 using 1
  rw [Finset.sum_filter]
  have h0 : (0 : ℤ) ∈ Finset.Icc (-(H : ℤ)) H := by
    simp only [Finset.mem_Icc]; omega
  have h4 : (1 : ℂ) = ∑ h ∈ Finset.Icc (-(H : ℤ)) H, if h = 0 then (1 : ℂ) else 0 := by
    rw [Finset.sum_ite_eq' _ (0 : ℤ) (fun _ => (1 : ℂ))]
    simp [h0]
  rw [h4, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl (fun h _ => ?_)
  by_cases hh : h = 0
  · subst hh; simp [hk0, eK]
  · have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    have hhc : (h : ℂ) ≠ 0 := by exact_mod_cast hh
    simp only [hh, ite_false, ne_eq, not_false_eq_true, ite_true]
    field_simp
    linear_combination ((k h : ℂ) * eK (y * h)) * Complex.I_sq

private lemma mvt_core591S (m : ℝ) (hm : 1 ≤ m) (G G' : ℝ → ℂ)
    (hG : ∀ t, HasDerivAt G (G' t) t) (x : ℝ) (hx : 0 < x) (hx2 : x ≤ 1 / 2)
    (hb : ∀ t, x ≤ t → t < 1 / 2 → ‖G' t‖ ≤ 128 * m / (1 + 2 * m * t) ^ 4)
    (h0 : G (1 / 2) = 0) : ‖G x‖ ≤ (64 / 3) / (1 + 2 * m * x) ^ 3 := by
  have hpos : ∀ t, x ≤ t → 0 < 1 + 2 * m * t := fun t ht => by
    have : 0 ≤ m * t := mul_nonneg (by linarith) (by linarith)
    linarith
  have hBd : ∀ t, x ≤ t → HasDerivAt
      (fun t => -(64 / 3) * ((1 + 2 * m * t) ^ 3)⁻¹ + (64 / 3) / (1 + 2 * m * x) ^ 3)
      (128 * m / (1 + 2 * m * t) ^ 4) t := by
    intro t ht
    have hp := hpos t ht
    have h1 : HasDerivAt (fun t => 1 + 2 * m * t) (2 * m) t := by
      simpa using ((hasDerivAt_id t).const_mul (2 * m)).const_add 1
    have h2 : HasDerivAt (fun t => (1 + 2 * m * t) ^ 3)
        (3 * (1 + 2 * m * t) ^ 2 * (2 * m)) t := by
      simpa using h1.fun_pow 3
    have h3 : HasDerivAt (fun t => ((1 + 2 * m * t) ^ 3)⁻¹)
        (-(3 * (1 + 2 * m * t) ^ 2 * (2 * m)) / ((1 + 2 * m * t) ^ 3) ^ 2) t :=
      h2.fun_inv (by positivity)
    have h4 := (h3.const_mul (-(64 / 3))).add_const ((64 / 3) / (1 + 2 * m * x) ^ 3)
    convert h4 using 1
    field_simp
    ring
  have key := image_norm_le_of_norm_deriv_right_le_deriv_boundary'
    (f := fun t => G t - G x) (f' := G') (a := x) (b := 1 / 2)
    (B := fun t => -(64 / 3) * ((1 + 2 * m * t) ^ 3)⁻¹ + (64 / 3) / (1 + 2 * m * x) ^ 3)
    (B' := fun t => 128 * m / (1 + 2 * m * t) ^ 4)
    (fun t _ => ((hG t).sub_const (G x)).continuousAt.continuousWithinAt)
    (fun t _ => ((hG t).sub_const (G x)).hasDerivWithinAt)
    (by
      have := hpos x le_rfl
      simp only [sub_self, norm_zero]
      apply le_of_eq
      ring)
    (fun t ht => (hBd t ht.1).continuousAt.continuousWithinAt)
    (fun t ht => (hBd t ht.1).hasDerivWithinAt)
    (fun t ht => hb t ht.1 ht.2)
    (Set.right_mem_Icc.mpr hx2)
  simp only [h0, zero_sub, norm_neg] at key
  refine key.trans ?_
  have hp := hpos (1 / 2) hx2
  have : 0 ≤ (64 / 3 : ℝ) * ((1 + 2 * m * (1 / 2)) ^ 3)⁻¹ := by positivity
  linarith

private theorem saw_approx591 (H m : ℕ) (hm : 1 ≤ m) (k : ℤ → ℝ) (hk0 : k 0 = 1)
    (hksym : ∀ h, k (-h) = k h)
    (hK : ∀ t : ℝ, 0 < t → t < 1 →
        ‖∑ h ∈ Finset.Icc (-(H : ℤ)) H, (k h : ℂ) * eK (t * h)‖ ≤
          128 * (m : ℝ) / (1 + 2 * (m : ℝ) * min t (1 - t)) ^ 4) :
    (∑ h ∈ (Finset.Icc (-(H : ℤ)) H).filter (fun h => h ≠ 0),
        (k h : ℂ) * (Complex.I / (2 * Real.pi * h))) = 0 ∧
    ∀ x : ℝ, 0 < x → x < 1 →
      ‖((x - 1 / 2 : ℝ) : ℂ) -
        ∑ h ∈ (Finset.Icc (-(H : ℤ)) H).filter (fun h => h ≠ 0),
          (k h : ℂ) * (Complex.I / (2 * Real.pi * h)) * eK (x * h)‖ ≤
        (64 / 3) / (1 + 2 * (m : ℝ) * min x (1 - x)) ^ 3 := by
  refine ⟨?_, ?_⟩
  · apply sum_odd591S
    intro h
    rw [hksym]
    push_cast
    by_cases hh : (h : ℂ) = 0
    · simp [hh]
    · have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
      field_simp
  · intro x hx0 hx1
    have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
    have hE := E_deriv591S H k hk0
    have hhalf : ((fun y : ℝ => ((y - 1 / 2 : ℝ) : ℂ) -
        ∑ h ∈ (Finset.Icc (-(H : ℤ)) H).filter (fun h => h ≠ 0),
          (k h : ℂ) * (Complex.I / (2 * Real.pi * h)) * eK (y * h)) (1 / 2)) = 0 := by
      have : ∑ h ∈ (Finset.Icc (-(H : ℤ)) H).filter (fun h => h ≠ 0),
          (k h : ℂ) * (Complex.I / (2 * Real.pi * h)) * eK (1 / 2 * h) = 0 := by
        apply sum_odd591S
        intro h
        rw [hksym, eK_half_neg591S]
        push_cast
        by_cases hh : (h : ℂ) = 0
        · simp [hh]
        · have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
          field_simp
      simp only [sub_self, Complex.ofReal_zero, zero_sub, neg_eq_zero]
      exact this
    rcases le_or_gt x (1 / 2) with hx2 | hx2
    · rw [min_eq_left (by linarith)]
      refine mvt_core591S m hm' _ _ hE x hx0 hx2 (fun t ht1 ht2 => ?_) hhalf
      have := hK t (by linarith) (by linarith)
      rwa [min_eq_left (by linarith)] at this
    · rw [min_eq_right (by linarith)]
      have hG : ∀ t : ℝ, HasDerivAt (fun t : ℝ => (fun y : ℝ => ((y - 1 / 2 : ℝ) : ℂ) -
          ∑ h ∈ (Finset.Icc (-(H : ℤ)) H).filter (fun h => h ≠ 0),
            (k h : ℂ) * (Complex.I / (2 * Real.pi * h)) * eK (y * h)) (1 - t))
          (-(∑ h ∈ Finset.Icc (-(H : ℤ)) H, (k h : ℂ) * eK ((1 - t) * h))) t := by
        intro t
        exact (hE (1 - t)).comp_const_sub 1 t
      have key := mvt_core591S m hm' _ _ hG (1 - x) (by linarith) (by linarith)
        (fun t ht1 ht2 => ?_) (by norm_num; simpa using hhalf)
      · simpa using key
      · have := hK (1 - t) (by linarith) (by linarith)
        rw [norm_neg]
        rwa [min_eq_right (by linarith), sub_sub_cancel] at this

private theorem eK_addFF (a b : ℝ) : eK (a + b) = eK a * eK b := by
  unfold eK
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

private theorem norm_eKFF (θ : ℝ) : ‖eK θ‖ = 1 := by
  exact eK_norm θ

private theorem norm_eK_sub_one_leFF (θ : ℝ) : ‖eK θ - 1‖ ≤ 2 * Real.pi * |θ| := by
  have h := Real.norm_exp_I_mul_ofReal_sub_one_le (x := 2 * Real.pi * θ)
  have e : eK θ = Complex.exp (Complex.I * ((2 * Real.pi * θ : ℝ) : ℂ)) := by
    unfold eK
    congr 1
    push_cast
    ring
  rw [e]
  refine h.trans (le_of_eq ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos Real.pi_pos]
  norm_num

private theorem eK_mul_conjFF (x y : ℝ) : eK x * (starRingEnd ℂ) (eK y) = eK (x - y) := by
  unfold eK
  rw [← Complex.exp_conj, ← Complex.exp_add]
  congr 1
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, map_ofNat]
  push_cast
  ring

private theorem eK_intCastFF (n : ℤ) : eK (n : ℝ) = 1 := by
  unfold eK
  rw [← Complex.exp_int_mul_two_pi_mul_I n]
  congr 1
  push_cast
  ring

private theorem eK_halfFF : eK (1 / 2) = -1 := by
  unfold eK
  rw [← Complex.exp_pi_mul_I]
  congr 1
  push_cast
  ring

private theorem D_periodFF (m : ℕ) (y y' : ℝ) (n : ℤ) (h : y' = y + n) :
    ∑ j ∈ Finset.range m, eK (y' * (j : ℝ)) = ∑ j ∈ Finset.range m, eK (y * (j : ℝ)) := by
  refine Finset.sum_congr rfl fun j _ => ?_
  have e : y' * (j : ℝ) = y * j + ((n * (j : ℤ) : ℤ) : ℝ) := by
    rw [h]; push_cast; ring
  rw [e, eK_addFF, eK_intCastFF, mul_one]

private theorem D_geomFF (m : ℕ) (y : ℝ) :
    (∑ j ∈ Finset.range m, eK (y * (j : ℝ))) * (eK y - 1) = eK ((m : ℝ) * y) - 1 := by
  induction m with
  | zero =>
    have : eK 0 = 1 := by simpa using eK_intCastFF 0
    simp [this]
  | succ k ih =>
    rw [Finset.sum_range_succ, add_mul, ih]
    have e : ((k + 1 : ℕ) : ℝ) * y = y * k + y := by push_cast; ring
    rw [e, eK_addFF, mul_comm (k : ℝ) y]; ring

private theorem D_lowerFF (m : ℕ) (y : ℝ) :
    ‖eK ((m : ℝ) * y) - 1‖ ≤
      ‖∑ j ∈ Finset.range m, eK (y * (j : ℝ))‖ * (2 * Real.pi * |y|) := by
  rw [← D_geomFF, norm_mul]
  exact mul_le_mul_of_nonneg_left (norm_eK_sub_one_leFF y) (norm_nonneg _)

private theorem two_ptFF (m : ℕ) (hm : 1 ≤ m) (y1 y2 r : ℝ)
    (h12 : y2 = y1 + 1 / (2 * (m : ℝ))) (h1 : |y1| ≤ r) (h2 : |y2| ≤ r) :
    4 ≤ (‖∑ j ∈ Finset.range m, eK (y1 * (j : ℝ))‖ ^ 2 +
      ‖∑ j ∈ Finset.range m, eK (y2 * (j : ℝ))‖ ^ 2) * (2 * Real.pi * r) ^ 2 := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have a1 := D_lowerFF m y1
  have a2 := D_lowerFF m y2
  have hz : eK ((m : ℝ) * y2) = - eK ((m : ℝ) * y1) := by
    have e : (m : ℝ) * y2 = m * y1 + 1 / 2 := by rw [h12]; field_simp
    rw [e, eK_addFF, eK_halfFF]; ring
  rw [hz] at a2
  have hzn : ‖eK ((m : ℝ) * y1)‖ = 1 := norm_eKFF _
  generalize eK ((m : ℝ) * y1) = z at a1 a2 hzn
  generalize (∑ j ∈ Finset.range m, eK (y1 * (j : ℝ))) = D1 at a1 ⊢
  generalize (∑ j ∈ Finset.range m, eK (y2 * (j : ℝ))) = D2 at a2 ⊢
  have par : ‖z - 1‖ ^ 2 + ‖-z - 1‖ ^ 2 = 4 := by
    have h1' : z.re * z.re + z.im * z.im = 1 := by
      rw [← Complex.normSq_apply, ← Complex.sq_norm, hzn]; norm_num
    rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im, Complex.neg_re, Complex.neg_im,
      Complex.one_re, Complex.one_im]
    linear_combination 2 * h1'
  have hr : 0 ≤ r := (abs_nonneg _).trans h1
  have hpi := Real.pi_pos
  have b1 : ‖z - 1‖ ^ 2 ≤ ‖D1‖ ^ 2 * (2 * Real.pi * r) ^ 2 := by
    have : ‖z - 1‖ ≤ ‖D1‖ * (2 * Real.pi * r) :=
      a1.trans (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left h1 (by positivity)) (norm_nonneg _))
    calc ‖z - 1‖ ^ 2 ≤ (‖D1‖ * (2 * Real.pi * r)) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) this 2
      _ = _ := by ring
  have b2 : ‖-z - 1‖ ^ 2 ≤ ‖D2‖ ^ 2 * (2 * Real.pi * r) ^ 2 := by
    have : ‖-z - 1‖ ≤ ‖D2‖ * (2 * Real.pi * r) :=
      a2.trans (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left h2 (by positivity)) (norm_nonneg _))
    calc ‖-z - 1‖ ^ 2 ≤ (‖D2‖ * (2 * Real.pi * r)) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) this 2
      _ = _ := by ring
  linarith

private theorem D_sqFF (H m : ℕ) (hH : m - 1 ≤ H) (y : ℝ) :
    ((‖∑ j ∈ Finset.range m, eK (y * (j : ℝ))‖ : ℝ) : ℂ) ^ 2 =
      ∑ h ∈ Finset.Icc (-(H : ℤ)) H,
        ((((Finset.range m ×ˢ Finset.range m).filter
          (fun p : ℕ × ℕ => (p.1 : ℤ) - p.2 = h)).card : ℕ) : ℂ) * eK (y * h) := by
  rw [← Complex.mul_conj', map_sum, Finset.sum_mul_sum, ← Finset.sum_product']
  have hmap : ∀ p ∈ Finset.range m ×ˢ Finset.range m,
      ((p.1 : ℤ) - p.2) ∈ Finset.Icc (-(H : ℤ)) H := by
    intro p hp
    simp only [Finset.mem_product, Finset.mem_range] at hp
    rw [Finset.mem_Icc]; omega
  rw [← Finset.sum_fiberwise_of_maps_to hmap]
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [← nsmul_eq_mul, ← Finset.sum_const]
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [Finset.mem_filter] at hp
  rw [eK_mul_conjFF, ← hp.2]; congr 1; push_cast; ring

private theorem N_leFF (m : ℕ) (h : ℤ) :
    ((Finset.range m ×ˢ Finset.range m).filter
      (fun p : ℕ × ℕ => (p.1 : ℤ) - p.2 = h)).card ≤ m := by
  calc ((Finset.range m ×ˢ Finset.range m).filter
      (fun p : ℕ × ℕ => (p.1 : ℤ) - p.2 = h)).card ≤ (Finset.range m).card := by
        refine Finset.card_le_card_of_injOn (fun p => p.1) ?_ ?_
        · intro p hp
          simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product] at hp ⊢
          exact hp.1.1
        · intro p hp q hq hpq
          simp only [Finset.mem_coe, Finset.mem_filter] at hp hq
          have hpq' : p.1 = q.1 := hpq
          exact Prod.ext hpq' (by have := hp.2; have := hq.2; omega)
    _ = m := Finset.card_range m

private theorem fejer_majorant591 (H m : ℕ) (hm : 1 ≤ m) (hH : m - 1 ≤ H) :
    ∃ g : ℤ → ℂ, (∀ h, ‖g h‖ ≤ 2 / (m : ℝ)) ∧
      ∀ x : ℝ, 0 ≤ x → x < 1 →
        (∑ h ∈ Finset.Icc (-(H : ℤ)) H, g h * eK (x * h)).im = 0 ∧
        4 / (Real.pi ^ 2 * (1 + 2 * (m : ℝ) * min x (1 - x)) ^ 2) ≤
          (∑ h ∈ Finset.Icc (-(H : ℤ)) H, g h * eK (x * h)).re := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hpi := Real.pi_pos
  refine ⟨fun h => ((((Finset.range m ×ˢ Finset.range m).filter
      (fun p : ℕ × ℕ => (p.1 : ℤ) - p.2 = h)).card : ℕ) : ℂ) *
      (1 + eK ((h : ℝ) / (2 * (m : ℝ)))) / (m : ℂ) ^ 2, ?_, ?_⟩
  · intro h
    beta_reduce
    rw [norm_div, norm_mul, norm_pow, Complex.norm_natCast, Complex.norm_natCast]
    have h1 : ‖(1 : ℂ) + eK ((h : ℝ) / (2 * (m : ℝ)))‖ ≤ 2 :=
      (norm_add_le _ _).trans (by rw [norm_one, norm_eKFF]; norm_num)
    have h2 : ((((Finset.range m ×ˢ Finset.range m).filter
      (fun p : ℕ × ℕ => (p.1 : ℤ) - p.2 = h)).card : ℕ) : ℝ) ≤ m := by
      exact_mod_cast N_leFF m h
    rw [div_le_div_iff₀ (by positivity) hm0]
    have h3 := mul_le_mul h2 h1 (norm_nonneg _) hm0.le
    nlinarith [mul_le_mul_of_nonneg_right h3 hm0.le]
  · intro x hx0 hx1
    beta_reduce
    have hx' : ∃ x' : ℝ, x' = x + 1 / (2 * (m : ℝ)) := ⟨_, rfl⟩
    obtain ⟨x', hx'⟩ := hx'
    have hpos : 0 < 1 / (2 * (m : ℝ)) := by positivity
    have key : ∑ h ∈ Finset.Icc (-(H : ℤ)) H,
        ((((Finset.range m ×ˢ Finset.range m).filter
          (fun p : ℕ × ℕ => (p.1 : ℤ) - p.2 = h)).card : ℕ) : ℂ) *
          (1 + eK ((h : ℝ) / (2 * (m : ℝ)))) / (m : ℂ) ^ 2 * eK (x * h) =
        (((‖∑ j ∈ Finset.range m, eK (x * (j : ℝ))‖ ^ 2 +
          ‖∑ j ∈ Finset.range m, eK (x' * (j : ℝ))‖ ^ 2) / (m : ℝ) ^ 2 : ℝ) : ℂ) := by
      push_cast
      rw [D_sqFF H m hH x, D_sqFF H m hH x', ← Finset.sum_add_distrib, Finset.sum_div]
      refine Finset.sum_congr rfl fun h _ => ?_
      have e : eK (x' * h) = eK (x * h) * eK ((h : ℝ) / (2 * (m : ℝ))) := by
        rw [← eK_addFF]; congr 1; rw [hx']; ring
      rw [e]; ring
    rw [key]
    refine ⟨Complex.ofReal_im _, ?_⟩
    rw [Complex.ofReal_re]
    have hd0 : 0 ≤ min x (1 - x) := le_min hx0 (by linarith)
    have main : 4 ≤ (‖∑ j ∈ Finset.range m, eK (x * (j : ℝ))‖ ^ 2 +
          ‖∑ j ∈ Finset.range m, eK (x' * (j : ℝ))‖ ^ 2) *
          (2 * Real.pi * (min x (1 - x) + 1 / (2 * (m : ℝ)))) ^ 2 := by
      rcases le_or_gt x (1 / 2) with hx | hx
      · have hd : min x (1 - x) = x := min_eq_left (by linarith)
        rw [hd]
        exact two_ptFF m hm x x' _ hx' (by rw [abs_of_nonneg hx0]; linarith)
          (by rw [abs_of_nonneg (by linarith)]; linarith)
      · have hd : min x (1 - x) = 1 - x := min_eq_right (by linarith)
        rw [hd]
        have p1 := D_periodFF m x (x - 1) (-1) (by push_cast; ring)
        have p2 := D_periodFF m x' (x' - 1) (-1) (by push_cast; ring)
        have t := two_ptFF m hm (x - 1) (x' - 1) (1 - x + 1 / (2 * (m : ℝ)))
          (by rw [hx']; ring) (abs_le.mpr ⟨by linarith, by linarith⟩)
          (abs_le.mpr ⟨by linarith, by linarith⟩)
        rw [p1, p2] at t
        exact t
    generalize min x (1 - x) = d at hd0 main ⊢
    generalize (‖∑ j ∈ Finset.range m, eK (x * (j : ℝ))‖ ^ 2 +
          ‖∑ j ∈ Finset.range m, eK (x' * (j : ℝ))‖ ^ 2) = S at main ⊢
    have hq : 0 < 1 + 2 * (m : ℝ) * d := by
      have := mul_nonneg hm0.le hd0; linarith
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have e : (2 * Real.pi * (d + 1 / (2 * (m : ℝ)))) ^ 2 * (m : ℝ) ^ 2 =
        Real.pi ^ 2 * (1 + 2 * (m : ℝ) * d) ^ 2 := by
      field_simp; ring
    calc 4 * (m : ℝ) ^ 2 ≤ (S * (2 * Real.pi * (d + 1 / (2 * (m : ℝ)))) ^ 2) * (m : ℝ) ^ 2 :=
          mul_le_mul_of_nonneg_right main (by positivity)
      _ = S * (Real.pi ^ 2 * (1 + 2 * (m : ℝ) * d) ^ 2) := by rw [mul_assoc, e]

private theorem eK_fract591M (x : ℝ) (h : ℤ) :
    eK (x * (h : ℝ)) = eK (Int.fract x * (h : ℝ)) := by
  have hx : x = Int.fract x + (⌊x⌋ : ℝ) := (Int.fract_add_floor x).symm
  calc
    eK (x * (h : ℝ)) = eK ((Int.fract x + (⌊x⌋ : ℝ)) * (h : ℝ)) := by rw [← hx]
    _ = eK (Int.fract x * (h : ℝ) + ((⌊x⌋ * h : ℤ) : ℝ)) := by
      congr 1
      push_cast
      ring
    _ = eK (Int.fract x * (h : ℝ)) := eK_add_intCast _ _

private theorem perH591M (H : ℕ) : ∃ aH bH : ℤ → ℂ, 1 ≤ H →
      (∀ h : ℤ, h ≠ 0 → |h| ≤ (H : ℤ) → ‖aH h‖ ≤ (4 * (16 * Real.pi ^ 2 / 3)) / |(h : ℝ)|) ∧
      (∀ h : ℤ, |h| ≤ (H : ℤ) → ‖bH h‖ ≤ (4 * (16 * Real.pi ^ 2 / 3)) / (H : ℝ)) ∧
      ∀ x : ℝ,
        (∑ h ∈ Finset.Icc (-(H : ℤ)) H, bH h * eK (x * h)).im = 0 ∧
        ‖((Int.fract x - 1 / 2) : ℂ) -
          ∑ h ∈ (Finset.Icc (-(H : ℤ)) H).filter (fun h => h ≠ 0),
            aH h * eK (x * h)‖ ≤
          (∑ h ∈ Finset.Icc (-(H : ℤ)) H, bH h * eK (x * h)).re := by
  by_cases hH : 1 ≤ H
  swap
  · exact ⟨0, 0, fun h => absurd h hH⟩
  have hpi := Real.pi_gt_three
  have hpos := Real.pi_pos
  obtain ⟨m, hmdef⟩ : ∃ m : ℕ, m = H / 2 + 1 := ⟨_, rfl⟩
  have hm : 1 ≤ m := by omega
  have h2 : 2 * (m - 1) ≤ H := by omega
  have h3 : m - 1 ≤ H := by omega
  have hHm : (H : ℝ) ≤ 2 * (m : ℝ) := by
    have : H ≤ 2 * m := by omega
    exact_mod_cast this
  have hHpos : (0 : ℝ) < H := by exact_mod_cast hH
  have hmpos : (0 : ℝ) < m := by exact_mod_cast hm
  obtain ⟨k, hk0, hksym, hkb, hK⟩ := jackson_kernel591 H m hm h2
  obtain ⟨hS0, hS⟩ := saw_approx591 H m hm k hk0 hksym hK
  obtain ⟨g, hg, hG⟩ := fejer_majorant591 H m hm h3
  have hBc : (0 : ℝ) ≤ 16 * Real.pi ^ 2 / 3 := by positivity
  refine ⟨fun h => (k h : ℂ) * (Complex.I / (2 * Real.pi * h)),
    fun h => ((16 * Real.pi ^ 2 / 3 : ℝ) : ℂ) * g h, fun _ => ⟨?_, ?_, ?_⟩⟩
  · intro h hh _
    have hhabs : (0 : ℝ) < |(h : ℝ)| := abs_pos.mpr (by exact_mod_cast hh)
    have hn : ‖(Complex.I / (2 * Real.pi * h) : ℂ)‖ = 1 / (2 * Real.pi * |(h : ℝ)|) := by
      have : (2 * (Real.pi : ℂ) * (h : ℂ)) = ((2 * Real.pi * (h : ℝ) : ℝ) : ℂ) := by push_cast; ring
      rw [norm_div, Complex.norm_I, this, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_mul,
        abs_two, abs_of_pos hpos]
    show ‖(k h : ℂ) * (Complex.I / (2 * Real.pi * h))‖ ≤ _
    rw [norm_mul, hn, Complex.norm_real, Real.norm_eq_abs]
    have h1 : |k h| * (1 / (2 * Real.pi * |(h : ℝ)|)) ≤ 8 * (1 / (2 * Real.pi * |(h : ℝ)|)) :=
      mul_le_mul_of_nonneg_right (hkb h) (by positivity)
    have h4 : 8 * (1 / (2 * Real.pi * |(h : ℝ)|)) = (4 / Real.pi) / |(h : ℝ)| := by
      field_simp; ring
    have h5 : 4 / Real.pi ≤ 4 * (16 * Real.pi ^ 2 / 3) := by
      have : 4 / Real.pi ≤ 2 := by rw [div_le_iff₀ hpos]; linarith
      nlinarith
    calc _ ≤ _ := h1
      _ = _ := h4
      _ ≤ _ := div_le_div_of_nonneg_right h5 hhabs.le
  · intro h _
    show ‖((16 * Real.pi ^ 2 / 3 : ℝ) : ℂ) * g h‖ ≤ _
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hBc]
    have h1 : (16 * Real.pi ^ 2 / 3) * ‖g h‖ ≤ (16 * Real.pi ^ 2 / 3) * (2 / (m : ℝ)) :=
      mul_le_mul_of_nonneg_left (hg h) hBc
    have h4 : (2 : ℝ) / m ≤ 4 / H := by
      rw [div_le_div_iff₀ hmpos hHpos]; linarith
    have h5 : (16 * Real.pi ^ 2 / 3) * (2 / (m : ℝ)) ≤ (16 * Real.pi ^ 2 / 3) * (4 / (H : ℝ)) :=
      mul_le_mul_of_nonneg_left h4 hBc
    calc _ ≤ _ := h1
      _ ≤ _ := h5
      _ = _ := by ring
  · intro x
    have e1 : ∑ h ∈ Finset.Icc (-(H : ℤ)) H,
        (((16 * Real.pi ^ 2 / 3 : ℝ) : ℂ) * g h) * eK (x * h) =
        ((16 * Real.pi ^ 2 / 3 : ℝ) : ℂ) *
          ∑ h ∈ Finset.Icc (-(H : ℤ)) H, g h * eK (Int.fract x * h) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun h _ => ?_
      rw [eK_fract591M, mul_assoc]
    have e2 : ∑ h ∈ (Finset.Icc (-(H : ℤ)) H).filter (fun h => h ≠ 0),
        (k h : ℂ) * (Complex.I / (2 * Real.pi * h)) * eK (x * h) =
        ∑ h ∈ (Finset.Icc (-(H : ℤ)) H).filter (fun h => h ≠ 0),
        (k h : ℂ) * (Complex.I / (2 * Real.pi * h)) * eK (Int.fract x * h) := by
      refine Finset.sum_congr rfl fun h _ => ?_
      rw [eK_fract591M]
    have key : ∀ y : ℝ, 0 ≤ y → y < 1 →
        ‖((y - 1 / 2 : ℝ) : ℂ) -
          ∑ h ∈ (Finset.Icc (-(H : ℤ)) H).filter (fun h => h ≠ 0),
            (k h : ℂ) * (Complex.I / (2 * Real.pi * h)) * eK (y * h)‖ ≤
          (64 / 3) / (1 + 2 * (m : ℝ) * min y (1 - y)) ^ 2 := by
      intro y hy0 hy1
      rcases eq_or_lt_of_le hy0 with hy | hy
      · subst hy
        have eK0 : ∀ h : ℤ, eK (0 * (h : ℝ)) = 1 := by intro h; simp [eK]
        rw [Finset.sum_congr rfl (fun h _ => by rw [eK0, mul_one]), hS0]
        have h7 : ((0 - 1 / 2 : ℝ) : ℂ) - 0 = ((-1 / 2 : ℝ) : ℂ) := by push_cast; ring
        have h8 : min (0 : ℝ) (1 - 0) = 0 := by norm_num
        rw [h7, Complex.norm_real, Real.norm_eq_abs, h8, abs_le]
        constructor <;> norm_num
      · have hu : 0 ≤ 2 * (m : ℝ) * min y (1 - y) :=
          mul_nonneg (by positivity) (le_min hy0 (by linarith))
        refine (hS y hy hy1).trans ?_
        exact div_le_div_of_nonneg_left (by norm_num) (by positivity)
          (pow_le_pow_right₀ (by linarith) (by norm_num))
    obtain ⟨hGi, hGr⟩ := hG (Int.fract x) (Int.fract_nonneg x) (Int.fract_lt_one x)
    have hk := key (Int.fract x) (Int.fract_nonneg x) (Int.fract_lt_one x)
    have hu : 0 ≤ 2 * (m : ℝ) * min (Int.fract x) (1 - Int.fract x) :=
      mul_nonneg (by positivity)
        (le_min (Int.fract_nonneg x) (by linarith [Int.fract_lt_one x]))
    beta_reduce
    push_cast at hk
    rw [e1, e2, Complex.im_ofReal_mul, Complex.re_ofReal_mul, hGi, mul_zero]
    refine ⟨rfl, hk.trans ?_⟩
    have h9 := mul_le_mul_of_nonneg_left hGr hBc
    refine le_trans (le_of_eq ?_) h9
    field_simp
    ring

private theorem song_lemma1_majorant591 :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ a b : ℕ → ℤ → ℂ, ∀ H : ℕ, 1 ≤ H →
      (∀ h : ℤ, h ≠ 0 → |h| ≤ (H : ℤ) → ‖a H h‖ ≤ C / |(h : ℝ)|) ∧
      (∀ h : ℤ, |h| ≤ (H : ℤ) → ‖b H h‖ ≤ C / (H : ℝ)) ∧
      ∀ x : ℝ,
        (∑ h ∈ Finset.Icc (-(H : ℤ)) H, b H h * eK (x * h)).im = 0 ∧
        ‖((Int.fract x - 1 / 2) : ℂ) -
          ∑ h ∈ (Finset.Icc (-(H : ℤ)) H).filter (fun h => h ≠ 0),
            a H h * eK (x * h)‖ ≤
          (∑ h ∈ Finset.Icc (-(H : ℤ)) H, b H h * eK (x * h)).re := by
  
  refine ⟨4 * (16 * Real.pi ^ 2 / 3), by positivity, ?_⟩
  choose a b hab using perH591M
  exact ⟨a, b, hab⟩

private theorem second_difference_bounds {f fp fpp : ℝ → ℝ} {a b lam x : ℝ}
    (hx : a ≤ x) (hx' : x + 2 ≤ b)
    (hf : ∀ t ∈ Set.Icc a b, HasDerivAt f (fp t) t ∧ HasDerivAt fp (fpp t) t ∧
      lam ≤ fpp t ∧ fpp t ≤ 8 * lam) :
    lam ≤ (f (x + 1 + 1) - f (x + 1)) - (f (x + 1) - f x) ∧
    (f (x + 1 + 1) - f (x + 1)) - (f (x + 1) - f x) ≤ 8 * lam := by
  let g (t : ℝ) := f (t + 1) - f t
  let gp (t : ℝ) := fp (t + 1) - fp t
  have hgd : ∀ t ∈ Set.Icc x (x + 1), HasDerivAt g (gp t) t := by
    intro t ht
    have h₁ := (hf t ⟨by linarith [ht.1], by linarith [ht.2]⟩).1
    have h₂ := (hf (t + 1) ⟨by linarith [ht.1], by linarith [ht.2]⟩).1
    have hcomp := h₂.comp t ((hasDerivAt_id t).add_const 1)
    have hc : HasDerivAt (fun u : ℝ => f (u + 1)) (fp (t + 1)) t := by
      simpa only [Function.comp_def, id_eq, mul_one] using hcomp
    exact hc.sub h₁
  obtain ⟨t, ht, htg⟩ := exists_hasDerivAt_eq_slope g gp (by linarith : x < x + 1)
    (fun t ht => (hgd t ht).continuousAt.continuousWithinAt)
    (fun t ht => hgd t (Set.Ioo_subset_Icc_self ht))
  have hf' (u : ℝ) (hu : u ∈ Set.Icc t (t + 1)) : HasDerivAt fp (fpp u) u :=
    (hf u ⟨by linarith [hu.1, ht.1], by linarith [hu.2, ht.2]⟩).2.1
  obtain ⟨s, hs, hsf⟩ := exists_hasDerivAt_eq_slope fp fpp (by linarith : t < t + 1)
    (fun u hu => (hf' u hu).continuousAt.continuousWithinAt)
    (fun u hu => hf' u (Set.Ioo_subset_Icc_self hu))
  have hb := (hf s ⟨by linarith [hs.1, ht.1], by linarith [hs.2, ht.2]⟩).2.2
  rw [add_sub_cancel_left, div_one] at htg hsf
  change fpp s = gp t at hsf
  change lam ≤ g (x + 1) - g x ∧ g (x + 1) - g x ≤ 8 * lam
  rwa [← htg, ← hsf]

private theorem sum_nonzero_signed (H : ℕ) (f : ℕ → ℝ) :
    ∑ k ∈ (Icc (-(H : ℤ)) H).erase 0, f k.natAbs = 2 * ∑ n ∈ Icc 1 H, f n := by
  let P := (Icc 1 H).image (fun n : ℕ => (n : ℤ))
  let M := (Icc 1 H).image (fun n : ℕ => -(n : ℤ))
  have hS : (Icc (-(H : ℤ)) H).erase 0 = P ∪ M := by
    ext k
    simp only [P, M, mem_erase, mem_Icc, mem_union, mem_image]
    constructor
    · rintro ⟨hk, hlo, hhi⟩
      by_cases hkp : 0 ≤ k
      · left
        refine ⟨k.toNat, ⟨?_, ?_⟩, Int.toNat_of_nonneg hkp⟩ <;> omega
      · right
        refine ⟨(-k).toNat, ⟨?_, ?_⟩, ?_⟩ <;> omega
    · rintro (⟨n, ⟨hn, hn'⟩, rfl⟩ | ⟨n, ⟨hn, hn'⟩, rfl⟩) <;> omega
  have hdisj : Disjoint P M := by
    rw [disjoint_left]
    intro k hk hm
    obtain ⟨n, hn, rfl⟩ := mem_image.mp hk
    obtain ⟨m, hm, he⟩ := mem_image.mp hm
    have := (mem_Icc.mp hn).1
    have := (mem_Icc.mp hm).1
    omega
  have hpos : ∑ k ∈ P, f k.natAbs = ∑ n ∈ Icc 1 H, f n := by
    rw [sum_image (fun n _ m _ h => by exact_mod_cast h)]
    simp
  have hneg : ∑ k ∈ M, f k.natAbs = ∑ n ∈ Icc 1 H, f n := by
    rw [sum_image (fun n _ m _ h => by omega)]
    simp
  rw [hS, sum_union hdisj, hpos, hneg, two_mul]

private theorem vaaler_window_bound {ι : Type*} (S : Finset ι) (x saw : ι → ℝ)
    (e : ℝ → ℂ) (H : ℕ) (a b : ℤ → ℂ) (K : ℝ) (hH : 1 ≤ H) (hK : 0 ≤ K)
    (ha : ∀ h ∈ (Icc (-(H : ℤ)) H).erase 0, ‖a h‖ ≤ K / (h.natAbs : ℝ))
    (hb : ∀ h ∈ Icc (-(H : ℤ)) H, ‖b h‖ ≤ K / H)
    (hm : ∀ i ∈ S,
      ‖(saw i : ℂ) - ∑ h ∈ (Icc (-(H : ℤ)) H).erase 0, a h * e (x i * h)‖ ≤
        (∑ h ∈ Icc (-(H : ℤ)) H, b h * e (x i * h)).re)
    (E : ℕ → ℝ)
    (hE : ∀ h ∈ (Icc (-(H : ℤ)) H).erase 0, ‖∑ i ∈ S, e (x i * h)‖ ≤ E h.natAbs)
    (hS0 : ‖∑ i ∈ S, e (x i * (0 : ℤ))‖ = S.card) :
    |∑ i ∈ S, saw i| ≤ K / H * S.card + 4 * ∑ n ∈ Icc 1 H, K / (n : ℝ) * E n := by
  let W := Icc (-(H : ℤ)) H
  let U := W.erase 0
  let P (i : ι) := ∑ h ∈ U, a h * e (x i * h)
  let B (i : ι) := ∑ h ∈ W, b h * e (x i * h)
  let F (h : ℤ) := ∑ i ∈ S, e (x i * h)
  have hzero : (0 : ℤ) ∈ W := mem_Icc.mpr (by constructor <;> omega)
  have hP : ∑ i ∈ S, P i = ∑ h ∈ U, a h * F h := by
    unfold P F
    simp_rw [mul_sum]
    exact sum_comm
  have hB : ∑ i ∈ S, B i = ∑ h ∈ W, b h * F h := by
    unfold B F
    simp_rw [mul_sum]
    exact sum_comm
  have hPbound : ‖∑ i ∈ S, P i‖ ≤ ∑ h ∈ U, K / (h.natAbs : ℝ) * E h.natAbs := by
    rw [hP]
    refine (norm_sum_le _ _).trans (sum_le_sum fun h hh => ?_)
    rw [norm_mul]
    exact mul_le_mul (ha h hh) (hE h hh) (norm_nonneg _)
      (div_nonneg hK (Nat.cast_nonneg _))
  have hBbound : (∑ i ∈ S, B i).re ≤ K / H * S.card + ∑ h ∈ U, K / (h.natAbs : ℝ) * E h.natAbs := by
    rw [hB]
    refine (Complex.re_le_norm _).trans ((norm_sum_le _ _).trans ?_)
    rw [← sum_erase_add _ _ hzero, add_comm]
    apply add_le_add
    · rw [norm_mul, show ‖F 0‖ = S.card from hS0]
      exact mul_le_mul_of_nonneg_right (hb 0 hzero) (Nat.cast_nonneg _)
    · apply sum_le_sum
      intro h hh
      have hhn := (mem_erase.mp hh).1
      have hmem := (mem_erase.mp hh).2
      have hhabs : h.natAbs ≤ H := by
        obtain ⟨hl, hr⟩ := mem_Icc.mp hmem
        omega
      have hhpos : (0 : ℝ) < h.natAbs := Nat.cast_pos.mpr (Int.natAbs_pos.mpr hhn)
      have hHpos : (0 : ℝ) < H := Nat.cast_pos.mpr hH
      have hb' : ‖b h‖ ≤ K / (h.natAbs : ℝ) := (hb h hmem).trans
        (div_le_div_of_nonneg_left hK hhpos (Nat.cast_le.mpr hhabs))
      rw [norm_mul]
      exact mul_le_mul hb' (hE h hh) (norm_nonneg _) (div_nonneg hK hhpos.le)
  have hmain : |∑ i ∈ S, saw i| ≤
      (∑ i ∈ S, B i).re + ‖∑ i ∈ S, P i‖ := by
    rw [← Real.norm_eq_abs, ← Complex.norm_real, Complex.ofReal_sum]
    have he : (∑ i ∈ S, (saw i : ℂ)) = (∑ i ∈ S, ((saw i : ℂ) - P i)) + ∑ i ∈ S, P i := by
      rw [sum_sub_distrib, sub_add_cancel]
    rw [he]
    refine (norm_add_le _ _).trans (add_le_add ?_ le_rfl)
    rw [Complex.re_sum]
    exact (norm_sum_le _ _).trans (sum_le_sum hm)
  apply hmain.trans
  have h := add_le_add hBbound hPbound
  have hn := sum_nonzero_signed H (fun n => K / (n : ℝ) * E n)
  change ∑ h ∈ U, K / (h.natAbs : ℝ) * E h.natAbs = _ at hn
  rw [hn] at h
  linarith


open LeanLab.BakerHarmanPintz1997.PortedVanDerCorput (eK vdC_second_derivative)

private theorem frequency_bound {f fp fpp : ℝ → ℝ} {lam : ℝ} {a b k : ℕ}
    (hlam : 0 < lam) (hab : a < b) (hk : 0 < k) (hkl : (k : ℝ) * lam ≤ 1)
    (hf : ∀ t ∈ Set.Icc (a : ℝ) b, HasDerivAt f (fp t) t ∧ HasDerivAt fp (fpp t) t ∧
      lam ≤ fpp t ∧ fpp t ≤ 8 * lam) :
    ‖∑ n ∈ Finset.Ioc a b, eK (f n * k)‖ ≤
      64 * ((b : ℝ) - a) * Real.sqrt (k * lam) + 9 / Real.sqrt (k * lam) := by
  have hab' : a ≤ b - 1 := by omega
  have hk0 : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hpos : 0 < (k : ℝ) * lam := mul_pos hk0 hlam
  have hdiff (n : ℕ) (hn : a < n) (hn' : n < b - 1) :=
    second_difference_bounds (x := (n : ℝ)) (by exact_mod_cast hn.le)
      (by exact_mod_cast (show n + 2 ≤ b by omega)) hf
  have hV := vdC_second_derivative (f := fun n : ℕ => f n * k) hab' hpos (by norm_num : (1 : ℝ) ≤ 8)
    (fun n hn hn' => by
      have hb := mul_le_mul_of_nonneg_right (hdiff n hn hn').1 hk0.le
      push_cast
      linarith)
    (fun n hn hn' => by
      have hb := mul_le_mul_of_nonneg_right (hdiff n hn hn').2 hk0.le
      push_cast
      linarith)
  have hB : b - 1 + 1 = b := by omega
  have hsplit : ∑ n ∈ Finset.Ioc a b, eK (f n * k) =
      (∑ n ∈ Finset.Ioc a (b - 1), eK (f n * k)) + eK (f b * k) := by
    simpa only [hB] using
      (Finset.sum_Ioc_succ_top (f := fun n : ℕ => eK (f n * k)) hab')
  have hz := Real.sqrt_pos.mpr hpos
  have hsmall : Real.sqrt (k * lam) ≤ 1 := (Real.sqrt_le_one).2 hkl
  have hwidth : ((b - 1 : ℕ) : ℝ) - a ≤ (b : ℝ) - a := by
    exact sub_le_sub_right (Nat.cast_le.mpr (Nat.sub_le b 1)) _
  have h8 : 8 * (8 * (((b - 1 : ℕ) : ℝ) - a) * Real.sqrt (k * lam) +
      1 / Real.sqrt (k * lam)) + 1 ≤
        64 * ((b : ℝ) - a) * Real.sqrt (k * lam) + 9 / Real.sqrt (k * lam) := by
    have hl := mul_le_mul_of_nonneg_right hwidth hz.le
    have h_one : 1 ≤ 1 / Real.sqrt (k * lam) := by
      rw [le_div_iff₀ hz, one_mul]
      exact hsmall
    calc
      _ = 64 * ((((b - 1 : ℕ) : ℝ) - a) * Real.sqrt (k * lam)) +
          (8 * (1 / Real.sqrt (k * lam)) + 1) := by ring
      _ ≤ 64 * (((b : ℝ) - a) * Real.sqrt (k * lam)) +
          (8 * (1 / Real.sqrt (k * lam)) + (1 / Real.sqrt (k * lam))) :=
        add_le_add (mul_le_mul_of_nonneg_left hl (by norm_num)) (add_le_add_right h_one _)
      _ = _ := by ring
  rw [hsplit]
  refine (norm_add_le _ _).trans ?_
  rw [LeanLab.BakerHarmanPintz1997.PortedVanDerCorput.eK_norm]
  exact (add_le_add hV le_rfl).trans h8

private theorem weighted_frequency_identity (K N lam : ℝ) (k : ℕ)
    (hL : 0 < lam) (hk : 0 < k) :
    K / (k : ℝ) * (64 * N * Real.sqrt (k * lam) + 9 / Real.sqrt (k * lam)) =
      (64 * K * N * Real.sqrt lam) * (1 / Real.sqrt k) +
        (9 * K / Real.sqrt lam) * (k : ℝ) ^ (-(3 / 2) : ℝ) := by
  have hk0 : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hsK := Real.sqrt_pos.mpr hk0
  have hsL := Real.sqrt_pos.mpr hL
  have he : (k : ℝ) * Real.sqrt k = (k : ℝ) ^ (3 / 2 : ℝ) := by
    rw [Real.sqrt_eq_rpow, show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num,
      Real.rpow_add hk0, Real.rpow_one]
  rw [Real.sqrt_mul hk0.le, Real.rpow_neg hk0.le, ← he]
  field_simp [hk0.ne', hsK.ne', hsL.ne']
  rw [Real.sq_sqrt hk0.le]
  ring

private theorem sum_inv_sqrt_le136 (K : ℕ) :
    ∑ n ∈ Icc 1 K, 1 / Real.sqrt n ≤ 2 * Real.sqrt K := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [sum_Icc_succ_top (by omega), Nat.cast_succ]
    have hK : (0 : ℝ) ≤ K := Nat.cast_nonneg K
    set a := Real.sqrt (K : ℝ)
    set b := Real.sqrt ((K : ℝ) + 1)
    have ha : 0 ≤ a := Real.sqrt_nonneg _
    have hb : 0 < b := Real.sqrt_pos.mpr (by linarith)
    have hab : a ≤ b := Real.sqrt_le_sqrt (by linarith)
    have ha2 : a ^ 2 = K := Real.sq_sqrt hK
    have hb2 : b ^ 2 = (K : ℝ) + 1 := Real.sq_sqrt (by linarith)
    have key : 1 / b ≤ 2 * (b - a) := by
      rw [div_le_iff₀ hb]
      nlinarith
    linarith

/-- LEAF: second derivative test for sawtooth sums, the step used per dyadic block in the
classical proof of the Voronoi bound cited on Halupczok page 337: Titchmarsh, The theory of the
Riemann zeta function, section 12.2 with Theorem 5.9, and Graham and Kolesnik, Van der Corput's
method of exponential sums, the second derivative test of chapter 2 combined with Vaaler's
trigonometric approximation of the sawtooth. If f is twice differentiable on a to b with
lam at most f'' at most 8 lam, then the sum over a below m at most b of fract of f m minus one
half is O of b minus a times lam to one third plus lam to minus one half, with an absolute
constant. Class HARD: a genuine exponential sum estimate, a printed textbook theorem. -/
theorem psi_second_derivative_test :
    ∃ C : ℝ, 0 < C ∧ ∀ (f f' f'' : ℝ → ℝ) (lam : ℝ) (a b : ℕ), 0 < lam →
      a ≤ b → (∀ t ∈ Set.Icc (a : ℝ) b, HasDerivAt f (f' t) t ∧ HasDerivAt f' (f'' t) t ∧
        lam ≤ f'' t ∧ f'' t ≤ 8 * lam) →
      |∑ m ∈ Ioc a b, (Int.fract (f m) - 1 / 2)| ≤
        C * (((b : ℝ) - a) * lam ^ (1 / 3 : ℝ) + lam ^ (-(1 / 2) : ℝ)) := by
  obtain ⟨K, hK, aC, bC, hmajorant⟩ :=
    song_lemma1_majorant591
  let Z : ℝ := ∑' n : ℕ, (n : ℝ) ^ (-(3 / 2) : ℝ)
  have hZ : 0 ≤ Z := tsum_nonneg fun _ => by positivity
  let C := 1 + 1025 * K + 36 * K * Z
  have hC : 1 ≤ C := by dsimp [C]; nlinarith
  refine ⟨C, by linarith, ?_⟩
  intro f fp fpp lam a b hlam hab hf
  let N := (b : ℝ) - a
  have hN : 0 ≤ N := sub_nonneg.mpr (Nat.cast_le.mpr hab)
  change |∑ n ∈ Finset.Ioc a b, (Int.fract (f n) - 1 / 2)| ≤
    C * (N * lam ^ (1 / 3 : ℝ) + lam ^ (-(1 / 2) : ℝ))
  rcases lt_or_eq_of_le hab with hab' | rfl
  · by_cases hlarge : 1 / 8 ≤ lam
    · have hsaw : |∑ n ∈ Finset.Ioc a b, (Int.fract (f n) - 1 / 2)| ≤ N / 2 := by
        refine (abs_sum_le_sum_abs _ _).trans ?_
        calc
          _ ≤ ∑ _n ∈ Finset.Ioc a b, (1 / 2 : ℝ) := sum_le_sum fun n _ =>
            LeanLab.Halupczok2012.Feed1122SawtoothSumBound.abs_sawtooth_le (f n)
          _ = _ := by rw [sum_const, nsmul_eq_mul, Nat.card_Ioc, Nat.cast_sub hab]; dsimp [N]; ring
      have hhalf : (1 / 2 : ℝ) ≤ lam ^ (1 / 3 : ℝ) := by
        have hp := Real.rpow_le_rpow (by norm_num : (0 : ℝ) ≤ 1 / 8) hlarge
          (by norm_num : (0 : ℝ) ≤ 1 / 3)
        norm_num at hp ⊢
        exact hp
      calc
        _ ≤ N / 2 := hsaw
        _ ≤ N * lam ^ (1 / 3 : ℝ) := by linarith [mul_le_mul_of_nonneg_left hhalf hN]
        _ ≤ N * lam ^ (1 / 3 : ℝ) + lam ^ (-(1 / 2) : ℝ) :=
          le_add_of_nonneg_right (Real.rpow_nonneg hlam.le _)
        _ ≤ _ := le_mul_of_one_le_left (by positivity) hC
    · have hsmall : lam ≤ 1 / 8 := (lt_of_not_ge hlarge).le
      have hLamOne : lam ≤ 1 := by linarith
      let t := lam ^ (-(1 / 3) : ℝ)
      have ht : 0 < t := Real.rpow_pos_of_pos hlam _
      have ht1 : 1 ≤ t := by
        have hp := Real.rpow_le_rpow_of_nonpos hlam hLamOne (by norm_num : -(1 / 3 : ℝ) ≤ 0)
        simpa only [Real.one_rpow] using hp
      let H := ⌈t⌉₊
      have hH : 1 ≤ H := Nat.ceil_pos.mpr ht
      have hHR : 0 < (H : ℝ) := Nat.cast_pos.mpr hH
      have hHt : t ≤ (H : ℝ) := Nat.le_ceil t
      have hH2 : (H : ℝ) ≤ 2 * t := by linarith [Nat.ceil_lt_add_one ht.le]
      have hcut : (H : ℝ) * lam ≤ 2 * lam ^ (2 / 3 : ℝ) := by
        calc
          _ ≤ (2 * t) * lam := mul_le_mul_of_nonneg_right hH2 hlam.le
          _ = 2 * (lam ^ (-(1 / 3) : ℝ) * lam ^ (1 : ℝ)) := by
            simp only [t, Real.rpow_one, mul_assoc]
          _ = _ := by
            rw [← Real.rpow_add hlam, show (-(1 / 3) + 1 : ℝ) = 2 / 3 by norm_num]
      have hcut1 : (H : ℝ) * lam ≤ 1 := by
        have hp := Real.rpow_le_rpow hlam.le hsmall (by norm_num : (0 : ℝ) ≤ 2 / 3)
        norm_num at hp
        linarith
      have hsqrt : Real.sqrt lam * Real.sqrt H ≤ 2 * lam ^ (1 / 3 : ℝ) := by
        rw [← Real.sqrt_mul hlam.le, mul_comm lam (H : ℝ)]
        refine (Real.sqrt_le_sqrt hcut).trans ?_
        rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2),
          Real.sqrt_eq_rpow (lam ^ (2 / 3 : ℝ)), ← Real.rpow_mul hlam.le]
        rw [show (2 / 3 * (1 / 2) : ℝ) = 1 / 3 by norm_num]
        have hs2 : Real.sqrt 2 ≤ (2 : ℝ) := (Real.sqrt_le_left (by norm_num)).2 (by norm_num)
        gcongr
      have hHinv : 1 / (H : ℝ) ≤ lam ^ (1 / 3 : ℝ) := by
        calc
          _ ≤ 1 / t := div_le_div_of_nonneg_left (by norm_num) ht hHt
          _ = _ := by
            dsimp [t]
            rw [Real.rpow_neg hlam.le, one_div, inv_inv]
      let E (k : ℕ) := 64 * N * Real.sqrt ((k : ℝ) * lam) + 9 / Real.sqrt ((k : ℝ) * lam)
      have hE (j : ℤ) (hj : j ∈ (Icc (-(H : ℤ)) H).erase 0) :
          ‖∑ n ∈ Ioc a b, eK (f n * j)‖ ≤ E j.natAbs := by
        obtain ⟨hj0, hjm⟩ := mem_erase.mp hj
        have hjH : j.natAbs ≤ H := by have := mem_Icc.mp hjm; omega
        have hjk : (j.natAbs : ℝ) ≤ H := Nat.cast_le.mpr hjH
        have hk := frequency_bound hlam hab' (Int.natAbs_pos.mpr hj0)
          ((mul_le_mul_of_nonneg_right hjk hlam.le).trans hcut1) hf
        rcases le_total 0 j with hjp | hjn
        · have hcast : (j.natAbs : ℝ) = (j : ℝ) := by
            rw [← Int.cast_natCast, Int.natCast_natAbs, abs_of_nonneg hjp]
          simpa only [E, N, hcast] using hk
        · have he : ∑ n ∈ Ioc a b, eK (f n * j) =
              (starRingEnd ℂ) (∑ n ∈ Ioc a b, eK (f n * (j.natAbs : ℝ))) := by
            rw [map_sum]
            apply sum_congr rfl
            intro n _
            have hj' : (j : ℝ) = -(j.natAbs : ℝ) := by
              exact_mod_cast (Int.eq_neg_natAbs_of_nonpos hjn)
            rw [hj', mul_neg, LeanLab.BakerHarmanPintz1997.PortedVanDerCorput.eK_neg]
          rw [he, Complex.norm_conj]
          exact hk
      obtain ⟨haC, hbC, hm⟩ := hmajorant H hH
      have ha (j : ℤ) (hj : j ∈ (Icc (-(H : ℤ)) H).erase 0) :
          ‖aC H j‖ ≤ K / (j.natAbs : ℝ) := by
        obtain ⟨hj0, hjm⟩ := mem_erase.mp hj
        rw [Nat.cast_natAbs, Int.cast_abs]
        exact haC j hj0 (abs_le.mpr (mem_Icc.mp hjm))
      have hb (j : ℤ) (hj : j ∈ Icc (-(H : ℤ)) H) : ‖bC H j‖ ≤ K / H :=
        hbC j (abs_le.mpr (mem_Icc.mp hj))
      have hf0 : ‖∑ n ∈ Ioc a b, eK (f n * (0 : ℤ))‖ = (Ioc a b).card := by
        simp [eK, sum_const, nsmul_eq_mul]
      have hMaj := vaaler_window_bound (Ioc a b) (fun n : ℕ => f n)
        (fun n : ℕ => Int.fract (f n) - 1 / 2) eK H (aC H) (bC H) K hH hK ha hb
        (fun n _ => by
          have hh := (hm (f n)).2
          push_cast at hh ⊢
          simpa only [Finset.filter_ne'] using hh)
        E hE hf0
      rw [Nat.card_Ioc, Nat.cast_sub hab] at hMaj
      have hS : (∑ n ∈ Icc 1 H, K / (n : ℝ) * E n) ≤
          256 * K * N * lam ^ (1 / 3 : ℝ) + 9 * K / Real.sqrt lam * Z := by
        simp_rw [E]
        calc
          _ = (64 * K * N * Real.sqrt lam) * (∑ n ∈ Icc 1 H, 1 / Real.sqrt n) +
              (9 * K / Real.sqrt lam) * (∑ n ∈ Icc 1 H, (n : ℝ) ^ (-(3 / 2) : ℝ)) := by
            rw [mul_sum, mul_sum, ← sum_add_distrib]
            exact sum_congr rfl fun n hn => weighted_frequency_identity K N lam n hlam (mem_Icc.mp hn).1
          _ ≤ (64 * K * N * Real.sqrt lam) * (2 * Real.sqrt H) + (9 * K / Real.sqrt lam) * Z := by
            apply add_le_add
            · exact mul_le_mul_of_nonneg_left (sum_inv_sqrt_le136 H) (by positivity)
            · apply mul_le_mul_of_nonneg_left _ (by positivity)
              exact ((Real.summable_nat_rpow (p := (-(3 / 2) : ℝ))).mpr (by norm_num)).sum_le_tsum
                (Icc 1 H) (fun _ _ => by positivity)
          _ ≤ _ := by
            have he := mul_le_mul_of_nonneg_left hsqrt (show 0 ≤ 128 * K * N by positivity)
            linarith
      have hzero : K / (H : ℝ) * N ≤ K * N * lam ^ (1 / 3 : ℝ) := by
        calc
          _ = (K * N) * (1 / (H : ℝ)) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left hHinv (mul_nonneg hK hN)
      have hdiv : 1 / Real.sqrt lam = lam ^ (-(1 / 2) : ℝ) := by
        rw [Real.sqrt_eq_rpow, Real.rpow_neg hlam.le, one_div]
      have hsum := add_le_add hzero (mul_le_mul_of_nonneg_left hS (by norm_num : (0 : ℝ) ≤ 4))
      have hzterm : 9 * K / Real.sqrt lam * Z = 9 * K * Z * lam ^ (-(1 / 2) : ℝ) := by
        rw [← hdiv]
        ring
      rw [hzterm] at hsum
      refine hMaj.trans (hsum.trans ?_)
      dsimp only [C]
      have hh' : 0 ≤ lam ^ (-(1 / 2) : ℝ) := Real.rpow_nonneg hlam.le _
      have ht' : 0 ≤ N * lam ^ (1 / 3 : ℝ) := by positivity
      nlinarith [mul_nonneg hZ hK, mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 36)
        (mul_nonneg hK hZ)) ht', mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 1025) hK) hh']
  · rw [Finset.Ioc_self, Finset.sum_empty, abs_zero]
    dsimp [N]
    positivity

/-- Per dyadic block bound: for a block a below m at most b with floor of x to one third at most
a, b at most 2a and b at most root x, the sawtooth sum of x over m is at most 3C times x to one
third. Proved from the leaf with f of t equal to x over t, f'' of t equal to 2x over t cubed and
lam equal to x over 4 a cubed: a times lam to one third is x over 4 to one third, and
lam to minus one half is at most 2 x to one third since a squared is at most x. -/
theorem block_sawtooth_bound :
    ∃ C X0 : ℝ, 0 < C ∧ ∀ x : ℝ, X0 ≤ x → ∀ a b : ℕ,
      ⌊x ^ (1 / 3 : ℝ)⌋₊ ≤ a → b ≤ 2 * a → b ≤ ⌊Real.sqrt x⌋₊ →
        |∑ m ∈ Ioc a b, (Int.fract (x / m) - 1 / 2)| ≤ C * x ^ (1 / 3 : ℝ) := by
  obtain ⟨C, hC, hT⟩ := psi_second_derivative_test
  refine ⟨3 * C, 1, by positivity, fun x hx a b ha hb hbN => ?_⟩
  rcases le_or_gt b a with hab | hab
  · have : Ioc a b = ∅ := Finset.Ioc_eq_empty (by omega)
    rw [this, sum_empty, abs_zero]; positivity
  have ha1 : 1 ≤ a := by omega
  have hapos : (0 : ℝ) < a := by exact_mod_cast ha1
  have hx0 : 0 < x := by linarith
  set lam : ℝ := x / (4 * (a : ℝ) ^ 3) with hlam
  have hlampos : 0 < lam := by positivity
  have hderiv : ∀ t ∈ Set.Icc (a : ℝ) b,
      HasDerivAt (fun t => x / t) (-x * (t ^ 2)⁻¹) t ∧
      HasDerivAt (fun t => -x * (t ^ 2)⁻¹) (2 * x / t ^ 3) t ∧
      lam ≤ 2 * x / t ^ 3 ∧ 2 * x / t ^ 3 ≤ 8 * lam := by
    intro t ht
    have ht0 : 0 < t := lt_of_lt_of_le hapos ht.1
    have htb : t ≤ 2 * a := ht.2.trans (by exact_mod_cast hb)
    refine ⟨?_, ?_, ?_, ?_⟩
    · have h := (hasDerivAt_inv ht0.ne').const_mul x
      convert h using 1
      · ext s; simp [div_eq_mul_inv]
      · ring
    · have h := ((hasDerivAt_pow 2 t).inv (by positivity)).const_mul (-x)
      convert h using 1
      field_simp
      ring
    · rw [hlam, div_le_div_iff₀ (by positivity) (by positivity)]
      have : t ^ 3 ≤ (2 * a) ^ 3 := pow_le_pow_left₀ ht0.le htb 3
      nlinarith
    · rw [hlam, div_le_iff₀ (by positivity)]
      have : (a : ℝ) ^ 3 ≤ t ^ 3 := pow_le_pow_left₀ hapos.le ht.1 3
      field_simp
      nlinarith
  have hmain := hT (fun t => x / t) (fun t => -x * (t ^ 2)⁻¹) (fun t => 2 * x / t ^ 3) lam a b
    hlampos hab.le hderiv
  -- first term
  have hba : ((b : ℝ) - a) ≤ a := by
    have : (b : ℝ) ≤ 2 * a := by exact_mod_cast hb
    linarith
  have h1 : (a : ℝ) * lam ^ (1 / 3 : ℝ) ≤ x ^ (1 / 3 : ℝ) := by
    have e : (a : ℝ) * lam ^ (1 / 3 : ℝ) = (x / 4) ^ (1 / 3 : ℝ) := by
      have : (a : ℝ) = ((a : ℝ) ^ 3) ^ (1 / 3 : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hapos.le]; norm_num
      rw [this, ← Real.mul_rpow (by positivity) hlampos.le, hlam]
      congr 1
      field_simp
    rw [e]
    exact Real.rpow_le_rpow (by positivity) (by linarith) (by norm_num)
  have hfirst : ((b : ℝ) - a) * lam ^ (1 / 3 : ℝ) ≤ x ^ (1 / 3 : ℝ) :=
    (mul_le_mul_of_nonneg_right hba (by positivity)).trans h1
  -- second term
  have hasq : (a : ℝ) ≤ Real.sqrt x := by
    have h1 : (a : ℝ) < b := by exact_mod_cast hab
    have h2 : (b : ℝ) ≤ Real.sqrt x :=
      (Nat.cast_le.mpr hbN).trans (Nat.floor_le (Real.sqrt_nonneg x))
    linarith
  have ha2 : (a : ℝ) ^ 2 ≤ x := by
    have := pow_le_pow_left₀ hapos.le hasq 2
    rwa [Real.sq_sqrt hx0.le] at this
  have hsecond : lam ^ (-(1 / 2) : ℝ) ≤ 2 * x ^ (1 / 3 : ℝ) := by
    have hinv : lam ^ (-(1 / 2) : ℝ) = (4 * (a : ℝ) ^ 3 / x) ^ (1 / 2 : ℝ) := by
      rw [Real.rpow_neg hlampos.le, ← Real.inv_rpow hlampos.le, hlam, inv_div]
    rw [hinv]
    have hle : 4 * (a : ℝ) ^ 3 / x ≤ (2 * x ^ (1 / 3 : ℝ)) ^ 2 := by
      rw [div_le_iff₀ hx0]
      have hx13 : 1 ≤ x ^ (1 / 3 : ℝ) := Real.one_le_rpow (by linarith) (by norm_num)
      have hcube : (x ^ (1 / 3 : ℝ)) ^ 3 = x := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hx0.le]; norm_num
      -- a^3 ≤ x * a ≤ x * sqrt x ≤ x * x^(2/3)?  use a^6 ≤ x^3 ≤ x^4 ... via squares
      have ha6 : ((a : ℝ) ^ 3) ^ 2 ≤ (x * (x ^ (1 / 3 : ℝ)) ^ 2) ^ 2 := by
        have : ((a : ℝ) ^ 3) ^ 2 = ((a : ℝ) ^ 2) ^ 3 := by ring
        rw [this]
        have h3 : ((a : ℝ) ^ 2) ^ 3 ≤ x ^ 3 := pow_le_pow_left₀ (by positivity) ha2 3
        have : x ^ 3 ≤ (x * (x ^ (1 / 3 : ℝ)) ^ 2) ^ 2 := by
          have : (x * (x ^ (1 / 3 : ℝ)) ^ 2) ^ 2 = x ^ 3 * x ^ (1 / 3 : ℝ) := by
            calc (x * (x ^ (1 / 3 : ℝ)) ^ 2) ^ 2 = x ^ 2 * ((x ^ (1 / 3 : ℝ)) ^ 3 * x ^ (1 / 3 : ℝ)) := by ring
              _ = _ := by rw [hcube]; ring
          rw [this]
          nlinarith [pow_pos hx0 3]
        linarith
      have := (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by norm_num : (2:ℕ) ≠ 0)).mp ha6
      nlinarith
    calc (4 * (a : ℝ) ^ 3 / x) ^ (1 / 2 : ℝ) ≤ ((2 * x ^ (1 / 3 : ℝ)) ^ 2) ^ (1 / 2 : ℝ) :=
          Real.rpow_le_rpow (by positivity) hle (by norm_num)
      _ = 2 * x ^ (1 / 3 : ℝ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
  calc _ ≤ _ := hmain
    _ ≤ C * (x ^ (1 / 3 : ℝ) + 2 * x ^ (1 / 3 : ℝ)) := by gcongr
    _ = 3 * C * x ^ (1 / 3 : ℝ) := by ring

/-- Dyadic decomposition: if the block bound holds at level x, then a range a below m at most
N with N at most 2 to the k times a, a at least floor of x to one third, and a at least one,
splits into at most k dyadic blocks, so its sawtooth sum is at most k times the block bound. -/
theorem dyadic_sum_bound (x B : ℝ) (N : ℕ)
    (hblock : ∀ a b : ℕ, ⌊x ^ (1 / 3 : ℝ)⌋₊ ≤ a → b ≤ 2 * a → b ≤ N →
        |∑ m ∈ Ioc a b, (Int.fract (x / m) - 1 / 2)| ≤ B) (hB : 0 ≤ B) :
    ∀ k : ℕ, ∀ a : ℕ, ⌊x ^ (1 / 3 : ℝ)⌋₊ ≤ a → 1 ≤ a → N ≤ 2 ^ k * a →
      |∑ m ∈ Ioc a N, (Int.fract (x / m) - 1 / 2)| ≤ k * B := by
  intro k
  induction k with
  | zero =>
    intro a _ _ hN
    have : Ioc a N = ∅ := Finset.Ioc_eq_empty (by simp at hN; omega)
    simp [this]
  | succ k ih =>
    intro a ha0 ha1 hN
    by_cases h2 : N ≤ 2 * a
    · have := hblock a N ha0 h2 le_rfl
      push_cast
      nlinarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
    · rw [not_le] at h2
      have hsplit : Ioc a N = Ioc a (2 * a) ∪ Ioc (2 * a) N :=
        (Finset.Ioc_union_Ioc_eq_Ioc (by omega) (by omega)).symm
      have hdisj : Disjoint (Ioc a (2 * a)) (Ioc (2 * a) N) :=
        Finset.Ioc_disjoint_Ioc_of_le le_rfl
      rw [hsplit, Finset.sum_union hdisj]
      have h1 := hblock a (2 * a) ha0 le_rfl h2.le
      have h3 := ih (2 * a) (by omega) (by omega) (by rw [pow_succ] at hN; linarith)
      push_cast
      calc
        _ ≤ _ := abs_add_le _ _
        _ ≤ B + k * B := add_le_add h1 h3
        _ = (k + 1) * B := by ring

/-- Counting the dyadic blocks: Nat.log 2 N is at most log x over log 2 when N is at most x and x is at least 1. -/
theorem natLog_le_log (x : ℝ) (N : ℕ) (hx : 1 ≤ x) (hN : (N : ℝ) ≤ x) :
    (Nat.log 2 N : ℝ) * Real.log 2 ≤ Real.log x := by
  rcases Nat.eq_zero_or_pos N with h0 | hpos
  · subst h0
    simp only [Nat.log_zero_right, CharP.cast_eq_zero, zero_mul]
    exact Real.log_nonneg hx
  · have hp : 2 ^ Nat.log 2 N ≤ N := Nat.pow_log_le_self 2 hpos.ne'
    have hp' : ((2 : ℝ) ^ Nat.log 2 N) ≤ x := by
      exact le_trans (by exact_mod_cast hp) hN
    rw [← Real.log_pow]
    exact Real.log_le_log (by positivity) hp'

/-- The tail sawtooth bound, assembled from the proved block bound by the proved dyadic decomposition
and block counting. Statement identical to `tail_sawtooth_bound`. -/
theorem tail_sawtooth_bound_of_leaves :
    ∃ C X0 : ℝ, 0 < C ∧ ∀ x : ℝ, X0 ≤ x →
      |∑ m ∈ (Icc 1 ⌊Real.sqrt x⌋₊).filter (fun m => ⌊x ^ (1 / 3 : ℝ)⌋₊ < m),
          (Int.fract (x / m) - 1 / 2)| ≤
        C * x ^ (1 / 3 : ℝ) * Real.log x := by
  obtain ⟨C, X0, hC, hT⟩ := block_sawtooth_bound
  refine ⟨3 * C, max X0 3, by positivity, fun x hx => ?_⟩
  have hx3 : (3 : ℝ) ≤ x := (le_max_right _ _).trans hx
  have hx0 : 0 ≤ x := by linarith
  have hlog : 1 ≤ Real.log x := by
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos 1)
      ((Real.exp_one_lt_d9.le.trans (by norm_num)).trans hx3)
  set a0 := ⌊x ^ (1 / 3 : ℝ)⌋₊ with ha0def
  set N := ⌊Real.sqrt x⌋₊ with hNdef
  have hp : 0 ≤ x ^ (1 / 3 : ℝ) := by positivity
  have ha1 : 1 ≤ a0 := by
    rw [ha0def, Nat.one_le_floor_iff]
    exact Real.one_le_rpow (by linarith) (by norm_num)
  have hfilt : (Icc 1 N).filter (fun m => a0 < m) = Ioc a0 N := by
    ext m
    simp only [mem_filter, mem_Icc, mem_Ioc]
    omega
  rw [hfilt]
  set k := Nat.log 2 N + 1 with hk
  have hNk : N ≤ 2 ^ k * a0 := by
    have := (Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) N).le
    calc N ≤ 2 ^ k := this
      _ = 2 ^ k * 1 := by ring
      _ ≤ 2 ^ k * a0 := Nat.mul_le_mul_left _ ha1
  have hB : 0 ≤ C * x ^ (1 / 3 : ℝ) := by positivity
  have hD := dyadic_sum_bound x (C * x ^ (1 / 3 : ℝ)) N
    (fun a b h1 h2 h3 => hT x ((le_max_left _ _).trans hx) a b h1 h2 h3) hB k a0 le_rfl ha1 hNk
  have hNx : (N : ℝ) ≤ x := by
    have h1 : (N : ℝ) ≤ Real.sqrt x := Nat.floor_le (Real.sqrt_nonneg x)
    have h2 : Real.sqrt x ≤ x := by
      rw [Real.sqrt_le_left (by linarith)]
      nlinarith
    linarith
  have hL := natLog_le_log x N (by linarith) hNx
  have hlog2 : (0.69 : ℝ) < Real.log 2 := by
    have := Real.log_two_gt_d9
    linarith
  have hkle : (k : ℝ) ≤ 3 * Real.log x := by
    rw [hk]
    push_cast
    have : (Nat.log 2 N : ℝ) ≤ 2 * Real.log x := by
      nlinarith [(Nat.cast_nonneg (Nat.log 2 N) : (0 : ℝ) ≤ _)]
    linarith
  calc
    _ ≤ (k : ℝ) * (C * x ^ (1 / 3 : ℝ)) := hD
    _ ≤ (3 * Real.log x) * (C * x ^ (1 / 3 : ℝ)) := mul_le_mul_of_nonneg_right hkle hB
    _ = 3 * C * x ^ (1 / 3 : ℝ) * Real.log x := by ring

end LeanLab.Halupczok2012.Feed1122SawtoothSumBoundS136Dyadic

#print axioms LeanLab.Halupczok2012.Feed1122SawtoothSumBoundS136Dyadic.block_sawtooth_bound
#print axioms LeanLab.Halupczok2012.Feed1122SawtoothSumBoundS136Dyadic.dyadic_sum_bound
#print axioms LeanLab.Halupczok2012.Feed1122SawtoothSumBoundS136Dyadic.natLog_le_log
#print axioms LeanLab.Halupczok2012.Feed1122SawtoothSumBoundS136Dyadic.tail_sawtooth_bound_of_leaves
