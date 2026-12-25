import LeanLab.ExceptionalSet.Feed1122_high_j1_off_lattice_block_small

/-!
Burst burst-20261122, session S133, wave 13, proving the HARD leaves. Split of `feed1122_high_j1_theorem2_block` and `feed1122_high_j1_parity_removal` of `Feed1122_high_j1_off_lattice_block_small.lean`.

Source: P0082, J. Brüdern and A. Perelli, Goldbach numbers in sparse sequences, Ann. Inst.
Fourier 48 (1998), section 7 page 370, the proof of Lemma 9, displays 40 and 41, and
Theorem 2 on page 354 with its proof from Karacuba's Lemma 10 on page 370.

Every split theorem below has the statement of its parent verbatim, checked by `type_of%`, and
its proof uses only these new leaves:
* `leaf_parity_detector_S133hj1b`, MEDIUM: display 40 in majorant form, a statement about one real
  variable. The indicator of `[x]` even has a trigonometric approximant of period `2` and degree
  `H` with bounded coefficients, whose error is majorized by a real trigonometric polynomial of
  period `1` with mean at most `C/H`. Selberg's polynomials give it with `C = 2`, Vaaler, Bull.
  Amer. Math. Soc. 12 (1985), Theorem 6; Montgomery, Ten Lectures, chapter 1.
* `leaf_theorem2_subblock_S133hj1b`, HARD, cited: Theorem 2 of page 354 for the plain sum over any
  sub-interval of `(N/2, N]`, with no `δ`, `κ` or `ℰ` in it. The library form `U1539.Theorem2`
  covers only `[N, 2N]`, and `U1539.Lemma10` only `(N, 2N]`.
Everything else is proved here: the expansion of the parity condition, the truncation at
`H = ⌈ℰ⌉`, the coverage of the integer frequencies `1 ≤ k ≤ H` and of the shifts by Theorem 2,
and the absorption of every constant into `ℰ^(-5/6)` or `ℰ^(-2)`. A leaf not used by a split
of this file is still stated once, so that every branch of this wave carries the same two
leaves under its own suffix.

AI wrote the Lean code. Binary Goldbach is open.
-/

namespace LeanLab.ExceptionalSet.Decomp553d

open Real Finset
open LeanLab.ExceptionalSet.U1539 (nu calE majorArcs eC)
open LeanLab.ExceptionalSet.BrudernPerelli1998 (F)
open LeanLab.ExceptionalSet.UpJ200.Decomp539a
open LeanLab.ExceptionalSet.Decomp553a

/-! #### The periodic majorant of Song 2020 Lemma 1 (Graham-Kolesnik), inlined

The material below is the proof of `LeanLab.Song2020.Repair591FourierMajorant`: a trigonometric
majorant for the sawtooth, Vaaler's construction as recorded by Song, arXiv 2012.06322, page 3,
citing Graham and Kolesnik. It is reproduced here, unchanged apart from names, so that this file
does not need that import. The last statement `song_majorant_pair_hj1b` is the form used below.
-/

private theorem norm_eC591G (x : ℝ) : ‖eC x‖ = 1 := by
  unfold eC
  have h : (2 * Real.pi * Complex.I * x : ℂ) = ((2 * Real.pi * x : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [h, Complex.norm_exp_ofReal_mul_I]

private theorem geom_sum_eC591G (m : ℕ) (t : ℝ) :
    (∑ j ∈ Finset.range m, eC (t * (j : ℝ))) * (eC t - 1) = eC (t * (m : ℝ)) - 1 := by
  induction m with
  | zero => simp [eC]
  | succ n ih =>
    rw [Finset.sum_range_succ, add_mul, ih]
    have h : eC (t * ((n + 1 : ℕ) : ℝ)) = eC (t * (n : ℝ)) * eC t := by
      unfold eC
      rw [← Complex.exp_add]
      congr 1
      push_cast; ring
    rw [h]; ring

private theorem norm_eC_sub_one591G (t : ℝ) : ‖eC t - 1‖ = 2 * |Real.sin (Real.pi * t)| := by
  unfold eC
  have h : (2 * Real.pi * Complex.I * t : ℂ) = Complex.I * ((2 * Real.pi * t : ℝ) : ℂ) := by
    push_cast; ring
  rw [h, Complex.norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs, abs_mul]
  have h2 : 2 * Real.pi * t / 2 = Real.pi * t := by ring
  rw [h2]; simp

/-- A1. Geometric sum bounds for the Dirichlet type sum. -/
private theorem geom_sum_bounds591 (m : ℕ) (t : ℝ) (ht0 : 0 < t) (ht1 : t < 1) :
    ‖∑ j ∈ Finset.range m, eC (t * (j : ℝ))‖ ≤ (m : ℝ) ∧
    ‖∑ j ∈ Finset.range m, eC (t * (j : ℝ))‖ * (4 * min t (1 - t)) ≤ 2 := by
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
  · calc ‖∑ j ∈ Finset.range m, eC (t * (j : ℝ))‖
        ≤ ∑ j ∈ Finset.range m, ‖eC (t * (j : ℝ))‖ := norm_sum_le _ _
      _ = (m : ℝ) := by simp [norm_eC591G]
  · have hg := congrArg norm (geom_sum_eC591G m t)
    rw [norm_mul, norm_eC_sub_one591G] at hg
    have hle : ‖eC (t * (m : ℝ)) - 1‖ ≤ 2 := by
      calc ‖eC (t * (m : ℝ)) - 1‖ ≤ ‖eC (t * (m : ℝ))‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
        _ = 2 := by rw [norm_eC591G]; norm_num
    have habs : 4 * min t (1 - t) ≤ 2 * |Real.sin (Real.pi * t)| := by
      have := le_abs_self (Real.sin (Real.pi * t))
      linarith
    calc ‖∑ j ∈ Finset.range m, eC (t * (j : ℝ))‖ * (4 * min t (1 - t))
        ≤ ‖∑ j ∈ Finset.range m, eC (t * (j : ℝ))‖ * (2 * |Real.sin (Real.pi * t)|) :=
          mul_le_mul_of_nonneg_left habs (norm_nonneg _)
      _ ≤ 2 := by rw [hg]; exact hle

private theorem eC_add591J (x y : ℝ) : eC (x + y) = eC x * eC y := by
  unfold eC
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

private theorem eC_conj591J (x : ℝ) : (starRingEnd ℂ) (eC x) = eC (-x) := by
  unfold eC
  rw [← Complex.exp_conj]
  congr 1
  have h2 : (starRingEnd ℂ) (2 : ℂ) = 2 := by
    rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_cast, Complex.conj_ofReal]
  simp [Complex.conj_ofReal, h2]

private theorem norm_pow_four591J (z : ℂ) :
    ((‖z‖ ^ 4 : ℝ) : ℂ) = (starRingEnd ℂ) z * ((starRingEnd ℂ) z * (z * z)) := by
  have h : z * (starRingEnd ℂ) z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have h2 : ((‖z‖ ^ 4 : ℝ) : ℂ) = ((‖z‖ ^ 2 : ℝ) : ℂ) ^ 2 := by
    push_cast; ring
  rw [h2, ← h]; ring

private theorem expand591J (m : ℕ) (t : ℝ) :
    ((‖∑ j ∈ Finset.range m, eC (t * (j : ℝ))‖ ^ 4 : ℝ) : ℂ) =
      ∑ q ∈ Finset.range m ×ˢ Finset.range m ×ˢ Finset.range m ×ˢ Finset.range m,
        eC (t * (((q.1 : ℤ) + q.2.1 - q.2.2.1 - q.2.2.2 : ℤ) : ℝ)) := by
  rw [norm_pow_four591J]
  simp only [Finset.sum_product, map_sum]
  simp only [Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
    Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_
  simp only [eC_conj591J, ← eC_add591J]
  congr 1
  push_cast
  ring

private theorem count591J (H m : ℕ) (hm : 1 ≤ m) (hH : 2 * (m - 1) ≤ H) :
    ∃ N : ℤ → ℕ, (m : ℝ) ^ 3 / 8 ≤ (N 0 : ℝ) ∧ (∀ h, N (-h) = N h) ∧
      (∀ h, N h ≤ m ^ 3) ∧
      ∀ t : ℝ, ((‖∑ j ∈ Finset.range m, eC (t * (j : ℝ))‖ ^ 4 : ℝ) : ℂ) =
        ∑ h ∈ Finset.Icc (-(H : ℤ)) H, (N h : ℂ) * eC (t * h) := by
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
      rw [Finset.sum_congr rfl (g := fun _ => eC (t * (h : ℝ)))]
      · rw [Finset.sum_const, nsmul_eq_mul]
      · intro q hq
        rw [(Finset.mem_filter.mp hq).2]
    · intro q hq
      obtain ⟨a, b, c, d⟩ := q
      simp only [Finset.mem_product, Finset.mem_range] at hq
      simp only [Finset.mem_Icc]
      omega

/-- A2. Jackson type kernel: the fourth power of the Dirichlet type sum, normalised, as a
trigonometric polynomial with real, even, bounded coefficients and constant coefficient one. -/
private theorem jackson_expand591 (H m : ℕ) (hm : 1 ≤ m) (hH : 2 * (m - 1) ≤ H) :
    ∃ (k : ℤ → ℝ) (c : ℝ), (m : ℝ) ^ 3 / 8 ≤ c ∧ k 0 = 1 ∧ (∀ h, k (-h) = k h) ∧
      (∀ h, |k h| ≤ 8) ∧
      ∀ t : ℝ, ∑ h ∈ Finset.Icc (-(H : ℤ)) H, (k h : ℂ) * eC (t * h) =
        ((‖∑ j ∈ Finset.range m, eC (t * (j : ℝ))‖ ^ 4 / c : ℝ) : ℂ) := by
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

/-- A. Jackson type kernel with its decay bound. -/
private theorem jackson_kernel591 (H m : ℕ) (hm : 1 ≤ m) (hH : 2 * (m - 1) ≤ H) :
    ∃ k : ℤ → ℝ, k 0 = 1 ∧ (∀ h, k (-h) = k h) ∧ (∀ h, |k h| ≤ 8) ∧
      ∀ t : ℝ, 0 < t → t < 1 →
        ‖∑ h ∈ Finset.Icc (-(H : ℤ)) H, (k h : ℂ) * eC (t * h)‖ ≤
          128 * (m : ℝ) / (1 + 2 * (m : ℝ) * min t (1 - t)) ^ 4 := by
  obtain ⟨k, c, hc, hk0, hsym, hbd, hsum⟩ := jackson_expand591 H m hm hH
  refine ⟨k, hk0, hsym, hbd, fun t ht0 ht1 => ?_⟩
  obtain ⟨h1, h2⟩ := geom_sum_bounds591 m t ht0 ht1
  rw [hsum t, Complex.norm_real]
  have hN0 : 0 ≤ ‖∑ j ∈ Finset.range m, eC (t * (j : ℝ))‖ := norm_nonneg _
  generalize ‖∑ j ∈ Finset.range m, eC (t * (j : ℝ))‖ = N at h1 h2 hN0 ⊢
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

private lemma eC_half_neg591S (h : ℤ) :
    eC (1 / 2 * ((-h : ℤ) : ℝ)) = eC (1 / 2 * (h : ℝ)) := by
  unfold eC
  rw [Complex.exp_eq_exp_iff_exists_int]
  refine ⟨-h, ?_⟩
  push_cast
  ring

private lemma eC_deriv591S (h : ℤ) (y : ℝ) :
    HasDerivAt (fun y : ℝ => eC (y * h)) (2 * Real.pi * Complex.I * h * eC (y * h)) y := by
  have h1 : HasDerivAt (fun y : ℝ => 2 * Real.pi * Complex.I * (((y * (h : ℝ) : ℝ)) : ℂ))
      (2 * Real.pi * Complex.I * h) y := by
    have := ((hasDerivAt_id y).ofReal_comp.mul_const ((h : ℝ) : ℂ)).const_mul
      (2 * Real.pi * Complex.I)
    convert this using 1
    · funext z; simp
    · simp
  have h2 := h1.cexp
  unfold eC
  convert h2 using 1
  ring

private lemma E_deriv591S (H : ℕ) (k : ℤ → ℝ) (hk0 : k 0 = 1) (y : ℝ) :
    HasDerivAt (fun y : ℝ => ((y - 1 / 2 : ℝ) : ℂ) -
        ∑ h ∈ (Finset.Icc (-(H : ℤ)) H).filter (fun h => h ≠ 0),
          (k h : ℂ) * (Complex.I / (2 * Real.pi * h)) * eC (y * h))
      (∑ h ∈ Finset.Icc (-(H : ℤ)) H, (k h : ℂ) * eC (y * h)) y := by
  have h1 : HasDerivAt (fun y : ℝ => ((y - 1 / 2 : ℝ) : ℂ)) 1 y := by
    have := ((hasDerivAt_id y).sub_const (1 / 2)).ofReal_comp
    simpa using this
  have h2 : HasDerivAt (fun y : ℝ =>
        ∑ h ∈ (Finset.Icc (-(H : ℤ)) H).filter (fun h => h ≠ 0),
          (k h : ℂ) * (Complex.I / (2 * Real.pi * h)) * eC (y * h))
      (∑ h ∈ (Finset.Icc (-(H : ℤ)) H).filter (fun h => h ≠ 0),
          (k h : ℂ) * (Complex.I / (2 * Real.pi * h)) *
            (2 * Real.pi * Complex.I * h * eC (y * h))) y :=
    HasDerivAt.fun_sum (fun h _ => (eC_deriv591S h y).const_mul _)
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
  · subst hh; simp [hk0, eC]
  · have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    have hhc : (h : ℂ) ≠ 0 := by exact_mod_cast hh
    simp only [hh, ite_false, ne_eq, not_false_eq_true, ite_true]
    field_simp
    linear_combination ((k h : ℂ) * eC (y * h)) * Complex.I_sq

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

/-- B. The sawtooth minus the smoothed Fourier sum is an antiderivative of the kernel that
vanishes at one half; integrating the kernel bound gives cubic decay. -/
private theorem saw_approx591 (H m : ℕ) (hm : 1 ≤ m) (k : ℤ → ℝ) (hk0 : k 0 = 1)
    (hksym : ∀ h, k (-h) = k h)
    (hK : ∀ t : ℝ, 0 < t → t < 1 →
        ‖∑ h ∈ Finset.Icc (-(H : ℤ)) H, (k h : ℂ) * eC (t * h)‖ ≤
          128 * (m : ℝ) / (1 + 2 * (m : ℝ) * min t (1 - t)) ^ 4) :
    (∑ h ∈ (Finset.Icc (-(H : ℤ)) H).filter (fun h => h ≠ 0),
        (k h : ℂ) * (Complex.I / (2 * Real.pi * h))) = 0 ∧
    ∀ x : ℝ, 0 < x → x < 1 →
      ‖((x - 1 / 2 : ℝ) : ℂ) -
        ∑ h ∈ (Finset.Icc (-(H : ℤ)) H).filter (fun h => h ≠ 0),
          (k h : ℂ) * (Complex.I / (2 * Real.pi * h)) * eC (x * h)‖ ≤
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
          (k h : ℂ) * (Complex.I / (2 * Real.pi * h)) * eC (y * h)) (1 / 2)) = 0 := by
      have : ∑ h ∈ (Finset.Icc (-(H : ℤ)) H).filter (fun h => h ≠ 0),
          (k h : ℂ) * (Complex.I / (2 * Real.pi * h)) * eC (1 / 2 * h) = 0 := by
        apply sum_odd591S
        intro h
        rw [hksym, eC_half_neg591S]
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
            (k h : ℂ) * (Complex.I / (2 * Real.pi * h)) * eC (y * h)) (1 - t))
          (-(∑ h ∈ Finset.Icc (-(H : ℤ)) H, (k h : ℂ) * eC ((1 - t) * h))) t := by
        intro t
        exact (hE (1 - t)).comp_const_sub 1 t
      have key := mvt_core591S m hm' _ _ hG (1 - x) (by linarith) (by linarith)
        (fun t ht1 ht2 => ?_) (by norm_num; simpa using hhalf)
      · simpa using key
      · have := hK (1 - t) (by linarith) (by linarith)
        rw [norm_neg]
        rwa [min_eq_right (by linarith), sub_sub_cancel] at this

private theorem eC_addFF (a b : ℝ) : eC (a + b) = eC a * eC b := by
  unfold eC
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

private theorem norm_eCFF (θ : ℝ) : ‖eC θ‖ = 1 := by
  rw [eC, Complex.norm_exp]
  have h : (2 * (Real.pi : ℂ) * Complex.I * (θ : ℂ)).re = 0 := by
    simp [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im]
  rw [h, Real.exp_zero]

private theorem norm_eC_sub_one_leFF (θ : ℝ) : ‖eC θ - 1‖ ≤ 2 * Real.pi * |θ| := by
  have h := Real.norm_exp_I_mul_ofReal_sub_one_le (x := 2 * Real.pi * θ)
  have e : eC θ = Complex.exp (Complex.I * ((2 * Real.pi * θ : ℝ) : ℂ)) := by
    unfold eC
    congr 1
    push_cast
    ring
  rw [e]
  refine h.trans (le_of_eq ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos Real.pi_pos]
  norm_num

private theorem eC_mul_conjFF (x y : ℝ) : eC x * (starRingEnd ℂ) (eC y) = eC (x - y) := by
  unfold eC
  rw [← Complex.exp_conj, ← Complex.exp_add]
  congr 1
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, map_ofNat]
  push_cast
  ring

private theorem eC_intCastFF (n : ℤ) : eC (n : ℝ) = 1 := by
  unfold eC
  rw [← Complex.exp_int_mul_two_pi_mul_I n]
  congr 1
  push_cast
  ring

private theorem eC_halfFF : eC (1 / 2) = -1 := by
  unfold eC
  rw [← Complex.exp_pi_mul_I]
  congr 1
  push_cast
  ring

private theorem D_periodFF (m : ℕ) (y y' : ℝ) (n : ℤ) (h : y' = y + n) :
    ∑ j ∈ Finset.range m, eC (y' * (j : ℝ)) = ∑ j ∈ Finset.range m, eC (y * (j : ℝ)) := by
  refine Finset.sum_congr rfl fun j _ => ?_
  have e : y' * (j : ℝ) = y * j + ((n * (j : ℤ) : ℤ) : ℝ) := by
    rw [h]; push_cast; ring
  rw [e, eC_addFF, eC_intCastFF, mul_one]

private theorem D_geomFF (m : ℕ) (y : ℝ) :
    (∑ j ∈ Finset.range m, eC (y * (j : ℝ))) * (eC y - 1) = eC ((m : ℝ) * y) - 1 := by
  induction m with
  | zero =>
    have : eC 0 = 1 := by simpa using eC_intCastFF 0
    simp [this]
  | succ k ih =>
    rw [Finset.sum_range_succ, add_mul, ih]
    have e : ((k + 1 : ℕ) : ℝ) * y = y * k + y := by push_cast; ring
    rw [e, eC_addFF, mul_comm (k : ℝ) y]; ring

private theorem D_lowerFF (m : ℕ) (y : ℝ) :
    ‖eC ((m : ℝ) * y) - 1‖ ≤
      ‖∑ j ∈ Finset.range m, eC (y * (j : ℝ))‖ * (2 * Real.pi * |y|) := by
  rw [← D_geomFF, norm_mul]
  exact mul_le_mul_of_nonneg_left (norm_eC_sub_one_leFF y) (norm_nonneg _)

private theorem two_ptFF (m : ℕ) (hm : 1 ≤ m) (y1 y2 r : ℝ)
    (h12 : y2 = y1 + 1 / (2 * (m : ℝ))) (h1 : |y1| ≤ r) (h2 : |y2| ≤ r) :
    4 ≤ (‖∑ j ∈ Finset.range m, eC (y1 * (j : ℝ))‖ ^ 2 +
      ‖∑ j ∈ Finset.range m, eC (y2 * (j : ℝ))‖ ^ 2) * (2 * Real.pi * r) ^ 2 := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have a1 := D_lowerFF m y1
  have a2 := D_lowerFF m y2
  have hz : eC ((m : ℝ) * y2) = - eC ((m : ℝ) * y1) := by
    have e : (m : ℝ) * y2 = m * y1 + 1 / 2 := by rw [h12]; field_simp
    rw [e, eC_addFF, eC_halfFF]; ring
  rw [hz] at a2
  have hzn : ‖eC ((m : ℝ) * y1)‖ = 1 := norm_eCFF _
  generalize eC ((m : ℝ) * y1) = z at a1 a2 hzn
  generalize (∑ j ∈ Finset.range m, eC (y1 * (j : ℝ))) = D1 at a1 ⊢
  generalize (∑ j ∈ Finset.range m, eC (y2 * (j : ℝ))) = D2 at a2 ⊢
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
    ((‖∑ j ∈ Finset.range m, eC (y * (j : ℝ))‖ : ℝ) : ℂ) ^ 2 =
      ∑ h ∈ Finset.Icc (-(H : ℤ)) H,
        ((((Finset.range m ×ˢ Finset.range m).filter
          (fun p : ℕ × ℕ => (p.1 : ℤ) - p.2 = h)).card : ℕ) : ℂ) * eC (y * h) := by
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
  rw [eC_mul_conjFF, ← hp.2]; congr 1; push_cast; ring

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

/-- C. Two shifted Fejer kernels give a real trigonometric polynomial majorant with small
coefficients and a quadratic lower bound. -/
private theorem fejer_majorant591 (H m : ℕ) (hm : 1 ≤ m) (hH : m - 1 ≤ H) :
    ∃ g : ℤ → ℂ, (∀ h, ‖g h‖ ≤ 2 / (m : ℝ)) ∧
      ∀ x : ℝ, 0 ≤ x → x < 1 →
        (∑ h ∈ Finset.Icc (-(H : ℤ)) H, g h * eC (x * h)).im = 0 ∧
        4 / (Real.pi ^ 2 * (1 + 2 * (m : ℝ) * min x (1 - x)) ^ 2) ≤
          (∑ h ∈ Finset.Icc (-(H : ℤ)) H, g h * eC (x * h)).re := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hpi := Real.pi_pos
  refine ⟨fun h => ((((Finset.range m ×ˢ Finset.range m).filter
      (fun p : ℕ × ℕ => (p.1 : ℤ) - p.2 = h)).card : ℕ) : ℂ) *
      (1 + eC ((h : ℝ) / (2 * (m : ℝ)))) / (m : ℂ) ^ 2, ?_, ?_⟩
  · intro h
    beta_reduce
    rw [norm_div, norm_mul, norm_pow, Complex.norm_natCast, Complex.norm_natCast]
    have h1 : ‖(1 : ℂ) + eC ((h : ℝ) / (2 * (m : ℝ)))‖ ≤ 2 :=
      (norm_add_le _ _).trans (by rw [norm_one, norm_eCFF]; norm_num)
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
          (1 + eC ((h : ℝ) / (2 * (m : ℝ)))) / (m : ℂ) ^ 2 * eC (x * h) =
        (((‖∑ j ∈ Finset.range m, eC (x * (j : ℝ))‖ ^ 2 +
          ‖∑ j ∈ Finset.range m, eC (x' * (j : ℝ))‖ ^ 2) / (m : ℝ) ^ 2 : ℝ) : ℂ) := by
      push_cast
      rw [D_sqFF H m hH x, D_sqFF H m hH x', ← Finset.sum_add_distrib, Finset.sum_div]
      refine Finset.sum_congr rfl fun h _ => ?_
      have e : eC (x' * h) = eC (x * h) * eC ((h : ℝ) / (2 * (m : ℝ))) := by
        rw [← eC_addFF]; congr 1; rw [hx']; ring
      rw [e]; ring
    rw [key]
    refine ⟨Complex.ofReal_im _, ?_⟩
    rw [Complex.ofReal_re]
    have hd0 : 0 ≤ min x (1 - x) := le_min hx0 (by linarith)
    have main : 4 ≤ (‖∑ j ∈ Finset.range m, eC (x * (j : ℝ))‖ ^ 2 +
          ‖∑ j ∈ Finset.range m, eC (x' * (j : ℝ))‖ ^ 2) *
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
    generalize (‖∑ j ∈ Finset.range m, eC (x * (j : ℝ))‖ ^ 2 +
          ‖∑ j ∈ Finset.range m, eC (x' * (j : ℝ))‖ ^ 2) = S at main ⊢
    have hq : 0 < 1 + 2 * (m : ℝ) * d := by
      have := mul_nonneg hm0.le hd0; linarith
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have e : (2 * Real.pi * (d + 1 / (2 * (m : ℝ)))) ^ 2 * (m : ℝ) ^ 2 =
        Real.pi ^ 2 * (1 + 2 * (m : ℝ) * d) ^ 2 := by
      field_simp; ring
    calc 4 * (m : ℝ) ^ 2 ≤ (S * (2 * Real.pi * (d + 1 / (2 * (m : ℝ)))) ^ 2) * (m : ℝ) ^ 2 :=
          mul_le_mul_of_nonneg_right main (by positivity)
      _ = S * (Real.pi ^ 2 * (1 + 2 * (m : ℝ) * d) ^ 2) := by rw [mul_assoc, e]

private theorem eC_fract591M (x : ℝ) (h : ℤ) :
    eC (x * (h : ℝ)) = eC (Int.fract x * (h : ℝ)) := by
  have hx : x = Int.fract x + (⌊x⌋ : ℝ) := (Int.fract_add_floor x).symm
  unfold eC
  have : (2 * (Real.pi : ℂ) * Complex.I * ((x * (h : ℝ) : ℝ) : ℂ)) =
      2 * (Real.pi : ℂ) * Complex.I * ((Int.fract x * (h : ℝ) : ℝ) : ℂ) +
        ((⌊x⌋ * h : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
    conv_lhs => rw [hx]
    push_cast; ring
  rw [this, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]


/-- Song 2020 Lemma 1 / Graham-Kolesnik, in the form used below: at every level `H` there are
coefficient families `aH`, `bH` of bounded size for the sawtooth `{x} - 1/2`, with a real
nonnegative majorant `bH` of mean at most `Cs / H`. -/
private theorem song_majorant_pair_hj1b (H : ℕ) (hH : 1 ≤ H) :
    ∃ aH bH : ℤ → ℂ,
      (∀ h : ℤ, h ≠ 0 → |h| ≤ (H : ℤ) → ‖aH h‖ ≤ (4 * (16 * Real.pi ^ 2 / 3)) / |(h : ℝ)|) ∧
      (∀ h : ℤ, |h| ≤ (H : ℤ) → ‖bH h‖ ≤ (4 * (16 * Real.pi ^ 2 / 3)) / (H : ℝ)) ∧
      ∀ x : ℝ,
        (∑ h ∈ Finset.Icc (-(H : ℤ)) H, bH h * eC (x * h)).im = 0 ∧
        ‖((Int.fract x - 1 / 2 : ℝ) : ℂ) -
          ∑ h ∈ (Finset.Icc (-(H : ℤ)) H).filter (fun h => h ≠ 0),
            aH h * eC (x * h)‖ ≤
          (∑ h ∈ Finset.Icc (-(H : ℤ)) H, bH h * eC (x * h)).re := by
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
    fun h => ((16 * Real.pi ^ 2 / 3 : ℝ) : ℂ) * g h, ?_, ?_, ?_⟩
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
        (((16 * Real.pi ^ 2 / 3 : ℝ) : ℂ) * g h) * eC (x * h) =
        ((16 * Real.pi ^ 2 / 3 : ℝ) : ℂ) *
          ∑ h ∈ Finset.Icc (-(H : ℤ)) H, g h * eC (Int.fract x * h) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun h _ => ?_
      rw [eC_fract591M, mul_assoc]
    have e2 : ∑ h ∈ (Finset.Icc (-(H : ℤ)) H).filter (fun h => h ≠ 0),
        (k h : ℂ) * (Complex.I / (2 * Real.pi * h)) * eC (x * h) =
        ∑ h ∈ (Finset.Icc (-(H : ℤ)) H).filter (fun h => h ≠ 0),
        (k h : ℂ) * (Complex.I / (2 * Real.pi * h)) * eC (Int.fract x * h) := by
      refine Finset.sum_congr rfl fun h _ => ?_
      rw [eC_fract591M]
    have key : ∀ y : ℝ, 0 ≤ y → y < 1 →
        ‖((y - 1 / 2 : ℝ) : ℂ) -
          ∑ h ∈ (Finset.Icc (-(H : ℤ)) H).filter (fun h => h ≠ 0),
            (k h : ℂ) * (Complex.I / (2 * Real.pi * h)) * eC (y * h)‖ ≤
          (64 / 3) / (1 + 2 * (m : ℝ) * min y (1 - y)) ^ 2 := by
      intro y hy0 hy1
      rcases eq_or_lt_of_le hy0 with hy | hy
      · subst hy
        have eC0 : ∀ h : ℤ, eC (0 * (h : ℝ)) = 1 := by intro h; simp [eC]
        rw [Finset.sum_congr rfl (fun h _ => by rw [eC0, mul_one]), hS0]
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
    rw [e1, e2, Complex.im_ofReal_mul, Complex.re_ofReal_mul, hGi, mul_zero]
    refine ⟨rfl, hk.trans ?_⟩
    have h9 := mul_le_mul_of_nonneg_left hGr hBc
    refine le_trans (le_of_eq ?_) h9
    field_simp
    ring

/-! #### Private helpers for `leaf_parity_detector_S133hj1b` -/

/-- `e(a + b) = e(a) e(b)`. -/
private theorem eC_add_hj1b (a b : ℝ) : eC (a + b) = eC a * eC b := by
  simp only [eC]
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- `‖e(x)‖ = 1`. -/
private theorem norm_eC_hj1b (x : ℝ) : ‖eC x‖ = 1 := by
  simp only [eC]
  rw [show (2 * (π : ℂ) * Complex.I * (x : ℂ)) = ((2 * π * x : ℝ) : ℂ) * Complex.I by
    push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

/-- `e` of an integer is `1`. -/
private theorem eC_int_hj1b (m : ℤ) : eC ((m : ℝ)) = 1 := by
  simp only [eC]
  rw [show (2 * (Real.pi : ℂ) * Complex.I * ((m : ℝ) : ℂ))
      = (m : ℂ) * (2 * Real.pi * Complex.I) by push_cast; ring]
  exact Complex.exp_int_mul_two_pi_mul_I m

/-- `e(-1/2) = -1`. -/
private theorem eC_neg_half_hj1b : eC (-(1 / 2) : ℝ) = -1 := by
  have h1 : eC (-(1 / 2) : ℝ) = eC ((1 / 2) + (-1) : ℝ) := by congr 1; ring
  rw [h1, eC_add_hj1b, show ((-1 : ℝ)) = ((-1 : ℤ) : ℝ) by norm_num, eC_int_hj1b, mul_one]
  simp only [eC]
  rw [show (2 * (Real.pi : ℂ) * Complex.I * ((1 / 2 : ℝ) : ℂ))
      = (Real.pi : ℂ) * Complex.I by push_cast; ring]
  exact Complex.exp_pi_mul_I

/-- `e(-h/2) = ±1` according to the parity of `h`. -/
private theorem eC_half_eq_parity_hj1b (h : ℤ) :
    eC (-((h : ℝ) / 2)) = if Even h then 1 else -1 := by
  rcases Int.even_or_odd h with ⟨k, hk⟩ | ⟨k, hk⟩
  · rw [if_pos ⟨k, hk⟩]
    have harg : -((h : ℝ) / 2) = ((-k : ℤ) : ℝ) := by rw [hk]; push_cast; ring
    rw [harg, eC_int_hj1b]
  · rw [if_neg (by rw [Int.not_even_iff_odd]; exact ⟨k, hk⟩)]
    have harg : -((h : ℝ) / 2) = ((-k : ℤ) : ℝ) + -(1 / 2) := by rw [hk]; push_cast; ring
    rw [harg, eC_add_hj1b, eC_int_hj1b, one_mul, eC_neg_half_hj1b]

/-- `conj e(t) = e(-t)`. -/
private theorem star_eC_hj1b (t : ℝ) : star (eC t) = eC (-t) := by
  have key : ∀ s : ℝ,
      eC s = ((Real.cos (2 * π * s) : ℝ) : ℂ) + ((Real.sin (2 * π * s) : ℝ) : ℂ) * Complex.I := by
    intro s
    simp only [eC]
    rw [show (2 * (Real.pi : ℂ) * Complex.I * (s : ℂ)) = ((2 * π * s : ℝ) : ℂ) * Complex.I by
      push_cast; ring]
    exact Complex.exp_ofReal_mul_I (2 * π * s)
  rw [key t, key (-t)]
  rw [show (star : ℂ → ℂ) = ⇑(starRingEnd ℂ) from Complex.star_def]
  rw [map_add, map_mul, Complex.conj_ofReal, Complex.conj_ofReal, Complex.conj_I]
  rw [show 2 * π * -t = -(2 * π * t) by ring, Real.cos_neg, Real.sin_neg]
  push_cast
  ring

/-- `1[[x] even] = 1/2 + {x/2 - 1/2} - {x/2}`. -/
private theorem ind_eq_hj1b (x : ℝ) :
    (if Even ⌊x⌋ then (1 : ℝ) else 0) =
      1 / 2 + Int.fract (x / 2 - 1 / 2) - Int.fract (x / 2) := by
  have h0 : (⌊x⌋ : ℝ) ≤ x := Int.floor_le x
  have h1 : x < (⌊x⌋ : ℝ) + 1 := Int.lt_floor_add_one x
  rcases Int.even_or_odd ⌊x⌋ with ⟨q, hq⟩ | ⟨q, hq⟩
  · have hq' : (⌊x⌋ : ℝ) = 2 * q := by rw [hq]; push_cast; ring
    rw [if_pos ⟨q, hq⟩]
    have f1 : Int.fract (x / 2) = (x - ⌊x⌋) / 2 := by
      rw [Int.fract_eq_iff]; refine ⟨by linarith, by linarith, q, by rw [hq']; ring⟩
    have f2 : Int.fract (x / 2 - 1 / 2) = (x - ⌊x⌋ + 1) / 2 := by
      rw [Int.fract_eq_iff]; refine ⟨by linarith, by linarith, q - 1, by push_cast; rw [hq']; ring⟩
    rw [f1, f2]; ring
  · have hq' : (⌊x⌋ : ℝ) = 2 * q + 1 := by rw [hq]; push_cast; ring
    rw [if_neg (by rw [Int.not_even_iff_odd]; exact ⟨q, hq⟩)]
    have f1 : Int.fract (x / 2) = (x - ⌊x⌋ + 1) / 2 := by
      rw [Int.fract_eq_iff]; refine ⟨by linarith, by linarith, q, by rw [hq']; ring⟩
    have f2 : Int.fract (x / 2 - 1 / 2) = (x - ⌊x⌋) / 2 := by
      rw [Int.fract_eq_iff]; refine ⟨by linarith, by linarith, q, by rw [hq']; ring⟩
    rw [f1, f2]; ring

/-- The parity identity, cast to `ℂ`. -/
private theorem ind_eq_complex_hj1b (x : ℝ) :
    (if Even ⌊x⌋ then (1 : ℂ) else 0)
      = 1 / 2 + ((Int.fract (x / 2 - 1 / 2) - 1 / 2 : ℝ) : ℂ)
        - ((Int.fract (x / 2) - 1 / 2 : ℝ) : ℂ) := by
  have h := ind_eq_hj1b x
  have h2 : ((1 / 2 + Int.fract (x / 2 - 1 / 2) - Int.fract (x / 2) : ℝ) : ℂ)
      = 1 / 2 + ((Int.fract (x / 2 - 1 / 2) - 1 / 2 : ℝ) : ℂ)
        - ((Int.fract (x / 2) - 1 / 2 : ℝ) : ℂ) := by push_cast; ring
  by_cases hh : Even ⌊x⌋
  · rw [if_pos hh] at h
    rw [if_pos hh, ← h2]
    exact_mod_cast h
  · rw [if_neg hh] at h
    rw [if_neg hh, ← h2]
    exact_mod_cast h

/-- `(star z).re = z.re`. -/
private theorem star_re_hj1b (z : ℂ) : (star z).re = z.re := by
  rw [show (star : ℂ → ℂ) = ⇑(starRingEnd ℂ) from Complex.star_def, Complex.conj_re]

/-- The combinatorial split of an even sum on `[-H, H]` into `0` and the pairs `±2k`. -/
private theorem sum_filter_even_hj1b (H : ℕ) (g : ℤ → ℂ) :
    (∑ h ∈ (Finset.Icc (-(H : ℤ)) (H : ℤ)).filter Even, g h)
      = g 0 + ∑ k ∈ Finset.Icc (1 : ℕ) H,
          (if (k : ℤ) + (k : ℤ) ≤ (H : ℤ) then
            g ((k : ℤ) + (k : ℤ)) + g (-((k : ℤ) + (k : ℤ))) else 0) := by
  classical
  set Tz : Finset ℤ := (Finset.Icc (1 : ℤ) (H : ℤ)).filter (fun k => k + k ≤ (H : ℤ)) with hTz
  set X : Finset ℤ := Tz.image (fun k => k + k) ∪ Tz.image (fun k => -(k + k)) with hX
  have hS : (Finset.Icc (-(H : ℤ)) (H : ℤ)).filter Even = insert 0 X := by
    rw [hX, hTz]
    ext h
    simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_image, Finset.mem_filter,
      Finset.mem_Icc]
    constructor
    · rintro ⟨⟨hb1, hb2⟩, k, hk⟩
      have hzk : h = k + k := hk
      rcases lt_trichotomy k 0 with hneg | hzero | hpos
      · right; right
        exact ⟨-k, ⟨⟨by omega, by omega⟩, by omega⟩, by omega⟩
      · left; omega
      · right; left
        exact ⟨k, ⟨⟨by omega, by omega⟩, by omega⟩, by omega⟩
    · rintro (rfl | ⟨k, ⟨⟨hk1, hk2⟩, hk3⟩, rfl⟩ | ⟨k, ⟨⟨hk1, hk2⟩, hk3⟩, rfl⟩)
      · exact ⟨⟨by omega, by omega⟩, 0, by omega⟩
      · exact ⟨⟨by omega, by omega⟩, k, by omega⟩
      · exact ⟨⟨by omega, by omega⟩, -k, by omega⟩
  have h0X : (0 : ℤ) ∉ X := by
    rw [hX, hTz]
    intro hmem
    rw [Finset.mem_union] at hmem
    rcases hmem with hmem | hmem
    · obtain ⟨k, hk, hk0⟩ := Finset.mem_image.mp hmem
      obtain ⟨hki, _⟩ := Finset.mem_filter.mp hk
      obtain ⟨hk1, _⟩ := Finset.mem_Icc.mp hki
      omega
    · obtain ⟨k, hk, hk0⟩ := Finset.mem_image.mp hmem
      obtain ⟨hki, _⟩ := Finset.mem_filter.mp hk
      obtain ⟨hk1, _⟩ := Finset.mem_Icc.mp hki
      omega
  have hdisj : Disjoint (Tz.image (fun k => k + k)) (Tz.image (fun k => -(k + k))) := by
    rw [Finset.disjoint_left]
    intro a ha hb
    simp only [Finset.mem_image] at ha hb
    obtain ⟨k1, hk1, hk1a⟩ := ha
    obtain ⟨k2, hk2, hk2a⟩ := hb
    rw [hTz] at hk1 hk2
    simp only [Finset.mem_filter, Finset.mem_Icc] at hk1 hk2
    omega
  rw [hS, Finset.sum_insert h0X, hX, Finset.sum_union hdisj,
    Finset.sum_image (fun a _ b _ hab => by omega),
    Finset.sum_image (fun a _ b _ hab => by omega),
    ← Finset.sum_add_distrib, ← Finset.sum_filter]
  rw [add_right_inj]
  refine Finset.sum_nbij' (fun k : ℤ => k.toNat) (fun k : ℕ => (k : ℤ)) ?_ ?_ ?_ ?_ ?_
  · intro k hk
    simp only [hTz, Finset.mem_filter, Finset.mem_Icc] at hk ⊢
    obtain ⟨⟨hk1, hk2⟩, hk3⟩ := hk
    omega
  · intro k hk
    simp only [hTz, Finset.mem_filter, Finset.mem_Icc] at hk ⊢
    obtain ⟨⟨hk1, hk2⟩, hk3⟩ := hk
    omega
  · intro k hk
    simp only [hTz, Finset.mem_filter, Finset.mem_Icc] at hk
    obtain ⟨⟨hk1, _⟩, _⟩ := hk
    omega
  · intro k hk
    simp only [Finset.mem_filter, Finset.mem_Icc] at hk
    obtain ⟨⟨hk1, _⟩, _⟩ := hk
    omega
  · intro a ha
    simp only [hTz, Finset.mem_filter, Finset.mem_Icc] at ha
    obtain ⟨⟨ha1, _⟩, _⟩ := ha
    have hcast : ((a.toNat : ℕ) : ℤ) = a := by
      rw [Int.toNat_of_nonneg (by omega)]
    rw [hcast]

/-- LEAF: P0082 page 370, display 40, the smoothed periodic detector of the parity of `[x]`,
in majorant form. Class MEDIUM. There is `C` such that for every `H ≥ 1` there are coefficients
`a h`, `|h| ≤ H`, and `q₀`, `b k`, `1 ≤ k ≤ H`, all bounded by `C`, with `q₀ ≤ C / H`, such that
for every real `x` the indicator of `[x]` even differs from
`P(x) = Σ_{|h| ≤ H} a h e(-h x / 2)` by at most `q₀ + Re Σ_{1 ≤ k ≤ H} b k e(k x)`.
Selberg's polynomials for the interval `[0, 1/2)` modulo `1` in the variable `x/2` give this
with `C = 2`: their difference is `(F_H(x/2) + F_H(x/2 - 1/2))/(H + 1)` with `F_H` the Fejér
kernel, which contains only the even frequencies, Vaaler 1985 Theorem 6. -/
theorem leaf_parity_detector_S133hj1b :
    ∃ C : ℝ, 0 < C ∧ ∀ H : ℕ, 1 ≤ H →
      ∃ (a : ℤ → ℂ) (q₀ : ℝ) (b : ℕ → ℂ),
        (∀ h, ‖a h‖ ≤ C) ∧ 0 ≤ q₀ ∧ q₀ ≤ C / H ∧ (∀ k, ‖b k‖ ≤ C) ∧
        ∀ x : ℝ,
          ‖(if Even ⌊x⌋ then (1 : ℂ) else 0) -
              ∑ h ∈ Finset.Icc (-(H : ℤ)) H, a h * eC (-((h : ℝ) / 2) * x)‖ ≤
            q₀ + (∑ k ∈ Finset.Icc (1 : ℕ) H, b k * eC ((k : ℝ) * x)).re := by
  set Cs : ℝ := 4 * (16 * Real.pi ^ 2 / 3) with hCsdef
  have hCs : 0 ≤ Cs := by rw [hCsdef]; positivity
  refine ⟨4 * Cs + 1, by linarith, fun H hH => ?_⟩
  have hHR : (0 : ℝ) < (H : ℝ) := by exact_mod_cast hH
  have hH1 : (1 : ℝ) ≤ (H : ℝ) := by exact_mod_cast hH
  obtain ⟨aS, bS, hA, hB, hM⟩ := song_majorant_pair_hj1b H hH
  set A : ℝ → ℂ := fun z =>
    ∑ h ∈ (Finset.Icc (-(H : ℤ)) (H : ℤ)).filter (fun h => h ≠ 0), aS h * eC (z * h) with hAdef
  set Bm : ℝ → ℝ := fun z =>
    (∑ h ∈ Finset.Icc (-(H : ℤ)) (H : ℤ), bS h * eC (z * h)).re with hBdef
  set a : ℤ → ℂ := fun m =>
    if |m| ≤ (H : ℤ) then
      (if m = 0 then (1 / 2 : ℂ) else aS (-m) * (eC ((m : ℝ) / 2) - 1))
    else 0 with hadef
  set q₀ : ℝ := max (2 * (bS 0).re) 0 with hqdef
  set b : ℕ → ℂ := fun k =>
    if (k : ℤ) + (k : ℤ) ≤ (H : ℤ) then
      2 * bS ((k : ℤ) + (k : ℤ)) + 2 * star (bS (-((k : ℤ) + (k : ℤ))))
    else 0 with hbdef
  have hAeval : ∀ z : ℝ, A z =
      ∑ h ∈ (Finset.Icc (-(H : ℤ)) (H : ℤ)).filter (fun h => h ≠ 0), aS h * eC (z * h) :=
    fun z => by simp only [hAdef]
  have hBeval : ∀ z : ℝ, Bm z =
      (∑ h ∈ Finset.Icc (-(H : ℤ)) (H : ℤ), bS h * eC (z * h)).re := fun z => by simp only [hBdef]
  have haeval : ∀ m : ℤ, a m =
      if |m| ≤ (H : ℤ) then
        (if m = 0 then (1 / 2 : ℂ) else aS (-m) * (eC ((m : ℝ) / 2) - 1))
      else 0 := fun m => by simp only [hadef]
  have hbeval : ∀ k : ℕ, b k =
      if (k : ℤ) + (k : ℤ) ≤ (H : ℤ) then
        2 * bS ((k : ℤ) + (k : ℤ)) + 2 * star (bS (-((k : ℤ) + (k : ℤ))))
      else 0 := fun k => by simp only [hbdef]
  have hAerr : ∀ z : ℝ, ‖(((Int.fract z - 1 / 2 : ℝ)) : ℂ) - A z‖ ≤ Bm z := by
    intro z
    rw [hAeval z, hBeval z]
    exact (hM z).2
  refine ⟨a, q₀, b, ?_, ?_, ?_, ?_, ?_⟩
  · -- coefficient bound for `a`
    intro m
    rw [haeval m]
    by_cases hm : |m| ≤ (H : ℤ)
    · rw [if_pos hm]
      by_cases hm0 : m = 0
      · rw [if_pos hm0]
        have h12 : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
        rw [h12]
        linarith
      · rw [if_neg hm0]
        have hm1 : (1 : ℝ) ≤ |(m : ℝ)| := by
          have hpos : (0 : ℤ) < |m| := abs_pos.mpr hm0
          have h1 : (1 : ℤ) ≤ |m| := by omega
          exact_mod_cast h1
        have h1 : ‖aS (-m)‖ ≤ Cs := by
          have h := hA (-m) (by omega) (by rwa [abs_neg])
          have h' : ‖aS (-m)‖ ≤ Cs / |(m : ℝ)| := by
            simpa only [Int.cast_neg, abs_neg] using h
          have h2 : Cs / |(m : ℝ)| ≤ Cs := by
            rw [div_le_iff₀ (by linarith)]
            nlinarith
          linarith
        have h2 : ‖eC ((m : ℝ) / 2) - 1‖ ≤ 2 := by
          have h := norm_sub_le (eC ((m : ℝ) / 2)) 1
          rw [norm_eC_hj1b, norm_one] at h
          linarith
        have h3 : ‖aS (-m) * (eC ((m : ℝ) / 2) - 1)‖ ≤ Cs * 2 := by
          rw [norm_mul]
          exact mul_le_mul h1 h2 (norm_nonneg _) hCs
        linarith
    · rw [if_neg hm]
      simp only [norm_zero]
      linarith
  · rw [hqdef]; exact le_max_right _ _
  · -- `q₀ ≤ C / H`
    rw [hqdef]
    have h1 : 2 * (bS 0).re ≤ 2 * ‖bS 0‖ := by
      have h := Complex.abs_re_le_norm (bS 0)
      have h' := le_abs_self (bS 0).re
      linarith
    have h2 : ‖bS 0‖ ≤ Cs / (H : ℝ) := hB 0 (by rw [abs_zero]; exact_mod_cast (Nat.zero_le H))
    have h3 : 2 * (Cs / (H : ℝ)) ≤ (4 * Cs + 1) / (H : ℝ) := by
      rw [show (4 * Cs + 1) / (H : ℝ) = (4 * Cs) / (H : ℝ) + 1 / (H : ℝ) by rw [add_div],
        show 2 * (Cs / (H : ℝ)) = (2 * Cs) / (H : ℝ) by ring]
      have h5 : (2 * Cs) / (H : ℝ) ≤ (4 * Cs) / (H : ℝ) :=
        div_le_div_of_nonneg_right (by linarith) hHR.le
      have h6 : (0 : ℝ) ≤ 1 / (H : ℝ) := by positivity
      linarith
    have h7 : (0 : ℝ) ≤ (4 * Cs + 1) / (H : ℝ) := by positivity
    exact max_le (by linarith) h7
  · -- coefficient bound for `b`
    intro k
    rw [hbeval k]
    by_cases hk : (k : ℤ) + (k : ℤ) ≤ (H : ℤ)
    · rw [if_pos hk]
      have hk1 : |((k : ℤ) + (k : ℤ))| ≤ (H : ℤ) := by rw [abs_of_nonneg (by omega)]; omega
      have hk2 : |(-((k : ℤ) + (k : ℤ)))| ≤ (H : ℤ) := by rw [abs_neg]; exact hk1
      have h1 : ‖bS ((k : ℤ) + (k : ℤ))‖ ≤ Cs / (H : ℝ) := hB _ hk1
      have h2 : ‖star (bS (-((k : ℤ) + (k : ℤ))))‖ ≤ Cs / (H : ℝ) := by
        rw [norm_star]; exact hB _ hk2
      have h4 : Cs / (H : ℝ) ≤ Cs := by
        rw [div_le_iff₀ hHR]
        nlinarith
      have e1 : ‖2 * bS ((k : ℤ) + (k : ℤ))‖ ≤ 2 * (Cs / (H : ℝ)) := by
        rw [norm_mul]
        rw [show ‖(2 : ℂ)‖ = 2 from by norm_num]
        linarith
      have e2 : ‖2 * star (bS (-((k : ℤ) + (k : ℤ))))‖ ≤ 2 * (Cs / (H : ℝ)) := by
        rw [norm_mul]
        rw [show ‖(2 : ℂ)‖ = 2 from by norm_num]
        linarith
      have h5 : ‖2 * bS ((k : ℤ) + (k : ℤ)) + 2 * star (bS (-((k : ℤ) + (k : ℤ))))‖
          ≤ 4 * (Cs / (H : ℝ)) := by
        have h9 := norm_add_le (2 * bS ((k : ℤ) + (k : ℤ)))
          (2 * star (bS (-((k : ℤ) + (k : ℤ)))))
        linarith
      have h6 : 4 * (Cs / (H : ℝ)) ≤ 4 * Cs + 1 := by
        have h7 : 4 * (Cs / (H : ℝ)) = 4 * Cs / (H : ℝ) := by ring
        have h8 : 4 * Cs / (H : ℝ) ≤ 4 * Cs := by
          rw [div_le_iff₀ hHR]
          nlinarith
        linarith
      linarith
    · rw [if_neg hk]
      simp only [norm_zero]
      linarith
  · -- the pointwise bound
    intro x
    have hmaj : Bm (x / 2 - 1 / 2) + Bm (x / 2)
        = 2 * (bS 0).re + (∑ k ∈ Finset.Icc (1 : ℕ) H, b k * eC ((k : ℝ) * x)).re := by
      rw [hBeval (x / 2 - 1 / 2), hBeval (x / 2), Complex.re_sum, Complex.re_sum,
        ← Finset.sum_add_distrib]
      simp only [← Complex.add_re]
      rw [← Complex.re_sum]
      have hterm : ∀ h ∈ Finset.Icc (-(H : ℤ)) (H : ℤ),
          bS h * eC ((x / 2 - 1 / 2) * h) + bS h * eC ((x / 2) * h)
            = (if Even h then 2 * bS h * eC ((h : ℝ) * x / 2) else 0) := by
        intro h _
        have e1 : eC ((x / 2 - 1 / 2) * (h : ℝ)) = eC ((h : ℝ) * x / 2) * eC (-((h : ℝ) / 2)) := by
          rw [← eC_add_hj1b]; congr 1; ring
        have e2 : eC ((x / 2) * (h : ℝ)) = eC ((h : ℝ) * x / 2) := by congr 1; ring
        rw [e1, e2, eC_half_eq_parity_hj1b]
        split_ifs <;> ring
      rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter]
      set g' : ℤ → ℂ := fun h => 2 * bS h * eC ((h : ℝ) * x / 2) with hg'def
      have hg'eval : ∀ h : ℤ, g' h = 2 * bS h * eC ((h : ℝ) * x / 2) := fun h => by simp only [hg'def]
      rw [sum_filter_even_hj1b H g']
      have hg0 : (g' 0).re = 2 * (bS 0).re := by
        rw [hg'eval]
        have h0 : eC (((0 : ℤ) : ℝ) * x / 2) = 1 := by norm_num [eC]
        rw [h0, mul_one]
        have h2c : (2 : ℂ) = ((2 : ℝ) : ℂ) := by norm_num
        rw [h2c, Complex.re_ofReal_mul]
      have hsum2 : (∑ k ∈ Finset.Icc (1 : ℕ) H,
            (if (k : ℤ) + (k : ℤ) ≤ (H : ℤ) then
              g' ((k : ℤ) + (k : ℤ)) + g' (-((k : ℤ) + (k : ℤ))) else 0)).re
          = (∑ k ∈ Finset.Icc (1 : ℕ) H, b k * eC ((k : ℝ) * x)).re := by
        rw [Complex.re_sum, Complex.re_sum]
        refine Finset.sum_congr rfl (fun k _ => ?_)
        rw [hbeval k]
        by_cases hc : (k : ℤ) + (k : ℤ) ≤ (H : ℤ)
        · rw [if_pos hc, if_pos hc]
          have h1 : g' ((k : ℤ) + (k : ℤ))
              = 2 * bS ((k : ℤ) + (k : ℤ)) * eC ((k : ℝ) * x) := by
            rw [hg'eval,
              show ((((k : ℤ) + (k : ℤ) : ℤ)) : ℝ) * x / 2 = (k : ℝ) * x by push_cast; ring]
          have h2 : g' (-((k : ℤ) + (k : ℤ)))
              = 2 * bS (-((k : ℤ) + (k : ℤ))) * eC (-((k : ℝ) * x)) := by
            rw [hg'eval,
              show ((((-((k : ℤ) + (k : ℤ)) : ℤ)) : ℝ)) * x / 2 = -((k : ℝ) * x) by
                push_cast; ring]
          have h3 : (2 * bS (-((k : ℤ) + (k : ℤ))) * eC (-((k : ℝ) * x))).re
              = (2 * star (bS (-((k : ℤ) + (k : ℤ)))) * eC ((k : ℝ) * x)).re := by
            have hstar : 2 * bS (-((k : ℤ) + (k : ℤ))) * eC (-((k : ℝ) * x))
                = star (2 * star (bS (-((k : ℤ) + (k : ℤ)))) * eC ((k : ℝ) * x)) := by
              rw [star_mul, star_mul, star_star, star_eC_hj1b]
              rw [show star (2 : ℂ) = 2 from by norm_num]
              ring
            rw [hstar, star_re_hj1b]
          rw [h1, h2, Complex.add_re, h3, ← Complex.add_re]
          rw [show 2 * bS ((k : ℤ) + (k : ℤ)) * eC ((k : ℝ) * x)
              + 2 * star (bS (-((k : ℤ) + (k : ℤ)))) * eC ((k : ℝ) * x)
              = (2 * bS ((k : ℤ) + (k : ℤ))
                + 2 * star (bS (-((k : ℤ) + (k : ℤ))))) * eC ((k : ℝ) * x) from by ring]
        · rw [if_neg hc, if_neg hc]
          simp
      rw [Complex.add_re, hg0, hsum2]
    -- the approximant
    have hsum : (∑ m ∈ Finset.Icc (-(H : ℤ)) (H : ℤ), a m * eC (-((m : ℝ) / 2) * x))
        = 1 / 2 + (A (x / 2 - 1 / 2) - A (x / 2)) := by
      have hterm : ∀ m ∈ Finset.Icc (-(H : ℤ)) (H : ℤ),
          a m * eC (-((m : ℝ) / 2) * x)
            = (if m = 0 then (1 / 2 : ℂ)
               else aS (-m) * (eC ((m : ℝ) / 2) - 1) * eC (-((m : ℝ) / 2) * x)) := by
        intro m hm
        rw [Finset.mem_Icc] at hm
        have habs : |m| ≤ (H : ℤ) := by rw [abs_le]; omega
        rw [haeval m, if_pos habs]
        by_cases hm0 : m = 0 <;> simp [hm0, eC]
      rw [Finset.sum_congr rfl hterm,
        ← Finset.sum_filter_add_sum_filter_not (s := Finset.Icc (-(H : ℤ)) (H : ℤ))
          (p := fun m : ℤ => m = 0)]
      have hz : (∑ m ∈ (Finset.Icc (-(H : ℤ)) (H : ℤ)).filter (fun m : ℤ => m = 0),
          (if m = 0 then (1 / 2 : ℂ)
            else aS (-m) * (eC ((m : ℝ) / 2) - 1) * eC (-((m : ℝ) / 2) * x))) = 1 / 2 := by
        have hid : (Finset.Icc (-(H : ℤ)) (H : ℤ)).filter (fun m : ℤ => m = 0) = {0} := by
          ext m
          simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_singleton]
          omega
        rw [hid, Finset.sum_singleton]
        simp [eC]
      have hnf : (∑ m ∈ (Finset.Icc (-(H : ℤ)) (H : ℤ)).filter (fun m : ℤ => ¬ m = 0),
          (if m = 0 then (1 / 2 : ℂ)
            else aS (-m) * (eC ((m : ℝ) / 2) - 1) * eC (-((m : ℝ) / 2) * x)))
          = ∑ m ∈ (Finset.Icc (-(H : ℤ)) (H : ℤ)).filter (fun m : ℤ => m ≠ 0),
              aS (-m) * (eC ((m : ℝ) / 2) - 1) * eC (-((m : ℝ) / 2) * x) := by
        refine Finset.sum_congr ?_ (fun m hm => ?_)
        · ext m
          simp only [Finset.mem_filter, ne_eq, not_not]
        · rw [Finset.mem_filter] at hm
          exact if_neg hm.2
      rw [hz, hnf, hAeval, hAeval, ← Finset.sum_sub_distrib]
      congr 1
      refine Finset.sum_nbij' (fun m : ℤ => -m) (fun m : ℤ => -m) ?_ ?_ ?_ ?_ ?_
      · intro m hm
        rw [Finset.mem_filter, Finset.mem_Icc] at hm ⊢
        omega
      · intro m hm
        rw [Finset.mem_filter, Finset.mem_Icc] at hm ⊢
        omega
      · intro m _; simp
      · intro m _; simp
      · intro m hm
        rw [Finset.mem_filter] at hm
        have e1 : eC ((x / 2 - 1 / 2) * ((-m : ℤ) : ℝ))
            = eC (-((m : ℝ) / 2) * x) * eC ((m : ℝ) / 2) := by
          rw [← eC_add_hj1b]
          congr 1
          push_cast
          ring
        have e2 : eC ((x / 2) * ((-m : ℤ) : ℝ)) = eC (-((m : ℝ) / 2) * x) := by
          congr 1
          push_cast
          ring
        rw [e1, e2]
        ring
    have hdiff : (if Even ⌊x⌋ then (1 : ℂ) else 0) -
        ∑ m ∈ Finset.Icc (-(H : ℤ)) (H : ℤ), a m * eC (-((m : ℝ) / 2) * x)
        = ((((Int.fract (x / 2 - 1 / 2) - 1 / 2 : ℝ)) : ℂ) - A (x / 2 - 1 / 2)) -
          ((((Int.fract (x / 2) - 1 / 2 : ℝ)) : ℂ) - A (x / 2)) := by
      have hg : (if Even ⌊x⌋ then (1 : ℂ) else 0)
          = 1 / 2 + (((Int.fract (x / 2 - 1 / 2) - 1 / 2 : ℝ)) : ℂ)
            - (((Int.fract (x / 2) - 1 / 2 : ℝ)) : ℂ) :=
        ind_eq_complex_hj1b x
      rw [hsum, hg]
      ring
    have hle : ‖(if Even ⌊x⌋ then (1 : ℂ) else 0) -
        ∑ m ∈ Finset.Icc (-(H : ℤ)) (H : ℤ), a m * eC (-((m : ℝ) / 2) * x)‖
        ≤ Bm (x / 2 - 1 / 2) + Bm (x / 2) := by
      rw [hdiff]
      exact (norm_sub_le _ _).trans (add_le_add (hAerr _) (hAerr _))
    refine hle.trans ?_
    rw [hmaj, hqdef]
    have := le_max_left (2 * (bS 0).re) 0
    linarith


/-- LEAF: P0082 Theorem 2 on page 354, from Karacuba's Lemma 10 on page 370, in the
sub-block form used on page 370 after display 41. Class HARD, a cited analytic theorem.
For `1 < γ < 3/2`, `0 < c < 1` and `0 < C' < γ - 1` there are `κ' > 0` and `A ≥ 0` such that
for every `N ≥ 1`, every sub-interval `(u, v]` of `(N/2, N]` and every `α` with
`F(N)^(-c) ≤ |α| ≤ F(N)^C'`, the sum `Σ_{u < n ≤ v} e(α F(n))` is at most
`A N exp(-κ' (log N)^(3 - 2γ))`. -/
theorem leaf_theorem2_subblock_S133hj1b (γ : ℝ) (h1 : 1 < γ) (h2 : γ < 3 / 2) :
    ∀ c C' : ℝ, 0 < c → c < 1 → 0 < C' → C' < γ - 1 →
      ∃ κ' A : ℝ, 0 < κ' ∧ 0 ≤ A ∧ ∀ N : ℕ, 1 ≤ N → ∀ u v : ℕ, N / 2 ≤ u → v ≤ N →
        ∀ α : ℝ, F γ N ^ (-c) ≤ |α| → |α| ≤ F γ N ^ C' →
          ‖∑ n ∈ Finset.Ioc u v, eC (α * F γ n)‖ ≤
            A * N * Real.exp (-κ' * Real.log N ^ (3 - 2 * γ)) := by
  intro c C' hc hc1 hC' hC'γ
  have hγ : 0 < γ := by linarith
  let p : ℝ := 3 - 2 * γ
  have hp : 0 < p := by dsimp [p]; linarith
  have hp1 : 0 < 1 - p := by dsimp [p]; linarith
  let c₁ := (c + 1) / 2
  let C₁ := (C' + (γ - 1)) / 2
  have hc₁ : 0 < c₁ := by dsimp [c₁]; linarith
  have hC₁ : 0 < C₁ := by dsimp [C₁]; linarith
  obtain ⟨η, B, hη, hsource⟩ :=
    LeanLab.ExceptionalSet.U1539.KaracubaSplit.theorem2_proved
      γ h1 h2 c₁ C₁ hc₁ (by dsimp [c₁]; linarith) hC₁ (by dsimp [C₁]; linarith)
  let D := |B| + 1
  have hD : 0 < D := by dsimp [D]; positivity
  have hBD : B ≤ D := by dsimp [D]; linarith [le_abs_self B]
  let r := max (c / c₁) (C' / C₁)
  have hr : 0 < r := (div_pos hc hc₁).trans_le (le_max_left _ _)
  have hr1 : r < 1 := max_lt
    ((div_lt_one hc₁).mpr (by dsimp [c₁]; linarith))
    ((div_lt_one hC₁).mpr (by dsimp [C₁]; linarith))
  let q₀ := r ^ (1 / γ)
  have hq₀ : 0 < q₀ := Real.rpow_pos_of_pos hr _
  have hq₀1 : q₀ < 1 := Real.rpow_lt_one hr.le hr1 (one_div_pos.mpr hγ)
  have hq₀γ : q₀ ^ γ = r := by
    dsimp [q₀]
    rw [← Real.rpow_mul hr.le, one_div, inv_mul_cancel₀ hγ.ne', Real.rpow_one]
  have hc_scale : c ≤ c₁ * q₀ ^ γ := by
    rw [hq₀γ, mul_comm]
    exact (div_le_iff₀ hc₁).mp (le_max_left _ _)
  have hC_scale : C' ≤ C₁ * q₀ ^ γ := by
    rw [hq₀γ, mul_comm]
    exact (div_le_iff₀ hC₁).mp (le_max_right _ _)
  let q := (q₀ + 1) / 2
  have hq : 0 < q := by dsimp [q]; linarith
  have hq1 : q < 1 := by dsimp [q]; linarith
  have hqGap : 0 < q - q₀ := by dsimp [q]; linarith
  let κ := η * q₀ ^ p / 2
  have hκ : 0 < κ := by dsimp [κ]; positivity
  have htLog : Filter.Tendsto (fun N : ℕ => Real.log (N : ℝ)) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have htGain : Filter.Tendsto (fun N : ℕ => κ * Real.log (N : ℝ) ^ p) Filter.atTop Filter.atTop :=
    ((tendsto_rpow_atTop hp).comp htLog).const_mul_atTop hκ
  have htCut : Filter.Tendsto (fun N : ℕ => (N : ℝ) ^ (q - q₀)) Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop hqGap).comp tendsto_natCast_atTop_atTop
  have hbudget (a L : ℝ) (ha : 0 < a) :
      ∀ᶠ N : ℕ in Filter.atTop, Real.log L + κ * Real.log (N : ℝ) ^ p ≤ a * Real.log (N : ℝ) := by
    have hlin := (htLog.const_mul_atTop (show 0 < a / 2 by positivity)).eventually_ge_atTop
      (Real.log L)
    have hpow := (((tendsto_rpow_atTop hp1).comp htLog).const_mul_atTop
      (show 0 < a / 2 by positivity)).eventually_ge_atTop κ
    filter_upwards [Filter.eventually_ge_atTop (2 : ℕ), hlin, hpow] with N hN hlin hpow
    have hL : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
    change κ ≤ (a / 2) * Real.log (N : ℝ) ^ (1 - p) at hpow
    change Real.log L ≤ (a / 2) * Real.log (N : ℝ) at hlin
    have hmul := mul_le_mul_of_nonneg_right hpow (Real.rpow_nonneg hL.le p)
    rw [mul_assoc, ← Real.rpow_add hL, sub_add_cancel, Real.rpow_one] at hmul
    linarith
  have hlarge : ∀ᶠ N : ℕ in Filter.atTop, ∀ u v : ℕ, u ≤ v → v ≤ N → ∀ t : ℝ,
      F γ N ^ (-c) ≤ |t| → |t| ≤ F γ N ^ C' →
        ‖∑ n ∈ Finset.Ioc u v, eC (t * F γ n)‖ ≤ N * Real.exp (-κ * Real.log N ^ p) := by
    filter_upwards [Filter.eventually_ge_atTop (2 : ℕ), htCut.eventually_ge_atTop (4 : ℝ),
      htGain.eventually_ge_atTop (Real.log (16 * D)), hbudget (1 - q) 4 (by linarith),
      hbudget q 32 hq] with N hN hcut hgain htail hendpoint
    intro u v huv hv t htlo hthi
    have hN₁ : (1 : ℝ) < N := by exact_mod_cast (show 1 < N by omega)
    have hNpos : (0 : ℝ) < N := zero_lt_one.trans hN₁
    have hL : 0 < Real.log (N : ℝ) := Real.log_pos hN₁
    have hLp : 0 ≤ Real.log (N : ℝ) ^ p := Real.rpow_nonneg hL.le _
    have hcut' : 4 * (N : ℝ) ^ q₀ ≤ (N : ℝ) ^ q := by
      calc
        _ ≤ (N : ℝ) ^ (q - q₀) * (N : ℝ) ^ q₀ :=
          mul_le_mul_of_nonneg_right hcut (Real.rpow_nonneg hNpos.le _)
        _ = _ := by rw [← Real.rpow_add hNpos, sub_add_cancel]
    let s := Real.exp (-κ * Real.log (N : ℝ) ^ p)
    have hs : 0 < s := Real.exp_pos _
    have htare : 4 * (N : ℝ) ^ q ≤ N * s := by
      calc
        _ = Real.exp (Real.log 4 + Real.log (N : ℝ) * q) := by
          rw [Real.exp_add, Real.exp_log (by norm_num : (0 : ℝ) < 4),
            ← Real.rpow_def_of_pos hNpos]
        _ ≤ Real.exp (Real.log (N : ℝ) + -κ * Real.log (N : ℝ) ^ p) :=
          Real.exp_le_exp.mpr (by nlinarith only [htail])
        _ = _ := by rw [Real.exp_add, Real.exp_log hNpos]
    have hsmall (m : ℕ) (hmcut : (N : ℝ) ^ q ≤ (m : ℝ)) :
        ‖LeanLab.ExceptionalSet.UpJ200.Decomp404e.phaseSum γ m t‖ ≤
          (m : ℝ) * (s / 8) := by
      let m₀ := m / 2
      have hmlarge : 4 ≤ m := by
        have hOne : 1 ≤ (N : ℝ) ^ q₀ := Real.one_le_rpow hN₁.le hq₀.le
        exact_mod_cast (show (4 : ℝ) ≤ (m : ℝ) by
          calc
            _ ≤ 4 * (N : ℝ) ^ q₀ := by linarith
            _ ≤ _ := hcut'.trans hmcut)
      have hm₀ : 1 ≤ m₀ := by dsimp [m₀]; omega
      have hm₀cut : (N : ℝ) ^ q₀ ≤ (m₀ : ℝ) := by
        have hm : (m : ℝ) ≤ 4 * (m₀ : ℝ) := by
          exact_mod_cast (show m ≤ 4 * m₀ by dsimp [m₀]; omega)
        linarith [(hcut'.trans hmcut).trans hm]
      have hm₀double : (N : ℝ) ^ q₀ ≤ 2 * (m₀ : ℝ) := by
        linarith [Nat.cast_nonneg (α := ℝ) m₀, hm₀cut]
      have hpow (x a : ℝ) (hx : (N : ℝ) ^ q₀ ≤ x) (ha : 0 ≤ a) :
          q₀ ^ a * Real.log (N : ℝ) ^ a ≤ Real.log x ^ a := by
        have hlog := Real.log_le_log (Real.rpow_pos_of_pos hNpos q₀) hx
        rw [Real.log_rpow hNpos] at hlog
        have hlog' : q₀ * Real.log (N : ℝ) ≤ Real.log x := by simpa [mul_comm] using hlog
        rw [← Real.mul_rpow hq₀.le hL.le]
        exact Real.rpow_le_rpow (mul_nonneg hq₀.le hL.le) hlog' ha
      have hscaledLog (x a b : ℝ) (hx : (N : ℝ) ^ q₀ ≤ x) (hab : a ≤ b * q₀ ^ γ)
          (hb : 0 ≤ b) : Real.log (N : ℝ) ^ γ * a ≤ Real.log x ^ γ * b := by
        calc
          _ ≤ Real.log (N : ℝ) ^ γ * (b * q₀ ^ γ) :=
            mul_le_mul_of_nonneg_left hab (Real.rpow_nonneg hL.le _)
          _ = (q₀ ^ γ * Real.log (N : ℝ) ^ γ) * b := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_right (hpow x γ hx hγ.le) hb
      have hlo : F γ (2 * (m₀ : ℝ)) ^ (-c₁) ≤ |t| := by
        refine le_trans ?_ htlo
        simp only [F, ← Real.exp_mul, Real.exp_le_exp]
        linarith [hscaledLog _ _ _ hm₀double hc_scale hc₁.le]
      have hhi : |t| ≤ F γ m₀ ^ C₁ := by
        refine hthi.trans ?_
        simp only [F, ← Real.exp_mul, Real.exp_le_exp]
        exact hscaledLog _ _ _ hm₀cut hC_scale hC₁.le
      have hcomp : D * Real.exp (-η * Real.log (m₀ : ℝ) ^ p) ≤ s / 16 := by
        apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 16)).mpr
        calc
          _ = Real.exp (-η * Real.log (m₀ : ℝ) ^ p + Real.log (16 * D)) := by
            rw [Real.exp_add, Real.exp_log (by positivity : 0 < 16 * D)]
            ring
          _ ≤ s := by
            apply Real.exp_le_exp.mpr
            have hgrow := mul_le_mul_of_nonneg_left (hpow _ p hm₀cut hp.le) hη.le
            dsimp only [κ] at hgain ⊢
            nlinarith only [hgrow, hgain]
      have htwo : (2 : ℝ) ≤ (m : ℝ) * (s / 16) := by
        have hmargin : (32 : ℝ) ≤ (N : ℝ) ^ q * s := by
          calc
            _ = Real.exp (Real.log 32) := (Real.exp_log (by norm_num)).symm
            _ ≤ Real.exp (Real.log (N : ℝ) * q + -κ * Real.log (N : ℝ) ^ p) :=
              Real.exp_le_exp.mpr (by nlinarith only [hendpoint])
            _ = _ := by rw [Real.exp_add, ← Real.rpow_def_of_pos hNpos]
        have h := mul_le_mul_of_nonneg_right hmcut hs.le
        linarith
      have hm₀m : (m₀ : ℝ) ≤ m := by exact_mod_cast (Nat.div_le_self m 2)
      have hmain : ‖LeanLab.ExceptionalSet.U1539.expSumF γ t m₀‖ ≤ (m : ℝ) * (s / 16) := by
        calc
          _ ≤ B * m₀ * Real.exp (-η * Real.log (m₀ : ℝ) ^ p) :=
            hsource m₀ hm₀ t hlo hhi
          _ ≤ D * m₀ * Real.exp (-η * Real.log (m₀ : ℝ) ^ p) := by gcongr
          _ = (m₀ : ℝ) * (D * Real.exp (-η * Real.log (m₀ : ℝ) ^ p)) := by ring
          _ ≤ (m₀ : ℝ) * (s / 16) := mul_le_mul_of_nonneg_left hcomp (Nat.cast_nonneg _)
          _ ≤ _ := mul_le_mul_of_nonneg_right hm₀m (by positivity)
      have ht' := LeanLab.ExceptionalSet.UpJ200.PhaseInterval446.phase_interval_norm_le γ t m
      change ‖LeanLab.ExceptionalSet.UpJ200.Decomp404e.phaseSum γ m t‖ ≤
        ‖LeanLab.ExceptionalSet.U1539.expSumF γ t m₀‖ + 2 at ht'
      linarith
    let L : ℕ := ⌊(N : ℝ) ^ q⌋₊
    have hsmall' (m : ℕ) (hm : L < m) (hmN : m ≤ N) :
        ‖∑ n ∈ Finset.Ioc (m / 2) m, eC (t * F γ n)‖ ≤ (m : ℝ) * (s / 8) := by
      have hmcut : (N : ℝ) ^ q ≤ (m : ℝ) := (Nat.lt_of_floor_lt hm).le
      simpa only [LeanLab.ExceptionalSet.UpJ200.Decomp404e.phaseSum] using hsmall m hmcut
    have hm := LeanLab.ExceptionalSet.SubintervalSum745.interval_norm_le_of_half_norm_le
      (fun n => eC (t * F γ n)) N L (s / 8) (by positivity)
      (fun n => by simp [LeanLab.ExceptionalSet.U1539.norm_eC]) hsmall' u v huv hv
    have hLle : (L : ℝ) ≤ (N : ℝ) ^ q := Nat.floor_le (Real.rpow_nonneg hNpos.le q)
    have huvN : (u : ℝ) + (v : ℝ) ≤ 2 * (N : ℝ) := by
      have h1 : (u : ℝ) ≤ (v : ℝ) := by exact_mod_cast huv
      have h2 : (v : ℝ) ≤ (N : ℝ) := by exact_mod_cast hv
      linarith
    have hfirst : 2 * ((u : ℝ) + (v : ℝ)) * (s / 8) ≤ (N : ℝ) * s / 2 := by
      calc
        2 * ((u : ℝ) + (v : ℝ)) * (s / 8) = ((u : ℝ) + (v : ℝ)) * (s / 4) := by ring
        _ ≤ (2 * (N : ℝ)) * (s / 4) :=
          mul_le_mul_of_nonneg_right huvN (by positivity)
        _ = (N : ℝ) * s / 2 := by ring
    have htailL : 2 * (L : ℝ) ≤ (N : ℝ) * s / 2 := by linarith [hLle, htare]
    exact hm.trans (by linarith)
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp hlarge
  let A := Real.exp (κ * Real.log (max N₀ 2 : ℕ) ^ p)
  have hA : 1 ≤ A := by
    apply Real.one_le_exp
    exact mul_nonneg hκ.le (Real.rpow_nonneg (Real.log_natCast_nonneg _) _)
  refine ⟨κ, A, hκ, zero_le_one.trans hA, fun N hN u v hu hv α htlo hthi => ?_⟩
  by_cases huv : u ≤ v
  · by_cases hNbig : N₀ ≤ N
    · exact (hN₀ N hNbig u v huv hv α htlo hthi).trans (by
        have hNexp : 0 ≤ (N : ℝ) * Real.exp (-κ * Real.log N ^ p) := by positivity
        change (N : ℝ) * Real.exp (-κ * Real.log N ^ p) ≤
          A * N * Real.exp (-κ * Real.log N ^ p)
        nlinarith only [mul_le_mul_of_nonneg_right hA hNexp])
    · have hcard : ‖∑ n ∈ Finset.Ioc u v, eC (α * F γ n)‖ ≤ (N : ℝ) := by
        calc
          _ ≤ ∑ n ∈ Finset.Ioc u v, ‖eC (α * F γ n)‖ := norm_sum_le _ _
          _ = ((v - u : ℕ) : ℝ) := by
            simp [LeanLab.ExceptionalSet.U1539.norm_eC, Nat.card_Ioc]
          _ ≤ _ := by exact_mod_cast (Nat.sub_le v u).trans hv
      have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
      have hNle : (N : ℝ) ≤ (max N₀ 2 : ℕ) := by
        exact_mod_cast (show N ≤ max N₀ 2 by omega)
      have hmono : Real.log (N : ℝ) ^ p ≤ Real.log (max N₀ 2 : ℕ) ^ p :=
        Real.rpow_le_rpow (Real.log_natCast_nonneg _)
          (Real.log_le_log hNpos hNle) hp.le
      have hbudget : 1 ≤ A * Real.exp (-κ * Real.log N ^ p) := by
        dsimp [A]
        rw [← Real.exp_add]
        apply Real.one_le_exp
        linarith [mul_le_mul_of_nonneg_left hmono hκ.le]
      apply hcard.trans
      change (N : ℝ) ≤ A * N * Real.exp (-κ * Real.log N ^ p)
      nlinarith only [mul_le_mul_of_nonneg_right hbudget (Nat.cast_nonneg (α := ℝ) N)]
  · rw [Finset.Ioc_eq_empty_of_le (le_of_not_ge huv), Finset.sum_empty, norm_zero]
    positivity

namespace Feed1122p2S133hj1b

/-- `M ≤ s (log N)^p` for all large `N`, when `p > 0` and `s > 0`. Proved. -/
theorem eventually_le_log_rpow (p s M : ℝ) (hp : 0 < p) (hs : 0 < s) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → M ≤ s * Real.log N ^ p := by
  have tL : Filter.Tendsto (fun N : ℕ => Real.log (N : ℝ) ^ p) Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop hp).comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp (tL.eventually_ge_atTop (M / s))
  refine ⟨N₀, fun N hN => ?_⟩
  have := hN₀ N hN
  rw [div_le_iff₀ hs] at this
  linarith

/-- `F(N)^r = exp(r (log N)^γ)`. -/
theorem F_rpow (γ r : ℝ) (N : ℕ) : F γ N ^ r = Real.exp (r * Real.log N ^ γ) := by
  rw [LeanLab.ExceptionalSet.BrudernPerelli1998.F, ← Real.exp_mul]; ring_nf

/-- `ℰ^r = exp(r κ (log N)^(3 - 2γ))`. -/
theorem calE_rpow (γ κ r : ℝ) (N : ℕ) :
    calE γ κ N ^ r = Real.exp (r * (κ * Real.log N ^ (3 - 2 * γ))) := by
  rw [LeanLab.ExceptionalSet.U1539.calE, ← Real.exp_mul]; ring_nf

/-- The bookkeeping of the reduction, proved. Given Theorem 2 on sub-blocks, for a fixed
sub-block `(u N, v N]` of `(N/2, N]`, a lower range `F(N)^(δ - 1) < |β|` and an upper range
`|β| ≤ m ℰ^p` or `|β| ≤ m X^δ`, the bound `N ℰ^(-q)` holds for small `κ`. Here the upper range is
encoded by its logarithm `log m + w` with `w ≤ (C'/2) (log N)^γ`. -/
theorem reduce (γ : ℝ) (h1 : 1 < γ) (h2 : γ < 3 / 2) (u v : ℕ → ℕ)
    (hu : ∀ N, N / 2 ≤ u N) (hv : ∀ N, v N ≤ N)
    (hT : ∀ c C' : ℝ, 0 < c → c < 1 → 0 < C' → C' < γ - 1 →
      ∃ κ' A : ℝ, 0 < κ' ∧ 0 ≤ A ∧ ∀ N : ℕ, 1 ≤ N → ∀ u v : ℕ, N / 2 ≤ u → v ≤ N →
        ∀ α : ℝ, F γ N ^ (-c) ≤ |α| → |α| ≤ F γ N ^ C' →
          ‖∑ n ∈ Finset.Ioc u v, eC (α * F γ n)‖ ≤
            A * N * Real.exp (-κ' * Real.log N ^ (3 - 2 * γ)))
    (q : ℝ) (hq : 0 < q) (hq2 : q ≤ 2) (m : ℝ) (hm : 0 < m)
    (W : ℝ → ℝ → ℕ → ℝ)
    (hW : ∀ δ κ, 0 < δ → δ < (γ - 1) / 4 → 0 < κ → κ ≤ (γ - 1) / 16 → ∀ N : ℕ, 3 ≤ N →
      W δ κ N ≤ ((γ - 1) / 4) * Real.log N ^ γ) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ < δ₀ →
      ∃ κ₀ : ℝ, 0 < κ₀ ∧ ∀ κ : ℝ, 0 < κ → κ ≤ κ₀ →
        ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ β : ℝ,
          F γ N ^ (δ - 1) < |β| → |β| ≤ m * Real.exp (W δ κ N) →
            ‖∑ n ∈ Finset.Ioc (u N) (v N), eC (β * F γ n)‖ ≤
              (N : ℝ) * calE γ κ N ^ (-q) := by
  have hγ : 0 < γ - 1 := by linarith
  refine ⟨(γ - 1) / 4, by linarith, fun δ hδ hδ0 => ?_⟩
  have hδ1 : δ < 1 := by linarith
  set C' : ℝ := (γ - 1) / 2 with hC'
  obtain ⟨κ', A, hκ', hA, hB⟩ := hT (1 - δ) C' (by linarith) (by linarith) (by linarith)
    (by linarith)
  refine ⟨min (κ' / 4) ((γ - 1) / 16), lt_min (by linarith) (by linarith),
    fun κ hκ hκ0 => ?_⟩
  have hκa : κ ≤ κ' / 4 := hκ0.trans (min_le_left _ _)
  have hκb : κ ≤ (γ - 1) / 16 := hκ0.trans (min_le_right _ _)
  obtain ⟨Na, hNa⟩ := eventually_le_log_rpow (3 - 2 * γ) (κ' / 2) (Real.log (max A 1))
    (by linarith) (by linarith)
  obtain ⟨Nb, hNb⟩ := eventually_le_log_rpow γ ((γ - 1) / 4) (Real.log m)
    (by linarith) (by linarith)
  refine ⟨max (max Na Nb) 3, fun N hN β hlo hhi => ?_⟩
  have hNa' : Na ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hN
  have hNb' : Nb ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hN
  have hN2 : 3 ≤ N := le_trans (le_max_right _ _) hN
  have hL0 : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N))
  set L : ℝ := Real.log N ^ (3 - 2 * γ) with hLdef
  have hL : 0 ≤ L := Real.rpow_nonneg hL0 _
  set G : ℝ := Real.log N ^ γ with hGdef
  -- lower range
  have hlow : F γ N ^ (-(1 - δ)) ≤ |β| := by
    have : (-(1 - δ)) = δ - 1 := by ring
    rw [this]; exact hlo.le
  -- upper range
  have hup : |β| ≤ F γ N ^ C' := by
    refine hhi.trans ?_
    rw [F_rpow]
    have hw := hW δ κ hδ hδ0 hκ hκb N hN2
    have hmm := hNb N hNb'
    calc m * Real.exp (W δ κ N) = Real.exp (Real.log m + W δ κ N) := by
          rw [Real.exp_add, Real.exp_log hm]
      _ ≤ Real.exp (C' * G) := by
          refine Real.exp_le_exp.mpr ?_
          rw [hC']; linarith
  have hmain := hB N (by omega) (u N) (v N) (hu N) (hv N) β hlow hup
  refine hmain.trans ?_
  -- absorption
  have hA1 : A ≤ Real.exp ((κ' / 2) * L) := by
    have h := hNa N hNa'
    calc A ≤ max A 1 := le_max_left _ _
      _ = Real.exp (Real.log (max A 1)) :=
          (Real.exp_log (lt_of_lt_of_le one_pos (le_max_right _ _))).symm
      _ ≤ Real.exp ((κ' / 2) * L) := Real.exp_le_exp.mpr h
  rw [calE_rpow]
  have hNn : (0 : ℝ) ≤ N := Nat.cast_nonneg _
  calc A * N * Real.exp (-κ' * L) ≤ Real.exp ((κ' / 2) * L) * N * Real.exp (-κ' * L) := by
        gcongr
    _ = N * Real.exp (-(κ' / 2) * L) := by
        rw [mul_comm (Real.exp _) (N : ℝ), mul_assoc, ← Real.exp_add]; ring_nf
    _ ≤ N * Real.exp (-q * (κ * L)) := by
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hNn
        have : q * κ ≤ κ' / 2 := by nlinarith
        nlinarith

/-- `1 ≤ log N` for `N ≥ 3`. -/
theorem one_le_log {N : ℕ} (hN : 3 ≤ N) : 1 ≤ Real.log N := by
  have h3 : (3 : ℝ) ≤ N := by exact_mod_cast hN
  rw [Real.le_log_iff_exp_le (by linarith)]
  have := Real.exp_one_lt_d9
  linarith

/-- The upper range `X^δ`, proved. -/
theorem W_F (γ : ℝ) (h1 : 1 < γ) : ∀ δ κ : ℝ, 0 < δ → δ < (γ - 1) / 4 → 0 < κ →
    κ ≤ (γ - 1) / 16 → ∀ N : ℕ, 3 ≤ N → δ * Real.log N ^ γ ≤ ((γ - 1) / 4) * Real.log N ^ γ := by
  intro δ κ _ hδ _ _ N hN
  exact mul_le_mul_of_nonneg_right hδ.le
    (Real.rpow_nonneg (by linarith [one_le_log hN]) _)

/-- The upper range `ℰ^p`, `p ≤ 2`, proved. -/
theorem W_E (γ : ℝ) (h1 : 1 < γ) (h2 : γ < 3 / 2) (p : ℝ) (hp : 0 ≤ p) (hp2 : p ≤ 2) :
    ∀ δ κ : ℝ, 0 < δ → δ < (γ - 1) / 4 → 0 < κ →
    κ ≤ (γ - 1) / 16 → ∀ N : ℕ, 3 ≤ N →
      p * (κ * Real.log N ^ (3 - 2 * γ)) ≤ ((γ - 1) / 4) * Real.log N ^ γ := by
  intro δ κ _ _ hκ hκb N hN
  have hl := one_le_log hN
  have hLG : Real.log N ^ (3 - 2 * γ) ≤ Real.log N ^ γ :=
    Real.rpow_le_rpow_of_exponent_le hl (by linarith)
  have hL0 : 0 ≤ Real.log N ^ (3 - 2 * γ) := Real.rpow_nonneg (by linarith) _
  have hpk : p * κ ≤ (γ - 1) / 4 := by nlinarith
  have hpk0 : 0 ≤ p * κ := by positivity
  calc p * (κ * Real.log N ^ (3 - 2 * γ)) = (p * κ) * Real.log N ^ (3 - 2 * γ) := by ring
    _ ≤ (p * κ) * Real.log N ^ γ := mul_le_mul_of_nonneg_left hLG hpk0
    _ ≤ ((γ - 1) / 4) * Real.log N ^ γ :=
        mul_le_mul_of_nonneg_right hpk (by linarith [hL0, hLG])

/-- The upper block `(3N/4, N]` as a filter of `(N/2, N]`. -/
theorem upper_block (N : ℕ) :
    (Finset.Ioc (N / 2) N).filter (fun n => ¬ n ≤ 3 * N / 4) = Finset.Ioc (3 * N / 4) N := by
  ext n; simp only [Finset.mem_filter, Finset.mem_Ioc]; omega

/-- The lower block `(N/2, 3N/4]` as a filter of `(N/2, N]`. -/
theorem lower_block (N : ℕ) :
    (Finset.Ioc (N / 2) N).filter (fun n => n ≤ 3 * N / 4) = Finset.Ioc (N / 2) (3 * N / 4) := by
  ext n; simp only [Finset.mem_filter, Finset.mem_Ioc]; omega

end Feed1122p2S133hj1b

namespace Feed1122p2S133hj1b

/-- `e(a + b) = e(a) e(b)`. -/
theorem eC_add (a b : ℝ) : eC (a + b) = eC a * eC b := by
  simp only [eC]
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- `‖e(x)‖ = 1`. -/
theorem norm_eC (x : ℝ) : ‖eC x‖ = 1 := by
  simp only [eC]
  rw [show (2 * (π : ℂ) * Complex.I * (x : ℂ)) = ((2 * π * x : ℝ) : ℂ) * Complex.I by
    push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

/-- The detector inserted into a block sum, proved, P0082 page 370 displays 40 and 41: for the
even parity of `[x n]` on any finite block `B` with at most `N` elements. -/
theorem parity_even_of_detector
    (hdet : ∃ C : ℝ, 0 < C ∧ ∀ H : ℕ, 1 ≤ H →
      ∃ (a : ℤ → ℂ) (q₀ : ℝ) (b : ℕ → ℂ),
        (∀ h, ‖a h‖ ≤ C) ∧ 0 ≤ q₀ ∧ q₀ ≤ C / H ∧ (∀ k, ‖b k‖ ≤ C) ∧
        ∀ x : ℝ,
          ‖(if Even ⌊x⌋ then (1 : ℂ) else 0) -
              ∑ h ∈ Finset.Icc (-(H : ℤ)) H, a h * eC (-((h : ℝ) / 2) * x)‖ ≤
            q₀ + (∑ k ∈ Finset.Icc (1 : ℕ) H, b k * eC ((k : ℝ) * x)).re) :
    ∃ C : ℝ, 0 < C ∧ ∀ (B : Finset ℕ) (x : ℕ → ℝ) (N H : ℕ), B.card ≤ N → 1 ≤ H → ∀ t : ℝ,
      ‖∑ n ∈ B.filter (fun n => Even ⌊x n⌋), eC (t * x n)‖ ≤
        C * ((N : ℝ) / H +
          ∑ h ∈ Finset.Icc (-(H : ℤ)) H, ‖∑ n ∈ B, eC ((t - (h : ℝ) / 2) * x n)‖ +
          ∑ k ∈ Finset.Icc (1 : ℕ) H, ‖∑ n ∈ B, eC ((k : ℝ) * x n)‖) := by
  obtain ⟨C, hC, hD⟩ := hdet
  refine ⟨C, hC, fun B x N H hcard hH t => ?_⟩
  obtain ⟨a, q₀, b, ha, hq0, hq, hb, hx⟩ := hD H hH
  set ind : ℕ → ℂ := fun n => if Even ⌊x n⌋ then (1 : ℂ) else 0 with hinddef
  set P : ℕ → ℂ := fun n =>
    ∑ h ∈ Finset.Icc (-(H : ℤ)) H, a h * eC (-((h : ℝ) / 2) * x n) with hPdef
  have hphase : ∑ n ∈ B.filter (fun n => Even ⌊x n⌋), eC (t * x n) =
      ∑ n ∈ B, ind n * eC (t * x n) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl (fun n _ => ?_)
    simp only [hinddef]
    split_ifs <;> simp
  have hsplit : ∑ n ∈ B, ind n * eC (t * x n) =
      ∑ n ∈ B, (ind n - P n) * eC (t * x n) + ∑ n ∈ B, P n * eC (t * x n) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun n _ => ?_)
    ring
  have hmain : ∑ n ∈ B, P n * eC (t * x n) =
      ∑ h ∈ Finset.Icc (-(H : ℤ)) H, a h * ∑ n ∈ B, eC ((t - (h : ℝ) / 2) * x n) := by
    simp only [hPdef, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun h _ => ?_)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun n _ => ?_)
    rw [mul_assoc, ← eC_add]
    congr 2
    ring
  have hmain_le : ‖∑ n ∈ B, P n * eC (t * x n)‖ ≤
      C * ∑ h ∈ Finset.Icc (-(H : ℤ)) H, ‖∑ n ∈ B, eC ((t - (h : ℝ) / 2) * x n)‖ := by
    rw [hmain, Finset.mul_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum (fun h _ => ?_))
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (ha h) (norm_nonneg _)
  have herr_pt : ∀ n ∈ B, ‖(ind n - P n) * eC (t * x n)‖ ≤
      q₀ + (∑ k ∈ Finset.Icc (1 : ℕ) H, b k * eC ((k : ℝ) * x n)).re := by
    intro n _
    rw [norm_mul, norm_eC, mul_one]
    exact hx (x n)
  have herr : ‖∑ n ∈ B, (ind n - P n) * eC (t * x n)‖ ≤
      B.card * q₀ + ∑ k ∈ Finset.Icc (1 : ℕ) H, C * ‖∑ n ∈ B, eC ((k : ℝ) * x n)‖ := by
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum herr_pt).trans ?_)
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
    refine add_le_add le_rfl ?_
    rw [← Complex.re_sum, Finset.sum_comm]
    refine (Complex.re_le_norm _).trans ((norm_sum_le _ _).trans
      (Finset.sum_le_sum (fun k _ => ?_)))
    rw [← Finset.mul_sum, norm_mul]
    exact mul_le_mul_of_nonneg_right (hb k) (norm_nonneg _)
  have hcard' : (B.card : ℝ) ≤ N := by exact_mod_cast hcard
  have hq' : (B.card : ℝ) * q₀ ≤ C * ((N : ℝ) / H) := by
    calc (B.card : ℝ) * q₀ ≤ N * (C / H) :=
          mul_le_mul hcard' hq hq0 (Nat.cast_nonneg _)
      _ = C * ((N : ℝ) / H) := by ring
  rw [hphase, hsplit]
  refine (norm_add_le _ _).trans ?_
  have e1 := herr
  rw [← Finset.mul_sum] at e1
  have e2 := hmain_le
  nlinarith [e1, e2, hq']

/-- Both parities, proved: the odd parity is the full block minus the even parity, and the
full block is the term `h = 0` of the shifted sums. -/
theorem parity_of_detector
    (hdet : ∃ C : ℝ, 0 < C ∧ ∀ H : ℕ, 1 ≤ H →
      ∃ (a : ℤ → ℂ) (q₀ : ℝ) (b : ℕ → ℂ),
        (∀ h, ‖a h‖ ≤ C) ∧ 0 ≤ q₀ ∧ q₀ ≤ C / H ∧ (∀ k, ‖b k‖ ≤ C) ∧
        ∀ x : ℝ,
          ‖(if Even ⌊x⌋ then (1 : ℂ) else 0) -
              ∑ h ∈ Finset.Icc (-(H : ℤ)) H, a h * eC (-((h : ℝ) / 2) * x)‖ ≤
            q₀ + (∑ k ∈ Finset.Icc (1 : ℕ) H, b k * eC ((k : ℝ) * x)).re) :
    ∃ C : ℝ, 0 < C ∧ ∀ (j : ℤ), (j = 0 ∨ j = 1) →
      ∀ (B : Finset ℕ) (x : ℕ → ℝ) (N H : ℕ), B.card ≤ N → 1 ≤ H → ∀ t : ℝ,
      ‖∑ n ∈ B.filter (fun n => Even (⌊x n⌋ + j)), eC (t * x n)‖ ≤
        C * ((N : ℝ) / H +
          ∑ h ∈ Finset.Icc (-(H : ℤ)) H, ‖∑ n ∈ B, eC ((t - (h : ℝ) / 2) * x n)‖ +
          ∑ k ∈ Finset.Icc (1 : ℕ) H, ‖∑ n ∈ B, eC ((k : ℝ) * x n)‖) := by
  obtain ⟨C, hC, hE⟩ := parity_even_of_detector hdet
  refine ⟨C + 1, by linarith, fun j hj B x N H hcard hH t => ?_⟩
  set R : ℝ := (N : ℝ) / H +
    ∑ h ∈ Finset.Icc (-(H : ℤ)) H, ‖∑ n ∈ B, eC ((t - (h : ℝ) / 2) * x n)‖ +
    ∑ k ∈ Finset.Icc (1 : ℕ) H, ‖∑ n ∈ B, eC ((k : ℝ) * x n)‖ with hRdef
  have hE' := hE B x N H hcard hH t
  have hR0 : 0 ≤ R := by
    rw [hRdef]
    have : (0 : ℝ) ≤ (N : ℝ) / H := by positivity
    have h2 : 0 ≤ ∑ h ∈ Finset.Icc (-(H : ℤ)) H, ‖∑ n ∈ B, eC ((t - (h : ℝ) / 2) * x n)‖ :=
      Finset.sum_nonneg (fun _ _ => norm_nonneg _)
    have h3 : 0 ≤ ∑ k ∈ Finset.Icc (1 : ℕ) H, ‖∑ n ∈ B, eC ((k : ℝ) * x n)‖ :=
      Finset.sum_nonneg (fun _ _ => norm_nonneg _)
    linarith
  rcases hj with rfl | rfl
  · simp only [add_zero]
    calc _ ≤ C * R := hE'
      _ ≤ (C + 1) * R := by nlinarith
  · -- the full block is the `h = 0` term
    have h0 : ‖∑ n ∈ B, eC (t * x n)‖ ≤
        ∑ h ∈ Finset.Icc (-(H : ℤ)) H, ‖∑ n ∈ B, eC ((t - (h : ℝ) / 2) * x n)‖ := by
      have hmem : (0 : ℤ) ∈ Finset.Icc (-(H : ℤ)) H := by
        rw [Finset.mem_Icc]; constructor <;> omega
      have := Finset.single_le_sum (f := fun h : ℤ => ‖∑ n ∈ B, eC ((t - (h : ℝ) / 2) * x n)‖)
        (fun _ _ => norm_nonneg _) hmem
      simpa using this
    have hsplit : ∑ n ∈ B.filter (fun n => Even (⌊x n⌋ + 1)), eC (t * x n) =
        ∑ n ∈ B, eC (t * x n) - ∑ n ∈ B.filter (fun n => Even ⌊x n⌋), eC (t * x n) := by
      rw [eq_sub_iff_add_eq, ← Finset.sum_filter_add_sum_filter_not B (fun n => Even ⌊x n⌋),
        add_comm]
      congr 1
      refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext n
      simp only [Finset.mem_filter, Int.even_add_one]
    rw [hsplit]
    have hR1 : ‖∑ n ∈ B, eC (t * x n)‖ ≤ R := by
      rw [hRdef]
      have : (0 : ℝ) ≤ (N : ℝ) / H := by positivity
      have h3 : 0 ≤ ∑ k ∈ Finset.Icc (1 : ℕ) H, ‖∑ n ∈ B, eC ((k : ℝ) * x n)‖ :=
        Finset.sum_nonneg (fun _ _ => norm_nonneg _)
      linarith
    calc _ ≤ ‖∑ n ∈ B, eC (t * x n)‖ +
          ‖∑ n ∈ B.filter (fun n => Even ⌊x n⌋), eC (t * x n)‖ := norm_sub_le _ _
      _ ≤ R + C * R := add_le_add hR1 hE'
      _ = (C + 1) * R := by ring

end Feed1122p2S133hj1b

namespace Feed1122p2S133hj1b

/-- The parity filtered block phase is small once every shifted sum and every integer frequency
sum up to `2 ℰ` is at most `N ℰ^(-2)`, with `ℰ = exp u`. Proved bookkeeping of P0082 page 370,
the last paragraph of section 7, with the truncation `H = ⌈ℰ⌉`. -/
theorem parity_absorb (Cd : ℝ) (hCd : 0 < Cd)
    (hP : ∀ (j : ℤ), (j = 0 ∨ j = 1) →
      ∀ (B : Finset ℕ) (x : ℕ → ℝ) (N H : ℕ), B.card ≤ N → 1 ≤ H → ∀ t : ℝ,
      ‖∑ n ∈ B.filter (fun n => Even (⌊x n⌋ + j)), eC (t * x n)‖ ≤
        Cd * ((N : ℝ) / H +
          ∑ h ∈ Finset.Icc (-(H : ℤ)) H, ‖∑ n ∈ B, eC ((t - (h : ℝ) / 2) * x n)‖ +
          ∑ k ∈ Finset.Icc (1 : ℕ) H, ‖∑ n ∈ B, eC ((k : ℝ) * x n)‖))
    (j : ℤ) (hj : j = 0 ∨ j = 1) (B : Finset ℕ) (x : ℕ → ℝ) (N : ℕ) (hB : B.card ≤ N)
    (t u : ℝ) (hu : 0 ≤ u) (hK : 8 * Cd ≤ Real.exp (u / 6))
    (hshift : ∀ h : ℤ, (|h| : ℝ) ≤ 2 * Real.exp u →
      ‖∑ n ∈ B, eC ((t - (h : ℝ) / 2) * x n)‖ ≤ N * Real.exp (-2 * u))
    (hint : ∀ k : ℕ, 1 ≤ k → (k : ℝ) ≤ 2 * Real.exp u →
      ‖∑ n ∈ B, eC ((k : ℝ) * x n)‖ ≤ N * Real.exp (-2 * u)) :
    ‖∑ n ∈ B.filter (fun n => Even (⌊x n⌋ + j)), eC (t * x n)‖ ≤
      N * Real.exp (-(5 / 6) * u) := by
  set e : ℝ := Real.exp u with hedef
  have he1 : 1 ≤ e := Real.one_le_exp hu
  have hepos : 0 < e := Real.exp_pos u
  set H : ℕ := ⌈e⌉₊ with hHdef
  have hHge : e ≤ (H : ℝ) := Nat.le_ceil _
  have hHle : (H : ℝ) ≤ e + 1 := (Nat.ceil_lt_add_one hepos.le).le
  have hH1 : 1 ≤ H := by
    have : (1 : ℝ) ≤ H := le_trans he1 hHge
    exact_mod_cast this
  have hHpos : (0 : ℝ) < H := by exact_mod_cast hH1
  set m : ℝ := Real.exp (-u) with hmdef
  have hm0 : 0 < m := Real.exp_pos _
  have hme : m * e = 1 := by rw [hmdef, hedef, ← Real.exp_add]; simp
  have hm2 : Real.exp (-2 * u) = m * m := by
    rw [hmdef, ← Real.exp_add]; ring_nf
  have hNn : (0 : ℝ) ≤ N := Nat.cast_nonneg _
  set X : ℝ := (N : ℝ) * Real.exp (-2 * u) with hXdef
  have hX0 : 0 ≤ X := by positivity
  have hS1 : ∑ h ∈ Finset.Icc (-(H : ℤ)) H, ‖∑ n ∈ B, eC ((t - (h : ℝ) / 2) * x n)‖ ≤
      (2 * (H : ℝ) + 1) * X := by
    have hb : ∀ h ∈ Finset.Icc (-(H : ℤ)) H,
        ‖∑ n ∈ B, eC ((t - (h : ℝ) / 2) * x n)‖ ≤ X := by
      intro h hh
      rw [Finset.mem_Icc] at hh
      refine hshift h ?_
      have : |h| ≤ (H : ℤ) := abs_le.mpr hh
      have : (|h| : ℝ) ≤ H := by exact_mod_cast this
      linarith
    refine (Finset.sum_le_card_nsmul _ _ X hb).trans ?_
    rw [nsmul_eq_mul, Int.card_Icc]
    have h' : ((H : ℤ) + 1 - -(H : ℤ)).toNat = 2 * H + 1 := by omega
    rw [h']; push_cast; exact le_rfl
  have hS2 : ∑ k ∈ Finset.Icc (1 : ℕ) H, ‖∑ n ∈ B, eC ((k : ℝ) * x n)‖ ≤ (H : ℝ) * X := by
    have hb : ∀ k ∈ Finset.Icc (1 : ℕ) H, ‖∑ n ∈ B, eC ((k : ℝ) * x n)‖ ≤ X := by
      intro k hk
      rw [Finset.mem_Icc] at hk
      refine hint k hk.1 ?_
      have : (k : ℝ) ≤ H := by exact_mod_cast hk.2
      linarith
    refine (Finset.sum_le_card_nsmul _ _ X hb).trans ?_
    rw [nsmul_eq_mul, Nat.card_Icc]; simp
  have hmain := hP j hj B x N H hB hH1 t
  have hNH : (N : ℝ) / H ≤ N * m := by
    rw [div_le_iff₀ hHpos]
    have : (N : ℝ) * m * e ≤ N * m * H := mul_le_mul_of_nonneg_left hHge (by positivity)
    have h' : (N : ℝ) * m * e = N := by rw [mul_assoc, hme, mul_one]
    linarith
  have hX : (3 * (H : ℝ) + 1) * X ≤ 7 * N * m := by
    have h7 : 3 * (H : ℝ) + 1 ≤ 7 * e := by linarith
    calc (3 * (H : ℝ) + 1) * X ≤ (7 * e) * X := mul_le_mul_of_nonneg_right h7 hX0
      _ = 7 * N * m * (m * e) := by rw [hXdef, hm2]; ring
      _ = 7 * N * m := by rw [hme, mul_one]
  have hrhs : Real.exp (-(5 / 6) * u) = Real.exp (u / 6) * m := by
    rw [hmdef, ← Real.exp_add]; ring_nf
  rw [hrhs]
  calc _ ≤ Cd * ((N : ℝ) / H + (2 * (H : ℝ) + 1) * X + (H : ℝ) * X) := by
        refine hmain.trans (mul_le_mul_of_nonneg_left ?_ hCd.le)
        linarith
    _ ≤ Cd * (8 * (N * m)) := by
        refine mul_le_mul_of_nonneg_left ?_ hCd.le
        nlinarith
    _ = (8 * Cd) * (N * m) := by ring
    _ ≤ Real.exp (u / 6) * (N * m) :=
        mul_le_mul_of_nonneg_right hK (by positivity)
    _ = N * (Real.exp (u / 6) * m) := by ring

end Feed1122p2S133hj1b

namespace Feed1122p2S133hj1b

/-- The block phase with phase `x n - j` has the norm of the block phase with phase `x n`. -/
theorem blockPhase_shift_norm (s : Finset ℕ) (x : ℕ → ℝ) (j : ℤ) (t : ℝ) :
    ‖blockPhase s (fun n => x n - (j : ℝ)) t‖ = ‖∑ n ∈ s, eC (t * x n)‖ := by
  have : blockPhase s (fun n => x n - (j : ℝ)) t = (∑ n ∈ s, eC (t * x n)) * eC (-(t * j)) := by
    rw [blockPhase, Finset.sum_mul]
    refine Finset.sum_congr rfl (fun n _ => ?_)
    rw [← eC_add]; congr 1; ring
  rw [this, norm_mul, norm_eC, mul_one]

/-- The parity condition and a block condition commute. -/
theorem filter_parity_comm (S : Finset ℕ) (p : ℕ → Prop) [DecidablePred p] (γ : ℝ) (j : ℤ) :
    (S.filter (fun n => Even (nu γ n + j))).filter p =
      (S.filter p).filter (fun n : ℕ => Even (⌊F γ (n : ℝ)⌋ + j)) := by
  ext n
  simp only [Finset.mem_filter]
  have hnu : nu γ n = ⌊F γ (n : ℝ)⌋ := rfl
  rw [hnu]
  tauto

/-- `2 ℰ ≤ ℰ^2` once `ℰ ≥ 2`, and `2 ℰ ≤ X^δ` once `κ ≤ δ/2` and `N` is large. -/
theorem two_E_le_F (γ : ℝ) (h1 : 1 < γ) (h2 : γ < 3 / 2) (δ : ℝ) (hδ : 0 < δ) :
    ∃ N₁ : ℕ, ∀ κ : ℝ, 0 < κ → κ ≤ δ / 2 → ∀ N : ℕ, N₁ ≤ N →
      2 * calE γ κ N ≤ F γ N ^ δ := by
  obtain ⟨Na, hNa⟩ := eventually_le_log_rpow γ (δ / 2) (Real.log 2) (by linarith) (by linarith)
  refine ⟨max Na 3, fun κ hκ hκδ N hN => ?_⟩
  have hN3 : 3 ≤ N := le_trans (le_max_right _ _) hN
  have hl := one_le_log hN3
  have hLG : Real.log N ^ (3 - 2 * γ) ≤ Real.log N ^ γ :=
    Real.rpow_le_rpow_of_exponent_le hl (by linarith)
  have hL0 : 0 ≤ Real.log N ^ (3 - 2 * γ) := Real.rpow_nonneg (by linarith) _
  have h2' := hNa N (le_trans (le_max_left _ _) hN)
  rw [F_rpow, LeanLab.ExceptionalSet.U1539.calE]
  calc 2 * Real.exp (κ * Real.log N ^ (3 - 2 * γ))
      = Real.exp (Real.log 2 + κ * Real.log N ^ (3 - 2 * γ)) := by
        rw [Real.exp_add, Real.exp_log (by norm_num)]
    _ ≤ Real.exp (δ * Real.log N ^ γ) := by
        refine Real.exp_le_exp.mpr ?_
        have : κ * Real.log N ^ (3 - 2 * γ) ≤ (δ / 2) * Real.log N ^ γ :=
          mul_le_mul hκδ hLG hL0 (by linarith)
        linarith

/-- The common analytic core of the parity leaves, proved from the detector and the sub-block
Theorem 2: if every shifted sum `S(t - h/2)`, `|h| ≤ 2 ℰ`, over the block is at most `N ℰ^(-2)`,
then the parity filtered block phase is at most `N ℰ^(-5/6)`. P0082 page 370. -/
theorem parity_core (γ : ℝ) (h1 : 1 < γ) (h2 : γ < 3 / 2) (u v : ℕ → ℕ)
    (hu : ∀ N, N / 2 ≤ u N) (hv : ∀ N, v N ≤ N)
    (hT : ∀ c C' : ℝ, 0 < c → c < 1 → 0 < C' → C' < γ - 1 →
      ∃ κ' A : ℝ, 0 < κ' ∧ 0 ≤ A ∧ ∀ N : ℕ, 1 ≤ N → ∀ u v : ℕ, N / 2 ≤ u → v ≤ N →
        ∀ α : ℝ, F γ N ^ (-c) ≤ |α| → |α| ≤ F γ N ^ C' →
          ‖∑ n ∈ Finset.Ioc u v, eC (α * F γ n)‖ ≤
            A * N * Real.exp (-κ' * Real.log N ^ (3 - 2 * γ)))
    (hdet : ∃ C : ℝ, 0 < C ∧ ∀ H : ℕ, 1 ≤ H →
      ∃ (a : ℤ → ℂ) (q₀ : ℝ) (b : ℕ → ℂ),
        (∀ h, ‖a h‖ ≤ C) ∧ 0 ≤ q₀ ∧ q₀ ≤ C / H ∧ (∀ k, ‖b k‖ ≤ C) ∧
        ∀ x : ℝ,
          ‖(if Even ⌊x⌋ then (1 : ℂ) else 0) -
              ∑ h ∈ Finset.Icc (-(H : ℤ)) H, a h * eC (-((h : ℝ) / 2) * x)‖ ≤
            q₀ + (∑ k ∈ Finset.Icc (1 : ℕ) H, b k * eC ((k : ℝ) * x)).re)
    (j : ℤ) (hj : j = 0 ∨ j = 1) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ < δ₀ →
      ∃ κ₀ : ℝ, 0 < κ₀ ∧ ∀ κ : ℝ, 0 < κ → κ ≤ κ₀ →
        ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ t : ℝ,
          (∀ h : ℤ, (|h| : ℝ) ≤ 2 * calE γ κ N →
            ‖∑ n ∈ Finset.Ioc (u N) (v N), eC ((t - (h : ℝ) / 2) * F γ n)‖ ≤
              (N : ℝ) * calE γ κ N ^ (-2 : ℝ)) →
          ‖∑ n ∈ (Finset.Ioc (u N) (v N)).filter (fun n : ℕ => Even (⌊F γ (n : ℝ)⌋ + j)),
              eC (t * F γ n)‖ ≤ (N : ℝ) * calE γ κ N ^ (-(5 / 6) : ℝ) := by
  obtain ⟨Cd, hCd, hP⟩ := parity_of_detector hdet
  obtain ⟨δ₀, hδ₀, R⟩ := reduce γ h1 h2 u v hu hv hT 2 (by norm_num) le_rfl 2 (by norm_num)
    (fun _ κ N => 1 * (κ * Real.log N ^ (3 - 2 * γ)))
    (W_E γ h1 h2 1 (by norm_num) (by norm_num))
  refine ⟨min δ₀ 1, lt_min hδ₀ one_pos, fun δ hδ hδl => ?_⟩
  obtain ⟨κ₀, hκ₀, R2⟩ := R δ hδ (hδl.trans_le (min_le_left _ _))
  have hδ1 : δ < 1 := hδl.trans_le (min_le_right _ _)
  refine ⟨κ₀, hκ₀, fun κ hκ hκl => ?_⟩
  obtain ⟨N₁, R3⟩ := R2 κ hκ hκl
  obtain ⟨N₂, hN₂⟩ := eventually_le_log_rpow (3 - 2 * γ) (κ / 6) (Real.log (max (8 * Cd) 1))
    (by linarith) (by linarith)
  refine ⟨max (max N₁ N₂) 3, fun N hN t hshift => ?_⟩
  have hN1 : N₁ ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hN
  have hN2 : N₂ ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hN
  have hN3 : 3 ≤ N := le_trans (le_max_right _ _) hN
  have hl := one_le_log hN3
  set L : ℝ := Real.log N ^ (3 - 2 * γ) with hLdef
  have hL0 : 0 ≤ L := Real.rpow_nonneg (by linarith) _
  have hE : calE γ κ N = Real.exp (κ * L) := rfl
  have hcard : ((Finset.Ioc (u N) (v N))).card ≤ N := by
    rw [Nat.card_Ioc]; have := hv N; omega
  have hK : 8 * Cd ≤ Real.exp (κ * L / 6) := by
    have h := hN₂ N hN2
    calc 8 * Cd ≤ max (8 * Cd) 1 := le_max_left _ _
      _ = Real.exp (Real.log (max (8 * Cd) 1)) :=
          (Real.exp_log (lt_of_lt_of_le one_pos (le_max_right _ _))).symm
      _ ≤ Real.exp (κ * L / 6) := Real.exp_le_exp.mpr (by rw [hLdef]; linarith)
  have hF1 : F γ N ^ (δ - 1) < 1 := by
    have hF : 1 < F γ N := by
      rw [LeanLab.ExceptionalSet.BrudernPerelli1998.F]
      rw [← Real.exp_zero]
      exact Real.exp_lt_exp.mpr (Real.rpow_pos_of_pos (by linarith) _)
    exact Real.rpow_lt_one_of_one_lt_of_neg hF (by linarith)
  have key := parity_absorb Cd hCd hP j hj (Finset.Ioc (u N) (v N)) (fun n => F γ n) N hcard t
    (κ * L) (by positivity) hK ?_ ?_
  · rw [calE_rpow, ← hLdef]
    exact key
  · intro h hh
    have := hshift h (by rw [hE]; exact hh)
    rw [calE_rpow, ← hLdef] at this
    exact this
  · intro k hk1 hk2
    have hk : (1 : ℝ) ≤ k := by exact_mod_cast hk1
    have := R3 N hN1 (k : ℝ) (by rw [abs_of_nonneg (by linarith)]; linarith)
      (by rw [abs_of_nonneg (by linarith)]; simpa [hLdef] using hk2)
    rw [calE_rpow, ← hLdef] at this
    exact this

end Feed1122p2S133hj1b

/-- `feed1122_high_j1_theorem2_block`, statement verbatim, from the sub-block Theorem 2 leaf
`leaf_theorem2_subblock_S133hj1b` and the proved bookkeeping `Feed1122p2S133hj1b.reduce`. -/
theorem feed1122_high_j1_theorem2_block_split (γ : ℝ) (h1 : 1 < γ) (h2 : γ < 3 / 2) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ < δ₀ →
      ∃ κ₀ : ℝ, 0 < κ₀ ∧ ∀ κ : ℝ, 0 < κ → κ ≤ κ₀ →
        ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ β : ℝ,
          F γ N ^ (δ - 1) < |β| → |β| ≤ 2 * F γ N ^ δ →
            ‖∑ n ∈ (Finset.Ioc (N / 2) N).filter (fun n => ¬ n ≤ 3 * N / 4),
                eC (β * F γ n)‖ ≤ (N : ℝ) * calE γ κ N ^ (-2 : ℝ) := by
  obtain ⟨δ₀, hδ₀, H⟩ := Feed1122p2S133hj1b.reduce γ h1 h2 (fun N => 3 * N / 4) (fun N => N)
    (fun N => by omega) (fun N => le_rfl) (leaf_theorem2_subblock_S133hj1b γ h1 h2) 2 (by norm_num)
    le_rfl 2 (by norm_num) (fun δ _ N => δ * Real.log N ^ γ) (Feed1122p2S133hj1b.W_F γ h1)
  refine ⟨δ₀, hδ₀, fun δ hδ hδl => ?_⟩
  obtain ⟨κ₀, hκ₀, K⟩ := H δ hδ hδl
  refine ⟨κ₀, hκ₀, fun κ hκ hκl => ?_⟩
  obtain ⟨N₀, hN⟩ := K κ hκ hκl
  refine ⟨N₀, fun N hN0 β hlo hhi => ?_⟩
  rw [Feed1122p2S133hj1b.upper_block]
  refine hN N hN0 β hlo ?_
  rw [← Feed1122p2S133hj1b.F_rpow]
  exact hhi

/-- The split matches the parent statement exactly. -/
example : type_of% @feed1122_high_j1_theorem2_block_split = type_of% @feed1122_high_j1_theorem2_block := rfl

/-- `feed1122_high_j1_parity_removal`, statement verbatim, from the detector leaf `leaf_parity_detector_S133hj1b` and the
sub-block Theorem 2 leaf `leaf_theorem2_subblock_S133hj1b`, through the proved
`Feed1122p2S133hj1b.parity_core`: the hypothesis on the shifts `|h| ≤ X^δ` covers `|h| ≤ 2 ℰ` once
`κ ≤ δ/2`. -/
theorem feed1122_high_j1_parity_removal_split (γ : ℝ) (h1 : 1 < γ) (h2 : γ < 3 / 2) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ < δ₀ →
      ∃ κ₀ : ℝ, 0 < κ₀ ∧ ∀ κ : ℝ, 0 < κ → κ ≤ κ₀ →
        ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ t : ℝ,
          (∀ h : ℤ, (|h| : ℝ) ≤ F γ N ^ δ →
            ‖∑ n ∈ (Finset.Ioc (N / 2) N).filter (fun n => ¬ n ≤ 3 * N / 4),
                eC ((t + (h : ℝ) / 2) * F γ n)‖ ≤ (N : ℝ) * calE γ κ N ^ (-2 : ℝ)) →
          ‖blockPhase (indices_high_j1 γ N) (fun n => F γ n - (1 : ℤ)) t‖ ≤
            (N : ℝ) * calE γ κ N ^ (-(5 / 6 : ℝ)) := by
  obtain ⟨δ₀, hδ₀, P⟩ := Feed1122p2S133hj1b.parity_core γ h1 h2 (fun N => 3 * N / 4) (fun N => N)
    (fun N => by omega) (fun N => le_rfl) (leaf_theorem2_subblock_S133hj1b γ h1 h2)
    leaf_parity_detector_S133hj1b 1 (Or.inr rfl)
  refine ⟨δ₀, hδ₀, fun δ hδ hδl => ?_⟩
  obtain ⟨κ₀, hκ₀, P2⟩ := P δ hδ hδl
  obtain ⟨N₁, h2E⟩ := Feed1122p2S133hj1b.two_E_le_F γ h1 h2 δ hδ
  refine ⟨min κ₀ (δ / 2), lt_min hκ₀ (by linarith), fun κ hκ hκl => ?_⟩
  obtain ⟨N₀, P3⟩ := P2 κ hκ (hκl.trans (min_le_left _ _))
  refine ⟨max N₀ N₁, fun N hN t hyp => ?_⟩
  rw [Feed1122p2S133hj1b.blockPhase_shift_norm (indices_high_j1 γ N) (fun n => F γ n) 1 t, indices_high_j1,
    Feed1122p2S133hj1b.filter_parity_comm, Feed1122p2S133hj1b.upper_block]
  refine P3 N (le_trans (le_max_left _ _) hN) t (fun h hh => ?_)
  have hF := h2E κ hκ (hκl.trans (min_le_right _ _)) N (le_trans (le_max_right _ _) hN)
  have hy := hyp (-h) (by push_cast; rw [abs_neg]; exact hh.trans hF)
  rw [Feed1122p2S133hj1b.upper_block] at hy
  have e : ∀ n : ℕ, (t + (((-h : ℤ) : ℝ)) / 2) * F γ n = (t - (h : ℝ) / 2) * F γ n := by
    intro n; push_cast; ring
  simp only [e] at hy
  exact hy

/-- The split matches the parent statement exactly. -/
example : type_of% @feed1122_high_j1_parity_removal_split = type_of% @feed1122_high_j1_parity_removal := rfl

#print axioms Feed1122p2S133hj1b.parity_core
#print axioms Feed1122p2S133hj1b.reduce
#print axioms Feed1122p2S133hj1b.parity_absorb

end LeanLab.ExceptionalSet.Decomp553d
