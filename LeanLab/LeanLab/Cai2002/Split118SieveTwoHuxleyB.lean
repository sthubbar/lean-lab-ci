/-
Split118SieveTwoHuxleyB: the HARD LEAF leaf118TwoH_prime_sum of Split118SieveTwoHuxley.lean split
along Cai 2002, P0044, pages 603 to 604, display 4.13. ROUTE BURST S9 burst-20261210, KEEP GOING.
The paper writes e = p1 p2 with N^(1/11) ≤ p1 < N^(1/3.29) ≤ p2 < (N / p1)^(1/2), replaces
log ((N - N^θ) / e) by log (N / e) with a factor 1 + o(1), and evaluates the double prime sum by
the prime number theorem and integration by parts as an integral in a = log p1 / log N,
b = log p2 / log N; the b integral of 1 / (b (1 - a - b)) from 1/3.29 to (1 - a)/2 is
log (2.29 - 3.29 a) / (1 - a), and the substitution s = (1 - a) / a turns the a integral of
log (2.29 - 3.29 a) / (a (1 - a)) from 1/11 to 1/3.29 into the integral of display 4.13.
* huxB_e_lt and huxB_log_compare, PROVED: the 1 + o(1) replacement of the logarithm.
* leaf118TwoHB_pair_sum, PROVED: the prime number theorem step, the sum over e of
  1 / (e log (N / e)) at most (J + δ) / log N with J the integral in a, by delegation to the
  display 4.13 chain of Split118SieveTwoHuxleyPS.lean, whose generic PNT partial summation
  leaf118TwoH_pnt_weighted is PROVED there, plus the step from the sum over e to the double sum
  over the pairs proved in this file.
* huxB_subst, PROVED: J equals the integral of display 4.13, the substitution s = (1 - a)/a,
  placed above leaf118TwoHB_pair_sum so that the delegation can use it.
* huxB_integral_nonneg, PROVED, and leaf118TwoH_prime_sum_of_split, PROVED from the one LEAF:
  the exact statement of leaf118TwoH_prime_sum.
No new definition. AI wrote the Lean code. Binary Goldbach is open.
-/
import LeanLab.Cai2002.Split118SieveTwoHuxley
import LeanLab.Cai2002.Split118SieveTwoHuxleyPS

open Finset Real
noncomputable section
namespace LeanLab.Cai2002

/-- For e = p1 p2 in E, e > 0 and e ^ 2 < N ^ (4/3): p2 < (N / p1)^(1/2) gives e ^ 2 < p1 N, and
p1 < N^(1/3.29) ≤ N^(1/3). PROVED. -/
theorem huxB_e_lt (N : ℕ) (hN : 1 ≤ N) (e : ℕ) (he : e ∈ caiE118Two N) :
    0 < e ∧ (e : ℝ) ^ 2 < (N : ℝ) ^ (4 / 3 : ℝ) := by
  unfold caiE118Two at he
  simp only [Finset.mem_filter, Finset.mem_range] at he
  obtain ⟨_, p1, _, p2, _, hp1, hp2, rfl, hz1, hz12, hz2, hp2N, _⟩ := he
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hp1pos : (0 : ℝ) < p1 := by exact_mod_cast hp1.pos
  have hp2pos : (0 : ℝ) < p2 := by exact_mod_cast hp2.pos
  refine ⟨Nat.mul_pos hp1.pos hp2.pos, ?_⟩
  have hsq : (p2 : ℝ) ^ 2 < (N : ℝ) / p1 := by
    have h0 : 0 ≤ (N : ℝ) / p1 := by positivity
    have hsqrt : (((N : ℝ) / p1) ^ (1 / 2 : ℝ)) ^ 2 = (N : ℝ) / p1 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul h0]; norm_num
    calc (p2 : ℝ) ^ 2 < (((N : ℝ) / p1) ^ (1 / 2 : ℝ)) ^ 2 :=
          pow_lt_pow_left₀ hp2N hp2pos.le (by norm_num)
      _ = (N : ℝ) / p1 := hsqrt
  have hp1z : (p1 : ℝ) < (N : ℝ) ^ (1 / 3 : ℝ) := by
    calc (p1 : ℝ) < z2 N := hz12
      _ = (N : ℝ) ^ (1 / 3.29 : ℝ) := rfl
      _ ≤ (N : ℝ) ^ (1 / 3 : ℝ) := by
        apply Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hN)
        norm_num
  have h1 : ((p1 * p2 : ℕ) : ℝ) ^ 2 < (p1 : ℝ) * N := by
    push_cast
    have : ((p1 : ℝ) * p2) ^ 2 = (p1 : ℝ) ^ 2 * (p2 : ℝ) ^ 2 := by ring
    rw [this]
    calc (p1 : ℝ) ^ 2 * (p2 : ℝ) ^ 2 < (p1 : ℝ) ^ 2 * ((N : ℝ) / p1) :=
          mul_lt_mul_of_pos_left hsq (by positivity)
      _ = (p1 : ℝ) * N := by field_simp
  calc ((p1 * p2 : ℕ) : ℝ) ^ 2 < (p1 : ℝ) * N := h1
    _ ≤ (N : ℝ) ^ (1 / 3 : ℝ) * N := mul_le_mul_of_nonneg_right hp1z.le hN0.le
    _ = (N : ℝ) ^ (4 / 3 : ℝ) := by
        rw [show (4 / 3 : ℝ) = 1 / 3 + 1 by norm_num, Real.rpow_add hN0, Real.rpow_one]

/-- Cai 2002 page 603, display 4.13, the replacement of log ((N - N^θ)/e) by log (N/e): for
e = p1 p2 in E one has e < N^(2/3), so log (N/e) > (1/3) log N, while
log ((N - N^θ)/e) - log (N/e) = log (1 - N^(θ - 1)) ≥ -2 N^(-0.05), θ = 0.95. PROVED, with
N0 = max (2^20) ⌈exp (6/η)⌉. -/
theorem huxB_log_compare (η : ℝ) (hη : 0 < η) (hη1 : η < 1) :
    ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N → ∀ e ∈ caiE118Two N,
      0 < Real.log ((N : ℝ) / e) ∧
        (1 - η) * Real.log ((N : ℝ) / e) ≤
          Real.log (((N : ℝ) - (N : ℝ) ^ (0.95 : ℝ)) / e) := by
  refine ⟨max (2 ^ 20) ⌈Real.exp (6 / η)⌉₊, fun N hN e he => ?_⟩
  have hN20 : (2 : ℝ) ^ 20 ≤ N := by
    have : 2 ^ 20 ≤ N := le_trans (le_max_left _ _) hN
    exact_mod_cast this
  have hNexp : Real.exp (6 / η) ≤ N :=
    le_trans (Nat.le_ceil _) (by exact_mod_cast le_trans (le_max_right _ _) hN)
  have hN1 : 1 ≤ N := by
    have : (1 : ℝ) ≤ N := le_trans (by norm_num) hN20
    exact_mod_cast this
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN1
  obtain ⟨hepos, he2⟩ := huxB_e_lt N hN1 e he
  have heR : (0 : ℝ) < e := by exact_mod_cast hepos
  have hlogN : 6 / η ≤ Real.log N := by
    rw [← Real.log_exp (6 / η)]; exact Real.log_le_log (Real.exp_pos _) hNexp
  -- log (N / e) > (1/3) log N
  have hL : (1 / 3 : ℝ) * Real.log N < Real.log ((N : ℝ) / e) := by
    have h2 : 2 * Real.log (e : ℝ) < (4 / 3) * Real.log N := by
      have := Real.log_lt_log (by positivity) he2
      rwa [Real.log_pow, Real.log_rpow hN0] at this
    rw [Real.log_div hN0.ne' heR.ne']
    push_cast at h2
    linarith
  have hlogNpos : 0 < Real.log N := by
    have : 0 < 6 / η := by positivity
    linarith
  have hLpos : 0 < Real.log ((N : ℝ) / e) := by nlinarith
  refine ⟨hLpos, ?_⟩
  -- x = N ^ (-0.05)
  set x := (N : ℝ) ^ (0.95 : ℝ) / N with hx
  have hxpos : 0 < x := by positivity
  have hxle : x ≤ 1 / 2 := by
    have hx' : x = ((N : ℝ) ^ (0.05 : ℝ))⁻¹ := by
      rw [hx, ← Real.rpow_neg hN0.le, show (-(0.05 : ℝ)) = 0.95 - 1 by norm_num,
        Real.rpow_sub hN0, Real.rpow_one]
    have h2 : (2 : ℝ) ≤ (N : ℝ) ^ (0.05 : ℝ) := by
      calc (2 : ℝ) = ((2 : ℝ) ^ (20 : ℝ)) ^ (0.05 : ℝ) := by
            rw [← Real.rpow_mul (by norm_num)]; norm_num
        _ ≤ (N : ℝ) ^ (0.05 : ℝ) := by
            apply Real.rpow_le_rpow (by positivity) (by exact_mod_cast hN20) (by norm_num)
    rw [hx', inv_le_comm₀ (by linarith) (by norm_num)]
    linarith
  have hsplit : ((N : ℝ) - (N : ℝ) ^ (0.95 : ℝ)) / e = ((N : ℝ) / e) * (1 - x) := by
    rw [hx]; field_simp
  have h1x : 0 < 1 - x := by linarith
  rw [hsplit, Real.log_mul (by positivity) h1x.ne']
  have hlog1x : -(2 * x) ≤ Real.log (1 - x) := by
    have := Real.one_sub_inv_le_log_of_pos h1x
    have h3 : -(2 * x) ≤ 1 - (1 - x)⁻¹ := by
      rw [show 1 - (1 - x)⁻¹ = -(x / (1 - x)) by field_simp; ring]
      have : x / (1 - x) ≤ 2 * x := by
        rw [div_le_iff₀ h1x]; nlinarith
      linarith
    linarith
  have hηL : 2 * x ≤ η * Real.log ((N : ℝ) / e) := by
    have : 6 ≤ η * Real.log N := by
      have := mul_le_mul_of_nonneg_left hlogN hη.le
      rwa [mul_div_cancel₀ _ hη.ne'] at this
    nlinarith
  nlinarith

/-- Cai 2002 page 604, display 4.13, the substitution s = (1 - a)/a, a = 1/(s + 1),
da / (a (1 - a)) = - ds / s, which maps a = 1/11 to s = 10 and a = 1/3.29 to s = 2.29, and
2.29 - 3.29 a to 2.29 - 3.29/(s + 1). PROVED by integral_comp_mul_deriv'. -/
theorem huxB_subst :
    (∫ a in (1 / 11 : ℝ)..(1 / 3.29), Real.log (2.29 - 3.29 * a) / (a * (1 - a))) =
      ∫ s in (2.29 : ℝ)..10, Real.log (2.29 - 3.29 / (s + 1)) / s := by
  set g : ℝ → ℝ := fun a => Real.log (2.29 - 3.29 * a) / (a * (1 - a)) with hg
  set f : ℝ → ℝ := fun s => 1 / (s + 1) with hf
  set f' : ℝ → ℝ := fun s => -1 / (s + 1) ^ 2 with hf'
  have hI : Set.uIcc (10 : ℝ) 2.29 = Set.Icc 2.29 10 := by
    rw [Set.uIcc_of_ge (by norm_num)]
  have hder : ∀ x ∈ Set.uIcc (10 : ℝ) 2.29, HasDerivAt f (f' x) x := by
    intro x hx
    rw [hI] at hx
    have hx1 : x + 1 ≠ 0 := by linarith [hx.1]
    have := ((hasDerivAt_id x).add_const 1).inv hx1
    simp only [hf, hf', one_div]
    convert this using 1
    · funext y; simp
    · simp
  have hcont' : ContinuousOn f' (Set.uIcc (10 : ℝ) 2.29) := by
    rw [hI]
    apply ContinuousOn.div continuousOn_const (by fun_prop)
    intro x hx
    have : x + 1 ≠ 0 := by linarith [hx.1]
    positivity
  have hgc : ContinuousOn g (f '' Set.uIcc (10 : ℝ) 2.29) := by
    rintro _ ⟨x, hx, rfl⟩
    rw [hI] at hx
    obtain ⟨h1, h2⟩ := hx
    have hx1 : 0 < x + 1 := by linarith
    have ha : 0 < f x := by simp only [hf]; positivity
    have ha1 : f x < 1 := by
      simp only [hf]; rw [div_lt_one hx1]; linarith
    have ha2 : 3.29 * f x < 2.29 := by
      simp only [hf]
      rw [mul_one_div, div_lt_iff₀ hx1]; nlinarith
    apply ContinuousAt.continuousWithinAt
    apply ContinuousAt.div
    · apply ContinuousAt.log (by fun_prop); linarith
    · fun_prop
    · have : 0 < f x * (1 - f x) := mul_pos ha (by linarith)
      exact this.ne'
  have key := intervalIntegral.integral_comp_mul_deriv' hder hcont' hgc
  have hfa : f 10 = 1 / 11 := by simp only [hf]; norm_num
  have hfb : f 2.29 = 1 / 3.29 := by simp only [hf]; norm_num
  rw [hfa, hfb] at key
  rw [← key, intervalIntegral.integral_symm, ← intervalIntegral.integral_neg]
  apply intervalIntegral.integral_congr
  intro s hs
  rw [Set.uIcc_of_le (by norm_num)] at hs
  have hs0 : s ≠ 0 := by linarith [hs.1]
  have hs1 : s + 1 ≠ 0 := by linarith [hs.1]
  simp only [Function.comp, hg, hf, hf']
  have e1 : 3.29 * (1 / (s + 1)) = 3.29 / (s + 1) := by ring
  rw [e1]
  generalize Real.log (2.29 - 3.29 / (s + 1)) = L
  field_simp
  rw [add_sub_cancel_right, mul_div_assoc, div_self hs0, mul_one]

/-- The integral of display 4.13 is nonnegative: for s ≥ 2.29 one has
2.29 - 3.29/(s + 1) ≥ 1. PROVED. -/
theorem huxB_integral_nonneg :
    0 ≤ ∫ s in (2.29 : ℝ)..10, Real.log (2.29 - 3.29 / (s + 1)) / s := by
  apply intervalIntegral.integral_nonneg (by norm_num)
  intro s hs
  have hs0 : (2.29 : ℝ) ≤ s := hs.1
  have hpos : 0 < s := by linarith
  apply div_nonneg _ hpos.le
  apply Real.log_nonneg
  have h1 : 3.29 / (s + 1) ≤ 1 := by
    rw [div_le_one (by linarith)]; linarith
  linarith

/-- LEAF: Cai 2002 pages 603 to 604, display 4.13, the prime number theorem step: the sum over
e = p1 p2 in E of 1 / (e log (N / e)) is, by the prime number theorem and integration by parts
in p2 and then in p1, at most 1 / log N times the integral over a from 1/11 to 1/3.29 of
log (2.29 - 3.29 a) / (a (1 - a)), with factor 1 + o(1). The inner integral in
b = log p2 / log N over [1/3.29, (1 - a)/2] of 1 / (b (1 - a - b)) is log (2.29 - 3.29 a)/(1 - a).
PROVED by delegation to the display 4.13 chain of Split118SieveTwoHuxleyPS.lean, axiom clean,
plus the new step from the sum over e to the double sum over the pairs. -/
theorem leaf118TwoHB_pair_sum (δ : ℝ) (hδ : 0 < δ) :
    ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N →
      ∑ e ∈ caiE118Two N, 1 / ((e : ℝ) * Real.log ((N : ℝ) / e)) ≤
        ((∫ a in (1 / 11 : ℝ)..(1 / 3.29), Real.log (2.29 - 3.29 * a) / (a * (1 - a))) + δ) /
          Real.log N := by
  set I : ℝ := ∫ a in (1 / 11 : ℝ)..(1 / 3.29), Real.log (2.29 - 3.29 * a) / (a * (1 - a)) with hI
  have hI0 : 0 ≤ I := by
    rw [hI, huxB_subst]
    exact huxB_integral_nonneg
  set eps : ℝ := min 1 (δ / (2 * (I + 1))) with heps
  have heps0 : 0 < eps := lt_min one_pos (by positivity)
  have hepsδ : eps * I ≤ δ / 2 := by
    have h1 : eps ≤ δ / (2 * (I + 1)) := min_le_right _ _
    have h2 : (0 : ℝ) ≤ I := hI0
    have h3 : I ≤ I + 1 := by linarith
    calc eps * I ≤ (δ / (2 * (I + 1))) * I := mul_le_mul_of_nonneg_right h1 h2
      _ ≤ (δ / (2 * (I + 1))) * (I + 1) := mul_le_mul_of_nonneg_left h3 (by positivity)
      _ = δ / 2 := by field_simp
  obtain ⟨N1, hN1⟩ := leaf118TwoH_pnt_pairs_integral eps heps0
  refine ⟨max N1 2, fun N hNN => ?_⟩
  classical
  have h1 : N1 ≤ N := le_trans (le_max_left _ _) hNN
  have h2 : 2 ≤ N := le_trans (le_max_right _ _) hNN
  have hlog : 0 < Real.log N := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
  set g : ℕ → ℝ := fun e => 1 / ((e : ℝ) * Real.log ((N : ℝ) / e)) with hg
  set G : ℕ × ℕ → ℝ := fun b => 1 / ((b.1 : ℝ) * b.2 * Real.log ((N : ℝ) / (b.1 * b.2))) with hG
  set P : Finset (ℕ × ℕ) := ((range (N + 1)) ×ˢ (range (N + 1))).filter (fun b =>
      b.1.Prime ∧ b.2.Prime ∧ z1 N ≤ (b.1 : ℝ) ∧ (b.1 : ℝ) < z2 N ∧ z2 N ≤ (b.2 : ℝ) ∧
        (b.2 : ℝ) < ((N : ℝ) / b.1) ^ (1 / 2 : ℝ)) with hP
  -- the sum over e is at most the double sum over the pairs
  have hmem : ∀ e ∈ caiE118Two N, ∃ p : ℕ × ℕ, p ∈ P ∧ e = p.1 * p.2 := by
    intro e he
    unfold caiE118Two at he
    simp only [Finset.mem_filter, Finset.mem_range] at he
    obtain ⟨_, p1, hp1, p2, hp2, hpr1, hpr2, heq, hz1, hz12, hz2, hp2N, _⟩ := he
    have hPmem : (p1, p2) ∈ P := by
      rw [hP]
      exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
        ⟨by simpa using hp1, by simpa using hp2⟩, ⟨hpr1, hpr2, hz1, hz12, hz2, hp2N⟩⟩
    exact ⟨(p1, p2), hPmem, heq⟩
  set f : ℕ → ℕ × ℕ := fun e => if h : ∃ p : ℕ × ℕ, p ∈ P ∧ e = p.1 * p.2 then h.choose else (0, 0)
    with hf
  have hfP : ∀ e ∈ caiE118Two N, f e ∈ P := by
    intro e he
    have h := hmem e he
    have hval : f e = h.choose := by
      simp only [hf]
      exact dite_eq_left h
    rw [hval]
    exact h.choose_spec.1
  have hfprod : ∀ e ∈ caiE118Two N, e = (f e).1 * (f e).2 := by
    intro e he
    have h := hmem e he
    have hval : f e = h.choose := by
      simp only [hf]
      exact dite_eq_left h
    rw [hval]
    exact h.choose_spec.2
  have hinj : ∀ e1 ∈ caiE118Two N, ∀ e2 ∈ caiE118Two N, f e1 = f e2 → e1 = e2 := by
    intro e1 he1 e2 he2 hfe
    rw [hfprod e1 he1, hfprod e2 he2, hfe]
  have hGnonneg : ∀ b ∈ P, 0 ≤ G b := by
    intro b hb
    obtain ⟨-, hpr1, hpr2, -, hz12, -, h2b⟩ := Finset.mem_filter.mp (hP ▸ hb)
    have hN1' : (1 : ℝ) < N := by exact_mod_cast (by omega : 1 < N)
    have hp1pos : (0 : ℝ) < (b.1 : ℝ) := by exact_mod_cast hpr1.pos
    have hp2pos : (0 : ℝ) < (b.2 : ℝ) := by exact_mod_cast hpr2.pos
    have hlt : ((b.1 : ℝ) * b.2) < (N : ℝ) ^ (2 / 3 : ℝ) :=
      prod_lt_118E2P N (by omega) b.1 b.2 hpr1 hz12 h2b
    have h23 : (N : ℝ) ^ (2 / 3 : ℝ) < (N : ℝ) := by
      have hlt1 : (1 : ℝ) < (N : ℝ) ^ (1 / 3 : ℝ) := Real.one_lt_rpow hN1' (by norm_num)
      have hpos : (0 : ℝ) < (N : ℝ) ^ (2 / 3 : ℝ) := Real.rpow_pos_of_pos (by linarith) _
      calc (N : ℝ) ^ (2 / 3 : ℝ) = (N : ℝ) ^ (2 / 3 : ℝ) * 1 := by ring
        _ < (N : ℝ) ^ (2 / 3 : ℝ) * (N : ℝ) ^ (1 / 3 : ℝ) :=
            mul_lt_mul_of_pos_left hlt1 hpos
        _ = (N : ℝ) ^ (2 / 3 + 1 / 3 : ℝ) := (Real.rpow_add (by linarith) _ _).symm
        _ = (N : ℝ) := by rw [show (2 / 3 + 1 / 3 : ℝ) = 1 by norm_num, Real.rpow_one]
    have hquot : (1 : ℝ) < (N : ℝ) / ((b.1 : ℝ) * b.2) := by
      rw [lt_div_iff₀ (by positivity)]
      linarith
    have hlogpos : 0 < Real.log ((N : ℝ) / ((b.1 : ℝ) * b.2)) := Real.log_pos hquot
    have hpos : 0 < (b.1 : ℝ) * b.2 * Real.log ((N : ℝ) / ((b.1 : ℝ) * b.2)) := by positivity
    show 0 ≤ 1 / ((b.1 : ℝ) * b.2 * Real.log ((N : ℝ) / ((b.1 : ℝ) * b.2)))
    exact le_of_lt (one_div_pos.mpr hpos)
  have hstep1 : ∑ e ∈ caiE118Two N, g e ≤ ∑ b ∈ P, G b := by
    have hcongr : ∑ e ∈ caiE118Two N, g e = ∑ e ∈ caiE118Two N, G (f e) := by
      refine Finset.sum_congr rfl fun e he => ?_
      have hcast : ((e : ℕ) : ℝ) = ((f e).1 : ℝ) * ((f e).2 : ℝ) := by
        conv_lhs => rw [hfprod e he]
        push_cast
        ring
      show 1 / ((e : ℝ) * Real.log ((N : ℝ) / e)) =
        1 / (((f e).1 : ℝ) * (f e).2 * Real.log ((N : ℝ) / ((f e).1 * (f e).2)))
      rw [hcast]
    rw [hcongr]
    calc ∑ e ∈ caiE118Two N, G (f e) = ∑ b ∈ (caiE118Two N).image f, G b :=
          (Finset.sum_image hinj).symm
      _ ≤ ∑ b ∈ P, G b := by
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_
          · intro b hb
            obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hb
            exact hfP e he
          · intro b hbP _
            exact hGnonneg b hbP
  have hstep2 : ∑ b ∈ P, G b ≤ (1 + eps) * (∫ t in z1 N..z2 N, (1 / (t * Real.log t)) *
        ∫ u in z2 N..((N : ℝ) / t) ^ (1 / 2 : ℝ),
          1 / (u * Real.log u * Real.log ((N : ℝ) / (t * u)))) := by
    have h := hN1 N h1
    rw [← hP, ← hG] at h
    exact h
  have hD : (∫ t in z1 N..z2 N, (1 / (t * Real.log t)) *
        ∫ u in z2 N..((N : ℝ) / t) ^ (1 / 2 : ℝ),
          1 / (u * Real.log u * Real.log ((N : ℝ) / (t * u)))) = I / Real.log N := by
    rw [leaf118TwoH_calculus N h2, hI, huxB_subst]
  have hmain : ∑ e ∈ caiE118Two N, g e ≤ (I + δ) / Real.log N := by
    calc ∑ e ∈ caiE118Two N, g e ≤ ∑ b ∈ P, G b := hstep1
      _ ≤ (1 + eps) * (∫ t in z1 N..z2 N, (1 / (t * Real.log t)) *
            ∫ u in z2 N..((N : ℝ) / t) ^ (1 / 2 : ℝ),
              1 / (u * Real.log u * Real.log ((N : ℝ) / (t * u)))) := hstep2
      _ = (1 + eps) * (I / Real.log N) := by rw [hD]
      _ = ((1 + eps) * I) / Real.log N := by ring
      _ ≤ (I + δ) / Real.log N := by
          apply div_le_div_of_nonneg_right _ hlog.le
          linarith
  calc ∑ e ∈ caiE118Two N, 1 / ((e : ℝ) * Real.log ((N : ℝ) / e))
      = ∑ e ∈ caiE118Two N, g e := by simp only [hg]
    _ ≤ (I + δ) / Real.log N := hmain
    _ = ((∫ a in (1 / 11 : ℝ)..(1 / 3.29), Real.log (2.29 - 3.29 * a) / (a * (1 - a))) + δ) /
          Real.log N := by rw [hI]

/-- The exact statement of leaf118TwoH_prime_sum, PROVED from the LEAF above, huxB_log_compare and huxB_subst: with
I the integral of display 4.13, η = δ / (2 (I + δ)) and the pair sum at δ / 2,
the sum is at most N^θ / (1 - η) times (I + δ / 2) / log N, which is (I + δ) N^θ / log N. -/
theorem leaf118TwoH_prime_sum_of_split (δ : ℝ) (hδ : 0 < δ) :
    ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N →
      ∑ e ∈ caiE118Two N, (N : ℝ) ^ (0.95 : ℝ) /
          ((e : ℝ) * Real.log (((N : ℝ) - (N : ℝ) ^ (0.95 : ℝ)) / e)) ≤
        ((∫ s in (2.29 : ℝ)..10, Real.log (2.29 - 3.29 / (s + 1)) / s) + δ) *
          ((N : ℝ) ^ (0.95 : ℝ) / Real.log N) := by
  set I := ∫ s in (2.29 : ℝ)..10, Real.log (2.29 - 3.29 / (s + 1)) / s with hIdef
  have hI : 0 ≤ I := huxB_integral_nonneg
  set η := δ / (2 * (I + δ)) with hηdef
  have hIδ : 0 < I + δ := by linarith
  have hη0 : 0 < η := by positivity
  have hη1 : η < 1 := by
    rw [hηdef, div_lt_one (by positivity)]; linarith
  have hkey : (I + δ / 2) = (I + δ) * (1 - η) := by
    rw [hηdef]; field_simp; ring
  obtain ⟨N1, h1⟩ := huxB_log_compare η hη0 hη1
  obtain ⟨N2, h2⟩ := leaf118TwoHB_pair_sum (δ / 2) (by positivity)
  refine ⟨max (max N1 N2) 1, fun N hN => ?_⟩
  have hN1 : N1 ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hN
  have hN2 : N2 ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hN
  have hNone : 1 ≤ N := le_trans (le_max_right _ _) hN
  have hlogN : 0 ≤ Real.log N := Real.log_nonneg (by exact_mod_cast hNone)
  have hNθ : 0 ≤ (N : ℝ) ^ (0.95 : ℝ) := Real.rpow_nonneg (Nat.cast_nonneg N) _
  have hepos : ∀ e ∈ caiE118Two N, (0 : ℝ) < e := fun e he => by
    have := h1 N hN1 e he
    by_contra hcon
    have he0 : (e : ℝ) = 0 := le_antisymm (not_lt.mp hcon) (Nat.cast_nonneg e)
    rw [he0, div_zero, Real.log_zero] at this
    exact lt_irrefl 0 this.1
  have hterm : ∀ e ∈ caiE118Two N, (N : ℝ) ^ (0.95 : ℝ) /
      ((e : ℝ) * Real.log (((N : ℝ) - (N : ℝ) ^ (0.95 : ℝ)) / e)) ≤
      (N : ℝ) ^ (0.95 : ℝ) / (1 - η) * (1 / ((e : ℝ) * Real.log ((N : ℝ) / e))) := by
    intro e he
    obtain ⟨hl, hc⟩ := h1 N hN1 e he
    have he := hepos e he
    have hd1 : 0 < (e : ℝ) * ((1 - η) * Real.log ((N : ℝ) / e)) := by
      have : 0 < 1 - η := by linarith
      positivity
    have hle : (e : ℝ) * ((1 - η) * Real.log ((N : ℝ) / e)) ≤
        (e : ℝ) * Real.log (((N : ℝ) - (N : ℝ) ^ (0.95 : ℝ)) / e) :=
      mul_le_mul_of_nonneg_left hc he.le
    calc (N : ℝ) ^ (0.95 : ℝ) / ((e : ℝ) * Real.log (((N : ℝ) - (N : ℝ) ^ (0.95 : ℝ)) / e))
        ≤ (N : ℝ) ^ (0.95 : ℝ) / ((e : ℝ) * ((1 - η) * Real.log ((N : ℝ) / e))) :=
          div_le_div_of_nonneg_left hNθ hd1 hle
      _ = (N : ℝ) ^ (0.95 : ℝ) / (1 - η) * (1 / ((e : ℝ) * Real.log ((N : ℝ) / e))) := by
          have : (1 - η) ≠ 0 := by linarith
          field_simp
  have hsum := h2 N hN2
  rw [huxB_subst, ← hIdef] at hsum
  have hfac : 0 ≤ (N : ℝ) ^ (0.95 : ℝ) / (1 - η) := div_nonneg hNθ (by linarith)
  calc ∑ e ∈ caiE118Two N, (N : ℝ) ^ (0.95 : ℝ) /
          ((e : ℝ) * Real.log (((N : ℝ) - (N : ℝ) ^ (0.95 : ℝ)) / e))
      ≤ ∑ e ∈ caiE118Two N,
          (N : ℝ) ^ (0.95 : ℝ) / (1 - η) * (1 / ((e : ℝ) * Real.log ((N : ℝ) / e))) :=
        Finset.sum_le_sum hterm
    _ = (N : ℝ) ^ (0.95 : ℝ) / (1 - η) *
          ∑ e ∈ caiE118Two N, 1 / ((e : ℝ) * Real.log ((N : ℝ) / e)) := by
        rw [Finset.mul_sum]
    _ ≤ (N : ℝ) ^ (0.95 : ℝ) / (1 - η) * ((I + δ / 2) / Real.log N) :=
        mul_le_mul_of_nonneg_left hsum hfac
    _ = (I + δ) * ((N : ℝ) ^ (0.95 : ℝ) / Real.log N) := by
        rw [hkey]
        have : (1 - η) ≠ 0 := by linarith
        rcases eq_or_lt_of_le hlogN with h0 | hpos
        · rw [← h0]; simp
        · field_simp

/-- Check, not a new statement: same type as the LEAF of Split118SieveTwoHuxley.lean. -/
example : (type_of% @leaf118TwoH_prime_sum) = (type_of% @leaf118TwoH_prime_sum_of_split) := rfl

end LeanLab.Cai2002

#print axioms LeanLab.Cai2002.huxB_log_compare
#print axioms LeanLab.Cai2002.huxB_subst
#print axioms LeanLab.Cai2002.huxB_integral_nonneg
#print axioms LeanLab.Cai2002.leaf118TwoH_prime_sum_of_split
#print axioms LeanLab.Cai2002.leaf118TwoHB_pair_sum
