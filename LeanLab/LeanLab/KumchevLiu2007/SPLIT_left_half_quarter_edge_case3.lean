import LeanLab.KumchevLiu2007.SPLIT_left_half_middle_H_quarters
/-
Kumchev and Liu 2007, P0088. The two inputs of Case 3 of the proof of Lemma 3.4, pages 10
to 12, on the edge [Y - H/4, Y] where the window is cut at n^2 < Y by I2 of display (5),
y = H/4, L = log X, V = y Y^(-1/2) L^(-B): Lemma 3.2 with coefficients bounded by tau^c, and
the use of Lemma 3.3 that removes the summation conditions after the factorisation of page 12.
Sums over m near M and k are written with n = mk. burst-20261212 S1-p4.
AI wrote the Lean code. Goldbach is open.
-/

namespace LeanLab.KumchevLiu2007.Eq33RouteD.SixthQuartersByH1122.SixthSplit

open Real Complex MeasureTheory LeanLab.KumchevLiu2007 Task556a LeanLab.KumchevLiu2007.Eq33RouteD
open scoped BigOperators Topology
attribute [local instance] Classical.propDecidable

/-- Edge version of the dyadic split for the uncut convolution on the window
[Y - H/4, Y] with squareWindow Y. -/
private theorem edge_case_three_dyadic_energy
    (Y H P V L E α : ℝ)
    (hY9 : 9 ≤ Y) (hY4 : Y / 4 < H) (hHY : H < Y)
    (hP : 1 ≤ P) (hPV : P ≤ V) (hVY : V ≤ Real.sqrt Y)
    (hlogU : Real.log (4 * ((⌊Real.sqrt Y⌋₊ + 1 : ℕ) : ℝ) ^ (2 : ℕ)) ≤ 18 * L)
    (hE : 0 ≤ E)
    (am bk : ℕ → ℂ) (ha : ∀ m, ‖am m‖ ≤ 1)
    (hb : ∀ k : ℕ, k ≠ 0 → ‖bk k‖ ≤ (k.divisors.card : ℝ))
    (hBound : ∀ (M : ℝ), P ≤ M → M ≤ V → ∀ a b : ℕ → ℂ,
      (∀ m, ‖a m‖ ≤ 1) → (∀ k : ℕ, k ≠ 0 → ‖b k‖ ≤ (k.divisors.card : ℝ)) →
      (∫ s in (Y - H / 4)..Y,
        ‖∑ n ∈ (squareWindow Y).filter
            (fun n : ℕ => s < (n : ℝ) ^ 2 ∧ (n : ℝ) ^ 2 ≤ s + H / 4),
          (∑ m ∈ n.divisors.filter (fun m : ℕ => M ≤ (m : ℝ) ∧ (m : ℝ) < 2 * M),
            a m * b (n / m)) *
          fourier ((n ^ 2 : ℕ) : ℤ) (α : AddCircle (1 : ℝ))‖ ^ 2) ≤ E) :
    (∫ s in (Y - H / 4)..Y,
      ‖∑ n ∈ (squareWindow Y).filter
          (fun n : ℕ => s < (n : ℝ) ^ 2 ∧ (n : ℝ) ^ 2 ≤ s + H / 4),
        (∑ m ∈ n.divisors.filter (fun m : ℕ => P ≤ (m : ℝ) ∧ (m : ℝ) ≤ V),
          am m * bk (n / m)) *
        fourier ((n ^ 2 : ℕ) : ℤ) (α : AddCircle (1 : ℝ))‖ ^ 2) ≤
      9 * (18 * L) ^ (2 : ℕ) * E := by
  let N0 := ⌊Real.sqrt Y⌋₊
  let N := ⌊V / P⌋₊
  let J := Nat.log 2 N + 1
  have hP0 : 0 < P := by linarith
  have hVP : 1 ≤ V / P := (le_div_iff₀ hP0).mpr (by simpa using hPV)
  have hN1 : 1 ≤ N := Nat.le_floor (by simpa only [Nat.cast_one] using hVP)
  have hNpos : 0 < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  let U : ℝ := 4 * ((N0 + 1 : ℕ) : ℝ) ^ (2 : ℕ)
  have hNU : (N : ℝ) ≤ U := by
    have hNle : (N : ℝ) ≤ V / P := Nat.floor_le (by positivity)
    have hdiv : V / P ≤ V := div_le_self (by linarith) hP
    have hsqrt_lt : Real.sqrt Y ≤ (N0 : ℝ) + 1 := by
      dsimp [N0]
      exact (Nat.lt_floor_add_one (Real.sqrt Y)).le
    have hN0ge : (0 : ℝ) ≤ (N0 : ℝ) := Nat.cast_nonneg _
    have hx1 : (1 : ℝ) ≤ (N0 : ℝ) + 1 := by linarith
    have hUge : (N0 : ℝ) + 1 ≤ U := by
      dsimp [U]
      push_cast
      nlinarith [sq_nonneg ((N0 : ℝ) + 1), sq_nonneg ((N0 : ℝ))]
    linarith
  have hU3 : 3 ≤ U := by
    have hN03 : (3 : ℝ) ≤ (N0 : ℝ) := by
      dsimp [N0]
      have hsqrt : (3 : ℝ) ≤ Real.sqrt Y := by
        rw [Real.le_sqrt (by norm_num) (by linarith)]
        norm_num
        linarith
      have h3N : (3 : ℕ) ≤ N0 := Nat.le_floor hsqrt
      exact_mod_cast h3N
    have hN0ge : (0 : ℝ) ≤ (N0 : ℝ) := Nat.cast_nonneg _
    have hx1 : (1 : ℝ) ≤ (N0 : ℝ) + 1 := by linarith
    have hUge : (N0 : ℝ) + 1 ≤ U := by
      dsimp [U]
      push_cast
      nlinarith [sq_nonneg ((N0 : ℝ) + 1), sq_nonneg ((N0 : ℝ))]
    linarith
  have hL1 : 1 ≤ Real.log U := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    exact Real.exp_one_lt_three.le.trans hU3
  have hJ : (J : ℝ) ≤ 3 * Real.log U := by
    have hpow : (2 : ℝ) ^ (Nat.log 2 N) ≤ N := by
      exact_mod_cast Nat.pow_log_le_self 2 (by omega : N ≠ 0)
    have hlog := Real.log_le_log (by positivity : 0 < (2 : ℝ) ^ (Nat.log 2 N)) (hpow.trans hNU)
    rw [Real.log_pow] at hlog
    have h2 : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
    have hh := mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg (α := ℝ) (Nat.log 2 N))
    dsimp [J]
    push_cast
    nlinarith
  have hj (j : ℕ) (hj : j ∈ Finset.range J) : P * (2 : ℝ) ^ j ≤ V := by
    have hj' : j ≤ Nat.log 2 N := by have := Finset.mem_range.mp hj; dsimp [J] at this; omega
    have hpow : 2 ^ j ≤ N :=
      (Nat.pow_le_pow_right (by norm_num) hj').trans (Nat.pow_log_le_self 2 (by omega))
    have hh : (2 : ℝ) ^ j ≤ V / P :=
      (by exact_mod_cast hpow : (2 : ℝ) ^ j ≤ N).trans (Nat.floor_le (by linarith))
    exact (le_div_iff₀ hP0).mp hh |>.trans_eq' (mul_comm _ _)
  let a (m : ℕ) := if (m : ℝ) ≤ V then am m else 0
  have ha' (m : ℕ) : ‖a m‖ ≤ 1 := by dsimp [a]; split_ifs <;> simp [ha]
  simp_rw [range_dyadic_split P V hP0 am bk]
  refine (dyadic_mean_square_le (squareWindow Y) J
    (fun j n => ∑ m ∈ n.divisors.filter
        (fun m : ℕ => P * 2 ^ j ≤ (m : ℝ) ∧ (m : ℝ) < 2 * (P * 2 ^ j)),
      a m * bk (n / m))
    (fun n => fourier ((n ^ 2 : ℕ) : ℤ) (α : AddCircle (1 : ℝ))) (H / 4) (Y - H / 4) Y E
    (by linarith) (fun j hj' => ?_)).trans ?_
  · exact hBound _ (le_mul_of_one_le_right hP0.le (one_le_pow₀ (by norm_num)))
      (hj j hj') a bk ha' hb
  · calc
      _ ≤ (3 * Real.log U) ^ 2 * E :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) hJ 2) hE
      _ ≤ (3 * (18 * L)) ^ 2 * E := by
        have hl : 0 ≤ Real.log U := Real.log_nonneg (by linarith : (1 : ℝ) ≤ U)
        have hlu : 3 * Real.log U ≤ 3 * (18 * L) := by linarith [hlogU]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hlu 2) hE
      _ = 9 * (18 * L) ^ (2 : ℕ) * E := by ring

/-- LEAF: P0088 page 10 Lemma 3.2, type II, |a_m| <= tau(m)^c and |b_k| <= tau(k)^c, for
L^B <= M <= y Y^(-1/2) L^(-B), on the edge [Y - H/4, Y] with the window cut at n^2 < Y by I2
of display (5), y = H/4. Class HARD. CITED-LEFT: the paper omits the proof and cites Kumchev
reference 14, Lemma 3.2, stated there for the uncut window. -/
theorem edge_lemma32_tau (A c : ℝ) (hA : 0 < A) (hc : 0 < c) :
    ∃ B0 : ℝ, 0 < B0 ∧ ∀ B : ℝ, B0 ≤ B → ∀ ε : ℝ, 0 < ε →
      ∃ C X0 : ℝ, 0 < C ∧ 2 ≤ X0 ∧ ∀ X H : ℝ,
        X0 ≤ X → X ^ (7 / 18 + ε) ≤ H → H ≤ X ^ (1 - ε) →
        windowY X ε / 4 < H → H < windowY X ε →
        ∀ α : ℝ, ∀ q : ℕ, ∀ a : ℤ, IsCoprime a (q : ℤ) →
        Real.log X ^ B < (q : ℝ) → (q : ℝ) ≤ H / Real.log X ^ B →
        |(q : ℝ) * α - a| < (H / Real.log X ^ B)⁻¹ →
        ∀ M : ℝ, Real.log X ^ B ≤ M → M ≤ H / 4 / Real.sqrt (windowY X ε) / Real.log X ^ B →
        ∀ am : ℕ → ℂ, (∀ m : ℕ, m ≠ 0 → ‖am m‖ ≤ (m.divisors.card : ℝ) ^ c) →
        (∀ m : ℕ, am m ≠ 0 → M ≤ (m : ℝ) ∧ (m : ℝ) < 2 * M) →
        ∀ bk : ℕ → ℂ, (∀ k : ℕ, k ≠ 0 → ‖bk k‖ ≤ (k.divisors.card : ℝ) ^ c) →
        (∫ s in (windowY X ε - H / 4)..(windowY X ε),
          ‖∑ n ∈ (squareWindow (windowY X ε)).filter
              (fun n : ℕ => s < (n : ℝ) ^ 2 ∧ (n : ℝ) ^ 2 ≤ s + H / 4),
            (∑ m ∈ n.divisors, am m * bk (n / m)) *
            fourier ((n ^ 2 : ℕ) : ℤ) (α : AddCircle (1 : ℝ))‖ ^ 2) ≤
            C * H ^ 2 / Real.log X ^ A := by
  sorry

/-- LEAF: P0088 page 12, Case 3 of the proof of Lemma 3.4, the use of Lemma 3.3, Kumchev
reference 12 Lemma 2.7, on the edge [Y - H/4, Y] with the window cut at n^2 < Y by I2 of
display (5), y = H/4, V = y Y^(-1/2) L^(-B). Left side: display 42 with M = 1 over n = e f k,
e = d1 p, f = p' d2, as in Lemma34Case3General1122.block_eq_case3. Right side: L^c times the
Lemma 3.2 shaped integral in v = pd1 near one dyadic M in L^B to V and u = kp'd2, plus L^c;
the dyadic split is paid by L^c and the coefficients, bounded by tau^c, are chosen before the
integral over s. Class HARD. CITED-LEFT on Lemma 3.3, Kumchev reference 12 Lemma 2.7. -/
theorem edge_case3_lemma33 :
    ∃ c0 : ℝ, 0 < c0 ∧ ∀ B : ℝ, 0 < B → ∀ ε : ℝ, 0 < ε →
      ∃ X0 : ℝ, 2 ≤ X0 ∧ ∀ X H : ℝ,
        X0 ≤ X → X ^ (7 / 18 + ε) ≤ H → H ≤ X ^ (1 - ε) →
        windowY X ε / 4 < H → H < windowY X ε →
        ∀ α : ℝ, ∀ z : ℝ, 2 < z → z ≤ windowY X ε ^ (1 / 6 + ε / 2) →
        ∀ D : ℝ, H / 4 / Real.sqrt (windowY X ε) / Real.log X ^ B ≤ D →
        ∃ M : ℝ, Real.log X ^ B ≤ M ∧ M ≤ H / 4 / Real.sqrt (windowY X ε) / Real.log X ^ B ∧
        ∃ am bk : ℕ → ℂ, (∀ m : ℕ, m ≠ 0 → ‖am m‖ ≤ (m.divisors.card : ℝ) ^ c0) ∧
          (∀ m : ℕ, am m ≠ 0 → M ≤ (m : ℝ) ∧ (m : ℝ) < 2 * M) ∧
          (∀ k : ℕ, k ≠ 0 → ‖bk k‖ ≤ (k.divisors.card : ℝ) ^ c0) ∧
        (∫ s in (windowY X ε - H / 4)..(windowY X ε),
          ‖∑ n ∈ (squareWindow (windowY X ε)).filter
              (fun n : ℕ => s < (n : ℝ) ^ 2 ∧ (n : ℝ) ^ 2 ≤ s + H / 4),
            (∑ e ∈ n.divisors, ∑ f ∈ (n / e).divisors,
              if (Squarefree e ∧ Squarefree f ∧
                  (∀ p : ℕ, p.Prime → p ∣ e * f → (p : ℝ) < z) ∧
                  (∀ p q : ℕ, p.Prime → q.Prime → p ∣ e → q ∣ f → q < p) ∧
                  D ≤ ((e * f : ℕ) : ℝ) ∧ ((e * f : ℕ) : ℝ) < 2 * D ∧
                  (e : ℝ) < H / 4 / Real.sqrt (windowY X ε) / Real.log X ^ B ∧
                  ∃ q : ℕ, q.Prime ∧ q ∣ f ∧ H / 4 / Real.sqrt (windowY X ε) / Real.log X ^ B ≤ (e : ℝ) * q)
              then ((ArithmeticFunction.moebius e : ℤ) : ℂ) *
                ((ArithmeticFunction.moebius f : ℤ) : ℂ)
              else 0) *
            fourier ((n ^ 2 : ℕ) : ℤ) (α : AddCircle (1 : ℝ))‖ ^ 2) ≤
          Real.log X ^ c0 *
          (∫ s in (windowY X ε - H / 4)..(windowY X ε),
          ‖∑ n ∈ (squareWindow (windowY X ε)).filter
              (fun n : ℕ => s < (n : ℝ) ^ 2 ∧ (n : ℝ) ^ 2 ≤ s + H / 4),
            (∑ m ∈ n.divisors, am m * bk (n / m)) *
            fourier ((n ^ 2 : ℕ) : ℤ) (α : AddCircle (1 : ℝ))‖ ^ 2) +
          Real.log X ^ c0 := by
  refine ⟨21, by norm_num, fun B hB ε hε => ?_⟩
  let a : ℝ := 7 / 12 + ε / 2
  let b : ℝ := 1 - ε
  by_cases hεgt : 5 / 18 < ε
  · have hdpos : 0 < a - b := by
      dsimp [a, b]
      linarith
    obtain ⟨T, hT⟩ := Filter.eventually_atTop.mp
      ((tendsto_rpow_atTop hdpos).eventually (Filter.eventually_ge_atTop (4 : ℝ)))
    refine ⟨max 2 T, le_max_left _ _, ?_⟩
    intro X H hX hHlow hHhi hY4 hHY
    have hXT : T ≤ X := (le_max_right _ _).trans hX
    have hX2 : 2 ≤ X := (le_max_left _ _).trans hX
    have hX0 : 0 < X := by linarith
    have h4le : (4 : ℝ) ≤ X ^ (a - b) := hT X hXT
    have hadd : a = b + (a - b) := by ring
    have hsplit : X ^ a = X ^ b * X ^ (a - b) := by
      have h := Real.rpow_add hX0 b (a - b)
      rw [← hadd] at h
      exact h
    have hYval : X ^ b ≤ windowY X ε / 4 := by
      have hYeq : windowY X ε = X ^ a := by dsimp [windowY, a]
      rw [hYeq, hsplit]
      have hxbpos : 0 ≤ X ^ b := Real.rpow_nonneg hX0.le _
      have hmul : X ^ b * 4 ≤ X ^ b * X ^ (a - b) :=
        mul_le_mul_of_nonneg_left h4le hxbpos
      linarith
    have hHhi' : H ≤ X ^ b := by
      have : H ≤ X ^ (1 - ε) := hHhi
      dsimp [b]
      exact this
    linarith
  · have hεle : ε ≤ 5 / 18 := by linarith
    have hδpos : 0 < a * (1 / 3 - ε / 2) := by
      dsimp [a]
      have h1 : 0 < 7 / 12 + ε / 2 := by linarith
      have h2 : 0 < 1 / 3 - ε / 2 := by linarith
      positivity
    obtain ⟨T, hT⟩ := Filter.eventually_atTop.mp
      ((isLittleO_log_rpow_rpow_atTop (2 * B) hδpos).bound
        (by norm_num : (0 : ℝ) < 1 / 16))
    let C : ℝ := 3 * a
    let M0 : ℝ := max 20 (C ^ (10 : ℕ))
    refine ⟨max (max 2 (Real.exp M0)) T,
      (le_max_left 2 _).trans (le_max_left _ _), ?_⟩
    intro X H hX hHlow hHhi hY4 hHY α z hz2 hz D hVD
    have hX2 : 2 ≤ X := ((le_max_left 2 _).trans (le_max_left _ _)).trans hX
    have hXexp : Real.exp M0 ≤ X :=
      ((le_max_right 2 _).trans (le_max_left _ _)).trans hX
    have hXT : T ≤ X := (le_max_right _ _).trans hX
    have hX0 : 0 < X := by linarith
    have hX1 : 1 ≤ X := by linarith
    have hlogXM : M0 ≤ Real.log X := by
      have h := Real.log_le_log (Real.exp_pos M0) hXexp
      rwa [Real.log_exp] at h
    have hL20 : 20 ≤ Real.log X := by
      have hM : 20 ≤ M0 := le_max_left _ _
      linarith
    have hLpos : 0 < Real.log X := by linarith
    have hL1 : 1 ≤ Real.log X := by linarith
    have hLC : C ^ (10 : ℕ) ≤ Real.log X := by
      have hM : C ^ (10 : ℕ) ≤ M0 := le_max_right _ _
      linarith
    let Y : ℝ := windowY X ε
    have hYeq : Y = X ^ a := by dsimp [Y, windowY, a]
    have hYpos : 0 < Y := by
      rw [hYeq]
      exact Real.rpow_pos_of_pos hX0 _
    have hlogYeq : Real.log Y = a * Real.log X := by
      rw [hYeq, Real.log_rpow hX0]
    have hlogY9 : 9 ≤ Real.log Y := by
      have h1 : (7 / 12 : ℝ) ≤ a := by dsimp [a]; linarith
      have h2 : (7 / 12 : ℝ) * 20 ≤ a * Real.log X :=
        mul_le_mul h1 hL20 (by norm_num) (by dsimp [a]; positivity)
      rw [hlogYeq]
      linarith
    have hY9 : 9 ≤ Y := by
      have h := Real.add_one_le_exp (Real.log Y)
      rw [Real.exp_log hYpos] at h
      linarith
    let P : ℝ := Real.log X ^ B
    let V : ℝ := H / 4 / Real.sqrt Y / Real.log X ^ B
    have hPpos : 0 < P := Real.rpow_pos_of_pos hLpos B
    have hP1 : 1 < P := Real.one_lt_rpow (by linarith : 1 < Real.log X) hB
    have hsmall := hT X hXT
    rw [Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_pos (Real.rpow_pos_of_pos hLpos (2 * B)),
      abs_of_pos (Real.rpow_pos_of_pos hX0 (a * (1 / 3 - ε / 2)))] at hsmall
    have hP2 : P ^ 2 = Real.log X ^ (2 * B) := by
      dsimp [P]
      rw [show (2 : ℝ) * B = B + B by ring, Real.rpow_add hLpos]
      ring
    have hYc : Y ^ (1 / 6 + ε / 2) = X ^ (a * (1 / 6 + ε / 2)) := by
      rw [hYeq, ← Real.rpow_mul hX0.le]
    have hsqrtY : Real.sqrt Y = X ^ (a / 2) := by
      rw [Real.sqrt_eq_rpow, hYeq, ← Real.rpow_mul hX0.le]
      ring_nf
    have hbound : P ^ 2 * z ≤ Real.sqrt Y / 16 := by
      have hzle : z ≤ X ^ (a * (1 / 6 + ε / 2)) := by
        rw [← hYc]
        exact hz
      have hδeq : a * (1 / 3 - ε / 2) + a * (1 / 6 + ε / 2) = a / 2 := by ring
      calc
        P ^ 2 * z ≤ P ^ 2 * X ^ (a * (1 / 6 + ε / 2)) :=
          mul_le_mul_of_nonneg_left hzle (sq_nonneg P)
        _ = Real.log X ^ (2 * B) * X ^ (a * (1 / 6 + ε / 2)) := by rw [hP2]
        _ ≤ ((1 / 16) * X ^ (a * (1 / 3 - ε / 2))) *
              X ^ (a * (1 / 6 + ε / 2)) :=
          mul_le_mul_of_nonneg_right hsmall (Real.rpow_nonneg hX0.le _)
        _ = (1 / 16) * (X ^ (a * (1 / 3 - ε / 2)) *
              X ^ (a * (1 / 6 + ε / 2))) := by ring
        _ = (1 / 16) * X ^ (a / 2) := by
          rw [← Real.rpow_add hX0, hδeq]
        _ = Real.sqrt Y / 16 := by rw [hsqrtY]; ring
    have hPz_le : P * z ≤ Real.sqrt Y / (16 * P) := by
      rw [le_div_iff₀ (by positivity : 0 < 16 * P)]
      have hmul : (P * z) * (16 * P) = 16 * (P ^ 2 * z) := by ring
      rw [hmul]
      have h16 := mul_le_mul_of_nonneg_left hbound (by norm_num : (0 : ℝ) ≤ 16)
      linarith
    have hVge : Real.sqrt Y / (16 * P) ≤ V := by
      dsimp [V]
      have hsY0 : 0 < Real.sqrt Y := Real.sqrt_pos.mpr hYpos
      have hH4 : Y / 16 < H / 4 := by linarith
      have hdiv1 : Y / 16 / Real.sqrt Y ≤ H / 4 / Real.sqrt Y :=
        le_of_lt (div_lt_div_of_pos_right hH4 hsY0)
      have hdiv2 : Y / 16 / Real.sqrt Y = Real.sqrt Y / 16 := by
        field_simp [hsY0.ne']
        rw [Real.sq_sqrt hYpos.le]
      calc Real.sqrt Y / (16 * P) = Real.sqrt Y / 16 / P := by field_simp
        _ = Y / 16 / Real.sqrt Y / P := by rw [hdiv2]
        _ ≤ H / 4 / Real.sqrt Y / P :=
          div_le_div_of_nonneg_right hdiv1 hPpos.le
    have hPV : P * z ≤ V := hPz_le.trans hVge
    have hPV' : P ≤ V :=
      (le_mul_of_one_le_right hPpos.le (by linarith : (1 : ℝ) ≤ z)).trans hPV
    let N : ℕ := ⌊Real.sqrt Y⌋₊
    have hSbound : ∀ n ∈ squareWindow Y, n ≤ N := by
      intro n hn
      unfold squareWindow at hn
      rw [Finset.mem_filter] at hn
      have hmem := Finset.mem_range.mp hn.1
      omega
    have hN1Y : (N : ℝ) + 1 ≤ Y := by
      dsimp [N]
      have hNle : ((⌊Real.sqrt Y⌋₊ : ℕ) : ℝ) ≤ Real.sqrt Y :=
        Nat.floor_le (Real.sqrt_nonneg Y)
      have hsx : Real.sqrt Y + 1 ≤ Y := by
        have hsq : Real.sqrt Y * Real.sqrt Y = Y := Real.mul_self_sqrt hYpos.le
        have hs0 : (2 : ℝ) ≤ Real.sqrt Y := by
          rw [Real.le_sqrt (by norm_num) hYpos.le]
          norm_num
          linarith
        nlinarith
      linarith
    obtain ⟨J, hJY, hJlog⟩ :=
      Prep1122KLLemma34Cases.dyadic_count (show 3 ≤ Y by linarith)
    have hJN : N + 1 < 2 ^ J := by
      have hR : ((N + 1 : ℕ) : ℝ) < (2 : ℝ) ^ J := by
        have hN : ((N + 1 : ℕ) : ℝ) = (N : ℝ) + 1 := by push_cast; ring
        rw [hN]
        linarith
      have hR' : ((N + 1 : ℕ) : ℝ) < ((2 ^ J : ℕ) : ℝ) := by
        simpa only [Nat.cast_pow, Nat.cast_ofNat] using hR
      exact_mod_cast hR'
    have hJpos : 0 < J := by
      by_contra hJ0
      have hJz : J = 0 := by omega
      rw [hJz] at hJY
      norm_num at hJY
      linarith
    let χ : ℕ → ℂ := fun n => fourier ((n ^ 2 : ℕ) : ℤ) (α : AddCircle (1 : ℝ))
    let E : (ℕ → ℂ) → ℝ := fun u =>
      ∫ s in (Y - H / 4)..Y,
        ‖∑ n ∈ (squareWindow Y).filter
            (fun n : ℕ => s < (n : ℝ) ^ 2 ∧ (n : ℝ) ^ 2 ≤ s + H / 4),
          u n * χ n‖ ^ 2
    obtain ⟨a0, b0, ha0, hsupp0, hb0, hsep⟩ :=
      LeanLab.KumchevLiu2007.BlockSplit628.upper_half_square_case_three
        (squareWindow Y) N J hSbound hJN (Y - H / 4) Y (H / 4)
        (by linarith [hY9, hY4]) (by linarith) χ P z D V hP1 (by linarith : 0 < z) hPV
    let w : ℕ → ℕ → ℂ := fun j n =>
      ∑ d ∈ n.divisors.filter
        (fun d : ℕ => (2 : ℝ) ^ j ≤ (d : ℝ) ∧ (d : ℝ) < 2 * 2 ^ j),
        a0 d * b0 (n / d)
    have hpart (n : ℕ) (hn : n ∈ squareWindow Y) :
        (∑ e ∈ n.divisors, a0 e * b0 (n / e)) = ∑ j ∈ Finset.range J, w j n := by
      refine dyadic_partition (n.divisors) J (fun d => a0 d * b0 (n / d)) ?_
      intro d hd
      refine ⟨(Nat.pos_of_mem_divisors hd).ne', ?_⟩
      have hdn : d ≤ n := Nat.divisor_le hd
      have hnN : n ≤ N := hSbound n hn
      have hdY : (d : ℝ) ≤ Y := by
        have hdnR : (d : ℝ) ≤ (n : ℝ) := by exact_mod_cast hdn
        have hnNR : (n : ℝ) ≤ (N : ℝ) := by exact_mod_cast hnN
        linarith [hN1Y]
      have hd2 : (d : ℝ) < (2 : ℝ) ^ J := lt_of_le_of_lt hdY hJY
      have hd2' : d < 2 ^ J := by exact_mod_cast hd2
      exact hd2'
    have hpartE : E (fun n => ∑ e ∈ n.divisors, a0 e * b0 (n / e)) =
        E (fun n => ∑ j ∈ Finset.range J, w j n) := by
      apply intervalIntegral.integral_congr
      intro s _
      exact congrArg (fun z : ℂ => ‖z‖ ^ 2)
        (Finset.sum_congr rfl fun n hn =>
          congrArg (fun z => z * χ n) (hpart n (Finset.mem_filter.mp hn).1))
    obtain ⟨j, hjmem, hpeak⟩ :=
      Finset.exists_max_image (Finset.range J) (fun j => E (w j))
        ⟨0, Finset.mem_range.mpr hJpos⟩
    have hdyadic : E (fun n => ∑ j ∈ Finset.range J, w j n) ≤
        (J : ℝ) ^ 2 * E (w j) :=
      dyadic_mean_square_le (squareWindow Y) J w χ (H / 4) (Y - H / 4) Y (E (w j))
        (by linarith) hpeak
    obtain ⟨M, hMP, hMV, a', ha', hBlock⟩ :=
      LeanLab.KumchevLiu2007.BlockSplit628.upper_half_dyadic_coefficients
        P V ((2 : ℝ) ^ j) hPV' a0 b0 hsupp0
    have hBlockE : E (w j) =
        E (fun n => ∑ d ∈ n.divisors.filter
            (fun d : ℕ => M ≤ (d : ℝ) ∧ (d : ℝ) < 2 * M), a' d * b0 (n / d)) :=
      congrArg E (funext hBlock)
    let am : ℕ → ℂ := fun m =>
      if M ≤ (m : ℝ) ∧ (m : ℝ) < 2 * M then a' m else 0
    let bk : ℕ → ℂ := b0
    have hAmEq (n : ℕ) :
        (∑ d ∈ n.divisors.filter
            (fun d : ℕ => M ≤ (d : ℝ) ∧ (d : ℝ) < 2 * M), a' d * b0 (n / d)) =
          ∑ m ∈ n.divisors, am m * bk (n / m) := by
      dsimp [am, bk]
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun d _ => ?_
      by_cases hcond : M ≤ (d : ℝ) ∧ (d : ℝ) < 2 * M
      · simp [hcond]
      · simp [hcond]
    have hBlockE2 : E (fun n => ∑ d ∈ n.divisors.filter
            (fun d : ℕ => M ≤ (d : ℝ) ∧ (d : ℝ) < 2 * M), a' d * b0 (n / d)) =
        E (fun n => ∑ m ∈ n.divisors, am m * bk (n / m)) :=
      congrArg E (funext hAmEq)
    have htau1 : ∀ m : ℕ, m ≠ 0 → (1 : ℝ) ≤ (m.divisors.card : ℝ) := by
      intro m hm
      have hpos : 0 < m.divisors.card :=
        Finset.card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr hm⟩
      exact_mod_cast hpos
    have ham_bound (m : ℕ) (hm : m ≠ 0) :
        ‖am m‖ ≤ (m.divisors.card : ℝ) ^ (21 : ℝ) := by
      dsimp [am]
      by_cases hcond : M ≤ (m : ℝ) ∧ (m : ℝ) < 2 * M
      · rw [if_pos hcond]
        have h1 : ‖a' m‖ ≤ 1 := (ha' m).trans (ha0 m)
        have htau := htau1 m hm
        have hone : (1 : ℝ) ≤ (m.divisors.card : ℝ) ^ (21 : ℝ) :=
          Real.one_le_rpow htau (by norm_num)
        exact h1.trans hone
      · rw [if_neg hcond, norm_zero]
        exact Real.rpow_nonneg (Nat.cast_nonneg _) _
    have hsupp_am (m : ℕ) (hne : am m ≠ 0) :
        M ≤ (m : ℝ) ∧ (m : ℝ) < 2 * M := by
      dsimp [am] at hne
      by_cases hcond : M ≤ (m : ℝ) ∧ (m : ℝ) < 2 * M
      · exact hcond
      · exfalso
        apply hne
        exact if_neg hcond
    have hbk_bound (k : ℕ) (hk : k ≠ 0) :
        ‖bk k‖ ≤ (k.divisors.card : ℝ) ^ (21 : ℝ) := by
      dsimp [bk]
      have htau := htau1 k hk
      have hle : (k.divisors.card : ℝ) ≤ (k.divisors.card : ℝ) ^ (21 : ℝ) := by
        have h := Real.rpow_le_rpow_of_exponent_le htau (by norm_num : (1 : ℝ) ≤ 21)
        simpa [Real.rpow_one] using h
      exact (hb0 k).trans hle
    have hEbil_nonneg :
        0 ≤ E (fun n => ∑ m ∈ n.divisors, am m * bk (n / m)) :=
      intervalIntegral.integral_nonneg (by linarith [hY9, hY4, hHY])
        (fun _ _ => sq_nonneg _)
    have hJle : (J : ℝ) ≤ C * Real.log X := by
      calc (J : ℝ) ≤ 3 * Real.log Y := hJlog
        _ = 3 * (a * Real.log X) := by rw [hlogYeq]
        _ = C * Real.log X := by dsimp [C]; ring
    have hJpow : (J : ℝ) ^ (10 : ℕ) ≤ (Real.log X) ^ (21 : ℝ) := by
      have hJ0 : 0 ≤ (J : ℝ) := Nat.cast_nonneg J
      calc (J : ℝ) ^ (10 : ℕ) ≤ (C * Real.log X) ^ (10 : ℕ) :=
            pow_le_pow_left₀ hJ0 hJle 10
        _ = C ^ (10 : ℕ) * (Real.log X) ^ (10 : ℕ) := by ring
        _ ≤ (Real.log X) * (Real.log X) ^ (10 : ℕ) :=
            mul_le_mul_of_nonneg_right hLC (pow_nonneg hLpos.le 10)
        _ = (Real.log X) ^ (11 : ℕ) := by ring
        _ ≤ (Real.log X) ^ (21 : ℕ) :=
            pow_le_pow_right₀ (by linarith) (by norm_num : (11 : ℕ) ≤ 21)
        _ = (Real.log X) ^ (21 : ℝ) := by exact (Real.rpow_natCast (Real.log X) 21).symm
    have hchain :
        E (fun n => ∑ e ∈ n.divisors, ∑ f ∈ (n / e).divisors,
          if (Squarefree e ∧ Squarefree f ∧
              (∀ p : ℕ, p.Prime → p ∣ e * f → (p : ℝ) < z) ∧
              (∀ p q : ℕ, p.Prime → q.Prime → p ∣ e → q ∣ f → q < p) ∧
              D ≤ ((e * f : ℕ) : ℝ) ∧ ((e * f : ℕ) : ℝ) < 2 * D ∧
              (e : ℝ) < V ∧
              ∃ q : ℕ, q.Prime ∧ q ∣ f ∧ V ≤ (e : ℝ) * q)
          then ((ArithmeticFunction.moebius e : ℤ) : ℂ) *
            ((ArithmeticFunction.moebius f : ℤ) : ℂ)
          else 0) ≤
        (J : ℝ) ^ (10 : ℕ) *
          E (fun n => ∑ m ∈ n.divisors, am m * bk (n / m)) := by
      calc
        E (fun n => ∑ e ∈ n.divisors, ∑ f ∈ (n / e).divisors,
          if (Squarefree e ∧ Squarefree f ∧
              (∀ p : ℕ, p.Prime → p ∣ e * f → (p : ℝ) < z) ∧
              (∀ p q : ℕ, p.Prime → q.Prime → p ∣ e → q ∣ f → q < p) ∧
              D ≤ ((e * f : ℕ) : ℝ) ∧ ((e * f : ℕ) : ℝ) < 2 * D ∧
              (e : ℝ) < V ∧
              ∃ q : ℕ, q.Prime ∧ q ∣ f ∧ V ≤ (e : ℝ) * q)
          then ((ArithmeticFunction.moebius e : ℤ) : ℂ) *
            ((ArithmeticFunction.moebius f : ℤ) : ℂ)
          else 0) ≤
          (J : ℝ) ^ (8 : ℕ) * E (fun n => ∑ e ∈ n.divisors, a0 e * b0 (n / e)) := hsep
        _ = (J : ℝ) ^ (8 : ℕ) * E (fun n => ∑ j ∈ Finset.range J, w j n) := by
          rw [hpartE]
        _ ≤ (J : ℝ) ^ (8 : ℕ) * ((J : ℝ) ^ 2 * E (w j)) :=
          mul_le_mul_of_nonneg_left hdyadic (by positivity)
        _ = (J : ℝ) ^ (10 : ℕ) * E (w j) := by ring
        _ = (J : ℝ) ^ (10 : ℕ) *
            E (fun n => ∑ m ∈ n.divisors, am m * bk (n / m)) := by
          rw [hBlockE, hBlockE2]
    refine ⟨M, hMP, hMV, am, bk, ham_bound, hsupp_am, hbk_bound, ?_⟩
    calc E (fun n => ∑ e ∈ n.divisors, ∑ f ∈ (n / e).divisors,
          if (Squarefree e ∧ Squarefree f ∧
              (∀ p : ℕ, p.Prime → p ∣ e * f → (p : ℝ) < z) ∧
              (∀ p q : ℕ, p.Prime → q.Prime → p ∣ e → q ∣ f → q < p) ∧
              D ≤ ((e * f : ℕ) : ℝ) ∧ ((e * f : ℕ) : ℝ) < 2 * D ∧
              (e : ℝ) < V ∧
              ∃ q : ℕ, q.Prime ∧ q ∣ f ∧ V ≤ (e : ℝ) * q)
          then ((ArithmeticFunction.moebius e : ℤ) : ℂ) *
            ((ArithmeticFunction.moebius f : ℤ) : ℂ)
          else 0) ≤
        (J : ℝ) ^ (10 : ℕ) * E (fun n => ∑ m ∈ n.divisors, am m * bk (n / m)) := hchain
      _ ≤ (Real.log X) ^ (21 : ℝ) *
            E (fun n => ∑ m ∈ n.divisors, am m * bk (n / m)) :=
          mul_le_mul_of_nonneg_right hJpow hEbil_nonneg
      _ ≤ (Real.log X) ^ (21 : ℝ) *
            E (fun n => ∑ m ∈ n.divisors, am m * bk (n / m)) +
            (Real.log X) ^ (21 : ℝ) := by
          have hLpow_nonneg : 0 ≤ (Real.log X) ^ (21 : ℝ) :=
            Real.rpow_nonneg hLpos.le _
          linarith

end LeanLab.KumchevLiu2007.Eq33RouteD.SixthQuartersByH1122.SixthSplit
